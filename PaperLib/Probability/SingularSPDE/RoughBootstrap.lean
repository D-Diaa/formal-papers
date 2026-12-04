/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.RoughTaylorDefect
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth Signature Controls and Single-Path Bootstrap for Classical RDE Solutions

This file establishes exact $p$-variation distance formulas for smooth geometric $p$-rough paths,
additive smooth-signature controls, the single-path local bootstrap via multiplicative coarsening,
and the global a priori $p$-variation bound for classical $C^1$ RDE solutions.

## Main results
- `ProbabilityTheory.dist_smoothGeometricPRoughPath_eq`: exact $p$-variation formula for the metric
  distance between two smooth geometric $p$-rough paths.
- `ProbabilityTheory.smoothSignatureLevel_augPath_liftY`: projecting the augmented signature onto
  the state coordinates recovers the signature of the RDE solution $y$.
- `ProbabilityTheory.sigControl` and `ProbabilityTheory.sigDiffControl`: additive $p$-variation
  controls for smooth signatures and normalized differences.
- `ProbabilityTheory.sigControl_augPath_local_le`: single-path local bootstrap via multiplicative
  coarsening and the intermediate value theorem.
- `ProbabilityTheory.pVarOn_augPath_global_le`: global a priori $p$-variation bound on $[a, b]$ via
  greedy control partitioning and Chen patching.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped Topology Nat

namespace ProbabilityTheory

/-! ### Elementary inequalities, distance formulas, and smooth signature controls -/

section ControlsAndDistances

/-- Number of positive tensor levels $1 \le k \le N$. -/
theorem card_pos_levels (N : ℕ) :
    (Finset.univ.filter (fun k : Fin (N + 1) ↦ 1 ≤ k.1)).card = N := by
  have h : Finset.univ.filter (fun k : Fin (N + 1) ↦ 1 ≤ k.1) =
      Finset.univ.erase (0 : Fin (N + 1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
      Fin.ext_iff, Fin.val_zero]
    constructor <;> intro hk <;> omega
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  omega

/-- For any $A \ge 0$, $B > 0$, $\alpha > 0$, there exists $\delta \in (0, 1]$ with
$A \delta^\alpha \le B$. -/
theorem exists_pos_le_one_mul_rpow_le {A B α : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ A * δ ^ α ≤ B := by
  let r : ℝ := B / (A + 1)
  have hr_pos : 0 < r := div_pos hB (by linarith)
  let δ : ℝ := min 1 (r ^ ((1 : ℝ) / α))
  have hδ_pos : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos hr_pos _)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_rpow : δ ^ α ≤ r := by
    calc δ ^ α ≤ (r ^ ((1 : ℝ) / α)) ^ α :=
          Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hα.le
      _ = r ^ (((1 : ℝ) / α) * α) := (Real.rpow_mul hr_pos.le _ _).symm
      _ = r := by rw [one_div_mul_cancel hα.ne', Real.rpow_one]
  refine ⟨δ, hδ_pos, hδ_le1, ?_⟩
  calc A * δ ^ α ≤ A * r := mul_le_mul_of_nonneg_left hδ_rpow hA
    _ ≤ (A + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
    _ = B := mul_div_cancel₀ B (by linarith)

private lemma add_le_rpow_sum_two {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    a + b ≤ ((2 * a) ^ q + (2 * b) ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hsum : (a + b) ^ q ≤ (2 * a) ^ q + (2 * b) ^ q := by
    rcases le_total a b with hab | hba
    · have h1 : a + b ≤ 2 * b := by linarith
      exact (Real.rpow_le_rpow (add_nonneg ha hb) h1 hq0.le).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _))
    · have h1 : a + b ≤ 2 * a := by linarith
      exact (Real.rpow_le_rpow (add_nonneg ha hb) h1 hq0.le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _))
  calc a + b = ((a + b) ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul (add_nonneg ha hb), mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ ≤ ((2 * a) ^ q + (2 * b) ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (add_nonneg ha hb) _) hsum (by positivity)

private lemma isControlOn_zero (a b : ℝ) : IsControlOn (fun _ _ ↦ 0) a b :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ _ ↦ by linarith⟩

private lemma isControlOn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IsControlOn (f i) a b) :
    IsControlOn (fun u v ↦ ∑ i ∈ s, f i u v) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isControlOn_zero a b
  | @insert x s hx ih =>
      have hfx := hf x (Finset.mem_insert_self x s)
      have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert hx] using hfx.add hfs

private lemma continuousOn_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {E : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) E) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) E)
  | @insert x s hx ih =>
      have hfx := hf x (Finset.mem_insert_self x s)
      have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hadd : ContinuousOn (fun t ↦ f x t + ∑ i ∈ s, f i t) E := hfx.add hfs
      refine hadd.congr fun t _ ↦ ?_
      rw [Finset.sum_insert hx]

/-- Positive levels of the signature of the constant zero path vanish identically. -/
theorem smoothSignatureLevel_zero_path {d : ℕ} (k : ℕ) (hk : 1 ≤ k) (s t : ℝ)
    (w : Fin k → Fin d) :
    smoothSignatureLevel (fun _ _ ↦ (0 : ℝ)) k s t w = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [smoothSignatureLevel_succ]
  simp [deriv_const]

/-- Exact sum-of-$p$-variations formula for the metric distance between two smooth geometric
$p$-rough paths. -/
theorem dist_smoothGeometricPRoughPath_eq {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {a b : ℝ}
    {x₁ x₂ : ℝ → Fin d → ℝ} (hx₁ : ContDiff ℝ 1 x₁) (hx₂ : ContDiff ℝ 1 x₂) :
    dist (smoothGeometricPRoughPath hp a b x₁ hx₁) (smoothGeometricPRoughPath hp a b x₂ hx₂) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
        pVarOn (p / (k.1 : ℝ))
          (fun u v ↦ smoothSignature ⌊p⌋₊ x₁ u v k - smoothSignature ⌊p⌋₊ x₂ u v k) a b := by
  rw [Subtype.dist_eq, smoothGeometricPRoughPath_coe, smoothGeometricPRoughPath_coe,
    dist_pRoughPath_eq, ePVarDist_def]
  have hne : ∀ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
      ePVar (p / (k.1 : ℝ))
        (fun s t : Set.Icc a b ↦
          (smoothPRoughPath hp a b x₁ hx₁).toFun s t k -
          (smoothPRoughPath hp a b x₂ hx₂).toFun s t k) ≠ ⊤ := by
    intro k hk
    have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
    have hq : 1 ≤ p / (k.1 : ℝ) := one_le_div_of_le_floor hp hk1
    have h1 := (smoothPRoughPath hp a b x₁ hx₁).hasFinitePVar.2 k hk1
    have h2 := (smoothPRoughPath hp a b x₂ hx₂).hasFinitePVar.2 k hk1
    have hle : ePVar (p / (k.1 : ℝ))
          (fun s t : Set.Icc a b ↦
            (smoothPRoughPath hp a b x₁ hx₁).toFun s t k -
            (smoothPRoughPath hp a b x₂ hx₂).toFun s t k) ≤
        ePVar (p / (k.1 : ℝ)) (fun s t : Set.Icc a b ↦
          (smoothPRoughPath hp a b x₁ hx₁).toFun s t k) +
        ePVar (p / (k.1 : ℝ)) (fun s t : Set.Icc a b ↦
          (smoothPRoughPath hp a b x₂ hx₂).toFun s t k) := by
      rw [show (fun s t : Set.Icc a b ↦
            (smoothPRoughPath hp a b x₁ hx₁).toFun s t k -
            (smoothPRoughPath hp a b x₂ hx₂).toFun s t k) =
          fun s t : Set.Icc a b ↦
            (smoothPRoughPath hp a b x₁ hx₁).toFun s t k +
            -(smoothPRoughPath hp a b x₂ hx₂).toFun s t k from
        funext fun _ ↦ funext fun _ ↦ sub_eq_add_neg _ _]
      exact (ePVar_add_le hq _ _).trans_eq (by rw [ePVar_neg])
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1.ne, h2.ne⟩) hle
  rw [ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pVarOn_def, ePVarOn_eq_ePVar]
  rfl

/-- Exact sum-of-$p$-variations formula for the distance from a smooth geometric $p$-rough path to
the trivial geometric $p$-rough path. -/
theorem dist_smoothGeometricPRoughPath_trivial_eq {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {a b : ℝ}
    {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) :
    dist (smoothGeometricPRoughPath hp a b x hx) (trivialGeometricPRoughPath d hp a b) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
        pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature ⌊p⌋₊ x u v k) a b := by
  rw [trivialGeometricPRoughPath_def, dist_smoothGeometricPRoughPath_eq hp hx contDiff_const]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
  congr 1; funext u v; funext w
  simp only [Pi.sub_apply, smoothSignature_apply, smoothSignatureLevel_zero_path k.1 hk1 u v w,
    sub_zero]

/-- Derivative of the augmented path along state coordinates `liftY`. -/
theorem deriv_augPath_liftY {d e : ℕ} {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) (t : ℝ) (τ : Fin e) :
    deriv (augPath x y) t (liftY τ) = deriv y t τ := by
  rw [← (hasDerivAt_coord_of_contDiff (contDiff_augPath hx hy) (liftY τ) t).deriv,
    ← (hasDerivAt_coord_of_contDiff hy τ t).deriv]
  simp only [augPath_liftY]

/-- Projecting the augmented signature onto the state coordinates `liftY` recovers the signature
of $y$. -/
theorem smoothSignatureLevel_augPath_liftY {d e : ℕ} {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) :
    ∀ (k : ℕ) (w : Fin k → Fin e) (s t : ℝ),
      smoothSignatureLevel (augPath x y) k s t (fun i ↦ liftY (w i)) =
        smoothSignatureLevel y k s t w
  | 0, _, _, _ => rfl
  | k + 1, w, s, t => by
      rw [smoothSignatureLevel_succ, smoothSignatureLevel_succ]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [smoothSignatureLevel_augPath_liftY hx hy k (fun i ↦ w i.castSucc) s u,
        deriv_augPath_liftY hx hy u (w (Fin.last k))]

/-- State signature difference norm is bounded by augmented signature difference norm. -/
theorem norm_smoothSignature_sub_le_augPath {d e N : ℕ} {x₁ x₂ : ℝ → Fin d → ℝ}
    {y₁ y₂ : ℝ → Fin e → ℝ} (hx₁ : ContDiff ℝ 1 x₁) (hy₁ : ContDiff ℝ 1 y₁)
    (hx₂ : ContDiff ℝ 1 x₂) (hy₂ : ContDiff ℝ 1 y₂) (u v : ℝ) (k : Fin (N + 1)) :
    ‖smoothSignature N y₁ u v k - smoothSignature N y₂ u v k‖ ≤
      ‖smoothSignature N (augPath x₁ y₁) u v k - smoothSignature N (augPath x₂ y₂) u v k‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun w ↦ ?_
  have h1 := smoothSignatureLevel_augPath_liftY hx₁ hy₁ k.1 w u v
  have h2 := smoothSignatureLevel_augPath_liftY hx₂ hy₂ k.1 w u v
  have heq : (smoothSignature N y₁ u v k - smoothSignature N y₂ u v k) w =
      (smoothSignature N (augPath x₁ y₁) u v k -
        smoothSignature N (augPath x₂ y₂) u v k) (fun i ↦ liftY (w i)) := by
    simp only [Pi.sub_apply, smoothSignature_apply, h1, h2]
  rw [heq]
  exact norm_le_pi_norm _ (fun i ↦ liftY (w i))

/-- State signature difference $p$-variation is bounded by augmented signature difference
$p$-variation. -/
theorem pVarOn_smoothSignature_sub_le_augPath {d e N : ℕ} {q : ℝ} (hq : 0 < q)
    {x₁ x₂ : ℝ → Fin d → ℝ} {y₁ y₂ : ℝ → Fin e → ℝ}
    (hx₁ : ContDiff ℝ 1 x₁) (hy₁ : ContDiff ℝ 1 y₁)
    (hx₂ : ContDiff ℝ 1 x₂) (hy₂ : ContDiff ℝ 1 y₂)
    {a b : ℝ} (k : Fin (N + 1))
    (hfin : ePVarOn q (fun u v ↦ smoothSignature N (augPath x₁ y₁) u v k -
      smoothSignature N (augPath x₂ y₂) u v k) a b ≠ ⊤) :
    pVarOn q (fun u v ↦ smoothSignature N y₁ u v k - smoothSignature N y₂ u v k) a b ≤
      pVarOn q (fun u v ↦ smoothSignature N (augPath x₁ y₁) u v k -
        smoothSignature N (augPath x₂ y₂) u v k) a b := by
  rw [pVarOn_def, pVarOn_def]
  refine ENNReal.toReal_mono hfin ?_
  rw [ePVarOn_def, ePVarOn_def]
  refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.mpr hq.le)
  refine iSup_le fun m ↦ iSup_le fun t ↦ iSup_le fun ht ↦ iSup_le fun hmem ↦ ?_
  refine le_trans ?_
    (le_iSup_of_le m (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le hmem le_rfl))))
  refine Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow ?_ hq.le
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_smoothSignature_sub_le_augPath hx₁ hy₁ hx₂ hy₂ _ _ k)

/-- Combined additive $p$-variation control $\omega_z(s, t) = \sum_{k=1}^N \|S^{(k)}(z)\|_{(p/k)
\text{-var}; [s, t]}^{p/k}$ of a path $z$. -/
noncomputable def sigControl {n : ℕ} (p : ℝ) (N : ℕ) (z : ℝ → Fin n → ℝ) (s t : ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ 1 ≤ k.1),
    (pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N z u v k) s t) ^ (p / (k.1 : ℝ))

@[simp]
theorem sigControl_self {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (N : ℕ) (z : ℝ → Fin n → ℝ) (s : ℝ) :
    sigControl p N z s s = 0 := by
  unfold sigControl
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
  have hq : 0 < p / (k.1 : ℝ) := div_pos (zero_lt_one.trans_le hp) (Nat.cast_pos.mpr (by omega))
  have h0 : smoothSignature N z s s k = 0 := by
    funext w; rw [smoothSignature_apply]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.1 ≠ 0)
    revert w; rw [hm]; intro w; exact smoothSignatureLevel_self_succ z m s w
  rw [pVarOn_self hq h0, Real.zero_rpow hq.ne']

theorem isControlOn_sigControl {n N : ℕ} {p a b : ℝ} (hp : 1 ≤ p) (hNp : (N : ℝ) ≤ p)
    {z : ℝ → Fin n → ℝ} (hz : ContDiff ℝ 1 z) :
    IsControlOn (sigControl p N z) a b := by
  unfold sigControl
  refine isControlOn_sum _ _ fun k hk ↦ ?_
  have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
  have hkp : (k.1 : ℝ) ≤ p := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans hNp
  have hq : 0 < p / (k.1 : ℝ) := div_pos (zero_lt_one.trans_le hp) (Nat.cast_pos.mpr (by omega))
  refine isControlOn_pVarOn_rpow hq (fun s _ ↦ ?_) (ePVarOn_smoothSignature_ne_top hp hz hk1 hkp)
  funext w; rw [smoothSignature_apply]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.1 ≠ 0)
  revert w; rw [hm]; intro w; exact smoothSignatureLevel_self_succ z m s w

theorem continuousOn_sigControl {n N : ℕ} {p a b s : ℝ} (hp : 1 ≤ p) (hNp : (N : ℝ) ≤ p)
    {z : ℝ → Fin n → ℝ} (hz : ContDiff ℝ 1 z) (has : a ≤ s) (hsb : s ≤ b) :
    ContinuousOn (fun t ↦ sigControl p N z s t) (Set.Icc s b) := by
  unfold sigControl
  refine continuousOn_sum _ _ fun k hk ↦ ?_
  have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
  have hkp : (k.1 : ℝ) ≤ p := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans hNp
  have hq : 0 ≤ p / (k.1 : ℝ) := by positivity
  exact (continuousOn_pVarOn_smoothSignature hp hz has hsb hk1 hkp hNp).rpow_const
    fun _ _ ↦ Or.inr hq

theorem norm_smoothSignature_le_sigControl {n N : ℕ} {p a b u v : ℝ} (hp : 1 ≤ p)
    (hNp : (N : ℝ) ≤ p) {z : ℝ → Fin n → ℝ} (hz : ContDiff ℝ 1 z)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (k : Fin (N + 1)) (hk : 1 ≤ k.1) :
    ‖smoothSignature N z u v k‖ ≤ (sigControl p N z u v) ^ ((k.1 : ℝ) / p) := by
  have hk_pos : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq : 0 < p / (k.1 : ℝ) := div_pos hp_pos hk_pos
  have hkp : (k.1 : ℝ) ≤ p := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans hNp
  have hfin : ePVarOn (p / (k.1 : ℝ)) (fun r s ↦ smoothSignature N z r s k) u v ≠ ⊤ :=
    ne_top_of_le_ne_top (ePVarOn_smoothSignature_ne_top hp hz hk hkp)
      (ePVarOn_mono_Icc hq _ hau hvb)
  have h1 : ‖smoothSignature N z u v k‖ ≤
      pVarOn (p / (k.1 : ℝ)) (fun r s ↦ smoothSignature N z r s k) u v :=
    norm_le_pVarOn hq hfin le_rfl huv le_rfl
  have hterm_le : (pVarOn (p / (k.1 : ℝ)) (fun r s ↦ smoothSignature N z r s k) u v) ^
        (p / (k.1 : ℝ)) ≤ sigControl p N z u v := by
    unfold sigControl
    exact Finset.single_le_sum
      (f := fun j : Fin (N + 1) ↦
        (pVarOn (p / (j.1 : ℝ)) (fun r s ↦ smoothSignature N z r s j) u v) ^ (p / (j.1 : ℝ)))
      (fun j _ ↦ Real.rpow_nonneg (pVarOn_nonneg ..) _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  calc ‖smoothSignature N z u v k‖
      ≤ pVarOn (p / (k.1 : ℝ)) (fun r s ↦ smoothSignature N z r s k) u v := h1
    _ = ((pVarOn (p / (k.1 : ℝ)) (fun r s ↦ smoothSignature N z r s k) u v) ^
          (p / (k.1 : ℝ))) ^ ((k.1 : ℝ) / p) := by
        rw [← Real.rpow_mul (pVarOn_nonneg ..),
          show (p / (k.1 : ℝ)) * ((k.1 : ℝ) / p) = 1 by field_simp, Real.rpow_one]
    _ ≤ (sigControl p N z u v) ^ ((k.1 : ℝ) / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (pVarOn_nonneg ..) _) hterm_le (by positivity)

theorem sigControl_le_of_dist_trivial {d : ℕ} {p a b R : ℝ} (hp : 1 ≤ p)
    {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x)
    (hR : dist (smoothGeometricPRoughPath hp a b x hx) (trivialGeometricPRoughPath d hp a b) ≤ R) :
    sigControl p ⌊p⌋₊ x a b ≤ (⌊p⌋₊ : ℝ) * (max 1 R) ^ p := by
  rw [dist_smoothGeometricPRoughPath_trivial_eq hp hx] at hR
  unfold sigControl
  have hM1 : 1 ≤ max 1 R := le_max_left 1 R
  calc ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
        (pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature ⌊p⌋₊ x u v k) a b) ^ (p / (k.1 : ℝ))
      ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1), (max 1 R) ^ p := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
        have hq : 0 < p / (k.1 : ℝ) :=
          div_pos (zero_lt_one.trans_le hp) (Nat.cast_pos.mpr (by omega))
        have hq_le : p / (k.1 : ℝ) ≤ p :=
          div_le_self (zero_le_one.trans hp) (by exact_mod_cast hk1)
        have hsingle : pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature ⌊p⌋₊ x u v k) a b ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ j.1),
              pVarOn (p / (j.1 : ℝ)) (fun u v ↦ smoothSignature ⌊p⌋₊ x u v j) a b :=
          Finset.single_le_sum
            (f := fun j : Fin (⌊p⌋₊ + 1) ↦
              pVarOn (p / (j.1 : ℝ)) (fun u v ↦ smoothSignature ⌊p⌋₊ x u v j) a b)
            (fun j _ ↦ pVarOn_nonneg ..) hk
        have hle_R : pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature ⌊p⌋₊ x u v k) a b ≤
            max 1 R := (hsingle.trans hR).trans (le_max_right 1 R)
        calc (pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature ⌊p⌋₊ x u v k) a b) ^
              (p / (k.1 : ℝ))
            ≤ (max 1 R) ^ (p / (k.1 : ℝ)) :=
              Real.rpow_le_rpow (pVarOn_nonneg ..) hle_R hq.le
          _ ≤ (max 1 R) ^ p := Real.rpow_le_rpow_of_exponent_le hM1 hq_le
    _ = ((Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1)).card : ℝ) * (max 1 R) ^ p := by
        simp
    _ = (⌊p⌋₊ : ℝ) * (max 1 R) ^ p := by rw [card_pos_levels]

/-- Normalized additive difference control between two smooth paths at scale $\varepsilon > 0$. -/
noncomputable def sigDiffControl {n : ℕ} (p : ℝ) (N : ℕ) (z₁ z₂ : ℝ → Fin n → ℝ)
    (ε : ℝ) (s t : ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ 1 ≤ k.1),
    (pVarOn (p / (k.1 : ℝ))
      (fun u v ↦ smoothSignature N z₁ u v k - smoothSignature N z₂ u v k) s t / ε) ^
      (p / (k.1 : ℝ))

@[simp]
theorem sigDiffControl_self {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (N : ℕ)
    (z₁ z₂ : ℝ → Fin n → ℝ) (ε s : ℝ) :
    sigDiffControl p N z₁ z₂ ε s s = 0 := by
  unfold sigDiffControl
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
  have hq : 0 < p / (k.1 : ℝ) := div_pos (zero_lt_one.trans_le hp) (Nat.cast_pos.mpr (by omega))
  have h0 : smoothSignature N z₁ s s k - smoothSignature N z₂ s s k = 0 := by
    funext w; rw [Pi.sub_apply, smoothSignature_apply, smoothSignature_apply]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.1 ≠ 0)
    revert w; rw [hm]; intro w
    rw [smoothSignatureLevel_self_succ, smoothSignatureLevel_self_succ, sub_self]; rfl
  rw [pVarOn_self hq h0, zero_div, Real.zero_rpow hq.ne']

theorem ePVarOn_smoothSignature_sub_ne_top {n N : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    {z₁ z₂ : ℝ → Fin n → ℝ} (hz₁ : ContDiff ℝ 1 z₁) (hz₂ : ContDiff ℝ 1 z₂)
    {k : Fin (N + 1)} (hk : 1 ≤ k.1) (hkp : (k.1 : ℝ) ≤ p) :
    ePVarOn (p / (k.1 : ℝ))
      (fun u v ↦ smoothSignature N z₁ u v k - smoothSignature N z₂ u v k) a b ≠ ⊤ := by
  have hq : 1 ≤ p / (k.1 : ℝ) := (one_le_div (Nat.cast_pos.mpr (by omega))).mpr hkp
  have h1 := ePVarOn_smoothSignature_ne_top (a := a) (b := b) hp hz₁ hk hkp
  have h2 := ePVarOn_smoothSignature_ne_top (a := a) (b := b) hp hz₂ hk hkp
  have hle : ePVarOn (p / (k.1 : ℝ))
        (fun u v ↦ smoothSignature N z₁ u v k - smoothSignature N z₂ u v k) a b ≤
      ePVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N z₁ u v k) a b +
      ePVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N z₂ u v k) a b := by
    rw [show (fun u v ↦ smoothSignature N z₁ u v k - smoothSignature N z₂ u v k) =
        fun u v ↦ smoothSignature N z₁ u v k + -smoothSignature N z₂ u v k from
      funext fun _ ↦ funext fun _ ↦ sub_eq_add_neg _ _]
    exact (ePVarOn_add_le hq _ _ a b).trans_eq (by rw [ePVarOn_neg])
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hle

theorem isControlOn_sigDiffControl {n N : ℕ} {p a b ε : ℝ} (hp : 1 ≤ p) (hNp : (N : ℝ) ≤ p)
    (hε : 0 < ε) {z₁ z₂ : ℝ → Fin n → ℝ} (hz₁ : ContDiff ℝ 1 z₁) (hz₂ : ContDiff ℝ 1 z₂) :
    IsControlOn (sigDiffControl p N z₁ z₂ ε) a b := by
  unfold sigDiffControl
  refine isControlOn_sum _ _ fun k hk ↦ ?_
  have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
  have hkp : (k.1 : ℝ) ≤ p := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans hNp
  have hq : 0 < p / (k.1 : ℝ) := div_pos (zero_lt_one.trans_le hp) (Nat.cast_pos.mpr (by omega))
  have hbase : IsControlOn (fun u v ↦
      (pVarOn (p / (k.1 : ℝ))
        (fun r s ↦ smoothSignature N z₁ r s k - smoothSignature N z₂ r s k) u v) ^
        (p / (k.1 : ℝ))) a b := by
    refine isControlOn_pVarOn_rpow hq (fun s _ ↦ ?_)
      (ePVarOn_smoothSignature_sub_ne_top hp hz₁ hz₂ hk1 hkp)
    funext w; rw [Pi.sub_apply, smoothSignature_apply, smoothSignature_apply]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.1 ≠ 0)
    revert w; rw [hm]; intro w
    rw [smoothSignatureLevel_self_succ, smoothSignatureLevel_self_succ, sub_self]; rfl
  have heq : (fun u v ↦ (pVarOn (p / (k.1 : ℝ))
      (fun r s ↦ smoothSignature N z₁ r s k - smoothSignature N z₂ r s k) u v / ε) ^
      (p / (k.1 : ℝ))) =
      fun u v ↦ (ε ^ (p / (k.1 : ℝ)))⁻¹ *
        (pVarOn (p / (k.1 : ℝ))
          (fun r s ↦ smoothSignature N z₁ r s k - smoothSignature N z₂ r s k) u v) ^
          (p / (k.1 : ℝ)) := by
    funext u v
    rw [Real.div_rpow (pVarOn_nonneg ..) hε.le, div_eq_inv_mul]
  rw [heq]
  exact hbase.smul (inv_nonneg.mpr (Real.rpow_nonneg hε.le _))

theorem continuousOn_sigDiffControl {n N : ℕ} {p a b s ε : ℝ} (hp : 1 ≤ p) (hNp : (N : ℝ) ≤ p)
    {z₁ z₂ : ℝ → Fin n → ℝ} (hz₁ : ContDiff ℝ 1 z₁) (hz₂ : ContDiff ℝ 1 z₂)
    (has : a ≤ s) (hsb : s ≤ b) :
    ContinuousOn (fun t ↦ sigDiffControl p N z₁ z₂ ε s t) (Set.Icc s b) := by
  unfold sigDiffControl
  refine continuousOn_sum _ _ fun k hk ↦ ?_
  have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
  have hkp : (k.1 : ℝ) ≤ p := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans hNp
  have hq : 0 ≤ p / (k.1 : ℝ) := by positivity
  exact ((continuousOn_pVarOn_smoothSignature_sub hp hz₁ hz₂ has hsb hk1 hkp hNp).div_const ε
    ).rpow_const fun _ _ ↦ Or.inr hq

theorem sigDiffControl_le_floor {d : ℕ} {p a b ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    {x₁ x₂ : ℝ → Fin d → ℝ} (hx₁ : ContDiff ℝ 1 x₁) (hx₂ : ContDiff ℝ 1 x₂)
    (hdist : dist (smoothGeometricPRoughPath hp a b x₁ hx₁)
      (smoothGeometricPRoughPath hp a b x₂ hx₂) ≤ ε) :
    sigDiffControl p ⌊p⌋₊ x₁ x₂ ε a b ≤ (⌊p⌋₊ : ℝ) := by
  rw [dist_smoothGeometricPRoughPath_eq hp hx₁ hx₂] at hdist
  unfold sigDiffControl
  calc ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
        (pVarOn (p / (k.1 : ℝ))
          (fun u v ↦ smoothSignature ⌊p⌋₊ x₁ u v k - smoothSignature ⌊p⌋₊ x₂ u v k) a b / ε) ^
          (p / (k.1 : ℝ))
      ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hq : 0 ≤ p / (k.1 : ℝ) := by positivity
        have hsingle : pVarOn (p / (k.1 : ℝ))
            (fun u v ↦ smoothSignature ⌊p⌋₊ x₁ u v k - smoothSignature ⌊p⌋₊ x₂ u v k) a b ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ j.1),
              pVarOn (p / (j.1 : ℝ))
                (fun u v ↦ smoothSignature ⌊p⌋₊ x₁ u v j - smoothSignature ⌊p⌋₊ x₂ u v j) a b :=
          Finset.single_le_sum
            (f := fun j : Fin (⌊p⌋₊ + 1) ↦
              pVarOn (p / (j.1 : ℝ))
                (fun u v ↦ smoothSignature ⌊p⌋₊ x₁ u v j - smoothSignature ⌊p⌋₊ x₂ u v j) a b)
            (fun j _ ↦ pVarOn_nonneg ..) hk
        have hle1 : pVarOn (p / (k.1 : ℝ))
              (fun u v ↦ smoothSignature ⌊p⌋₊ x₁ u v k - smoothSignature ⌊p⌋₊ x₂ u v k) a b / ε ≤
            1 := (div_le_one hε).mpr (hsingle.trans hdist)
        exact Real.rpow_le_one (div_nonneg (pVarOn_nonneg ..) hε.le) hle1 hq
    _ = (⌊p⌋₊ : ℝ) := by simp [card_pos_levels]

theorem norm_smoothSignature_sub_le_sigDiffControl {n N : ℕ} {p a b u v ε : ℝ} (hp : 1 ≤ p)
    (hNp : (N : ℝ) ≤ p) (hε : 0 < ε) {z₁ z₂ : ℝ → Fin n → ℝ}
    (hz₁ : ContDiff ℝ 1 z₁) (hz₂ : ContDiff ℝ 1 z₂)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (k : Fin (N + 1)) (hk : 1 ≤ k.1) :
    ‖smoothSignature N z₁ u v k - smoothSignature N z₂ u v k‖ ≤
      ε * (sigDiffControl p N z₁ z₂ ε u v) ^ ((k.1 : ℝ) / p) := by
  have hk_pos : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq : 0 < p / (k.1 : ℝ) := div_pos hp_pos hk_pos
  have hkp : (k.1 : ℝ) ≤ p := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans hNp
  have hfin : ePVarOn (p / (k.1 : ℝ))
      (fun r s ↦ smoothSignature N z₁ r s k - smoothSignature N z₂ r s k) u v ≠ ⊤ :=
    ne_top_of_le_ne_top (ePVarOn_smoothSignature_sub_ne_top hp hz₁ hz₂ hk hkp)
      (ePVarOn_mono_Icc hq _ hau hvb)
  have h1 : ‖smoothSignature N z₁ u v k - smoothSignature N z₂ u v k‖ ≤
      pVarOn (p / (k.1 : ℝ))
        (fun r s ↦ smoothSignature N z₁ r s k - smoothSignature N z₂ r s k) u v :=
    norm_le_pVarOn hq hfin le_rfl huv le_rfl
  have hterm_le : (pVarOn (p / (k.1 : ℝ))
      (fun r s ↦ smoothSignature N z₁ r s k - smoothSignature N z₂ r s k) u v / ε) ^
      (p / (k.1 : ℝ)) ≤ sigDiffControl p N z₁ z₂ ε u v := by
    unfold sigDiffControl
    exact Finset.single_le_sum
      (f := fun j : Fin (N + 1) ↦
        (pVarOn (p / (j.1 : ℝ))
          (fun r s ↦ smoothSignature N z₁ r s j - smoothSignature N z₂ r s j) u v / ε) ^
          (p / (j.1 : ℝ)))
      (fun j _ ↦ Real.rpow_nonneg (div_nonneg (pVarOn_nonneg ..) hε.le) _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  have hdiv_nn : 0 ≤ pVarOn (p / (k.1 : ℝ))
      (fun r s ↦ smoothSignature N z₁ r s k - smoothSignature N z₂ r s k) u v / ε :=
    div_nonneg (pVarOn_nonneg ..) hε.le
  calc ‖smoothSignature N z₁ u v k - smoothSignature N z₂ u v k‖
      ≤ pVarOn (p / (k.1 : ℝ))
          (fun r s ↦ smoothSignature N z₁ r s k - smoothSignature N z₂ r s k) u v := h1
    _ = ε * (pVarOn (p / (k.1 : ℝ))
          (fun r s ↦ smoothSignature N z₁ r s k - smoothSignature N z₂ r s k) u v / ε) := by
        field_simp
    _ = ε * ((pVarOn (p / (k.1 : ℝ))
          (fun r s ↦ smoothSignature N z₁ r s k - smoothSignature N z₂ r s k) u v / ε) ^
          (p / (k.1 : ℝ))) ^ ((k.1 : ℝ) / p) := by
        congr 1
        rw [← Real.rpow_mul hdiv_nn,
          show (p / (k.1 : ℝ)) * ((k.1 : ℝ) / p) = 1 by field_simp, Real.rpow_one]
    _ ≤ ε * (sigDiffControl p N z₁ z₂ ε u v) ^ ((k.1 : ℝ) / p) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Real.rpow_nonneg hdiv_nn _) hterm_le (by positivity)) hε.le

end ControlsAndDistances

/-! ### Single-path local bootstrap and global a priori bound -/

section SinglePathBootstrap
variable {d e : ℕ}

/-- Uniform coarsening remainder bound for a single classical $C^1$ RDE solution on a small
subinterval $[s_0, T]$. -/
private lemma norm_smoothSignature_sub_taylorFormApprox_le
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {p γ M a b s₀ T S₁ : ℝ} {N : ℕ}
    (hp : 1 ≤ p) (hN : 1 ≤ N) (hNp : (N : ℝ) ≤ p) (hpN1 : p < (N : ℝ) + 1)
    (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    (hγN : (N : ℝ) < γ) (hγ1 : γ ≤ (N : ℝ) + 1)
    (hS₁0 : 0 ≤ S₁)
    (hS₁ : ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, (2 / (r : ℝ)) ^ (((N + 1 : ℕ) : ℝ) / p) ≤ S₁)
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hode : ∀ r ∈ Set.Icc a b, deriv y r = V (y r) (deriv x r))
    {ω : ℝ → ℝ → ℝ} (hω : IsControlOn ω a b)
    (has₀ : a ≤ s₀) (_hs₀T : s₀ ≤ T) (hTb : T ≤ b)
    (hω1 : ω s₀ T ≤ 1)
    (hZ : ∀ u v, s₀ ≤ u → u ≤ v → v ≤ T → ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x y) u v l‖ ≤ (ω u v) ^ ((l.1 : ℝ) / p))
    (hsmall : ((N + 1 : ℕ) : ℝ) ^ 2 *
        (2 * (((N + 1 : ℕ) : ℝ) * termConst d e N M)) ^ 2 *
        defectSingleConst d e N M * S₁ * (ω s₀ T) ^ ((((N + 1 : ℕ) : ℝ) / p) - 1) ≤
      ((N + 1 : ℕ) : ℝ) * termConst d e N M)
    {u v : ℝ} (hu : s₀ ≤ u) (huv : u ≤ v) (hv : v ≤ T)
    (k : Fin (N + 1)) (hk : 1 ≤ k.1) :
    ‖smoothSignature N (augPath x y) u v k - taylorFormApprox V x y N u v k‖ ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * (((N + 1 : ℕ) : ℝ) * termConst d e N M)) ^ 2 *
        defectSingleConst d e N M * S₁ * (ω u v) ^ (((N + 1 : ℕ) : ℝ) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hθ1 : 1 < ((N + 1 : ℕ) : ℝ) / p := by
    rw [one_lt_div hp0]; exact_mod_cast hpN1
  set C₀ := ((N + 1 : ℕ) : ℝ) * termConst d e N M
  have hC₀ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.succ_pos N) (one_le_termConst d e N M)
  have hω_res : IsControlOn ω s₀ T := hω.restrict has₀ hTb
  have hA_bound : ∀ r s, s₀ ≤ r → r ≤ s → s ≤ T → ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖taylorFormApprox V x y N r s l‖ ≤ C₀ * (ω r s) ^ ((l.1 : ℝ) / p) := by
    intro r s hr hrs hs l hl
    have hωrs0 := hω_res.nonneg hr hrs hs
    have hωrs1 := (hω_res.mono_Icc le_rfl hr hrs hs le_rfl).trans hω1
    exact norm_taylorFormApprox_le_uniform hp hV hord hx hy hωrs0 hωrs1 (hZ r s hr hrs hs) l hl
  have hA_defect : ∀ r q s, s₀ ≤ r → r ≤ q → q ≤ s → s ≤ T → ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖(tensorMul (taylorFormApprox V x y N r q) (taylorFormApprox V x y N q s) -
        taylorFormApprox V x y N r s) l‖ ≤
        defectSingleConst d e N M * (ω r s) ^ (((N + 1 : ℕ) : ℝ) / p) := by
    intro r q s hr hrq hqs hs l _
    have hωrs0 := hω_res.nonneg hr (hrq.trans hqs) hs
    have hωrs1 := (hω_res.mono_Icc le_rfl hr (hrq.trans hqs) hs le_rfl).trans hω1
    have hZrq : ∀ j : Fin (N + 1), 1 ≤ j.1 →
        ‖smoothSignature N (augPath x y) r q j‖ ≤ (ω r s) ^ ((j.1 : ℝ) / p) := fun j hj ↦
      (hZ r q hr hrq (hqs.trans hs) j hj).trans
        (Real.rpow_le_rpow (hω_res.nonneg hr hrq (hqs.trans hs))
          (hω_res.mono_Icc hr le_rfl hrq hqs hs) (by positivity))
    have hZqs : ∀ j : Fin (N + 1), 1 ≤ j.1 →
        ‖smoothSignature N (augPath x y) q s j‖ ≤ (ω r s) ^ ((j.1 : ℝ) / p) := fun j hj ↦
      (hZ q s (hr.trans hrq) hqs hs j hj).trans
        (Real.rpow_le_rpow (hω_res.nonneg (hr.trans hrq) hqs hs)
          (hω_res.mono_Icc hr hrq hqs le_rfl hs) (by positivity))
    exact norm_taylorFormApprox_defect_le hp hN hV hord hγN hγ1 hx hy hωrs0 hωrs1 hZrq hZqs l
  have hcoars := multiplicative_coarsening_single hp hNp hθ1 hC₀
    (defectSingleConst_nonneg d e N M) hS₁0 hS₁ hω_res hω1
    (fun r s ↦ taylorFormApprox_zero V x y N r s) hA_bound hA_defect hsmall
  have htend : Tendsto
      (fun m : ℕ ↦ ‖tensorRangeProd (taylorFormApprox V x y N) (uniformNodes u v m) m k -
        taylorFormApprox V x y N u v k‖)
      atTop (𝓝 ‖smoothSignature N (augPath x y) u v k - taylorFormApprox V x y N u v k‖) :=
    ((tendsto_tensorRangeProd_taylorFormApprox hN hV hord hx hy hode
      (has₀.trans hu) huv (hv.trans hTb) k).sub tendsto_const_nhds).norm
  have hev : ∀ᶠ m : ℕ in atTop,
      ‖tensorRangeProd (taylorFormApprox V x y N) (uniformNodes u v m) m k -
        taylorFormApprox V x y N u v k‖ ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * C₀) ^ 2 * defectSingleConst d e N M * S₁ *
        (ω u v) ^ (((N + 1 : ℕ) : ℝ) / p) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm1 ↦ ?_⟩
    have hm0 : m ≠ 0 := by omega
    have hmono : MonotoneOn (uniformNodes u v m) (Set.Iic m) :=
      fun i _ j _ hij ↦ uniformNodes_mono huv m hij
    have hmem : ∀ i ≤ m, uniformNodes u v m i ∈ Set.Icc s₀ T := fun i hi ↦ by
      have hm := uniformNodes_mem_Icc huv hm0 hi
      exact ⟨hu.trans hm.1, hm.2.trans hv⟩
    have h1 := hcoars m hm1 (uniformNodes u v m) hmono hmem k hk
    rw [uniformNodes_zero, uniformNodes_self u v hm0] at h1
    have hωuv0 : 0 ≤ ω u v := hω_res.nonneg hu huv hv
    calc ‖tensorRangeProd (taylorFormApprox V x y N) (uniformNodes u v m) m k -
            taylorFormApprox V x y N u v k‖
        ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * C₀) ^ 2 * defectSingleConst d e N M *
            (ω u v) ^ (((N + 1 : ℕ) : ℝ) / p) *
            ∑ r ∈ Finset.Icc 1 (m - 1), (2 / (r : ℝ)) ^ (((N + 1 : ℕ) : ℝ) / p) := h1
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * C₀) ^ 2 * defectSingleConst d e N M *
            (ω u v) ^ (((N + 1 : ℕ) : ℝ) / p) * S₁ :=
          mul_le_mul_of_nonneg_left (hS₁ (m - 1))
            (by have := defectSingleConst_nonneg d e N M; positivity)
      _ = ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * C₀) ^ 2 * defectSingleConst d e N M * S₁ *
            (ω u v) ^ (((N + 1 : ℕ) : ℝ) / p) := by ring
  exact le_of_tendsto htend hev

/-- **Single-path local bootstrap**: there exist universal thresholds $\delta_X > 0$ and
$\delta_1 \in (0, 1]$ depending only on $(d, e, p, M, N)$ such that whenever a classical $C^1$ RDE
solution on $[a, b]$ satisfies $\omega_X(s_0, T) \le \delta_X$, its augmented control satisfies
$\omega_Z(s_0, T) \le \delta_1$. -/
theorem sigControl_augPath_local_le
    {p γ M : ℝ} {N : ℕ}
    (hp : 1 ≤ p) (hN : 1 ≤ N) (hNp : (N : ℝ) ≤ p) (hpN1 : p < (N : ℝ) + 1)
    (hord : lipGammaOrder γ = N) (hγN : (N : ℝ) < γ) (hγ1 : γ ≤ (N : ℝ) + 1) :
    ∃ δX δ₁ : ℝ, 0 < δX ∧ 0 < δ₁ ∧ δ₁ ≤ 1 ∧
      ∀ (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (_hV : IsLipGamma γ M V)
        {a b s₀ T : ℝ} {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ}
        (_hx : ContDiff ℝ 1 x) (_hy : ContDiff ℝ 1 y)
        (_hode : ∀ r ∈ Set.Icc a b, deriv y r = V (y r) (deriv x r)),
        a ≤ s₀ → s₀ ≤ T → T ≤ b →
        sigControl p N x s₀ T ≤ δX →
        sigControl p N (augPath x y) s₀ T ≤ δ₁ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hθ1 : 1 < ((N + 1 : ℕ) : ℝ) / p := by
    rw [one_lt_div hp0]; exact_mod_cast hpN1
  obtain ⟨S₁, hS₁0, hS₁⟩ := pSeries_two_div_bound hθ1
  set T_c := termConst d e N M
  have hTc1 : 1 ≤ T_c := one_le_termConst d e N M
  have hTc0 : 0 ≤ T_c := zero_le_one.trans hTc1
  set C₀ := ((N + 1 : ℕ) : ℝ) * T_c
  have hC₀ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos N) hTc1
  set M_c1 := ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * C₀) ^ 2 * defectSingleConst d e N M * S₁
  have hMc10 : 0 ≤ M_c1 := by have := defectSingleConst_nonneg d e N M; positivity
  obtain ⟨δa, hδa0, hδa1, hδa⟩ := exists_pos_le_one_mul_rpow_le hMc10 (by linarith : 0 < C₀)
    (by linarith : 0 < ((N + 1 : ℕ) : ℝ) / p - 1)
  obtain ⟨δb, hδb0, _hδb1, hδb⟩ := exists_pos_le_one_mul_rpow_le
    (show 0 ≤ 2 * (N : ℝ) * ((N : ℝ) * T_c) by positivity)
    (show (0 : ℝ) < 1 / 4 by norm_num) (show 0 < (1 : ℝ) / p by positivity)
  obtain ⟨δc, hδc0, _hδc1, hδc⟩ := exists_pos_le_one_mul_rpow_le
    (show 0 ≤ 2 * (N : ℝ) * M_c1 by positivity)
    (show (0 : ℝ) < 1 / 4 by norm_num) (by linarith : 0 < ((N + 1 : ℕ) : ℝ) / p - 1)
  set δ₁ := min δa (min δb δc)
  have hδ₁0 : 0 < δ₁ := lt_min hδa0 (lt_min hδb0 hδc0)
  have hδ₁1 : δ₁ ≤ 1 := (min_le_left _ _).trans hδa1
  have hsmall_δ₁ : M_c1 * δ₁ ^ ((((N + 1 : ℕ) : ℝ) / p) - 1) ≤ C₀ :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hδ₁0.le (min_le_left _ _) (by linarith)) hMc10).trans hδa
  set η := (N : ℝ) * T_c * δ₁ ^ ((1 : ℝ) / p) + M_c1 * δ₁ ^ ((((N + 1 : ℕ) : ℝ) / p) - 1)
  have hη0 : 0 ≤ η := by positivity
  have h2Nη : 2 * (N : ℝ) * η ≤ 1 / 2 := by
    have h1 : 2 * (N : ℝ) * ((N : ℝ) * T_c) * δ₁ ^ ((1 : ℝ) / p) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hδ₁0.le ((min_le_right _ _).trans (min_le_left _ _)) (by positivity))
        (by positivity)).trans hδb
    have h2 : 2 * (N : ℝ) * M_c1 * δ₁ ^ ((((N + 1 : ℕ) : ℝ) / p) - 1) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hδ₁0.le ((min_le_right _ _).trans (min_le_right _ _)) (by linarith))
        (by positivity)).trans hδc
    dsimp only [η]; linarith
  have h2η1 : 2 * η ≤ 1 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  set K_lin := 2 * (N : ℝ) * (2 * T_c) ^ p
  have hKlin_pos : 0 < K_lin := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h2Tc : 0 < 2 * T_c := by linarith
    exact mul_pos (mul_pos two_pos hNpos) (Real.rpow_pos_of_pos h2Tc p)
  set δX := δ₁ / (2 * K_lin)
  have hδX0 : 0 < δX := div_pos hδ₁0 (by linarith)
  refine ⟨δX, δ₁, hδX0, hδ₁0, hδ₁1, ?_⟩
  intro V hV a b s₀ T x y hx hy hode has₀ hs₀T hTb hωX_le
  have hωX_ctrl : IsControlOn (sigControl p N x) a b := isControlOn_sigControl hp hNp hx
  have hωZ_ctrl : IsControlOn (sigControl p N (augPath x y)) a b :=
    isControlOn_sigControl hp hNp (contDiff_augPath hx hy)
  have hstep : ∀ t, s₀ ≤ t → t ≤ T → sigControl p N (augPath x y) s₀ t ≤ δ₁ →
      sigControl p N (augPath x y) s₀ t ≤ K_lin * sigControl p N x s₀ t := by
    intro t hs₀t htT hωZt_le
    have hωZt1 : sigControl p N (augPath x y) s₀ t ≤ 1 := hωZt_le.trans hδ₁1
    have hωZt0 : 0 ≤ sigControl p N (augPath x y) s₀ t :=
      hωZ_ctrl.nonneg has₀ hs₀t (htT.trans hTb)
    have hsmall_t : M_c1 * (sigControl p N (augPath x y) s₀ t) ^
          ((((N + 1 : ℕ) : ℝ) / p) - 1) ≤ C₀ :=
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hωZt0 hωZt_le (by linarith)) hMc10).trans hsmall_δ₁
    let ω_eff : ℝ → ℝ → ℝ := fun u v ↦
      (2 * T_c) ^ p * sigControl p N x u v + (2 * η) * sigControl p N (augPath x y) u v
    have hω_eff : IsControlOn ω_eff s₀ t :=
      ((hωX_ctrl.restrict has₀ (htT.trans hTb)).smul (by positivity)).add
        ((hωZ_ctrl.restrict has₀ (htT.trans hTb)).smul (by positivity))
    have hbound_eff : ∀ k : Fin (N + 1), 1 ≤ k.1 →
        (pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v k) s₀ t) ^
          (p / (k.1 : ℝ)) ≤ ω_eff s₀ t := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkp : (k.1 : ℝ) ≤ p := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans hNp
      have hq1 : 1 ≤ p / (k.1 : ℝ) := (one_le_div hk_pos).mpr hkp
      have hq0 : 0 < p / (k.1 : ℝ) := zero_lt_one.trans_le hq1
      have hkp1 : (k.1 : ℝ) / p ≤ 1 := (div_le_one hp0).mpr hkp
      have hpt : ∀ u v, s₀ ≤ u → u ≤ v → v ≤ t →
          ‖smoothSignature N (augPath x y) u v k‖ ≤ (ω_eff u v) ^ ((k.1 : ℝ) / p) := by
        intro u v hu huv hv
        have hau : a ≤ u := has₀.trans hu
        have hvb : v ≤ b := hv.trans (htT.trans hTb)
        have hωZuv0 : 0 ≤ sigControl p N (augPath x y) u v := hωZ_ctrl.nonneg hau huv hvb
        have hωZuv_le_δ₁ : sigControl p N (augPath x y) u v ≤ δ₁ :=
          (hωZ_ctrl.mono_Icc has₀ hu huv hv (htT.trans hTb)).trans hωZt_le
        have hωZuv1 : sigControl p N (augPath x y) u v ≤ 1 := hωZuv_le_δ₁.trans hδ₁1
        have hωXuv0 : 0 ≤ sigControl p N x u v := hωX_ctrl.nonneg hau huv hvb
        have hco := norm_smoothSignature_sub_taylorFormApprox_le hp hN hNp hpN1 hV hord hγN hγ1
          hS₁0 hS₁ hx hy hode hωZ_ctrl has₀ hs₀t (htT.trans hTb) hωZt1
          (fun r s hr hrs hs l hl ↦ norm_smoothSignature_le_sigControl hp hNp
            (contDiff_augPath hx hy) (has₀.trans hr) hrs (hs.trans (htT.trans hTb)) l hl)
          hsmall_t hu huv hv k hk
        have hta := norm_taylorFormApprox_le hp hV hord hx hy hωZuv0 hωZuv1
          (fun l hl ↦ norm_smoothSignature_le_sigControl hp hNp hx hau huv hvb l hl)
          (fun l hl ↦ norm_smoothSignature_le_sigControl hp hNp (contDiff_augPath hx hy)
            hau huv hvb l hl) k hk
        have htri : ‖smoothSignature N (augPath x y) u v k‖ ≤
            ‖smoothSignature N (augPath x y) u v k - taylorFormApprox V x y N u v k‖ +
            ‖taylorFormApprox V x y N u v k‖ := by
          simpa only [sub_add_cancel] using norm_add_le
            (smoothSignature N (augPath x y) u v k - taylorFormApprox V x y N u v k)
            (taylorFormApprox V x y N u v k)
        have hr1 : (sigControl p N (augPath x y) u v) ^ (((k.1 + 1 : ℕ) : ℝ) / p) ≤
            δ₁ ^ ((1 : ℝ) / p) * (sigControl p N (augPath x y) u v) ^ ((k.1 : ℝ) / p) := by
          rcases hωZuv0.eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
          · rw [show (((k.1 + 1 : ℕ) : ℝ) / p) = (1 : ℝ) / p + (k.1 : ℝ) / p by push_cast; ring,
              Real.rpow_add hpos]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hpos.le hωZuv_le_δ₁ (by positivity))
              (Real.rpow_nonneg hpos.le _)
        have hr2 : (sigControl p N (augPath x y) u v) ^ (((N + 1 : ℕ) : ℝ) / p) ≤
            δ₁ ^ ((((N + 1 : ℕ) : ℝ) / p) - 1) *
              (sigControl p N (augPath x y) u v) ^ ((k.1 : ℝ) / p) := by
          rcases hωZuv0.eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
          · have hsplit : ((N + 1 : ℕ) : ℝ) / p =
                (((N + 1 : ℕ) : ℝ) / p - (k.1 : ℝ) / p) + (k.1 : ℝ) / p := by ring
            conv_lhs => rw [hsplit, Real.rpow_add hpos]
            have hexp : (((N + 1 : ℕ) : ℝ) / p) - 1 ≤
                ((N + 1 : ℕ) : ℝ) / p - (k.1 : ℝ) / p := by linarith
            have hle_exp : (sigControl p N (augPath x y) u v) ^
                  (((N + 1 : ℕ) : ℝ) / p - (k.1 : ℝ) / p) ≤
                (sigControl p N (augPath x y) u v) ^ ((((N + 1 : ℕ) : ℝ) / p) - 1) :=
              Real.rpow_le_rpow_of_exponent_ge hpos hωZuv1 hexp
            exact mul_le_mul_of_nonneg_right
              (hle_exp.trans (Real.rpow_le_rpow hpos.le hωZuv_le_δ₁ (sub_nonneg.mpr hθ1.le)))
              (Real.rpow_nonneg hpos.le _)
        have hsum_bd : ‖smoothSignature N (augPath x y) u v k‖ ≤
            T_c * (sigControl p N x u v) ^ ((k.1 : ℝ) / p) +
            η * (sigControl p N (augPath x y) u v) ^ ((k.1 : ℝ) / p) := by
          have h1 : (N : ℝ) * T_c *
              (sigControl p N (augPath x y) u v) ^ (((k.1 + 1 : ℕ) : ℝ) / p) ≤
              (N : ℝ) * T_c * δ₁ ^ ((1 : ℝ) / p) *
                (sigControl p N (augPath x y) u v) ^ ((k.1 : ℝ) / p) := by
            calc _ ≤ (N : ℝ) * T_c * (δ₁ ^ ((1 : ℝ) / p) *
                    (sigControl p N (augPath x y) u v) ^ ((k.1 : ℝ) / p)) :=
                  mul_le_mul_of_nonneg_left hr1 (by positivity)
              _ = _ := by ring
          have h2 : M_c1 * (sigControl p N (augPath x y) u v) ^ (((N + 1 : ℕ) : ℝ) / p) ≤
              M_c1 * δ₁ ^ ((((N + 1 : ℕ) : ℝ) / p) - 1) *
                (sigControl p N (augPath x y) u v) ^ ((k.1 : ℝ) / p) := by
            calc _ ≤ M_c1 * (δ₁ ^ ((((N + 1 : ℕ) : ℝ) / p) - 1) *
                    (sigControl p N (augPath x y) u v) ^ ((k.1 : ℝ) / p)) :=
                  mul_le_mul_of_nonneg_left hr2 hMc10
              _ = _ := by ring
          dsimp only [η, M_c1, C₀, T_c] at h1 h2 ⊢
          linarith
        have hpow_comb := add_le_rpow_sum_two
          (mul_nonneg hTc0 (Real.rpow_nonneg hωXuv0 ((k.1 : ℝ) / p)))
          (mul_nonneg hη0 (Real.rpow_nonneg hωZuv0 ((k.1 : ℝ) / p))) hq1
        have hq_inv : 1 / (p / (k.1 : ℝ)) = (k.1 : ℝ) / p := by field_simp
        rw [hq_inv] at hpow_comb
        have hA_term : (2 * (T_c * (sigControl p N x u v) ^ ((k.1 : ℝ) / p))) ^
            (p / (k.1 : ℝ)) ≤ (2 * T_c) ^ p * sigControl p N x u v := by
          rw [show 2 * (T_c * (sigControl p N x u v) ^ ((k.1 : ℝ) / p)) =
              (2 * T_c) * (sigControl p N x u v) ^ ((k.1 : ℝ) / p) by ring,
            Real.mul_rpow (by linarith) (Real.rpow_nonneg hωXuv0 _),
            ← Real.rpow_mul hωXuv0,
            show ((k.1 : ℝ) / p) * (p / (k.1 : ℝ)) = 1 by field_simp, Real.rpow_one]
          have hq_le_p : p / (k.1 : ℝ) ≤ p :=
            div_le_self (zero_le_one.trans hp) (by exact_mod_cast hk)
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hq_le_p) hωXuv0
        have hB_term : (2 * (η * (sigControl p N (augPath x y) u v) ^ ((k.1 : ℝ) / p))) ^
            (p / (k.1 : ℝ)) ≤ (2 * η) * sigControl p N (augPath x y) u v := by
          rw [show 2 * (η * (sigControl p N (augPath x y) u v) ^ ((k.1 : ℝ) / p)) =
              (2 * η) * (sigControl p N (augPath x y) u v) ^ ((k.1 : ℝ) / p) by ring,
            Real.mul_rpow (by linarith) (Real.rpow_nonneg hωZuv0 _),
            ← Real.rpow_mul hωZuv0,
            show ((k.1 : ℝ) / p) * (p / (k.1 : ℝ)) = 1 by field_simp, Real.rpow_one]
          have h2η_pow : (2 * η) ^ (p / (k.1 : ℝ)) ≤ 2 * η := by
            rcases (show 0 ≤ 2 * η by linarith).eq_or_lt with h0 | hpos
            · rw [← h0, Real.zero_rpow hq0.ne']
            · simpa using Real.rpow_le_rpow_of_exponent_ge hpos h2η1 hq1
          exact mul_le_mul_of_nonneg_right h2η_pow hωZuv0
        exact hsum_bd.trans (hpow_comb.trans (Real.rpow_le_rpow
          (add_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
          (add_le_add hA_term hB_term) (by positivity)))
      have hpvar := pVarOn_le_of_control hq0 zero_le_one hω_eff le_rfl hs₀t le_rfl
        (fun u v hu huv hv ↦ by
          simpa only [one_mul, show (p / (k.1 : ℝ))⁻¹ = (k.1 : ℝ) / p by field_simp] using
            hpt u v hu huv hv)
      rw [one_mul, show (p / (k.1 : ℝ))⁻¹ = (k.1 : ℝ) / p by field_simp] at hpvar
      calc (pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v k) s₀ t) ^
            (p / (k.1 : ℝ))
          ≤ ((ω_eff s₀ t) ^ ((k.1 : ℝ) / p)) ^ (p / (k.1 : ℝ)) :=
            Real.rpow_le_rpow (pVarOn_nonneg ..) hpvar hq0.le
        _ = ω_eff s₀ t := by
            rw [← Real.rpow_mul (hω_eff.nonneg le_rfl hs₀t le_rfl),
              show ((k.1 : ℝ) / p) * (p / (k.1 : ℝ)) = 1 by field_simp, Real.rpow_one]
    have hsum_ωZ : sigControl p N (augPath x y) s₀ t ≤ (N : ℝ) * ω_eff s₀ t := by
      unfold sigControl
      calc ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ 1 ≤ k.1),
            (pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v k) s₀ t) ^
              (p / (k.1 : ℝ))
          ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ 1 ≤ k.1), ω_eff s₀ t :=
            Finset.sum_le_sum fun k hk ↦ hbound_eff k (Finset.mem_filter.mp hk).2
        _ = (N : ℝ) * ω_eff s₀ t := by simp [card_pos_levels]
    have hlin : (N : ℝ) * ω_eff s₀ t ≤
        (N : ℝ) * (2 * T_c) ^ p * sigControl p N x s₀ t +
        (1 / 2) * sigControl p N (augPath x y) s₀ t := by
      dsimp only [ω_eff]
      have h2 := mul_le_mul_of_nonneg_right h2Nη hωZt0
      nlinarith
    dsimp only [K_lin]
    linarith
  by_contra hgt
  push Not at hgt
  have hcont : ContinuousOn (fun t ↦ sigControl p N (augPath x y) s₀ t) (Set.Icc s₀ T) :=
    (continuousOn_sigControl hp hNp (contDiff_augPath hx hy) has₀ (hs₀T.trans hTb)).mono
      (Set.Icc_subset_Icc_right hTb)
  have hmem : δ₁ ∈ Set.Icc (sigControl p N (augPath x y) s₀ s₀)
      (sigControl p N (augPath x y) s₀ T) := by
    rw [sigControl_self hp]
    exact ⟨hδ₁0.le, hgt.le⟩
  obtain ⟨tstar, htstar_mem, htstar_eq⟩ := intermediate_value_Icc hs₀T hcont hmem
  dsimp only at htstar_eq
  have h1 := hstep tstar htstar_mem.1 htstar_mem.2 htstar_eq.le
  rw [htstar_eq] at h1
  have h2 : sigControl p N x s₀ tstar ≤ δX :=
    (hωX_ctrl.mono_Icc has₀ le_rfl htstar_mem.1 htstar_mem.2 hTb).trans hωX_le
  have h3 : K_lin * sigControl p N x s₀ tstar ≤ δ₁ / 2 := by
    calc K_lin * sigControl p N x s₀ tstar ≤ K_lin * δX :=
          mul_le_mul_of_nonneg_left h2 hKlin_pos.le
      _ = δ₁ / 2 := by dsimp only [δX]; field_simp
  linarith

/-- **Single-path global a priori bound**: on every ball of radius $R \ge 0$ in
`GeometricPRoughPath`, the augmented signature $p$-variation and control of any classical $C^1$ RDE
solution on $[a, b]$ are uniformly bounded by constants depending only on $(d, e, p, \gamma, M,
R)$. -/
theorem pVarOn_augPath_global_le
    {p γ M R : ℝ} (hp : 1 ≤ p) (_hR : 0 ≤ R)
    (hord : lipGammaOrder γ = ⌊p⌋₊) (hγN : (⌊p⌋₊ : ℝ) < γ) (hγ1 : γ ≤ (⌊p⌋₊ : ℝ) + 1) :
    ∃ B_pvar B_ω : ℝ, 1 ≤ B_pvar ∧ 0 ≤ B_ω ∧
      ∀ (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (_hV : IsLipGamma γ M V)
        {a b : ℝ} (_hab : a ≤ b) {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ}
        (hx : ContDiff ℝ 1 x) (_hy : ContDiff ℝ 1 y)
        (_hode : ∀ r ∈ Set.Icc a b, deriv y r = V (y r) (deriv x r)),
        dist (smoothGeometricPRoughPath hp a b x hx) (trivialGeometricPRoughPath d hp a b) ≤ R →
        (∀ k : Fin (⌊p⌋₊ + 1), 1 ≤ k.1 →
          pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature ⌊p⌋₊ (augPath x y) u v k) a b ≤
            B_pvar) ∧
        sigControl p ⌊p⌋₊ (augPath x y) a b ≤ B_ω := by
  set N := ⌊p⌋₊
  have hN : 1 ≤ N := Nat.floor_pos.mpr hp
  have hNp : (N : ℝ) ≤ p := Nat.floor_le (zero_le_one.trans hp)
  have hpN1 : p < (N : ℝ) + 1 := Nat.lt_floor_add_one p
  obtain ⟨δX, δ₁, hδX0, _hδ₁0, hδ₁1, hloc⟩ :=
    sigControl_augPath_local_le (d := d) (e := e) (M := M) hp hN hNp hpN1 hord hγN hγ1
  set W_X : ℝ := (N : ℝ) * (max 1 R) ^ p
  set K_max : ℕ := ⌊W_X / δX⌋₊ + 1
  set B_pvar : ℝ := ((N + 1 : ℕ) : ℝ) ^ K_max
  set B_ω : ℝ := (N : ℝ) * B_pvar ^ p
  have hBpvar1 : 1 ≤ B_pvar := one_le_pow₀ (by exact_mod_cast Nat.succ_pos N)
  have hBω0 : 0 ≤ B_ω := by positivity
  refine ⟨B_pvar, B_ω, hBpvar1, hBω0, ?_⟩
  intro V hV a b hab x y hx hy hode hdist
  have hωX_ctrl : IsControlOn (sigControl p N x) a b := isControlOn_sigControl hp hNp hx
  have hωX_ab : sigControl p N x a b ≤ W_X := sigControl_le_of_dist_trivial hp hx hdist
  obtain ⟨K, t, hK_le, ht0, htl, ht_mono, ht_small⟩ :=
    exists_greedy_control_partition hωX_ctrl hab
      (fun s hs ↦ continuousOn_sigControl hp hNp hx hs.1 hs.2) hδX0
  have hK_max : K ≤ K_max := hK_le.trans (Nat.add_le_add_right
    (Nat.floor_mono (div_le_div_of_nonneg_right hωX_ab hδX0.le)) 1)
  have ht_mem : ∀ i : Fin (K + 1), t i ∈ Set.Icc a b := fun i ↦
    ⟨ht0 ▸ ht_mono (Fin.zero_le i), htl ▸ ht_mono (Fin.le_last i)⟩
  have hpiece : ∀ i : Fin K, ∀ k : Fin (N + 1), 1 ≤ k.1 →
      pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v k)
        (t i.castSucc) (t i.succ) ≤ 1 := by
    intro i k hk
    have hsmallZ : sigControl p N (augPath x y) (t i.castSucc) (t i.succ) ≤ δ₁ :=
      hloc V hV hx hy hode (ht_mem i.castSucc).1 (ht_mono (Fin.castSucc_le_succ i))
        (ht_mem i.succ).2 (ht_small i)
    have hsingle : (pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v k)
          (t i.castSucc) (t i.succ)) ^ (p / (k.1 : ℝ)) ≤
        sigControl p N (augPath x y) (t i.castSucc) (t i.succ) := by
      unfold sigControl
      exact Finset.single_le_sum
        (f := fun j : Fin (N + 1) ↦
          (pVarOn (p / (j.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v j)
            (t i.castSucc) (t i.succ)) ^ (p / (j.1 : ℝ)))
        (fun j _ ↦ Real.rpow_nonneg (pVarOn_nonneg ..) _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    have hterm : (pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v k)
          (t i.castSucc) (t i.succ)) ^ (p / (k.1 : ℝ)) ≤ 1 :=
      hsingle.trans (hsmallZ.trans hδ₁1)
    have hk_pos : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    calc pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v k)
          (t i.castSucc) (t i.succ)
        = ((pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v k)
            (t i.castSucc) (t i.succ)) ^ (p / (k.1 : ℝ))) ^ ((k.1 : ℝ) / p) := by
          rw [← Real.rpow_mul (pVarOn_nonneg ..),
            show (p / (k.1 : ℝ)) * ((k.1 : ℝ) / p) = 1 by field_simp, Real.rpow_one]
      _ ≤ 1 := Real.rpow_le_one (Real.rpow_nonneg (pVarOn_nonneg ..) _) hterm (by positivity)
  have hchen : ∀ u v w, a ≤ u → u ≤ b → a ≤ v → v ≤ b → a ≤ w → w ≤ b →
      tensorMul (smoothSignature N (augPath x y) u v) (smoothSignature N (augPath x y) v w) =
        smoothSignature N (augPath x y) u w :=
    fun u v w _ _ _ _ _ _ ↦ tensorMul_smoothSignature (contDiff_augPath hx hy) u v w
  have hZ0 : ∀ u v, a ≤ u → u ≤ b → a ≤ v → v ≤ b →
      smoothSignature N (augPath x y) u v 0 = fun _ ↦ 1 :=
    fun _ _ _ _ _ _ ↦ funext fun _ ↦ rfl
  have hfin : ∀ j : Fin (N + 1), 1 ≤ j.1 →
      ePVarOn (p / (j.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v j) a b ≠ ⊤ :=
    fun j hj ↦ ePVarOn_smoothSignature_ne_top hp (contDiff_augPath hx hy) hj
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)).trans hNp)
  have hind : ∀ r : ℕ, (hr : r ≤ K) → ∀ k : Fin (N + 1), 1 ≤ k.1 →
      pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v k)
        a (t ⟨r, Nat.lt_succ_of_le hr⟩) ≤ ((N + 1 : ℕ) : ℝ) ^ r := by
    intro r
    induction r with
    | zero =>
        intro _ k hk
        have hq : 0 < p / (k.1 : ℝ) :=
          div_pos (zero_lt_one.trans_le hp) (Nat.cast_pos.mpr (by omega))
        have hdiag : smoothSignature N (augPath x y) a a k = 0 := by
          funext w; rw [smoothSignature_apply]
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.1 ≠ 0)
          revert w; rw [hm]; intro w; exact smoothSignatureLevel_self_succ _ m a w
        change pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v k)
          a (t 0) ≤ _
        rw [ht0, pVarOn_self hq hdiag, pow_zero]
        exact zero_le_one
    | succ r ih =>
        intro hr k hk
        have hrK : r ≤ K := Nat.le_of_succ_le hr
        have hBr1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ r :=
          one_le_pow₀ (by exact_mod_cast Nat.succ_pos N)
        let idx : Fin K := ⟨r, hr⟩
        have htr_le : a ≤ t idx.castSucc := (ht_mem idx.castSucc).1
        have hstep_le : t idx.castSucc ≤ t idx.succ := ht_mono (Fin.castSucc_le_succ idx)
        have htr1_le : t idx.succ ≤ b := (ht_mem idx.succ).2
        have hkp : (k.1 : ℝ) ≤ p := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans hNp
        have hpatch := pVarOn_chen_patch hp hZ0 hchen hfin le_rfl htr_le hstep_le htr1_le hk hkp
        have h1 : pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v k)
            a (t idx.castSucc) ≤ ((N + 1 : ℕ) : ℝ) ^ r := ih hrK k hk
        have h2 : pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v k)
            (t idx.castSucc) (t idx.succ) ≤ 1 := hpiece idx k hk
        have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin (k.1 + 1) ↦ 1 ≤ j.1 ∧ j.1 < k.1),
            pVarOn (p / (j.1 : ℝ))
              (fun u v ↦ smoothSignature N (augPath x y) u v ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩)
              a (t idx.castSucc) *
            pVarOn (p / ((k.1 - j.1 : ℕ) : ℝ))
              (fun u v ↦ smoothSignature N (augPath x y) u v
                ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩)
              (t idx.castSucc) (t idx.succ) ≤
            (N - 1 : ℝ) * ((N + 1 : ℕ) : ℝ) ^ r := by
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin (k.1 + 1) ↦ 1 ≤ j.1 ∧ j.1 < k.1), _
              ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (k.1 + 1) ↦ 1 ≤ j.1 ∧ j.1 < k.1),
                  ((N + 1 : ℕ) : ℝ) ^ r := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hj' := (Finset.mem_filter.mp hj).2
                have ha1 := ih hrK ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩ hj'.1
                have hb1 := hpiece idx ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
                  (by dsimp; omega)
                exact (mul_le_mul ha1 hb1 (pVarOn_nonneg ..) (by positivity)).trans_eq (mul_one _)
            _ = ((Finset.univ.filter
                  (fun j : Fin (k.1 + 1) ↦ 1 ≤ j.1 ∧ j.1 < k.1)).card : ℝ) *
                  ((N + 1 : ℕ) : ℝ) ^ r := by simp
            _ ≤ ((N - 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ r := by
                have hsub : Finset.univ.filter (fun j : Fin (k.1 + 1) ↦ 1 ≤ j.1 ∧ j.1 < k.1) ⊆
                    (Finset.univ.erase (0 : Fin (k.1 + 1))).erase (Fin.last k.1) := by
                  intro j hj
                  have hj' := (Finset.mem_filter.mp hj).2
                  simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
                    Fin.val_zero, Fin.val_last]
                  omega
                have hcard : (Finset.univ.filter
                    (fun j : Fin (k.1 + 1) ↦ 1 ≤ j.1 ∧ j.1 < k.1)).card ≤ N - 1 := by
                  have h1 := Finset.card_le_card hsub
                  have hmem : Fin.last k.1 ∈ (Finset.univ : Finset (Fin (k.1 + 1))).erase 0 := by
                    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
                      Fin.val_last, Fin.val_zero]; omega
                  rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
                    Finset.card_fin] at h1
                  have := k.2; omega
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            _ = (N - 1 : ℝ) * ((N + 1 : ℕ) : ℝ) ^ r := by
                rw [Nat.cast_sub hN, Nat.cast_one]
        have hstep_fin : pVarOn (p / (k.1 : ℝ))
            (fun u v ↦ smoothSignature N (augPath x y) u v k) a (t idx.succ) ≤
            ((N + 1 : ℕ) : ℝ) ^ (r + 1) := by
          calc pVarOn (p / (k.1 : ℝ))
                (fun u v ↦ smoothSignature N (augPath x y) u v k) a (t idx.succ)
              ≤ ((N + 1 : ℕ) : ℝ) ^ r + 1 + (N - 1 : ℝ) * ((N + 1 : ℕ) : ℝ) ^ r := by linarith
            _ ≤ ((N + 1 : ℕ) : ℝ) ^ r + ((N + 1 : ℕ) : ℝ) ^ r +
                (N - 1 : ℝ) * ((N + 1 : ℕ) : ℝ) ^ r := by linarith
            _ = ((N + 1 : ℕ) : ℝ) ^ (r + 1) := by rw [pow_succ]; push_cast; ring
        exact hstep_fin
  have hpvar_ab : ∀ k : Fin (N + 1), 1 ≤ k.1 →
      pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v k) a b ≤ B_pvar := by
    intro k hk
    have h1 := hind K le_rfl k hk
    have hlast : (⟨K, Nat.lt_succ_of_le le_rfl⟩ : Fin (K + 1)) = Fin.last K := rfl
    rw [hlast, htl] at h1
    exact h1.trans (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos N) hK_max)
  refine ⟨hpvar_ab, ?_⟩
  unfold sigControl
  calc ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ 1 ≤ k.1),
        (pVarOn (p / (k.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x y) u v k) a b) ^
          (p / (k.1 : ℝ))
      ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ 1 ≤ k.1), B_pvar ^ p := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
        have hq : 0 < p / (k.1 : ℝ) :=
          div_pos (zero_lt_one.trans_le hp) (Nat.cast_pos.mpr (by omega))
        have hq_le : p / (k.1 : ℝ) ≤ p :=
          div_le_self (zero_le_one.trans hp) (by exact_mod_cast hk1)
        exact (Real.rpow_le_rpow (pVarOn_nonneg ..) (hpvar_ab k hk1) hq.le).trans
          (Real.rpow_le_rpow_of_exponent_le hBpvar1 hq_le)
    _ = B_ω := by simp [B_ω, card_pos_levels]

end SinglePathBootstrap

end ProbabilityTheory

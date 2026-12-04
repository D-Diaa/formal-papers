module

public import PaperLib.Geometry.Group.HyperbolicBoundaryAction
public import PaperLib.Geometry.Metric.HyperbolicIsometry
public import PaperLib.Geometry.Metric.LocalQuasiGeodesic
public import PaperLib.Topology.MetricSpace.GromovBoundary.Compactification
public import PaperLib.Topology.MetricSpace.GromovBoundary.QuasiGeodesicRay
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Thin Hyperbolic Isometries and Local-to-Global Thinness

This file constructs attracting and repelling Gromov boundary fixed points for loxodromic
isometries, defines thin elliptic and thin loxodromic isometries, proves displacement and
quasi-convexity bounds outside approximate fixed sets, establishes local-to-global thinness
criteria for elliptic and loxodromic isometries, and provides explicit positive and negative
witnesses on $\mathbb{R}$. All results are proved under standard Lean axioms.
-/

public section

namespace Metric

open scoped ENNReal Metric.IsometryAction

/-! ### 1. Boundary Fixed Points and Thin Isometry Definitions -/

section BoundaryFixedPoints

variable {X : Type*} [PseudoMetricSpace X]

private lemma gromovProduct_sub_basepoint_le' (o₁ o₂ x y : X) :
    gromovProduct o₁ x y - gromovProduct o₂ x y ≤ dist o₁ o₂ := by
  rw [gromovProduct_eq, gromovProduct_eq]
  have h1 := dist_triangle o₁ o₂ x
  have h2 := dist_triangle o₁ o₂ y
  linarith

private lemma gromovProduct_sub_left_le' (o x₁ x₂ y : X) :
    gromovProduct o x₁ y - gromovProduct o x₂ y ≤ dist x₁ x₂ := by
  rw [gromovProduct_eq, gromovProduct_eq]
  have h1 := dist_triangle o x₂ x₁
  have h2 := dist_triangle x₂ x₁ y
  rw [dist_comm x₂ x₁] at h1 h2
  linarith

private lemma gromovProduct_sub_right_le' (o x y₁ y₂ : X) :
    gromovProduct o x y₁ - gromovProduct o x y₂ ≤ dist y₁ y₂ := by
  rw [gromovProduct_comm o x y₁, gromovProduct_comm o x y₂]
  exact gromovProduct_sub_left_le' o y₁ y₂ x

private lemma two_step_gromovProduct_bound {δ ε : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (g : X ≃ᵢ X) (o : X) (hε : 0 < ε)
    (h2step : 2 * δ + ε ≤ dist o ((g ^ 2) o) - dist o (g o))
    (hstep : ∀ n : ℕ, ε ≤ dist o ((g ^ (n + 1)) o) - dist o ((g ^ n) o)) :
    (∀ j : ℕ, (j : ℝ) * ε ≤ dist o ((g ^ j) o)) ∧
      (∀ j : ℕ, 1 ≤ j →
        gromovProduct (g o) o ((g ^ j) o) ≤ (dist o (g o) - ε) / 2) := by
  have hlin : ∀ j : ℕ, (j : ℝ) * ε ≤ dist o ((g ^ j) o) := fun j ↦ by
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [hstep m]
  refine ⟨hlin, fun j hj ↦ ?_⟩
  rcases eq_or_lt_of_le hj with rfl | hgt1
  · rw [pow_one, gromovProduct_self_right, le_div_iff₀ zero_lt_two, zero_mul, sub_nonneg]
    have htri := dist_triangle o (g o) ((g ^ 2) o)
    have hsq : dist (g o) ((g ^ 2) o) = dist o (g o) := by
      rw [sq, IsometryEquiv.mul_apply, g.dist_eq]
    linarith [hδ.nonneg]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 2 := ⟨j - 2, (Nat.sub_add_cancel hgt1).symm⟩
    have hsq : dist (g o) ((g ^ 2) o) = dist o (g o) := by
      rw [sq, IsometryEquiv.mul_apply, g.dist_eq]
    have h1 : dist (g o) ((g ^ (m + 2)) o) = dist o ((g ^ (m + 1)) o) := by
      rw [pow_succ', IsometryEquiv.mul_apply, g.dist_eq]
    have h3 : dist ((g ^ (m + 2)) o) ((g ^ 2) o) = dist o ((g ^ m) o) := by
      rw [show (g ^ (m + 2)) o = (g ^ 2) ((g ^ m) o) by
        rw [← IsometryEquiv.mul_apply, ← pow_add, add_comm 2 m], (g ^ 2).dist_eq, dist_comm]
    have h0n : 2 * gromovProduct (g o) o ((g ^ (m + 2)) o) =
        dist o (g o) + dist o ((g ^ (m + 1)) o) - dist o ((g ^ (m + 2)) o) := by
      rw [gromovProduct_eq, dist_comm (g o) o, h1]; ring
    have hn2 : 2 * gromovProduct (g o) ((g ^ (m + 2)) o) ((g ^ 2) o) =
        dist o ((g ^ (m + 1)) o) + dist o (g o) - dist o ((g ^ m) o) := by
      rw [gromovProduct_eq, h1, hsq, h3]; ring
    have hgp := hδ.le_gromovProduct (g o) o ((g ^ (m + 2)) o) ((g ^ 2) o)
    have h02 : 2 * gromovProduct (g o) o ((g ^ 2) o) =
        2 * dist o (g o) - dist o ((g ^ 2) o) := by
      rw [gromovProduct_eq, dist_comm (g o) o, hsq]; ring
    have hB_gt : (dist o (g o) - ε) / 2 <
        gromovProduct (g o) ((g ^ (m + 2)) o) ((g ^ 2) o) := by
      have hm := hstep m
      linarith
    have hA_le : gromovProduct (g o) o ((g ^ (m + 2)) o) ≤
        gromovProduct (g o) o ((g ^ 2) o) + δ := by
      rcases min_le_iff.mp (sub_le_iff_le_add.mp hgp) with hA | hB
      · exact hA
      · exfalso; linarith
    linarith

private lemma two_step_gromovProduct_cross {δ ε : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (g : X ≃ᵢ X) (o : X) (hε : 2 * δ < ε)
    (hgt : dist o ((g ^ 2) o) = dist o (g o) + 2 * δ + ε) :
    (∀ j : ℕ, (j : ℝ) * ε ≤ dist o ((g ^ j) o)) ∧
      (∀ m n : ℕ, m ≤ n →
        (m : ℝ) * ε - dist o (g o) - δ ≤ gromovProduct o ((g ^ m) o) ((g ^ n) o)) ∧
      (∀ m n : ℕ, 1 ≤ n →
        gromovProduct o ((g⁻¹ ^ m) o) ((g ^ n) o) ≤
          (3 / 2) * dist o (g o) - ε / 2 + δ) := by
  have hε_pos : 0 < ε := by linarith [hδ.nonneg]
  have hstep_fn : ∀ (f : X ≃ᵢ X),
      dist o ((f ^ 2) o) = dist o (f o) + 2 * δ + ε →
      ∀ n : ℕ, ε ≤ dist o ((f ^ (n + 1)) o) - dist o ((f ^ n) o) := fun f hf n ↦ by
    induction n with
    | zero =>
      simp only [pow_zero, IsometryEquiv.coe_one, id_eq, dist_self, sub_zero, Nat.zero_add,
        pow_one]
      have hsq : dist (f o) ((f ^ 2) o) = dist o (f o) := by
        rw [sq, IsometryEquiv.mul_apply, f.dist_eq]
      linarith [dist_triangle o (f o) ((f ^ 2) o), hδ.nonneg]
    | succ m _ =>
      have hsq : dist (f o) ((f ^ 2) o) = dist o (f o) := by
        rw [sq, IsometryEquiv.mul_apply, f.dist_eq]
      have h1 : dist (f o) ((f ^ (m + 2)) o) = dist o ((f ^ (m + 1)) o) := by
        rw [pow_succ', IsometryEquiv.mul_apply, f.dist_eq]
      have h3 : dist ((f ^ (m + 2)) o) ((f ^ 2) o) = dist o ((f ^ m) o) := by
        rw [show (f ^ (m + 2)) o = (f ^ 2) ((f ^ m) o) by
          rw [← IsometryEquiv.mul_apply, ← pow_add, add_comm 2 m], (f ^ 2).dist_eq, dist_comm]
      have h02 : 2 * gromovProduct (f o) o ((f ^ 2) o) = dist o (f o) - 2 * δ - ε := by
        rw [gromovProduct_eq, dist_comm (f o) o, hsq, hf]; ring
      have h0n : 2 * gromovProduct (f o) o ((f ^ (m + 2)) o) =
          dist o (f o) + dist o ((f ^ (m + 1)) o) - dist o ((f ^ (m + 2)) o) := by
        rw [gromovProduct_eq, dist_comm (f o) o, h1]; ring
      have hn2 : 2 * gromovProduct (f o) ((f ^ (m + 2)) o) ((f ^ 2) o) =
          dist o ((f ^ (m + 1)) o) + dist o (f o) - dist o ((f ^ m) o) := by
        rw [gromovProduct_eq, h1, hsq, h3]; ring
      have hgp := hδ.le_gromovProduct (f o) o ((f ^ (m + 2)) o) ((f ^ 2) o)
      rcases min_le_iff.mp (sub_le_iff_le_add.mp hgp) with hA | hB
      · have : 2 * gromovProduct (f o) o ((f ^ (m + 2)) o) ≤
            2 * gromovProduct (f o) o ((f ^ 2) o) + 2 * δ := by linarith
        linarith
      · exfalso
        have : 2 * gromovProduct (f o) ((f ^ (m + 2)) o) ((f ^ 2) o) ≤
            2 * gromovProduct (f o) o ((f ^ 2) o) + 2 * δ := by linarith
        linarith
  have hinv_eq : dist o (g⁻¹ o) = dist o (g o) := by
    rw [← g.dist_eq o (g⁻¹ o), show g (g⁻¹ o) = o by
      rw [← IsometryEquiv.mul_apply, mul_inv_cancel, IsometryEquiv.coe_one, id_eq], dist_comm]
  have hinv_sq : dist o ((g⁻¹ ^ 2) o) = dist o ((g ^ 2) o) := by
    rw [← (g ^ 2).dist_eq o ((g⁻¹ ^ 2) o), ← IsometryEquiv.mul_apply, inv_pow,
      mul_inv_cancel, IsometryEquiv.coe_one, id_eq, dist_comm]
  obtain ⟨hg_lin, hg_gp⟩ := two_step_gromovProduct_bound hδ g o hε_pos
    (by linarith) (hstep_fn g hgt)
  obtain ⟨_, hginv_gp⟩ := two_step_gromovProduct_bound hδ g⁻¹ o hε_pos
    (by rw [hinv_sq, hinv_eq, hgt]; linarith) (hstep_fn g⁻¹ (by rw [hinv_sq, hinv_eq, hgt]))
  have hcross_go : ∀ m j : ℕ, 1 ≤ j →
      gromovProduct (g o) ((g⁻¹ ^ m) o) ((g ^ j) o) ≤ (dist o (g o) - ε) / 2 + δ := by
    intro m j hj
    have h1 : gromovProduct (g⁻¹ o) o ((g⁻¹ ^ (m + 1)) o) ≤ (dist o (g o) - ε) / 2 := by
      simpa only [hinv_eq] using hginv_gp (m + 1) (Nat.succ_pos m)
    have h1' : gromovProduct o (g o) ((g⁻¹ ^ m) o) ≤ (dist o (g o) - ε) / 2 := by
      have hiso := g.gromovProduct_eq (g⁻¹ o) o ((g⁻¹ ^ (m + 1)) o)
      have hgginv : g (g⁻¹ o) = o := by
        rw [← IsometryEquiv.mul_apply, mul_inv_cancel, IsometryEquiv.coe_one, id_eq]
      have hgpow : g ((g⁻¹ ^ (m + 1)) o) = (g⁻¹ ^ m) o := by
        rw [pow_succ', ← IsometryEquiv.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hgginv, hgpow] at hiso
      linarith
    have hlo : (dist o (g o) + ε) / 2 ≤ gromovProduct (g o) ((g⁻¹ ^ m) o) o := by
      rw [gromovProduct_comm (g o) ((g⁻¹ ^ m) o) o]
      have hsum := gromovProduct_add_gromovProduct₁₂ o (g o) ((g⁻¹ ^ m) o)
      linarith
    have hhyp := hδ.le_gromovProduct (g o) ((g ^ j) o) ((g⁻¹ ^ m) o) o
    have hj' : gromovProduct (g o) ((g ^ j) o) o ≤ (dist o (g o) - ε) / 2 := by
      rw [gromovProduct_comm (g o) ((g ^ j) o) o]; exact hg_gp j hj
    rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
    · rw [gromovProduct_comm] at hA; linarith
    · exfalso; linarith
  refine ⟨hg_lin, fun m n hmn ↦ ?_, fun m n hn ↦ ?_⟩
  · rcases eq_or_lt_of_le hmn with rfl | hlt
    · rw [gromovProduct_self]
      have h0 : 0 ≤ dist o (g o) := dist_nonneg
      linarith [hg_lin m, hδ.nonneg]
    · rcases m with _ | k
      · simp only [pow_zero, IsometryEquiv.coe_one, id_eq, gromovProduct_self_left,
          CharP.cast_eq_zero, zero_mul, zero_sub]
        linarith [dist_nonneg (x := o) (y := g o), hδ.nonneg]
      · have hcr := hcross_go k (n - k) (by omega)
        have hiso := (g ^ k).gromovProduct_eq (g o) ((g⁻¹ ^ k) o) ((g ^ (n - k)) o)
        have ha : (g ^ k) (g o) = (g ^ (k + 1)) o := by
          rw [← IsometryEquiv.mul_apply, ← pow_succ]
        have hb : (g ^ k) ((g⁻¹ ^ k) o) = o := by
          rw [← IsometryEquiv.mul_apply, inv_pow, mul_inv_cancel, IsometryEquiv.coe_one, id_eq]
        have hc : (g ^ k) ((g ^ (n - k)) o) = (g ^ n) o := by
          rw [← IsometryEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega : k ≤ n)]
        rw [ha, hb, hc] at hiso
        have hsum := gromovProduct_add_gromovProduct₁₂ o ((g ^ (k + 1)) o) ((g ^ n) o)
        have hk1 := hg_lin (k + 1)
        have h0 : 0 ≤ dist o (g o) := dist_nonneg
        linarith
  · have hcr := hcross_go m n hn
    have hdiff := gromovProduct_sub_basepoint_le' o (g o) ((g⁻¹ ^ m) o) ((g ^ n) o)
    have h0 : 0 ≤ dist o (g o) := dist_nonneg
    linarith

private lemma exists_good_pow_of_isLoxodromicIsometry (δ : ℝ)
    {γ : X ≃ᵢ X} (hγ : IsLoxodromicIsometry γ) (o : X) :
    ∃ (N : ℕ) (ε : ℝ), 1 ≤ N ∧ 2 * δ < ε ∧
      dist o (((γ ^ N) ^ 2) o) = dist o ((γ ^ N) o) + 2 * δ + ε := by
  obtain ⟨x₀, hx₀⟩ := hγ
  let τ : ℝ := isometryStableTranslationLength γ o
  have hτ : 0 < τ := by
    dsimp only [τ]
    rw [isometryStableTranslationLength_eq_of_points γ o x₀]
    exact hx₀
  obtain ⟨_, ⟨N₀, rfl⟩, hN₀⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
    (show τ < (4 / 3) * τ by linarith)
  dsimp only at hN₀
  let M₀ : ℕ := N₀ + 1
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N₀)
  have hM₀_lt : dist o ((γ ^ M₀) o) < (4 / 3) * (M₀ : ℝ) * τ := by
    have h1 := (div_lt_iff₀ hM₀_pos).mp hN₀
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((4 * δ + 2) / ((2 / 3) * (M₀ : ℝ) * τ))
  let k' : ℕ := max k 1
  have hk'_pos : 0 < k' := Nat.succ_le_iff.mp (le_max_right k 1)
  have hk'_ge : (k : ℝ) ≤ (k' : ℝ) := Nat.cast_le.mpr (le_max_left k 1)
  let N : ℕ := k' * M₀
  have hN_ge : 1 ≤ N := Nat.mul_pos hk'_pos (Nat.succ_pos N₀)
  have hup : dist o ((γ ^ N) o) < (4 / 3) * (N : ℝ) * τ := by
    have hsub := MulAction.dist_pow_smul_le_mul_dist o (γ ^ M₀) k'
    have hpow : ((γ ^ M₀) ^ k') o = (γ ^ N) o := by
      rw [← pow_mul, mul_comm M₀ k']
    change dist o (((γ ^ M₀) ^ k') o) ≤ (k' : ℝ) * dist o ((γ ^ M₀) o) at hsub
    rw [hpow] at hsub
    have hk'R : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'_pos
    have hmul : (k' : ℝ) * dist o ((γ ^ M₀) o) < (k' : ℝ) * ((4 / 3) * (M₀ : ℝ) * τ) :=
      mul_lt_mul_of_pos_left hM₀_lt hk'R
    have hcast : (N : ℝ) = (k' : ℝ) * (M₀ : ℝ) := Nat.cast_mul k' M₀
    rw [hcast]
    nlinarith
  have hlo : 2 * (N : ℝ) * τ ≤ dist o (((γ ^ N) ^ 2) o) := by
    have hpow : ((γ ^ N) ^ 2) o = (γ ^ (2 * N)) o := by
      rw [← pow_mul, mul_comm N 2]
    have hmul := mul_isometryStableTranslationLength_le_dist_pow γ o (2 * N)
    rw [hpow]
    have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    change ((2 * N : ℕ) : ℝ) * τ ≤ dist o ((γ ^ (2 * N)) o) at hmul
    rw [hcast] at hmul
    exact hmul
  have hden : 0 < (2 / 3) * (M₀ : ℝ) * τ := by positivity
  have hgap : 4 * δ + 2 < (2 / 3) * (N : ℝ) * τ := by
    have h1 : 4 * δ + 2 < (k : ℝ) * ((2 / 3) * (M₀ : ℝ) * τ) := (div_lt_iff₀ hden).mp hk
    have h2 : (k : ℝ) * ((2 / 3) * (M₀ : ℝ) * τ) ≤ (k' : ℝ) * ((2 / 3) * (M₀ : ℝ) * τ) :=
      mul_le_mul_of_nonneg_right hk'_ge hden.le
    have hcast : (N : ℝ) = (k' : ℝ) * (M₀ : ℝ) := Nat.cast_mul k' M₀
    rw [hcast]
    nlinarith
  refine ⟨N, dist o (((γ ^ N) ^ 2) o) - dist o ((γ ^ N) o) - 2 * δ, hN_ge, ?_, ?_⟩
  · linarith
  · ring

/-- The forward cyclic orbit $n \mapsto \gamma^n o$ of a loxodromic isometry is Gromov-convergent
for any basepoint $o \in X$. -/
theorem IsLoxodromicIsometry.isGromovSeq_pow [IsGromovHyperbolic X]
    {γ : X ≃ᵢ X} (hγ : IsLoxodromicIsometry γ) (o : X) :
    IsGromovSeq o (fun n : ℕ ↦ (γ ^ n) o) := by
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨N, ε, hN_ge, hε, hgt⟩ := exists_good_pow_of_isLoxodromicIsometry δ hγ o
  have hε_pos : 0 < ε := by linarith [hδ.nonneg]
  have hN_pos : 0 < N := hN_ge
  obtain ⟨_, hg_gp, _⟩ := two_step_gromovProduct_cross hδ (γ ^ N) o hε hgt
  have hrem : ∀ p : ℕ, dist ((γ ^ p) o) (((γ ^ N) ^ (p / N)) o) ≤
      (N : ℝ) * dist o (γ o) := fun p ↦ by
    have hiso : dist ((γ ^ p) o) (((γ ^ N) ^ (p / N)) o) = dist ((γ ^ (p % N)) o) o := by
      have h1 : (γ ^ p) o = ((γ ^ N) ^ (p / N)) ((γ ^ (p % N)) o) := by
        rw [← IsometryEquiv.mul_apply, ← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [h1]
      exact ((γ ^ N) ^ (p / N)).dist_eq ((γ ^ (p % N)) o) o
    rw [hiso, dist_comm]
    have hsub : dist o ((γ ^ (p % N)) o) ≤ ((p % N : ℕ) : ℝ) * dist o (γ o) :=
      MulAction.dist_pow_smul_le_mul_dist o γ (p % N)
    have hmod : ((p % N : ℕ) : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr (Nat.mod_lt p hN_pos).le
    exact hsub.trans (mul_le_mul_of_nonneg_right hmod dist_nonneg)
  intro M
  let C : ℝ := dist o ((γ ^ N) o) + δ + 2 * (N : ℝ) * dist o (γ o)
  obtain ⟨K, hK⟩ := exists_nat_ge ((M + C) / ε)
  refine ⟨K * N, fun p hp q hq ↦ ?_⟩
  wlog hpq : p ≤ q generalizing p q
  · rw [gromovProduct_comm]; exact this q hq p hp (le_of_not_ge hpq)
  have hab : p / N ≤ q / N := Nat.div_le_div_right hpq
  have ha_ge : K ≤ p / N := (Nat.le_div_iff_mul_le hN_pos).mpr hp
  have hgp_ab := hg_gp (p / N) (q / N) hab
  have hdiff1 := gromovProduct_sub_left_le' o (((γ ^ N) ^ (p / N)) o) ((γ ^ p) o)
    (((γ ^ N) ^ (q / N)) o)
  have hdiff2 := gromovProduct_sub_right_le' o ((γ ^ p) o) (((γ ^ N) ^ (q / N)) o) ((γ ^ q) o)
  rw [dist_comm (((γ ^ N) ^ (p / N)) o) ((γ ^ p) o)] at hdiff1
  rw [dist_comm (((γ ^ N) ^ (q / N)) o) ((γ ^ q) o)] at hdiff2
  have hK_le : M + C ≤ ((p / N : ℕ) : ℝ) * ε :=
    (div_le_iff₀ hε_pos).mp (hK.trans (Nat.cast_le.mpr ha_ge))
  have hrp := hrem p
  have hrq := hrem q
  dsimp only [C] at hK_le
  linarith

/-- Attracting boundary fixed point $\gamma^+ \in \partial_\infty X$ of a loxodromic isometry
$\gamma : X \simeqᵢ X$ relative to basepoint $o \in X$. -/
@[expose]
noncomputable def posFixPoint [IsGromovHyperbolic X]
    (γ : X ≃ᵢ X) (hγ : IsLoxodromicIsometry γ) (o : X) : GromovBoundary o :=
  GromovBoundary.mk (fun n : ℕ ↦ (γ ^ n) o) (hγ.isGromovSeq_pow o)

/-- Repelling boundary fixed point $\gamma^- \in \partial_\infty X$ of a loxodromic isometry
$\gamma : X \simeqᵢ X$ relative to basepoint $o \in X$. -/
@[expose]
noncomputable def negFixPoint [IsGromovHyperbolic X]
    (γ : X ≃ᵢ X) (hγ : IsLoxodromicIsometry γ) (o : X) : GromovBoundary o :=
  posFixPoint γ⁻¹ hγ.inv o

/-- Equational unfolding of `Metric.posFixPoint`. -/
theorem posFixPoint_def [IsGromovHyperbolic X]
    (γ : X ≃ᵢ X) (hγ : IsLoxodromicIsometry γ) (o : X) :
    posFixPoint γ hγ o = GromovBoundary.mk (fun n : ℕ ↦ (γ ^ n) o) (hγ.isGromovSeq_pow o) := rfl

/-- Equational unfolding of `Metric.negFixPoint`. -/
theorem negFixPoint_def [IsGromovHyperbolic X]
    (γ : X ≃ᵢ X) (hγ : IsLoxodromicIsometry γ) (o : X) :
    negFixPoint γ hγ o = posFixPoint γ⁻¹ hγ.inv o := rfl

/-- Attracting fixed point of $\gamma^{-1}$ equals repelling fixed point of $\gamma$. -/
@[simp]
theorem posFixPoint_inv [IsGromovHyperbolic X]
    (γ : X ≃ᵢ X) (hγ : IsLoxodromicIsometry γ) (o : X) :
    posFixPoint γ⁻¹ hγ.inv o = negFixPoint γ hγ o := rfl

/-- Repelling fixed point of $\gamma^{-1}$ equals attracting fixed point of $\gamma$. -/
@[simp]
theorem negFixPoint_inv [IsGromovHyperbolic X]
    (γ : X ≃ᵢ X) (hγ : IsLoxodromicIsometry γ) (o : X) :
    negFixPoint γ⁻¹ hγ.inv o = posFixPoint γ hγ o := by
  rw [negFixPoint_def, posFixPoint_def, posFixPoint_def]
  simp only [inv_inv]

/-- Agreement of `Metric.posFixPoint` with `MulAction.IsLoxodromic.posFix` when `X` is geodesic. -/
theorem posFixPoint_eq_mulAction_posFix [TauCeti.IsGeodesicSpace X] [IsGromovHyperbolic X]
    (γ : X ≃ᵢ X) (hγ : IsLoxodromicIsometry γ) (o : X) :
    posFixPoint γ hγ o = MulAction.IsLoxodromic.posFix (G := X ≃ᵢ X) hγ o := rfl

/-- Agreement of `Metric.negFixPoint` with `MulAction.IsLoxodromic.negFix` when `X` is geodesic. -/
theorem negFixPoint_eq_mulAction_negFix [TauCeti.IsGeodesicSpace X] [IsGromovHyperbolic X]
    (γ : X ≃ᵢ X) (hγ : IsLoxodromicIsometry γ) (o : X) :
    negFixPoint γ hγ o = MulAction.IsLoxodromic.negFix (G := X ≃ᵢ X) hγ o := rfl

/-- Forward iterates $\gamma^n o$ converge to $\gamma^+$ in `GromovCompactification o`. -/
theorem tendsto_pow_apply_posFixPoint [IsGromovHyperbolic X]
    (γ : X ≃ᵢ X) (hγ : IsLoxodromicIsometry γ) (o : X) :
    Filter.Tendsto (fun n : ℕ ↦ GromovCompactification.inl o ((γ ^ n) o))
      Filter.atTop (nhds (GromovCompactification.inr o (posFixPoint γ hγ o))) :=
  tendsto_inl_mk (hγ.isGromovSeq_pow o)

/-- Backward iterates $\gamma^{-n} o$ converge to $\gamma^-$ in `GromovCompactification o`. -/
theorem tendsto_inv_pow_apply_negFixPoint [IsGromovHyperbolic X]
    (γ : X ≃ᵢ X) (hγ : IsLoxodromicIsometry γ) (o : X) :
    Filter.Tendsto (fun n : ℕ ↦ GromovCompactification.inl o ((γ⁻¹ ^ n) o))
      Filter.atTop (nhds (GromovCompactification.inr o (negFixPoint γ hγ o))) :=
  tendsto_pow_apply_posFixPoint γ⁻¹ hγ.inv o

/-- Attracting and repelling boundary fixed points of a loxodromic isometry are distinct:
$\gamma^+ \ne \gamma^-$. -/
theorem posFixPoint_ne_negFixPoint [IsGromovHyperbolic X]
    (γ : X ≃ᵢ X) (hγ : IsLoxodromicIsometry γ) (o : X) :
    posFixPoint γ hγ o ≠ negFixPoint γ hγ o := by
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨N, ε, hN_ge, hε, hgt⟩ := exists_good_pow_of_isLoxodromicIsometry δ hγ o
  have hN_pos : 0 < N := hN_ge
  obtain ⟨_, _, hcross⟩ := two_step_gromovProduct_cross hδ (γ ^ N) o hε hgt
  have hrem_pos : ∀ p : ℕ, dist ((γ ^ p) o) (((γ ^ N) ^ (p / N)) o) ≤
      (N : ℝ) * dist o (γ o) := fun p ↦ by
    have hiso : dist ((γ ^ p) o) (((γ ^ N) ^ (p / N)) o) = dist ((γ ^ (p % N)) o) o := by
      have h1 : (γ ^ p) o = ((γ ^ N) ^ (p / N)) ((γ ^ (p % N)) o) := by
        rw [← IsometryEquiv.mul_apply, ← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [h1]
      exact ((γ ^ N) ^ (p / N)).dist_eq ((γ ^ (p % N)) o) o
    rw [hiso, dist_comm]
    exact (MulAction.dist_pow_smul_le_mul_dist o γ (p % N)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt p hN_pos).le) dist_nonneg)
  have hrem_neg : ∀ p : ℕ, dist ((γ⁻¹ ^ p) o) (((γ ^ N)⁻¹ ^ (p / N)) o) ≤
      (N : ℝ) * dist o (γ o) := fun p ↦ by
    have hiso : dist ((γ⁻¹ ^ p) o) (((γ ^ N)⁻¹ ^ (p / N)) o) = dist ((γ⁻¹ ^ (p % N)) o) o := by
      have h1 : (γ⁻¹ ^ p) o = ((γ ^ N)⁻¹ ^ (p / N)) ((γ⁻¹ ^ (p % N)) o) := by
        rw [← IsometryEquiv.mul_apply, inv_pow, inv_pow, inv_pow, ← mul_inv_rev, ← pow_mul,
          ← pow_add, Nat.mod_add_div]
      rw [h1]
      exact ((γ ^ N)⁻¹ ^ (p / N)).dist_eq ((γ⁻¹ ^ (p % N)) o) o
    rw [hiso, dist_comm]
    have hinv_d : dist o (γ⁻¹ o) = dist o (γ o) := by
      rw [← γ.dist_eq o (γ⁻¹ o), show γ (γ⁻¹ o) = o by
        rw [← IsometryEquiv.mul_apply, mul_inv_cancel, IsometryEquiv.coe_one, id_eq], dist_comm]
    rw [← hinv_d]
    exact (MulAction.dist_pow_smul_le_mul_dist o γ⁻¹ (p % N)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt p hN_pos).le) dist_nonneg)
  intro heq
  rw [posFixPoint_def, negFixPoint_def, posFixPoint_def, GromovBoundary.mk_eq_mk_iff] at heq
  let H : ℝ := (3 / 2) * dist o ((γ ^ N) o) - ε / 2 + δ + 2 * (N : ℝ) * dist o (γ o)
  obtain ⟨K, hK⟩ := heq (H + 1)
  let p : ℕ := (K + 1) * N
  have hp_ge : K ≤ p := le_trans (Nat.le_add_right K 1) (Nat.le_mul_of_pos_right _ hN_pos)
  have hp_div : 1 ≤ p / N := by
    rw [Nat.mul_div_cancel _ hN_pos]
    exact Nat.le_add_left 1 K
  have h1 := hK p hp_ge p hp_ge
  have hcr := hcross (p / N) (p / N) hp_div
  have hd1 := gromovProduct_sub_left_le' o ((γ ^ p) o) (((γ ^ N) ^ (p / N)) o) ((γ⁻¹ ^ p) o)
  have hd2 := gromovProduct_sub_right_le' o (((γ ^ N) ^ (p / N)) o) ((γ⁻¹ ^ p) o)
    (((γ ^ N)⁻¹ ^ (p / N)) o)
  rw [gromovProduct_comm o (((γ ^ N) ^ (p / N)) o) (((γ ^ N)⁻¹ ^ (p / N)) o)] at hd2
  have hrp1 := hrem_pos p
  have hrp2 := hrem_neg p
  dsimp only [H] at h1
  linarith

/-- An isometry $\gamma : X \simeqᵢ X$ is $\alpha$-thin elliptic at $x \in X$ if it is elliptic
and for every $d \ge 0$, $\mathrm{approxFix}(\gamma, d) \subseteq B(x, d / 2 + \alpha)$. -/
@[expose]
def IsThinEllipticAt (γ : X ≃ᵢ X) (α : ℝ) (x : X) : Prop :=
  IsEllipticIsometry γ ∧ ∀ d : ℝ, 0 ≤ d → approxFixSingle γ d ⊆ Metric.ball x (d / 2 + α)

/-- Equational unfolding of `Metric.IsThinEllipticAt`. -/
theorem isThinEllipticAt_def (γ : X ≃ᵢ X) (α : ℝ) (x : X) :
    IsThinEllipticAt γ α x =
      (IsEllipticIsometry γ ∧ ∀ d : ℝ, 0 ≤ d → approxFixSingle γ d ⊆ Metric.ball x (d / 2 + α)) :=
  rfl

/-- Characterization of `Metric.IsThinEllipticAt`. -/
theorem isThinEllipticAt_iff {γ : X ≃ᵢ X} {α : ℝ} {x : X} :
    IsThinEllipticAt γ α x ↔
      IsEllipticIsometry γ ∧ ∀ d : ℝ, 0 ≤ d → approxFixSingle γ d ⊆ Metric.ball x (d / 2 + α) :=
  Iff.rfl

/-- An $\alpha$-thin elliptic isometry at $x$ is elliptic. -/
theorem IsThinEllipticAt.isEllipticIsometry {γ : X ≃ᵢ X} {α : ℝ} {x : X}
    (h : IsThinEllipticAt γ α x) : IsEllipticIsometry γ := h.1

/-- Approximate-fixed ball inclusion for an $\alpha$-thin elliptic isometry at $x$. -/
theorem IsThinEllipticAt.subset_ball {γ : X ≃ᵢ X} {α : ℝ} {x : X}
    (h : IsThinEllipticAt γ α x) {d : ℝ} (hd : 0 ≤ d) :
    approxFixSingle γ d ⊆ Metric.ball x (d / 2 + α) := h.2 d hd

/-- Monotonicity of `Metric.IsThinEllipticAt` in the thinness constant $\alpha$. -/
theorem IsThinEllipticAt.mono {γ : X ≃ᵢ X} {α₁ α₂ : ℝ} {x : X}
    (h : IsThinEllipticAt γ α₁ x) (hα : α₁ ≤ α₂) :
    IsThinEllipticAt γ α₂ x :=
  ⟨h.1, fun d hd ↦ (h.2 d hd).trans (Metric.ball_subset_ball (by linarith))⟩

/-- An isometry $\gamma : X \simeqᵢ X$ is $\alpha$-thin elliptic if there exists $x \in X$ at which
it is $\alpha$-thin elliptic. -/
@[expose]
def IsThinElliptic (γ : X ≃ᵢ X) (α : ℝ) : Prop :=
  ∃ x : X, IsThinEllipticAt γ α x

/-- Equational unfolding of `Metric.IsThinElliptic`. -/
theorem isThinElliptic_def (γ : X ≃ᵢ X) (α : ℝ) :
    IsThinElliptic γ α = ∃ x : X, IsThinEllipticAt γ α x := rfl

/-- Characterization of `Metric.IsThinElliptic`. -/
theorem isThinElliptic_iff {γ : X ≃ᵢ X} {α : ℝ} :
    IsThinElliptic γ α ↔ ∃ x : X, IsThinEllipticAt γ α x := Iff.rfl

/-- An $\alpha$-thin elliptic isometry at $x$ is $\alpha$-thin elliptic. -/
theorem IsThinEllipticAt.isThinElliptic {γ : X ≃ᵢ X} {α : ℝ} {x : X}
    (h : IsThinEllipticAt γ α x) : IsThinElliptic γ α := ⟨x, h⟩

/-- An $\alpha$-thin elliptic isometry is elliptic. -/
theorem IsThinElliptic.isEllipticIsometry {γ : X ≃ᵢ X} {α : ℝ}
    (h : IsThinElliptic γ α) : IsEllipticIsometry γ := h.choose_spec.1

/-- Monotonicity of `Metric.IsThinElliptic` in the thinness constant $\alpha$. -/
theorem IsThinElliptic.mono {γ : X ≃ᵢ X} {α₁ α₂ : ℝ}
    (h : IsThinElliptic γ α₁) (hα : α₁ ≤ α₂) :
    IsThinElliptic γ α₂ :=
  let ⟨x, hx⟩ := h; ⟨x, hx.mono hα⟩

/-- A loxodromic isometry $\gamma : X \simeqᵢ X$ on a Gromov hyperbolic space is $\alpha$-thin
loxodromic if for every $d \ge 0$ and $x \in \mathrm{approxFix}(\gamma, d)$,
$\langle \gamma^-, \gamma^+ \rangle_x \le \mathrm{ofReal}((d - \tau(\gamma)) / 2 + \alpha)$. -/
@[expose]
noncomputable def IsThinLoxodromic [IsGromovHyperbolic X] (γ : X ≃ᵢ X) (α : ℝ) : Prop :=
  ∃ hγ : IsLoxodromicIsometry γ, ∀ d : ℝ, 0 ≤ d → ∀ x ∈ approxFixSingle γ d,
    extGromovProduct x (GromovCompactification.inr x (negFixPoint γ hγ x))
      (GromovCompactification.inr x (posFixPoint γ hγ x)) ≤
      ENNReal.ofReal ((d - translationLength γ) / 2 + α)

/-- Equational unfolding of `Metric.IsThinLoxodromic`. -/
theorem isThinLoxodromic_def [IsGromovHyperbolic X] (γ : X ≃ᵢ X) (α : ℝ) :
    IsThinLoxodromic γ α =
      (∃ hγ : IsLoxodromicIsometry γ, ∀ d : ℝ, 0 ≤ d → ∀ x ∈ approxFixSingle γ d,
        extGromovProduct x (GromovCompactification.inr x (negFixPoint γ hγ x))
          (GromovCompactification.inr x (posFixPoint γ hγ x)) ≤
          ENNReal.ofReal ((d - translationLength γ) / 2 + α)) := rfl

/-- Characterization of `Metric.IsThinLoxodromic`. -/
theorem isThinLoxodromic_iff [IsGromovHyperbolic X] {γ : X ≃ᵢ X} {α : ℝ} :
    IsThinLoxodromic γ α ↔
      ∃ hγ : IsLoxodromicIsometry γ, ∀ d : ℝ, 0 ≤ d → ∀ x ∈ approxFixSingle γ d,
        extGromovProduct x (GromovCompactification.inr x (negFixPoint γ hγ x))
          (GromovCompactification.inr x (posFixPoint γ hγ x)) ≤
          ENNReal.ofReal ((d - translationLength γ) / 2 + α) := Iff.rfl

/-- An $\alpha$-thin loxodromic isometry is loxodromic. -/
theorem IsThinLoxodromic.isLoxodromicIsometry [IsGromovHyperbolic X] {γ : X ≃ᵢ X} {α : ℝ}
    (h : IsThinLoxodromic γ α) : IsLoxodromicIsometry γ := h.1

/-- Monotonicity of `Metric.IsThinLoxodromic` in the thinness constant $\alpha$. -/
theorem IsThinLoxodromic.mono [IsGromovHyperbolic X] {γ : X ≃ᵢ X} {α₁ α₂ : ℝ}
    (h : IsThinLoxodromic γ α₁) (hα : α₁ ≤ α₂) :
    IsThinLoxodromic γ α₂ :=
  ⟨h.1, fun d hd x hx ↦
    (h.2 d hd x hx).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

end BoundaryFixedPoints

/-! ### 2. Displacement Outside Approximate Fixed Sets and Quasi-Convexity -/

section ApproxFixDisplacement

variable {X : Type*} [PseudoMetricSpace X]

private lemma exists_point_on_geodesic [TauCeti.IsGeodesicSpace X] (x y : X) {r : ℝ}
    (hr0 : 0 ≤ r) (hry : r ≤ dist x y) :
    ∃ q : X, dist x q = r ∧ dist q y = dist x y - r := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · refine ⟨x, ?_, ?_⟩
    · rw [dist_self]; linarith
    · linarith
  · obtain ⟨σ, hσ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
    let t : ℝ := r / dist x y
    have htI : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hr0 hpos.le, (div_le_one hpos).mpr hry⟩
    have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
    have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
    refine ⟨σ t, ?_, ?_⟩
    · have h1 := hσ.dist_eq 0 h0I t htI
      rw [hσ.source, zero_sub, abs_neg, abs_of_nonneg htI.1] at h1
      rw [h1]
      exact div_mul_cancel₀ r hpos.ne'
    · have h2 := hσ.dist_eq t htI 1 h1I
      rw [hσ.target, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htI.2)] at h2
      rw [h2, sub_mul, one_mul, div_mul_cancel₀ r hpos.ne']

/-- If $d > \tau(\gamma)$ on a nonempty space $X$, then `approxFixSingle γ d` is nonempty. -/
theorem approxFixSingle_nonempty_of_translationLength_lt [Nonempty X] {γ : X ≃ᵢ X} {d : ℝ}
    (hd : translationLength γ < d) : (approxFixSingle γ d).Nonempty := by
  rw [translationLength_def] at hd
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hd
  exact ⟨z, by rw [mem_approxFixSingle_iff, dist_comm]; exact hz.le⟩

/-- If `isometrySetEnergy {γ} < ENNReal.ofReal d` on a nonempty space $X$, then
`approxFixSingle γ d` is nonempty. -/
theorem approxFixSingle_nonempty_of_energy_lt [Nonempty X] {γ : X ≃ᵢ X} {d : ℝ}
    (hd : isometrySetEnergy {γ} < ENNReal.ofReal d) : (approxFixSingle γ d).Nonempty := by
  rw [isometrySetEnergy_singleton_eq_ofReal_translationLength] at hd
  exact approxFixSingle_nonempty_of_translationLength_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (translationLength_nonneg γ) |>.mp hd)

private lemma approxFixSingle_endpoint_gp_lt [TauCeti.IsGeodesicSpace X] {δ d d' D ε : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) (γ : X ≃ᵢ X) {u p₁ p₂ : X}
    (hp_le : d' ≤ d) (hp_eq : dist p₁ p₂ = d') (hε_d : 2 * ε < d - 5 * δ)
    (hp_ball : ∀ q : X, dist p₁ q + dist q p₂ = d' →
      ∀ w : X, dist w q ≤ (d - d') / 2 → w ∈ approxFixSingle γ d)
    (hu_not : u ∉ approxFixSingle γ d) (hu_inf : ∀ w ∈ approxFixSingle γ d, D ≤ dist u w)
    (huv : dist u p₁ < D + ε) :
    gromovProduct p₁ u p₂ < 2 * δ - (d - d') / 2 + ε := by
  let a : ℝ := gromovProduct p₁ u p₂
  let c : ℝ := d - d'
  let r : ℝ := min a (d' / 2)
  have hd'_nn : 0 ≤ d' := hp_eq ▸ dist_nonneg
  have hr_nn : 0 ≤ r := le_min (gromovProduct_nonneg _ _ _) (by linarith)
  have hr_le : r ≤ dist p₁ p₂ := hp_eq.symm ▸ (min_le_right _ _).trans (by linarith)
  obtain ⟨q, hqp₁, hqp₂⟩ := exists_point_on_geodesic p₁ p₂ hr_nn hr_le
  have hq_ball : ∀ w : X, dist w q ≤ c / 2 → w ∈ approxFixSingle γ d :=
    hp_ball q (by linarith)
  have huq_gt : c / 2 < dist u q := by
    by_contra! hle
    exact hu_not (hq_ball u hle)
  obtain ⟨w, hqw, hwu⟩ :=
    exists_point_on_geodesic q u (by linarith [sub_nonneg.mpr hp_le]) (dist_comm u q ▸ huq_gt.le)
  have hwF : w ∈ approxFixSingle γ d := hq_ball w (by rw [dist_comm]; exact hqw.le)
  have hDw : D ≤ dist u w := hu_inf w hwF
  have huq_ge : D + c / 2 ≤ dist u q := by
    rw [dist_comm w u, dist_comm q u] at hwu
    linarith
  have hgp_pq : gromovProduct p₁ p₂ q = r := by
    rw [gromovProduct_eq, dist_comm p₂ q]
    linarith
  have hhyp := hδ.le_gromovProduct p₁ u p₂ q
  have hr_lt : r < 2 * δ - c / 2 + ε := by
    have h1 : r - δ ≤ gromovProduct p₁ u q :=
      (sub_le_sub_right (le_min (min_le_left a (d' / 2)) hgp_pq.ge) δ).trans hhyp
    have hpu : dist p₁ u = dist u p₁ := dist_comm p₁ u
    rw [gromovProduct_eq] at h1
    linarith
  rcases le_or_gt a (d' / 2) with ha_le | ha_gt
  · rwa [show r = a from min_eq_left ha_le] at hr_lt
  · exfalso
    have hr_eq : r = d' / 2 := min_eq_right ha_gt.le
    rw [hr_eq] at hr_lt
    dsimp only [c] at hr_lt
    linarith [hδ.nonneg]

/-- **Displacement Outside Approximate Fixed Sets**: in a nonempty $\delta$-hyperbolic
geodesic space, if $d > \max(\tau(\gamma), 5\delta)$ and $x \notin \mathrm{approxFix}(\gamma, d)$,
then $\mathrm{dist}(\gamma x, x) \ge 2\,\mathrm{infDist}(x, \mathrm{approxFix}(\gamma, d)) + d -
10\delta$. -/
theorem dist_ge_of_notMem_approxFixSingle [TauCeti.IsGeodesicSpace X] [Nonempty X] {δ d : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) (γ : X ≃ᵢ X)
    (hd : max (translationLength γ) (5 * δ) < d) {x : X}
    (hx : x ∉ approxFixSingle γ d) :
    2 * Metric.infDist x (approxFixSingle γ d) + d - 10 * δ ≤ dist (γ x) x := by
  let F : Set X := approxFixSingle γ d
  have hτ : translationLength γ < d := (le_max_left _ _).trans_lt hd
  have h5δ : 5 * δ < d := (le_max_right _ _).trans_lt hd
  have hFne : F.Nonempty := approxFixSingle_nonempty_of_translationLength_lt hτ
  have hx_gt : d < dist (γ x) x := by
    by_contra! hle
    exact hx (mem_approxFixSingle_iff.mpr hle)
  let D : ℝ := Metric.infDist x F
  rcases le_or_gt D (5 * δ) with hD_le | hD_gt
  · linarith
  · refine le_of_forall_pos_lt_add fun ε₀ hε₀ ↦ ?_
    let ε : ℝ := min (ε₀ / 5) (min ((d - 5 * δ) / 3) ((D - 5 * δ) / 2))
    have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hε_d : 2 * ε < d - 5 * δ := by
      have : ε ≤ (d - 5 * δ) / 3 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hε_0 : 4 * ε < ε₀ := by
      have : ε ≤ ε₀ / 5 := min_le_left _ _
      linarith
    obtain ⟨p, hpF, hxp⟩ := (Metric.infDist_lt_iff hFne).mp (lt_add_of_pos_right D hε_pos)
    have hp_disp : dist p (γ p) ≤ d := by
      rw [dist_comm]; exact mem_approxFixSingle_iff.mp hpF
    let d' : ℝ := dist p (γ p)
    let c : ℝ := d - d'
    have hq_ball : ∀ q : X, dist p q + dist q (γ p) = d' →
        ∀ w : X, dist w q ≤ c / 2 → w ∈ F := fun q hq w hw ↦ by
      rw [mem_approxFixSingle_iff]
      have h1 := dist_triangle4 (γ w) (γ q) (γ p) q
      have h2 := dist_triangle (γ w) q w
      have hgw : dist (γ w) (γ q) = dist w q := γ.dist_eq w q
      have hgq : dist (γ q) (γ p) = dist q p := γ.dist_eq q p
      rw [dist_comm q p] at hgq
      rw [dist_comm (γ p) q] at h1
      rw [dist_comm q w] at h2
      linarith
    have ha_lt : gromovProduct p x (γ p) < 2 * δ - c / 2 + ε :=
      approxFixSingle_endpoint_gp_lt hδ γ hp_disp rfl hε_d hq_ball hx
        (fun w hw ↦ Metric.infDist_le_dist_of_mem hw) hxp
    have hgginv : ∀ z : X, γ (γ⁻¹ z) = z := fun z ↦ by
      rw [← IsometryEquiv.mul_apply, mul_inv_cancel, IsometryEquiv.coe_one, id_eq]
    have hgx_not : γ x ∉ F := fun hgxF ↦
      hx (mem_approxFixSingle_iff.mpr (by rw [← γ.dist_eq]; exact mem_approxFixSingle_iff.mp hgxF))
    have hgx_inf : ∀ w ∈ F, D ≤ dist (γ x) w := fun w hwF ↦ by
      have hwinv : γ⁻¹ w ∈ F := by
        rw [mem_approxFixSingle_iff] at hwF ⊢
        have hiso : dist (γ (γ⁻¹ w)) (γ⁻¹ w) = dist (γ w) w := by
          rw [hgginv w, ← γ.dist_eq w (γ⁻¹ w), hgginv w, dist_comm]
        linarith
      rw [show dist (γ x) w = dist x (γ⁻¹ w) by rw [← γ.dist_eq x (γ⁻¹ w), hgginv w]]
      exact Metric.infDist_le_dist_of_mem hwinv
    have hb_lt : gromovProduct (γ p) (γ x) p < 2 * δ - c / 2 + ε :=
      approxFixSingle_endpoint_gp_lt hδ γ hp_disp (dist_comm (γ p) p) hε_d
        (fun q hq w hw ↦ hq_ball q (by rw [dist_comm q (γ p), dist_comm p q]; linarith) w hw)
        hgx_not hgx_inf (by rw [γ.dist_eq x p]; exact hxp)
    have hDx : D ≤ dist x p := Metric.infDist_le_dist_of_mem hpF
    have hhyp := hδ.le_gromovProduct x p (γ p) (γ x)
    rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
    · rw [gromovProduct_eq, gromovProduct_eq] at hA
      rw [gromovProduct_eq, dist_comm p x] at ha_lt
      rw [gromovProduct_eq, dist_comm (γ p) (γ x), γ.dist_eq x p, dist_comm (γ p) p,
        dist_comm (γ x) p] at hb_lt
      dsimp only [c, d'] at ha_lt hb_lt
      have hgx_eq : dist (γ x) x = dist x (γ x) := dist_comm _ _
      linarith
    · exfalso
      rw [gromovProduct_eq, gromovProduct_eq] at hB
      rw [gromovProduct_eq, dist_comm p x] at ha_lt
      rw [gromovProduct_eq, dist_comm (γ p) (γ x), γ.dist_eq x p, dist_comm (γ p) p,
        dist_comm (γ x) p] at hb_lt
      dsimp only [c, d'] at ha_lt hb_lt
      have hiso : dist (γ p) (γ x) = dist p x := γ.dist_eq p x
      rw [dist_comm p x] at hiso
      linarith

/-- **Displacement Outside Approximate Fixed Sets (Energy Form)**: version using
`isometrySetEnergy {γ} < ENNReal.ofReal d`. -/
theorem dist_ge_of_notMem_approxFixSingle_of_energy [TauCeti.IsGeodesicSpace X] [Nonempty X]
    {δ d : ℝ} (hδ : IsGromovHyperbolicWith δ X) (γ : X ≃ᵢ X)
    (hE : isometrySetEnergy {γ} < ENNReal.ofReal d) (hd : 5 * δ < d) {x : X}
    (hx : x ∉ approxFixSingle γ d) :
    2 * Metric.infDist x (approxFixSingle γ d) + d - 10 * δ ≤ dist (γ x) x := by
  rw [isometrySetEnergy_singleton_eq_ofReal_translationLength] at hE
  have hτ : translationLength γ < d :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (translationLength_nonneg γ)).mp hE
  exact dist_ge_of_notMem_approxFixSingle hδ γ (max_lt hτ hd) hx

/-- **$8\delta$-Quasi-Convexity of Approximate Fixed Sets**: in a nonempty $\delta$-hyperbolic
geodesic space, if $d > \max(\tau(\gamma), 5\delta)$, then $\mathrm{approxFix}(\gamma, d)$ is
$8\delta$-quasi-convex. -/
theorem isAlphaQuasiConvex_approxFixSingle [TauCeti.IsGeodesicSpace X] [Nonempty X] {δ d : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) (γ : X ≃ᵢ X)
    (hd : max (translationLength γ) (5 * δ) < d) :
    IsAlphaQuasiConvex (8 * δ) (approxFixSingle γ d) := by
  let F : Set X := approxFixSingle γ d
  intro x y hy y' hy'
  by_cases hxF : x ∈ F
  · exact (Metric.infEDist_le_edist_of_mem hxF).trans (by rw [edist_self]; exact bot_le)
  · have hFne : F.Nonempty := ⟨y, hy⟩
    let r : ℝ := gromovProduct y x y'
    have hr_nn : 0 ≤ r := gromovProduct_nonneg _ _ _
    have hr_le : r ≤ dist y y' := gromovProduct_le_dist_right y x y'
    obtain ⟨m, hym, hmy'⟩ := exists_point_on_geodesic y y' hr_nn hr_le
    have hxm : dist x m ≤ gromovProduct x y y' + 2 * δ := by
      have hgp_yy'm : gromovProduct y y' m = r := by
        rw [gromovProduct_eq, dist_comm y' m]
        linarith
      have hhyp := hδ.le_gromovProduct y x y' m
      have h1 : r - δ ≤ gromovProduct y x m :=
        (sub_le_sub_right (le_min le_rfl hgp_yy'm.ge) δ).trans hhyp
      rw [gromovProduct_eq] at h1
      have hsum := gromovProduct_add_gromovProduct₁₂ x y y'
      have hyx : dist y x = dist x y := dist_comm y x
      have hr_def : r = gromovProduct y x y' := rfl
      linarith
    have hgp_m_yy' : gromovProduct m y y' = 0 := by
      rw [gromovProduct_eq, dist_comm m y]
      linarith
    have hm_disp : dist m (γ m) ≤ d + 2 * δ := by
      have hhyp := hδ.le_gromovProduct m y (γ m) y'
      have hy_disp : dist y (γ y) ≤ d := by
        rw [dist_comm]; exact mem_approxFixSingle_iff.mp hy
      have hy'_disp : dist y' (γ y') ≤ d := by
        rw [dist_comm]; exact mem_approxFixSingle_iff.mp hy'
      rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
      · have h1 : gromovProduct m y (γ m) ≤ δ := by linarith
        rw [gromovProduct_eq] at h1
        have htri := dist_triangle y (γ y) (γ m)
        have hiso : dist (γ y) (γ m) = dist y m := γ.dist_eq y m
        rw [dist_comm m y] at h1
        linarith
      · have h1 : gromovProduct m (γ m) y' ≤ δ := by linarith
        rw [gromovProduct_eq] at h1
        have htri := dist_triangle y' (γ y') (γ m)
        have hiso : dist (γ y') (γ m) = dist y' m := γ.dist_eq y' m
        rw [dist_comm m y'] at h1
        rw [dist_comm y' (γ m)] at htri
        linarith
    have hm_inf : Metric.infDist m F ≤ 6 * δ := by
      by_cases hmF : m ∈ F
      · rw [Metric.infDist_zero_of_mem hmF]
        linarith [hδ.nonneg]
      · have h28 := dist_ge_of_notMem_approxFixSingle hδ γ hd hmF
        rw [dist_comm (γ m) m] at h28
        linarith
    have hx_inf : Metric.infDist x F ≤ gromovProduct x y y' + 8 * δ :=
      (Metric.infDist_le_infDist_add_dist (x := x) (y := m) (s := F)).trans (by linarith)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨w, hwF, hxw⟩ := (Metric.infDist_lt_iff hFne).mp
      (lt_add_of_pos_right (Metric.infDist x F) (NNReal.coe_pos.mpr hε))
    refine (Metric.infEDist_le_edist_of_mem hwF).trans ?_
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    have hnn : 0 ≤ gromovProduct x y y' + 8 * δ :=
      add_nonneg (gromovProduct_nonneg _ _ _) (mul_nonneg (by norm_num) hδ.nonneg)
    rw [← ENNReal.ofReal_add hnn (NNReal.coe_nonneg ε)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end ApproxFixDisplacement

/-! ### 3. Local-to-Global Thinness Criteria -/

section LocalToGlobalThinness

variable {X : Type*} [PseudoMetricSpace X]

/-- **Local-to-Global Thinness (Elliptic Case)**: on a $\delta$-hyperbolic geodesic space
($\delta > 0$), if $\gamma$ is elliptic and $\mathrm{approxFix}(\gamma, 6\delta) \subseteq B(x,
\alpha)$, then $\gamma$ is $(\alpha + 2\delta)$-thin elliptic at $x$ (in fact $\alpha$-thin at
$x$ via the exact midpoint of $[y, \gamma y]$). -/
theorem IsThinEllipticAt.of_approxFixSingle_subset_ball [TauCeti.IsGeodesicSpace X]
    {δ α : ℝ} (hδ_pos : 0 < δ) (hδ : IsGromovHyperbolicWith δ X) {γ : X ≃ᵢ X}
    (hγ : IsEllipticIsometry γ) {x : X}
    (hsub : approxFixSingle γ (6 * δ) ⊆ Metric.ball x α) :
    IsThinEllipticAt γ (α + 2 * δ) x := by
  refine ⟨hγ, fun d hd y hy ↦ ?_⟩
  rw [Metric.mem_ball]
  have hy_disp : dist (γ y) y ≤ d := mem_approxFixSingle_iff.mp hy
  let a : ℝ := dist y (γ y)
  have ha_eq : a = dist (γ y) y := dist_comm y (γ y)
  obtain ⟨σ, hσ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y (γ y)
  let m : X := σ (1 / 2)
  have hym : dist y m = a / 2 := by
    have h0 := hσ.dist_eq (0 : ℝ) ⟨le_rfl, zero_le_one⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hσ.source] at h0
    have habs : |(0 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    rw [habs] at h0
    dsimp only [m, a]
    linarith
  have hgym : dist (γ y) m = a / 2 := by
    have h1 := hσ.dist_eq (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ 1 ⟨zero_le_one, le_rfl⟩
    rw [hσ.target, dist_comm] at h1
    have habs : |(1 / 2 : ℝ) - 1| = 1 / 2 := by norm_num
    rw [habs] at h1
    dsimp only [m, a]
    linarith
  have hsq_le : dist y ((γ ^ 2) y) ≤ a + 2 * δ := by
    by_contra! hgt
    exact not_isEllipticIsometry_of_dist_sq_gt hδ γ y hgt hγ
  have hgy_g2y : dist (γ y) ((γ ^ 2) y) = a := by
    rw [sq, IsometryEquiv.mul_apply, γ.dist_eq]
  have hgy_gm : dist (γ y) (γ m) = a / 2 := by
    rw [γ.dist_eq, hym]
  have hg2y_gm : dist ((γ ^ 2) y) (γ m) = a / 2 := by
    rw [sq, IsometryEquiv.mul_apply, γ.dist_eq, hgym]
  have hgp_my : gromovProduct (γ y) m y = a / 2 := by
    rw [gromovProduct_eq, hgym, dist_comm (γ y) y, dist_comm m y, hym]
    dsimp only [a]; linarith
  have hgp_yg2y : a / 2 - δ ≤ gromovProduct (γ y) y ((γ ^ 2) y) := by
    rw [gromovProduct_eq, dist_comm (γ y) y, hgy_g2y]
    dsimp only [a]; linarith
  have hgp_g2ygm : gromovProduct (γ y) ((γ ^ 2) y) (γ m) = a / 2 := by
    rw [gromovProduct_eq, hgy_g2y, hgy_gm, hg2y_gm]; linarith
  have hgp_mg2y : a / 2 - 2 * δ ≤ gromovProduct (γ y) m ((γ ^ 2) y) := by
    have h1 := hδ.le_gromovProduct (γ y) m y ((γ ^ 2) y)
    have hmin : a / 2 - δ ≤ min (gromovProduct (γ y) m y) (gromovProduct (γ y) y ((γ ^ 2) y)) :=
      le_min (by linarith [hδ_pos]) hgp_yg2y
    linarith
  have hgp_mgm : a / 2 - 3 * δ ≤ gromovProduct (γ y) m (γ m) := by
    have h2 := hδ.le_gromovProduct (γ y) m ((γ ^ 2) y) (γ m)
    have hmin : a / 2 - 2 * δ ≤
        min (gromovProduct (γ y) m ((γ ^ 2) y)) (gromovProduct (γ y) ((γ ^ 2) y) (γ m)) :=
      le_min hgp_mg2y (by linarith [hδ_pos])
    linarith
  have hm_fix : m ∈ approxFixSingle γ (6 * δ) := by
    rw [mem_approxFixSingle_iff, dist_comm]
    rw [gromovProduct_eq, hgym, hgy_gm] at hgp_mgm
    linarith
  have hmx : dist m x < α := Metric.mem_ball.mp (hsub hm_fix)
  have htri := dist_triangle y m x
  linarith

/-- Strict-radius variant of `Metric.IsThinEllipticAt.of_approxFixSingle_subset_ball` without
`ProperSpace X`. -/
theorem IsThinEllipticAt.of_approxFixSingle_subset_ball_lt [TauCeti.IsGeodesicSpace X]
    {δ α' α : ℝ} (hδ_pos : 0 < δ) (hδ : IsGromovHyperbolicWith δ X) {γ : X ≃ᵢ X}
    (hγ : IsEllipticIsometry γ) (hα' : α' < α) {x : X}
    (hsub : approxFixSingle γ (6 * δ) ⊆ Metric.ball x α') :
    IsThinEllipticAt γ (α + 2 * δ) x := by
  refine ⟨hγ, fun d hd y hy ↦ ?_⟩
  rw [Metric.mem_ball]
  by_cases hy6 : y ∈ approxFixSingle γ (6 * δ)
  · have hball : dist y x < α' := Metric.mem_ball.mp (hsub hy6)
    linarith
  · have : Nonempty X := ⟨x⟩
    have hτ : translationLength γ ≤ 4 * δ :=
      translationLength_le_four_mul_delta_of_isElliptic hδ hγ
    have h6δ : max (translationLength γ) (5 * δ) < 6 * δ := max_lt (by linarith) (by linarith)
    have h28 := dist_ge_of_notMem_approxFixSingle hδ γ h6δ hy6
    have hy_disp : dist (γ y) y ≤ d := mem_approxFixSingle_iff.mp hy
    have hinf_le : Metric.infDist y (approxFixSingle γ (6 * δ)) ≤ d / 2 + 2 * δ := by linarith
    have hFne : (approxFixSingle γ (6 * δ)).Nonempty :=
      approxFixSingle_nonempty_of_translationLength_lt (by linarith)
    obtain ⟨w, hwF, hyw⟩ := (Metric.infDist_lt_iff hFne).mp
      (lt_of_le_of_lt hinf_le (show d / 2 + 2 * δ < d / 2 + 2 * δ + (α - α') by linarith))
    have hwx : dist w x < α' := Metric.mem_ball.mp (hsub hwF)
    have htri := dist_triangle y w x
    linarith

/-- Non-proper closed-ball variant of `Metric.IsThinEllipticAt.of_approxFixSingle_subset_ball`:
without `ProperSpace X`, `approxFixSingle γ d ⊆ Metric.closedBall x (d / 2 + (α + 2 * δ))`. -/
theorem IsThinEllipticAt.subset_closedBall_of_approxFixSingle_subset_ball
    [TauCeti.IsGeodesicSpace X] {δ α : ℝ} (hδ_pos : 0 < δ) (hδ : IsGromovHyperbolicWith δ X)
    {γ : X ≃ᵢ X} (hγ : IsEllipticIsometry γ) {x : X}
    (hsub : approxFixSingle γ (6 * δ) ⊆ Metric.ball x α) {d : ℝ} (hd : 0 ≤ d) :
    approxFixSingle γ d ⊆ Metric.closedBall x (d / 2 + (α + 2 * δ)) := fun y hy ↦ by
  rw [Metric.mem_closedBall]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt := (IsThinEllipticAt.of_approxFixSingle_subset_ball_lt hδ_pos hδ hγ
    (show α < α + ε by linarith) hsub).subset_ball hd hy
  rw [Metric.mem_ball] at hlt
  linarith

private lemma gromovSeqEquiv_change_bp' {o₁ o₂ : X} {u v : ℕ → X}
    (huv : GromovSeqEquiv o₁ u v) : GromovSeqEquiv o₂ u v := fun M ↦
  let ⟨N, hN⟩ := huv (M + dist o₁ o₂)
  ⟨N, fun m hm n hn ↦ by
    have h := gromovProduct_sub_basepoint_le' o₁ o₂ (u m) (v n)
    linarith [hN m hm n hn]⟩

private lemma gromovSeqEquiv_trans'' {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {o : X} {u v w : ℕ → X} (huv : GromovSeqEquiv o u v) (hvw : GromovSeqEquiv o v w) :
    GromovSeqEquiv o u w := fun M ↦ by
  obtain ⟨N₁, hN₁⟩ := huv (M + δ)
  obtain ⟨N₂, hN₂⟩ := hvw (M + δ)
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have h1 := hN₁ m ((le_max_left N₁ N₂).trans hm) m ((le_max_left N₁ N₂).trans hm)
  have h2 := hN₂ m ((le_max_right N₁ N₂).trans hm) n ((le_max_right N₁ N₂).trans hn)
  have hgp := hδ.le_gromovProduct o (u m) (v m) (w n)
  linarith [le_min h1 h2]

private lemma gromovSeqEquiv_pow_of_points [IsGromovHyperbolic X] {γ : X ≃ᵢ X}
    (hγ : IsLoxodromicIsometry γ) (x o : X) :
    GromovSeqEquiv o (fun n : ℕ ↦ (γ ^ n) x) (fun n : ℕ ↦ (γ ^ n) o) := fun M ↦ by
  obtain ⟨N, hN⟩ := hγ.isGromovSeq_pow o (M + dist x o)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 := gromovProduct_sub_left_le' o ((γ ^ m) o) ((γ ^ m) x) ((γ ^ n) o)
  have hiso : dist ((γ ^ m) o) ((γ ^ m) x) = dist o x := (γ ^ m).dist_eq o x
  rw [dist_comm o x] at hiso
  linarith [hN m hm n hn]

private lemma exists_axis_point_of_zero_hyperbolic [TauCeti.IsGeodesicSpace X]
    (hδ : IsGromovHyperbolicWith 0 X) {γ : X ≃ᵢ X} (hγ : IsLoxodromicIsometry γ) :
    ∃ p : X, dist (γ p) p = translationLength γ ∧
      ∀ k : ℤ, dist p ((γ ^ k) p) = |(k : ℝ)| * translationLength γ := by
  have : Nonempty X := hγ.nonempty
  let τ : ℝ := translationLength γ
  have hτ_pos : 0 < τ := hγ.translationLength_pos
  obtain ⟨x₀, _⟩ := hγ
  let d₁ : ℝ := dist x₀ (γ x₀)
  have hd₁_ge : τ ≤ d₁ := translationLength_le_dist γ x₀
  let s : ℝ := d₁ - dist x₀ ((γ ^ 2) x₀) / 2
  have hs_nn : 0 ≤ s := by
    have htri := dist_triangle x₀ (γ x₀) ((γ ^ 2) x₀)
    have hiso : dist (γ x₀) ((γ ^ 2) x₀) = d₁ := by
      rw [sq, IsometryEquiv.mul_apply, γ.dist_eq]
    dsimp only [s, d₁] at *; linarith
  let r : ℝ := min s (d₁ / 2)
  have hr_nn : 0 ≤ r := le_min hs_nn (by linarith)
  have hr_le : r ≤ dist x₀ (γ x₀) := (min_le_right _ _).trans (by dsimp only [d₁]; linarith)
  obtain ⟨p, hxp, hpgx⟩ := exists_point_on_geodesic x₀ (γ x₀) hr_nn hr_le
  have hiso1 : dist (γ x₀) (γ p) = r := by rw [γ.dist_eq, hxp]
  have hiso2 : dist (γ p) ((γ ^ 2) x₀) = d₁ - r := by
    rw [sq, IsometryEquiv.mul_apply, γ.dist_eq, hpgx]
  have hiso3 : dist (γ x₀) ((γ ^ 2) x₀) = d₁ := by
    rw [sq, IsometryEquiv.mul_apply, γ.dist_eq]
  have hgp1 : gromovProduct (γ x₀) p x₀ = d₁ - r := by
    rw [gromovProduct_eq, dist_comm (γ x₀) p, dist_comm (γ x₀) x₀, dist_comm p x₀]; linarith
  have hgp2 : gromovProduct (γ x₀) x₀ ((γ ^ 2) x₀) = s := by
    rw [gromovProduct_eq, dist_comm (γ x₀) x₀, hiso3]; dsimp only [s]; ring
  have hgp3 : gromovProduct (γ x₀) ((γ ^ 2) x₀) (γ p) = r := by
    rw [gromovProduct_eq, hiso3, hiso1, dist_comm ((γ ^ 2) x₀) (γ p), hiso2]; ring
  have hgp12 : min (d₁ - r) s ≤ gromovProduct (γ x₀) p ((γ ^ 2) x₀) := by
    have h := hδ.le_gromovProduct (γ x₀) p x₀ ((γ ^ 2) x₀)
    rw [sub_zero, hgp1, hgp2] at h; exact h
  have hgp_pp : r ≤ gromovProduct (γ x₀) p (γ p) := by
    have h := hδ.le_gromovProduct (γ x₀) p ((γ ^ 2) x₀) (γ p)
    rw [sub_zero, hgp3] at h
    have hr1 : r ≤ d₁ - r := by
      have := min_le_right s (d₁ / 2); dsimp only [r] at *; linarith
    exact (le_min (le_min hr1 (min_le_left s (d₁ / 2)) |>.trans hgp12) le_rfl).trans h
  have hdp_le : dist p (γ p) ≤ d₁ - 2 * r := by
    rw [gromovProduct_eq, dist_comm (γ x₀) p] at hgp_pp; linarith
  have hs_le : s ≤ d₁ / 2 := by
    by_contra! hs_gt
    have hr_eq : r = d₁ / 2 := min_eq_right hs_gt.le
    have hdp0 : dist p (γ p) ≤ 0 := by linarith
    have hτ0 : τ ≤ 0 := (translationLength_le_dist γ p).trans (dist_comm (γ p) p ▸ hdp0)
    linarith
  have hr_eq : r = s := min_eq_left hs_le
  have hdp_ge : d₁ - 2 * r ≤ dist p (γ p) := by
    have htri := dist_triangle4 x₀ p (γ p) ((γ ^ 2) x₀)
    rw [hiso2, hxp] at htri
    dsimp only [s] at hr_eq
    linarith
  have hdp_eq : dist p (γ p) = d₁ - 2 * r := le_antisymm hdp_le hdp_ge
  have hdp_pos : 0 < dist p (γ p) :=
    hτ_pos.trans_le (translationLength_le_dist γ p)
  have hgp_02 : gromovProduct (γ p) p ((γ ^ 2) p) ≤ 0 := by
    have hiso4 : dist ((γ ^ 2) x₀) ((γ ^ 2) p) = r := by
      rw [sq, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, γ.dist_eq, γ.dist_eq, hxp]
    have hiso5 : dist (γ p) ((γ ^ 2) p) = d₁ - 2 * r := by
      rw [sq, IsometryEquiv.mul_apply, γ.dist_eq, hdp_eq]
    have hc : gromovProduct (γ p) ((γ ^ 2) p) ((γ ^ 2) x₀) = dist p (γ p) := by
      rw [gromovProduct_eq, hiso5, hiso2, dist_comm ((γ ^ 2) p) ((γ ^ 2) x₀), hiso4, hdp_eq]
      ring
    have hd : gromovProduct (γ p) p ((γ ^ 2) x₀) ≤ 0 := by
      have htri := dist_triangle x₀ p ((γ ^ 2) x₀)
      rw [hxp] at htri
      dsimp only [s] at hr_eq
      rw [gromovProduct_eq, dist_comm (γ p) p, hdp_eq, hiso2]
      linarith
    have hhyp := hδ.le_gromovProduct (γ p) p ((γ ^ 2) p) ((γ ^ 2) x₀)
    rw [sub_zero, hc] at hhyp
    rcases min_le_iff.mp (hhyp.trans hd) with h1 | h2
    · exact h1
    · linarith
  let dp : ℝ := dist p (γ p)
  have hnat_le : ∀ n : ℕ, (n : ℝ) * dp ≤ dist p ((γ ^ n) p) := fun n ↦ by
    refine Nat.strong_induction_on n fun k ih ↦ ?_
    rcases k with _ | _ | m
    · simp
    · simp [dp]
    · have ihm1 : ((m + 1 : ℕ) : ℝ) * dp ≤ dist p ((γ ^ (m + 1)) p) := ih (m + 1) (by omega)
      have ihm_up : dist p ((γ ^ m) p) ≤ (m : ℝ) * dp :=
        MulAction.dist_pow_smul_le_mul_dist p γ m
      have hstep1 : dist ((γ ^ (m + 1)) p) ((γ ^ m) p) = dp := by
        rw [pow_succ, IsometryEquiv.mul_apply, (γ ^ m).dist_eq, dist_comm]
      have hstep2 : dist ((γ ^ (m + 1)) p) ((γ ^ (m + 2)) p) = dp := by
        rw [show (γ ^ (m + 2)) p = (γ ^ (m + 1)) (γ p) by
          rw [← IsometryEquiv.mul_apply, ← pow_succ], (γ ^ (m + 1)).dist_eq]
      have hgpA : dp ≤ gromovProduct ((γ ^ (m + 1)) p) ((γ ^ m) p) p := by
        rw [gromovProduct_eq, hstep1, dist_comm ((γ ^ (m + 1)) p) p, dist_comm ((γ ^ m) p) p]
        have hlin : ((m + 1 : ℕ) : ℝ) * dp = (m : ℝ) * dp + dp := by push_cast; ring
        linarith
      have hgpB : gromovProduct ((γ ^ (m + 1)) p) ((γ ^ m) p) ((γ ^ (m + 2)) p) ≤ 0 := by
        have hiso := (γ ^ m).gromovProduct_eq (γ p) p ((γ ^ 2) p)
        have hA : (γ ^ m) (γ p) = (γ ^ (m + 1)) p := by
          rw [← IsometryEquiv.mul_apply, ← pow_succ]
        have hB : (γ ^ m) ((γ ^ 2) p) = (γ ^ (m + 2)) p := by
          rw [← IsometryEquiv.mul_apply, ← pow_add]
        rw [hA, hB] at hiso
        linarith
      have hhyp := hδ.le_gromovProduct ((γ ^ (m + 1)) p) ((γ ^ m) p) p ((γ ^ (m + 2)) p)
      rw [sub_zero] at hhyp
      have hgpC : gromovProduct ((γ ^ (m + 1)) p) p ((γ ^ (m + 2)) p) ≤ 0 := by
        rcases min_le_iff.mp (hhyp.trans hgpB) with h1 | h2
        · linarith
        · exact h2
      rw [gromovProduct_eq, dist_comm ((γ ^ (m + 1)) p) p, hstep2] at hgpC
      rw [show m + 1 + 1 = m + 2 from rfl]
      have hlin : ((m + 2 : ℕ) : ℝ) * dp = ((m + 1 : ℕ) : ℝ) * dp + dp := by push_cast; ring
      linarith
  have hnat_eq : ∀ n : ℕ, dist p ((γ ^ n) p) = (n : ℝ) * dp := fun n ↦
    le_antisymm (MulAction.dist_pow_smul_le_mul_dist p γ n) (hnat_le n)
  have hstab : isometryStableTranslationLength γ p = dp := by
    rw [isometryStableTranslationLength_def]
    have hrange : (Set.range fun n : ℕ ↦ dist p ((γ ^ (n + 1)) p) / ((n + 1 : ℕ) : ℝ)) =
        {dp} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨?_, fun hy ↦ ⟨0, by simp [dp, hy]⟩⟩
      rintro ⟨n, rfl⟩
      rw [hnat_eq (n + 1), mul_div_cancel_left₀ dp (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
    rw [hrange, csInf_singleton]
  have hdp_τ : dp = τ := by
    have h1 : dp ≤ τ := hstab ▸ isometryStableTranslationLength_le_translationLength γ p
    have h2 : τ ≤ dp := translationLength_le_dist γ p
    exact le_antisymm h1 h2
  refine ⟨p, by rw [dist_comm]; exact hdp_τ, fun k ↦ ?_⟩
  rcases Int.natAbs_eq k with hk | hk
  · conv_lhs => rw [hk]
    rw [zpow_natCast, hnat_eq, hdp_τ]
    dsimp only [τ]
    rw [Nat.cast_natAbs, Int.cast_abs]
  · conv_lhs => rw [hk, zpow_neg, zpow_natCast]
    have hiso : dist p (((γ ^ k.natAbs)⁻¹) p) = dist p ((γ ^ k.natAbs) p) := by
      rw [← (γ ^ k.natAbs).dist_eq p (((γ ^ k.natAbs)⁻¹) p),
        show (γ ^ k.natAbs) (((γ ^ k.natAbs)⁻¹) p) = p by
          rw [← IsometryEquiv.mul_apply, mul_inv_cancel, IsometryEquiv.coe_one, id_eq],
        dist_comm]
    rw [hiso, hnat_eq, hdp_τ]
    dsimp only [τ]
    rw [Nat.cast_natAbs, Int.cast_abs]

/-- **Local-to-Global Thinness (Loxodromic Case)**: on a $\delta$-hyperbolic geodesic space
($\delta \ge 0$), if $\mathrm{approxFix}(\gamma, \tau(\gamma) + 5\delta)$ is contained in the
$\alpha$-thickening of an $L$-local $(1, \delta)$-quasi-geodesic $c$ joining $\gamma^-$ to
$\gamma^+$ ($L > 12\delta$), then $\gamma$ is $(\alpha + 6\delta)$-thin loxodromic. -/
theorem IsThinLoxodromic.of_approxFixSingle_subset_thickening
    [TauCeti.IsGeodesicSpace X] [IsGromovHyperbolic X] {δ α L : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) {γ : X ≃ᵢ X} (hγ : IsLoxodromicIsometry γ)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L) (o : X)
    (hc_neg : GromovSeqEquiv o (fun n : ℕ ↦ (γ⁻¹ ^ n) o) (fun n : ℕ ↦ c (-(n : ℝ))))
    (hc_pos : GromovSeqEquiv o (fun n : ℕ ↦ (γ ^ n) o) (fun n : ℕ ↦ c (n : ℝ)))
    (hsub : approxFixSingle γ (translationLength γ + 5 * δ) ⊆
      Metric.thickening α (Set.range c)) :
    IsThinLoxodromic γ (α + 6 * δ) := by
  have : Nonempty X := hγ.nonempty
  have heqv : ∀ (z : X) (t : ℝ),
      GromovSeqEquiv (c t) (fun n : ℕ ↦ (γ⁻¹ ^ n) z) (fun n : ℕ ↦ c (-(n : ℝ))) ∧
        GromovSeqEquiv (c t) (fun n : ℕ ↦ (γ ^ n) z) (fun n : ℕ ↦ c (n : ℝ)) := fun z t ↦
    ⟨gromovSeqEquiv_change_bp' (gromovSeqEquiv_trans'' hδ
        (gromovSeqEquiv_pow_of_points hγ.inv z o) hc_neg),
      gromovSeqEquiv_change_bp' (gromovSeqEquiv_trans'' hδ
        (gromovSeqEquiv_pow_of_points hγ z o) hc_pos)⟩
  rcases eq_or_lt_of_le hδ.nonneg with hδ0 | hδ_pos
  · subst hδ0
    obtain ⟨p, hdp, hpk⟩ := exists_axis_point_of_zero_hyperbolic hδ hγ
    let τ : ℝ := translationLength γ
    have hτ_pos : 0 < τ := hγ.translationLength_pos
    have hpF : p ∈ approxFixSingle γ (τ + 5 * 0) := by
      rw [mem_approxFixSingle_iff, hdp]; linarith
    have hα_nn : 0 ≤ α := by
      obtain ⟨_, ⟨t, rfl⟩, hpt⟩ := Metric.mem_thickening_iff.mp (hsub hpF)
      linarith [dist_nonneg (x := p) (y := c t)]
    have hpk_nat : ∀ k : ℕ, dist p ((γ ^ k) p) = (k : ℝ) * τ := fun k ↦ by
      have h := hpk (k : ℤ)
      rw [zpow_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)] at h
      exact h
    have hpk_inv_nat : ∀ k : ℕ, dist p ((γ⁻¹ ^ k) p) = (k : ℝ) * τ := fun k ↦ by
      have h := hpk (-(k : ℤ))
      rw [zpow_neg, zpow_natCast, ← inv_pow, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg k)] at h
      exact h
    refine ⟨hγ, fun d _ y hy ↦ ?_⟩
    have hy_disp : dist y (γ y) ≤ d := by
      rw [dist_comm]; exact mem_approxFixSingle_iff.mp hy
    have hstep_pos : ∀ k : ℕ, dist y p < (k : ℝ) * τ →
        dist y ((γ ^ (k + 1)) p) = dist y ((γ ^ k) p) + τ := fun k hk ↦ by
      have hgp_kk1 : gromovProduct p ((γ ^ k) p) ((γ ^ (k + 1)) p) = (k : ℝ) * τ := by
        have hstep : dist ((γ ^ k) p) ((γ ^ (k + 1)) p) = τ := by
          rw [show (γ ^ (k + 1)) p = (γ ^ k) (γ p) by
            rw [← IsometryEquiv.mul_apply, ← pow_succ], (γ ^ k).dist_eq, dist_comm, hdp]
        rw [gromovProduct_eq, hpk_nat k, hpk_nat (k + 1), hstep]
        push_cast; ring
      have hgp_le1 : gromovProduct p y ((γ ^ k) p) ≤ dist y p := by
        rw [gromovProduct_eq, dist_comm p y]
        linarith [dist_triangle p y ((γ ^ k) p), dist_comm p y]
      have hgp_le2 : gromovProduct p y ((γ ^ (k + 1)) p) ≤ dist y p := by
        rw [gromovProduct_eq, dist_comm p y]
        linarith [dist_triangle p y ((γ ^ (k + 1)) p), dist_comm p y]
      have h1 := hδ.le_gromovProduct p y ((γ ^ k) p) ((γ ^ (k + 1)) p)
      rw [sub_zero, hgp_kk1, min_eq_left (hgp_le1.trans hk.le)] at h1
      have h2 := hδ.le_gromovProduct p y ((γ ^ (k + 1)) p) ((γ ^ k) p)
      rw [sub_zero, gromovProduct_comm p ((γ ^ (k + 1)) p) ((γ ^ k) p), hgp_kk1,
        min_eq_left (hgp_le2.trans hk.le)] at h2
      have heq := le_antisymm h2 h1
      rw [gromovProduct_eq, gromovProduct_eq, hpk_nat k, hpk_nat (k + 1)] at heq
      push_cast at heq; linarith
    have hstep_neg : ∀ k : ℕ, dist y p < (k : ℝ) * τ →
        dist y ((γ⁻¹ ^ (k + 1)) p) = dist y ((γ⁻¹ ^ k) p) + τ := fun k hk ↦ by
      have hgp_kk1 : gromovProduct p ((γ⁻¹ ^ k) p) ((γ⁻¹ ^ (k + 1)) p) = (k : ℝ) * τ := by
        have hstep : dist ((γ⁻¹ ^ k) p) ((γ⁻¹ ^ (k + 1)) p) = τ := by
          rw [show (γ⁻¹ ^ (k + 1)) p = (γ⁻¹ ^ k) (γ⁻¹ p) by
            rw [← IsometryEquiv.mul_apply, ← pow_succ], (γ⁻¹ ^ k).dist_eq,
            ← γ.dist_eq p (γ⁻¹ p), show γ (γ⁻¹ p) = p by
              rw [← IsometryEquiv.mul_apply, mul_inv_cancel, IsometryEquiv.coe_one, id_eq], hdp]
        rw [gromovProduct_eq, hpk_inv_nat k, hpk_inv_nat (k + 1), hstep]
        push_cast; ring
      have hgp_le1 : gromovProduct p y ((γ⁻¹ ^ k) p) ≤ dist y p := by
        rw [gromovProduct_eq, dist_comm p y]
        linarith [dist_triangle p y ((γ⁻¹ ^ k) p), dist_comm p y]
      have hgp_le2 : gromovProduct p y ((γ⁻¹ ^ (k + 1)) p) ≤ dist y p := by
        rw [gromovProduct_eq, dist_comm p y]
        linarith [dist_triangle p y ((γ⁻¹ ^ (k + 1)) p), dist_comm p y]
      have h1 := hδ.le_gromovProduct p y ((γ⁻¹ ^ k) p) ((γ⁻¹ ^ (k + 1)) p)
      rw [sub_zero, hgp_kk1, min_eq_left (hgp_le1.trans hk.le)] at h1
      have h2 := hδ.le_gromovProduct p y ((γ⁻¹ ^ (k + 1)) p) ((γ⁻¹ ^ k) p)
      rw [sub_zero, gromovProduct_comm p ((γ⁻¹ ^ (k + 1)) p) ((γ⁻¹ ^ k) p), hgp_kk1,
        min_eq_left (hgp_le2.trans hk.le)] at h2
      have heq := le_antisymm h2 h1
      rw [gromovProduct_eq, gromovProduct_eq, hpk_inv_nat k, hpk_inv_nat (k + 1)] at heq
      push_cast at heq; linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (dist y p / τ + 1)
    have hK_ge1 : 1 ≤ K := by
      by_contra hlt
      have hK0 : K = 0 := by omega
      subst hK0
      have hdiv : 0 ≤ dist y p / τ := div_nonneg dist_nonneg hτ_pos.le
      simp at hK; linarith
    have hK_gt : dist y p < (K : ℝ) * τ := by
      have h1 : dist y p / τ < (K : ℝ) := by linarith
      exact (div_lt_iff₀ hτ_pos).mp h1
    have hKm1_gt : dist y p < ((K - 1 : ℕ) : ℝ) * τ := by
      rw [Nat.cast_sub hK_ge1, Nat.cast_one]
      have h1 : dist y p / τ < (K : ℝ) - 1 := by linarith
      exact (div_lt_iff₀ hτ_pos).mp h1
    have hgp_axis : ∀ N : ℕ, K ≤ N →
        gromovProduct y ((γ⁻¹ ^ N) p) ((γ ^ N) p) ≤ (d - τ) / 2 := fun N hKN ↦ by
      have hN_ge1 : 1 ≤ N := hK_ge1.trans hKN
      have hN_gt : dist y p < (N : ℝ) * τ :=
        hK_gt.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hKN) hτ_pos.le)
      have hNm1_gt : dist y p < ((N - 1 : ℕ) : ℝ) * τ :=
        hKm1_gt.trans_le (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.sub_le_sub_right hKN 1)) hτ_pos.le)
      have ha_shift : dist (γ y) ((γ⁻¹ ^ N) p) = dist y ((γ⁻¹ ^ N) p) + τ := by
        have hiso : dist (γ y) ((γ⁻¹ ^ N) p) = dist y ((γ⁻¹ ^ (N + 1)) p) := by
          rw [← γ.dist_eq y ((γ⁻¹ ^ (N + 1)) p),
            show γ ((γ⁻¹ ^ (N + 1)) p) = (γ⁻¹ ^ N) p by
              rw [pow_succ', IsometryEquiv.mul_apply, ← IsometryEquiv.mul_apply,
                mul_inv_cancel, IsometryEquiv.coe_one, id_eq]]
        rw [hiso, hstep_neg N hN_gt]
      have hb_shift : dist (γ y) ((γ ^ N) p) = dist y ((γ ^ N) p) - τ := by
        have hiso : dist (γ y) ((γ ^ N) p) = dist y ((γ ^ (N - 1)) p) := by
          rw [← γ.dist_eq y ((γ ^ (N - 1)) p),
            show γ ((γ ^ (N - 1)) p) = (γ ^ N) p by
              rw [← IsometryEquiv.mul_apply, ← pow_succ', Nat.sub_add_cancel hN_ge1]]
        have hstep := hstep_pos (N - 1) hNm1_gt
        rw [Nat.sub_add_cancel hN_ge1] at hstep
        linarith
      have h4pt := (isGromovHyperbolicWith_iff_four_point.mp hδ).2 y ((γ ^ N) p) (γ y) ((γ⁻¹ ^ N) p)
      rw [mul_zero, add_zero, ha_shift, dist_comm ((γ ^ N) p) (γ y), hb_shift,
        dist_comm ((γ ^ N) p) ((γ⁻¹ ^ N) p)] at h4pt
      rcases le_max_iff.mp h4pt with hA | hB
      · rw [gromovProduct_eq]; linarith
      · exfalso; linarith
    let B : ℝ := (d - τ) / 2
    rw [negFixPoint_def, posFixPoint_def, posFixPoint_def,
      extGromovProduct_inr_inr, boundaryGromovProduct_def]
    refine iSup₂_le fun u' hu' ↦ iSup_le fun hu'_eq ↦
      iSup₂_le fun v' hv' ↦ iSup_le fun hv'_eq ↦ ?_
    have hu'_p : GromovSeqEquiv y u' (fun n : ℕ ↦ (γ⁻¹ ^ n) p) :=
      gromovSeqEquiv_trans'' hδ
        ((GromovBoundary.mk_eq_mk_iff hu' (hγ.inv.isGromovSeq_pow y)).mp hu'_eq)
        (gromovSeqEquiv_change_bp' (gromovSeqEquiv_pow_of_points hγ.inv y p))
    have hv'_p : GromovSeqEquiv y v' (fun n : ℕ ↦ (γ ^ n) p) :=
      gromovSeqEquiv_trans'' hδ
        ((GromovBoundary.mk_eq_mk_iff hv' (hγ.isGromovSeq_pow y)).mp hv'_eq)
        (gromovSeqEquiv_change_bp' (gromovSeqEquiv_pow_of_points hγ y p))
    obtain ⟨N₁, hN₁⟩ := hu'_p (B + 1)
    obtain ⟨N₂, hN₂⟩ := hv'_p (B + 1)
    let N₀ : ℕ := max K (max N₁ N₂)
    have hN₀_K : K ≤ N₀ := le_max_left K _
    have hN₀_1 : N₁ ≤ N₀ := (le_max_left N₁ N₂).trans (le_max_right K _)
    have hN₀_2 : N₂ ≤ N₀ := (le_max_right N₁ N₂).trans (le_max_right K _)
    have hseq_le : ∀ m ≥ N₁, ∀ n ≥ N₂, gromovProduct y (u' m) (v' n) ≤ B := fun m hm n hn ↦ by
      have h1 : B + 1 ≤ gromovProduct y (u' m) ((γ⁻¹ ^ N₀) p) := hN₁ m hm N₀ hN₀_1
      have h2 : B + 1 ≤ gromovProduct y (v' n) ((γ ^ N₀) p) := hN₂ n hn N₀ hN₀_2
      have h3 : gromovProduct y ((γ⁻¹ ^ N₀) p) ((γ ^ N₀) p) ≤ B := hgp_axis N₀ hN₀_K
      have hA : gromovProduct y (u' m) ((γ ^ N₀) p) ≤ B := by
        have hhyp := hδ.le_gromovProduct y ((γ⁻¹ ^ N₀) p) (u' m) ((γ ^ N₀) p)
        rw [sub_zero, gromovProduct_comm y ((γ⁻¹ ^ N₀) p) (u' m)] at hhyp
        rcases min_le_iff.mp (hhyp.trans h3) with hL1 | hR1
        · linarith
        · exact hR1
      have hhyp := hδ.le_gromovProduct y (u' m) (v' n) ((γ ^ N₀) p)
      rw [sub_zero] at hhyp
      rcases min_le_iff.mp (hhyp.trans hA) with hL2 | hR2
      · exact hL2
      · linarith
    rw [seqPairLiminf_def]
    refine iSup_le fun N ↦ ?_
    let M₀ : ℕ := max N (max N₁ N₂)
    have hM₀_N : M₀ ≥ N := le_max_left N _
    have hM₀_1 : M₀ ≥ N₁ := (le_max_left N₁ N₂).trans (le_max_right N _)
    have hM₀_2 : M₀ ≥ N₂ := (le_max_right N₁ N₂).trans (le_max_right N _)
    refine (iInf_le_of_le M₀ (iInf_le _ hM₀_N)).trans
      ((iInf_le_of_le M₀ (iInf_le _ hM₀_N)).trans ?_)
    exact ENNReal.ofReal_le_ofReal (by
      have hle := hseq_le M₀ hM₀_1 M₀ hM₀_2
      dsimp only [B, τ] at hle
      linarith)
  · refine ⟨hγ, fun d _ y hy ↦ ?_⟩
    let d₀ : ℝ := translationLength γ + 5 * δ
    let F : Set X := approxFixSingle γ d₀
    have hτ_pos : 0 < translationLength γ := hγ.translationLength_pos
    have hd₀ : max (translationLength γ) (5 * δ) < d₀ := by
      dsimp only [d₀]
      exact max_lt (by linarith) (by linarith)
    have hτ_le : translationLength γ ≤ d :=
      (translationLength_le_dist γ y).trans (by rw [dist_comm]; exact mem_approxFixSingle_iff.mp hy)
    by_cases hyF : y ∈ F
    · obtain ⟨_, ⟨t, rfl⟩, hyt⟩ := Metric.mem_thickening_iff.mp (hsub hyF)
      have hext := extGromovProduct_le_of_isLocalQuasiGeodesic hδ hc hL t y
        (hγ.inv.isGromovSeq_pow y) (hγ.isGromovSeq_pow y) (heqv y t).1 (heqv y t).2
      exact hext.trans (ENNReal.ofReal_le_ofReal (by linarith))
    · have h28 := dist_ge_of_notMem_approxFixSingle hδ γ hd₀ hyF
      have hy_disp : dist (γ y) y ≤ d := mem_approxFixSingle_iff.mp hy
      have hinf_le : Metric.infDist y F ≤ (d - translationLength γ) / 2 + (5 / 2) * δ := by
        dsimp only [d₀] at h28; linarith
      obtain ⟨z₀, hz₀F⟩ := approxFixSingle_nonempty_of_translationLength_lt
        (by dsimp only [d₀]; linarith : translationLength γ < d₀)
      have hFne : F.Nonempty := ⟨z₀, hz₀F⟩
      obtain ⟨_, ⟨t₀, rfl⟩, hz₀t₀⟩ := Metric.mem_thickening_iff.mp (hsub hz₀F)
      have hα_pos : 0 < α := dist_nonneg.trans_lt hz₀t₀
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨z, hzF, hyz⟩ := (Metric.infDist_lt_iff hFne).mp
        (lt_add_of_pos_right (Metric.infDist y F) (NNReal.coe_pos.mpr hε))
      obtain ⟨_, ⟨t, rfl⟩, hzt⟩ := Metric.mem_thickening_iff.mp (hsub hzF)
      have hext := extGromovProduct_le_of_isLocalQuasiGeodesic hδ hc hL t y
        (hγ.inv.isGromovSeq_pow y) (hγ.isGromovSeq_pow y) (heqv y t).1 (heqv y t).2
      have htri := dist_triangle y z (c t)
      have hnn : 0 ≤ (d - translationLength γ) / 2 + (α + 6 * δ) :=
        add_nonneg (by linarith) (add_nonneg hα_pos.le (mul_nonneg (by norm_num) hδ.nonneg))
      refine hext.trans ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hnn (NNReal.coe_nonneg ε)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

end LocalToGlobalThinness

/-! ### 4. Concrete Positive and Negative Witnesses on $\mathbb{R}$ -/

section RealWitnesses

/-- Reflection $x \mapsto -x$ on $\mathbb{R}$ is $\alpha$-thin elliptic at $0$ for every
$\alpha > 0$. -/
theorem isThinEllipticAt_neg_real {α : ℝ} (hα : 0 < α) :
    IsThinEllipticAt (IsometryEquiv.neg ℝ) α 0 := by
  refine ⟨fun x ↦ ?_, fun d _ y hy ↦ ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|x|, ?_⟩
    rintro _ ⟨n, rfl⟩
    have habs : ∀ k : ℤ, |(IsometryEquiv.neg ℝ ^ k) x| = |x| := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, IsometryEquiv.mul_apply]
        change |-((IsometryEquiv.neg ℝ ^ (m : ℤ)) x)| = |x|
        rw [abs_neg, ih]
      | pred m ih =>
        rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one,
          IsometryEquiv.mul_apply]
        change |-((IsometryEquiv.neg ℝ ^ (-(m : ℤ))) x)| = |x|
        rw [abs_neg, ih]
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (habs n).le
  · rw [mem_approxFixSingle_iff, Real.dist_eq] at hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    change |-y - y| ≤ d at hy
    rw [show -y - y = -(2 * y) by ring, abs_neg, abs_mul, abs_two] at hy
    linarith

/-- Reflection $x \mapsto -x$ on $\mathbb{R}$ is not $0$-thin elliptic at $0$. -/
theorem not_isThinEllipticAt_neg_real_zero :
    ¬ IsThinEllipticAt (IsometryEquiv.neg ℝ) 0 0 := by
  intro h
  have hmem : (1 : ℝ) ∈ approxFixSingle (IsometryEquiv.neg ℝ) 2 := by
    rw [mem_approxFixSingle_iff, Real.dist_eq]
    change |-(1 : ℝ) - 1| ≤ 2
    norm_num
  have hball := Metric.mem_ball.mp (h.subset_ball (by norm_num : (0 : ℝ) ≤ 2) hmem)
  rw [Real.dist_eq] at hball
  norm_num at hball

/-- Reflection $x \mapsto -x$ on $\mathbb{R}$ is $\alpha$-thin elliptic for every $\alpha > 0$. -/
theorem isThinElliptic_neg_real {α : ℝ} (hα : 0 < α) :
    IsThinElliptic (IsometryEquiv.neg ℝ) α :=
  (isThinEllipticAt_neg_real hα).isThinElliptic

/-- Reflection $x \mapsto -x$ on $\mathbb{R}$ is never $\alpha$-thin loxodromic. -/
theorem not_isThinLoxodromic_neg_real (α : ℝ) :
    ¬ IsThinLoxodromic (IsometryEquiv.neg ℝ) α := fun h ↦
  (isThinElliptic_neg_real zero_lt_one).isEllipticIsometry.not_isLoxodromicIsometry
    h.isLoxodromicIsometry

/-- Unit translation $x \mapsto x + 1$ on $\mathbb{R}$ is $0$-thin loxodromic. -/
theorem isThinLoxodromic_addRight_real :
    IsThinLoxodromic (IsometryEquiv.addRight (1 : ℝ)) 0 := by
  let γ : ℝ ≃ᵢ ℝ := IsometryEquiv.addRight (1 : ℝ)
  have hγ1 : ∀ x : ℝ, γ x = x + 1 := fun _ ↦ rfl
  have hγinv1 : ∀ x : ℝ, γ⁻¹ x = x - 1 := fun _ ↦ rfl
  have hpow : ∀ (n : ℕ) (x : ℝ), (γ ^ n) x = x + (n : ℝ) := fun n x ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [add_comm m 1, pow_add, pow_one, IsometryEquiv.mul_apply, ih, hγ1]
      push_cast; ring
  have hinv_pow : ∀ (n : ℕ) (x : ℝ), (γ⁻¹ ^ n) x = x - (n : ℝ) := fun n x ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [add_comm m 1, pow_add, pow_one, IsometryEquiv.mul_apply, ih, hγinv1]
      push_cast; ring
  have hτ : ∀ x : ℝ, isometryStableTranslationLength γ x = 1 := fun x ↦ by
    rw [isometryStableTranslationLength_def]
    have hrange :
        (Set.range fun n : ℕ ↦ dist x ((γ ^ (n + 1)) x) / ((n + 1 : ℕ) : ℝ)) = {1} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ⟨0, ?_⟩⟩
      · rintro ⟨n, rfl⟩
        rw [hpow, Real.dist_eq,
          show x - (x + ((n + 1 : ℕ) : ℝ)) = -((n + 1 : ℕ) : ℝ) by ring,
          abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
          div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
      · rw [hr, zero_add, pow_one, Real.dist_eq]
        change |x - (x + 1)| / ((1 : ℕ) : ℝ) = 1
        norm_num
    rw [hrange, csInf_singleton]
  have hγ : IsLoxodromicIsometry γ := ⟨0, by rw [hτ 0]; exact zero_lt_one⟩
  have hc : IsLocalQuasiGeodesic 1 1 0 Set.univ (id : ℝ → ℝ) := fun a b _ _ _ ↦
    ⟨le_rfl, le_rfl, fun s t ↦ by simp [Subtype.dist_eq]⟩
  refine ⟨hγ, fun d _ y hy ↦ ?_⟩
  have hneg : GromovSeqEquiv y (fun n : ℕ ↦ (γ⁻¹ ^ n) y) (fun n : ℕ ↦ -(n : ℝ)) := fun M ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (max M 0 + |y|)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmR : max M 0 + |y| ≤ (m : ℝ) := hN.trans (Nat.cast_le.mpr hm)
    have hnR : max M 0 + |y| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    have hyn : 0 ≤ y + (n : ℝ) := by linarith [le_max_right M 0, neg_abs_le y]
    simp only [hinv_pow, gromovProduct_eq, Real.dist_eq, sub_sub_cancel, sub_neg_eq_add]
    rw [abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg hyn]
    rcases abs_cases (y - (m : ℝ) + (n : ℝ)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith [le_max_left M 0, le_abs_self y, neg_abs_le y]
  have hpos : GromovSeqEquiv y (fun n : ℕ ↦ (γ ^ n) y) (fun n : ℕ ↦ (n : ℝ)) := fun M ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (max M 0 + |y|)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmR : max M 0 + |y| ≤ (m : ℝ) := hN.trans (Nat.cast_le.mpr hm)
    have hnR : max M 0 + |y| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    have hny : 0 ≤ (n : ℝ) - y := by linarith [le_max_right M 0, le_abs_self y]
    simp only [hpow, gromovProduct_eq, Real.dist_eq, sub_add_cancel_left, abs_neg]
    rw [abs_of_nonneg (Nat.cast_nonneg m),
      show y - (n : ℝ) = -((n : ℝ) - y) by ring, abs_neg, abs_of_nonneg hny]
    rcases abs_cases (y + (m : ℝ) - (n : ℝ)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith [le_max_left M 0, le_abs_self y, neg_abs_le y]
  have hext := extGromovProduct_le_of_isLocalQuasiGeodesic
    isGromovHyperbolicWith_zero_real hc (by norm_num : (12 : ℝ) * 0 < 1) y y
    (hγ.inv.isGromovSeq_pow y) (hγ.isGromovSeq_pow y) hneg hpos
  simp only [id_eq, dist_self, mul_zero, add_zero, ENNReal.ofReal_zero] at hext
  exact hext.trans bot_le

/-- Unit translation $x \mapsto x + 1$ on $\mathbb{R}$ is never $\alpha$-thin elliptic. -/
theorem not_isThinElliptic_addRight_real (α : ℝ) :
    ¬ IsThinElliptic (IsometryEquiv.addRight (1 : ℝ)) α := fun h ↦
  isThinLoxodromic_addRight_real.isLoxodromicIsometry.not_isEllipticIsometry h.isEllipticIsometry

end RealWitnesses

end Metric

end

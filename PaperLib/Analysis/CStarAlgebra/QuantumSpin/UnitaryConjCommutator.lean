/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.StretchedLiebRobinson
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction

import PaperLib.Analysis.CStarAlgebra.QuantumSpin.ComplexInteraction
import PaperLib.Analysis.CStarAlgebra.QuantumSpin.ConditionalExpectationTwirl
import PaperLib.Analysis.CStarAlgebra.QuantumSpin.QuasiLocalDecomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Volume-Independent Commutator Bound for Unitary Conjugations of Evolved Observables

Volume-independent commutator bounds between unitary conjugations of time-evolved local
observables `exp(-i S) τ^H_{t,u}(ι_X A) exp(i S)` and stretched-exponentially localized
interactions under standard Lean axioms.

## Main results

* `PaperLib.QuantumSpin.norm_comm_unitaryConj_timeDepHeisenberg_interaction_le`:
  volume-independent commutator bound for unitary conjugations of time-evolved local observables
  against stretched-exponentially localized interactions.

## References

* S. Bachmann, W. De Roeck, and M. Fraas, *The Adiabatic Theorem and Linear Response Theory for
  Extended Quantum Systems*, Comm. Math. Phys. 361 (2018), 997–1027.
* J. Henheik and T. Wessel, *Response Theory for Locally Gapped Systems*,
  J. Stat. Phys. 193 (2026), no. 10, Article 151.
-/

public section

noncomputable section

open Complex MeasureTheory NormedSpace SimpleGraph QuantumSpin TauCeti.QuantumSpin
open scoped Matrix Matrix.Norms.L2Operator

namespace PaperLib.QuantumSpin

private def maxGraphDistPlusOne {L : Type*} [Fintype L] (G : SimpleGraph L) : ℕ :=
  (Finset.univ.sup fun p : L × L => G.dist p.1 p.2) + 1

private theorem inclusion_expectation_congr {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {Y₁ Y₂ Λ : Finset L} (heq : Y₁ = Y₂) (h₁ : Y₁ ⊆ Λ)
    (h₂ : Y₂ ⊆ Λ) (M : Matrix (Λ → S) (Λ → S) ℂ) :
    TauCeti.QuantumSpin.inclusion h₁ (TauCeti.QuantumSpin.expectation h₁ M) =
      TauCeti.QuantumSpin.inclusion h₂ (TauCeti.QuantumSpin.expectation h₂ M) := by
  subst heq; rfl

private theorem rpow_nat_mul_exp_neg_rpow_le (k : ℕ) {δ p : ℝ} (hδ : 0 < δ) (hp : 0 < p) :
    ∃ M > 0, ∀ r : ℝ, 0 ≤ r → r ^ k * Real.exp (-δ * r ^ p) ≤ M := by
  let N : ℕ := Nat.ceil ((k : ℝ) / p)
  let M : ℝ := max 1 ((N.factorial : ℝ) / δ ^ N)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr => ?_⟩
  by_cases hr1 : r ≤ 1
  · have hexp : Real.exp (-δ * r ^ p) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le)
        (Real.rpow_nonneg hr p))
    exact ((mul_le_mul (pow_le_one₀ hr hr1) hexp (Real.exp_pos _).le zero_le_one).trans_eq
      (mul_one 1)).trans (le_max_left _ _)
  · have h1r : 1 < r := not_le.1 hr1
    have hkp : (k : ℝ) ≤ (N : ℝ) * p := (div_le_iff₀ hp).1 (Nat.le_ceil _)
    have hrk : r ^ k ≤ (r ^ p) ^ N := by
      calc r ^ k = r ^ (k : ℝ) := (Real.rpow_natCast r k).symm
        _ ≤ r ^ ((N : ℝ) * p) := Real.rpow_le_rpow_of_exponent_le h1r.le hkp
        _ = (r ^ p) ^ N := by rw [mul_comm, Real.rpow_mul hr, Real.rpow_natCast]
    have hpow := Real.pow_div_factorial_le_exp (δ * r ^ p)
      (mul_nonneg hδ.le (Real.rpow_nonneg hr p)) N
    have h1 : δ ^ N * (r ^ p) ^ N ≤ Real.exp (δ * r ^ p) * (N.factorial : ℝ) := by
      rw [← mul_pow]; exact (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos N))).1 hpow
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-δ * r ^ p)).le
    have hcancel : Real.exp (δ * r ^ p) * Real.exp (-δ * r ^ p) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h3 : ((r ^ p) ^ N * Real.exp (-δ * r ^ p)) * δ ^ N ≤ (N.factorial : ℝ) := by
      have : Real.exp (δ * r ^ p) * (N.factorial : ℝ) * Real.exp (-δ * r ^ p) = N.factorial := by
        calc _ = (Real.exp (δ * r ^ p) * Real.exp (-δ * r ^ p)) * N.factorial := by ring
          _ = N.factorial := by rw [hcancel, one_mul]
      linarith
    exact (mul_le_mul_of_nonneg_right hrk (Real.exp_pos _).le).trans
      (((le_div_iff₀ (pow_pos hδ N)).2 h3).trans (le_max_right _ _))

private theorem sum_Ico_one_div_mul_succ_le (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 := by
  let g : ℕ → ℝ := fun m => -((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
  have hshift : ∑ k ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) =
      ∑ m ∈ Finset.range N, (g (m + 1) - g m) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [g]; rw [Nat.add_comm 1 m]; push_cast; field_simp; ring
  rw [hshift, Finset.sum_range_sub g N]
  have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
  simp only [g]; norm_num at *; linarith

private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hdisj : Disjoint (t a) ((t a ∪ s.biUnion t) \ t a) :=
        Finset.disjoint_left.2 fun _ _ h2 => (Finset.mem_sdiff.1 h2).2 ‹_›
      have hsplit : ∑ b ∈ t a ∪ s.biUnion t, f b =
          ∑ b ∈ t a, f b + ∑ b ∈ (t a ∪ s.biUnion t) \ t a, f b := by
        rw [← Finset.sum_union hdisj, Finset.union_sdiff_self_eq_union,
          ← Finset.union_assoc, Finset.union_self]
      have hsdiff : ∑ b ∈ (t a ∪ s.biUnion t) \ t a, f b ≤ ∑ b ∈ s.biUnion t, f b :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => by
          rw [Finset.mem_sdiff, Finset.mem_union] at hb; exact hb.1.resolve_left hb.2)
          (fun b _ _ => hf b)
      linarith

private theorem card_le_one_add_of_volumeGrowth {L : Type*} [Fintype L] {G : SimpleGraph L}
    {D : ℕ} {Cvol : ℝ} (hvol : IsVolumeGrowthGraph G D Cvol) (hCvol : 0 ≤ Cvol)
    {Z : Finset L} {x : L} (hx : x ∈ Z) :
    (Z.card : ℝ) ≤ (1 + Cvol) + Cvol * (subsetDiam G Z) ^ D := by
  let r : ℝ := max 1 (subsetDiam G Z)
  have hsub : Z ⊆ graphBall G r x := (subset_graphBall_subsetDiam G hx).trans fun y hy => by
    rw [mem_graphBall_iff] at hy ⊢; exact hy.trans (le_max_right _ _)
  have hcard : (Z.card : ℝ) ≤ 1 + Cvol * r ^ D := (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
    ((isVolumeGrowthGraph_def G D Cvol).1 hvol x r (zero_lt_one.trans_le (le_max_left _ _)))
  have hrpow : r ^ D ≤ 1 + (subsetDiam G Z) ^ D := by
    dsimp only [r]
    rcases le_total (subsetDiam G Z) 1 with hd | hd
    · rw [max_eq_left hd, one_pow]; linarith [pow_nonneg (subsetDiam_nonneg G Z) D]
    · rw [max_eq_right hd]; linarith
  linarith [mul_le_mul_of_nonneg_left hrpow hCvol]

private theorem localHamiltonian_univ_eq_sum_nonempty {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (Φ : TauCeti.QuantumSpin.Interaction ℂ L S) :
    Φ.localHamiltonian Finset.univ =
      ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
        TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) := by
  rw [Interaction.localHamiltonian_def]
  have hbij :
      (∑ Z ∈ (Finset.univ : Finset L).powerset.attach,
        TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Z.2) (Φ Z.1)) =
      ∑ Z : Finset L, TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) :=
    Finset.sum_bij (fun Z _ => Z.1) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun Z _ => ⟨⟨Z, Finset.mem_powerset.2 (Finset.subset_univ Z)⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij, ← Finset.sum_filter_add_sum_filter_not Finset.univ Finset.Nonempty]
  have hzero : ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => ¬Z.Nonempty),
      TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) = 0 :=
    Finset.sum_eq_zero fun Z hZ => by
      have hZe : Z = ∅ := Finset.not_nonempty_iff_eq_empty.1 (Finset.mem_filter.1 hZ).2
      subst hZe; simp [Φ.apply_empty]
  rw [hzero, add_zero]

private theorem timeDepUnitary_const_eq_exp_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (hK : K.IsHermitian) (s : ℝ) :
    timeDepUnitary (fun _ => K) s 0 = NormedSpace.exp (-(Complex.I * (s : ℂ)) • K) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
  let V : ℝ → Matrix ι ι ℂ := fun u => timeDepUnitary (fun _ => K) u 0
  let E : ℝ → Matrix ι ι ℂ := fun u => NormedSpace.exp (-(Complex.I * (u : ℂ)) • K)
  let h : ℝ → Matrix ι ι ℂ := fun u => (V u)ᴴ * E u
  have hE_eq : ∀ u : ℝ, E u = NormedSpace.exp (u • (-(Complex.I • K))) := fun u => by
    dsimp only [E]; congr 1; rw [← Complex.coe_smul, smul_neg, ← neg_smul, smul_smul]; congr 1; ring
  have hV_deriv : ∀ u : ℝ, HasDerivAt (fun r => (V r)ᴴ) ((V u)ᴴ * (Complex.I • K)) u :=
    fun u => hasDerivAt_timeDepUnitary_conjTranspose continuous_const (fun _ => hK) 0 u
  have hE_deriv : ∀ u : ℝ, HasDerivAt E ((-(Complex.I • K)) * E u) u := fun u => by
    simpa only [← hE_eq] using hasDerivAt_exp_smul_const' (-(Complex.I • K)) u
  have hh_deriv : ∀ u : ℝ, HasDerivAt h 0 u := fun u => by
    refine ((hV_deriv u).mul (hE_deriv u)).congr_deriv ?_; noncomm_ring
  have hh0 : h 0 = 1 := by
    simp [h, V, E, timeDepUnitary_self continuous_const (fun _ => hK) 0]
  have hhs : h s = 1 :=
    (is_const_of_deriv_eq_zero (fun u => (hh_deriv u).differentiableAt)
      (fun u => (hh_deriv u).deriv) s 0).trans hh0
  have hVV := timeDepUnitary_mul_conjTranspose_self continuous_const (fun _ => hK) s 0
  calc V s = V s * ((V s)ᴴ * E s) := by rw [show (V s)ᴴ * E s = h s from rfl, hhs, Matrix.mul_one]
    _ = (V s * (V s)ᴴ) * E s := by simp only [Matrix.mul_assoc]
    _ = E s := by rw [hVV, Matrix.one_mul]

private theorem exp_I_mul_conj_eq_timeDepHeisenberg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (hK : K.IsHermitian) (s : ℝ) (W : Matrix ι ι ℂ) :
    NormedSpace.exp ((Complex.I * (s : ℂ)) • K) * W *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • K) =
      timeDepHeisenberg (fun _ => K) s 0 W := by
  have hV := timeDepUnitary_const_eq_exp_neg K hK s
  have hVs : (timeDepUnitary (fun _ => K) s 0)ᴴ =
      NormedSpace.exp ((Complex.I * (s : ℂ)) • K) := by
    rw [hV, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hK.eq]; congr 1; simp [neg_mul]
  rw [timeDepHeisenberg_def, hVs, hV]

private theorem l2_opNorm_comm_unitaryConj_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_op M R_op : Matrix ι ι ℂ) (hS : S_op.IsHermitian) :
    ‖(NormedSpace.exp (-Complex.I • S_op) * M * NormedSpace.exp (Complex.I • S_op)) * R_op -
        R_op * (NormedSpace.exp (-Complex.I • S_op) * M * NormedSpace.exp (Complex.I • S_op))‖ =
      ‖M * timeDepHeisenberg (fun _ => S_op) 1 0 R_op -
        timeDepHeisenberg (fun _ => S_op) 1 0 R_op * M‖ := by
  have hU_mem : NormedSpace.exp (-Complex.I • S_op) ∈ Matrix.unitaryGroup ι ℂ := by
    have heq := timeDepUnitary_const_eq_exp_neg S_op hS 1
    simp only [Complex.ofReal_one, mul_one] at heq
    rw [← heq]
    exact timeDepUnitary_mem_unitaryGroup continuous_const (fun _ => hS) 1 0
  let U : Matrix.unitaryGroup ι ℂ := ⟨NormedSpace.exp (-Complex.I • S_op), hU_mem⟩
  have hU_star : (U : Matrix ι ι ℂ)ᴴ = NormedSpace.exp (Complex.I • S_op) := by
    change (NormedSpace.exp (-Complex.I • S_op))ᴴ = _
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hS.eq]
    congr 1; simp [Complex.conj_I]
  have hUU : (U : Matrix ι ι ℂ) * NormedSpace.exp (Complex.I • S_op) = 1 := by
    rw [← hU_star]; exact Unitary.mul_star_self_of_mem hU_mem
  have hR_conj : timeDepHeisenberg (fun _ => S_op) 1 0 R_op =
      NormedSpace.exp (Complex.I • S_op) * R_op * (U : Matrix ι ι ℂ) := by
    have h := exp_I_mul_conj_eq_timeDepHeisenberg S_op hS 1 R_op
    simp only [Complex.ofReal_one, mul_one] at h; exact h.symm
  have hid : (NormedSpace.exp (-Complex.I • S_op) * M * NormedSpace.exp (Complex.I • S_op)) * R_op -
        R_op * (NormedSpace.exp (-Complex.I • S_op) * M * NormedSpace.exp (Complex.I • S_op)) =
      (U : Matrix ι ι ℂ) * (M * timeDepHeisenberg (fun _ => S_op) 1 0 R_op -
        timeDepHeisenberg (fun _ => S_op) 1 0 R_op * M) * (U : Matrix ι ι ℂ)ᴴ := by
    rw [hR_conj, hU_star]
    calc ((U : Matrix ι ι ℂ) * M * NormedSpace.exp (Complex.I • S_op)) * R_op -
          R_op * ((U : Matrix ι ι ℂ) * M * NormedSpace.exp (Complex.I • S_op))
        = (U : Matrix ι ι ℂ) * M * (NormedSpace.exp (Complex.I • S_op) * R_op *
            ((U : Matrix ι ι ℂ) * NormedSpace.exp (Complex.I • S_op))) -
          ((U : Matrix ι ι ℂ) * NormedSpace.exp (Complex.I • S_op)) * R_op *
            (U : Matrix ι ι ℂ) * M * NormedSpace.exp (Complex.I • S_op) := by
          rw [hUU, Matrix.mul_one, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by noncomm_ring
  rw [hid, l2_opNorm_unitary_conj_eq]

private theorem setDist_eq_min_dist {L : Type*} (G : SimpleGraph L)
    {Z Y : Finset L} (hZ : Z.Nonempty) (hY : Y.Nonempty) :
    ∃ z ∈ Z, ∃ y ∈ Y, setDist G Z Y = (G.dist z y : ℝ) := by
  classical
  obtain ⟨⟨z₀, y₀⟩, hzy, hmin⟩ := (Z ×ˢ Y).exists_min_image (fun p : L × L => G.dist p.1 p.2)
    (hZ.product hY)
  rcases Finset.mem_product.1 hzy with ⟨hz₀, hy₀⟩
  refine ⟨z₀, hz₀, y₀, hy₀, le_antisymm (setDist_le_dist G hz₀ hy₀) ?_⟩
  rw [setDist_def]
  refine le_csInf ⟨(G.dist z₀ y₀ : ℝ), z₀, hz₀, y₀, hy₀, rfl⟩ ?_
  rintro _ ⟨z, hz, y, hy, rfl⟩
  exact Nat.cast_le.2 (hmin ⟨z, y⟩ (Finset.mem_product.2 ⟨hz, hy⟩))

private theorem sum_exp_neg_graph_dist_le {D : ℕ} {Cvol b_S p_S : ℝ}
    (hCvol : 0 ≤ Cvol) (hbS : 0 < b_S) (hpS0 : 0 < p_S) :
    ∃ K_sum > 0, ∀ {L : Type*} [Fintype L] (G : SimpleGraph L),
      IsVolumeGrowthGraph G D Cvol →
      ∀ (y : L), ∑ z : L, Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) ≤ K_sum := by
  obtain ⟨L₂, _, hL₂⟩ := rpow_nat_mul_exp_neg_rpow_le 2 (half_pos hbS) hpS0
  obtain ⟨LD₂, _, hLD₂⟩ := rpow_nat_mul_exp_neg_rpow_le (D + 2) (half_pos hbS) hpS0
  let K_sum : ℝ := (1 + Cvol) + 2 * (L₂ + Cvol * LD₂)
  refine ⟨K_sum, by positivity, fun {L} _ G hvol y => ?_⟩
  classical
  let N : ℕ := maxGraphDistPlusOne G
  have hcov : (Finset.univ : Finset L) ⊆
      (Finset.range (N + 1)).biUnion (fun m => Finset.univ.filter fun z : L => G.dist y z = m) :=
    fun z _ => Finset.mem_biUnion.2 ⟨G.dist y z, Finset.mem_range.2 (Nat.lt_succ_of_le
      ((Finset.le_sup (b := (y, z)) (f := fun p : L × L => G.dist p.1 p.2)
        (Finset.mem_univ _)).trans (Nat.le_succ _))),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have hsum_le : ∑ z : L, Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) ≤
      ∑ m ∈ Finset.range (N + 1), ∑ z ∈ Finset.univ.filter (fun z : L => G.dist y z = m),
        Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => (Real.exp_pos _).le).trans
      (sum_biUnion_le_of_nonneg _ _ fun _ => (Real.exp_pos _).le)
  have hm0 : ∑ z ∈ Finset.univ.filter (fun z : L => G.dist y z = 0),
      Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) ≤ 1 + Cvol := by
    have hsub : Finset.univ.filter (fun z : L => G.dist y z = 0) ⊆ graphBall G 1 y := by
      intro z hz; rw [mem_graphBall_iff, (Finset.mem_filter.1 hz).2]; norm_num
    have hcard : ((Finset.univ.filter (fun z : L => G.dist y z = 0)).card : ℝ) ≤ 1 + Cvol := by
      have h1 := (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
        ((isVolumeGrowthGraph_def G D Cvol).1 hvol y 1 zero_lt_one)
      simpa using h1
    calc _ = ∑ _z ∈ Finset.univ.filter (fun z : L => G.dist y z = 0), (1 : ℝ) :=
          Finset.sum_congr rfl fun z hz => by
            simp [(Finset.mem_filter.1 hz).2, Real.zero_rpow hpS0.ne']
      _ ≤ 1 + Cvol := by simpa using hcard
  have hms : ∀ m ∈ Finset.range N,
      ∑ z ∈ Finset.univ.filter (fun z : L => G.dist y z = m + 1),
        Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) ≤
        2 * (L₂ + Cvol * LD₂) * ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1))) :=
    fun m _ => by
      let k : ℕ := m + 1
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
      have hsub : Finset.univ.filter (fun z : L => G.dist y z = k) ⊆ graphBall G (k : ℝ) y := by
        intro z hz; rw [mem_graphBall_iff, (Finset.mem_filter.1 hz).2]
      have hcard : ((Finset.univ.filter (fun z : L => G.dist y z = k)).card : ℝ) ≤
          1 + Cvol * (k : ℝ) ^ D := (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
        ((isVolumeGrowthGraph_def G D Cvol).1 hvol y (k : ℝ) hk_pos)
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hk_sq : (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
      have hterm : ((Finset.univ.filter (fun z : L => G.dist y z = k)).card : ℝ) *
            Real.exp (-(b_S / 2) * (k : ℝ) ^ p_S) ≤
          2 * (L₂ + Cvol * LD₂) * ((1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        calc ((Finset.univ.filter (fun z : L => G.dist y z = k)).card : ℝ) *
                Real.exp (-(b_S / 2) * (k : ℝ) ^ p_S) * ((k : ℝ) * ((k : ℝ) + 1))
            = ((Finset.univ.filter (fun z : L => G.dist y z = k)).card : ℝ) *
                ((k : ℝ) * ((k : ℝ) + 1)) * Real.exp (-(b_S / 2) * (k : ℝ) ^ p_S) := by ring
          _ ≤ (1 + Cvol * (k : ℝ) ^ D) * (2 * (k : ℝ) ^ 2) *
                Real.exp (-(b_S / 2) * (k : ℝ) ^ p_S) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hcard hk_sq (by positivity) (by positivity))
                (Real.exp_pos _).le
          _ = 2 * ((k : ℝ) ^ 2 * Real.exp (-(b_S / 2) * (k : ℝ) ^ p_S) +
                Cvol * ((k : ℝ) ^ (D + 2) * Real.exp (-(b_S / 2) * (k : ℝ) ^ p_S))) := by
              rw [pow_add]; ring
          _ ≤ 2 * (L₂ + Cvol * LD₂) := by
              have := hL₂ (k : ℝ) hk_pos.le; have := hLD₂ (k : ℝ) hk_pos.le; gcongr
      calc _ = ((Finset.univ.filter (fun z : L => G.dist y z = k)).card : ℝ) *
              Real.exp (-(b_S / 2) * (k : ℝ) ^ p_S) := by
            rw [Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.1 hz).2],
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := hterm
  calc ∑ z : L, Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S)
      ≤ _ := hsum_le
    _ = (∑ z ∈ Finset.univ.filter (fun z : L => G.dist y z = 0),
            Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S)) +
          ∑ m ∈ Finset.range N, ∑ z ∈ Finset.univ.filter (fun z : L => G.dist y z = m + 1),
            Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) :=
        (Finset.sum_range_succ' _ N).trans (add_comm _ _)
    _ ≤ (1 + Cvol) + ∑ m ∈ Finset.range N, 2 * (L₂ + Cvol * LD₂) *
          ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1))) :=
        add_le_add hm0 (Finset.sum_le_sum hms)
    _ = (1 + Cvol) + 2 * (L₂ + Cvol * LD₂) *
          ∑ k ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
        rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        congr 2; exact Finset.sum_congr rfl fun m _ => by rw [Nat.add_comm 1 m]
    _ ≤ (1 + Cvol) + 2 * (L₂ + Cvol * LD₂) * 1 :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left (sum_Ico_one_div_mul_succ_le N) (by positivity)) _
    _ = K_sum := by dsimp only [K_sum]; ring

private theorem comm_unitaryConj_inclusion_localHamiltonian_le
    {D : ℕ} {Cvol b_S p_S C_S b_R p_R : ℝ}
    (hCvol : 0 ≤ Cvol) (hbS : 0 < b_S) (hpS0 : 0 < p_S) (hpS1 : p_S ≤ 1) (hCS : 0 < C_S)
    (hbR : 0 < b_R) (hpR0 : 0 < p_R) :
    ∃ C_A > 0, ∀ {L S : Type*} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ_S Φ_R : TauCeti.QuantumSpin.Interaction ℂ L S),
        sltInteractionNorm G b_S p_S Φ_S ≤ C_S →
        ∀ {Y : Finset L} (hY : Y ⊆ Finset.univ) (B : Matrix (Y → S) (Y → S) ℂ),
          let S_op := Φ_S.localHamiltonian Finset.univ
          let R_op := Φ_R.localHamiltonian Finset.univ
          ‖(NormedSpace.exp (-Complex.I • S_op) * TauCeti.QuantumSpin.inclusion hY B *
              NormedSpace.exp (Complex.I • S_op)) * R_op -
            R_op * (NormedSpace.exp (-Complex.I • S_op) * TauCeti.QuantumSpin.inclusion hY B *
              NormedSpace.exp (Complex.I • S_op))‖ ≤
            C_A * ‖B‖ * (Y.card : ℝ) * sltInteractionNorm G b_R p_R Φ_R := by
  let v_S : ℝ := stretchedExpVelocity D Cvol b_S (b_S / 2) p_S p_S C_S
  have hvS_pos : 0 < v_S := stretchedExpVelocity_pos hCvol hbS (Or.inr (half_lt_self hbS)) hCS
  obtain ⟨M₀, _, hM₀⟩ := rpow_nat_mul_exp_neg_rpow_le 0 hbR hpR0
  obtain ⟨MD, _, hMD⟩ := rpow_nat_mul_exp_neg_rpow_le D hbR hpR0
  let M_R : ℝ := (1 + Cvol) * M₀ + Cvol * MD
  obtain ⟨K_sum, _, hK_sum⟩ := sum_exp_neg_graph_dist_le (D := D) hCvol hbS hpS0
  let C_A : ℝ := 2 * Real.exp v_S * M_R * K_sum
  have hCA_pos : 0 < C_A := by positivity
  refine ⟨C_A, hCA_pos, fun {L} {S} _ _ _ _ _ _ G hG hvol Φ_S Φ_R hΦS Y hY B => ?_⟩
  dsimp only
  set S_op := Φ_S.localHamiltonian Finset.univ
  set R_op := Φ_R.localHamiltonian Finset.univ
  have hS : S_op.IsHermitian := Φ_S.isHermitian_localHamiltonian Finset.univ
  rw [l2_opNorm_comm_unitaryConj_eq S_op (TauCeti.QuantumSpin.inclusion hY B) R_op hS]
  by_cases hYe : Y.Nonempty
  · have hW_slt : ∀ x : L, ∑ Z' ∈ Finset.univ.filter (fun Z' : Finset L => x ∈ Z'),
        ‖Φ_S Z'‖ / stretchedExp b_S p_S (subsetDiam G Z') ≤ C_S := fun x => by
      rw [← siteSltNorm_def]; exact (siteSltNorm_le_sltInteractionNorm G b_S p_S Φ_S x).trans hΦS
    have hR_sum : R_op = ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
        TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ_R Z) :=
      localHamiltonian_univ_eq_sum_nonempty Φ_R
    rw [hR_sum, timeDepHeisenberg_def]
    have hconj_sum : (timeDepUnitary (fun _ => S_op) 1 0)ᴴ *
          (∑ Z ∈ Finset.univ.filter Finset.Nonempty,
            TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ_R Z)) *
          timeDepUnitary (fun _ => S_op) 1 0 =
        ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
          timeDepHeisenberg (fun _ => S_op) 1 0
            (TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ_R Z)) := by
      simp only [Finset.mul_sum, Finset.sum_mul, timeDepHeisenberg_def]
    rw [hconj_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hZ_term : ∀ Z ∈ Finset.univ.filter Finset.Nonempty,
        ‖TauCeti.QuantumSpin.inclusion hY B *
            timeDepHeisenberg (fun _ => S_op) 1 0
              (TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ_R Z)) -
          timeDepHeisenberg (fun _ => S_op) 1 0
              (TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ_R Z)) *
            TauCeti.QuantumSpin.inclusion hY B‖ ≤
          2 * ‖Φ_R Z‖ * ‖B‖ * (Z.card : ℝ) * Real.exp v_S *
            Real.exp (-(b_S / 2) * (setDist G Z Y) ^ p_S) := fun Z hZ => by
      have hZe : Z.Nonempty := (Finset.mem_filter.1 hZ).2
      rw [norm_sub_rev]
      by_cases hd : Disjoint Z Y
      · have hlr := commutator_l2_opNorm_timeDepHeisenberg_stretchedExp_le (L := L) (S := S) G hG
          hvol hCvol hbS (half_pos hbS) hpS0 le_rfl hpS1 (Or.inr (half_lt_self hbS)) hCS
          (fun _ => Φ_S) (fun _ => continuous_const) (zero_le_one : (0 : ℝ) ≤ 1)
          (fun Z' => ‖Φ_S Z'‖) (fun _ => norm_nonneg _) (fun _ _ _ => le_rfl) hW_slt
          (Finset.subset_univ Z) hY hd (Φ_R Z) B
        simpa only [sub_zero, mul_one, v_S] using hlr
      · have hsd0 : setDist G Z Y = 0 := setDist_eq_zero_of_not_disjoint G hd
        have hN := l2_opNorm_timeDepHeisenberg (H := fun _ => S_op) continuous_const
          (fun _ => hS) 1 0 (TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ_R Z))
        have hB := l2_opNorm_inclusion_le hY B
        have hI := l2_opNorm_inclusion_le (Finset.subset_univ Z) (Φ_R Z)
        have hcomm : ‖timeDepHeisenberg (fun _ => S_op) 1 0
              (TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ_R Z)) *
              TauCeti.QuantumSpin.inclusion hY B -
            TauCeti.QuantumSpin.inclusion hY B *
              timeDepHeisenberg (fun _ => S_op) 1 0
              (TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ_R Z))‖ ≤
            2 * ‖Φ_R Z‖ * ‖B‖ := by
          have hm1 := (Matrix.l2_opNorm_mul _ (TauCeti.QuantumSpin.inclusion hY B)).trans
            (mul_le_mul (hN.le.trans hI) hB (norm_nonneg _) (norm_nonneg _))
          have hm2 := (Matrix.l2_opNorm_mul (TauCeti.QuantumSpin.inclusion hY B) _).trans
            (mul_le_mul hB (hN.le.trans hI) (norm_nonneg _) (norm_nonneg _))
          linarith [norm_sub_le
            (timeDepHeisenberg (fun _ => S_op) 1 0
              (TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ_R Z)) *
              TauCeti.QuantumSpin.inclusion hY B)
            (TauCeti.QuantumSpin.inclusion hY B *
              timeDepHeisenberg (fun _ => S_op) 1 0
              (TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ_R Z)))]
        rw [hsd0, Real.zero_rpow hpS0.ne', mul_zero, Real.exp_zero, mul_one]
        have hZ1 : (1 : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hZe.card_pos
        have hev : (1 : ℝ) ≤ Real.exp v_S := Real.one_le_exp hvS_pos.le
        calc _ ≤ 2 * ‖Φ_R Z‖ * ‖B‖ * 1 * 1 := by simpa only [mul_one] using hcomm
          _ ≤ 2 * ‖Φ_R Z‖ * ‖B‖ * (Z.card : ℝ) * Real.exp v_S := by gcongr
    have hZ_abs : ∀ Z : Finset L, ∃ y z : L, Z.Nonempty →
        y ∈ Y ∧ z ∈ Z ∧
          2 * ‖Φ_R Z‖ * ‖B‖ * (Z.card : ℝ) * Real.exp v_S *
            Real.exp (-(b_S / 2) * (setDist G Z Y) ^ p_S) ≤
          2 * ‖B‖ * Real.exp v_S * M_R * (‖Φ_R Z‖ / stretchedExp b_R p_R (subsetDiam G Z)) *
            Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) := fun Z => by
      by_cases hZe : Z.Nonempty
      · obtain ⟨z, hz, y, hy, hsd⟩ := setDist_eq_min_dist G hZe hYe
        refine ⟨y, z, fun _ => ⟨hy, hz, ?_⟩⟩
        rw [hsd, G.dist_comm (u := z) (v := y)]
        set d : ℝ := subsetDiam G Z
        have hd_nn : 0 ≤ d := subsetDiam_nonneg G Z
        have hcard := card_le_one_add_of_volumeGrowth hvol hCvol hz
        have hmom : (Z.card : ℝ) * stretchedExp b_R p_R d ≤ M_R := by
          rw [stretchedExp_def]
          calc (Z.card : ℝ) * Real.exp (-b_R * d ^ p_R)
              ≤ ((1 + Cvol) + Cvol * d ^ D) * Real.exp (-b_R * d ^ p_R) :=
                mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
            _ = (1 + Cvol) * (d ^ 0 * Real.exp (-b_R * d ^ p_R)) +
                  Cvol * (d ^ D * Real.exp (-b_R * d ^ p_R)) := by rw [pow_zero, one_mul]; ring
            _ ≤ M_R := by have := hM₀ d hd_nn; have := hMD d hd_nn; dsimp only [M_R]; gcongr
        calc 2 * ‖Φ_R Z‖ * ‖B‖ * (Z.card : ℝ) * Real.exp v_S *
                Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S)
            = 2 * ‖B‖ * Real.exp v_S * ((Z.card : ℝ) * stretchedExp b_R p_R d) *
                (‖Φ_R Z‖ / stretchedExp b_R p_R d) *
                Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) := by
              have hne := (stretchedExp_pos b_R p_R d).ne'; field_simp [hne]
          _ ≤ 2 * ‖B‖ * Real.exp v_S * M_R * (‖Φ_R Z‖ / stretchedExp b_R p_R d) *
                Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) := by
              gcongr; exact div_nonneg (norm_nonneg _) (stretchedExp_pos _ _ _).le
      · obtain ⟨y₀, _⟩ := hYe
        exact ⟨y₀, y₀, fun h => False.elim (hZe h)⟩
    choose y_of z_of hZ_pt using hZ_abs
    let term : Finset L → ℝ := fun Z =>
      ‖Φ_R Z‖ / stretchedExp b_R p_R (subsetDiam G Z)
    have hpair_sum :
        ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
            2 * ‖Φ_R Z‖ * ‖B‖ * (Z.card : ℝ) * Real.exp v_S *
              Real.exp (-(b_S / 2) * (setDist G Z Y) ^ p_S) ≤
          2 * ‖B‖ * Real.exp v_S * M_R *
            ∑ y ∈ Y, ∑ z : L,
              Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) *
                ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z), term Z := by
      have h1 : ∀ Z ∈ Finset.univ.filter Finset.Nonempty,
          2 * ‖Φ_R Z‖ * ‖B‖ * (Z.card : ℝ) * Real.exp v_S *
              Real.exp (-(b_S / 2) * (setDist G Z Y) ^ p_S) ≤
            ∑ y ∈ Y, ∑ z : L, if y_of Z = y ∧ z_of Z = z then
              2 * ‖B‖ * Real.exp v_S * M_R * term Z *
                Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) else 0 := fun Z hZ => by
        obtain ⟨hyZ, _, hpt⟩ := hZ_pt Z (Finset.mem_filter.1 hZ).2
        have hinner : ∀ y ∈ Y, (∑ z : L, if y_of Z = y ∧ z_of Z = z then
            2 * ‖B‖ * Real.exp v_S * M_R * term Z *
              Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) else 0) =
            if y_of Z = y then 2 * ‖B‖ * Real.exp v_S * M_R * term Z *
              Real.exp (-(b_S / 2) * (G.dist y (z_of Z) : ℝ) ^ p_S) else 0 := fun y _ => by
          by_cases hy : y_of Z = y
          · simp only [hy, true_and, ite_true]
            rw [Finset.sum_eq_single (z_of Z)]
            · simp
            · intro z _ hne; exact ite_eq_right_iff.mpr fun h => absurd h.symm hne
            · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
          · simp only [hy, false_and, ite_false, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single (y_of Z)]
        · simpa [term] using hpt
        · intro y _ hne; exact ite_eq_right_iff.mpr fun h => absurd h.symm hne
        · intro hnot; exact False.elim (hnot hyZ)
      calc _ ≤ ∑ Z ∈ Finset.univ.filter Finset.Nonempty, ∑ y ∈ Y, ∑ z : L,
              if y_of Z = y ∧ z_of Z = z then
                2 * ‖B‖ * Real.exp v_S * M_R * term Z *
                  Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) else 0 :=
            Finset.sum_le_sum h1
        _ = ∑ y ∈ Y, ∑ z : L, ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
              if y_of Z = y ∧ z_of Z = z then
                2 * ‖B‖ * Real.exp v_S * M_R * term Z *
                  Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
        _ ≤ ∑ y ∈ Y, ∑ z : L, 2 * ‖B‖ * Real.exp v_S * M_R *
              Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) *
              ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z), term Z := by
            refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
            have hsub : (Finset.univ.filter Finset.Nonempty).filter
                  (fun Z : Finset L => y_of Z = y ∧ z_of Z = z) ⊆
                Finset.univ.filter (fun Z : Finset L => z ∈ Z) := fun Z hZ => by
              have hZ1 := (Finset.mem_filter.1 hZ).1
              have hz_eq := (Finset.mem_filter.1 hZ).2.2
              have hzZ := (hZ_pt Z (Finset.mem_filter.1 hZ1).2).2.1
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz_eq ▸ hzZ⟩
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun Z _ _ => by
              dsimp only [term]
              have := stretchedExp_pos b_R p_R (subsetDiam G Z)
              positivity).trans_eq' ?_
            refine Finset.sum_congr rfl fun Z _ => by ring
        _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
    have hfinal_sum : 2 * ‖B‖ * Real.exp v_S * M_R *
          ∑ y ∈ Y, ∑ z : L,
            Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) *
              ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z), term Z ≤
        C_A * ‖B‖ * (Y.card : ℝ) * sltInteractionNorm G b_R p_R Φ_R := by
      have h1 : ∀ y ∈ Y, ∑ z : L, Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) *
            ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z), term Z ≤
          K_sum * sltInteractionNorm G b_R p_R Φ_R := fun y _ => by
        calc _ ≤ ∑ z : L, Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S) *
                sltInteractionNorm G b_R p_R Φ_R :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (by
                dsimp only [term]; rw [← siteSltNorm_def]
                exact siteSltNorm_le_sltInteractionNorm _ _ _ _ z)
                (Real.exp_pos _).le
          _ = (∑ z : L, Real.exp (-(b_S / 2) * (G.dist y z : ℝ) ^ p_S)) *
                sltInteractionNorm G b_R p_R Φ_R := by rw [← Finset.sum_mul]
          _ ≤ K_sum * sltInteractionNorm G b_R p_R Φ_R :=
              mul_le_mul_of_nonneg_right (hK_sum G hvol y) (sltInteractionNorm_nonneg _ _ _ _)
      calc _ ≤ 2 * ‖B‖ * Real.exp v_S * M_R *
              ∑ _y ∈ Y, K_sum * sltInteractionNorm G b_R p_R Φ_R :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (by positivity)
        _ = C_A * ‖B‖ * (Y.card : ℝ) * sltInteractionNorm G b_R p_R Φ_R := by
            rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [C_A]; ring
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hZ_term).trans
      (hpair_sum.trans hfinal_sum))
  · have hY0 : Y = ∅ := Finset.not_nonempty_iff_eq_empty.1 hYe
    subst hY0
    let e₀ : ((∅ : Finset L) → S) := fun i => False.elim (Finset.notMem_empty i.1 i.2)
    let c : ℂ := B e₀ e₀
    have hB : B = c • (1 : Matrix ((∅ : Finset L) → S) ((∅ : Finset L) → S) ℂ) := by
      ext f g
      have hf : f = e₀ := funext fun i => False.elim (Finset.notMem_empty i.1 i.2)
      have hg : g = e₀ := funext fun i => False.elim (Finset.notMem_empty i.1 i.2)
      subst hf; subst hg; simp [c]
    rw [hB, map_smul, map_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, one_mul,
      sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCA_pos.le (norm_nonneg _)) (Nat.cast_nonneg _))
      (sltInteractionNorm_nonneg _ _ _ _)

private theorem shiftedShell_decomp {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] [Nonempty S] (G : SimpleGraph L) {X : Finset L} (hX : X.Nonempty)
    {r₁ : ℝ} (hr₁ : 1 ≤ r₁) (O : Matrix (↥(Finset.univ : Finset L) → S)
      (↥(Finset.univ : Finset L) → S) ℂ) :
    let N : ℕ := maxGraphDistPlusOne G
    let Y_k : ℕ → Finset L := fun k => fattening G X (r₁ + (k : ℝ))
    ∃ Δ : (k : ℕ) → Matrix (Y_k k → S) (Y_k k → S) ℂ,
      O = ∑ k ∈ Finset.range (N + 1),
        TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k k)) (Δ k) ∧
      ‖Δ 0‖ ≤ ‖O‖ ∧
      ∀ m : ℕ, ‖Δ (m + 1)‖ ≤
        ‖O - TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k (m + 1)))
          (TauCeti.QuantumSpin.expectation (Finset.subset_univ (Y_k (m + 1))) O)‖ +
        ‖O - TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k m))
          (TauCeti.QuantumSpin.expectation (Finset.subset_univ (Y_k m)) O)‖ := by
  intro N Y_k
  have hmono : ∀ m : ℕ, Y_k m ⊆ Y_k (m + 1) := fun m y hy => by
    rw [mem_fattening_iff] at hy ⊢
    obtain ⟨x, hx, hd⟩ := hy
    exact ⟨x, hx, hd.trans (by push_cast; linarith)⟩
  let Δ : (k : ℕ) → Matrix (Y_k k → S) (Y_k k → S) ℂ
    | 0 => TauCeti.QuantumSpin.expectation (Finset.subset_univ (Y_k 0)) O
    | m + 1 =>
        TauCeti.QuantumSpin.expectation (Finset.subset_univ (Y_k (m + 1))) O -
          TauCeti.QuantumSpin.inclusion (hmono m)
            (TauCeti.QuantumSpin.expectation (Finset.subset_univ (Y_k m)) O)
  refine ⟨Δ, ?_, QuantumSpin.norm_expectation_le _ O, fun m => ?_⟩
  · let f : ℕ → Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ :=
      fun k => TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k k))
        (TauCeti.QuantumSpin.expectation (Finset.subset_univ (Y_k k)) O)
    have hstep : ∀ m : ℕ, TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k (m + 1)))
        (Δ (m + 1)) = f (m + 1) - f m := fun m => by
      simp only [Δ, map_sub, TauCeti.QuantumSpin.inclusion_inclusion, f]
    rw [Finset.sum_range_succ', show TauCeti.QuantumSpin.inclusion
        (Finset.subset_univ (Y_k 0)) (Δ 0) = f 0 from rfl]
    simp_rw [hstep, Finset.sum_range_sub (f := f) N, sub_add_cancel]
    have hYN : Y_k N = Finset.univ := Finset.eq_univ_iff_forall.2 fun y => by
      obtain ⟨x, hx⟩ := hX
      rw [mem_fattening_iff]
      have hle : G.dist x y ≤ Finset.univ.sup (fun p : L × L => G.dist p.1 p.2) :=
        Finset.le_sup (b := (x, y)) (f := fun p : L × L => G.dist p.1 p.2) (Finset.mem_univ _)
      have hN_eq : (N : ℝ) = ((Finset.univ.sup (fun p : L × L => G.dist p.1 p.2) : ℕ) : ℝ) + 1 := by
        dsimp only [N, maxGraphDistPlusOne]; push_cast; rfl
      have hle' : (G.dist x y : ℝ) ≤ (N : ℝ) - 1 := by
        have hcast : (G.dist x y : ℝ) ≤
            ((Finset.univ.sup (fun p : L × L => G.dist p.1 p.2) : ℕ) : ℝ) := Nat.cast_le.2 hle
        linarith
      exact ⟨x, hx, by linarith⟩
    dsimp only [f]
    rw [inclusion_expectation_congr hYN (Finset.subset_univ _) (Finset.Subset.refl _),
      TauCeti.QuantumSpin.expectation_self, TauCeti.QuantumSpin.inclusion_self,
      StarAlgHom.coe_id, id_eq]
  · rw [← l2_opNorm_inclusion_eq (Finset.subset_univ (Y_k (m + 1)))]
    have hinc : TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k (m + 1))) (Δ (m + 1)) =
        -(O - TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k (m + 1)))
            (TauCeti.QuantumSpin.expectation (Finset.subset_univ (Y_k (m + 1))) O)) +
          (O - TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k m))
            (TauCeti.QuantumSpin.expectation (Finset.subset_univ (Y_k m)) O)) := by
      simp only [Δ, map_sub, TauCeti.QuantumSpin.inclusion_inclusion]; abel
    rw [hinc]
    exact (norm_add_le _ _).trans (by rw [norm_neg])

private theorem volumeGrowth_poly_mul_exp_neg_rpow_le {D : ℕ} {Cvol b₀ p₀ L₂ LD₂ : ℝ}
    (hCvol : 0 ≤ Cvol)
    (hL₂ : ∀ r : ℝ, 0 ≤ r → r ^ 2 * Real.exp (-(b₀ / 4) * r ^ p₀) ≤ L₂)
    (hLD₂ : ∀ r : ℝ, 0 ≤ r → r ^ (D + 2) * Real.exp (-(b₀ / 4) * r ^ p₀) ≤ LD₂)
    (j : ℕ) (hj : 1 ≤ j) :
    (1 + Cvol * (1 + (j : ℝ)) ^ D) * Real.exp (-(b₀ / 4) * (j : ℝ) ^ p₀) ≤
      (2 * (L₂ + Cvol * (2 : ℝ) ^ D * LD₂)) * ((1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1))) := by
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hj)
  have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h1j : (1 + (j : ℝ)) ^ D ≤ (2 : ℝ) ^ D * (j : ℝ) ^ D := by
    calc (1 + (j : ℝ)) ^ D ≤ (2 * (j : ℝ)) ^ D :=
          pow_le_pow_left₀ (by positivity) (by linarith) D
      _ = (2 : ℝ) ^ D * (j : ℝ) ^ D := mul_pow _ _ _
  have hj_sq : (j : ℝ) * ((j : ℝ) + 1) ≤ 2 * (j : ℝ) ^ 2 := by nlinarith
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  have h1 : (1 + Cvol * (1 + (j : ℝ)) ^ D) * ((j : ℝ) * ((j : ℝ) + 1)) ≤
      (1 + Cvol * ((2 : ℝ) ^ D * (j : ℝ) ^ D)) * (2 * (j : ℝ) ^ 2) :=
    mul_le_mul (by gcongr) hj_sq (by positivity) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(b₀ / 4) * (j : ℝ) ^ p₀)).le
  calc (1 + Cvol * (1 + (j : ℝ)) ^ D) * Real.exp (-(b₀ / 4) * (j : ℝ) ^ p₀) *
          ((j : ℝ) * ((j : ℝ) + 1))
      = (1 + Cvol * (1 + (j : ℝ)) ^ D) * ((j : ℝ) * ((j : ℝ) + 1)) *
          Real.exp (-(b₀ / 4) * (j : ℝ) ^ p₀) := by ring
    _ ≤ (1 + Cvol * ((2 : ℝ) ^ D * (j : ℝ) ^ D)) * (2 * (j : ℝ) ^ 2) *
          Real.exp (-(b₀ / 4) * (j : ℝ) ^ p₀) := h2
    _ = 2 * ((j : ℝ) ^ 2 * Real.exp (-(b₀ / 4) * (j : ℝ) ^ p₀) +
          Cvol * (2 : ℝ) ^ D * ((j : ℝ) ^ (D + 2) * Real.exp (-(b₀ / 4) * (j : ℝ) ^ p₀))) := by
        rw [pow_add]; ring
    _ ≤ 2 * (L₂ + Cvol * (2 : ℝ) ^ D * LD₂) := by
        have := hL₂ (j : ℝ) hj_pos.le; have := hLD₂ (j : ℝ) hj_pos.le; gcongr

private theorem card_fattening_shifted_le {L : Type*} [Fintype L] {G : SimpleGraph L}
    {D : ℕ} {Cvol p₀ v_H c₁ : ℝ} (hvol : IsVolumeGrowthGraph G D Cvol) (hCvol : 0 ≤ Cvol)
    (hp₀0 : 0 < p₀) (hc₁_ge1 : 1 ≤ c₁) {X : Finset L} {tu : ℝ} (htu : 0 ≤ v_H * tu) (k : ℕ) :
    ((fattening G X (c₁ * (1 + v_H * tu) ^ (1 / p₀) + (k : ℝ))).card : ℝ) ≤
      (X.card : ℝ) * c₁ ^ D * (1 + v_H * tu) ^ ((D : ℝ) / p₀) *
        (1 + Cvol * (1 + (k : ℝ)) ^ D) := by
  classical
  have h1v_ge1 : 1 ≤ 1 + v_H * tu := by linarith
  have hpow_ge1 : 1 ≤ (1 + v_H * tu) ^ (1 / p₀) := Real.one_le_rpow h1v_ge1 (by positivity)
  let r₁ : ℝ := c₁ * (1 + v_H * tu) ^ (1 / p₀)
  have hr₁_ge1 : 1 ≤ r₁ :=
    one_mul (1 : ℝ) ▸ mul_le_mul hc₁_ge1 hpow_ge1 zero_le_one (by positivity)
  have hsub : fattening G X (r₁ + (k : ℝ)) ⊆
      X.biUnion (fun x => graphBall G (r₁ + (k : ℝ)) x) := fun y hy => by
    rw [mem_fattening_iff] at hy
    obtain ⟨x, hx, hd⟩ := hy
    exact Finset.mem_biUnion.2 ⟨x, hx, (mem_graphBall_iff G).2 hd⟩
  have hcard_sum : ((fattening G X (r₁ + (k : ℝ))).card : ℝ) ≤
      ∑ _x ∈ X, (1 + Cvol * (r₁ + (k : ℝ)) ^ D) := by
    have h1 : (fattening G X (r₁ + (k : ℝ))).card ≤
        ∑ x ∈ X, (graphBall G (r₁ + (k : ℝ)) x).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine (Nat.cast_le.2 h1).trans ?_
    push_cast
    exact Finset.sum_le_sum fun x _ =>
      (isVolumeGrowthGraph_def G D Cvol).1 hvol x (r₁ + (k : ℝ)) (by positivity)
  rw [Finset.sum_const, nsmul_eq_mul] at hcard_sum
  have hrk : r₁ + (k : ℝ) ≤ c₁ * (1 + v_H * tu) ^ (1 / p₀) * (1 + (k : ℝ)) := by
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk_le := le_mul_of_one_le_left hk0 hr₁_ge1
    calc r₁ + (k : ℝ) ≤ r₁ + r₁ * (k : ℝ) := by linarith
      _ = c₁ * (1 + v_H * tu) ^ (1 / p₀) * (1 + (k : ℝ)) := by dsimp only [r₁]; ring
  have hrkD : (r₁ + (k : ℝ)) ^ D ≤ c₁ ^ D * (1 + v_H * tu) ^ ((D : ℝ) / p₀) *
      (1 + (k : ℝ)) ^ D := by
    calc (r₁ + (k : ℝ)) ^ D ≤ (c₁ * (1 + v_H * tu) ^ (1 / p₀) * (1 + (k : ℝ))) ^ D :=
          pow_le_pow_left₀ (by positivity) hrk D
      _ = c₁ ^ D * ((1 + v_H * tu) ^ (1 / p₀)) ^ D * (1 + (k : ℝ)) ^ D := by
          rw [mul_pow, mul_pow]
      _ = c₁ ^ D * (1 + v_H * tu) ^ ((D : ℝ) / p₀) * (1 + (k : ℝ)) ^ D := by
          rw [← Real.rpow_natCast ((1 + v_H * tu) ^ (1 / p₀)),
            ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  have h1_cD : 1 ≤ c₁ ^ D := one_le_pow₀ hc₁_ge1
  have h1_vD : 1 ≤ (1 + v_H * tu) ^ ((D : ℝ) / p₀) :=
    Real.one_le_rpow h1v_ge1 (by positivity)
  have hbd : 1 + Cvol * (r₁ + (k : ℝ)) ^ D ≤
      c₁ ^ D * (1 + v_H * tu) ^ ((D : ℝ) / p₀) * (1 + Cvol * (1 + (k : ℝ)) ^ D) := by
    calc 1 + Cvol * (r₁ + (k : ℝ)) ^ D
        ≤ c₁ ^ D * (1 + v_H * tu) ^ ((D : ℝ) / p₀) +
            Cvol * (c₁ ^ D * (1 + v_H * tu) ^ ((D : ℝ) / p₀) * (1 + (k : ℝ)) ^ D) := by
          have h1 := mul_le_mul_of_nonneg_left hrkD hCvol
          have h11 : 1 ≤ c₁ ^ D * (1 + v_H * tu) ^ ((D : ℝ) / p₀) := by nlinarith
          linarith
      _ = _ := by ring
  exact hcard_sum.trans ((mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _)).trans_eq (by ring))

private theorem condExp_timeDepHeisenberg_shifted_tail_le
    {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L) (hG : G.Connected)
    {D : ℕ} {Cvol b₀ p₀ C₀ : ℝ} (hvol : IsVolumeGrowthGraph G D Cvol) (hCvol : 0 ≤ Cvol)
    (hb₀ : 0 < b₀) (hp₀0 : 0 < p₀) (hp₀1 : p₀ ≤ 1) (hC₀ : 0 < C₀)
    (Φ_H : ℝ → TauCeti.QuantumSpin.Interaction ℂ L S) (hΦH_cont : ∀ Z, Continuous fun s => Φ_H s Z)
    {u t : ℝ} (hut : u ≤ t) (W_H : Finset L → ℝ) (hWH0 : ∀ Z, 0 ≤ W_H Z)
    (hΦHW : ∀ s ∈ Set.Icc u t, ∀ Z, ‖Φ_H s Z‖ ≤ W_H Z)
    (hWH_slt : ∀ x : L, ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => x ∈ Z),
      W_H Z / stretchedExp b₀ p₀ (subsetDiam G Z) ≤ C₀)
    {X : Finset L} (hX : X ⊆ Finset.univ) (A : Matrix (X → S) (X → S) ℂ)
    {c₁ r : ℝ} (hc₁ : (8 / b₀) ^ (1 / p₀) ≤ c₁) (m : ℕ)
    (hr : c₁ * (1 + stretchedExpVelocity D Cvol b₀ (b₀ / 2) p₀ p₀ C₀ * (t - u)) ^ (1 / p₀) +
      (m : ℝ) ≤ r) :
    let O_t := timeDepHeisenberg (fun s => (Φ_H s).localHamiltonian Finset.univ) t u
      (TauCeti.QuantumSpin.inclusion hX A)
    ‖O_t - TauCeti.QuantumSpin.inclusion (Finset.subset_univ (fattening G X r))
      (TauCeti.QuantumSpin.expectation (Finset.subset_univ (fattening G X r)) O_t)‖ ≤
      2 * ‖A‖ * (X.card : ℝ) * Real.exp (-(b₀ / 4) * (m : ℝ) ^ p₀) := by
  let v_H : ℝ := stretchedExpVelocity D Cvol b₀ (b₀ / 2) p₀ p₀ C₀
  have hvH_pos : 0 < v_H := stretchedExpVelocity_pos hCvol hb₀ (Or.inr (half_lt_self hb₀)) hC₀
  have hvtu_nn : 0 ≤ v_H * (t - u) := mul_nonneg hvH_pos.le (sub_nonneg.2 hut)
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) hc₁
  have h1v_pos : 0 < 1 + v_H * (t - u) := by linarith
  let r₁ : ℝ := c₁ * (1 + v_H * (t - u)) ^ (1 / p₀)
  have hr₁_pos : 0 < r₁ := mul_pos hc₁_pos (Real.rpow_pos_of_pos h1v_pos _)
  have hge : r₁ + (m : ℝ) ≤ r := hr
  have hr_pos : 0 < r := lt_of_lt_of_le (add_pos_of_pos_of_nonneg hr₁_pos (Nat.cast_nonneg m)) hge
  have hlr := l2_opNorm_sub_condExp_timeDepHeisenberg_le (L := L) (S := S) G hG hvol hCvol
    hb₀ (half_pos hb₀) hp₀0 le_rfl hp₀1 (Or.inr (half_lt_self hb₀)) hC₀ Φ_H hΦH_cont hut
    W_H hWH0 hΦHW hWH_slt hX A hr_pos
  have hr1_pow : (8 / b₀) * (1 + v_H * (t - u)) ≤ r₁ ^ p₀ := by
    have hge : (8 / b₀) ^ (1 / p₀) * (1 + v_H * (t - u)) ^ (1 / p₀) ≤ r₁ :=
      mul_le_mul_of_nonneg_right hc₁ (by positivity)
    calc (8 / b₀) * (1 + v_H * (t - u))
        = ((8 / b₀) ^ (1 / p₀) * (1 + v_H * (t - u)) ^ (1 / p₀)) ^ p₀ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity), one_div_mul_cancel hp₀0.ne',
            Real.rpow_one, Real.rpow_one]
      _ ≤ r₁ ^ p₀ := Real.rpow_le_rpow (by positivity) hge hp₀0.le
  have hrm_pow : (r₁ ^ p₀ + (m : ℝ) ^ p₀) / 2 ≤ r ^ p₀ := by
    have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 := Real.rpow_le_rpow (by positivity)
      ((le_add_of_nonneg_right hm_nn).trans hr) hp₀0.le
    have h2 := Real.rpow_le_rpow hm_nn
      ((le_add_of_nonneg_left hr₁_pos.le).trans hr) hp₀0.le
    linarith
  have hexp_bd : stretchedExpVelocity D Cvol b₀ (b₀ / 2) p₀ p₀ C₀ * (t - u) - (b₀ / 2) * r ^ p₀ ≤
      -(b₀ / 4) * (m : ℝ) ^ p₀ := by
    change v_H * (t - u) - (b₀ / 2) * r ^ p₀ ≤ -(b₀ / 4) * (m : ℝ) ^ p₀
    have hbv : 2 * (1 + v_H * (t - u)) ≤ (b₀ / 4) * r₁ ^ p₀ := by
      have := mul_le_mul_of_nonneg_left hr1_pow (by positivity : 0 ≤ b₀ / 4)
      have h8 : b₀ / 4 * (8 / b₀ * (1 + v_H * (t - u))) = 2 * (1 + v_H * (t - u)) := by
        field_simp [hb₀.ne']; ring
      linarith
    have hbr := mul_le_mul_of_nonneg_left hrm_pow (by positivity : 0 ≤ b₀ / 2)
    linarith
  refine hlr.trans ?_
  rw [mul_assoc (2 * ‖A‖ * (X.card : ℝ)), ← Real.exp_add]
  gcongr
  linarith

/-- Volume-independent commutator bound for unitary conjugations
`exp(-i S) τ^H_{t,u}(ι_X A) exp(i S)` of time-evolved local observables against a
stretched-exponentially localized interaction `Φ_R`. -/
theorem norm_comm_unitaryConj_timeDepHeisenberg_interaction_le.{u, v}
    {D : ℕ} {Cvol b₀ p₀ C₀ b_S p_S C_S b_R p_R : ℝ}
    (hCvol : 0 ≤ Cvol) (hb₀ : 0 < b₀) (hp₀0 : 0 < p₀) (hp₀1 : p₀ ≤ 1) (hC₀ : 0 < C₀)
    (hbS : 0 < b_S) (hpS0 : 0 < p_S) (hpS1 : p_S ≤ 1) (hCS : 0 < C_S)
    (hbR : 0 < b_R) (hpR0 : 0 < p_R) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ_H : ℝ → TauCeti.QuantumSpin.Interaction ℂ L S),
        (∀ Z, Continuous fun s => Φ_H s Z) →
        ∀ {u t : ℝ}, u ≤ t →
          ∀ (W_H : Finset L → ℝ),
            (∀ Z, 0 ≤ W_H Z) →
            (∀ s ∈ Set.Icc u t, ∀ Z, ‖Φ_H s Z‖ ≤ W_H Z) →
            (∀ x : L, ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => x ∈ Z),
              W_H Z / stretchedExp b₀ p₀ (subsetDiam G Z) ≤ C₀) →
            ∀ (Φ_S Φ_R : TauCeti.QuantumSpin.Interaction ℂ L S),
              sltInteractionNorm G b_S p_S Φ_S ≤ C_S →
              ∀ {X : Finset L} (hX : X ⊆ Finset.univ) (A : Matrix (X → S) (X → S) ℂ),
                let H_op : ℝ → Matrix (↥(Finset.univ : Finset L) → S)
                    (↥(Finset.univ : Finset L) → S) ℂ :=
                  fun s => (Φ_H s).localHamiltonian Finset.univ
                let S_op := Φ_S.localHamiltonian Finset.univ
                let R_op := Φ_R.localHamiltonian Finset.univ
                let O := NormedSpace.exp (-Complex.I • S_op) *
                  timeDepHeisenberg H_op t u (TauCeti.QuantumSpin.inclusion hX A) *
                  NormedSpace.exp (Complex.I • S_op)
                let v_H := stretchedExpVelocity D Cvol b₀ (b₀ / 2) p₀ p₀ C₀
                ‖O * R_op - R_op * O‖ ≤
                  C * ‖A‖ * (X.card : ℝ) ^ 2 * (1 + v_H * (t - u)) ^ ((D : ℝ) / p₀) *
                    sltInteractionNorm G b_R p_R Φ_R := by
  let v_H : ℝ := stretchedExpVelocity D Cvol b₀ (b₀ / 2) p₀ p₀ C₀
  have hvH_pos : 0 < v_H := stretchedExpVelocity_pos hCvol hb₀ (Or.inr (half_lt_self hb₀)) hC₀
  obtain ⟨C_A, hCA_pos, hcomm⟩ := comm_unitaryConj_inclusion_localHamiltonian_le
    (D := D) hCvol hbS hpS0 hpS1 hCS hbR hpR0
  obtain ⟨L₂, hL₂_pos, hL₂⟩ := rpow_nat_mul_exp_neg_rpow_le 2 (by positivity : 0 < b₀ / 4) hp₀0
  obtain ⟨LD₂, hLD₂_pos, hLD₂⟩ :=
    rpow_nat_mul_exp_neg_rpow_le (D + 2) (by positivity : 0 < b₀ / 4) hp₀0
  let c₁ : ℝ := max 1 ((8 / b₀) ^ (1 / p₀))
  have hc₁_ge1 : 1 ≤ c₁ := le_max_left _ _
  have hc₁_pow : (8 / b₀) ^ (1 / p₀) ≤ c₁ := le_max_right _ _
  let M_H : ℝ := 2 * (L₂ + Cvol * (2 : ℝ) ^ D * LD₂)
  have hMH_nn : 0 ≤ M_H := by positivity
  let C : ℝ := C_A * c₁ ^ D * ((1 + Cvol) + 4 * Real.exp (b₀ / 4) * M_H)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {L} {S} _ _ _ _ _ _ G hG hvol Φ_H hΦH_cont {u t} hut
      W_H hWH0 hΦHW hWH_slt Φ_S Φ_R hΦS {X} hX A => ?_⟩
  dsimp only
  set H_op : ℝ → Matrix (↥(Finset.univ : Finset L) → S)
      (↥(Finset.univ : Finset L) → S) ℂ := fun s => (Φ_H s).localHamiltonian Finset.univ
  set S_op := Φ_S.localHamiltonian Finset.univ
  set R_op := Φ_R.localHamiltonian Finset.univ
  have hH_cont : Continuous H_op := by
    simp_rw [H_op, Interaction.localHamiltonian_def]
    exact continuous_finsetSum _ fun Z _ =>
      (TauCeti.QuantumSpin.continuous_inclusion (Finset.mem_powerset.1 Z.2)).comp (hΦH_cont Z.1)
  have hH_herm : ∀ s, (H_op s).IsHermitian := fun s =>
    (Φ_H s).isHermitian_localHamiltonian Finset.univ
  have hS : S_op.IsHermitian := Φ_S.isHermitian_localHamiltonian Finset.univ
  have hslt_nn : 0 ≤ sltInteractionNorm G b_R p_R Φ_R := sltInteractionNorm_nonneg _ _ _ _
  by_cases hXe : X.Nonempty
  · have hX1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hXe.card_pos
    have hvtu_nn : 0 ≤ v_H * (t - u) := mul_nonneg hvH_pos.le (sub_nonneg.2 hut)
    have h1v_ge1 : 1 ≤ 1 + v_H * (t - u) := by linarith
    let r₁ : ℝ := c₁ * (1 + v_H * (t - u)) ^ (1 / p₀)
    have hr₁_ge1 : 1 ≤ r₁ :=
      one_mul (1 : ℝ) ▸ mul_le_mul hc₁_ge1 (Real.one_le_rpow h1v_ge1 (by positivity))
        zero_le_one (by positivity)
    let N : ℕ := maxGraphDistPlusOne G
    let Y_k : ℕ → Finset L := fun k => fattening G X (r₁ + (k : ℝ))
    let O_t := timeDepHeisenberg H_op t u (TauCeti.QuantumSpin.inclusion hX A)
    obtain ⟨Δ, hdecomp, hΔ0, hΔsucc⟩ := shiftedShell_decomp G hXe hr₁_ge1 O_t
    have hOt_norm : ‖O_t‖ ≤ ‖A‖ := by
      dsimp only [O_t]
      rw [l2_opNorm_timeDepHeisenberg hH_cont hH_herm]
      exact l2_opNorm_inclusion_le hX A
    let U : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ :=
      NormedSpace.exp (-Complex.I • S_op)
    let Uh : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ :=
      NormedSpace.exp (Complex.I • S_op)
    have hcomm_split : (U * O_t * Uh) * R_op - R_op * (U * O_t * Uh) =
        ∑ k ∈ Finset.range (N + 1),
          ((U * TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k k)) (Δ k) * Uh) * R_op -
            R_op * (U * TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k k)) (Δ k) * Uh))
              := by
      dsimp only [N]
      rw [hdecomp]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hY_card : ∀ k : ℕ, ((Y_k k).card : ℝ) ≤ (X.card : ℝ) * c₁ ^ D *
        (1 + v_H * (t - u)) ^ ((D : ℝ) / p₀) * (1 + Cvol * (1 + (k : ℝ)) ^ D) := fun k =>
      card_fattening_shifted_le hvol hCvol hp₀0 hc₁_ge1 hvtu_nn k
    have htail_k : ∀ m : ℕ,
        ‖Δ (m + 1)‖ ≤ 4 * ‖A‖ * (X.card : ℝ) * Real.exp (-(b₀ / 4) * (m : ℝ) ^ p₀) := fun m => by
      have h1 := condExp_timeDepHeisenberg_shifted_tail_le G hG hvol hCvol hb₀ hp₀0 hp₀1 hC₀
        Φ_H hΦH_cont hut W_H hWH0 hΦHW hWH_slt hX A hc₁_pow m
        (r := r₁ + ((m + 1 : ℕ) : ℝ)) (by dsimp only [r₁, v_H]; push_cast; linarith)
      have h2 := condExp_timeDepHeisenberg_shifted_tail_le G hG hvol hCvol hb₀ hp₀0 hp₀1 hC₀
        Φ_H hΦH_cont hut W_H hWH0 hΦHW hWH_slt hX A hc₁_pow m
        (r := r₁ + (m : ℝ)) (by dsimp only [r₁, v_H]; exact le_rfl)
      exact (hΔsucc m).trans ((add_le_add h1 h2).trans_eq (by ring))
    let F : ℝ := C_A * ‖A‖ * (X.card : ℝ) ^ 2 * (1 + v_H * (t - u)) ^ ((D : ℝ) / p₀) *
      sltInteractionNorm G b_R p_R Φ_R * c₁ ^ D
    have hF_nn : 0 ≤ F :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCA_pos.le (norm_nonneg _))
        (sq_nonneg _)) (Real.rpow_nonneg (zero_le_one.trans h1v_ge1) _)) hslt_nn)
        (pow_nonneg (zero_le_one.trans hc₁_ge1) _)
    have h0_term :
        ‖(U * TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k 0)) (Δ 0) * Uh) * R_op -
          R_op * (U * TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k 0)) (Δ 0) * Uh)‖ ≤
          F * (1 + Cvol) := by
      have hc0 := hcomm G hG hvol Φ_S Φ_R hΦS (Finset.subset_univ (Y_k 0)) (Δ 0)
      have hY0 := hY_card 0
      simp only [Nat.cast_zero, add_zero, one_pow, mul_one] at hY0
      calc _ ≤ C_A * ‖Δ 0‖ * ((Y_k 0).card : ℝ) * sltInteractionNorm G b_R p_R Φ_R := hc0
        _ ≤ C_A * ‖A‖ * ((X.card : ℝ) * c₁ ^ D * (1 + v_H * (t - u)) ^ ((D : ℝ) / p₀) *
              (1 + Cvol)) * sltInteractionNorm G b_R p_R Φ_R := by
            have := hΔ0.trans hOt_norm
            gcongr
        _ ≤ C_A * ‖A‖ * ((X.card : ℝ) ^ 2 * c₁ ^ D * (1 + v_H * (t - u)) ^ ((D : ℝ) / p₀) *
              (1 + Cvol)) * sltInteractionNorm G b_R p_R Φ_R := by
            have hX2 : (X.card : ℝ) ≤ (X.card : ℝ) ^ 2 := by nlinarith
            gcongr
        _ = F * (1 + Cvol) := by dsimp only [F]; ring
    have hs_term : ∀ m ∈ Finset.range N,
        ‖(U * TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k (m + 1))) (Δ (m + 1)) * Uh) *
            R_op -
          R_op * (U * TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k (m + 1))) (Δ (m + 1)) *
            Uh)‖ ≤
          F * (4 * Real.exp (b₀ / 4) * M_H) *
            ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1))) := fun m _ => by
      let j : ℕ := m + 1
      have hcm := hcomm G hG hvol Φ_S Φ_R hΦS (Finset.subset_univ (Y_k j)) (Δ j)
      have hshift : Real.exp (-(b₀ / 4) * (m : ℝ) ^ p₀) ≤
          Real.exp (b₀ / 4) * Real.exp (-(b₀ / 4) * (j : ℝ) ^ p₀) := by
        have hrpow : (j : ℝ) ^ p₀ ≤ (m : ℝ) ^ p₀ + 1 := by
          rw [show (j : ℝ) = (m : ℝ) + 1 from by simp [j]]
          simpa using Real.rpow_add_le_add_rpow (Nat.cast_nonneg m) zero_le_one hp₀0.le hp₀1
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
      have hdecay := volumeGrowth_poly_mul_exp_neg_rpow_le hCvol hL₂ hLD₂ j (Nat.succ_pos m)
      have hΔ : ‖Δ j‖ ≤ 4 * ‖A‖ * (X.card : ℝ) *
          (Real.exp (b₀ / 4) * Real.exp (-(b₀ / 4) * (j : ℝ) ^ p₀)) :=
        (htail_k m).trans (mul_le_mul_of_nonneg_left hshift
          (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (Nat.cast_nonneg _)))
      have hY := hY_card j
      calc _ ≤ C_A * ‖Δ j‖ * ((Y_k j).card : ℝ) * sltInteractionNorm G b_R p_R Φ_R := hcm
        _ ≤ C_A * (4 * ‖A‖ * (X.card : ℝ) * (Real.exp (b₀ / 4) *
              Real.exp (-(b₀ / 4) * (j : ℝ) ^ p₀))) *
            ((X.card : ℝ) * c₁ ^ D * (1 + v_H * (t - u)) ^ ((D : ℝ) / p₀) *
              (1 + Cvol * (1 + (j : ℝ)) ^ D)) * sltInteractionNorm G b_R p_R Φ_R := by gcongr
        _ = F * (4 * Real.exp (b₀ / 4)) *
              ((1 + Cvol * (1 + (j : ℝ)) ^ D) * Real.exp (-(b₀ / 4) * (j : ℝ) ^ p₀)) := by
            dsimp only [F]; ring
        _ ≤ F * (4 * Real.exp (b₀ / 4)) * (M_H * ((1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left hdecay
              (mul_nonneg hF_nn (mul_nonneg (by norm_num) (Real.exp_pos _).le))
        _ = _ := by ring
    rw [hcomm_split]
    calc ‖∑ k ∈ Finset.range (N + 1),
            ((U * TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k k)) (Δ k) * Uh) * R_op -
              R_op * (U * TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k k)) (Δ k) *
                Uh))‖
        ≤ ∑ k ∈ Finset.range (N + 1),
            ‖(U * TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k k)) (Δ k) * Uh) * R_op -
              R_op * (U * TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k k)) (Δ k) *
                Uh)‖ := norm_sum_le _ _
      _ = ‖(U * TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k 0)) (Δ 0) * Uh) * R_op -
              R_op * (U * TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k 0)) (Δ 0) * Uh)‖ +
            ∑ m ∈ Finset.range N,
              ‖(U * TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k (m + 1))) (Δ (m + 1)) *
                  Uh) * R_op -
                R_op * (U * TauCeti.QuantumSpin.inclusion (Finset.subset_univ (Y_k (m + 1)))
                  (Δ (m + 1)) * Uh)‖ := (Finset.sum_range_succ' _ N).trans (add_comm _ _)
      _ ≤ F * (1 + Cvol) + ∑ m ∈ Finset.range N, F * (4 * Real.exp (b₀ / 4) * M_H) *
            ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1))) :=
          add_le_add h0_term (Finset.sum_le_sum hs_term)
      _ = F * (1 + Cvol) + F * (4 * Real.exp (b₀ / 4) * M_H) *
            ∑ k ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
          rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
          congr 2; exact Finset.sum_congr rfl fun m _ => by rw [Nat.add_comm 1 m]
      _ ≤ F * (1 + Cvol) + F * (4 * Real.exp (b₀ / 4) * M_H) * 1 :=
          add_le_add_right (mul_le_mul_of_nonneg_left (sum_Ico_one_div_mul_succ_le N)
            (mul_nonneg hF_nn (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hMH_nn)))
            _
      _ = C * ‖A‖ * (X.card : ℝ) ^ 2 * (1 + v_H * (t - u)) ^ ((D : ℝ) / p₀) *
            sltInteractionNorm G b_R p_R Φ_R := by dsimp only [F, C]; ring
  · have hX0 : X = ∅ := Finset.not_nonempty_iff_eq_empty.1 hXe
    subst hX0
    let e₀ : ((∅ : Finset L) → S) := fun i => False.elim (Finset.notMem_empty i.1 i.2)
    let c : ℂ := A e₀ e₀
    have hA : A = c • (1 : Matrix ((∅ : Finset L) → S) ((∅ : Finset L) → S) ℂ) := by
      ext f g
      have hf : f = e₀ := funext fun i => False.elim (Finset.notMem_empty i.1 i.2)
      have hg : g = e₀ := funext fun i => False.elim (Finset.notMem_empty i.1 i.2)
      subst hf; subst hg; simp [c]
    have hU_mem : NormedSpace.exp (-Complex.I • S_op) ∈
        Matrix.unitaryGroup (↥(Finset.univ : Finset L) → S) ℂ := by
      have heq := timeDepUnitary_const_eq_exp_neg S_op hS 1
      simp only [Complex.ofReal_one, mul_one] at heq
      rw [← heq]
      exact timeDepUnitary_mem_unitaryGroup continuous_const (fun _ => hS) 1 0
    have hU_star : (NormedSpace.exp (-Complex.I • S_op))ᴴ = NormedSpace.exp (Complex.I • S_op) := by
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
        hS.eq]; congr 1; simp [Complex.conj_I]
    have hUU : NormedSpace.exp (-Complex.I • S_op) * NormedSpace.exp (Complex.I • S_op) = 1 := by
      rw [← hU_star]; exact Unitary.mul_star_self_of_mem hU_mem
    rw [hA, map_smul, map_one, timeDepHeisenberg_smul, timeDepHeisenberg_one hH_cont hH_herm,
      Matrix.mul_smul, Matrix.smul_mul, mul_one, hUU, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      mul_one, one_mul, sub_self, norm_zero]
    have h1v_nn : 0 ≤ 1 + v_H * (t - u) :=
      add_nonneg zero_le_one (mul_nonneg hvH_pos.le (sub_nonneg.2 hut))
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le (norm_nonneg _))
      (sq_nonneg _)) (Real.rpow_nonneg h1v_nn _)) hslt_nn

end PaperLib.QuantumSpin

end

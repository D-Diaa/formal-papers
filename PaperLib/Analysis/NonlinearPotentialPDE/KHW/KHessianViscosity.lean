/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.GardingCone
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianIntegral
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Linear Cone Duality and Viscosity Characterizations for $k$-Subharmonic Functions

This module establishes the linear duality characterization of the closed Gårding cone
$\overline{\Gamma}_k$ and the classical/viscosity characterizations of $k$-subharmonic functions:

1. **Linear characterization of $\overline{\Gamma}_k$**: a symmetric matrix $A$ belongs to
   $\overline{\Gamma}_k$ iff $\mathrm{tr}(T_{k-1}(B) A) \ge 0$ for all $B \in \Gamma_k$.
2. **Classical and viscosity characterizations**: every $C^2$ function with $D^2 w \in
   \overline{\Gamma}_k$ is viscosity $k$-subharmonic; conversely, if a $C^2$ test function
   touches a viscosity $k$-subharmonic function from above at $x_0$, then
   $D^2\varphi(x_0) \in \overline{\Gamma}_k$.

## Main declarations

* `TauCeti.PDE.exists_add_smul_one_isStrictKAdmissible`
* `TauCeti.PDE.exists_minimal_shift_boundary`
* `TauCeti.PDE.isKAdmissibleMatrix_iff_forall_trace_newtonTensor_nonneg`
* `TauCeti.PDE.hessianMatrix_apply_eq_fderiv_fderiv`
* `TauCeti.PDE.isHermitian_hessianMatrix_of_contDiffAt`
* `TauCeti.PDE.kw_laplacian_eq_trace_hess`
* `TauCeti.PDE.kw_isKSubharm_of_contDiffOn`
* `TauCeti.PDE.isKAdmissibleMatrix_of_isKSubharmonicOn_touch_above`
-/

noncomputable section

open Bornology Filter Function Laplacian MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal
open scoped Matrix.Norms.Operator

namespace TauCeti.PDE

/-! ### 1. Linear Characterization of the Closed Gårding Cone $\overline{\Gamma}_k$ -/

section LinearConeDuality

variable {N : ℕ}

/-- The dot product of a Euclidean vector with itself equals its squared norm. -/
public theorem dotProduct_ofLp_self_eq_norm_sq (x : EuclideanSpace ℝ (Fin N)) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Every symmetric matrix becomes strictly $k$-admissible after adding a sufficiently large
positive multiple of the identity. -/
public theorem exists_add_smul_one_isStrictKAdmissible {k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ IsStrictKAdmKW k (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  set M : ℝ := ∑ i : Fin N, ∑ j : Fin N, |A i j|
  have hM_nn : 0 ≤ M :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set t : ℝ := M + 1
  have ht : 0 < t := by dsimp only [t]; linarith
  set P : Matrix (Fin N) (Fin N) ℝ := A + M • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one, hA]
  have hP_psd : ∀ v : Fin N → ℝ, 0 ≤ v ⬝ᵥ (P *ᵥ v) := fun v ↦ by
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    have hle : |v ⬝ᵥ (A *ᵥ v)| ≤ M * (v ⬝ᵥ v) := by
      have hexp : v ⬝ᵥ (A *ᵥ v) = ∑ i : Fin N, ∑ j : Fin N, A i j * (v i * v j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp]
      calc |∑ i : Fin N, ∑ j : Fin N, A i j * (v i * v j)|
          ≤ ∑ i : Fin N, |∑ j : Fin N, A i j * (v i * v j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, |A i j * (v i * v j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, |A i j| * (v ⬝ᵥ v) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hi : v i * v i ≤ v ⬝ᵥ v :=
              Finset.single_le_sum (fun m _ ↦ mul_self_nonneg (v m)) (Finset.mem_univ i)
            have hj : v j * v j ≤ v ⬝ᵥ v :=
              Finset.single_le_sum (fun m _ ↦ mul_self_nonneg (v m)) (Finset.mem_univ j)
            have hab : |v i * v j| ≤ (v i * v i + v j * v j) / 2 := by
              rw [abs_mul]
              nlinarith [sq_abs (v i), sq_abs (v j), sq_nonneg (|v i| - |v j|)]
            linarith
        _ = M * (v ⬝ᵥ v) := by simp only [M, Finset.sum_mul]
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    linarith [(abs_le.mp hle).1]
  have hP_adm : IsKAdmissibleMatrix k P := kw_isKAdm_of_posSemidef k hP_herm hP_psd
  have heq : A + t • (1 : Matrix (Fin N) (Fin N) ℝ) = P + (1 : ℝ) • 1 := by
    simp only [P, t, add_assoc, add_smul]
  exact ⟨t, ht, heq ▸ isStrictKAdmissibleMatrix_add_smul_one hkN hP_adm one_pos⟩

private lemma elemSymmMatrix_pos_lower_of_pos_top {k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A)
    (hSk : 0 < elemSymmMatrix k A) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    0 < elemSymmMatrix j A := by
  rcases (isKAdmissibleMatrix_iff k A).mp hA with ⟨hHerm, hS⟩
  have hv : ∀ m : ℕ, 1 ≤ m → m ≤ k → 0 ≤ esymmVec m hHerm.eigenvalues := fun m hm1 hmk ↦ by
    rw [← elemSymmMatrix_eq_esymmVec_eigenvalues hHerm m]; exact hS m hm1 hmk
  have hstep : ∀ d : ℕ, d ≤ k - j → 0 < elemSymmMatrix (k - d) A := by
    intro d
    induction d with
    | zero => intro _; simpa using hSk
    | succ d ih =>
      intro hd
      have hpos_next : 0 < elemSymmMatrix (k - d) A := ih (by omega)
      have hidx : k - (d + 1) + 1 = k - d := by omega
      have hmac := esymmVec_maclaurin hkN hv (j := k - (d + 1)) (by omega)
      rw [hidx, ← elemSymmMatrix_eq_esymmVec_eigenvalues hHerm (k - d),
        ← elemSymmMatrix_eq_esymmVec_eigenvalues hHerm (k - (d + 1))] at hmac
      have hch_next : 0 < (Nat.choose N (k - d) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hch_cur : 0 < (Nat.choose N (k - (d + 1)) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hlhs_pos : 0 < (elemSymmMatrix (k - d) A / (Nat.choose N (k - d) : ℝ)) ^
          (k - (d + 1)) := pow_pos (div_pos hpos_next hch_next) _
      have hrhs_pos : 0 < (elemSymmMatrix (k - (d + 1)) A /
          (Nat.choose N (k - (d + 1)) : ℝ)) ^ (k - d) := hlhs_pos.trans_le hmac
      have hnn : 0 ≤ elemSymmMatrix (k - (d + 1)) A := hS (k - (d + 1)) (by omega) (by omega)
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · rw [← h0, zero_div, zero_pow (by omega : k - d ≠ 0)] at hrhs_pos
        exact absurd hrhs_pos (lt_irrefl 0)
      · exact hpos
  simpa [Nat.sub_sub_self hjk] using hstep (k - j) le_rfl

/-- Minimal identity shift to the boundary $\partial \Gamma_k$: for any symmetric matrix
$A \notin \overline{\Gamma}_k$ ($1 \le k \le N$), there exists $t_* > 0$ such that
$A + t_* I \in \overline{\Gamma}_k$, $S_k(A + t_* I) = 0$, and $A + (t_* + \varepsilon) I \in
\Gamma_k$ for every $\varepsilon > 0$. -/
public theorem exists_minimal_shift_boundary {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hnot : ¬ IsKAdmissibleMatrix k A) :
    ∃ tStar : ℝ, 0 < tStar ∧
      IsKAdmissibleMatrix k (A + tStar • (1 : Matrix (Fin N) (Fin N) ℝ)) ∧
      elemSymmMatrix k (A + tStar • (1 : Matrix (Fin N) (Fin N) ℝ)) = 0 ∧
      ∀ ε : ℝ, 0 < ε →
        IsStrictKAdmKW k (A + (tStar + ε) • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧
    IsStrictKAdmKW k (A + t • (1 : Matrix (Fin N) (Fin N) ℝ))}
  have hS_ne : S.Nonempty := by
    obtain ⟨t₀, ht₀, hstrict⟩ := exists_add_smul_one_isStrictKAdmissible hkN hA
    exact ⟨t₀, ht₀.le, hstrict⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  set tStar : ℝ := sInf S
  have htStar_nn : 0 ≤ tStar := le_csInf hS_ne fun _ ht ↦ ht.1
  have hstrict_above : ∀ ε : ℝ, 0 < ε →
      IsStrictKAdmKW k (A + (tStar + ε) • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    intro ε hε
    obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : tStar < tStar + ε)
    have heq : A + (tStar + ε) • (1 : Matrix (Fin N) (Fin N) ℝ) =
        (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) +
          (tStar + ε - t) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [add_assoc, ← add_smul]; congr 2; ring
    rw [heq]
    exact isStrictKAdmissibleMatrix_add_smul_one hkN htS.2.isKAdmissibleMatrix (by linarith)
  have hcont_line : ∀ j : ℕ, Continuous fun t : ℝ ↦
      elemSymmMatrix j (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) := fun j ↦
    (contDiff_elemSymmMatrix (N := N) (r := (0 : WithTop ℕ∞)) j).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hAdm_star : IsKAdmissibleMatrix k (A + tStar • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    have hHerm : (A + tStar • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_one, hA]
    rw [isKAdmissibleMatrix_iff]
    refine ⟨hHerm, fun j hj1 hjk ↦ ?_⟩
    have htend : Tendsto (fun n : ℕ ↦
        elemSymmMatrix j (A + (tStar + 1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin N) (Fin N) ℝ)))
        atTop (𝓝 (elemSymmMatrix j (A + tStar • (1 : Matrix (Fin N) (Fin N) ℝ)))) := by
      have harg : Tendsto (fun n : ℕ ↦ tStar + 1 / ((n : ℝ) + 1)) atTop (𝓝 tStar) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := tStar)).add tendsto_one_div_add_atTop_nhds_zero_nat
      exact ((hcont_line j).tendsto tStar).comp harg
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦
      (((isStrictKAdmKW_iff k _).mp
        (hstrict_above (1 / ((n : ℝ) + 1)) (by positivity))).2 j hj1 hjk).le)
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le htStar_nn with h0 | hpos
    · exfalso; apply hnot; simpa [← h0] using hAdm_star
    · exact hpos
  have hSk_zero : elemSymmMatrix k (A + tStar • (1 : Matrix (Fin N) (Fin N) ℝ)) = 0 := by
    have hSk_nn : 0 ≤ elemSymmMatrix k (A + tStar • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
      ((isKAdmissibleMatrix_iff k _).mp hAdm_star).2 k hk1 le_rfl
    rcases eq_or_lt_of_le hSk_nn with h0 | hSk_pos
    · exact h0.symm
    · exfalso
      have hAllPos : ∀ j ∈ Finset.Icc 1 k,
          0 < elemSymmMatrix j (A + tStar • (1 : Matrix (Fin N) (Fin N) ℝ)) := fun j hj ↦ by
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
        exact elemSymmMatrix_pos_lower_of_pos_top hkN hAdm_star hSk_pos hj1 hjk
      have hopen : ∀ j ∈ Finset.Icc 1 k,
          ∃ δ > 0, ∀ t : ℝ, |t - tStar| < δ →
            0 < elemSymmMatrix j (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) := fun j hj ↦ by
        have hmem := (hcont_line j).continuousAt.eventually (Ioi_mem_nhds (hAllPos j hj))
        rcases Metric.mem_nhds_iff.mp hmem with ⟨δ, hδ, hball⟩
        exact ⟨δ, hδ, fun t ht ↦ hball (by rwa [Metric.mem_ball, Real.dist_eq])⟩
      choose δ hδ_pos hδ_prop using hopen
      let s : Finset ℝ := (Finset.Icc 1 k).attach.image fun j ↦ δ j.1 j.2
      have hs_ne : s.Nonempty := ⟨δ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩),
        Finset.mem_image.mpr ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩⟩, Finset.mem_attach _ _, rfl⟩⟩
      set δmin : ℝ := min (tStar / 2) (s.min' hs_ne / 2)
      have hs_pos : 0 < s.min' hs_ne := by
        obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp (s.min'_mem hs_ne)
        rw [← hj_eq]; exact hδ_pos j.1 j.2
      have hδmin_pos : 0 < δmin := lt_min (half_pos htStar_pos) (half_pos hs_pos)
      set t' : ℝ := tStar - δmin
      have ht'_nn : 0 ≤ t' := by
        have : δmin ≤ tStar / 2 := min_le_left _ _
        dsimp only [t']; linarith
      have ht'_strict : IsStrictKAdmKW k
          (A + t' • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
        have hHerm' : (A + t' • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
            Matrix.conjTranspose_one, hA]
        rw [isStrictKAdmKW_iff]
        refine ⟨hHerm', fun j hj1 hjk ↦ ?_⟩
        have hjmem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj1, hjk⟩
        have hle : s.min' hs_ne ≤ δ j hjmem :=
          Finset.min'_le s _ (Finset.mem_image.mpr ⟨⟨j, hjmem⟩, Finset.mem_attach _ _, rfl⟩)
        have hdist : |t' - tStar| < δ j hjmem := by
          have : t' - tStar = -δmin := by dsimp only [t']; ring
          rw [this, abs_neg, abs_of_pos hδmin_pos]
          have : δmin ≤ s.min' hs_ne / 2 := min_le_right _ _
          linarith
        exact hδ_prop j hjmem t' hdist
      have ht'_le : tStar ≤ t' := csInf_le hS_bdd ⟨ht'_nn, ht'_strict⟩
      dsimp only [t'] at ht'_le
      linarith
  exact ⟨tStar, htStar_pos, hAdm_star, hSk_zero, hstrict_above⟩

/-- **Linear duality characterization of $\overline{\Gamma}_k$**: for $1 \le k \le N$, a symmetric
matrix $A$ lies in $\overline{\Gamma}_k$ if and only if $\mathrm{tr}(T_{k-1}(B) A) \ge 0$ for
every strictly $k$-admissible matrix $B \in \Gamma_k$. -/
public theorem isKAdmissibleMatrix_iff_forall_trace_newtonTensor_nonneg {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    IsKAdmissibleMatrix k A ↔
      ∀ B : Matrix (Fin N) (Fin N) ℝ, IsStrictKAdmKW k B →
        0 ≤ (kwNewtonTensor (k - 1) B * A).trace := by
  constructor
  · intro hAdm B hB
    have hlin := rpow_elemSymmMatrix_le_linear hk1 hkN hB hAdm
    have hSB_pos : 0 < elemSymmMatrix k B :=
      ((isStrictKAdmKW_iff k B).mp hB).2 k hk1 le_rfl
    have hcoeff_pos : 0 < (k : ℝ)⁻¹ * elemSymmMatrix k B ^ ((k : ℝ)⁻¹ - 1) :=
      mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) (Real.rpow_pos_of_pos hSB_pos _)
    have hSA_nn : 0 ≤ elemSymmMatrix k A ^ ((k : ℝ)⁻¹) :=
      Real.rpow_nonneg (((isKAdmissibleMatrix_iff k A).mp hAdm).2 k hk1 le_rfl) _
    exact nonneg_of_mul_nonneg_right (hSA_nn.trans hlin) hcoeff_pos
  · intro htr
    by_contra hnot
    obtain ⟨tStar, htStar_pos, hAStar_adm, hSk0, hstrict_above⟩ :=
      exists_minimal_shift_boundary hk1 hkN hA hnot
    set AStar : Matrix (Fin N) (Fin N) ℝ := A + tStar • (1 : Matrix (Fin N) (Fin N) ℝ)
    let c : ℕ → ℝ := fun m ↦ (Nat.choose (N - m) (k - m) : ℝ) * elemSymmMatrix m AStar
    have hc_nn : ∀ m ∈ Finset.range k, 0 ≤ c m := fun m hm ↦ by
      have hmk : m < k := Finset.mem_range.mp hm
      dsimp only [c]
      by_cases hm0 : m = 0
      · subst hm0; rw [elemSymmMatrix_zero, mul_one]; exact Nat.cast_nonneg _
      · exact mul_nonneg (Nat.cast_nonneg _)
          (((isKAdmissibleMatrix_iff k AStar).mp hAStar_adm).2 m (by omega) hmk.le)
    have hc0_pos : 0 < c 0 := by
      simp only [c, Nat.sub_zero, elemSymmMatrix_zero, mul_one]
      exact Nat.cast_pos.mpr (Nat.choose_pos hkN)
    let posSet : Finset ℕ := (Finset.range k).filter fun m ↦ 0 < c m
    have hpos_ne : posSet.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      hc0_pos⟩⟩
    set mMax : ℕ := posSet.max' hpos_ne
    have hmMax_mem : mMax ∈ posSet := posSet.max'_mem hpos_ne
    have hmMax_lt : mMax < k := Finset.mem_range.mp (Finset.mem_filter.mp hmMax_mem).1
    have hcMax_pos : 0 < c mMax := (Finset.mem_filter.mp hmMax_mem).2
    have hc_zero_gt : ∀ m ∈ Finset.range k, mMax < m → c m = 0 := fun m hm hgt ↦ by
      have hnn := hc_nn m hm
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · exact h0.symm
      · exfalso
        have hle : m ≤ mMax := Finset.le_max' posSet m (Finset.mem_filter.mpr ⟨hm, hpos⟩)
        omega
    set r0 : ℕ := k - mMax
    have hr0_pos : 1 ≤ r0 := by omega
    set Ssum : ℝ := ∑ m ∈ Finset.range k, c m * (m : ℝ)
    have hSsum_nn : 0 ≤ Ssum :=
      Finset.sum_nonneg fun m hm ↦ mul_nonneg (hc_nn m hm) (Nat.cast_nonneg _)
    set ε : ℝ := min 1 (tStar * (r0 : ℝ) * c mMax / (2 * (Ssum + 1)))
    have hε_pos : 0 < ε := lt_min one_pos (div_pos (mul_pos (mul_pos htStar_pos
      (Nat.cast_pos.mpr (by omega))) hcMax_pos) (by linarith))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    set B : Matrix (Fin N) (Fin N) ℝ := AStar + ε • (1 : Matrix (Fin N) (Fin N) ℝ)
    have hB_eq : B = A + (tStar + ε) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      simp only [B, AStar, add_assoc, add_smul]
    have hB_strict : IsStrictKAdmKW k B := hB_eq ▸ hstrict_above ε hε_pos
    have hf_eq : ∀ s : ℝ, elemSymmMatrix k (AStar + s • (1 : Matrix (Fin N) (Fin N) ℝ)) =
        ∑ m ∈ Finset.range k, c m * s ^ (k - m) := fun s ↦ by
      rw [kw_elemSymm_add_smul_one hkN AStar s, Finset.sum_range_succ, Nat.sub_self, pow_zero,
        mul_one, hSk0, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [c]; ring
    have hderiv1 : HasDerivAt
        (fun s : ℝ ↦ elemSymmMatrix k (AStar + s • (1 : Matrix (Fin N) (Fin N) ℝ)))
        ((kwNewtonTensor (k - 1) B * (1 : Matrix (Fin N) (Fin N) ℝ)).trace) ε := by
      have h := kw_hasDerivAt_elemSymm_add (k - 1) AStar (1 : Matrix (Fin N) (Fin N) ℝ) ε
      rwa [Nat.sub_add_cancel hk1] at h
    have hderiv2 : HasDerivAt
        (fun s : ℝ ↦ elemSymmMatrix k (AStar + s • (1 : Matrix (Fin N) (Fin N) ℝ)))
        (∑ m ∈ Finset.range k, c m * (((k - m : ℕ) : ℝ) * ε ^ (k - m - 1))) ε := by
      have hfun : (fun s : ℝ ↦ elemSymmMatrix k (AStar + s • (1 : Matrix (Fin N) (Fin N) ℝ))) =
          fun s ↦ ∑ m ∈ Finset.range k, c m * s ^ (k - m) := funext hf_eq
      rw [hfun]
      exact HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_pow (k - m) ε).const_mul (c m)
    have htr1 : (kwNewtonTensor (k - 1) B * (1 : Matrix (Fin N) (Fin N) ℝ)).trace =
        ∑ m ∈ Finset.range k, c m * (((k - m : ℕ) : ℝ) * ε ^ (k - m - 1)) :=
      hderiv1.unique hderiv2
    have hA_eq : A = B - (tStar + ε) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [hB_eq, add_sub_cancel_right]
    have htr_nonneg : 0 ≤ (kwNewtonTensor (k - 1) B * A).trace := htr B hB_strict
    have htr_expand : (kwNewtonTensor (k - 1) B * A).trace =
        (k : ℝ) * elemSymmMatrix k B -
          (tStar + ε) * (kwNewtonTensor (k - 1) B * (1 : Matrix (Fin N) (Fin N) ℝ)).trace := by
      rw [hA_eq, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, trace_newtonTensor_mul, Nat.sub_add_cancel hk1]
    rw [htr_expand, hf_eq ε, htr1] at htr_nonneg
    have halg : (k : ℝ) * (∑ m ∈ Finset.range k, c m * ε ^ (k - m)) -
        (tStar + ε) * (∑ m ∈ Finset.range k, c m * (((k - m : ℕ) : ℝ) * ε ^ (k - m - 1))) =
        ∑ m ∈ Finset.range k,
          (c m * (m : ℝ) * ε ^ (k - m) -
            tStar * c m * ((k - m : ℕ) : ℝ) * ε ^ (k - m - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m < k := Finset.mem_range.mp hm
      have hpow : ε * ε ^ (k - m - 1) = ε ^ (k - m) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k - m)]
      have hcast : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk.le
      calc (k : ℝ) * (c m * ε ^ (k - m)) -
            (tStar + ε) * (c m * (((k - m : ℕ) : ℝ) * ε ^ (k - m - 1)))
          = (k : ℝ) * c m * ε ^ (k - m) -
              tStar * c m * ((k - m : ℕ) : ℝ) * ε ^ (k - m - 1) -
              c m * ((k - m : ℕ) : ℝ) * (ε * ε ^ (k - m - 1)) := by ring
        _ = (k : ℝ) * c m * ε ^ (k - m) -
              tStar * c m * ((k - m : ℕ) : ℝ) * ε ^ (k - m - 1) -
              c m * ((k : ℝ) - (m : ℝ)) * ε ^ (k - m) := by rw [hpow, hcast]
        _ = c m * (m : ℝ) * ε ^ (k - m) -
              tStar * c m * ((k - m : ℕ) : ℝ) * ε ^ (k - m - 1) := by ring
    rw [halg, Finset.sum_sub_distrib] at htr_nonneg
    have hpos_part : (∑ m ∈ Finset.range k, c m * (m : ℝ) * ε ^ (k - m)) ≤
        Ssum * ε ^ r0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      by_cases hle : m ≤ mMax
      · have hexp : r0 ≤ k - m := by omega
        have hpow_le : ε ^ (k - m) ≤ ε ^ r0 := pow_le_pow_of_le_one hε_pos.le hε_le1 hexp
        exact mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (hc_nn m hm) (Nat.cast_nonneg _))
      · have hgt : mMax < m := Nat.lt_of_not_ge hle
        rw [hc_zero_gt m hm hgt, zero_mul, zero_mul, zero_mul]
    have hneg_part : tStar * c mMax * (r0 : ℝ) * ε ^ (r0 - 1) ≤
        ∑ m ∈ Finset.range k, tStar * c m * ((k - m : ℕ) : ℝ) * ε ^ (k - m - 1) := by
      exact Finset.single_le_sum
        (f := fun m ↦ tStar * c m * ((k - m : ℕ) : ℝ) * ε ^ (k - m - 1))
        (fun m hm ↦ mul_nonneg (mul_nonneg (mul_nonneg htStar_pos.le (hc_nn m hm))
          (Nat.cast_nonneg _)) (pow_nonneg hε_pos.le _))
        (Finset.mem_range.mpr hmMax_lt)
    have hε_bound : Ssum * ε < tStar * c mMax * (r0 : ℝ) := by
      have h1 : ε ≤ tStar * (r0 : ℝ) * c mMax / (2 * (Ssum + 1)) := min_le_right _ _
      have h2 : Ssum * ε ≤ Ssum * (tStar * (r0 : ℝ) * c mMax / (2 * (Ssum + 1))) :=
        mul_le_mul_of_nonneg_left h1 hSsum_nn
      have h3 : Ssum / (2 * (Ssum + 1)) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have h4 : Ssum * (tStar * (r0 : ℝ) * c mMax / (2 * (Ssum + 1))) =
          (Ssum / (2 * (Ssum + 1))) * (tStar * c mMax * (r0 : ℝ)) := by ring
      rw [h4] at h2
      have htrm_pos : 0 < tStar * c mMax * (r0 : ℝ) :=
        mul_pos (mul_pos htStar_pos hcMax_pos) (Nat.cast_pos.mpr (by omega))
      nlinarith
    have hpow_fac : Ssum * ε ^ r0 - tStar * c mMax * (r0 : ℝ) * ε ^ (r0 - 1) =
        ε ^ (r0 - 1) * (Ssum * ε - tStar * c mMax * (r0 : ℝ)) := by
      have hp : ε ^ r0 = ε ^ (r0 - 1) * ε := by
        rw [← pow_succ, Nat.sub_add_cancel hr0_pos]
      rw [hp]; ring
    have hlt0 : Ssum * ε ^ r0 - tStar * c mMax * (r0 : ℝ) * ε ^ (r0 - 1) < 0 := by
      rw [hpow_fac]
      exact mul_neg_of_pos_of_neg (pow_pos hε_pos _) (by linarith)
    linarith

end LinearConeDuality

/-! ### 2. Hessian Symmetry, Laplacian Identity, and Viscosity Characterizations -/

section ViscosityCharacterization

variable {N : ℕ}

/-- The classical Hessian entry equals the iterated Fréchet derivative at any $C^2$ point. -/
public theorem hessianMatrix_apply_eq_fderiv_fderiv {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin N) :
    euclidHessian f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x)
  rw [euclidHessian_apply, hclm.fderiv]
  simp

/-- At any $C^2$ point, the classical Hessian matrix is real symmetric. -/
public theorem isHermitian_hessianMatrix_of_contDiffAt {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f x) :
    (euclidHessian f x).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, hessianMatrix_apply_eq_fderiv_fderiv hf j i,
    hessianMatrix_apply_eq_fderiv_fderiv hf i j]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (EuclideanSpace.single j 1)
    (EuclideanSpace.single i 1)

/-- At any $C^2$ point on $\mathbb{R}^N$, the Mathlib Laplacian equals the trace of the classical
Hessian matrix. -/
public theorem kw_laplacian_eq_trace_hess {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f x) :
    (Δ f) x = (euclidHessian f x).trace := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin N) ℝ),
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    hessianMatrix_apply_eq_fderiv_fderiv hf i i]
  rfl

/-- Scaling a $C^2$ function by a constant scales its classical Hessian matrix by the same
constant. -/
public theorem hessianMatrix_const_mul_of_contDiffAt {u : EuclideanSpace ℝ (Fin N) → ℝ} (c : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u x) :
    euclidHessian (fun y ↦ c * u y) x = c • euclidHessian u x := by
  have hu_df : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : ∀ᶠ y in 𝓝 x, fderiv ℝ (fun z ↦ c * u z) y = c • fderiv ℝ u y := by
    filter_upwards [hu.eventually (by norm_num)] with y huy
    exact fderiv_const_mul (huy.differentiableAt (by norm_num)) c
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, euclidHessian_apply, euclidHessian_apply]
  have hcongr : (fun y ↦ fderiv ℝ (fun z ↦ c * u z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y ↦ c * fderiv ℝ u y (EuclideanSpace.single j 1) := hev.mono fun y hy ↦ by simp [hy]
  rw [hcongr.fderiv_eq, fderiv_const_mul
    (hu_df.clm_apply (differentiableAt_const (EuclideanSpace.single j 1))) c]
  rfl

/-- A quadratic polynomial with symmetric Hessian matrix $A$ is $C^2$, has derivative $b$ at
$x_0$, and has constant classical Hessian $A$. -/
public theorem hessianMatrix_quadForm {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (b : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ (Fin N)) :
    let q : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
      c + b (y - x₀) + (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ (A *ᵥ (y - x₀).ofLp))
    ContDiff ℝ 2 q ∧ fderiv ℝ q x₀ = b ∧ ∀ y, euclidHessian q y = A := by
  intro q
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp)
        map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun r u ↦ by ext i; simp [Matrix.mulVec_smul] }
  have hL_symm : ∀ u v : EuclideanSpace ℝ (Fin N), inner ℝ u (L v) = inner ℝ (L u) v := by
    intro u v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, L,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    have hAt : Aᵀ = A := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hA
    calc (A *ᵥ v.ofLp) ⬝ᵥ u.ofLp
        = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := dotProduct_comm _ _
      _ = (u.ofLp ᵥ* A) ⬝ᵥ v.ofLp := Matrix.dotProduct_mulVec u.ofLp A v.ofLp
      _ = (Aᵀ *ᵥ u.ofLp) ⬝ᵥ v.ofLp := by rw [Matrix.mulVec_transpose]
      _ = (A *ᵥ u.ofLp) ⬝ᵥ v.ofLp := by rw [hAt]
      _ = v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := dotProduct_comm _ _
  have hq_eq : ∀ y, q y = c + b (y - x₀) + (1 / 2 : ℝ) * inner ℝ (y - x₀) (L (y - x₀)) := by
    intro y
    simp only [q, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, L,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, dotProduct_comm]
  have hq_cd : ContDiff ℝ 2 q := by
    have hfun : q = fun y ↦ c + b (y - x₀) + (1 / 2 : ℝ) * inner ℝ (y - x₀) (L (y - x₀)) :=
      funext hq_eq
    rw [hfun]
    have hsub : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ y - x₀) :=
      contDiff_id.sub contDiff_const
    exact (contDiff_const.add (b.contDiff.comp hsub)).add
      (contDiff_const.mul (hsub.inner ℝ (L.contDiff.comp hsub)))
  have hfderiv : ∀ y, fderiv ℝ q y = b + innerSL ℝ (L (y - x₀)) := fun y ↦ by
    have hfun : q = fun z ↦ c + b (z - x₀) + (1 / 2 : ℝ) * inner ℝ (z - x₀) (L (z - x₀)) :=
      funext hq_eq
    rw [hfun]
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).sub_const x₀
    have hlin : HasFDerivAt (fun z ↦ c + b (z - x₀)) b y := by
      simpa using (b.hasFDerivAt.comp y hsub).const_add c
    have hquad_raw := (hsub.inner ℝ (L.hasFDerivAt.comp y hsub)).const_mul (1 / 2 : ℝ)
    have hquad : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * inner ℝ (z - x₀) (L (z - x₀)))
        (innerSL ℝ (L (y - x₀))) y := by
      refine hquad_raw.congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul,
        Function.comp_apply]
      rw [hL_symm (y - x₀) v, real_inner_comm (L (y - x₀)) v]
      ring
    exact (hlin.add hquad).fderiv
  refine ⟨hq_cd, by rw [hfderiv x₀, sub_self, map_zero, map_zero, add_zero], fun y ↦ ?_⟩
  ext i j
  rw [euclidHessian_apply]
  have hfun : (fun z ↦ fderiv ℝ q z (EuclideanSpace.single j 1)) =
      fun z ↦ b (EuclideanSpace.single j 1) +
        innerSL ℝ (L (EuclideanSpace.single j 1)) (z - x₀) := funext fun z ↦ by
    rw [hfderiv z, add_apply, innerSL_apply_apply, innerSL_apply_apply, ← hL_symm (z - x₀),
      real_inner_comm]
  rw [hfun]
  have hd : HasFDerivAt (fun z ↦ b (EuclideanSpace.single j 1) +
      innerSL ℝ (L (EuclideanSpace.single j 1)) (z - x₀))
      (innerSL ℝ (L (EuclideanSpace.single j 1))) y := by
    simpa using ((innerSL ℝ (L (EuclideanSpace.single j 1))).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const x₀)).const_add (b (EuclideanSpace.single j 1))
  rw [hd.fderiv, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, dotProduct, Matrix.mulVec, WithLp.ofLp_toLp]
  have hsing : ∀ (m a : Fin N), (EuclideanSpace.single m (1 : ℝ)).ofLp a =
      if a = m then 1 else 0 := fun m a ↦ by
    simp [EuclideanSpace.single]
  simp only [hsing, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ite_mul, one_mul, zero_mul]

private lemma second_deriv_nonpos_of_isLocalMax_zero {g g' : ℝ → ℝ} {d₂ : ℝ}
    (hmax : IsLocalMax g 0) (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t)
    (hg' : HasDerivAt g' d₂ 0) : d₂ ≤ 0 := by
  by_contra! hd₂
  have hg'0 : g' 0 = 0 := hmax.hasDerivAt_eq_zero hg.self_of_nhds
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g' t := by
    refine ((hg'.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hd₂)).and
      self_mem_nhdsWithin).mono fun t ⟨ht_slope, ht_pos⟩ ↦ ?_
    have ht0 : 0 < t := ht_pos
    simp only [zero_add, hg'0, sub_zero, smul_eq_mul] at ht_slope
    have hmul := mul_pos ht0 ht_slope
    rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul
  rcases Metric.mem_nhds_iff.mp (hmax.and hg) with ⟨δ₁, hδ₁, hball₁⟩
  rcases Metric.mem_nhdsWithin_iff.mp hpos_ev with ⟨δ₂, hδ₂, hball₂⟩
  set r : ℝ := min δ₁ δ₂ / 2
  have hr : 0 < r := by positivity
  have hr1 : r < δ₁ := lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    (by linarith)
  have hr2 : r < δ₂ := lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    (by linarith)
  have hsub1 : ∀ t ∈ Icc 0 r, g t ≤ g 0 ∧ HasDerivAt g (g' t) t := fun t ht ↦ hball₁ <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hr1
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope g g' hr
    (fun t ht ↦ (hsub1 t ht).2.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hsub1 t ⟨ht.1.le, ht.2.le⟩).2)
  have hc_pos : 0 < g' c := hball₂ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc.2.trans hr2, hc.1⟩
  have hslope_nonpos : (g r - g 0) / (r - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsub1 r ⟨hr.le, le_rfl⟩).1) (by linarith)
  linarith

private lemma line_second_deriv_eq_quadForm {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hφ : ContDiffAt ℝ 2 φ x₀)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ ↦ φ (x₀ + s • ξ))
      (fderiv ℝ φ (x₀ + t • ξ) ξ) t) ∧
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (x₀ + t • ξ) ξ)
      (ξ.ofLp ⬝ᵥ (euclidHessian φ x₀ *ᵥ ξ.ofLp)) 0 := by
  have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x₀ + s • ξ) ξ t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const ξ).const_add x₀
  have hline_cont : Continuous fun t : ℝ ↦ x₀ + t • ξ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 φ (x₀ + t • ξ) :=
    hline_cont.continuousAt.eventually (by simpa using hφ.eventually (by norm_num))
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ ↦ φ (x₀ + s • ξ))
      (fderiv ℝ φ (x₀ + t • ξ) ξ) t :=
    hev.mono fun t ht ↦
      (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline_deriv t)
  have hdiff_fderiv : DifferentiableAt ℝ (fderiv ℝ φ) x₀ :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2_raw : HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (x₀ + t • ξ) ξ)
      (fderiv ℝ (fun y ↦ fderiv ℝ φ y ξ) x₀ ξ) 0 := by
    have hcomp_at : DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y ξ) x₀ :=
      hdiff_fderiv.clm_apply (differentiableAt_const ξ)
    have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ φ y ξ)
        (fderiv ℝ (fun y ↦ fderiv ℝ φ y ξ) x₀) (x₀ + (0 : ℝ) • ξ) := by
      simpa only [zero_smul, add_zero] using hcomp_at.hasFDerivAt
    exact hcomp.comp_hasDerivAt 0 (hline_deriv 0)
  have hexpand : ξ = ∑ j : Fin N, ξ.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hfun_eq : (fun y ↦ fderiv ℝ φ y ξ) =
      fun y ↦ ∑ j : Fin N, ξ.ofLp j • fderiv ℝ φ y (EuclideanSpace.single j 1) := by
    ext y; conv_lhs => rw [hexpand]; simp only [map_sum, map_smul]
  have hderiv_sum : fderiv ℝ (fun y ↦ fderiv ℝ φ y ξ) x₀ =
      ∑ j : Fin N, ξ.ofLp j •
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x₀ := by
    rw [hfun_eq]
    exact (HasFDerivAt.fun_sum fun j _ ↦
      ((hdiff_fderiv.clm_apply
        (differentiableAt_const (EuclideanSpace.single j 1))).hasFDerivAt).const_smul
          (ξ.ofLp j)).fderiv
  have hquad : fderiv ℝ (fun y ↦ fderiv ℝ φ y ξ) x₀ ξ =
      ξ.ofLp ⬝ᵥ (euclidHessian φ x₀ *ᵥ ξ.ofLp) := by
    rw [hderiv_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hinner : ∀ j : Fin N,
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x₀ ξ =
          ∑ i : Fin N, ξ.ofLp i * euclidHessian φ x₀ i j := fun j ↦ by
      conv_lhs => rw [hexpand]
      simp only [map_sum, map_smul, smul_eq_mul, euclidHessian_apply]
    simp_rw [hinner, Finset.mul_sum, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact ⟨h1, hquad ▸ h2_raw⟩

/-- Every $C^2$ function $w$ on an open set $\Omega$ with $D^2 w \in \overline{\Gamma}_k$ is
viscosity $k$-subharmonic on $\Omega$. -/
public theorem kw_isKSubharm_of_contDiffOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContDiffOn ℝ 2 w Ω)
    (hw_adm : ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian w x)) :
    IsKSubharmonicOn k Ω (fun x ↦ (w x : EReal)) := by
  rw [isKSubharmonicOn_iff]
  refine ⟨fun _ _ ↦ EReal.coe_lt_top _,
    (EReal.continuous_coe_iff.mpr continuous_id).continuousOn.comp hw.continuousOn
      (mapsTo_univ _ _) |>.upperSemicontinuousOn, ?_⟩
  intro D hD v hv_c2 hv_cont hv_op hbdry x₀ hx₀
  obtain ⟨hD_open, hD_comp, hD_cl⟩ := (isPrecompactSubdomain_iff D Ω).mp hD
  rw [EReal.coe_le_coe_iff]
  by_contra! hlt
  have hcont_q : ContinuousOn (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (closure D) := by fun_prop
  obtain ⟨yMax, _, hyMax⟩ := hD_comp.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hcont_q
  set M : ℝ := (1 / 2 : ℝ) * ‖yMax‖ ^ 2 + 1
  have hM_le : ∀ y ∈ closure D, (1 / 2 : ℝ) * ‖y‖ ^ 2 ≤ M := fun y hy ↦ by
    have hy' : (1 / 2 : ℝ) * ‖y‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖yMax‖ ^ 2 := hyMax hy
    dsimp only [M]; linarith
  have hgap : 0 < M - (1 / 2 : ℝ) * ‖x₀‖ ^ 2 := by
    have hx' : (1 / 2 : ℝ) * ‖x₀‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖yMax‖ ^ 2 := hyMax (subset_closure hx₀)
    dsimp only [M]; linarith
  set ε : ℝ := (w x₀ - v x₀) / (2 * (M - (1 / 2 : ℝ) * ‖x₀‖ ^ 2))
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
    w y + ε * ((1 / 2 : ℝ) * ‖y‖ ^ 2 - M) - v y
  have hφ_cont : ContinuousOn φ (closure D) :=
    ((hw.continuousOn.mono hD_cl).add
      (continuousOn_const.mul (hcont_q.sub continuousOn_const))).sub hv_cont
  obtain ⟨xStar, hxStar_cl, hmax⟩ := hD_comp.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hφ_cont
  have hφ_x₀ : 0 < φ x₀ := by
    have heval : ε * ((1 / 2 : ℝ) * ‖x₀‖ ^ 2 - M) = -(w x₀ - v x₀) / 2 := by
      have hne : 2 * (M - (1 / 2 : ℝ) * ‖x₀‖ ^ 2) ≠ 0 := by linarith
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_eq_iff hne]
      ring
    dsimp only [φ]; linarith
  have hφ_pos : 0 < φ xStar := hφ_x₀.trans_le (hmax (subset_closure hx₀))
  have hxStar_D : xStar ∈ D := by
    by_contra hnotD
    have hfr : xStar ∈ frontier D := ⟨hxStar_cl, by rwa [hD_open.interior_eq]⟩
    have hle_bd : w xStar ≤ v xStar := EReal.coe_le_coe_iff.mp (hbdry xStar hfr)
    have hq_np : ε * ((1 / 2 : ℝ) * ‖xStar‖ ^ 2 - M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.mpr (hM_le xStar hxStar_cl))
    have : φ xStar ≤ 0 := by dsimp only [φ]; linarith
    linarith
  have hloc : IsLocalMax φ xStar :=
    Filter.mem_of_superset (hD_open.mem_nhds hxStar_D) fun y hy ↦ hmax (subset_closure hy)
  have hw_at : ContDiffAt ℝ 2 w xStar := hw.contDiffAt (hΩ.mem_nhds (hD.subset hxStar_D))
  have hv_at : ContDiffAt ℝ 2 v xStar := hv_c2.contDiffAt (hD_open.mem_nhds hxStar_D)
  have hq_at : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦
      ε * ((1 / 2 : ℝ) * ‖y‖ ^ 2 - M)) xStar :=
    (contDiff_const.mul ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)).contDiffAt
  have hφ_at : ContDiffAt ℝ 2 φ xStar := (hw_at.add hq_at).sub hv_at
  have hq_hess : euclidHessian (fun y : EuclideanSpace ℝ (Fin N) ↦
      ε * ((1 / 2 : ℝ) * ‖y‖ ^ 2 - M)) xStar = ε • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    have h1 : (fun y : EuclideanSpace ℝ (Fin N) ↦ ε * ((1 / 2 : ℝ) * ‖y‖ ^ 2 - M)) =
        fun y ↦ ε * ((1 / 2 : ℝ) * ‖y‖ ^ 2) + (-(ε * M)) := funext fun y ↦ by ring
    rw [h1, euclidHessian_add_const,
      hessianMatrix_const_mul_of_contDiffAt ε
        ((contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt),
      euclidHessian_half_norm_sq]
  have hφ_hess : euclidHessian φ xStar =
      euclidHessian w xStar + ε • (1 : Matrix (Fin N) (Fin N) ℝ) - euclidHessian v xStar := by
    rw [hessianMatrix_sub_of_contDiffAt (hw_at.add hq_at) hv_at,
      hessianMatrix_add_of_contDiffAt hw_at hq_at, hq_hess]
  set A : Matrix (Fin N) (Fin N) ℝ := euclidHessian w xStar + ε • (1 : Matrix (Fin N) (Fin N) ℝ)
  set P : Matrix (Fin N) (Fin N) ℝ := euclidHessian v xStar - A
  have hP_herm : P.IsHermitian := by
    have hvH := isHermitian_hessianMatrix_of_contDiffAt hv_at
    have hwH := isHermitian_hessianMatrix_of_contDiffAt hw_at
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one, hvH, hwH]
  have hP_psd : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (P *ᵥ ξ) := fun ξ ↦ by
    let vξ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ξ
    have hline_cont : ContinuousAt (fun t : ℝ ↦ xStar + t • vξ) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hloc0 : IsLocalMax φ ((fun t : ℝ ↦ xStar + t • vξ) 0) := by
      simpa only [zero_smul, add_zero] using hloc
    have hline_max : IsLocalMax (fun t : ℝ ↦ φ (xStar + t • vξ)) 0 :=
      hloc0.comp_continuous (g := fun t : ℝ ↦ xStar + t • vξ) hline_cont
    obtain ⟨h1, h2⟩ := line_second_deriv_eq_quadForm hφ_at vξ
    have hle0 := second_deriv_nonpos_of_isLocalMax_zero hline_max h1 h2
    have hP_eq : P = -euclidHessian φ xStar := by rw [hφ_hess]; dsimp only [P]; abel
    rw [hP_eq, Matrix.neg_mulVec, dotProduct_neg]
    simpa [vξ] using neg_nonneg.mpr hle0
  have hA_strict : IsStrictKAdmKW k A :=
    isStrictKAdmissibleMatrix_add_smul_one hkN (hw_adm xStar (hD.subset hxStar_D)) hε
  have hAP : A + P = euclidHessian v xStar := by dsimp only [P]; abel
  have hle_Sk := (elemSymmMatrix_le_add_posSemidef hkN
    hA_strict.isKAdmissibleMatrix hP_herm hP_psd).2 k hk1 le_rfl
  rw [hAP, ← kHessianOp_def, (hv_op xStar hxStar_D).2] at hle_Sk
  exact not_lt_of_ge hle_Sk (((isStrictKAdmKW_iff k A).mp hA_strict).2 k hk1 le_rfl)

/-- **Viscosity subsolution test**: if $w$ is viscosity $k$-subharmonic on an open set $\Omega$
and a $C^2$ function $\varphi$ touches $w$ from above at $x_0$ with $w(x_0) = \varphi(x_0)$,
then $D^2\varphi(x_0) \in \overline{\Gamma}_k$. -/
public theorem isKAdmissibleMatrix_of_isKSubharmonicOn_touch_above {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {w : EuclideanSpace ℝ (Fin N) → EReal} (hw : IsKSubharmonicOn k Ω w)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ U)
    (hw₀ : w x₀ = (φ x₀ : EReal))
    (htouch : ∀ᶠ y in 𝓝 x₀, w y ≤ (φ y : EReal)) :
    IsKAdmissibleMatrix k (euclidHessian φ x₀) := by
  by_contra hnot
  have hφ_at : ContDiffAt ℝ 2 φ x₀ := hφ.contDiffAt (hU.mem_nhds hx₀)
  have hH_herm : (euclidHessian φ x₀).IsHermitian := isHermitian_hessianMatrix_of_contDiffAt hφ_at
  obtain ⟨tStar, htStar_pos, hAStar_adm, hSk0, _⟩ :=
    exists_minimal_shift_boundary hk1 hkN hH_herm hnot
  set H : Matrix (Fin N) (Fin N) ℝ := euclidHessian φ x₀
  set AStar : Matrix (Fin N) (Fin N) ℝ := H + tStar • (1 : Matrix (Fin N) (Fin N) ℝ)
  set ε : ℝ := tStar / 2
  have hε : 0 < ε := half_pos htStar_pos
  let q : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
    φ x₀ + fderiv ℝ φ x₀ (y - x₀) + (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ (H *ᵥ (y - x₀).ofLp))
  have ⟨hq_cd, hq_fd, hq_hess⟩ := hessianMatrix_quadForm hH_herm (fderiv ℝ φ x₀) (φ x₀) x₀
  let R : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ φ y - q y
  have hR_cd : ContDiffOn ℝ 2 R U := hφ.sub hq_cd.contDiffOn
  have hR_at : ContDiffAt ℝ 2 R x₀ := hR_cd.contDiffAt (hU.mem_nhds hx₀)
  have hR_x₀ : R x₀ = 0 := by simp [R, q]
  have hR_fderiv_x₀ : fderiv ℝ R x₀ = 0 := by
    have hdR : HasFDerivAt R (fderiv ℝ φ x₀ - fderiv ℝ q x₀) x₀ :=
      (hφ_at.differentiableAt (by norm_num)).hasFDerivAt.sub
        (hq_cd.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    rw [hdR.fderiv, hq_fd, sub_self]
  have hR_hess_x₀ : euclidHessian R x₀ = 0 := by
    rw [hessianMatrix_sub_of_contDiffAt hφ_at hq_cd.contDiffAt, hq_hess x₀, sub_self]
  have hR_hess_cont : ContinuousAt (euclidHessian R) x₀ :=
    ((contDiffOn_hessianMatrix (n := 0) hU hR_cd).continuousOn).continuousAt (hU.mem_nhds hx₀)
  have hsmall_ev : ∀ᶠ y in 𝓝 x₀, ∀ i j : Fin N, |euclidHessian R y i j| <
      ε / ((N : ℝ) ^ 2 + 1) := by
    let entryCLM : Fin N → Fin N → Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ := fun i j ↦
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hcont_ij : ∀ i j : Fin N, ContinuousAt (fun y ↦ euclidHessian R y i j) x₀ := fun i j ↦
      ((entryCLM i j).continuous.continuousAt).comp hR_hess_cont
    have hev_ij : ∀ i j : Fin N, ∀ᶠ y in 𝓝 x₀, |euclidHessian R y i j| <
        ε / ((N : ℝ) ^ 2 + 1) := fun i j ↦ by
      have h0 : |euclidHessian R x₀ i j| < ε / ((N : ℝ) ^ 2 + 1) := by
        rw [hR_hess_x₀, Matrix.zero_apply, abs_zero]; positivity
      exact (continuous_abs.continuousAt.comp (hcont_ij i j)).eventually (Iio_mem_nhds h0)
    exact Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ hev_ij i j
  have hall_ev : ∀ᶠ y in 𝓝 x₀, y ∈ U ∧ w y ≤ (φ y : EReal) ∧
      ∀ i j : Fin N, |euclidHessian R y i j| < ε / ((N : ℝ) ^ 2 + 1) :=
    Filter.inter_mem (hU.mem_nhds hx₀) (htouch.and hsmall_ev)
  rcases Metric.mem_nhds_iff.mp hall_ev with ⟨r₀, hr₀, hball₀⟩
  set r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcl_sub : Metric.closedBall x₀ r ⊆ Metric.ball x₀ r₀ :=
    Metric.closedBall_subset_ball (half_lt_self hr₀)
  have hR_quad_le : ∀ y ∈ Metric.closedBall x₀ r,
      R y ≤ (ε / 2) * ‖y - x₀‖ ^ 2 := fun y hy ↦ by
    set d : EuclideanSpace ℝ (Fin N) := y - x₀
    let g : ℝ → ℝ := fun t ↦ R (x₀ + t • d) - (ε / 2) * t ^ 2 * ‖d‖ ^ 2
    let g' : ℝ → ℝ := fun t ↦ fderiv ℝ R (x₀ + t • d) d - ε * t * ‖d‖ ^ 2
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • d ∈ Metric.closedBall x₀ r := fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      have hd_le : ‖d‖ ≤ r := by simpa [d, Metric.mem_closedBall, dist_eq_norm] using hy
      nlinarith [ht.2, norm_nonneg d]
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
      have hmemU : x₀ + t • d ∈ U := (hball₀ (hcl_sub (hseg t ht))).1
      have hRat := hR_cd.contDiffAt (hU.mem_nhds hmemU)
      have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • d) d t := by
        simpa using ((hasDerivAt_id t).smul_const d).const_add x₀
      have h1 := (hRat.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hline
      have h2 : HasDerivAt (fun s : ℝ ↦ (ε / 2) * s ^ 2 * ‖d‖ ^ 2) (ε * t * ‖d‖ ^ 2) t := by
        have hp := ((hasDerivAt_pow 2 t).const_mul (ε / 2)).mul_const (‖d‖ ^ 2)
        convert hp using 1; ring
      exact h1.sub h2
    have hg'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g'
        (d.ofLp ⬝ᵥ (euclidHessian R (x₀ + t • d) *ᵥ d.ofLp) - ε * ‖d‖ ^ 2) t := fun t ht ↦ by
      have hmemU : x₀ + t • d ∈ U := (hball₀ (hcl_sub (hseg t ht))).1
      have hRat := hR_cd.contDiffAt (hU.mem_nhds hmemU)
      have h2 := (line_second_deriv_eq_quadForm hRat d).2
      have hshift : (fun s : ℝ ↦ fderiv ℝ R (x₀ + s • d) d) =
          (fun u : ℝ ↦ fderiv ℝ R ((x₀ + t • d) + u • d) d) ∘ (fun s ↦ s - t) := by
        ext s; simp only [Function.comp_apply, sub_smul, add_assoc]; abel_nf
      have h1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ R (x₀ + s • d) d)
          (d.ofLp ⬝ᵥ (euclidHessian R (x₀ + t • d) *ᵥ d.ofLp)) t := by
        rw [hshift]
        have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
          simpa using (hasDerivAt_id t).sub_const t
        have hcomp := h2.comp_of_eq t hsub (sub_self t).symm
        simpa using hcomp
      have hlin : HasDerivAt (fun s : ℝ ↦ ε * s * ‖d‖ ^ 2) (ε * ‖d‖ ^ 2) t := by
        have h := ((hasDerivAt_id t).const_mul ε).mul_const (‖d‖ ^ 2)
        simpa using h
      exact h1.sub hlin
    have hg'_nonpos : ∀ t ∈ Icc (0 : ℝ) 1,
        d.ofLp ⬝ᵥ (euclidHessian R (x₀ + t • d) *ᵥ d.ofLp) - ε * ‖d‖ ^ 2 ≤ 0 := fun t ht ↦ by
      have hsmall := (hball₀ (hcl_sub (hseg t ht))).2.2
      have hdd : d.ofLp ⬝ᵥ d.ofLp = ‖d‖ ^ 2 := dotProduct_ofLp_self_eq_norm_sq d
      have hexp : d.ofLp ⬝ᵥ (euclidHessian R (x₀ + t • d) *ᵥ d.ofLp) =
          ∑ i : Fin N, ∑ j : Fin N, euclidHessian R (x₀ + t • d) i j * (d.ofLp i * d.ofLp j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hle : d.ofLp ⬝ᵥ (euclidHessian R (x₀ + t • d) *ᵥ d.ofLp) ≤
          ((N : ℝ) ^ 2 * (ε / ((N : ℝ) ^ 2 + 1))) * ‖d‖ ^ 2 := by
        rw [hexp]
        calc ∑ i : Fin N, ∑ j : Fin N, euclidHessian R (x₀ + t • d) i j * (d.ofLp i * d.ofLp j)
            ≤ ∑ i : Fin N, ∑ j : Fin N,
                |euclidHessian R (x₀ + t • d) i j * (d.ofLp i * d.ofLp j)| :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
          _ ≤ ∑ i : Fin N, ∑ j : Fin N, (ε / ((N : ℝ) ^ 2 + 1)) * ‖d‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              have hij := (hsmall i j).le
              have hprod : |d.ofLp i * d.ofLp j| ≤ ‖d‖ ^ 2 := by
                have hi : d.ofLp i * d.ofLp i ≤ ‖d‖ ^ 2 := by
                  rw [← hdd]
                  exact Finset.single_le_sum (fun m _ ↦ mul_self_nonneg (d.ofLp m))
                    (Finset.mem_univ i)
                have hj : d.ofLp j * d.ofLp j ≤ ‖d‖ ^ 2 := by
                  rw [← hdd]
                  exact Finset.single_le_sum (fun m _ ↦ mul_self_nonneg (d.ofLp m))
                    (Finset.mem_univ j)
                rw [abs_mul]
                nlinarith [sq_abs (d.ofLp i), sq_abs (d.ofLp j),
                  sq_nonneg (|d.ofLp i| - |d.ofLp j|)]
              exact mul_le_mul hij hprod (abs_nonneg _) (by positivity)
          _ = ((N : ℝ) ^ 2 * (ε / ((N : ℝ) ^ 2 + 1))) * ‖d‖ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, sq]; ring
      have hfrac : (N : ℝ) ^ 2 * (ε / ((N : ℝ) ^ 2 + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith [sq_nonneg ‖d‖]
    have hg'_anti : AntitoneOn g' (Icc (0 : ℝ) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t ht ↦ (hg'_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hg'_deriv t (interior_subset ht)).deriv]
          exact hg'_nonpos t (interior_subset ht))
    have hg'_le0 : ∀ t ∈ Icc (0 : ℝ) 1, g' t ≤ 0 := fun t ht ↦ by
      have h0 : g' 0 = 0 := by simp [g', hR_fderiv_x₀]
      exact (hg'_anti ⟨le_rfl, zero_le_one⟩ ht ht.1).trans_eq h0
    have hg_anti : AntitoneOn g (Icc (0 : ℝ) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hg_deriv t (interior_subset ht)).deriv]
          exact hg'_le0 t (interior_subset ht))
    have h10 := hg_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hg0 : g 0 = 0 := by simp [g, hR_x₀]
    have hg1 : g 1 = R y - (ε / 2) * ‖y - x₀‖ ^ 2 := by simp [g, d]
    linarith
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
    (φ x₀ - (ε / 4) * r ^ 2) + fderiv ℝ φ x₀ (y - x₀) +
      (1 / 2 : ℝ) * ((y - x₀).ofLp ⬝ᵥ (AStar *ᵥ (y - x₀).ofLp))
  have ⟨hv_cd, _, hv_hess⟩ := hessianMatrix_quadForm
    ((isKAdmissibleMatrix_iff k AStar).mp hAStar_adm).1 (fderiv ℝ φ x₀)
    (φ x₀ - (ε / 4) * r ^ 2) x₀
  have hD : IsPrecompactSubdomain (Metric.ball x₀ r) Ω := by
    rw [isPrecompactSubdomain_iff]
    refine ⟨Metric.isOpen_ball, ?_, ?_⟩
    · exact (isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure
        (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
    · exact (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
        (fun y hy ↦ hUΩ (hball₀ (hcl_sub hy)).1)
  have hbdry : ∀ y ∈ frontier (Metric.ball x₀ r), w y ≤ (v y : EReal) := fun y hy ↦ by
    have hcl : y ∈ Metric.closedBall x₀ r :=
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
        (frontier_subset_closure hy)
    have hdist : ‖y - x₀‖ = r := by
      have hge : r ≤ dist y x₀ := by
        by_contra hlt; push Not at hlt
        exact hy.2 (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball.mpr hlt)
      have hle : dist y x₀ ≤ r := Metric.mem_closedBall.mp hcl
      rw [← dist_eq_norm]; exact le_antisymm hle hge
    have hw_le_φ : w y ≤ (φ y : EReal) := (hball₀ (hcl_sub hcl)).2.1
    have hφ_le_v : φ y ≤ v y := by
      have hR_le := hR_quad_le y hcl
      have hv_eq : v y = q y + (tStar / 2) * ‖y - x₀‖ ^ 2 - (ε / 4) * r ^ 2 := by
        have hA_quad : (y - x₀).ofLp ⬝ᵥ (AStar *ᵥ (y - x₀).ofLp) =
            (y - x₀).ofLp ⬝ᵥ (H *ᵥ (y - x₀).ofLp) + tStar * ‖y - x₀‖ ^ 2 := by
          dsimp only [AStar]
          rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_smul, smul_eq_mul, dotProduct_ofLp_self_eq_norm_sq]
        dsimp only [v, q]; rw [hA_quad]; ring
      dsimp only [R] at hR_le
      rw [hv_eq, hdist]
      rw [hdist] at hR_le
      dsimp only [ε] at hR_le ⊢
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      nlinarith
    exact hw_le_φ.trans (EReal.coe_le_coe_iff.mpr hφ_le_v)
  have hcomp := hw.comparison hD (v := v) hv_cd.contDiffOn hv_cd.continuous.continuousOn
    (fun y _ ↦ ⟨by rw [hv_hess y]; exact hAStar_adm, by rw [kHessianOp_def, hv_hess y, hSk0]⟩)
    hbdry (Metric.mem_ball_self hr)
  rw [hw₀, EReal.coe_le_coe_iff] at hcomp
  have hv_x₀ : v x₀ = φ x₀ - (ε / 4) * r ^ 2 := by simp [v]
  rw [hv_x₀] at hcomp
  have hpos : 0 < (ε / 4) * r ^ 2 := by positivity
  linarith

end ViscosityCharacterization

end TauCeti.PDE

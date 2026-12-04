/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarModelTheory.ContinuousSyntax
public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Matrix Commutator Decompositions and Continuous-Logic Trace Formulas

This module establishes sharp unit-ball commutator decompositions for traceless complex matrices and
constructs continuous first-order trace formulas (`CStarFormula`) on unital $C^*$-algebras:

1. **Sharp unit-ball commutator decompositions**
   - `PaperLib.CStarAlgebra.exists_commutator_of_isSelfAdjoint_trace_eq_zero`: every self-adjoint
     matrix $H \in M_N(\mathbb{C})$ with $\|H\| \le 1$ and $\mathrm{Tr}(H) = 0$ is a single
     unit-ball commutator $[A, B]$ ($\|A\|, \|B\| \le 1$).
   - `PaperLib.CStarAlgebra.exists_commutator_sum_of_trace_eq_zero`: every matrix
     $Z \in M_N(\mathbb{C})$ with $\|Z\| \le 1$ and $\mathrm{Tr}(Z) = 0$ decomposes as a sum of two
     unit-ball commutators $\sum_{j=0}^1 [U_j, V_j]$ ($\|U_j\|, \|V_j\| \le 1$).
2. **Continuous-logic commutator-trace formulas and matrix sentences**
   - `PaperLib.CStarAlgebra.matrixNormTrace`,
     `PaperLib.CStarAlgebra.isTracialState_matrixNormTrace`:
     the normalized tracial state $\mathrm{tr}_N(M) = N^{-1}\mathrm{Tr}(M)$ on $M_N(\mathbb{C})$.
   - `PaperLib.CStarAlgebra.commDistFormula`, `PaperLib.CStarAlgebra.trReOf`,
     `PaperLib.CStarAlgebra.trImOf`: continuous formulas expressing unit-ball distance to
     $2$-commutator sums and recovering $\mathrm{Re}\,\mathrm{tr}_{n+1}$ and
     $\mathrm{Im}\,\mathrm{tr}_{n+1}$ via complex polarization on matrix algebras.
   - `PaperLib.CStarAlgebra.scaleSentence`, `PaperLib.CStarAlgebra.addSentence`,
     `PaperLib.CStarAlgebra.oneSentence`, `PaperLib.CStarAlgebra.posSentence`,
     `PaperLib.CStarAlgebra.tracialSentence`, `PaperLib.CStarAlgebra.commExactSentence`,
     `PaperLib.CStarAlgebra.orthoProjSentence`: continuous sentences encoding the tracial state
     axioms, exact commutator-sum approximation, and parametric families of quasi-orthogonal
     unit-ball projections.

## Main declarations

- `PaperLib.CStarAlgebra.exists_commutator_of_isSelfAdjoint_trace_eq_zero`,
  `PaperLib.CStarAlgebra.exists_commutator_sum_of_trace_eq_zero`
- `PaperLib.CStarAlgebra.matrixNormTrace`, `PaperLib.CStarAlgebra.isTracialState_matrixNormTrace`,
  `PaperLib.CStarAlgebra.norm_toGNS_sq`, `PaperLib.CStarAlgebra.norm_apply_le_of_isTracialState`
- `PaperLib.CStarAlgebra.commDistFormula`, `PaperLib.CStarAlgebra.trReOf`,
  `PaperLib.CStarAlgebra.trImOf`
- `PaperLib.CStarAlgebra.scaleSentence`, `PaperLib.CStarAlgebra.addSentence`,
  `PaperLib.CStarAlgebra.oneSentence`, `PaperLib.CStarAlgebra.posSentence`,
  `PaperLib.CStarAlgebra.tracialSentence`, `PaperLib.CStarAlgebra.commExactSentence`,
  `PaperLib.CStarAlgebra.orthoProjSentence`

## References

- Nathanial P. Brown and Narutaka Ozawa, *C*-Algebras and Finite-Dimensional Approximations*,
  AMS GSM 88, 2008.
- Masamichi Takesaki, *Theory of Operator Algebras I*, Springer, 1979.
- Liming Ge and Don Hadwin, *Ultraproducts of C*-algebras*, Operator Theory: Advances and
  Applications 127, Birkhäuser, 2001.
- Hiroshi Ando and Uffe Haagerup, *Ultraproducts of von Neumann algebras*, J. Funct. Anal. 266
  (2014), 6842–6913.
- Itaï Ben Yaacov, Alexander Berenstein, C. Ward Henson, and Alexander Usvyatsov, *Model theory
  for metric structures*, LMS Lecture Note Ser. 350, 2008.
-/

public section
noncomputable section

open CStarAlgebra Filter Finset
open scoped ComplexOrder CStarAlgebra InnerProductSpace Matrix

namespace PaperLib.CStarAlgebra

/-! ### 1. Matrix Norm, Unitary, and Commutator Helpers -/

section CommutatorDecomposition

/-- Any element `U` of a unital $C^*$-algebra satisfying `star U * U = 1` lies in the unit
ball. -/
lemma norm_le_one_of_star_mul_self_eq_one {A : Type*} [CStarAlgebra A]
    {U : A} (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ ^ 2 ≤ 1 := by
    rw [sq, ← CStarRing.norm_star_mul_self, hU]
    obtain (_ | _) := subsingleton_or_nontrivial A
    · simp [Subsingleton.elim (1 : A) 0]
    · exact norm_one.le
  nlinarith [norm_nonneg U]

private lemma norm_mul_le_one {A : Type*} [CStarAlgebra A] {x y : A}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 :=
  (norm_mul_le x y).trans ((mul_le_mul hx hy (norm_nonneg y) zero_le_one).trans_eq (one_mul 1))

private lemma norm_conj_le_one {A : Type*} [CStarAlgebra A] {U X : A}
    (hU : ‖U‖ ≤ 1) (hX : ‖X‖ ≤ 1) : ‖U * X * star U‖ ≤ 1 :=
  norm_mul_le_one (norm_mul_le_one hU hX) (by simpa [norm_star] using hU)

/-- A diagonal matrix in `CStarMatrix n n ℂ` whose diagonal entries lie in the closed unit disk
has operator norm at most `1`. -/
lemma norm_cstarMatrix_diagonal_le {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1) :
    ‖CStarMatrix.ofMatrix (Matrix.diagonal d)‖ ≤ 1 := by
  let D : CStarMatrix n n ℂ := CStarMatrix.ofMatrix (Matrix.diagonal d)
  let R : CStarMatrix n n ℂ :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ ((Real.sqrt (1 - ‖d i‖ ^ 2) : ℝ) : ℂ))
  have hDR : 1 - star D * D = star R * R := by
    ext i j
    simp only [D, R, CStarMatrix.sub_apply, CStarMatrix.one_apply, CStarMatrix.mul_apply,
      CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp),
        Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp only [↓reduceIte]
      have hsq : ‖d i‖ ^ 2 ≤ 1 := by nlinarith [hd i, norm_nonneg (d i)]
      have hrt : Real.sqrt (1 - ‖d i‖ ^ 2) ^ 2 = 1 - ‖d i‖ ^ 2 := Real.sq_sqrt (by linarith)
      rw [Complex.star_def, Complex.conj_mul', Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
        ← Complex.ofReal_pow, hrt]
      push_cast; ring
    · simp only [hij, ↓reduceIte]
      rw [Finset.sum_eq_zero (fun k _ ↦ by by_cases hki : k = i <;> simp [hki, hij]),
        Finset.sum_eq_zero (fun k _ ↦ by by_cases hki : k = i <;> simp [hki, hij]), sub_zero]
  have hle : star D * D ≤ 1 := sub_nonneg.mp (hDR ▸ star_mul_self_nonneg R)
  have hsq : ‖D‖ ^ 2 ≤ 1 := by
    rw [sq, ← CStarRing.norm_star_mul_self]
    obtain (_ | _) := subsingleton_or_nontrivial (CStarMatrix n n ℂ)
    · simp [Subsingleton.elim (star D * D) 0]
    · exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle).trans_eq norm_one
  nlinarith [norm_nonneg D]

/-- Permutation matrix in `CStarMatrix n n ℂ` associated to a permutation `σ : Equiv.Perm n`. -/
def permCStarMatrix {n : Type*} [DecidableEq n]
    (σ : Equiv.Perm n) : CStarMatrix n n ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if σ i = j then 1 else 0)

@[simp]
lemma permCStarMatrix_apply {n : Type*} [DecidableEq n]
    (σ : Equiv.Perm n) (i j : n) : permCStarMatrix σ i j = if σ i = j then 1 else 0 := by
  rw [permCStarMatrix]; rfl

@[simp]
lemma permCStarMatrix_mul_star {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : permCStarMatrix σ * star (permCStarMatrix σ) = 1 := by
  ext i j
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, permCStarMatrix_apply,
    CStarMatrix.one_apply]
  rw [Finset.sum_eq_single (σ i) (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : σ j ≠ σ i := fun h ↦ hij (σ.injective h.symm)
    simp [hij, hne]

@[simp]
lemma star_permCStarMatrix_mul {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : star (permCStarMatrix σ) * permCStarMatrix σ = 1 := by
  ext i j
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, permCStarMatrix_apply,
    CStarMatrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)
    (fun k _ hk ↦ by
      have hne : σ k ≠ i := fun h ↦ hk (σ.symm_apply_eq.mpr h.symm).symm
      simp [hne])
    (by simp)]
  by_cases hij : i = j <;> simp [hij]

/-- Every permutation matrix in `CStarMatrix n n ℂ` has norm at most `1`. -/
lemma norm_permCStarMatrix_le {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : ‖permCStarMatrix σ‖ ≤ 1 :=
  norm_le_one_of_star_mul_self_eq_one (star_permCStarMatrix_mul σ)

private lemma fin_tele_sum {k : ℕ} (s : Fin (k + 1) → ℝ) (hs0 : s 0 = 0)
    (g : Fin k → ℝ) (hstep : ∀ r : Fin k, s r.succ - s r.castSucc = g r) :
    s (Fin.last k) = ∑ r : Fin k, g r := by
  have h : ∀ m : ℕ, (hm : m ≤ k) →
      s ⟨m, Nat.lt_succ_of_le hm⟩ =
        ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < m), g r := by
    intro m; induction m with
    | zero => intro _; simpa using hs0
    | succ m ihm =>
      intro hm
      have hsplit : Finset.univ.filter (fun r : Fin k ↦ r.1 < m + 1) =
          insert ⟨m, by omega⟩ (Finset.univ.filter (fun r : Fin k ↦ r.1 < m)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_insert (by simp), ← ihm (Nat.le_of_succ_le hm)]
      have hst := hstep ⟨m, by omega⟩
      change s ⟨m + 1, Nat.lt_succ_of_le hm⟩ -
        s ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ = g ⟨m, by omega⟩ at hst
      linarith
  have hk := h k le_rfl
  rw [show Finset.univ.filter (fun r : Fin k ↦ r.1 < k) = Finset.univ by ext r; simp] at hk
  exact hk

private lemma exists_greedy_prefix_sums {N : ℕ} (d : Fin N → ℝ)
    (hd_norm : ∀ i, |d i| ≤ 1) (hd_sum : ∑ i : Fin N, d i = 0) :
    ∀ k : ℕ, k ≤ N → ∃ (f : Fin k ↪ Fin N) (s : Fin (k + 1) → ℝ),
      s 0 = 0 ∧ (∀ m, |s m| ≤ 1) ∧ (∀ r : Fin k, s r.succ - s r.castSucc = d (f r)) := by
  intro k; induction k with
  | zero =>
    intro _
    exact ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩, fun _ ↦ 0, rfl, fun _ ↦ by simp, fun r ↦ r.elim0⟩
  | succ k ih =>
    intro hkN
    obtain ⟨f, s, hs0, hs_bound, hs_step⟩ := ih (Nat.le_of_succ_le hkN)
    let used : Finset (Fin N) := Finset.univ.map f
    let rem : Finset (Fin N) := Finset.univ \ used
    have hrem_ne : rem.Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
      simp [used]; omega
    have hsum_split : s (Fin.last k) + ∑ x ∈ rem, d x = 0 := by
      have hu : ∑ x ∈ used, d x = s (Fin.last k) := by
        simp [used, fin_tele_sum s hs0 (fun r ↦ d (f r)) hs_step]
      have hsd := Finset.sum_sdiff (f := d) (Finset.subset_univ used)
      rw [hu, hd_sum] at hsd; linarith
    obtain ⟨x, hx_rem, hx_bound⟩ : ∃ x ∈ rem, |s (Fin.last k) + d x| ≤ 1 := by
      rcases le_or_gt (s (Fin.last k)) 0 with hs_le | hs_gt
      · obtain ⟨x, hx_mem, hx_nn⟩ : ∃ x ∈ rem, 0 ≤ d x := by
          by_contra hnone; push Not at hnone; linarith [Finset.sum_neg hnone hrem_ne]
        exact ⟨x, hx_mem, abs_le.mpr ⟨by linarith [(abs_le.mp (hs_bound (Fin.last k))).1],
          by linarith [(abs_le.mp (hd_norm x)).2]⟩⟩
      · obtain ⟨x, hx_mem, hx_np⟩ : ∃ x ∈ rem, d x ≤ 0 := by
          by_contra hnone; push Not at hnone
          linarith [Finset.sum_nonneg fun y hy ↦ (hnone y hy).le]
        exact ⟨x, hx_mem, abs_le.mpr ⟨by linarith [(abs_le.mp (hd_norm x)).1],
          by linarith [(abs_le.mp (hs_bound (Fin.last k))).2]⟩⟩
    have hx_not_used : x ∉ used := (Finset.mem_sdiff.mp hx_rem).2
    let f' : Fin (k + 1) ↪ Fin N :=
      ⟨Fin.snoc f x, fun a b hab ↦ by
        induction a using Fin.lastCases <;> induction b using Fin.lastCases
        · rfl
        · rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hab.symm⟩) hx_not_used
        · rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
          exact absurd (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hab⟩) hx_not_used
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (f.injective hab)⟩
    let s' : Fin (k + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) s (s (Fin.last k) + d x)
    refine ⟨f', s', ?_, ?_, ?_⟩
    · change Fin.snoc (α := fun _ ↦ ℝ) s (s (Fin.last k) + d x) (0 : Fin (k + 1)).castSucc = 0
      rw [Fin.snoc_castSucc, hs0]
    · intro m; induction m using Fin.lastCases with
      | last => dsimp [s']; rw [Fin.snoc_last]; exact hx_bound
      | cast m' => dsimp [s']; rw [Fin.snoc_castSucc]; exact hs_bound m'
    · intro r; induction r using Fin.lastCases with
      | last =>
        change Fin.snoc (α := fun _ ↦ ℝ) s (s (Fin.last k) + d x) (Fin.last (k + 1)) -
          Fin.snoc (α := fun _ ↦ ℝ) s (s (Fin.last k) + d x) (Fin.last k).castSucc =
            d (Fin.snoc (α := fun _ ↦ Fin N) f x (Fin.last k))
        rw [Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]; ring
      | cast r' =>
        change Fin.snoc (α := fun _ ↦ ℝ) s (s (Fin.last k) + d x) r'.succ.castSucc -
          Fin.snoc (α := fun _ ↦ ℝ) s (s (Fin.last k) + d x) r'.castSucc.castSucc =
            d (Fin.snoc (α := fun _ ↦ Fin N) f x r'.castSucc)
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, hs_step r']

private lemma exists_diag_commutator_of_trace_eq_zero {N : ℕ}
    (d : Fin N → ℝ) (hd_norm : ∀ i, |d i| ≤ 1) (hd_sum : ∑ i : Fin N, d i = 0) :
    ∃ A B : CStarMatrix (Fin N) (Fin N) ℂ,
      ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ (d i : ℂ)) = A * B - B * A := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, 0, by simp, by simp, by ext i; exact i.elim0⟩
  have hNe : NeZero N := ⟨by omega⟩
  obtain ⟨f, s_ext, hs0, hs_bound, hs_step⟩ := exists_greedy_prefix_sums d hd_norm hd_sum N le_rfl
  let e : Fin N ≃ Fin N :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩)
  let s : Fin N → ℝ := fun k ↦ s_ext k.castSucc
  have hsN0 : s_ext (Fin.last N) = 0 := by
    rw [fin_tele_sum s_ext hs0 (fun r ↦ d (e r)) hs_step, Equiv.sum_comp e, hd_sum]
  let c : Equiv.Perm (Fin N) :=
    { toFun := fun k ↦ ⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩
      invFun := fun k ↦ ⟨(k.1 + (N - 1)) % N, Nat.mod_lt _ (by omega)⟩
      left_inv := fun k ↦ by
        ext; dsimp only; have hk := k.2
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hlast | hlt
        · have hkN : k.1 = N - 1 := by omega
          have hmod1 : (N - 1) % N = N - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hkN, Nat.sub_add_cancel hN, Nat.mod_self, zero_add, hmod1]
        · rw [Nat.mod_eq_of_lt hlt, show k.1 + 1 + (N - 1) = k.1 + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      right_inv := fun k ↦ by
        ext; dsimp only; have hk := k.2
        rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
        · have hmod1 : (N - 1) % N = N - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hk0, zero_add, hmod1, Nat.sub_add_cancel hN, Nat.mod_self]
        · have hmod2 : (k.1 - 1) % N = k.1 - 1 := Nat.mod_eq_of_lt (by omega)
          rw [show k.1 + (N - 1) = (k.1 - 1) + N by omega, Nat.add_mod_right,
            hmod2, show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt hk] }
  have hs_cyclic : ∀ k : Fin N, s (c k) - s k = d (e k) := by
    intro k; have hk := k.2
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hlast | hlt
    · have hkN : k.1 = N - 1 := by omega
      have hc0 : s (c k) = s_ext 0 := by
        have hck : c k = ⟨0, by omega⟩ := by
          ext; dsimp [c]; rw [hkN, Nat.sub_add_cancel hN, Nat.mod_self]
        rw [hck]; rfl
      have hst := hs_step k
      have hksucc : s_ext k.succ = s_ext (Fin.last N) := by congr 1; ext; simp [hkN]; omega
      have hde : d (f k) = d (e k) := rfl
      have hsk : s_ext k.castSucc = s k := rfl
      linarith
    · rw [show c k = ⟨k.1 + 1, hlt⟩ by ext; dsimp [c]; exact Nat.mod_eq_of_lt hlt]
      exact hs_step k
  let P : CStarMatrix (Fin N) (Fin N) ℂ := permCStarMatrix c
  let D : CStarMatrix (Fin N) (Fin N) ℂ :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun k ↦ (s k : ℂ))
  let Q : CStarMatrix (Fin N) (Fin N) ℂ := permCStarMatrix e.symm
  have hdiag_e : CStarMatrix.ofMatrix (Matrix.diagonal fun k ↦ (d (e k) : ℂ)) =
      (P * D) * star P - star P * (P * D) := by
    rw [show (P * D) * star P - star P * (P * D) = P * D * star P - D by
      rw [← mul_assoc (star P) P D, star_permCStarMatrix_mul, one_mul]]
    ext i j
    simp only [CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply, CStarMatrix.mul_apply,
      CStarMatrix.sub_apply, CStarMatrix.star_apply, P, D, permCStarMatrix_apply]
    rw [Finset.sum_eq_single (c j) (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      rw [Finset.sum_eq_single (c i) (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
      simp [← Complex.ofReal_sub, hs_cyclic]
    · simp [hij]
  have hconj : Q * CStarMatrix.ofMatrix (Matrix.diagonal fun k ↦ (d (e k) : ℂ)) * star Q =
      CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ (d i : ℂ)) := by
    ext i j
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
      Matrix.diagonal_apply, Q, permCStarMatrix_apply]
    rw [Finset.sum_eq_single (e.symm j) (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      rw [Finset.sum_eq_single (e.symm i) (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]; simp
    · simp [hij]
  have hP : ‖P‖ ≤ 1 := norm_permCStarMatrix_le c
  have hD : ‖D‖ ≤ 1 := norm_cstarMatrix_diagonal_le _ fun k ↦ by
    simpa [Complex.norm_real] using hs_bound k.castSucc
  have hQ : ‖Q‖ ≤ 1 := norm_permCStarMatrix_le e.symm
  refine ⟨Q * (P * D) * star Q, Q * star P * star Q,
    norm_conj_le_one hQ (norm_mul_le_one hP hD),
    norm_conj_le_one hQ (by simpa [norm_star] using hP), ?_⟩
  have hQ_unit : star Q * Q = 1 := star_permCStarMatrix_mul e.symm
  rw [← hconj, hdiag_e]
  calc Q * ((P * D) * star P - star P * (P * D)) * star Q
      = Q * (P * D) * (star Q * Q) * star P * star Q -
          Q * star P * (star Q * Q) * (P * D) * star Q := by rw [hQ_unit]; noncomm_ring
    _ = (Q * (P * D) * star Q) * (Q * star P * star Q) -
          (Q * star P * star Q) * (Q * (P * D) * star Q) := by noncomm_ring

/-- Every self-adjoint complex matrix $H \in M_N(\mathbb{C})$ with $\|H\| \le 1$ and
$\mathrm{Tr}(H) = 0$ is a single commutator $A B - B A$ of matrices with $\|A\| \le 1$ and
$\|B\| \le 1$. -/
theorem exists_commutator_of_isSelfAdjoint_trace_eq_zero {N : ℕ}
    (H : CStarMatrix (Fin N) (Fin N) ℂ) (hH_sa : IsSelfAdjoint H) (hH_norm : ‖H‖ ≤ 1)
    (hH_tr : Matrix.trace (CStarMatrix.ofMatrix.symm H) = 0) :
    ∃ A B : CStarMatrix (Fin N) (Fin N) ℂ,
      ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ H = A * B - B * A := by
  let M : Matrix (Fin N) (Fin N) ℂ := CStarMatrix.ofMatrix.symm H
  have hM : M.IsHermitian := hH_sa
  let U : CStarMatrix (Fin N) (Fin N) ℂ :=
    CStarMatrix.ofMatrix (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hU_star : star U * U = 1 := by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star, Equiv.symm_apply_apply]
    exact Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU_norm : ‖U‖ ≤ 1 := norm_le_one_of_star_mul_self_eq_one hU_star
  let d : Fin N → ℝ := hM.eigenvalues
  let D : CStarMatrix (Fin N) (Fin N) ℂ :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun i ↦ (d i : ℂ))
  have hspec : H = U * D * star U := by
    apply CStarMatrix.ofMatrix.symm.injective
    have hs := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
    change M = (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ
    simpa [M, d, Function.comp_def, mul_assoc] using hs
  have hD_eq : D = star U * H * U := by
    calc D = (star U * U) * D * (star U * U) := by rw [hU_star, one_mul, mul_one]
      _ = star U * (U * D * star U) * U := by noncomm_ring
      _ = star U * H * U := by rw [← hspec]
  have hd_norm : ∀ i : Fin N, |d i| ≤ 1 := by
    intro i
    have hD_norm : ‖D‖ ≤ 1 := by
      rw [hD_eq]
      exact norm_mul_le_one (norm_mul_le_one (by simpa [norm_star] using hU_norm) hH_norm) hU_norm
    have hdi : ‖D i i‖ = |d i| := by simp [D, Complex.norm_real]
    linarith [CStarMatrix.norm_entry_le_norm (M := D) (i := i) (j := i)]
  have hd_sum : ∑ i : Fin N, d i = 0 := by
    have htr := hM.trace_eq_sum_eigenvalues; rw [hH_tr] at htr
    simpa [d] using congrArg Complex.re htr.symm
  obtain ⟨A₀, B₀, hA₀, hB₀, hD_comm⟩ :=
    exists_diag_commutator_of_trace_eq_zero d hd_norm hd_sum
  refine ⟨U * A₀ * star U, U * B₀ * star U,
    norm_conj_le_one hU_norm hA₀, norm_conj_le_one hU_norm hB₀, ?_⟩
  have hD_eq' : D = A₀ * B₀ - B₀ * A₀ := hD_comm
  rw [hspec, hD_eq']
  calc U * (A₀ * B₀ - B₀ * A₀) * star U
      = U * A₀ * (star U * U) * B₀ * star U - U * B₀ * (star U * U) * A₀ * star U := by
        rw [hU_star]; noncomm_ring
    _ = (U * A₀ * star U) * (U * B₀ * star U) - (U * B₀ * star U) * (U * A₀ * star U) := by
        noncomm_ring

/-- Every complex matrix $Z \in M_N(\mathbb{C})$ with $\|Z\| \le 1$ and $\mathrm{Tr}(Z) = 0$
decomposes as a sum of two commutators $\sum_{j=0}^1 [U_j, V_j]$ with $\|U_j\| \le 1$ and
$\|V_j\| \le 1$. -/
theorem exists_commutator_sum_of_trace_eq_zero {N : ℕ}
    (Z : CStarMatrix (Fin N) (Fin N) ℂ) (hZ_norm : ‖Z‖ ≤ 1)
    (hZ_tr : Matrix.trace (CStarMatrix.ofMatrix.symm Z) = 0) :
    ∃ U V : Fin 2 → CStarMatrix (Fin N) (Fin N) ℂ,
      (∀ j, ‖U j‖ ≤ 1 ∧ ‖V j‖ ≤ 1) ∧
      Z = ∑ j : Fin 2, (U j * V j - V j * U j) := by
  let H₁ : CStarMatrix (Fin N) (Fin N) ℂ := ((1 / 2 : ℂ)) • (Z + star Z)
  let H₂ : CStarMatrix (Fin N) (Fin N) ℂ := ((-Complex.I / 2 : ℂ)) • (Z - star Z)
  have hH₁_sa : IsSelfAdjoint H₁ := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]; congr 1; simp
  have hH₂_sa : IsSelfAdjoint H₂ := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star, ← neg_sub, smul_neg, ← neg_smul]
    congr 1; simp; ring
  have hZ_star_norm : ‖star Z‖ ≤ 1 := by simpa [norm_star] using hZ_norm
  have hH₁_norm : ‖H₁‖ ≤ 1 := by
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith [norm_add_le Z (star Z)]
  have hH₂_norm : ‖H₂‖ ≤ 1 := by
    rw [norm_smul, show ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 by
      rw [norm_div, norm_neg, Complex.norm_I]; norm_num]
    linarith [norm_sub_le Z (star Z)]
  have hstar_tr : Matrix.trace (CStarMatrix.ofMatrix.symm (star Z)) = 0 := by
    rw [CStarMatrix.ofMatrix_symm_star, Matrix.trace_conjTranspose, hZ_tr, star_zero]
  have hH₁_tr : Matrix.trace (CStarMatrix.ofMatrix.symm H₁) = 0 := by
    change Matrix.trace (((1 / 2 : ℂ)) • (CStarMatrix.ofMatrix.symm Z +
      CStarMatrix.ofMatrix.symm (star Z))) = 0
    rw [Matrix.trace_smul, Matrix.trace_add, hZ_tr, hstar_tr, add_zero, smul_zero]
  have hH₂_tr : Matrix.trace (CStarMatrix.ofMatrix.symm H₂) = 0 := by
    change Matrix.trace (((-Complex.I / 2 : ℂ)) • (CStarMatrix.ofMatrix.symm Z -
      CStarMatrix.ofMatrix.symm (star Z))) = 0
    rw [Matrix.trace_smul, Matrix.trace_sub, hZ_tr, hstar_tr, sub_zero, smul_zero]
  obtain ⟨A₁, B₁, hA₁, hB₁, hH₁_comm⟩ :=
    exists_commutator_of_isSelfAdjoint_trace_eq_zero H₁ hH₁_sa hH₁_norm hH₁_tr
  obtain ⟨A₂, B₂, hA₂, hB₂, hH₂_comm⟩ :=
    exists_commutator_of_isSelfAdjoint_trace_eq_zero H₂ hH₂_sa hH₂_norm hH₂_tr
  let U : Fin 2 → CStarMatrix (Fin N) (Fin N) ℂ := ![A₁, Complex.I • A₂]
  let V : Fin 2 → CStarMatrix (Fin N) (Fin N) ℂ := ![B₁, B₂]
  refine ⟨U, V, fun j ↦ ?_, ?_⟩
  · fin_cases j
    · exact ⟨hA₁, hB₁⟩
    · exact ⟨by simpa [U, norm_smul] using hA₂, hB₂⟩
  · rw [Fin.sum_univ_two]
    have hZ_split : Z = H₁ + Complex.I • H₂ := by
      dsimp [H₁, H₂]
      rw [smul_smul, show Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) by
        calc Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
          _ = -(-1) / 2 := by rw [Complex.I_mul_I]
          _ = 1 / 2 := by ring]
      rw [← smul_add, show Z + star Z + (Z - star Z) = (2 : ℂ) • Z by
        rw [two_smul]; abel, smul_smul]; norm_num
    rw [hZ_split, hH₁_comm, hH₂_comm]
    dsimp [U, V]
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub]

end CommutatorDecomposition

/-! ### 2. Continuous-Logic Commutator-Trace Formulas and Matrix Sentences -/

section CommutatorTraceFormulas

private lemma fin_cons_elim0 {α : Type*} (a : α) : Fin.cons a Fin.elim0 = ![a] := by
  ext i; fin_cases i; rfl

private lemma fin_cons_cons_elim0 {α : Type*} (a b : α) :
    Fin.cons a (Fin.cons b Fin.elim0) = ![a, b] := by
  ext i; fin_cases i <;> rfl

private def liftCommTerm {m : ℕ} : CStarTerm 1 → CStarTerm (1 + m)
  | .var _ => .var (CStarFormula.idxFree (k := m) 0)
  | .zero => .zero
  | .one => .one
  | .add t₁ t₂ => .add (liftCommTerm t₁) (liftCommTerm t₂)
  | .neg t => .neg (liftCommTerm t)
  | .mul t₁ t₂ => .mul (liftCommTerm t₁) (liftCommTerm t₂)
  | .star t => .star (liftCommTerm t)
  | .smul c t => .smul c (liftCommTerm t)

private lemma eval_liftCommTerm (A : Type*) [CStarAlgebra A] {m : ℕ}
    (u : Fin m → A) (X : A) (t : CStarTerm 1) :
    (liftCommTerm t).eval A (CStarFormula.prependFin u ![X]) = t.eval A ![X] := by
  induction t with
  | var k =>
    fin_cases k
    dsimp only [liftCommTerm]
    rw [CStarTerm.eval_var]
    exact congr_fun (CStarFormula.prependFin_comp_idxFree u ![X]) 0
  | zero | one => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [liftCommTerm, ih₁, ih₂]
  | neg _ ih | star _ ih | smul _ _ ih => simp [liftCommTerm, ih]

private def commSumTwoTerm : CStarTerm (1 + 4) :=
  let u : Fin 2 → CStarTerm (1 + 4) := fun j ↦
    .var (CStarFormula.idxBound (Fin.castAdd 2 j))
  let v : Fin 2 → CStarTerm (1 + 4) := fun j ↦
    .var (CStarFormula.idxBound (Fin.natAdd 2 j))
  let bracket (j : Fin 2) : CStarTerm (1 + 4) :=
    .add (.mul (u j) (v j)) (.neg (.mul (v j) (u j)))
  .add (bracket 0) (bracket 1)

private lemma eval_commSumTwoTerm (A : Type*) [CStarAlgebra A] (w : Fin 4 → A) (X : A) :
    commSumTwoTerm.eval A (CStarFormula.prependFin w ![X]) =
      ∑ j : Fin 2, (w (Fin.castAdd 2 j) * w (Fin.natAdd 2 j) -
        w (Fin.natAdd 2 j) * w (Fin.castAdd 2 j)) := by
  rw [Fin.sum_univ_two]
  have hcomp : ∀ r : Fin 4,
      CStarFormula.prependFin w ![X] (CStarFormula.idxBound r) = w r := fun r ↦
    congr_fun (CStarFormula.prependFin_comp_idxBound w ![X]) r
  simp only [commSumTwoTerm, CStarTerm.eval_add, CStarTerm.eval_mul, CStarTerm.eval_neg,
    CStarTerm.eval_var, hcomp, sub_eq_add_neg]

/-- Continuous-logic distance from `t(x)` to $4$ times the sum of $2$ unit-ball commutators. -/
@[irreducible]
def commDistFormula (t : CStarTerm 1) : CStarFormula 1 :=
  CStarFormula.sInfMany 4 (.norm (.add (liftCommTerm t) (.neg (.smul 4 commSumTwoTerm))))

private lemma commDistFormula_inner (A : Type*) [CStarAlgebra A] (t : CStarTerm 1)
    (w : Fin 4 → A) (X : A) :
    (CStarFormula.norm (.add (liftCommTerm t) (.neg (.smul 4 commSumTwoTerm)))).eval A
        (CStarFormula.prependFin w ![X]) =
      ‖t.eval A ![X] - (4 : ℂ) • ∑ j : Fin 2,
        (w (Fin.castAdd 2 j) * w (Fin.natAdd 2 j) -
          w (Fin.natAdd 2 j) * w (Fin.castAdd 2 j))‖ := by
  rw [CStarFormula.eval_norm, CStarTerm.eval_add, CStarTerm.eval_neg, CStarTerm.eval_smul,
    eval_liftCommTerm, eval_commSumTwoTerm, sub_eq_add_neg]

/-- `commDistFormula t` always evaluates to a nonnegative real number. -/
lemma commDistFormula_eval_nonneg (A : Type*) [CStarAlgebra A] (t : CStarTerm 1) (X : A) :
    0 ≤ (commDistFormula t).eval A ![X] := by
  rw [commDistFormula]
  exact CStarFormula.le_sInfMany_eval _ fun w _ ↦ by
    rw [CStarFormula.eval_norm]; exact norm_nonneg _

/-- Any strict upper bound `(commDistFormula t).eval A ![X] < ε` yields unit-ball matrices whose
scaled $2$-commutator sum approximates `t.eval A ![X]` within `ε`. -/
lemma exists_commSum_lt_of_commDistFormula_lt (A : Type*) [CStarAlgebra A] (t : CStarTerm 1)
    (X : A) {ε : ℝ} (hε : (commDistFormula t).eval A ![X] < ε) :
    ∃ w : Fin 4 → A, (∀ r, ‖w r‖ ≤ 1) ∧
      ‖t.eval A ![X] - (4 : ℂ) • ∑ j : Fin 2,
        (w (Fin.castAdd 2 j) * w (Fin.natAdd 2 j) -
          w (Fin.natAdd 2 j) * w (Fin.castAdd 2 j))‖ < ε := by
  rw [commDistFormula] at hε
  obtain ⟨w, hw, hlt⟩ := CStarFormula.exists_lt_of_sInfMany_eval_lt _ hε
  rw [commDistFormula_inner] at hlt
  exact ⟨w, hw, hlt⟩

/-- The normalized tracial state $\mathrm{tr}_N(M) = N^{-1}\mathrm{Tr}(M)$ on
`CStarMatrix (Fin N) (Fin N) ℂ`. -/
def matrixNormTrace (N : ℕ) : CStarMatrix (Fin N) (Fin N) ℂ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun M ↦ ((N : ℂ)⁻¹) * Matrix.trace (CStarMatrix.ofMatrix.symm M)
      map_add' := fun M₁ M₂ ↦ by
        change ((N : ℂ)⁻¹) * Matrix.trace (CStarMatrix.ofMatrix.symm M₁ +
          CStarMatrix.ofMatrix.symm M₂) = _
        rw [Matrix.trace_add, mul_add]
      map_smul' := fun c M ↦ by
        change ((N : ℂ)⁻¹) * Matrix.trace (c • CStarMatrix.ofMatrix.symm M) = _
        rw [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]; ring }
    fun M hM ↦ by
      obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) ?_
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      change 0 ≤ ((CStarMatrix.ofMatrix.symm R)ᴴ * CStarMatrix.ofMatrix.symm R) i i
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ star_mul_self_nonneg (R k i)

@[simp]
lemma matrixNormTrace_apply (N : ℕ) (M : CStarMatrix (Fin N) (Fin N) ℂ) :
    matrixNormTrace N M = ((N : ℂ)⁻¹) * Matrix.trace (CStarMatrix.ofMatrix.symm M) := by
  rw [matrixNormTrace]; rfl

/-- `matrixNormTrace N` is a tracial state on `CStarMatrix (Fin N) (Fin N) ℂ`. -/
lemma isTracialState_matrixNormTrace (N : ℕ) [NeZero N] :
    (matrixNormTrace N).IsTracialState := by
  rw [PositiveLinearMap.isTracialState_iff]
  refine ⟨?_, fun X Y ↦ ?_⟩
  · have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [matrixNormTrace_apply]
    change ((N : ℂ)⁻¹) * Matrix.trace (1 : Matrix (Fin N) (Fin N) ℂ) = 1
    rw [Matrix.trace_one, Fintype.card_fin, inv_mul_cancel₀ hN0]
  · rw [matrixNormTrace_apply, matrixNormTrace_apply, CStarMatrix.ofMatrix_symm_mul,
      CStarMatrix.ofMatrix_symm_mul, Matrix.trace_mul_comm]

/-- Squared GNS Hilbert-space norm of `f.toGNS a` expressed as `(f (star a * a)).re`. -/
lemma norm_toGNS_sq {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ) (a : A) :
    ‖f.toGNS a‖ ^ 2 = (f (star a * a)).re := by
  have h : ((‖f.toGNS a‖ ^ 2 : ℝ) : ℂ) = f (star a * a) := by
    rw [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe, Complex.ofReal_pow,
      PositiveLinearMap.preGNS_norm_sq]; rfl
  exact congrArg Complex.re h

/-- Every tracial state is contractive: `‖φ a‖ ≤ ‖a‖`. -/
lemma norm_apply_le_of_isTracialState {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ} (hφ : φ.IsTracialState) (a : A) :
    ‖φ a‖ ≤ ‖a‖ := by
  have hcs : ‖φ a‖ ≤ ‖φ.toGNS a‖ := by
    rw [show φ a = inner ℂ φ.gnsVector (φ.toGNS a) by
      rw [PositiveLinearMap.toGNS_apply, φ.inner_gnsVector_coe]]
    exact (norm_inner_le_norm φ.gnsVector (φ.toGNS a)).trans_eq
      (by rw [φ.norm_gnsVector hφ.map_one, one_mul])
  have hle : star a * a ≤ (‖a‖ ^ 2) • (1 : A) := by
    have h := (star_mul_self_nonneg a).isSelfAdjoint.le_algebraMap_norm_self
    rwa [Algebra.algebraMap_eq_smul_one, CStarRing.norm_star_mul_self, ← sq] at h
  have hpos : (φ (star a * a)).re ≤ ‖a‖ ^ 2 := by
    have hre := (Complex.le_def.mp (OrderHomClass.mono φ hle)).1
    have hsm : φ ((‖a‖ ^ 2) • (1 : A)) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.coe_smul, map_smul, hφ.map_one, smul_eq_mul, mul_one]
    rwa [hsm, Complex.ofReal_re] at hre
  exact le_of_sq_le_sq
    ((pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans ((norm_toGNS_sq φ a).trans_le hpos))
    (norm_nonneg a)

/-- On `CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ`, `commDistFormula t` equals
`‖matrixNormTrace (n + 1) (t.eval ... ![X])‖` whenever `‖X‖ ≤ 1` and `‖t.eval ... ![X]‖ ≤ 2`. -/
lemma commDistFormula_eval_cstarMatrix (n : ℕ) (t : CStarTerm 1)
    (X : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ‖X‖ ≤ 1)
    (ht : ‖t.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X]‖ ≤ 2) :
    (commDistFormula t).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X] =
      ‖matrixNormTrace (n + 1)
        (t.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X])‖ := by
  let Y := t.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X]
  let τn := matrixNormTrace (n + 1)
  have hτ_tr : τn.IsTracialState := isTracialState_matrixNormTrace (n + 1)
  have hc_norm : ‖τn Y‖ ≤ 2 := (norm_apply_le_of_isTracialState hτ_tr Y).trans ht
  rw [commDistFormula]
  refine le_antisymm ?_ ?_
  · have hZ_norm : ‖((1 / 4 : ℂ)) • (Y - (τn Y) • 1)‖ ≤ 1 := by
      rw [norm_smul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
      have hdiff : ‖Y - (τn Y) • 1‖ ≤ 4 :=
        (norm_sub_le _ _).trans (by
          have h1 : ‖(τn Y) • (1 : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ ≤ 2 :=
            (norm_smul_le _ _).trans (by
              have : ‖(1 : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ ≤ 1 := norm_one.le
              nlinarith [norm_nonneg (τn Y)])
          linarith)
      linarith
    have hZ_tr :
        Matrix.trace (CStarMatrix.ofMatrix.symm (((1 / 4 : ℂ)) • (Y - (τn Y) • 1))) = 0 := by
      have htr1 : τn (Y - (τn Y) • 1) = 0 := by
        rw [map_sub, map_smul, hτ_tr.map_one, smul_eq_mul, mul_one, sub_self]
      rw [matrixNormTrace_apply] at htr1
      have htr2 : Matrix.trace (CStarMatrix.ofMatrix.symm (Y - (τn Y) • 1)) = 0 :=
        (mul_eq_zero.mp htr1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
      change Matrix.trace (((1 / 4 : ℂ)) • CStarMatrix.ofMatrix.symm (Y - (τn Y) • 1)) = 0
      rw [Matrix.trace_smul, htr2, smul_zero]
    obtain ⟨U, V, hUV, hZ_eq⟩ := exists_commutator_sum_of_trace_eq_zero _ hZ_norm hZ_tr
    let w : Fin 4 → CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Fin.append U V
    have hw : ∀ r : Fin 4, ‖w r‖ ≤ 1 := fun r ↦
      Fin.addCases (motive := fun r ↦ ‖Fin.append U V r‖ ≤ 1)
        (fun j ↦ by rw [Fin.append_left]; exact (hUV j).1)
        (fun j ↦ by rw [Fin.append_right]; exact (hUV j).2) r
    refine (CStarFormula.sInfMany_eval_le _ (fun j ↦ by fin_cases j; exact hX) hw).trans ?_
    rw [commDistFormula_inner]
    have hsum_eq : ∑ j : Fin 2,
        (w (Fin.castAdd 2 j) * w (Fin.natAdd 2 j) - w (Fin.natAdd 2 j) * w (Fin.castAdd 2 j)) =
        ((1 / 4 : ℂ)) • (Y - (τn Y) • 1) := by
      rw [hZ_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; rw [Fin.append_left, Fin.append_right]
    rw [hsum_eq, smul_smul, show (4 : ℂ) * (1 / 4 : ℂ) = 1 by norm_num, one_smul]
    change ‖Y - (Y - (τn Y) • 1)‖ ≤ ‖τn Y‖
    rw [sub_sub_cancel, norm_smul, norm_one, mul_one]
  · refine CStarFormula.le_sInfMany_eval _ fun w _ ↦ ?_
    rw [commDistFormula_inner]
    set C := ∑ j : Fin 2, (w (Fin.castAdd 2 j) * w (Fin.natAdd 2 j) -
      w (Fin.natAdd 2 j) * w (Fin.castAdd 2 j))
    have htr_C : τn C = 0 := by
      dsimp [C]; rw [map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [map_sub, hτ_tr.map_mul_comm, sub_self]
    have htr_eq : τn (t.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X] - (4 : ℂ) • C) =
        τn Y := by
      rw [map_sub, map_smul, htr_C, smul_zero, sub_zero]
    rw [← htr_eq]
    exact norm_apply_le_of_isTracialState hτ_tr _

private def trReFormula (t : CStarTerm 1) : CStarFormula 1 :=
  CStarFormula.connective (fun x : Fin 2 → ℝ ↦ (x 0 ^ 2 - x 1 ^ 2) / 4) (by fun_prop)
    (fun | 0 => commDistFormula (.add t .one) | 1 => commDistFormula (.add t (.neg .one)))

private def trImFormula (t : CStarTerm 1) : CStarFormula 1 :=
  CStarFormula.connective (fun x : Fin 2 → ℝ ↦ (x 0 ^ 2 - x 1 ^ 2) / 4) (by fun_prop)
    (fun | 0 => commDistFormula (.add t (.smul Complex.I .one))
         | 1 => commDistFormula (.add t (.neg (.smul Complex.I .one))))

private lemma complex_re_eq_norm_sq_diff (z : ℂ) : (‖z + 1‖ ^ 2 - ‖z - 1‖ ^ 2) / 4 = z.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
    Complex.sub_re, Complex.sub_im]; ring

private lemma complex_im_eq_norm_sq_diff (z : ℂ) :
    (‖z + Complex.I‖ ^ 2 - ‖z - Complex.I‖ ^ 2) / 4 = z.im := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.I_re, Complex.add_im, Complex.I_im,
    Complex.sub_re, Complex.sub_im]; ring

private lemma trReFormula_eval_cstarMatrix (n : ℕ) (t : CStarTerm 1)
    (X : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ‖X‖ ≤ 1)
    (ht : ‖t.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X]‖ ≤ 1) :
    (trReFormula t).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X] =
      (matrixNormTrace (n + 1)
        (t.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X])).re := by
  have h1 : ‖(CStarTerm.add t .one).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X]‖ ≤ 2 :=
    (norm_add_le _ 1).trans
      (by linarith [norm_one (α := CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)])
  have h2 :
      ‖(CStarTerm.add t (.neg .one)).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X]‖ ≤ 2 :=
    (norm_add_le _ (-1)).trans (by
      rw [norm_neg]; linarith [norm_one (α := CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)])
  rw [trReFormula, CStarFormula.eval_connective]; dsimp only
  rw [commDistFormula_eval_cstarMatrix n _ X hX h1, commDistFormula_eval_cstarMatrix n _ X hX h2]
  simp only [CStarTerm.eval_add, CStarTerm.eval_neg, CStarTerm.eval_one, map_add,
    (isTracialState_matrixNormTrace (n + 1)).map_one, ← sub_eq_add_neg, map_sub]
  exact complex_re_eq_norm_sq_diff _

private lemma trImFormula_eval_cstarMatrix (n : ℕ) (t : CStarTerm 1)
    (X : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hX : ‖X‖ ≤ 1)
    (ht : ‖t.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X]‖ ≤ 1) :
    (trImFormula t).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X] =
      (matrixNormTrace (n + 1)
        (t.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X])).im := by
  have h1 : ‖(CStarTerm.add t (.smul Complex.I .one)).eval
      (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X]‖ ≤ 2 :=
    (norm_add_le _ _).trans (by
      rw [CStarTerm.eval_smul, CStarTerm.eval_one, norm_smul, Complex.norm_I, one_mul]
      linarith [norm_one (α := CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)])
  have h2 : ‖(CStarTerm.add t (.neg (.smul Complex.I .one))).eval
      (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X]‖ ≤ 2 :=
    (norm_add_le _ _).trans (by
      rw [CStarTerm.eval_neg, CStarTerm.eval_smul, CStarTerm.eval_one, norm_neg, norm_smul,
        Complex.norm_I, one_mul]
      linarith [norm_one (α := CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)])
  rw [trImFormula, CStarFormula.eval_connective]; dsimp only
  rw [commDistFormula_eval_cstarMatrix n _ X hX h1, commDistFormula_eval_cstarMatrix n _ X hX h2]
  simp only [CStarTerm.eval_add, CStarTerm.eval_neg, CStarTerm.eval_smul, CStarTerm.eval_one,
    map_add, map_smul, (isTracialState_matrixNormTrace (n + 1)).map_one,
    smul_eq_mul, mul_one, ← sub_eq_add_neg, map_sub]
  exact complex_im_eq_norm_sq_diff _

private def liftOneTerm {m : ℕ} : CStarTerm m → CStarTerm (m + 1)
  | .var k => .var k.succ
  | .zero => .zero
  | .one => .one
  | .add t₁ t₂ => .add (liftOneTerm t₁) (liftOneTerm t₂)
  | .neg t => .neg (liftOneTerm t)
  | .mul t₁ t₂ => .mul (liftOneTerm t₁) (liftOneTerm t₂)
  | .star t => .star (liftOneTerm t)
  | .smul c t => .smul c (liftOneTerm t)

private def substTerm {n m : ℕ} (σ : Fin n → CStarTerm m) : CStarTerm n → CStarTerm m
  | .var k => σ k
  | .zero => .zero
  | .one => .one
  | .add t₁ t₂ => .add (substTerm σ t₁) (substTerm σ t₂)
  | .neg t => .neg (substTerm σ t)
  | .mul t₁ t₂ => .mul (substTerm σ t₁) (substTerm σ t₂)
  | .star t => .star (substTerm σ t)
  | .smul c t => .smul c (substTerm σ t)

private def substFormula :
    ∀ {n m : ℕ}, (Fin n → CStarTerm m) → CStarFormula n → CStarFormula m
  | _, _, σ, .norm t => .norm (substTerm σ t)
  | _, _, σ, .connective f hf φ => .connective f hf (fun i ↦ substFormula σ (φ i))
  | _, _, σ, .sSup φ => .sSup (substFormula (Fin.cons (.var 0) fun k ↦ liftOneTerm (σ k)) φ)
  | _, _, σ, .sInf φ => .sInf (substFormula (Fin.cons (.var 0) fun k ↦ liftOneTerm (σ k)) φ)

private lemma eval_substFormula (A : Type*) [CStarAlgebra A] :
    ∀ {n m : ℕ} (σ : Fin n → CStarTerm m) (ρ : Fin m → A) (φ : CStarFormula n),
      (substFormula σ φ).eval A ρ = φ.eval A (fun k ↦ (σ k).eval A ρ) := by
  have hlo : ∀ {m : ℕ} (a : A) (ρ : Fin m → A) (t : CStarTerm m),
      (liftOneTerm t).eval A (Fin.cons a ρ) = t.eval A ρ := fun a ρ t ↦ by
    induction t with
    | var k => simp [liftOneTerm]
    | zero | one => rfl
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [liftOneTerm, ih₁, ih₂]
    | neg _ ih | star _ ih | smul _ _ ih => simp [liftOneTerm, ih]
  have hts : ∀ {n m : ℕ} (σ : Fin n → CStarTerm m) (ρ : Fin m → A) (t : CStarTerm n),
      (substTerm σ t).eval A ρ = t.eval A (fun k ↦ (σ k).eval A ρ) := fun σ ρ t ↦ by
    induction t with
    | var k => simp [substTerm]
    | zero | one => rfl
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [substTerm, ih₁, ih₂]
    | neg _ ih | star _ ih | smul _ _ ih => simp [substTerm, ih]
  intro n m σ ρ φ; induction φ generalizing m with
  | norm t => simp [substFormula, hts]
  | connective _ _ φ ih => simp [substFormula, ih]
  | sSup φ ih =>
    rw [substFormula, CStarFormula.eval_sSup, CStarFormula.eval_sSup]; congr 1; ext r
    simp only [Set.mem_image]; constructor <;> rintro ⟨a, ha, rfl⟩ <;> refine ⟨a, ha, ?_⟩ <;>
      · rw [ih]; congr 1; ext k; exact Fin.cases rfl (fun j ↦ by simp [hlo]) k
  | sInf φ ih =>
    rw [substFormula, CStarFormula.eval_sInf, CStarFormula.eval_sInf]; congr 1; ext r
    simp only [Set.mem_image]; constructor <;> rintro ⟨a, ha, rfl⟩ <;> refine ⟨a, ha, ?_⟩ <;>
      · rw [ih]; congr 1; ext k; exact Fin.cases rfl (fun j ↦ by simp [hlo]) k

/-- Continuous-logic formula extracting the real part of the commutator-trace functional on a
term `s : CStarTerm m`. -/
@[irreducible]
def trReOf {m : ℕ} (s : CStarTerm m) : CStarFormula m :=
  substFormula ![s] (trReFormula (.var 0))

/-- Continuous-logic formula extracting the imaginary part of the commutator-trace functional on
a term `s : CStarTerm m`. -/
@[irreducible]
def trImOf {m : ℕ} (s : CStarTerm m) : CStarFormula m :=
  substFormula ![s] (trImFormula (.var 0))

/-- Substitution law for `trReOf s` into the single-variable formula `trReOf (.var 0)`. -/
lemma trReOf_eval_subst (A : Type*) [CStarAlgebra A] {m : ℕ} (s : CStarTerm m) (ρ : Fin m → A) :
    (trReOf s).eval A ρ = (trReOf (.var 0)).eval A ![s.eval A ρ] := by
  rw [trReOf, trReOf, eval_substFormula, eval_substFormula]
  congr 1; ext k; fin_cases k; rfl

/-- Substitution law for `trImOf s` into the single-variable formula `trImOf (.var 0)`. -/
lemma trImOf_eval_subst (A : Type*) [CStarAlgebra A] {m : ℕ} (s : CStarTerm m) (ρ : Fin m → A) :
    (trImOf s).eval A ρ = (trImOf (.var 0)).eval A ![s.eval A ρ] := by
  rw [trImOf, trImOf, eval_substFormula, eval_substFormula]
  congr 1; ext k; fin_cases k; rfl

/-- Evaluation of `trReOf s` on `CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ` equals the real part
of `matrixNormTrace (n + 1)` whenever `‖s.eval ... ρ‖ ≤ 1`. -/
lemma trReOf_eval_cstarMatrix (n : ℕ) {m : ℕ} (s : CStarTerm m)
    (ρ : Fin m → CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hs : ‖s.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ρ‖ ≤ 1) :
    (trReOf s).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ρ =
      (matrixNormTrace (n + 1) (s.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ρ)).re := by
  rw [trReOf, eval_substFormula, show (fun k : Fin 1 ↦
      (![s] k).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ρ) =
    ![s.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ρ] by ext k; fin_cases k; rfl]
  exact trReFormula_eval_cstarMatrix n (.var 0) _ hs hs

/-- Evaluation of `trImOf s` on `CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ` equals the
imaginary part of `matrixNormTrace (n + 1)` whenever `‖s.eval ... ρ‖ ≤ 1`. -/
lemma trImOf_eval_cstarMatrix (n : ℕ) {m : ℕ} (s : CStarTerm m)
    (ρ : Fin m → CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hs : ‖s.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ρ‖ ≤ 1) :
    (trImOf s).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ρ =
      (matrixNormTrace (n + 1) (s.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ρ)).im := by
  rw [trImOf, eval_substFormula, show (fun k : Fin 1 ↦
      (![s] k).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ρ) =
    ![s.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ρ] by ext k; fin_cases k; rfl]
  exact trImFormula_eval_cstarMatrix n (.var 0) _ hs hs

/-- A continuous sentence evaluating to `0` on `M_{n+1}(ℂ)` eventually along `ω` evaluates to
`0` on `MatrixUltraproduct ω`. -/
lemma cstarSentence_eval_zero_of_eventually {ω : Ultrafilter ℕ} {σ : CStarSentence}
    (h : ∀ᶠ n : ℕ in (ω : Filter ℕ),
      σ.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0) :
    σ.eval (MatrixUltraproduct ω) = 0 := by
  rw [σ.eval_cstarUltraproduct ω (fun n : ℕ ↦ CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)]
  exact ((tendsto_const_nhds (x := (0 : ℝ)) (f := (ω : Filter ℕ))).congr'
    (h.mono fun _ hn ↦ hn.symm)).limUnder_eq

/-- A continuous sentence vanishing on `M_{n+1}(ℂ)` for all `n : ℕ` vanishes on any unital
$C^*$-algebra elementarily equivalent to `MatrixUltraproduct ω`. -/
lemma cstarSentence_eval_eq_zero_of_forall_cstarMatrix {ω : Ultrafilter ℕ}
    {B₀ : Type*} [CStarAlgebra B₀]
    (hAB : ElementarilyEquivalent (MatrixUltraproduct ω) B₀) (σ : CStarSentence)
    (h : ∀ n : ℕ, σ.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0) :
    CStarFormula.eval B₀ Fin.elim0 σ = 0 := by
  rw [← CStarSentence.eval_def, ← elementarilyEquivalent_iff.mp hAB σ]
  exact cstarSentence_eval_zero_of_eventually (Eventually.of_forall h)

/-- If `φ.eval A (Fin.cons a ρ) = 0` for all `‖a‖ ≤ 1`, then `(CStarFormula.sSup φ).eval A ρ =
0`. -/
lemma eval_sSup_eq_zero_of_nonneg {A : Type*} [CStarAlgebra A] {n : ℕ}
    (φ : CStarFormula (n + 1)) {ρ : Fin n → A} (hρ : ∀ i, ‖ρ i‖ ≤ 1)
    (h0 : ∀ a : A, ‖a‖ ≤ 1 → φ.eval A (Fin.cons a ρ) = 0) :
    (CStarFormula.sSup φ).eval A ρ = 0 := by
  rw [CStarFormula.eval_sSup]
  refine le_antisymm ?_ ?_
  · refine csSup_le (CStarFormula.image_unitBall_nonempty A _) ?_
    rintro _ ⟨a, ha, rfl⟩; exact (h0 a ha).le
  · obtain ⟨a, ha⟩ := CStarFormula.unitBall_nonempty A
    exact (h0 a ha).symm.trans_le
      (le_csSup (φ.bddAbove_image_unitBall A hρ) (Set.mem_image_of_mem _ ha))

/-- Evaluating a nonnegative formula inside `sSup` at a unit-ball element when the supremum is
`0`. -/
lemma eval_apply_eq_zero_of_sSup_eq_zero {A : Type*} [CStarAlgebra A] {n : ℕ}
    (φ : CStarFormula (n + 1)) {ρ : Fin n → A} (hρ : ∀ i, ‖ρ i‖ ≤ 1)
    (hsup : (CStarFormula.sSup φ).eval A ρ = 0)
    (hnn : ∀ a : A, ‖a‖ ≤ 1 → 0 ≤ φ.eval A (Fin.cons a ρ))
    {a : A} (ha : ‖a‖ ≤ 1) : φ.eval A (Fin.cons a ρ) = 0 := by
  rw [CStarFormula.eval_sSup] at hsup
  refine le_antisymm ?_ (hnn a ha)
  rw [← hsup]; exact le_csSup (φ.bddAbove_image_unitBall A hρ) (Set.mem_image_of_mem _ ha)

/-- Evaluating a nonnegative 2-variable formula inside `.sSup (.sSup φ)` when the supremum is
`0`. -/
lemma eval_apply_eq_zero_of_sSup₂_eq_zero {A : Type*} [CStarAlgebra A]
    (φ : CStarFormula 2) (hsup : CStarFormula.eval A Fin.elim0 (.sSup (.sSup φ)) = 0)
    (hnn : ∀ a b : A, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → 0 ≤ φ.eval A ![a, b])
    {a b : A} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : φ.eval A ![a, b] = 0 := by
  have h1 := eval_apply_eq_zero_of_sSup_eq_zero (CStarFormula.sSup φ) (fun i ↦ i.elim0) hsup
    (fun y hy ↦ by
      rw [CStarFormula.eval_sSup]
      have hbdd := φ.bddAbove_image_unitBall A (ρ := Fin.cons y Fin.elim0)
        (fun i ↦ by fin_cases i; exact hy)
      have hmem := Set.mem_image_of_mem (fun x : A ↦ φ.eval A (Fin.cons x (Fin.cons y Fin.elim0)))
        (show (0 : A) ∈ {x : A | ‖x‖ ≤ 1} by simp)
      refine (?_ : 0 ≤ φ.eval A (Fin.cons 0 (Fin.cons y Fin.elim0))).trans (le_csSup hbdd hmem)
      rw [fin_cons_cons_elim0]; exact hnn 0 y (by simp) hy) hb
  have h2 := eval_apply_eq_zero_of_sSup_eq_zero φ (fun i ↦ by fin_cases i; exact hb) h1
    (fun x hx ↦ by rw [fin_cons_cons_elim0]; exact hnn x b hx hb) ha
  rwa [fin_cons_cons_elim0] at h2

/-- Continuous sentence encoding `ℂ`-homogeneity `τ(c • x) = c * τ(x)` on the unit ball for
`‖c‖ ≤ 1`. -/
def scaleSentence (c : ℂ) : CStarSentence :=
  CStarFormula.sSup (CStarFormula.connective
    (fun x : Fin 4 → ℝ ↦
      |x 0 - (c.re * x 2 - c.im * x 3)| + |x 1 - (c.re * x 3 + c.im * x 2)|)
    (by fun_prop)
    (fun | 0 => trReOf (.smul c (.var 0)) | 1 => trImOf (.smul c (.var 0))
         | 2 => trReOf (.var 0) | 3 => trImOf (.var 0)))

/-- Continuous sentence encoding midpoint additivity `τ((1/2) • (x + y)) = (1/2) * (τ x + τ y)`
on the unit ball. -/
def addSentence : CStarSentence :=
  CStarFormula.sSup (CStarFormula.sSup (CStarFormula.connective
    (fun x : Fin 6 → ℝ ↦
      |x 0 - (1 / 2) * (x 2 + x 4)| + |x 1 - (1 / 2) * (x 3 + x 5)|)
    (by fun_prop)
    (fun | 0 => trReOf (.smul (1 / 2) (.add (.var 0) (.var 1)))
         | 1 => trImOf (.smul (1 / 2) (.add (.var 0) (.var 1)))
         | 2 => trReOf (.var 0) | 3 => trImOf (.var 0)
         | 4 => trReOf (.var 1) | 5 => trImOf (.var 1))))

/-- Continuous sentence encoding normalization `τ(1) = 1`. -/
def oneSentence : CStarSentence :=
  CStarFormula.connective (fun x : Fin 2 → ℝ ↦ |x 0 - 1| + |x 1|) (by fun_prop)
    (fun | 0 => trReOf .one | 1 => trImOf .one)

/-- Continuous sentence encoding positivity `0 ≤ τ(star x * x)` on the unit ball. -/
def posSentence : CStarSentence :=
  CStarFormula.sSup (CStarFormula.connective
    (fun x : Fin 2 → ℝ ↦ max 0 (-x 0) + |x 1|) (by fun_prop)
    (fun | 0 => trReOf (.mul (.star (.var 0)) (.var 0))
         | 1 => trImOf (.mul (.star (.var 0)) (.var 0))))

/-- Continuous sentence encoding traciality `τ(x * y) = τ(y * x)` on the unit ball. -/
def tracialSentence : CStarSentence :=
  CStarFormula.sSup (CStarFormula.sSup (CStarFormula.connective
    (fun x : Fin 4 → ℝ ↦ |x 0 - x 2| + |x 1 - x 3|) (by fun_prop)
    (fun | 0 => trReOf (.mul (.var 0) (.var 1)) | 1 => trImOf (.mul (.var 0) (.var 1))
         | 2 => trReOf (.mul (.var 1) (.var 0)) | 3 => trImOf (.mul (.var 1) (.var 0)))))

/-- Continuous sentence forcing `x - c • 1` to lie within commutator-sum distance
`|Re τ(x) - Re c| + |Im τ(x) - Im c|` on the unit ball. -/
def commExactSentence (c : ℂ) : CStarSentence :=
  CStarFormula.sSup (CStarFormula.connective
    (fun x : Fin 3 → ℝ ↦ max 0 (x 0 - (|x 1 - c.re| + |x 2 - c.im|))) (by fun_prop)
    (fun | 0 => commDistFormula (.add (.var 0) (.neg (.smul c .one)))
         | 1 => trReOf (.var 0) | 2 => trImOf (.var 0)))

private def orthoDiagFormula (k : ℕ) (lb : ℝ) : CStarFormula (0 + k) :=
  CStarFormula.connective
    (fun x : Fin k → ℝ ↦ ∑ i : Fin k, max 0 (lb - x i))
    (by fun_prop)
    (fun i ↦ trReOf (.mul (.star (.var (Fin.cast (Nat.zero_add k).symm i)))
      (.var (Fin.cast (Nat.zero_add k).symm i))))

private def orthoOffDiagFormula (k : ℕ) (w : ℝ) : CStarFormula (0 + k) :=
  CStarFormula.connective
    (fun x : Fin (k * k) → ℝ ↦ ∑ q : Fin (k * k), w * x q)
    (by fun_prop)
    (fun q ↦
      if h : 0 < k then
        let i : Fin k := ⟨q.1 / k, Nat.div_lt_of_lt_mul q.2⟩
        let j : Fin k := ⟨q.1 % k, Nat.mod_lt _ h⟩
        if i = j then .norm .zero else .norm (.mul (.star (.var (Fin.cast (Nat.zero_add k).symm i)))
          (.var (Fin.cast (Nat.zero_add k).symm j)))
      else .norm .zero)

/-- Continuous sentence witnessing `k` unit-ball elements whose trace masses `trReOf (xᵢ^* xᵢ)`
are at least `lb` and whose off-diagonal inner products `‖xᵢ^* xⱼ‖` (`i ≠ j`) are weighted by
`w`. -/
def orthoProjSentence (k : ℕ) (lb w : ℝ) : CStarSentence :=
  CStarFormula.sInfMany k (CStarFormula.connective (fun x : Fin 2 → ℝ ↦ x 0 + x 1) (by fun_prop)
    (fun | 0 => orthoDiagFormula k lb | 1 => orthoOffDiagFormula k w))

private lemma norm_smul_le_one {A : Type*} [CStarAlgebra A] {c : ℂ} {x : A}
    (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1) : ‖c • x‖ ≤ 1 := by
  rw [norm_smul]
  exact (mul_le_mul hc hx (norm_nonneg x) zero_le_one).trans_eq (one_mul 1)

private lemma norm_half_add_le_one {A : Type*} [CStarAlgebra A] {x y : A}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖((1 / 2 : ℂ)) • (x + y)‖ ≤ 1 := by
  rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hxy : ‖x + y‖ ≤ 2 := (norm_add_le x y).trans (by linarith)
  linarith

/-- `scaleSentence c` evaluates to `0` on `M_{n+1}(ℂ)` whenever `‖c‖ ≤ 1`. -/
lemma scaleSentence_eval_cstarMatrix (n : ℕ) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    (scaleSentence c).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 := by
  rw [CStarSentence.eval_def, scaleSentence]
  refine eval_sSup_eq_zero_of_nonneg _ (fun i ↦ i.elim0) fun X hX ↦ ?_
  rw [fin_cons_elim0, CStarFormula.eval_connective]; dsimp only
  have hcx : ‖(CStarTerm.smul c (.var 0)).eval
      (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X]‖ ≤ 1 := norm_smul_le_one hc hX
  have e0 := trReOf_eval_cstarMatrix n (.smul c (.var 0)) ![X] hcx
  have e1 := trImOf_eval_cstarMatrix n (.smul c (.var 0)) ![X] hcx
  have e2 := trReOf_eval_cstarMatrix n (.var 0) ![X] hX
  have e3 := trImOf_eval_cstarMatrix n (.var 0) ![X] hX
  rw [e0, e1, e2, e3]
  simp only [CStarTerm.eval_smul, CStarTerm.eval_var, Matrix.cons_val_zero, map_smul,
    smul_eq_mul, Complex.mul_re, Complex.mul_im, sub_self, abs_zero, add_zero]

/-- Extracting complex scaling from `(scaleSentence c).eval B₀ = 0`. -/
lemma eval_scaleSentence_apply {B₀ : Type*} [CStarAlgebra B₀] (c : ℂ)
    (h : CStarFormula.eval B₀ Fin.elim0 (scaleSentence c) = 0) {x : B₀} (hx : ‖x‖ ≤ 1) :
    (trReOf (.var 0)).eval B₀ ![c • x] =
        c.re * (trReOf (.var 0)).eval B₀ ![x] - c.im * (trImOf (.var 0)).eval B₀ ![x] ∧
      (trImOf (.var 0)).eval B₀ ![c • x] =
        c.re * (trImOf (.var 0)).eval B₀ ![x] + c.im * (trReOf (.var 0)).eval B₀ ![x] := by
  rw [scaleSentence] at h
  have h0 := eval_apply_eq_zero_of_sSup_eq_zero _ (fun i ↦ i.elim0) h
    (fun a _ ↦ by
      rw [CStarFormula.eval_connective]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)) hx
  rw [fin_cons_elim0, CStarFormula.eval_connective] at h0; dsimp only at h0
  rw [trReOf_eval_subst B₀ (.smul c (.var 0)), trImOf_eval_subst B₀ (.smul c (.var 0)),
    trReOf_eval_subst B₀ (.var 0), trImOf_eval_subst B₀ (.var 0)] at h0
  simp only [CStarTerm.eval_smul, CStarTerm.eval_var, Matrix.cons_val_zero] at h0
  rwa [add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),
    abs_eq_zero, abs_eq_zero, sub_eq_zero, sub_eq_zero] at h0

/-- `addSentence` evaluates to `0` on `M_{n+1}(ℂ)`. -/
lemma addSentence_eval_cstarMatrix (n : ℕ) :
    addSentence.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 := by
  rw [CStarSentence.eval_def, addSentence]
  refine eval_sSup_eq_zero_of_nonneg _ (fun i ↦ i.elim0) fun Y hY ↦ ?_
  refine eval_sSup_eq_zero_of_nonneg _ (fun i ↦ by fin_cases i; exact hY) fun X hX ↦ ?_
  rw [fin_cons_cons_elim0, CStarFormula.eval_connective]; dsimp only
  have hxy : ‖(CStarTerm.smul (1 / 2) (.add (.var 0) (.var 1))).eval
      (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X, Y]‖ ≤ 1 :=
    norm_half_add_le_one hX hY
  have e0 := trReOf_eval_cstarMatrix n (.smul (1 / 2) (.add (.var 0) (.var 1))) ![X, Y] hxy
  have e1 := trImOf_eval_cstarMatrix n (.smul (1 / 2) (.add (.var 0) (.var 1))) ![X, Y] hxy
  have e2 := trReOf_eval_cstarMatrix n (.var 0) ![X, Y] hX
  have e3 := trImOf_eval_cstarMatrix n (.var 0) ![X, Y] hX
  have e4 := trReOf_eval_cstarMatrix n (.var 1) ![X, Y] hY
  have e5 := trImOf_eval_cstarMatrix n (.var 1) ![X, Y] hY
  rw [e0, e1, e2, e3, e4, e5]
  simp only [CStarTerm.eval_smul, CStarTerm.eval_add, CStarTerm.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_smul, map_add, smul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  norm_num

/-- Extracting midpoint additivity from `addSentence.eval B₀ = 0`. -/
lemma eval_addSentence_apply {B₀ : Type*} [CStarAlgebra B₀]
    (h : CStarFormula.eval B₀ Fin.elim0 addSentence = 0) {x y : B₀}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (trReOf (.var 0)).eval B₀ ![((1 / 2 : ℂ)) • (x + y)] =
        (1 / 2 : ℝ) * ((trReOf (.var 0)).eval B₀ ![x] + (trReOf (.var 0)).eval B₀ ![y]) ∧
      (trImOf (.var 0)).eval B₀ ![((1 / 2 : ℂ)) • (x + y)] =
        (1 / 2 : ℝ) * ((trImOf (.var 0)).eval B₀ ![x] + (trImOf (.var 0)).eval B₀ ![y]) := by
  rw [addSentence] at h
  have h0 := eval_apply_eq_zero_of_sSup₂_eq_zero _ h
    (fun a b _ _ ↦ by
      rw [CStarFormula.eval_connective]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)) hx hy
  rw [CStarFormula.eval_connective] at h0; dsimp only at h0
  rw [trReOf_eval_subst B₀ (.smul (1 / 2) (.add (.var 0) (.var 1))) ![x, y],
    trImOf_eval_subst B₀ (.smul (1 / 2) (.add (.var 0) (.var 1))) ![x, y],
    trReOf_eval_subst B₀ (.var 0) ![x, y], trImOf_eval_subst B₀ (.var 0) ![x, y],
    trReOf_eval_subst B₀ (.var 1) ![x, y], trImOf_eval_subst B₀ (.var 1) ![x, y]] at h0
  simp only [CStarTerm.eval_smul, CStarTerm.eval_add, CStarTerm.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  rwa [add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),
    abs_eq_zero, abs_eq_zero, sub_eq_zero, sub_eq_zero] at h0

/-- `oneSentence` evaluates to `0` on `M_{n+1}(ℂ)`. -/
lemma oneSentence_eval_cstarMatrix (n : ℕ) :
    oneSentence.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 := by
  have h1 : ‖(CStarTerm.one : CStarTerm 0).eval
      (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) Fin.elim0‖ ≤ 1 := norm_one.le
  rw [CStarSentence.eval_def, oneSentence, CStarFormula.eval_connective]; dsimp only
  rw [trReOf_eval_cstarMatrix n .one Fin.elim0 h1, trImOf_eval_cstarMatrix n .one Fin.elim0 h1]
  simp [(isTracialState_matrixNormTrace (n + 1)).map_one]

/-- Extracting normalization at `1` from `oneSentence.eval B₀ = 0`. -/
lemma eval_oneSentence_apply {B₀ : Type*} [CStarAlgebra B₀]
    (h : CStarFormula.eval B₀ Fin.elim0 oneSentence = 0) :
    (trReOf (.var 0)).eval B₀ ![1] = 1 ∧ (trImOf (.var 0)).eval B₀ ![1] = 0 := by
  rw [oneSentence, CStarFormula.eval_connective] at h; dsimp only at h
  rw [trReOf_eval_subst B₀ .one, trImOf_eval_subst B₀ .one, CStarTerm.eval_one] at h
  rwa [add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),
    abs_eq_zero, abs_eq_zero, sub_eq_zero] at h

/-- `posSentence` evaluates to `0` on `M_{n+1}(ℂ)`. -/
lemma posSentence_eval_cstarMatrix (n : ℕ) :
    posSentence.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 := by
  rw [CStarSentence.eval_def, posSentence]
  refine eval_sSup_eq_zero_of_nonneg _ (fun i ↦ i.elim0) fun X hX ↦ ?_
  rw [fin_cons_elim0, CStarFormula.eval_connective]; dsimp only
  have hxx : ‖(CStarTerm.mul (.star (.var 0)) (.var 0)).eval
      (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X]‖ ≤ 1 :=
    norm_mul_le_one (by simpa [norm_star] using hX) hX
  rw [trReOf_eval_cstarMatrix n _ ![X] hxx, trImOf_eval_cstarMatrix n _ ![X] hxx]
  simp only [CStarTerm.eval_mul, CStarTerm.eval_star, CStarTerm.eval_var, Matrix.cons_val_zero]
  obtain ⟨hre, him⟩ := Complex.le_def.mp
    ((matrixNormTrace (n + 1)).map_nonneg (star_mul_self_nonneg X))
  simp only [Complex.zero_re, Complex.zero_im] at hre him
  rw [max_eq_left (by linarith), ← him, abs_zero, add_zero]

/-- Extracting positivity on `star x * x` from `posSentence.eval B₀ = 0`. -/
lemma eval_posSentence_apply {B₀ : Type*} [CStarAlgebra B₀]
    (h : CStarFormula.eval B₀ Fin.elim0 posSentence = 0) {x : B₀} (hx : ‖x‖ ≤ 1) :
    0 ≤ (trReOf (.var 0)).eval B₀ ![star x * x] ∧
      (trImOf (.var 0)).eval B₀ ![star x * x] = 0 := by
  rw [posSentence] at h
  have h0 := eval_apply_eq_zero_of_sSup_eq_zero _ (fun i ↦ i.elim0) h
    (fun a _ ↦ by
      rw [CStarFormula.eval_connective]; exact add_nonneg (le_max_left _ _) (abs_nonneg _)) hx
  rw [fin_cons_elim0, CStarFormula.eval_connective] at h0; dsimp only at h0
  rw [trReOf_eval_subst B₀ (.mul (.star (.var 0)) (.var 0)),
    trImOf_eval_subst B₀ (.mul (.star (.var 0)) (.var 0))] at h0
  simp only [CStarTerm.eval_mul, CStarTerm.eval_star, CStarTerm.eval_var,
    Matrix.cons_val_zero] at h0
  rw [add_eq_zero_iff_of_nonneg (le_max_left _ _) (abs_nonneg _), max_eq_left_iff,
    neg_nonpos, abs_eq_zero] at h0
  exact h0

/-- `tracialSentence` evaluates to `0` on `M_{n+1}(ℂ)`. -/
lemma tracialSentence_eval_cstarMatrix (n : ℕ) :
    tracialSentence.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 := by
  rw [CStarSentence.eval_def, tracialSentence]
  refine eval_sSup_eq_zero_of_nonneg _ (fun i ↦ i.elim0) fun Y hY ↦ ?_
  refine eval_sSup_eq_zero_of_nonneg _ (fun i ↦ by fin_cases i; exact hY) fun X hX ↦ ?_
  rw [fin_cons_cons_elim0, CStarFormula.eval_connective]; dsimp only
  have hxy : ‖(CStarTerm.mul (.var 0) (.var 1)).eval
      (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X, Y]‖ ≤ 1 := norm_mul_le_one hX hY
  have hyx : ‖(CStarTerm.mul (.var 1) (.var 0)).eval
      (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X, Y]‖ ≤ 1 := norm_mul_le_one hY hX
  have e0 := trReOf_eval_cstarMatrix n (.mul (.var 0) (.var 1)) ![X, Y] hxy
  have e1 := trImOf_eval_cstarMatrix n (.mul (.var 0) (.var 1)) ![X, Y] hxy
  have e2 := trReOf_eval_cstarMatrix n (.mul (.var 1) (.var 0)) ![X, Y] hyx
  have e3 := trImOf_eval_cstarMatrix n (.mul (.var 1) (.var 0)) ![X, Y] hyx
  rw [e0, e1, e2, e3]
  simp only [CStarTerm.eval_mul, CStarTerm.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    (isTracialState_matrixNormTrace (n + 1)).map_mul_comm X Y, sub_self, abs_zero, add_zero]

/-- Extracting traciality on unit-ball elements from `tracialSentence.eval B₀ = 0`. -/
lemma eval_tracialSentence_apply {B₀ : Type*} [CStarAlgebra B₀]
    (h : CStarFormula.eval B₀ Fin.elim0 tracialSentence = 0) {x y : B₀}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (trReOf (.var 0)).eval B₀ ![x * y] = (trReOf (.var 0)).eval B₀ ![y * x] ∧
      (trImOf (.var 0)).eval B₀ ![x * y] = (trImOf (.var 0)).eval B₀ ![y * x] := by
  rw [tracialSentence] at h
  have h0 := eval_apply_eq_zero_of_sSup₂_eq_zero _ h
    (fun a b _ _ ↦ by
      rw [CStarFormula.eval_connective]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)) hx hy
  rw [CStarFormula.eval_connective] at h0; dsimp only at h0
  rw [trReOf_eval_subst B₀ (.mul (.var 0) (.var 1)),
    trImOf_eval_subst B₀ (.mul (.var 0) (.var 1)),
    trReOf_eval_subst B₀ (.mul (.var 1) (.var 0)),
    trImOf_eval_subst B₀ (.mul (.var 1) (.var 0))] at h0
  simp only [CStarTerm.eval_mul, CStarTerm.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0
  rwa [add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),
    abs_eq_zero, abs_eq_zero, sub_eq_zero, sub_eq_zero] at h0

/-- `commExactSentence c` evaluates to `0` on `M_{n+1}(ℂ)` whenever `‖c‖ ≤ 1`. -/
lemma commExactSentence_eval_cstarMatrix (n : ℕ) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    (commExactSentence c).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 := by
  rw [CStarSentence.eval_def, commExactSentence]
  refine eval_sSup_eq_zero_of_nonneg _ (fun i ↦ i.elim0) fun X hX ↦ ?_
  rw [fin_cons_elim0, CStarFormula.eval_connective]; dsimp only
  have hsub : ‖(CStarTerm.add (.var 0) (.neg (.smul c .one))).eval
      (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ![X]‖ ≤ 2 := by
    simp only [CStarTerm.eval_add, CStarTerm.eval_var, Matrix.cons_val_zero, CStarTerm.eval_neg,
      CStarTerm.eval_smul, CStarTerm.eval_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, norm_one, mul_one]; linarith
  have e0 := commDistFormula_eval_cstarMatrix n (.add (.var 0) (.neg (.smul c .one))) X hX hsub
  have e1 := trReOf_eval_cstarMatrix n (.var 0) ![X] hX
  have e2 := trImOf_eval_cstarMatrix n (.var 0) ![X] hX
  rw [e0, e1, e2]
  simp only [CStarTerm.eval_add, CStarTerm.eval_var, Matrix.cons_val_zero, CStarTerm.eval_neg,
    CStarTerm.eval_smul, CStarTerm.eval_one, map_add, map_neg, map_smul,
    (isTracialState_matrixNormTrace (n + 1)).map_one, smul_eq_mul, mul_one]
  set z : ℂ := matrixNormTrace (n + 1) X + -c
  have hre : (matrixNormTrace (n + 1) X).re - c.re = z.re := by simp [z, sub_eq_add_neg]
  have him : (matrixNormTrace (n + 1) X).im - c.im = z.im := by simp [z, sub_eq_add_neg]
  rw [hre, him, max_eq_left_iff, sub_nonpos]
  exact Complex.norm_le_abs_re_add_abs_im z

/-- Extracting commutator-distance upper bound from `(commExactSentence c).eval B₀ = 0`. -/
lemma eval_commExactSentence_apply {B₀ : Type*} [CStarAlgebra B₀] (c : ℂ)
    (h : CStarFormula.eval B₀ Fin.elim0 (commExactSentence c) = 0) {z : B₀} (hz : ‖z‖ ≤ 1) :
    (commDistFormula (.add (.var 0) (.neg (.smul c .one)))).eval B₀ ![z] ≤
      |(trReOf (.var 0)).eval B₀ ![z] - c.re| +
        |(trImOf (.var 0)).eval B₀ ![z] - c.im| := by
  rw [commExactSentence] at h
  have h0 := eval_apply_eq_zero_of_sSup_eq_zero _ (fun i ↦ i.elim0) h
    (fun a _ ↦ by
      rw [CStarFormula.eval_connective]; exact le_max_left 0 _) hz
  rw [fin_cons_elim0, CStarFormula.eval_connective] at h0; dsimp only at h0
  have hmax := le_max_right 0 ((commDistFormula (.add (.var 0) (.neg (.smul c .one)))).eval
    B₀ ![z] - (|(trReOf (.var 0)).eval B₀ ![z] - c.re| +
      |(trImOf (.var 0)).eval B₀ ![z] - c.im|))
  linarith

private lemma eval_orthoOffDiag_nonneg (A : Type*) [CStarAlgebra A] (k : ℕ) (u : Fin (0 + k) → A)
    (q : Fin (k * k)) :
    0 ≤ (if h : 0 < k then
        let i : Fin k := ⟨q.1 / k, Nat.div_lt_of_lt_mul q.2⟩
        let j : Fin k := ⟨q.1 % k, Nat.mod_lt _ h⟩
        if i = j then CStarFormula.norm .zero
        else .norm (.mul (.star (.var (Fin.cast (Nat.zero_add k).symm i)))
          (.var (Fin.cast (Nat.zero_add k).symm j)))
      else .norm .zero).eval A u := by
  by_cases hk : 0 < k <;> simp only [hk, ↓reduceDIte]
  · split_ifs <;> simp [CStarFormula.eval_norm]
  · simp [CStarFormula.eval_norm]

private lemma orthoDiagFormula_eval_nonneg (A : Type*) [CStarAlgebra A] (k : ℕ) (lb : ℝ)
    (u : Fin (0 + k) → A) : 0 ≤ (orthoDiagFormula k lb).eval A u := by
  rw [orthoDiagFormula, CStarFormula.eval_connective]
  exact Finset.sum_nonneg fun _ _ ↦ le_max_left _ _

private lemma orthoOffDiagFormula_eval_nonneg (A : Type*) [CStarAlgebra A] (k : ℕ) {w : ℝ}
    (hw : 0 ≤ w) (u : Fin (0 + k) → A) : 0 ≤ (orthoOffDiagFormula k w).eval A u := by
  rw [orthoOffDiagFormula, CStarFormula.eval_connective]
  exact Finset.sum_nonneg fun q _ ↦
    mul_nonneg hw (eval_orthoOffDiag_nonneg A k u q)

/-- On `M_{n+1}(ℂ)`, `orthoProjSentence k lb w` evaluates to `0` whenever `0 ≤ w`, `1 ≤ k`,
`k ≤ n + 1`, and `lb ≤ ((n + 1) / k : ℕ) / (n + 1)`. -/
lemma orthoProjSentence_eval_cstarMatrix (n k : ℕ) {lb w : ℝ} (hw : 0 ≤ w)
    (hk : 1 ≤ k) (hn : k ≤ n + 1)
    (hlb : lb ≤ (((n + 1) / k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) :
    (orthoProjSentence k lb w).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 := by
  let m : ℕ := (n + 1) / k
  have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hn)
  let e : Fin k → CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i ↦ CStarMatrix.ofMatrix
    (Matrix.diagonal fun r : Fin (n + 1) ↦ if i.1 * m ≤ r.1 ∧ r.1 < (i.1 + 1) * m then 1 else 0)
  have he_norm : ∀ i : Fin k, ‖e i‖ ≤ 1 := fun i ↦ norm_cstarMatrix_diagonal_le _ fun r ↦ by
    split_ifs <;> simp
  have he_mul : ∀ i j : Fin k, star (e i) * e j = if i = j then e i else 0 := by
    intro i j
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
    simp only [e, Equiv.symm_apply_apply, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Equiv.symm_apply_apply]
      ext r s
      by_cases hrs : r = s
      · subst hrs; simp only [Matrix.diagonal_apply_eq, Pi.star_apply]; split_ifs <;> simp
      · simp [hrs]
    · simp only [hij, ↓reduceIte]
      change Matrix.diagonal _ = (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
      ext r s
      by_cases hrs : r = s
      · subst hrs
        simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.zero_apply]
        have hdisj : ¬ ((i.1 * m ≤ r.1 ∧ r.1 < (i.1 + 1) * m) ∧
            (j.1 * m ≤ r.1 ∧ r.1 < (j.1 + 1) * m)) := by
          rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · have : (i.1 + 1) * m ≤ j.1 * m := Nat.mul_le_mul_right m hlt; omega
          · have : (j.1 + 1) * m ≤ i.1 * m := Nat.mul_le_mul_right m hgt; omega
        split_ifs at hdisj ⊢ <;> simp_all
      · simp [hrs]
  rw [CStarSentence.eval_def, orthoProjSentence]
  refine le_antisymm ?_ ?_
  · refine (CStarFormula.sInfMany_eval_le _ (fun r ↦ r.elim0) he_norm).trans_eq ?_
    rw [CStarFormula.eval_connective]; dsimp only
    rw [orthoDiagFormula, CStarFormula.eval_connective,
      orthoOffDiagFormula, CStarFormula.eval_connective]; dsimp only
    have hdiag : ∀ i : Fin k,
        max 0 (lb - (trReOf (.mul (.star (.var (Fin.cast (Nat.zero_add k).symm i)))
          (.var (Fin.cast (Nat.zero_add k).symm i)))).eval
          (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
          (CStarFormula.prependFin e Fin.elim0)) = 0 := by
      intro i
      have harg : (CStarTerm.mul (.star (.var (Fin.cast (Nat.zero_add k).symm i)))
          (.var (Fin.cast (Nat.zero_add k).symm i))).eval
          (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
          (CStarFormula.prependFin e Fin.elim0) = e i := by
        simp [CStarFormula.prependFin_elim0_apply, he_mul]
      rw [trReOf_eval_cstarMatrix n _ _ (by rw [harg]; exact he_norm i), harg,
        matrixNormTrace_apply]
      have htr : Matrix.trace (CStarMatrix.ofMatrix.symm (e i)) = (m : ℂ) := by
        change Matrix.trace (Matrix.diagonal fun r : Fin (n + 1) ↦
          if i.1 * m ≤ r.1 ∧ r.1 < (i.1 + 1) * m then (1 : ℂ) else 0) = (m : ℂ)
        rw [Matrix.trace_diagonal, Finset.sum_boole]
        congr 1
        have hsub : Finset.univ.filter (fun r : Fin (n + 1) ↦
            i.1 * m ≤ r.1 ∧ r.1 < (i.1 + 1) * m) =
            (Finset.Ico (i.1 * m) ((i.1 + 1) * m)).attachFin (fun x hx ↦ by
              rw [Finset.mem_Ico] at hx
              have hbound : (i.1 + 1) * m ≤ k * m :=
                Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.2)
              have hkm : k * m ≤ n + 1 := Nat.mul_div_le (n + 1) k
              omega) := by ext r; simp
        rw [hsub, Finset.card_attachFin, Nat.card_Ico,
          show (i.1 + 1) * m - i.1 * m = m by rw [Nat.succ_mul, Nat.add_sub_cancel_left]]
      rw [htr]
      have hre : (((n + 1 : ℕ) : ℂ)⁻¹ * (m : ℂ)).re = (m : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_inv_mul, mul_comm]
      rw [hre, max_eq_left_iff, sub_nonpos]
      exact hlb
    have hoff : ∀ q : Fin (k * k), w *
        (if h : 0 < k then
          let i : Fin k := ⟨q.1 / k, Nat.div_lt_of_lt_mul q.2⟩
          let j : Fin k := ⟨q.1 % k, Nat.mod_lt _ h⟩
          if i = j then CStarFormula.norm .zero
          else .norm (.mul (.star (.var (Fin.cast (Nat.zero_add k).symm i)))
            (.var (Fin.cast (Nat.zero_add k).symm j)))
        else .norm .zero).eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
          (CStarFormula.prependFin e Fin.elim0) = 0 := by
      intro q
      have hkpos : 0 < k := by omega
      simp only [hkpos, ↓reduceDIte]
      split_ifs with hp
      · simp
      · simp [CStarFormula.prependFin_elim0_apply, he_mul, hp]
    rw [Finset.sum_eq_zero (fun i _ ↦ hdiag i), Finset.sum_eq_zero (fun q _ ↦ hoff q), add_zero]
  · refine CStarFormula.le_sInfMany_eval _ fun u _ ↦ ?_
    rw [CStarFormula.eval_connective]; dsimp only
    exact add_nonneg (orthoDiagFormula_eval_nonneg _ k lb _)
      (orthoOffDiagFormula_eval_nonneg _ k hw _)

/-- Extracting a `k`-tuple of nearly orthogonal unit-ball elements from any strict upper bound
`(orthoProjSentence k lb w).eval B₀ < ε`. -/
lemma exists_quasiOrtho_of_orthoProjSentence_lt {B₀ : Type*} [CStarAlgebra B₀]
    (k : ℕ) (hk1 : 1 ≤ k) {lb w ε : ℝ} (hw : 0 ≤ w)
    (hortho : (orthoProjSentence k lb w).eval B₀ < ε) :
    ∃ u : Fin k → B₀, (∀ i, ‖u i‖ ≤ 1) ∧
      (∀ i : Fin k, lb - ε ≤ (trReOf (.var 0)).eval B₀ ![star (u i) * u i]) ∧
      (∀ i j : Fin k, i ≠ j → w * ‖star (u i) * u j‖ ≤ ε) := by
  rw [CStarSentence.eval_def, orthoProjSentence] at hortho
  obtain ⟨u, hu_norm, hlt⟩ := CStarFormula.exists_lt_of_sInfMany_eval_lt _ hortho
  rw [CStarFormula.eval_connective] at hlt; dsimp only at hlt
  have hdiag_le : (orthoDiagFormula k lb).eval B₀ (CStarFormula.prependFin u Fin.elim0) ≤ ε := by
    have hnn := orthoOffDiagFormula_eval_nonneg B₀ k hw (CStarFormula.prependFin u Fin.elim0)
    linarith
  have hoff_le : (orthoOffDiagFormula k w).eval B₀ (CStarFormula.prependFin u Fin.elim0) ≤ ε := by
    have hnn := orthoDiagFormula_eval_nonneg B₀ k lb (CStarFormula.prependFin u Fin.elim0)
    linarith
  refine ⟨u, hu_norm, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [orthoDiagFormula, CStarFormula.eval_connective] at hdiag_le; dsimp only at hdiag_le
    have hle := (Finset.single_le_sum (fun _ _ ↦ le_max_left 0 _)
      (Finset.mem_univ i)).trans hdiag_le
    rw [trReOf_eval_subst] at hle
    simp only [CStarTerm.eval_mul, CStarTerm.eval_star, CStarTerm.eval_var,
      CStarFormula.prependFin_elim0_apply] at hle
    have hci : Fin.cast (Nat.zero_add k) (Fin.cast (Nat.zero_add k).symm i) = i := rfl
    rw [hci] at hle
    have hle2 := (le_max_right 0 _).trans hle
    linarith
  · rw [orthoOffDiagFormula, CStarFormula.eval_connective] at hoff_le; dsimp only at hoff_le
    let q₀ : Fin (k * k) := ⟨i.1 * k + j.1, by nlinarith [i.2, j.2]⟩
    have hq_div : q₀.1 / k = i.1 := by
      rw [show q₀.1 = j.1 + i.1 * k by dsimp [q₀]; ring, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt j.2, zero_add]
    have hq_mod : q₀.1 % k = j.1 := by
      rw [show q₀.1 = j.1 + i.1 * k by dsimp [q₀]; ring, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt j.2]
    have hterm := (Finset.single_le_sum
      (fun q _ ↦ mul_nonneg hw (eval_orthoOffDiag_nonneg B₀ k _ q))
      (Finset.mem_univ q₀)).trans hoff_le
    have hkpos' : 0 < k := by omega
    simp only [hkpos', ↓reduceDIte] at hterm
    rw [show (⟨q₀.1 / k, Nat.div_lt_of_lt_mul q₀.2⟩ : Fin k) = i from Fin.ext hq_div,
      show (⟨q₀.1 % k, Nat.mod_lt _ hkpos'⟩ : Fin k) = j from Fin.ext hq_mod] at hterm
    simpa [hij, CStarFormula.eval_norm, CStarFormula.prependFin_elim0_apply] using hterm

/-- Extracting a `k`-tuple of nearly orthogonal unit-ball elements from
`(orthoProjSentence k lb w).eval B₀ = 0`. -/
lemma exists_quasiOrtho_of_orthoProjSentence_eq_zero {B₀ : Type*} [CStarAlgebra B₀]
    (k : ℕ) (hk1 : 1 ≤ k) {lb w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε)
    (hortho : (orthoProjSentence k lb w).eval B₀ = 0) :
    ∃ u : Fin k → B₀, (∀ i, ‖u i‖ ≤ 1) ∧
      (∀ i : Fin k, lb - ε ≤ (trReOf (.var 0)).eval B₀ ![star (u i) * u i]) ∧
      (∀ i j : Fin k, i ≠ j → w * ‖star (u i) * u j‖ ≤ ε) :=
  exists_quasiOrtho_of_orthoProjSentence_lt k hk1 hw (hortho.trans_lt hε)

end CommutatorTraceFormulas

end PaperLib.CStarAlgebra

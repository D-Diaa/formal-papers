module

public import PaperLib.Dynamics.IteratedFunctionSystem.GeometricGraphDirected.Attractor
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.MeasureTheory.Geometric.SelfSimilarCovering

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.CantorSet
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Root and Upper Hausdorff Dimension Bound for Geometric Graph-Directed Attractors

This module establishes the spectral root equation and upper Hausdorff dimension bound for finite
Mauldin–Williams geometric graph-directed constructions (`Dynamics.IsGeometricGraphDirected`) in
finite-dimensional real inner product spaces:

1. **Continuity, strict monotonicity, and endpoint bounds for $\beta \mapsto \rho(A_{G,\beta})$**:
   - Scaling inequalities between `ggdcWeightMatrix adj t α` and `ggdcWeightMatrix adj t β` yield
     strict antimonotonicity (`Dynamics.strictAnti_perronRoot_ggdcWeightMatrix`) and
     multiplicative continuity (`Dynamics.continuous_perronRoot_ggdcWeightMatrix`).
   - Outgoing edge nonemptiness yields $\rho(A_{G, 0}) \ge 1$
     (`Dynamics.perronRoot_ggdcWeightMatrix_zero_ge_one`), while Lebesgue volume packing of
     disjoint child interiors yields $\rho(A_{G, \dim_{\mathbb{R}} E}) \le 1$
     (`Dynamics.perronRoot_ggdcWeightMatrix_finrank_le_one`).
   - Intermediate value theorem gives the unique critical exponent `Dynamics.ggdcDimension`
     satisfying $0 \le \alpha \le \dim_{\mathbb{R}} E$ and $\rho(A_{G, \alpha}) = 1$
     (`Dynamics.existsUnique_perronRoot_ggdcWeightMatrix_eq_one`).
2. **Upper dimension bound (`Dynamics.dimH_ggdcAttractorUnion_le`)**:
   - Subcritical perturbations $\beta > \alpha$ have $\rho(A_{G, \beta}) < 1$, whence
     $(A_{G, \beta})^m$ has row sums $< 1$, and
     `MeasureTheory.dimH_le_of_isSelfSimilarCovering_weight` yields
     $\dim_{\mathrm{H}}(K) \le \beta$.

## Main declarations

- `Dynamics.continuous_perronRoot_ggdcWeightMatrix`,
  `Dynamics.strictAnti_perronRoot_ggdcWeightMatrix`,
  `Dynamics.perronRoot_ggdcWeightMatrix_zero_ge_one`,
  `Dynamics.perronRoot_ggdcWeightMatrix_finrank_le_one`,
  `Dynamics.existsUnique_perronRoot_ggdcWeightMatrix_eq_one`, `Dynamics.ggdcDimension`,
  `Dynamics.perronRoot_ggdcWeightMatrix_ggdcDimension`,
  `Dynamics.eq_ggdcDimension_of_perronRoot_eq_one`,
  `Dynamics.perronRoot_ggdcWeightMatrix_eq_one_iff`,
  `Dynamics.ggdcDimension_nonneg`, `Dynamics.ggdcDimension_le_finrank`:
  existence, uniqueness, and bounds $0 \le \alpha \le \dim_{\mathbb{R}} E$ for the spectral root.
- `Dynamics.perronRoot_ggdcWeightMatrix_const`: constant-ratio identity
  $\rho(A_{G, \beta}) = c^\beta \rho(A_{G, 0})$ when every edge ratio equals $c > 0$.
- `Dynamics.dimH_ggdcAttractorUnion_le`: upper Hausdorff dimension bound
  $\dim_{\mathrm{H}}(K) \le \alpha$.

## Source correspondence

- R. D. Mauldin and S. C. Williams, *Hausdorff dimension in graph directed constructions*,
  Trans. Amer. Math. Soc. 309 (1988), no. 2, 811–829, Lemma 3 and Theorem 3 (upper bound).
-/

public section

namespace Dynamics

open Set Filter TopologicalSpace Metric Matrix MeasureTheory
open scoped BigOperators NNReal ENNReal Topology

/-! ### 1. Matrix comparison, continuity, and strict antimonotonicity of $\rho(A_{G,\beta})$ -/

section WeightMatrixSpectral

variable {V E : Type*}

private lemma ggdcWeightMatrix_mulVec_le [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}
    (hAB : ∀ i j, 0 ≤ A i j ∧ A i j ≤ B i j) (k : ℕ) (i j : V) :
    0 ≤ (A ^ k) i j ∧ (A ^ k) i j ≤ (B ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    constructor
    · exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l).1 (hAB l j).1
    · exact Finset.sum_le_sum fun l _ ↦
        mul_le_mul (ih i l).2 (hAB l j).2 (hAB l j).1
          ((ih i l).1.trans (ih i l).2)

private lemma perronRoot_le_perronRoot_of_entrywise_le [Fintype V]
    {A B : Matrix V V ℝ} (hAB : ∀ i j, 0 ≤ A i j ∧ A i j ≤ B i j) :
    perronRoot A ≤ perronRoot B := by
  classical
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  refine gelfandRadius_le_of_norm_pow_le 1 fun k ↦ ?_
  rw [one_mul]
  change ‖(A.map Complex.ofReal) ^ k‖ ≤ ‖(B.map Complex.ofReal) ^ k‖
  have hpow_map : ∀ M : Matrix V V ℝ,
      (M.map Complex.ofReal) ^ k = (M ^ k).map Complex.ofReal := by
    intro M
    induction k with
    | zero => ext i j; by_cases h : i = j <;> simp [h]
    | succ k' ih' => rw [pow_succ, pow_succ, ih']; ext i j; simp [Matrix.mul_apply]
  rw [hpow_map A, hpow_map B, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  refine le_trans ?_ (Finset.le_sup (f := fun r : V ↦
    ∑ j : V, ‖((B ^ k).map Complex.ofReal) r j‖₊) (Finset.mem_univ i))
  rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  obtain ⟨hnnA, hle⟩ := ggdcWeightMatrix_mulVec_le hAB k i j
  have hnnB : 0 ≤ (B ^ k) i j := hnnA.trans hle
  rw [coe_nnNorm, coe_nnNorm, Matrix.map_apply, Matrix.map_apply, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hnnA, Real.norm_of_nonneg hnnB]
  exact hle

private lemma perronRoot_zero_of_isEmpty [Fintype V] [IsEmpty V] (A : Matrix V V ℝ) :
    perronRoot A = 0 := by
  have h0 : (A.map Complex.ofReal) = 0 := by
    ext i; exact isEmptyElim i
  rw [perronRoot_def, h0, spectrum.spectralRadius_zero, ENNReal.toReal_zero]

private lemma perronRoot_smul_of_nonneg [Fintype V] {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix V V ℝ) :
    perronRoot (c • A) = c * perronRoot A := by
  classical
  by_cases hV : IsEmpty V
  · rw [perronRoot_zero_of_isEmpty, perronRoot_zero_of_isEmpty, mul_zero]
  have _ : Nonempty V := not_isEmpty_iff.mp hV
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  have hpow_map : ∀ (M : Matrix V V ℝ) (k : ℕ),
      (M.map Complex.ofReal) ^ k = (M ^ k).map Complex.ofReal := fun M k ↦ by
    induction k with
    | zero => ext i j; by_cases h : i = j <;> simp [h]
    | succ k' ih' => rw [pow_succ, pow_succ, ih']; ext i j; simp [Matrix.mul_apply]
  have hsmul_pow : ∀ k : ℕ, (c • A) ^ k = c ^ k • (A ^ k) := fun k ↦ by
    induction k with
    | zero => ext i j; by_cases h : i = j <;> simp [h]
    | succ k' ih' =>
      rw [pow_succ, pow_succ c k', pow_succ A k', ih', smul_mul_assoc, mul_smul_comm, smul_smul]
  have hnorm_smul : ∀ k : ℕ, ‖((c • A).map Complex.ofReal) ^ k‖ =
      c ^ k * ‖(A.map Complex.ofReal) ^ k‖ := fun k ↦ by
    rw [hpow_map (c • A) k, hpow_map A k, hsmul_pow k,
      Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
    let ck : ℝ≥0 := Real.toNNReal (c ^ k)
    have hck_eq : (ck : ℝ) = c ^ k := Real.coe_toNNReal _ (pow_nonneg hc k)
    have hck_norm : ‖((c ^ k : ℝ) : ℂ)‖₊ = ck := by
      rw [← NNReal.coe_inj, coe_nnNorm, hck_eq, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hc k)]
    have hrow : ∀ i : V,
        ∑ j : V, ‖((c ^ k • A ^ k).map Complex.ofReal) i j‖₊ =
          ck * ∑ j : V, ‖((A ^ k).map Complex.ofReal) i j‖₊ := fun i ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        nnNorm_mul, hck_norm]
    have hsup_eq : (Finset.univ.sup fun i : V ↦
          ∑ j : V, ‖((c ^ k • A ^ k).map Complex.ofReal) i j‖₊) =
        ck * (Finset.univ.sup fun i : V ↦ ∑ j : V, ‖((A ^ k).map Complex.ofReal) i j‖₊) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun i _ ↦ ?_
        rw [hrow i]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup (f := fun r : V ↦ ∑ j : V, ‖((A ^ k).map Complex.ofReal) r j‖₊)
            (Finset.mem_univ i))
          ck.2
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun r : V ↦ ∑ j : V, ‖((A ^ k).map Complex.ofReal) r j‖₊)
        rw [← Finset.sup'_eq_sup Finset.univ_nonempty, hi₀, ← hrow i₀]
        exact Finset.le_sup
          (f := fun r : V ↦ ∑ j : V, ‖((c ^ k • A ^ k).map Complex.ofReal) r j‖₊)
          (Finset.mem_univ i₀)
    rw [hsup_eq, NNReal.coe_mul, hck_eq]
  have hpow_le : ∀ k : ℕ, 1 ≤ k →
      (‖((c • A).map Complex.ofReal) ^ k‖) ^ (k : ℝ)⁻¹ =
        c * (‖(A.map Complex.ofReal) ^ k‖) ^ (k : ℝ)⁻¹ := fun k hk ↦ by
    rw [hnorm_smul k, Real.mul_rpow (pow_nonneg hc _) (norm_nonneg _),
      ← Real.rpow_natCast c k, ← Real.rpow_mul hc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'), Real.rpow_one]
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto_of_tendsto (tendsto_gelfandRadius _)
      (tendsto_const_nhds.mul (tendsto_gelfandRadius _)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hpow_le k hk]
  · refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (tendsto_gelfandRadius _))
      (tendsto_gelfandRadius _) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hpow_le k hk]

private lemma perronRoot_pow [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (m : ℕ)
    (hm : 1 ≤ m) : perronRoot (A ^ m) = (perronRoot A) ^ m := by
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  have hpow_map : (A ^ m).map Complex.ofReal = (A.map Complex.ofReal) ^ m := by
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · rw [pow_succ, pow_succ, ← ih (by omega)]
        ext i j; simp [Matrix.mul_apply]
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius, hpow_map,
    gelfandRadius_pow_of_ne_zero _ (by omega : m ≠ 0)]

private lemma ggdcWeightMatrix_pow_eq_sum [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) {t : V → V → ℝ} (ht : ∀ i j : V, adj i j → 0 ≤ t i j)
    (β : ℝ) (p : ℕ) (i j : V) :
    ((ggdcWeightMatrix adj t β) ^ p) i j = by
      classical
      exact ∑ σ ∈ (Finset.univ : Finset (Fin (p + 1) → V)).filter
          (fun σ ↦ σ 0 = i ∧ σ ⟨p, Nat.lt_succ_self p⟩ = j ∧ IsDirectedPath adj (List.ofFn σ)),
        (ggdcPathRatio t (List.ofFn σ)) ^ β := by
  classical
  induction p generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hfilt : (Finset.univ : Finset (Fin 1 → V)).filter
          (fun σ ↦ σ 0 = i ∧ σ ⟨0, Nat.lt_succ_self 0⟩ = i ∧
            IsDirectedPath adj (List.ofFn σ)) = {fun _ ↦ i} := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h0, _, _⟩
          ext x; rw [Fin.eq_zero x]; exact h0
        · rintro rfl
          exact ⟨rfl, rfl, isDirectedPath_singleton adj i⟩
      simp only [↓reduceIte, hfilt, Finset.sum_singleton]
      have hlist : List.ofFn (fun _ : Fin 1 ↦ i) = [i] := by simp
      rw [hlist, ggdcPathRatio_singleton, Real.one_rpow]
    · have hfilt : (Finset.univ : Finset (Fin 1 → V)).filter
          (fun σ ↦ σ 0 = i ∧ σ ⟨0, Nat.lt_succ_self 0⟩ = j ∧
            IsDirectedPath adj (List.ofFn σ)) = ∅ := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h0, hlast, _⟩
        exact hij (h0.symm.trans hlast)
      simp only [hij, ↓reduceIte, hfilt, Finset.sum_empty]
  | succ p ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    let consFin : V → (Fin (p + 1) → V) → (Fin (p + 2) → V) := fun i σ ↦ Fin.cons i σ
    have hcons_inj : ∀ k : V, Function.Injective (consFin k) := fun k σ₁ σ₂ h ↦ by
      ext r; exact congrFun h r.succ
    have hsplit_sum : ∑ k : V, ggdcWeightMatrix adj t β i k *
        ∑ σ ∈ (Finset.univ : Finset (Fin (p + 1) → V)).filter
            (fun σ ↦ σ 0 = k ∧ σ ⟨p, Nat.lt_succ_self p⟩ = j ∧ IsDirectedPath adj (List.ofFn σ)),
          (ggdcPathRatio t (List.ofFn σ)) ^ β =
        ∑ k : V, if adj i k then
          ∑ σ ∈ (Finset.univ : Finset (Fin (p + 1) → V)).filter
              (fun σ ↦ σ 0 = k ∧ σ ⟨p, Nat.lt_succ_self p⟩ = j ∧
                IsDirectedPath adj (List.ofFn σ)),
            (ggdcPathRatio t (List.ofFn (consFin i σ))) ^ β
        else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ggdcWeightMatrix_apply]
      split_ifs with hik
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        rcases Finset.mem_filter.mp hσ with ⟨_, h0, _, hpath⟩
        have hlist : List.ofFn (consFin i σ) = i :: List.ofFn σ := by simp [consFin, List.ofFn_succ]
        have hcons_list : List.ofFn σ = σ 0 :: List.ofFn (fun r : Fin p ↦ σ r.succ) := by
          simp [List.ofFn_succ]
        rw [hlist, hcons_list, h0, ggdcPathRatio_cons_cons, ← h0, ← hcons_list]
        have hnn_ratio : 0 ≤ ggdcPathRatio t (List.ofFn σ) := by
          clear ih
          have hr : ∀ L : List V, IsDirectedPath adj L → 0 ≤ ggdcPathRatio t L := fun L hL ↦ by
            induction L with
            | nil => exact absurd rfl hL.ne_nil
            | cons a s ihL =>
              cases s with
              | nil => simp
              | cons b s' =>
                rw [ggdcPathRatio_cons_cons]
                exact mul_nonneg (ht a b hL.head_adj) (ihL hL.tail)
          exact hr _ hpath
        rw [h0]
        exact (Real.mul_rpow (ht i k hik) hnn_ratio).symm
      · rw [zero_mul]
    rw [hsplit_sum]
    let F_all := (Finset.univ : Finset (Fin (p + 2) → V)).filter
      (fun τ ↦ τ 0 = i ∧ τ ⟨p + 1, Nat.lt_succ_self (p + 1)⟩ = j ∧
        IsDirectedPath adj (List.ofFn τ))
    have hfib : F_all = Finset.biUnion (Finset.univ.filter (adj i)) fun k ↦
        ((Finset.univ : Finset (Fin (p + 1) → V)).filter
          (fun σ ↦ σ 0 = k ∧ σ ⟨p, Nat.lt_succ_self p⟩ = j ∧
            IsDirectedPath adj (List.ofFn σ))).map
          ⟨consFin i, hcons_inj i⟩ := by
      ext τ
      simp only [F_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h0, hlast, hpath⟩
        refine ⟨τ 1, ?_, Fin.tail τ, ⟨rfl, hlast, ?_⟩, ?_⟩
        · have hlist : List.ofFn τ = τ 0 :: τ 1 :: List.ofFn (Fin.tail (Fin.tail τ)) := by
            simp only [List.ofFn_succ]
            rfl
          rw [hlist] at hpath
          exact h0 ▸ hpath.head_adj
        · have hlist : List.ofFn τ = τ 0 :: List.ofFn (Fin.tail τ) := List.ofFn_succ
          rw [hlist] at hpath
          cases htail : List.ofFn (Fin.tail τ) with
          | nil =>
            have hlen := congrArg List.length htail
            simp at hlen
          | cons a s =>
            rw [htail] at hpath
            exact hpath.tail
        · ext r
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
          · exact h0.symm
          · rfl
      · rintro ⟨k, hik, σ, ⟨h0, hlast, hpath⟩, rfl⟩
        refine ⟨rfl, hlast, ?_⟩
        have hlist : List.ofFn (consFin i σ) = i :: List.ofFn σ := List.ofFn_succ
        rw [hlist]
        refine hpath.cons ?_
        have hhead : (List.ofFn σ).head hpath.ne_nil = σ 0 := by
          simp [List.ofFn_succ]
        rw [hhead, h0]
        exact hik
    change _ = ∑ σ ∈ F_all, (ggdcPathRatio t (List.ofFn σ)) ^ β
    rw [hfib, Finset.sum_biUnion]
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.sum_map]
      rfl
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro τ h₁ h₂
      obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_map.mp h₁
      obtain ⟨σ₂, hσ₂, heq⟩ := Finset.mem_map.mp h₂
      have h1 : σ₁ 0 = k₁ := (Finset.mem_filter.mp hσ₁).2.1
      have h2 : σ₂ 0 = k₂ := (Finset.mem_filter.mp hσ₂).2.1
      have h0eq : consFin i σ₂ 1 = consFin i σ₁ 1 := congrArg (fun f ↦ f 1) heq
      simp only [consFin] at h0eq
      exact hne (h1.symm.trans (h0eq.symm.trans h2))

private lemma ggdcWeightMatrix_pow_ratio_le [Fintype V] [DecidableEq V]
    [MetricSpace E] {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) {m : ℕ} {q : ℝ}
    (hm : ∀ {σ : List V}, IsDirectedPath adj σ → σ.length = m + 1 → ggdcPathRatio t σ ≤ q)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (i j : V) :
    ((ggdcWeightMatrix adj t β₂) ^ m) i j ≤
      q ^ (β₂ - β₁) * ((ggdcWeightMatrix adj t β₁) ^ m) i j := by
  classical
  have ht_nn : ∀ a b : V, adj a b → 0 ≤ t a b := fun a b hab ↦ (hG.ratio_pos hab).le
  rw [ggdcWeightMatrix_pow_eq_sum adj ht_nn β₂ m i j,
    ggdcWeightMatrix_pow_eq_sum adj ht_nn β₁ m i j, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ hσ ↦ ?_
  rcases Finset.mem_filter.mp hσ with ⟨_, _, _, hpath⟩
  have hlen : (List.ofFn σ).length = m + 1 := List.length_ofFn
  have hpos : 0 < ggdcPathRatio t (List.ofFn σ) :=
    ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h) hpath
  have hle_q : ggdcPathRatio t (List.ofFn σ) ≤ q := hm hpath hlen
  have hexp : ggdcPathRatio t (List.ofFn σ) ^ β₂ =
      ggdcPathRatio t (List.ofFn σ) ^ (β₂ - β₁) * ggdcPathRatio t (List.ofFn σ) ^ β₁ := by
    rw [← Real.rpow_add hpos, sub_add_cancel]
  rw [hexp]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hpos.le hle_q (sub_nonneg.mpr hβ))
    (Real.rpow_nonneg hpos.le β₁)

private lemma ggdcWeightMatrix_ratio_min_le
    [MetricSpace E] {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    [Finite V] (hG : IsGeometricGraphDirected adj T t J) :
    ∃ t_min > 0, ∃ t_max > 0, ∀ i j : V, adj i j → t_min ≤ t i j ∧ t i j ≤ t_max := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  by_cases hE : Nonempty {p : V × V // adj p.1 p.2}
  · let Efin : Finset {p : V × V // adj p.1 p.2} := Finset.univ
    have hEne : Efin.Nonempty := Finset.univ_nonempty
    let t_min := Efin.inf' hEne (fun e ↦ t e.1.1 e.1.2)
    let t_max := Efin.sup' hEne (fun e ↦ t e.1.1 e.1.2)
    have hmin_pos : 0 < t_min := (Finset.lt_inf'_iff hEne).mpr fun e _ ↦ hG.ratio_pos e.2
    have hmax_pos : 0 < t_max :=
      let ⟨e₀, _⟩ := hEne
      (hG.ratio_pos e₀.2).trans_le
        (Finset.le_sup' (fun e : {p : V × V // adj p.1 p.2} ↦ t e.1.1 e.1.2) (Finset.mem_univ e₀))
    refine ⟨t_min, hmin_pos, t_max, hmax_pos, fun i j hij ↦ ?_⟩
    exact ⟨Finset.inf'_le (fun e : {p : V × V // adj p.1 p.2} ↦ t e.1.1 e.1.2)
        (Finset.mem_univ ⟨(i, j), hij⟩),
      Finset.le_sup' (fun e : {p : V × V // adj p.1 p.2} ↦ t e.1.1 e.1.2)
        (Finset.mem_univ ⟨(i, j), hij⟩)⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun i j hij ↦ ?_⟩
    exact False.elim (hE ⟨⟨(i, j), hij⟩⟩)

private lemma ggdcWeightMatrix_entry_ratio_bound
    [MetricSpace E] {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    [Finite V] (hG : IsGeometricGraphDirected adj T t J) :
    ∃ t_min > 0, ∃ t_max > 0,
      (∀ i j : V, adj i j → t_min ≤ t i j ∧ t i j ≤ t_max) ∧
      (∀ (α β : ℝ) (i j : V),
        ggdcWeightMatrix adj t β i j ≤
          max (t_min ^ (β - α)) (t_max ^ (β - α)) * ggdcWeightMatrix adj t α i j) := by
  obtain ⟨t_min, hmin_pos, t_max, hmax_pos, hbnd⟩ := ggdcWeightMatrix_ratio_min_le hG
  refine ⟨t_min, hmin_pos, t_max, hmax_pos, hbnd, fun α β i j ↦ ?_⟩
  classical
  rw [ggdcWeightMatrix_apply, ggdcWeightMatrix_apply]
  split_ifs with hij
  · have ht_pos : 0 < t i j := hG.ratio_pos hij
    have hexp : t i j ^ β = t i j ^ (β - α) * t i j ^ α := by
      rw [← Real.rpow_add ht_pos, sub_add_cancel]
    rw [hexp]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht_pos.le α)
    by_cases hsign : 0 ≤ β - α
    · exact (Real.rpow_le_rpow ht_pos.le (hbnd i j hij).2 hsign).trans (le_max_right _ _)
    · have hle_neg : β - α ≤ 0 := (not_le.mp hsign).le
      exact (Real.rpow_le_rpow_of_nonpos hmin_pos (hbnd i j hij).1 hle_neg).trans
        (le_max_left _ _)
  · simp

/-- Positivity of $\rho(A_{G,\beta})$ for all $\beta \in \mathbb{R}$ when $V$ is nonempty. -/
theorem perronRoot_ggdcWeightMatrix_pos [MetricSpace E] [Fintype V] [Nonempty V]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) (β : ℝ) :
    0 < perronRoot (ggdcWeightMatrix adj t β) := by
  classical
  obtain ⟨t_min, hmin_pos, t_max, hmax_pos, hbnd, _⟩ := ggdcWeightMatrix_entry_ratio_bound hG
  let c := min (t_min ^ β) (t_max ^ β)
  have hc_pos : 0 < c := lt_min (Real.rpow_pos_of_pos hmin_pos _) (Real.rpow_pos_of_pos hmax_pos _)
  have hrow : ∀ i : V, c ≤ ∑ j : V, ggdcWeightMatrix adj t β i j := fun i ↦ by
    obtain ⟨j₀, hj₀⟩ := hG.exists_edge i
    have hterm : c ≤ ggdcWeightMatrix adj t β i j₀ := by
      rw [ggdcWeightMatrix_apply]
      simp only [hj₀, ↓reduceIte]
      by_cases hsign : 0 ≤ β
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow hmin_pos.le (hbnd i j₀ hj₀).1 hsign)
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (hG.ratio_pos hj₀) (hbnd i j₀ hj₀).2
            (not_le.mp hsign).le)
    refine hterm.trans (Finset.single_le_sum (fun j _ ↦ ?_) (Finset.mem_univ j₀))
    exact ggdcWeightMatrix_nonneg (adj := adj) (t := t) (fun _ _ h ↦ (hG.ratio_pos h).le) β i j
  have hle := le_perronRoot_of_le_rowSum
    (fun i j ↦ ggdcWeightMatrix_nonneg (fun _ _ h ↦ (hG.ratio_pos h).le) β i j) hc_pos.le hrow
  exact hc_pos.trans_le hle

/-- **Strict antimonotonicity of $\beta \mapsto \rho(A_{G,\beta})$**
(`Mauldin & Williams 1988, Lemma 3`): when $V$ is finite and nonempty, $\beta_1 < \beta_2$
implies $\rho(A_{G, \beta_2}) < \rho(A_{G, \beta_1})$. -/
theorem strictAnti_perronRoot_ggdcWeightMatrix [MetricSpace E] [Fintype V] [Nonempty V]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    StrictAnti (fun β : ℝ ↦ perronRoot (ggdcWeightMatrix adj t β)) := by
  classical
  intro β₁ β₂ hβ
  obtain ⟨m, hm1, q, hq_mem, hqm⟩ := hG.exists_contracting_iterate
  have hmat_le : ∀ i j : V,
      0 ≤ ((ggdcWeightMatrix adj t β₂) ^ m) i j ∧
      ((ggdcWeightMatrix adj t β₂) ^ m) i j ≤
        (q ^ (β₂ - β₁) • ((ggdcWeightMatrix adj t β₁) ^ m)) i j := fun i j ↦ by
    refine ⟨pow_apply_nonneg
      (fun a b ↦ ggdcWeightMatrix_nonneg (fun _ _ h ↦ (hG.ratio_pos h).le) β₂ a b) m i j, ?_⟩
    rw [Matrix.smul_apply, smul_eq_mul]
    exact ggdcWeightMatrix_pow_ratio_le hG hqm hβ.le i j
  have hroot_pow_le := perronRoot_le_perronRoot_of_entrywise_le hmat_le
  rw [perronRoot_pow _ m hm1, perronRoot_smul_of_nonneg (Real.rpow_nonneg hq_mem.1.le _),
    perronRoot_pow _ m hm1] at hroot_pow_le
  have hq_lt1 : q ^ (β₂ - β₁) < 1 := Real.rpow_lt_one hq_mem.1.le hq_mem.2 (sub_pos.mpr hβ)
  have hpos_root1 : 0 < perronRoot (ggdcWeightMatrix adj t β₁) :=
    perronRoot_ggdcWeightMatrix_pos hG β₁
  have hpow_pos1 : 0 < perronRoot (ggdcWeightMatrix adj t β₁) ^ m := pow_pos hpos_root1 m
  have hpow_lt : perronRoot (ggdcWeightMatrix adj t β₂) ^ m <
      perronRoot (ggdcWeightMatrix adj t β₁) ^ m := by
    calc perronRoot (ggdcWeightMatrix adj t β₂) ^ m
        ≤ q ^ (β₂ - β₁) * perronRoot (ggdcWeightMatrix adj t β₁) ^ m := hroot_pow_le
      _ < 1 * perronRoot (ggdcWeightMatrix adj t β₁) ^ m :=
          mul_lt_mul_of_pos_right hq_lt1 hpow_pos1
      _ = perronRoot (ggdcWeightMatrix adj t β₁) ^ m := one_mul _
  exact (pow_lt_pow_iff_left₀ (perronRoot_nonneg _) hpos_root1.le (by omega)).mp hpow_lt

/-- **Continuity of $\beta \mapsto \rho(A_{G,\beta})$**
(`Mauldin & Williams 1988, Lemma 3`). -/
theorem continuous_perronRoot_ggdcWeightMatrix [MetricSpace E] [Fintype V]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    Continuous (fun β : ℝ ↦ perronRoot (ggdcWeightMatrix adj t β)) := by
  classical
  obtain ⟨t_min, hmin_pos, t_max, hmax_pos, _, hscale⟩ := ggdcWeightMatrix_entry_ratio_bound hG
  let f : ℝ → ℝ := fun β ↦ perronRoot (ggdcWeightMatrix adj t β)
  let M : ℝ → ℝ := fun δ ↦ max (t_min ^ δ) (t_max ^ δ)
  have hM_cont : Continuous M :=
    (Continuous.rpow continuous_const continuous_id (fun _ ↦ Or.inl hmin_pos.ne')).max
      (Continuous.rpow continuous_const continuous_id (fun _ ↦ Or.inl hmax_pos.ne'))
  have hM0 : M 0 = 1 := by simp [M]
  have hM_nonneg : ∀ δ : ℝ, 0 ≤ M δ := fun δ ↦
    (Real.rpow_nonneg hmin_pos.le δ).trans (le_max_left _ _)
  have hf_le : ∀ α β : ℝ, f β ≤ M (β - α) * f α := fun α β ↦ by
    have hmat : ∀ i j : V, 0 ≤ ggdcWeightMatrix adj t β i j ∧
        ggdcWeightMatrix adj t β i j ≤ (M (β - α) • ggdcWeightMatrix adj t α) i j :=
      fun i j ↦ ⟨ggdcWeightMatrix_nonneg (fun _ _ h ↦ (hG.ratio_pos h).le) β i j, hscale α β i j⟩
    have hle := perronRoot_le_perronRoot_of_entrywise_le hmat
    rwa [perronRoot_smul_of_nonneg (hM_nonneg (β - α))] at hle
  rw [continuous_iff_continuousAt]
  intro α
  have htend_hi : Tendsto (fun β : ℝ ↦ M (β - α) * f α) (𝓝 α) (𝓝 (f α)) := by
    have h1 : Tendsto (fun β : ℝ ↦ M (β - α)) (𝓝 α) (𝓝 (M 0)) := by
      have hc : Continuous (fun β : ℝ ↦ M (β - α)) :=
        hM_cont.comp (continuous_id.sub continuous_const)
      simpa using hc.tendsto α
    rw [hM0] at h1
    simpa using h1.mul tendsto_const_nhds
  have htend_lo : Tendsto (fun β : ℝ ↦ (M (α - β))⁻¹ * f α) (𝓝 α) (𝓝 (f α)) := by
    have h1 : Tendsto (fun β : ℝ ↦ M (α - β)) (𝓝 α) (𝓝 (M 0)) := by
      have hc : Continuous (fun β : ℝ ↦ M (α - β)) :=
        hM_cont.comp (continuous_const.sub continuous_id)
      simpa using hc.tendsto α
    rw [hM0] at h1
    have hinv := h1.inv₀ one_ne_zero
    simpa using hinv.mul tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi ?_ ?_
  · filter_upwards with β
    have hM_pos : 0 < M (α - β) :=
      (Real.rpow_pos_of_pos hmin_pos _).trans_le (le_max_left _ _)
    have hfa := hf_le β α
    rwa [inv_mul_le_iff₀ hM_pos]
  · exact Eventually.of_forall fun β ↦ hf_le α β

/-- At $\beta = 0$, every row sum of $A_{G, 0}$ is at least $1$, so $\rho(A_{G, 0}) \ge 1$. -/
theorem perronRoot_ggdcWeightMatrix_zero_ge_one [MetricSpace E] [Fintype V] [Nonempty V]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    1 ≤ perronRoot (ggdcWeightMatrix adj t 0) := by
  classical
  refine le_perronRoot_of_le_rowSum
    (fun i j ↦ ggdcWeightMatrix_nonneg (fun _ _ h ↦ (hG.ratio_pos h).le) 0 i j) zero_le_one
    fun i ↦ ?_
  obtain ⟨j₀, hj₀⟩ := hG.exists_edge i
  have h1 : (1 : ℝ) ≤ ggdcWeightMatrix adj t 0 i j₀ := by
    rw [ggdcWeightMatrix_apply]
    simp only [hj₀, ↓reduceIte, Real.rpow_zero, le_refl]
  exact h1.trans (Finset.single_le_sum
    (fun j _ ↦ ggdcWeightMatrix_nonneg (adj := adj) (t := t)
      (fun _ _ h ↦ (hG.ratio_pos h).le) 0 i j)
    (Finset.mem_univ j₀))

/-- At $\beta = \dim_{\mathbb{R}} E$, Lebesgue volume additivity on disjoint child interiors yields
$\rho(A_{G, \dim_{\mathbb{R}} E}) \le 1$ (`Mauldin & Williams 1988, Theorem 3`). -/
theorem perronRoot_ggdcWeightMatrix_finrank_le_one [Fintype V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    perronRoot (ggdcWeightMatrix adj t (Module.finrank ℝ E)) ≤ 1 := by
  classical
  by_cases hV : IsEmpty V
  · rw [perronRoot_zero_of_isEmpty]
    exact zero_le_one
  have _ : Nonempty V := not_isEmpty_iff.mp hV
  borelize E
  have hvol_pos : ∀ i : V, 0 < volume (interior (J i)) := fun i ↦
    isOpen_interior.measure_pos (μ := volume) (hG.interior_nonempty i)
  have hvol_lt_top : ∀ i : V, volume (interior (J i)) < ⊤ := fun i ↦
    (measure_mono interior_subset).trans_lt (hG.isCompact i).measure_lt_top
  let volVec : V → ℝ := fun i ↦ (volume (interior (J i))).toReal
  have hvolVec_pos : ∀ i : V, 0 < volVec i := fun i ↦
    ENNReal.toReal_pos (hvol_pos i).ne' (hvol_lt_top i).ne
  let A := ggdcWeightMatrix adj t (Module.finrank ℝ E)
  have hmul_le : ∀ i : V, ∑ j : V, A i j * volVec j ≤ volVec i := fun i ↦ by
    let S : Finset V := Finset.univ.filter (adj i)
    have hdisj : (S : Set V).PairwiseDisjoint fun j ↦ interior (T i j '' J j) :=
      fun j₁ hj₁ j₂ hj₂ hne ↦ by
        have hj₁' : adj i j₁ := (Finset.mem_filter.mp hj₁).2
        have hj₂' : adj i j₂ := (Finset.mem_filter.mp hj₂).2
        exact hG.pairwise_disjoint_child_interior i
          (show (⟨j₁, hj₁'⟩ : {j : V // adj i j}) ≠ ⟨j₂, hj₂'⟩ from
            fun h ↦ hne (congrArg Subtype.val h))
    have hsub : (⋃ j ∈ S, interior (T i j '' J j)) ⊆ interior (J i) :=
      iUnion₂_subset fun j hj ↦ interior_mono (hG.image_subset (Finset.mem_filter.mp hj).2)
    have hmeas : ∀ j ∈ S, MeasurableSet (interior (T i j '' J j)) := fun _ _ ↦
      isOpen_interior.measurableSet
    have hvol_sum : (∑ j ∈ S, volume (interior (T i j '' J j))) ≤ volume (interior (J i)) := by
      rw [← measure_biUnion_finset hdisj hmeas]
      exact measure_mono hsub
    have hvol_eq : ∀ j ∈ S,
        volume (interior (T i j '' J j)) =
          ENNReal.ofReal ((t i j) ^ (Module.finrank ℝ E : ℝ)) * volume (interior (J j)) :=
      fun j hj ↦ by
        have hij : adj i j := (Finset.mem_filter.mp hj).2
        have hsim := hG.isSimilarity hij
        rw [← hsim.image_interior (J j), hsim.volume_image (interior (J j)), Real.rpow_natCast]
    have hsum_enn : (∑ j ∈ S, ENNReal.ofReal ((t i j) ^ (Module.finrank ℝ E : ℝ)) *
        volume (interior (J j))) ≤ volume (interior (J i)) := by
      simpa only [Finset.sum_congr rfl hvol_eq] using hvol_sum
    have hsum_real : ∑ j ∈ S, (t i j) ^ (Module.finrank ℝ E : ℝ) * volVec j ≤ volVec i := by
      have hlhs : (∑ j ∈ S, ENNReal.ofReal ((t i j) ^ (Module.finrank ℝ E : ℝ)) *
          volume (interior (J j))).toReal =
          ∑ j ∈ S, (t i j) ^ (Module.finrank ℝ E : ℝ) * volVec j := by
        rw [ENNReal.toReal_sum]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
            (Real.rpow_nonneg (hG.ratio_pos (Finset.mem_filter.mp hj).2).le _)]
        · intro j _
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvol_lt_top j).ne
      rw [← hlhs]
      exact ENNReal.toReal_mono (hvol_lt_top i).ne hsum_enn
    calc ∑ j : V, A i j * volVec j
        = ∑ j : V, (if adj i j then (t i j) ^ (Module.finrank ℝ E : ℝ) * volVec j else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change ggdcWeightMatrix adj t (Module.finrank ℝ E) i j * volVec j = _
          rw [ggdcWeightMatrix_apply]
          split_ifs <;> simp
      _ = ∑ j ∈ S, (t i j) ^ (Module.finrank ℝ E : ℝ) * volVec j := by
          rw [← Finset.sum_filter]
      _ ≤ volVec i := hsum_real
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  have hpow_le : ∀ k : ℕ, ∀ i : V, ∑ j : V, (A ^ k) i j * volVec j ≤ volVec i := by
    intro k
    induction k with
    | zero =>
      intro i
      simp [Matrix.one_apply]
    | succ k ih =>
      intro i
      rw [pow_succ']
      calc ∑ j : V, (A * A ^ k) i j * volVec j
          = ∑ j : V, (∑ l : V, A i l * (A ^ k) l j) * volVec j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mul_apply]
        _ = ∑ j : V, ∑ l : V, A i l * ((A ^ k) l j * volVec j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _
        _ = ∑ l : V, A i l * ∑ j : V, (A ^ k) l j * volVec j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ l : V, A i l * volVec l :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (ih l)
              (ggdcWeightMatrix_nonneg (fun _ _ h ↦ (hG.ratio_pos h).le) _ i l)
        _ ≤ volVec i := hmul_le i
  let v_min := Finset.univ.inf' Finset.univ_nonempty volVec
  let v_max := Finset.univ.sup' Finset.univ_nonempty volVec
  have hv_min_pos : 0 < v_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hvolVec_pos i
  let C : ℝ := v_max / v_min
  have hC_pos : 0 < C := div_pos (lt_of_lt_of_le (hvolVec_pos (Classical.arbitrary V))
    (Finset.le_sup' volVec (Finset.mem_univ _))) hv_min_pos
  have hnorm_le : ∀ k : ℕ, ‖(A.map Complex.ofReal) ^ k‖ ≤ C := by
    intro k
    have hpow_map : (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
      induction k with
      | zero => ext i j; by_cases h : i = j <;> simp [h]
      | succ k' ih' => rw [pow_succ, pow_succ, ih']; ext i j; simp [Matrix.mul_apply]
    rw [hpow_map, Matrix.linfty_opNorm_def]
    have hnnA : ∀ i j, 0 ≤ (A ^ k) i j := fun i j ↦
      pow_apply_nonneg
        (fun a b ↦ ggdcWeightMatrix_nonneg (fun _ _ h ↦ (hG.ratio_pos h).le) _ a b) k i j
    have hsum_le_C : ∀ i : V,
        ((∑ j : V, ‖((A ^ k).map Complex.ofReal) i j‖₊ : ℝ≥0) : ℝ) ≤ C := fun i ↦ by
      rw [NNReal.coe_sum]
      have hsum_eq : ∑ j : V, (‖((A ^ k).map Complex.ofReal) i j‖₊ : ℝ) = ∑ j : V, (A ^ k) i j :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hnnA i j)]
      rw [hsum_eq]
      have hmul_vmin : (∑ j : V, (A ^ k) i j) * v_min ≤ volVec i := by
        rw [Finset.sum_mul]
        exact (Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Finset.inf'_le volVec (Finset.mem_univ j)) (hnnA i j)).trans
          (hpow_le k i)
      calc ∑ j : V, (A ^ k) i j
          ≤ volVec i / v_min := (le_div_iff₀ hv_min_pos).mpr hmul_vmin
        _ ≤ v_max / v_min := div_le_div_of_nonneg_right
            (Finset.le_sup' volVec (Finset.mem_univ i)) hv_min_pos.le
    let Cnn : ℝ≥0 := ⟨C, hC_pos.le⟩
    have hsup : (Finset.univ.sup fun i : V ↦ ∑ j : V, ‖((A ^ k).map Complex.ofReal) i j‖₊) ≤
        Cnn :=
      Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp (hsum_le_C i)
    exact NNReal.coe_le_coe.mpr hsup
  rw [perronRoot_eq_gelfandRadius]
  have h1pow : ∀ k : ℕ, 1 ≤ k → ‖(A.map Complex.ofReal) ^ k‖ ^ (k : ℝ)⁻¹ ≤ C ^ (k : ℝ)⁻¹ :=
    fun k _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hnorm_le k) (by positivity)
  have htend_C : Tendsto (fun k : ℕ ↦ C ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hpow := (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hC_pos.ne')).tendsto
      |>.comp hinv
    simpa [Function.comp_def] using hpow
  refine le_of_tendsto_of_tendsto (tendsto_gelfandRadius _) htend_C ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact h1pow k hk

/-- **Existence and uniqueness of the critical GGDC dimension**
(`Mauldin & Williams 1988, Theorem 3`): for every finite nonempty GGDC on a finite-dimensional real
inner product space $E$, there exists a unique $\alpha \in \mathbb{R}$ such that
$\rho(A_{G, \alpha}) = 1$, and moreover $0 \le \alpha \le \dim_{\mathbb{R}} E$. -/
theorem existsUnique_perronRoot_ggdcWeightMatrix_eq_one [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    ∃! α : ℝ, perronRoot (ggdcWeightMatrix adj t α) = 1 := by
  let f : ℝ → ℝ := fun β ↦ perronRoot (ggdcWeightMatrix adj t β)
  have hcont : ContinuousOn f (Set.Icc 0 (Module.finrank ℝ E)) :=
    (continuous_perronRoot_ggdcWeightMatrix hG).continuousOn
  have h0 : 1 ≤ f 0 := perronRoot_ggdcWeightMatrix_zero_ge_one hG
  have hd : f (Module.finrank ℝ E) ≤ 1 := perronRoot_ggdcWeightMatrix_finrank_le_one hG
  have hivt := intermediate_value_Icc' (Nat.cast_nonneg (Module.finrank ℝ E)) hcont
  obtain ⟨α, _, hα⟩ := hivt ⟨hd, h0⟩
  exact ⟨α, hα, fun β hβ ↦ (strictAnti_perronRoot_ggdcWeightMatrix hG).injective (hβ.trans hα.symm)⟩

/-- The canonical critical dimension $\alpha$ of a finite nonempty GGDC on a finite-dimensional real
inner product space $E$, uniquely characterized by $\rho(A_{G,\alpha}) = 1$. -/
noncomputable def ggdcDimension [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) : ℝ :=
  (existsUnique_perronRoot_ggdcWeightMatrix_eq_one hG).choose

/-- Spectral root characterization of the critical dimension:
`perronRoot (ggdcWeightMatrix adj t (ggdcDimension hG)) = 1`. -/
theorem perronRoot_ggdcWeightMatrix_ggdcDimension [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    perronRoot (ggdcWeightMatrix adj t (ggdcDimension hG)) = 1 :=
  (existsUnique_perronRoot_ggdcWeightMatrix_eq_one hG).choose_spec.1

/-- Uniqueness characterization: any `α` with `perronRoot (ggdcWeightMatrix adj t α) = 1`
equals `ggdcDimension hG`. -/
theorem eq_ggdcDimension_of_perronRoot_eq_one [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) {α : ℝ}
    (hα : perronRoot (ggdcWeightMatrix adj t α) = 1) :
    α = ggdcDimension hG :=
  (existsUnique_perronRoot_ggdcWeightMatrix_eq_one hG).choose_spec.2 α hα

/-- Equivalence `perronRoot (ggdcWeightMatrix adj t α) = 1 ↔ α = ggdcDimension hG`. -/
theorem perronRoot_ggdcWeightMatrix_eq_one_iff [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) (α : ℝ) :
    perronRoot (ggdcWeightMatrix adj t α) = 1 ↔ α = ggdcDimension hG :=
  ⟨eq_ggdcDimension_of_perronRoot_eq_one hG,
    fun h ↦ h ▸ perronRoot_ggdcWeightMatrix_ggdcDimension hG⟩

/-- Nonnegativity of the critical GGDC dimension: `0 ≤ ggdcDimension hG`. -/
theorem ggdcDimension_nonneg [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    0 ≤ ggdcDimension hG := by
  by_contra hlt
  push Not at hlt
  have h1 := (strictAnti_perronRoot_ggdcWeightMatrix hG) hlt
  dsimp only at h1
  rw [perronRoot_ggdcWeightMatrix_ggdcDimension hG] at h1
  linarith [perronRoot_ggdcWeightMatrix_zero_ge_one hG]

/-- Ambient dimension upper bound: `ggdcDimension hG ≤ Module.finrank ℝ E`. -/
theorem ggdcDimension_le_finrank [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    ggdcDimension hG ≤ Module.finrank ℝ E := by
  by_contra hlt
  push Not at hlt
  have h1 := (strictAnti_perronRoot_ggdcWeightMatrix hG) hlt
  dsimp only at h1
  rw [perronRoot_ggdcWeightMatrix_ggdcDimension hG] at h1
  linarith [perronRoot_ggdcWeightMatrix_finrank_le_one hG]

/-- Constant-ratio specialization: when every edge `(i, j)` carries ratio `c > 0`,
`perronRoot (ggdcWeightMatrix adj t β) = c ^ β * perronRoot (ggdcWeightMatrix adj (fun _ _ ↦ 1) 0)`.
Here `ggdcWeightMatrix adj (fun _ _ ↦ 1) 0` is the unweighted `{0, 1}` adjacency matrix of `adj`. -/
theorem perronRoot_ggdcWeightMatrix_const [Fintype V]
    (adj : V → V → Prop) {t : V → V → ℝ} {c : ℝ} (hc : 0 < c)
    (ht : ∀ i j : V, adj i j → t i j = c) (β : ℝ) :
    perronRoot (ggdcWeightMatrix adj t β) =
      c ^ β * perronRoot (ggdcWeightMatrix adj (fun _ _ ↦ (1 : ℝ)) 0) := by
  classical
  have hmat : ggdcWeightMatrix adj t β =
      c ^ β • ggdcWeightMatrix adj (fun _ _ ↦ (1 : ℝ)) 0 := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, ggdcWeightMatrix_apply, ggdcWeightMatrix_apply]
    split_ifs with hij
    · rw [ht i j hij, Real.rpow_zero, mul_one]
    · rw [mul_zero]
  rw [hmat, perronRoot_smul_of_nonneg (Real.rpow_nonneg hc.le β)]

end WeightMatrixSpectral

/-! ### 2. Upper Hausdorff dimension bound -/

section UpperBound

variable {V : Type*}

private lemma isDirectedPath_prefix {adj : V → V → Prop} {σ : List V}
    (hσ : IsDirectedPath adj σ) {k : ℕ} (hk : 1 ≤ k) :
    IsDirectedPath adj (σ.take k) := by
  refine ⟨?_, hσ.isChain.take k⟩
  intro hnil
  have hlen := congrArg List.length hnil
  rw [List.length_take, List.length_nil] at hlen
  have hpos := List.length_pos_of_ne_nil hσ.ne_nil
  omega

private lemma ggdcAttractorUnion_eq_biUnion_step [Finite V]
    {E : Type*} [MetricSpace E] [CompleteSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) (i : V) (p : ℕ) :
    (ggdcAttractor hG i : Set E) =
      ⋃ σ : {σ : List V // σ.length = p + 1 ∧ σ.head? = some i ∧ IsDirectedPath adj σ},
        ggdcPathCompose T σ.1 '' (ggdcAttractor hG (σ.1.getLast σ.2.2.2.ne_nil) : Set E) := by
  induction p generalizing i with
  | zero =>
    ext x
    simp only [zero_add, mem_iUnion, Subtype.exists]
    constructor
    · intro hx
      exact ⟨[i], ⟨rfl, rfl, isDirectedPath_singleton adj i⟩, x, hx, rfl⟩
    · rintro ⟨σ, ⟨hlen, hhead, hpath⟩, y, hy, rfl⟩
      rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simpa using hy
  | succ p ih =>
    ext x
    conv_lhs => rw [ggdcAttractor_eq_biUnion hG i]
    simp only [mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨j, hij, z, hz, rfl⟩
      have hzx := hz
      rw [ih j] at hzx
      simp only [mem_iUnion, Subtype.exists] at hzx
      obtain ⟨σ, ⟨hlen, hhead, hpath⟩, y, hy, rfl⟩ := hzx
      have hne := hpath.ne_nil
      have hhead_eq : σ.head hne = j := by
        cases σ with
        | nil => exact absurd rfl hne
        | cons a _ =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          exact hhead
      refine ⟨i :: σ, ⟨by simp [hlen], rfl, hpath.cons (hhead_eq ▸ hij)⟩, y, ?_, ?_⟩
      · simpa [List.getLast_cons hne] using hy
      · cases σ with
        | nil => exact absurd rfl hne
        | cons a _ =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          rfl
    · rintro ⟨σ, ⟨hlen, hhead, hpath⟩, y, hy, rfl⟩
      cases σ with
      | nil => exact absurd rfl hpath.ne_nil
      | cons a t' =>
        cases t' with
        | nil => simp at hlen
        | cons j u =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          refine ⟨j, hpath.head_adj, ggdcPathCompose T (j :: u) y, ?_, rfl⟩
          rw [ih j]
          simp only [mem_iUnion, Subtype.exists]
          exact ⟨j :: u, ⟨by simpa using hlen, rfl, hpath.tail⟩, y, hy, rfl⟩

/-- Factorization of `ggdcPathCompose` along a nonempty prefix `σ` and tail vertices `u`. -/
lemma ggdcPathCompose_append_tail {E : Type*} (T : V → V → E → E) :
    ∀ (σ u : List V) (hσ : σ ≠ []),
      ggdcPathCompose T (σ ++ u) =
        ggdcPathCompose T σ ∘ ggdcPathCompose T (σ.getLast hσ :: u)
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | a :: b :: s, u, _ => by
    have ih := ggdcPathCompose_append_tail T (b :: s) u (List.cons_ne_nil _ _)
    change T a b ∘ ggdcPathCompose T ((b :: s) ++ u) =
      (T a b ∘ ggdcPathCompose T (b :: s)) ∘
        ggdcPathCompose T ((b :: s).getLast (List.cons_ne_nil _ _) :: u)
    cases hsu : (b :: s) ++ u with
    | nil =>
      exfalso
      have hlen := congrArg List.length hsu
      simp at hlen
    | cons c r =>
      have hc : c = b := by cases u <;> simp_all
      subst hc
      rw [← hsu, ih, Function.comp_assoc]

private lemma mem_ggdcAttractor_step_choice [Finite V]
    {E : Type*} [MetricSpace E] [CompleteSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) {m : ℕ} {θ : E}
    {σ : List V} (hσ : IsDirectedPath adj σ)
    (hmem : θ ∈ ggdcPathCompose T σ '' (ggdcAttractor hG (σ.getLast hσ.ne_nil) : Set E)) :
    ∃ u : List V, u.length = m ∧ IsDirectedPath adj (σ.getLast hσ.ne_nil :: u) ∧
      IsDirectedPath adj (σ ++ u) ∧
      θ ∈ ggdcPathCompose T (σ ++ u) ''
        (ggdcAttractor hG ((σ ++ u).getLast (List.append_ne_nil_of_left_ne_nil hσ.ne_nil u)) :
          Set E) := by
  obtain ⟨y, hyK, rfl⟩ := hmem
  let i := σ.getLast hσ.ne_nil
  have hy_step := hyK
  rw [ggdcAttractorUnion_eq_biUnion_step hG i m] at hy_step
  rcases mem_iUnion.mp hy_step with ⟨⟨τ, hlen, hhead, hτ⟩, z, hzK, hzy⟩
  cases τ with
  | nil => exact absurd rfl hτ.ne_nil
  | cons a u =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hulen : u.length = m := by simpa using hlen
    have hpath_app : IsDirectedPath adj (σ ++ u) := by
      refine ⟨List.append_ne_nil_of_left_ne_nil hσ.ne_nil u, ?_⟩
      cases u with
      | nil => simpa using hσ.isChain
      | cons v u' =>
        have htail : IsDirectedPath adj (v :: u') := hτ.tail
        refine List.IsChain.append hσ.isChain htail.isChain fun x hx w hw ↦ ?_
        rw [List.getLast?_eq_some_getLast hσ.ne_nil, Option.mem_some_iff] at hx
        rw [List.head?_cons, Option.mem_some_iff] at hw
        exact hx ▸ hw ▸ hτ.head_adj
    have hlast_eq : (σ ++ u).getLast (List.append_ne_nil_of_left_ne_nil hσ.ne_nil u) =
        (i :: u).getLast (List.cons_ne_nil i u) := by
      cases u with
      | nil => simp [i]
      | cons v u' => simp
    refine ⟨u, hulen, hτ, hpath_app, z, hlast_eq ▸ hzK, ?_⟩
    rw [ggdcPathCompose_append_tail T σ u hσ.ne_nil, Function.comp_apply, hzy]

/-- Multiplicative factorization of `ggdcPathRatio` along a nonempty prefix `σ` and tail `u`. -/
lemma ggdcPathRatio_append_tail (t : V → V → ℝ) :
    ∀ (σ u : List V) (hσ : σ ≠ []),
      ggdcPathRatio t (σ ++ u) = ggdcPathRatio t σ * ggdcPathRatio t (σ.getLast hσ :: u)
  | [], _, h => absurd rfl h
  | [_], u, _ => by simp
  | a :: b :: s, u, _ => by
    have ih := ggdcPathRatio_append_tail t (b :: s) u (List.cons_ne_nil _ _)
    change ggdcPathRatio t (a :: ((b :: s) ++ u)) =
      ggdcPathRatio t (a :: b :: s) * ggdcPathRatio t ((b :: s).getLast (List.cons_ne_nil _ _) :: u)
    cases hsu : (b :: s) ++ u with
    | nil =>
      exfalso
      have hlen := congrArg List.length hsu
      simp at hlen
    | cons c r =>
      have hc : c = b := by
        cases u <;> simp_all
      subst hc
      rw [ggdcPathRatio_cons_cons, ggdcPathRatio_cons_cons, ← hsu, ih, mul_assoc]

private lemma ggdcAttractorUnion_upper_step [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) {s : ℝ≥0} (hs : 0 < s)
    (hs_gt : ggdcDimension hG < s) :
    dimH (ggdcAttractorUnion hG) ≤ s := by
  classical
  let A := ggdcWeightMatrix adj t (s : ℝ)
  have hA_nn : ∀ i j, 0 ≤ A i j := fun i j ↦
    ggdcWeightMatrix_nonneg (fun _ _ h ↦ (hG.ratio_pos h).le) (s : ℝ) i j
  have hroot_lt : perronRoot A < 1 := by
    have hlt := (strictAnti_perronRoot_ggdcWeightMatrix hG) hs_gt
    dsimp only at hlt
    rwa [perronRoot_ggdcWeightMatrix_ggdcDimension hG] at hlt
  obtain ⟨C, _, r, hr_mem, hdec_mat⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hroot_lt
  have htend : Tendsto (fun m : ℕ ↦ (Fintype.card V : ℝ) * (C * r ^ m)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr_mem.1.le hr_mem.2
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (Fintype.card V : ℝ))).mul (tendsto_const_nhds.mul hpow)
  obtain ⟨m₀, hm₀⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  let m : ℕ := max m₀ 1
  have hm1 : 1 ≤ m := le_max_right m₀ 1
  have hrow_lt : ∀ i : V, ∑ j : V, (A ^ m) i j < 1 := fun i ↦ by
    have hsum_le : ∑ j : V, (A ^ m) i j ≤ (Fintype.card V : ℝ) * (C * r ^ m) :=
      (Finset.sum_le_sum fun j _ ↦
        (le_abs_self ((A ^ m) i j)).trans (hdec_mat m i j)).trans_eq (by simp)
    have hpow_le : r ^ m ≤ r ^ m₀ :=
      pow_le_pow_of_le_one hr_mem.1.le hr_mem.2.le (le_max_left m₀ 1)
    have hC_nn : 0 ≤ C := by
      have h0 := hdec_mat 0 i i
      simp only [pow_zero, Matrix.one_apply_eq, abs_one, mul_one] at h0
      linarith
    have hm_le : (Fintype.card V : ℝ) * (C * r ^ m) ≤ (Fintype.card V : ℝ) * (C * r ^ m₀) := by
      gcongr
    exact hsum_le.trans_lt (hm_le.trans_lt hm₀)
  let Idx : Type _ := {σ : List V // 1 ≤ σ.length ∧ IsDirectedPath adj σ}
  have _ : Countable Idx := Subtype.countable
  let B : Idx → Set E := fun σ ↦
    ggdcPathCompose T σ.1 '' (ggdcAttractor hG (σ.1.getLast σ.2.2.ne_nil) : Set E)
  let next : Idx → Set Idx := fun σ ↦
    {τ : Idx | ∃ (u : List V), u.length = m ∧ IsDirectedPath adj (σ.1.getLast σ.2.2.ne_nil :: u) ∧
      τ.1 = σ.1 ++ u}
  let d_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : V ↦ Metric.diam (J i))
  have hd_nn : 0 ≤ d_max :=
    Metric.diam_nonneg.trans
      (Finset.le_sup' (fun i : V ↦ Metric.diam (J i)) (Finset.mem_univ (Classical.arbitrary V)))
  let weight : Idx → ℝ≥0∞ := fun σ ↦ ENNReal.ofReal (ggdcPathRatio t σ.1 * d_max)
  obtain ⟨Cg, hCg_pos, rg, hrg_mem, hdec_path⟩ := hG.exists_pathRatio_decay
  have hcov : IsSelfSimilarCovering next B (ggdcAttractorUnion hG) := by
    intro θ hθ
    rw [mem_ggdcAttractorUnion_iff] at hθ
    obtain ⟨i₀, hi₀⟩ := hθ
    let State := {σ : Idx //
      θ ∈ ggdcPathCompose T σ.1 '' (ggdcAttractor hG (σ.1.getLast σ.2.2.ne_nil) : Set E)}
    have hstep_state : ∀ st : State, ∃ st' : State, st'.1 ∈ next st.1 ∧
        st'.1.1.length = st.1.1.length + m := fun st ↦ by
      obtain ⟨u, hulen, hu_path, happ_path, hmem'⟩ :=
        mem_ggdcAttractor_step_choice hG (m := m) st.1.2.2 st.2
      let σ' : Idx := ⟨st.1.1 ++ u, by rw [List.length_append]; omega, happ_path⟩
      refine ⟨⟨σ', hmem'⟩, ⟨u, hulen, hu_path, rfl⟩, by simp [σ', hulen]⟩
    let s₀ : State :=
      ⟨⟨[i₀], le_rfl, isDirectedPath_singleton adj i₀⟩,
        ⟨θ, hi₀, rfl⟩⟩
    let seq : ℕ → State := Nat.rec s₀ fun _ cur ↦ (hstep_state cur).choose
    let α : ℕ → Idx := fun k ↦ (seq k).1
    have hα_adm : IsAdmissibleSeq next α := fun k ↦ (hstep_state (seq k)).choose_spec.1
    have hα_len : ∀ k : ℕ, (α k).1.length = k * m + 1 := fun k ↦ by
      induction k with
      | zero => simp [α, seq, s₀]
      | succ k ih =>
        have hlen := (hstep_state (seq k)).choose_spec.2
        change (α (k + 1)).1.length = (k + 1) * m + 1
        rw [hlen, ih]
        ring
    have hdiam_le : ∀ k : ℕ, Metric.diam (B (α k)) ≤ (Cg * rg ^ (k * m)) * d_max := fun k ↦ by
      let σk := (α k).1
      have hpath_k := (α k).2.2
      let j := σk.getLast hpath_k.ne_nil
      have hsim := isSimilarity_ggdcPathCompose (fun _ _ h ↦ hG.isSimilarity h) hpath_k
      have hdiam_J : Metric.diam (ggdcAttractor hG j : Set E) ≤ d_max :=
        (Metric.diam_mono (ggdcAttractor_subset hG j) (hG.isCompact j).isBounded).trans
          (Finset.le_sup' (fun v : V ↦ Metric.diam (J v)) (Finset.mem_univ j))
      calc Metric.diam (B (α k))
          = ggdcPathRatio t σk * Metric.diam (ggdcAttractor hG j : Set E) := hsim.diam_image _
        _ ≤ (Cg * rg ^ (σk.length - 1)) * d_max :=
            mul_le_mul (hdec_path hpath_k) hdiam_J Metric.diam_nonneg
              (mul_nonneg hCg_pos.le (pow_nonneg hrg_mem.1.le _))
        _ = (Cg * rg ^ (k * m)) * d_max := by rw [hα_len k, Nat.add_sub_cancel]
    have htend0 : Tendsto (fun k : ℕ ↦ Metric.diam (B (α k))) atTop (𝓝 0) := by
      have hpow_rg : Tendsto (fun k : ℕ ↦ (rg ^ m) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hrg_mem.1.le m)
          (pow_lt_one₀ hrg_mem.1.le hrg_mem.2 (by omega))
      have hbound : Tendsto (fun k : ℕ ↦ (Cg * d_max) * (rg ^ m) ^ k) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hpow_rg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Eventually.of_forall fun _ ↦ Metric.diam_nonneg)
        (Eventually.of_forall fun k ↦ ?_)
      have heq : (Cg * rg ^ (k * m)) * d_max = (Cg * d_max) * (rg ^ m) ^ k := by
        rw [mul_comm k m, pow_mul]; ring
      exact (hdiam_le k).trans_eq heq
    have hθ_mem_iInter : θ ∈ ⋂ k, B (α k) := mem_iInter.mpr fun k ↦ (seq k).2
    have hsub_single : ⋂ k, B (α k) ⊆ {θ} := fun x hx ↦ by
      rw [mem_singleton_iff]
      refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 fun k ↦ ?_
      have hbd_k : Bornology.IsBounded (B (α k)) :=
        ((ggdcAttractor hG _).isCompact.image
          (isSimilarity_ggdcPathCompose (fun _ _ h ↦ hG.isSimilarity h)
            (α k).2.2).continuous).isBounded
      exact Metric.dist_le_diam_of_mem hbd_k (mem_iInter.mp hx k) (mem_iInter.mp hθ_mem_iInter k)
    refine ⟨α, hα_adm, htend0,
      Set.Subset.antisymm hsub_single (singleton_subset_iff.mpr hθ_mem_iInter)⟩
  refine MeasureTheory.dimH_le_of_isSelfSimilarCovering_weight hcov hs (r := weight) ?_ ?_ ?_
  · intro σ
    have hpath := σ.2.2
    let j := σ.1.getLast hpath.ne_nil
    have hsim := isSimilarity_ggdcPathCompose (fun _ _ h ↦ hG.isSimilarity h) hpath
    have hbd_B : Bornology.IsBounded (B σ) :=
      ((ggdcAttractor hG j).isCompact.image hsim.continuous).isBounded
    have hed_B : Metric.ediam (B σ) = ENNReal.ofReal (Metric.diam (B σ)) :=
      (ENNReal.ofReal_toReal hbd_B.ediam_ne_top).symm
    rw [hed_B]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show Metric.diam (B σ) = ggdcPathRatio t σ.1 * Metric.diam (ggdcAttractor hG j : Set E)
      from hsim.diam_image _]
    exact mul_le_mul_of_nonneg_left
      ((Metric.diam_mono (ggdcAttractor_subset hG j) (hG.isCompact j).isBounded).trans
        (Finset.le_sup' (fun v : V ↦ Metric.diam (J v)) (Finset.mem_univ j)))
      (ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h) hpath).le
  · intro σ
    exact ENNReal.ofReal_ne_top
  · intro σ
    have hratio_σ : 0 ≤ ggdcPathRatio t σ.1 :=
      (ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h) σ.2.2).le
    let Ffin : Finset Idx :=
      ((Finset.univ : Finset (Fin (m + 1) → V)).filter fun f ↦
          f 0 = σ.1.getLast σ.2.2.ne_nil ∧ IsDirectedPath adj (List.ofFn f)).attach.map
        { toFun := fun f ↦
            ⟨σ.1 ++ (List.ofFn f.1).tail,
              Nat.le_trans σ.2.1 (by simp),
              by
                have htail_eq : f.1 0 :: (List.ofFn f.1).tail = List.ofFn f.1 := by
                  simp [List.ofFn_succ]
                obtain ⟨h0, hfp⟩ := (Finset.mem_filter.mp f.2).2
                have hfp' :
                    IsDirectedPath adj (σ.1.getLast σ.2.2.ne_nil :: (List.ofFn f.1).tail) := by
                  rw [← htail_eq, h0] at hfp
                  exact hfp
                cases ht : (List.ofFn f.1).tail with
                | nil => simpa using σ.2.2
                | cons v r =>
                  rw [ht] at hfp'
                  refine ⟨List.append_ne_nil_of_left_ne_nil σ.2.2.ne_nil _, ?_⟩
                  refine List.IsChain.append σ.2.2.isChain hfp'.tail.isChain fun x hx y hy ↦ ?_
                  rw [List.getLast?_eq_some_getLast σ.2.2.ne_nil, Option.mem_some_iff] at hx
                  rw [List.head?_cons, Option.mem_some_iff] at hy
                  exact hx ▸ hy ▸ hfp'.head_adj⟩
          inj' := fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq ↦ by
            have happ := List.append_cancel_left (Subtype.mk.inj heq)
            have h01 : f₁ 0 = σ.1.getLast σ.2.2.ne_nil := (Finset.mem_filter.mp hf₁).2.1
            have h02 : f₂ 0 = σ.1.getLast σ.2.2.ne_nil := (Finset.mem_filter.mp hf₂).2.1
            have hlist : List.ofFn f₁ = List.ofFn f₂ := by
              have h1 : List.ofFn f₁ = f₁ 0 :: (List.ofFn f₁).tail := by simp [List.ofFn_succ]
              have h2 : List.ofFn f₂ = f₂ 0 :: (List.ofFn f₂).tail := by simp [List.ofFn_succ]
              rw [h1, h2, h01, h02, happ]
            exact Subtype.ext (List.ofFn_injective hlist) }
    have hF_set : (Ffin : Set Idx) = next σ := by
      ext τ
      simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_filter, Finset.mem_univ, Ffin, next, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨f, ⟨h0, hfp⟩, hτ⟩
        refine ⟨(List.ofFn f).tail, by simp, ?_, ?_⟩
        · have h1 : f 0 :: (List.ofFn f).tail = List.ofFn f := by simp [List.ofFn_succ]
          rw [← h1, h0] at hfp
          exact hfp
        · exact (congrArg Subtype.val hτ).symm
      · rintro ⟨u, hu_len, hu_path, hτ_eq⟩
        let g : Fin (m + 1) → V := fun i ↦
          (σ.1.getLast σ.2.2.ne_nil :: u)[i.1]'(by
            simp only [List.length_cons, hu_len]; exact i.isLt)
        have hg_list : List.ofFn g = σ.1.getLast σ.2.2.ne_nil :: u := by
          refine List.ext_getElem (by simp [hu_len]) fun k hk1 hk2 ↦ ?_
          simp only [List.getElem_ofFn, g]
        refine ⟨g, ⟨rfl, hg_list ▸ hu_path⟩, Subtype.ext ?_⟩
        change σ.1 ++ (List.ofFn g).tail = τ.1
        rw [hg_list]
        exact hτ_eq.symm
    have htsum_fin : (∑' τ : next σ, weight τ.1 ^ (s : ℝ)) =
        ∑ τ ∈ Ffin, weight τ ^ (s : ℝ) := by
      rw [← hF_set, tsum_subtype (Ffin : Set Idx) (fun τ ↦ weight τ ^ (s : ℝ)),
        tsum_eq_sum (s := Ffin)]
      · refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        rw [Set.indicator_of_mem (Finset.mem_coe.mpr hτ)]
      · intro τ hτ
        rw [Set.indicator_of_notMem (by simpa using hτ)]
    rw [htsum_fin]
    have hpow_term : ∀ τ ∈ Ffin, weight τ ^ (s : ℝ) =
        ENNReal.ofReal ((ggdcPathRatio t τ.1 * d_max) ^ (s : ℝ)) := fun τ _ ↦ by
      have hnn : 0 ≤ ggdcPathRatio t τ.1 * d_max :=
        mul_nonneg (ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h) τ.2.2).le hd_nn
      exact ENNReal.ofReal_rpow_of_nonneg hnn s.coe_nonneg
    have hpow_σ : weight σ ^ (s : ℝ) =
        ENNReal.ofReal ((ggdcPathRatio t σ.1 * d_max) ^ (s : ℝ)) :=
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hratio_σ hd_nn) s.coe_nonneg
    rw [Finset.sum_congr rfl hpow_term,
      ← ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦ Real.rpow_nonneg
        (mul_nonneg (ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h) τ.2.2).le hd_nn) _),
      hpow_σ]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_real : ∑ τ ∈ Ffin, (ggdcPathRatio t τ.1 * d_max) ^ (s : ℝ) =
        (ggdcPathRatio t σ.1 * d_max) ^ (s : ℝ) *
          ∑ j : V, (A ^ m) (σ.1.getLast σ.2.2.ne_nil) j := by
      rw [Finset.sum_map]
      have hatt : ∑ f ∈ ((Finset.univ : Finset (Fin (m + 1) → V)).filter fun f ↦
            f 0 = σ.1.getLast σ.2.2.ne_nil ∧ IsDirectedPath adj (List.ofFn f)).attach,
            (ggdcPathRatio t (σ.1 ++ (List.ofFn f.1).tail) * d_max) ^ (s : ℝ) =
          ∑ f ∈ (Finset.univ : Finset (Fin (m + 1) → V)).filter (fun f ↦
            f 0 = σ.1.getLast σ.2.2.ne_nil ∧ IsDirectedPath adj (List.ofFn f)),
            (ggdcPathRatio t (σ.1 ++ (List.ofFn f).tail) * d_max) ^ (s : ℝ) :=
        Finset.sum_attach _
          (fun f ↦ (ggdcPathRatio t (σ.1 ++ (List.ofFn f).tail) * d_max) ^ (s : ℝ))
      change ∑ f ∈ ((Finset.univ : Finset (Fin (m + 1) → V)).filter fun f ↦
            f 0 = σ.1.getLast σ.2.2.ne_nil ∧ IsDirectedPath adj (List.ofFn f)).attach,
            (ggdcPathRatio t (σ.1 ++ (List.ofFn f.1).tail) * d_max) ^ (s : ℝ) = _
      rw [hatt]
      have hrewrite :
          ∑ f ∈ (Finset.univ : Finset (Fin (m + 1) → V)).filter (fun f ↦
            f 0 = σ.1.getLast σ.2.2.ne_nil ∧ IsDirectedPath adj (List.ofFn f)),
            (ggdcPathRatio t (σ.1 ++ (List.ofFn f).tail) * d_max) ^ (s : ℝ) =
          (ggdcPathRatio t σ.1 * d_max) ^ (s : ℝ) *
            ∑ j : V, ∑ f ∈ (Finset.univ : Finset (Fin (m + 1) → V)).filter (fun f ↦
              f 0 = σ.1.getLast σ.2.2.ne_nil ∧ f ⟨m, Nat.lt_succ_self m⟩ = j ∧
                IsDirectedPath adj (List.ofFn f)),
              ggdcPathRatio t (List.ofFn f) ^ (s : ℝ) := by
        rw [Finset.mul_sum]
        have hfib : ((Finset.univ : Finset (Fin (m + 1) → V)).filter fun f ↦
            f 0 = σ.1.getLast σ.2.2.ne_nil ∧ IsDirectedPath adj (List.ofFn f)) =
            Finset.univ.biUnion fun j : V ↦
              (Finset.univ : Finset (Fin (m + 1) → V)).filter fun f ↦
                f 0 = σ.1.getLast σ.2.2.ne_nil ∧ f ⟨m, Nat.lt_succ_self m⟩ = j ∧
                  IsDirectedPath adj (List.ofFn f) := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          exact ⟨fun ⟨h0, hp⟩ ↦ ⟨f ⟨m, Nat.lt_succ_self m⟩, h0, rfl, hp⟩,
            fun ⟨_, h0, _, hp⟩ ↦ ⟨h0, hp⟩⟩
        rw [hfib, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f hf ↦ ?_
          obtain ⟨h0, _, hfp⟩ := (Finset.mem_filter.mp hf).2
          have htail : σ.1.getLast σ.2.2.ne_nil :: (List.ofFn f).tail = List.ofFn f := by
            rw [← h0]; simp [List.ofFn_succ]
          rw [ggdcPathRatio_append_tail t σ.1 (List.ofFn f).tail σ.2.2.ne_nil, htail]
          have hnn_s : 0 ≤ ggdcPathRatio t σ.1 :=
            (ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h) σ.2.2).le
          have hnn_f : 0 ≤ ggdcPathRatio t (List.ofFn f) :=
            (ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h) hfp).le
          rw [show ggdcPathRatio t σ.1 * ggdcPathRatio t (List.ofFn f) * d_max =
              (ggdcPathRatio t σ.1 * d_max) * ggdcPathRatio t (List.ofFn f) by ring,
            Real.mul_rpow (mul_nonneg hnn_s hd_nn) hnn_f]
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro f hf₁ hf₂
          exact hne (((Finset.mem_filter.mp hf₁).2.2.1).symm.trans (Finset.mem_filter.mp hf₂).2.2.1)
      rw [hrewrite]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (ggdcWeightMatrix_pow_eq_sum adj (fun _ _ h ↦ (hG.ratio_pos h).le) (s : ℝ) m
        (σ.1.getLast σ.2.2.ne_nil) j).symm
    rw [hsum_real]
    exact mul_le_of_le_one_right
      (Real.rpow_nonneg (mul_nonneg hratio_σ hd_nn) _)
      (hrow_lt (σ.1.getLast σ.2.2.ne_nil)).le

/-- **Mauldin–Williams Upper Hausdorff Dimension Bound**:
$\dim_{\mathrm{H}}(K) \le \alpha$, where $\alpha = \mathrm{ggdcDimension}\ hG$. -/
theorem dimH_ggdcAttractorUnion_le [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    dimH (ggdcAttractorUnion hG) ≤ ENNReal.ofReal (ggdcDimension hG) := by
  classical
  by_cases hE0 : Module.finrank ℝ E = 0
  · have _ : Subsingleton E := Module.finrank_zero_iff.mp hE0
    rw [dimH_subsingleton Set.subsingleton_of_subsingleton]
    exact zero_le
  have hle_all : ∀ s : ℝ≥0, ggdcDimension hG < s → dimH (ggdcAttractorUnion hG) ≤ s := by
    intro s hs
    have hs_pos : 0 < s := NNReal.coe_pos.mp ((ggdcDimension_nonneg hG).trans_lt hs)
    exact ggdcAttractorUnion_upper_step hG hs_pos hs
  by_contra! hlt
  let d := ggdcDimension hG
  have hd_nn : 0 ≤ d := ggdcDimension_nonneg hG
  by_cases htop : dimH (ggdcAttractorUnion hG) = ⊤
  · have hbad := hle_all (d.toNNReal + 1) (by
      rw [NNReal.coe_add, Real.coe_toNNReal d hd_nn, NNReal.coe_one]
      linarith)
    rw [htop] at hbad
    exact (ENNReal.coe_lt_top (r := d.toNNReal + 1)).ne (le_antisymm le_top hbad)
  · have hd_lt : d < (dimH (ggdcAttractorUnion hG)).toReal := by
      rwa [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd_nn] at hlt
    let s₀ : ℝ := (d + (dimH (ggdcAttractorUnion hG)).toReal) / 2
    have hs₀_gt : d < s₀ := by dsimp [s₀]; linarith
    have hs₀_lt : s₀ < (dimH (ggdcAttractorUnion hG)).toReal := by dsimp [s₀]; linarith
    have hs₀_nn : 0 ≤ s₀ := hd_nn.trans hs₀_gt.le
    have hbad := hle_all s₀.toNNReal (by rwa [Real.coe_toNNReal s₀ hs₀_nn])
    have hbad_real : (dimH (ggdcAttractorUnion hG)).toReal ≤ s₀ := by
      have hbad' : dimH (ggdcAttractorUnion hG) ≤ ENNReal.ofReal s₀ := by
        simpa [ENNReal.ofReal, hs₀_nn] using hbad
      rw [← ENNReal.ofReal_toReal htop] at hbad'
      exact (ENNReal.ofReal_le_ofReal_iff hs₀_nn).mp hbad'
    linarith

end UpperBound

end Dynamics

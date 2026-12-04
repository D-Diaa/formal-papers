/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.LinearAlgebra.Matrix.Rigidity
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.FieldTheory.Finiteness
import PaperLib.InformationTheory.Coding.GilbertVarshamov

/-!
# Friedman's Subspace-Packing Rigidity Lower Bound for Linear Codes

This module formalizes Friedman's (1993) subspace-packing lower bound on the Valiant matrix
rigidity of generator matrices of good linear error-correcting codes over finite fields. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.InformationTheory.Coding.rpow_div_mul_le_hammingBallVolume`: polynomial lower bound
  `((N : ℝ) * ((q : ℝ) - 1) / (t : ℝ)) ^ t ≤ (TauCeti.hammingBallVolume q N t : ℝ)` for
  `2 ≤ q` and `1 ≤ t ≤ N`.
* `PaperLib.InformationTheory.Coding.mul_le_mul_rigidity_of_forall_hammingNorm_vecMul`:
  Friedman's core subspace-packing rigidity inequality `(r' + 1) * d ≤ 2 * t * A.rigidity r`.
* `PaperLib.InformationTheory.Coding.le_rigidity_of_forall_hammingNorm_vecMul`,
  `PaperLib.InformationTheory.Coding.le_rigidity_of_forall_hammingNorm_vecMul_of_logb_le`:
  explicit logarithmic rigidity lower bound for `1 ≤ r` and `4 * r ≤ Fintype.card ι`.
* `PaperLib.InformationTheory.Coding.le_rigidity_of_isGeneratorMatrix`,
  `PaperLib.InformationTheory.Coding.le_rigidity_transpose_of_isGeneratorMatrix`,
  `PaperLib.InformationTheory.Coding.le_rigidity_of_goodLinearCode`: rigidity lower bounds for
  generator matrices (and their transposes) of linear codes with linear minimum distance.
* `PaperLib.InformationTheory.Coding.exists_linearCode_generatorMatrix_rigidity`: explicit
  existence of `[5 * n, n, ≥ ⌈n / 8⌉]_q` linear codes via the linear Varshamov–Gilbert bound
  whose generator matrices satisfy Friedman's rigidity lower bound.

## References

* J. Friedman, *A note on matrix rigidity*, Combinatorica **13** (1993), no. 2, 235–239,
  `doi:10.1007/BF01303207`.
* S. V. Lokam, *Complexity lower bounds using linear algebra*, Foundations and Trends in
  Theoretical Computer Science **4** (2009), no. 1–2, 1–155, `doi:10.1561/0400000011`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library **16**, North-Holland, Amsterdam, 1977, `ISBN 0-444-85193-3`,
  `Zbl 0369.94008`.
* R. M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511808968`, `ISBN 0-521-84504-1`, `Zbl 1092.94001`.

## Tags

matrix rigidity, linear code, generator matrix, Hamming ball volume, sphere-packing bound,
Varshamov–Gilbert bound
-/

public section

open scoped Matrix

namespace PaperLib.InformationTheory.Coding

/-! ### 1. Hamming ball volume polynomial lower bound -/

/-- **Polynomial lower bound on the `q`-ary Hamming ball volume**: for `2 ≤ q` and `1 ≤ t ≤ N`,
`((N : ℝ) * ((q : ℝ) - 1) / (t : ℝ)) ^ t ≤ (TauCeti.hammingBallVolume q N t : ℝ)`. -/
theorem rpow_div_mul_le_hammingBallVolume {q N t : ℕ} (hq : 2 ≤ q) (ht1 : 1 ≤ t)
    (htN : t ≤ N) :
    ((N : ℝ) * ((q : ℝ) - 1) / (t : ℝ)) ^ t ≤ (TauCeti.hammingBallVolume q N t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hN_div_t_le : ((N : ℝ) / (t : ℝ)) ^ t ≤ (N.choose t : ℝ) := by
    have hprod_le :
        ∏ _j ∈ Finset.range t, ((N : ℝ) / (t : ℝ)) ≤
          ∏ j ∈ Finset.range t, ((N - j : ℕ) : ℝ) / ((t - j : ℕ) : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
      have hj_lt : j < t := Finset.mem_range.mp hj
      have htj_pos : (0 : ℝ) < ((t - j : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hj_lt
      rw [div_le_div_iff₀ ht_pos htj_pos]
      have hnat : N * (t - j) ≤ (N - j) * t := by
        zify [hj_lt.le, hj_lt.le.trans htN]
        nlinarith
      exact_mod_cast hnat
    have hpow_eq :
        ((N : ℝ) / (t : ℝ)) ^ t = ∏ _j ∈ Finset.range t, ((N : ℝ) / (t : ℝ)) := by
      rw [Finset.prod_const, Finset.card_range]
    have hdesc : ∏ j ∈ Finset.range t, ((N - j : ℕ) : ℝ) = (N.descFactorial t : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      rfl
    have hfac : ∏ j ∈ Finset.range t, ((t - j : ℕ) : ℝ) = (t.factorial : ℝ) := by
      have h := Nat.descFactorial_self t
      rw [Nat.descFactorial_eq_prod_range] at h
      rw [← h]
      push_cast
      rfl
    have hchoose : (N.descFactorial t : ℝ) / (t.factorial : ℝ) = (N.choose t : ℝ) := by
      have hfac_ne : (t.factorial : ℝ) ≠ 0 := by positivity
      rw [div_eq_iff hfac_ne]
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N t).trans (mul_comm _ _)
    rw [hpow_eq]
    calc ∏ _j ∈ Finset.range t, ((N : ℝ) / (t : ℝ))
        ≤ ∏ j ∈ Finset.range t, ((N - j : ℕ) : ℝ) / ((t - j : ℕ) : ℝ) := hprod_le
      _ = (∏ j ∈ Finset.range t, ((N - j : ℕ) : ℝ)) /
            (∏ j ∈ Finset.range t, ((t - j : ℕ) : ℝ)) :=
          Finset.prod_div_distrib (fun j ↦ ((N - j : ℕ) : ℝ)) (fun j ↦ ((t - j : ℕ) : ℝ))
      _ = (N.descFactorial t : ℝ) / (t.factorial : ℝ) := by rw [hdesc, hfac]
      _ = (N.choose t : ℝ) := hchoose
  have hq1_nonneg : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hsphere :
      ((N : ℝ) * ((q : ℝ) - 1) / (t : ℝ)) ^ t ≤ (TauCeti.hammingSphereVolume q N t : ℝ) := by
    have hmul_eq :
        ((N : ℝ) * ((q : ℝ) - 1) / (t : ℝ)) ^ t =
          ((N : ℝ) / (t : ℝ)) ^ t * ((q : ℝ) - 1) ^ t := by
      rw [mul_div_right_comm, mul_pow]
    have hcast :
        (TauCeti.hammingSphereVolume q N t : ℝ) = (N.choose t : ℝ) * ((q : ℝ) - 1) ^ t := by
      rw [TauCeti.hammingSphereVolume_def]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hmul_eq, hcast]
    exact mul_le_mul_of_nonneg_right hN_div_t_le (pow_nonneg hq1_nonneg t)
  have hball :
      TauCeti.hammingSphereVolume q N t ≤ TauCeti.hammingBallVolume q N t := by
    rw [TauCeti.hammingBallVolume_eq_sum_hammingSphereVolume]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self t))
  exact hsphere.trans (by exact_mod_cast hball)

/-! ### 2. Friedman's subspace-packing rigidity bound -/

private lemma hammingNorm_eq_card_filter {ι F : Type*} [Fintype ι] [DecidableEq F] [Zero F]
    (x : ι → F) :
    hammingNorm x = (Finset.univ.filter fun i : ι ↦ x i ≠ 0).card := by
  simp [hammingNorm]

/-- **Friedman's subspace-packing rigidity inequality**: if `A : Matrix ι κ F` satisfies
`d ≤ hammingNorm (x ᵥ* A)` for every nonzero `x : ι → F`, `r < Fintype.card ι - r'`, and
`Fintype.card F ^ r < TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι - r') t`, then
`(r' + 1) * d ≤ 2 * t * A.rigidity r`. -/
theorem mul_le_mul_rigidity_of_forall_hammingNorm_vecMul {F ι κ : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
    {A : _root_.Matrix ι κ F} {d r r' t : ℕ}
    (hdist : ∀ x : ι → F, x ≠ 0 → d ≤ hammingNorm (x ᵥ* A))
    (hr : r < Fintype.card ι - r')
    (hvol : Fintype.card F ^ r <
      TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι - r') t) :
    (r' + 1) * d ≤ 2 * t * A.rigidity r := by
  classical
  -- Step 1: Decompose `A = B + Z` with `B.rank ≤ r` and `supportCard Z = A.rigidity r`.
  obtain ⟨Z, hBrk, hZcard⟩ := PaperLib.Matrix.exists_supportCard_eq_rigidity A r
  set B : _root_.Matrix ι κ F := A - Z
  set s : ℕ := A.rigidity r
  have hZsum : ∑ i : ι, PaperLib.Matrix.rowSupportCount Z i = s := by
    rw [← PaperLib.Matrix.supportCard_eq_sum_rowSupportCount, hZcard]
  -- Step 2: Delete heavy rows `T` of `Z`, leaving `I = Tᶜ` of size at least `|ι| - r'`.
  let T : Finset ι :=
    Finset.univ.filter fun i : ι ↦ s < (r' + 1) * PaperLib.Matrix.rowSupportCount Z i
  have hT_card : T.card ≤ r' := by
    by_contra hT_gt
    have hT_ge : r' + 1 ≤ T.card := Nat.lt_of_not_ge hT_gt
    have hsum_lower :
        T.card * (s + 1) ≤ ∑ i ∈ T, (r' + 1) * PaperLib.Matrix.rowSupportCount Z i := by
      calc T.card * (s + 1)
          = ∑ _i ∈ T, (s + 1) := by simp
        _ ≤ ∑ i ∈ T, (r' + 1) * PaperLib.Matrix.rowSupportCount Z i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact (Finset.mem_filter.mp hi).2
    have hsum_upper :
        ∑ i ∈ T, (r' + 1) * PaperLib.Matrix.rowSupportCount Z i ≤ (r' + 1) * s := by
      calc ∑ i ∈ T, (r' + 1) * PaperLib.Matrix.rowSupportCount Z i
          = (r' + 1) * ∑ i ∈ T, PaperLib.Matrix.rowSupportCount Z i := by
            rw [Finset.mul_sum]
        _ ≤ (r' + 1) * ∑ i : ι, PaperLib.Matrix.rowSupportCount Z i := by
            refine Nat.mul_le_mul_left _ ?_
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ T)
        _ = (r' + 1) * s := by rw [hZsum]
    have hmul_ge : (r' + 1) * (s + 1) ≤ T.card * (s + 1) := Nat.mul_le_mul_right _ hT_ge
    nlinarith
  let I : Finset ι := Tᶜ
  have hI_card : Fintype.card ι - r' ≤ I.card := by
    have hc : I.card = Fintype.card ι - T.card := by
      rw [Finset.card_compl]
    omega
  have hI_heavy : ∀ i ∈ I, (r' + 1) * PaperLib.Matrix.rowSupportCount Z i ≤ s := by
    intro i hi
    have hiT : i ∉ T := (Finset.mem_compl.mp hi)
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiT
    exact hiT
  -- Step 3: Form the zero-extension left kernel `V = ker (y ↦ (zeroExtend y) ᵥ* B)`.
  let zeroExtend : (I → F) →ₗ[F] (ι → F) :=
    { toFun := fun y i ↦ if hi : i ∈ I then y ⟨i, hi⟩ else 0
      map_add' := fun y₁ y₂ ↦ by
        ext i
        by_cases hi : i ∈ I <;> simp [hi]
      map_smul' := fun c y ↦ by
        ext i
        by_cases hi : i ∈ I <;> simp [hi] }
  let L : (I → F) →ₗ[F] (κ → F) := B.vecMulLinear.comp zeroExtend
  let V : TauCeti.LinearCode F I := LinearMap.ker L
  have hrange_le : Module.finrank F (LinearMap.range L) ≤ r := by
    have hle : LinearMap.range L ≤ LinearMap.range B.vecMulLinear := by
      rintro z ⟨y, rfl⟩
      exact ⟨zeroExtend y, rfl⟩
    have hfin1 :
        Module.finrank F (LinearMap.range L) ≤ Module.finrank F (LinearMap.range B.vecMulLinear) :=
      Submodule.finrank_mono hle
    have hfin2 : Module.finrank F (LinearMap.range B.vecMulLinear) = B.rank := by
      have hrg : LinearMap.range B.vecMulLinear = B.generatedBy := by
        ext z
        simp only [LinearMap.mem_range, _root_.Matrix.vecMulLinear_apply,
          _root_.Matrix.mem_generatedBy_iff]
      rw [hrg, _root_.Matrix.generatedBy_eq_span_rows, ← _root_.Matrix.rank_eq_finrank_span_row]
    exact hfin1.trans (hfin2 ▸ hBrk)
  have hrk_null : Module.finrank F (LinearMap.range L) + Module.finrank F V = I.card := by
    simpa [V, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
      LinearMap.finrank_range_add_finrank_ker L
  have hV_dim : I.card - r ≤ Module.finrank F V := by omega
  have hV_dim_pos : 0 < Module.finrank F V := by omega
  have hV_ne_bot : V ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hV_dim_pos
    exact Nat.lt_irrefl 0 hV_dim_pos
  have hV_nt : (V : Set (I → F)).Nontrivial := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne_bot
    exact ⟨v, hv, 0, V.zero_mem, hv0⟩
  -- Step 4: Sphere-packing bound forces a nonzero `y ∈ V` of Hamming weight `≤ 2 * t`.
  have hy_exists : ∃ y ∈ V, y ≠ 0 ∧ hammingNorm y ≤ 2 * t := by
    by_contra hno
    push Not at hno
    have hmin : 2 * t + 1 ≤ (V : Set (I → F)).hammingMinDist := by
      rw [Set.le_hammingMinDist_iff hV_nt]
      intro y₁ hy₁ y₂ hy₂ hne
      have hdiff_mem : y₁ - y₂ ∈ V := V.sub_mem hy₁ hy₂
      have hdiff_ne : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
      have hlt : 2 * t < hammingNorm (y₁ - y₂) := hno (y₁ - y₂) hdiff_mem hdiff_ne
      have hdist_eq : hammingDist y₁ y₂ = hammingNorm (y₁ - y₂) := by
        rw [hammingDist_comm, hammingDist_eq_hammingNorm, sub_eq_add_neg, add_comm]
      omega
    have hpack :=
      TauCeti.sphere_packing_bound (C := (V : Set (I → F))) (t := t) (Or.inr hmin)
    have hcardV : Fintype.card F ^ (I.card - r) ≤ Nat.card (V : Set (I → F)) := by
      have hpow : Nat.card (V : Set (I → F)) = Fintype.card F ^ Module.finrank F V := by
        rw [SetLike.coe_sort_coe, Nat.card_eq_fintype_card,
          Module.card_eq_pow_finrank (K := F) (V := V)]
      rw [hpow]
      exact Nat.pow_le_pow_right Fintype.card_pos hV_dim
    have hcardI : Fintype.card I = I.card := Fintype.card_coe I
    have hle1 :
        Fintype.card F ^ (I.card - r) * TauCeti.hammingBallVolume (Fintype.card F) I.card t ≤
          Fintype.card F ^ I.card := by
      calc Fintype.card F ^ (I.card - r) * TauCeti.hammingBallVolume (Fintype.card F) I.card t
          ≤ Nat.card (V : Set (I → F)) *
              TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card I) t := by
            rw [hcardI]
            exact Nat.mul_le_mul_right _ hcardV
        _ ≤ Fintype.card F ^ Fintype.card I := hpack
        _ = Fintype.card F ^ I.card := by rw [hcardI]
    have hr_le_I : r ≤ I.card := by omega
    have hsplit : Fintype.card F ^ I.card = Fintype.card F ^ (I.card - r) * Fintype.card F ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hr_le_I]
    have hq_pos : 0 < Fintype.card F ^ (I.card - r) := pow_pos Fintype.card_pos _
    have hvol_le : TauCeti.hammingBallVolume (Fintype.card F) I.card t ≤ Fintype.card F ^ r := by
      rw [hsplit] at hle1
      exact Nat.le_of_mul_le_mul_left hle1 hq_pos
    have hvol_mono :
        TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι - r') t ≤
          TauCeti.hammingBallVolume (Fintype.card F) I.card t :=
      TauCeti.hammingBallVolume_mono_length hI_card t
    exact absurd (hvol_mono.trans hvol_le) (not_le.mpr hvol)
  -- Step 5: Zero-extend `y` to `x : ι → F`, so `x ᵥ* A = x ᵥ* Z`, and bound `(r'+1) * wt(xᵥ*Z)`.
  obtain ⟨y, hyV, hy_ne, hy_wt⟩ := hy_exists
  let x : ι → F := zeroExtend y
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hy_ne
    ext ⟨i, hi⟩
    have := congrFun hx0 i
    simpa [x, zeroExtend, hi] using this
  have hxB : x ᵥ* B = 0 := by
    have hLy : L y = 0 := (LinearMap.mem_ker.mp hyV)
    simpa [L, x] using hLy
  have hxA_eq : x ᵥ* A = x ᵥ* Z := by
    have hA : A = B + Z := by simp [B]
    rw [hA, _root_.Matrix.vecMul_add, hxB, zero_add]
  have hx_supp_sub : (Finset.univ.filter fun i : ι ↦ x i ≠ 0) ⊆ I := by
    intro i hi
    have hne : x i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hiI
    apply hne
    simp [x, zeroExtend, hiI]
  have hx_wt : hammingNorm x ≤ 2 * t := by
    rw [hammingNorm_eq_card_filter] at hy_wt
    rw [hammingNorm_eq_card_filter]
    have hcard_eq :
        (Finset.univ.filter fun i : ι ↦ x i ≠ 0).card =
          (Finset.univ.filter fun i : I ↦ y i ≠ 0).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i, hx_supp_sub hi⟩) ?_ ?_ ?_
      · intro i hi
        have hne : x i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hiI : i ∈ I := hx_supp_sub hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [x, zeroExtend, hiI] using hne
      · intro i₁ _ i₂ _ h
        exact congrArg Subtype.val h
      · rintro ⟨i, hiI⟩ hi
        refine ⟨i, ?_, rfl⟩
        have hne : y ⟨i, hiI⟩ ≠ 0 := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [x, zeroExtend, hiI] using hne
    omega
  have hxZ_le :
      hammingNorm (x ᵥ* Z) ≤
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ x i ≠ 0), PaperLib.Matrix.rowSupportCount Z i := by
    rw [hammingNorm_eq_card_filter]
    have hsub :
        (Finset.univ.filter fun j : κ ↦ (x ᵥ* Z) j ≠ 0) ⊆
          (Finset.univ.filter fun i : ι ↦ x i ≠ 0).biUnion
            (fun i ↦ Finset.univ.filter fun j : κ ↦ Z i j ≠ 0) := by
      intro j hj
      have hj_ne : (∑ i : ι, x i * Z i j) ≠ 0 := by
        simpa [_root_.Matrix.vecMul_apply, dotProduct] using (Finset.mem_filter.mp hj).2
      obtain ⟨i, -, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj_ne
      refine Finset.mem_biUnion.mpr ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact left_ne_zero_of_mul hi_ne
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact right_ne_zero_of_mul hi_ne
    calc (Finset.univ.filter fun j : κ ↦ (x ᵥ* Z) j ≠ 0).card
        ≤ ((Finset.univ.filter fun i : ι ↦ x i ≠ 0).biUnion
            (fun i ↦ Finset.univ.filter fun j : κ ↦ Z i j ≠ 0)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : ι ↦ x i ≠ 0),
            (Finset.univ.filter fun j : κ ↦ Z i j ≠ 0).card := Finset.card_biUnion_le
      _ = ∑ i ∈ Finset.univ.filter (fun i : ι ↦ x i ≠ 0), PaperLib.Matrix.rowSupportCount Z i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [PaperLib.Matrix.rowSupportCount_eq_card_filter]
  have hmul_xZ : (r' + 1) * hammingNorm (x ᵥ* Z) ≤ 2 * t * s := by
    calc (r' + 1) * hammingNorm (x ᵥ* Z)
        ≤ (r' + 1) * ∑ i ∈ Finset.univ.filter (fun i : ι ↦ x i ≠ 0),
            PaperLib.Matrix.rowSupportCount Z i := Nat.mul_le_mul_left _ hxZ_le
      _ = ∑ i ∈ Finset.univ.filter (fun i : ι ↦ x i ≠ 0),
            (r' + 1) * PaperLib.Matrix.rowSupportCount Z i := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ x i ≠ 0), s := by
            refine Finset.sum_le_sum fun i hi ↦ hI_heavy i (hx_supp_sub hi)
      _ = (Finset.univ.filter fun i : ι ↦ x i ≠ 0).card * s := by simp
      _ = hammingNorm x * s := by rw [hammingNorm_eq_card_filter]
      _ ≤ (2 * t) * s := Nat.mul_le_mul_right s hx_wt
  have hd_le : d ≤ hammingNorm (x ᵥ* Z) := by
    rw [← hxA_eq]
    exact hdist x hx_ne
  exact (Nat.mul_le_mul_left (r' + 1) hd_le).trans hmul_xZ

/-- **Friedman's logarithmic rigidity lower bound for minimum-distance matrices**:
for `4 ≤ n = Fintype.card ι`, `1 ≤ r`, and `4 * r ≤ n`, any matrix `A : Matrix ι κ F` with
`d ≤ hammingNorm (x ᵥ* A)` for all nonzero `x : ι → F` satisfies
`min (d * n / 8) (d * n / (16 * r) * log_q (3 * n * (q - 1) / (4 * r))) ≤ A.rigidity r`. -/
theorem le_rigidity_of_forall_hammingNorm_vecMul {F ι κ : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
    {A : _root_.Matrix ι κ F} {d r : ℕ}
    (hdist : ∀ x : ι → F, x ≠ 0 → d ≤ hammingNorm (x ᵥ* A))
    (hn : 4 ≤ Fintype.card ι) (hr1 : 1 ≤ r) (hrn : 4 * r ≤ Fintype.card ι) :
    min ((d : ℝ) * (Fintype.card ι : ℝ) / 8)
      ((d : ℝ) * (Fintype.card ι : ℝ) / (16 * (r : ℝ)) *
        Real.logb (Fintype.card F)
          (3 * (Fintype.card ι : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * (r : ℝ)))) ≤
      (A.rigidity r : ℝ) := by
  set n : ℕ := Fintype.card ι
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set r' : ℕ := n / 4
  set N : ℕ := n - r'
  have hr'_pos : 1 ≤ r' := Nat.div_pos hn (by decide)
  have hr'_lt : n < 4 * (r' + 1) := by omega
  have hN_ge_3n : 3 * n ≤ 4 * N := by omega
  have hN_ge_3r : 3 * r ≤ N := by omega
  have hr_lt_N : r < N := by omega
  set arg : ℝ := (N : ℝ) * ((q : ℝ) - 1) / (r : ℝ)
  set α : ℝ := Real.logb (q : ℝ) arg
  have harg_gt_q : (q : ℝ) < arg := by
    have hq_sub : (q : ℝ) < 3 * ((q : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      linarith
    have h3_le : 3 * ((q : ℝ) - 1) ≤ arg := by
      have hN_ge : 3 * (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_3r
      have hq1_nonneg : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
      calc 3 * ((q : ℝ) - 1)
          = (3 * (r : ℝ)) * ((q : ℝ) - 1) / (r : ℝ) := by field_simp
        _ ≤ (N : ℝ) * ((q : ℝ) - 1) / (r : ℝ) := by
            gcongr
    exact hq_sub.trans_le h3_le
  have hα_gt_one : 1 < α := by
    rw [← Real.logb_self_eq_one hq1_gt]
    exact Real.logb_lt_logb hq1_gt hq_pos harg_gt_q
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt_one
  set t : ℕ := ⌊(r : ℝ) / α⌋₊ + 1
  have ht1 : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have ht_le_r : t ≤ r := by
    have hdiv_lt : (r : ℝ) / α < (r : ℝ) :=
      (div_lt_iff₀ hα_pos).mpr (lt_mul_of_one_lt_right hr_pos hα_gt_one)
    have hfloor_lt : ⌊(r : ℝ) / α⌋₊ < r := (Nat.floor_lt (by positivity)).mpr hdiv_lt
    exact hfloor_lt
  have htN : t ≤ N := ht_le_r.trans hr_lt_N.le
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hvol : q ^ r < TauCeti.hammingBallVolume q N t := by
    have hrpow_arg : (q : ℝ) ^ α = arg :=
      Real.rpow_logb hq_pos hq1_gt.ne' (hq_pos.trans harg_gt_q)
    have hq_r_lt : (q : ℝ) ^ (r : ℝ) < ((N : ℝ) * ((q : ℝ) - 1) / (t : ℝ)) ^ t := by
      have hlt_exp : (r : ℝ) < (t : ℝ) * α := by
        have h1 : (r : ℝ) / α < (t : ℝ) := by
          simpa [t] using Nat.lt_floor_add_one ((r : ℝ) / α)
        exact (div_lt_iff₀ hα_pos).mp h1
      have h1 : (q : ℝ) ^ (r : ℝ) < (q : ℝ) ^ ((t : ℝ) * α) :=
        Real.rpow_lt_rpow_of_exponent_lt hq1_gt hlt_exp
      have h2 : (q : ℝ) ^ ((t : ℝ) * α) = arg ^ t := by
        rw [mul_comm, Real.rpow_mul hq_pos.le, hrpow_arg, Real.rpow_natCast]
      have h3 : arg ≤ (N : ℝ) * ((q : ℝ) - 1) / (t : ℝ) := by
        have ht_le_rR : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast ht_le_r
        have hnum : 0 ≤ (N : ℝ) * ((q : ℝ) - 1) := by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
          positivity
        exact div_le_div_of_nonneg_left hnum ht_pos ht_le_rR
      have h4 : arg ^ t ≤ ((N : ℝ) * ((q : ℝ) - 1) / (t : ℝ)) ^ t :=
        pow_le_pow_left₀ (hq_pos.trans harg_gt_q).le h3 t
      exact h1.trans_le (h2 ▸ h4)
    have hball := rpow_div_mul_le_hammingBallVolume hq2 ht1 htN
    have hlt_real : ((q ^ r : ℕ) : ℝ) < (TauCeti.hammingBallVolume q N t : ℝ) := by
      push_cast
      rw [← Real.rpow_natCast]
      exact hq_r_lt.trans_le hball
    exact_mod_cast hlt_real
  have hcore := mul_le_mul_rigidity_of_forall_hammingNorm_vecMul hdist hr_lt_N hvol
  have hcoreR : ((r' + 1 : ℕ) : ℝ) * (d : ℝ) ≤ 2 * (t : ℝ) * (A.rigidity r : ℝ) := by
    exact_mod_cast hcore
  have hr'_real : (n : ℝ) / 4 < ((r' + 1 : ℕ) : ℝ) := by
    have : (n : ℝ) < 4 * ((r' + 1 : ℕ) : ℝ) := by exact_mod_cast hr'_lt
    linarith
  have hdn_le : (d : ℝ) * (n : ℝ) ≤ 8 * (t : ℝ) * (A.rigidity r : ℝ) := by
    have h1 : (d : ℝ) * ((n : ℝ) / 4) ≤ ((r' + 1 : ℕ) : ℝ) * (d : ℝ) := by
      rw [mul_comm (d : ℝ)]
      exact mul_le_mul_of_nonneg_right hr'_real.le (Nat.cast_nonneg d)
    linarith [h1.trans hcoreR]
  have hdiv_t : (d : ℝ) * (n : ℝ) / (8 * (t : ℝ)) ≤ (A.rigidity r : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  by_cases hcase : α ≤ (r : ℝ)
  · have ht_le_two : (t : ℝ) ≤ 2 * (r : ℝ) / α := by
      have hfloor_le : (⌊(r : ℝ) / α⌋₊ : ℝ) ≤ (r : ℝ) / α := Nat.floor_le (by positivity)
      have hone_le : (1 : ℝ) ≤ (r : ℝ) / α := (one_le_div hα_pos).mpr hcase
      have ht_eq : (t : ℝ) = (⌊(r : ℝ) / α⌋₊ : ℝ) + 1 := by simp [t]
      have htwo : 2 * (r : ℝ) / α = (r : ℝ) / α + (r : ℝ) / α := by ring
      linarith
    have harg3_pos : 0 < 3 * (n : ℝ) * ((q : ℝ) - 1) / (4 * (r : ℝ)) := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      positivity
    have harg3_le : 3 * (n : ℝ) * ((q : ℝ) - 1) / (4 * (r : ℝ)) ≤ arg := by
      have h34 : 3 * (n : ℝ) / 4 ≤ (N : ℝ) := by
        have : (3 * n : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hN_ge_3n
        linarith
      have hq1_nonneg : (0 : ℝ) ≤ (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        linarith
      calc 3 * (n : ℝ) * ((q : ℝ) - 1) / (4 * (r : ℝ))
          = (3 * (n : ℝ) / 4) * ((q : ℝ) - 1) / (r : ℝ) := by ring
        _ ≤ (N : ℝ) * ((q : ℝ) - 1) / (r : ℝ) := by gcongr
    have hlog_le :
        Real.logb (q : ℝ) (3 * (n : ℝ) * ((q : ℝ) - 1) / (4 * (r : ℝ))) ≤ α :=
      Real.logb_le_logb_of_le hq1_gt harg3_pos harg3_le
    have hbound2 :
        (d : ℝ) * (n : ℝ) / (16 * (r : ℝ)) *
            Real.logb (q : ℝ) (3 * (n : ℝ) * ((q : ℝ) - 1) / (4 * (r : ℝ))) ≤
          (A.rigidity r : ℝ) := by
      have hstep1 :
          (d : ℝ) * (n : ℝ) / (16 * (r : ℝ)) *
              Real.logb (q : ℝ) (3 * (n : ℝ) * ((q : ℝ) - 1) / (4 * (r : ℝ))) ≤
            (d : ℝ) * (n : ℝ) / (16 * (r : ℝ)) * α := by
        refine mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hstep2 :
          (d : ℝ) * (n : ℝ) / (16 * (r : ℝ)) * α ≤ (d : ℝ) * (n : ℝ) / (8 * (t : ℝ)) := by
        have heq :
            (d : ℝ) * (n : ℝ) / (16 * (r : ℝ)) * α =
              (d : ℝ) * (n : ℝ) / (8 * (2 * (r : ℝ) / α)) := by
          field_simp
          ring
        rw [heq]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      exact hstep1.trans (hstep2.trans hdiv_t)
    exact (min_le_right _ _).trans hbound2
  · have hlt_one : (r : ℝ) / α < 1 := (div_lt_one hα_pos).mpr (lt_of_not_ge hcase)
    have hfloor_zero : ⌊(r : ℝ) / α⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt_one
    have ht_one : t = 1 := by simp [t, hfloor_zero]
    have hbound1 : (d : ℝ) * (n : ℝ) / 8 ≤ (A.rigidity r : ℝ) := by
      simpa [ht_one] using hdiv_t
    exact (min_le_left _ _).trans hbound1

/-- **Min-free specialization of Friedman's rigidity bound**: when
`Real.logb (Fintype.card F) (3 * (Fintype.card ι : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * r)) ≤ r`,
the logarithmic branch dominates the `min` in `le_rigidity_of_forall_hammingNorm_vecMul`. -/
theorem le_rigidity_of_forall_hammingNorm_vecMul_of_logb_le {F ι κ : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
    {A : _root_.Matrix ι κ F} {d r : ℕ}
    (hdist : ∀ x : ι → F, x ≠ 0 → d ≤ hammingNorm (x ᵥ* A))
    (hn : 4 ≤ Fintype.card ι) (hr1 : 1 ≤ r) (hrn : 4 * r ≤ Fintype.card ι)
    (hlog : Real.logb (Fintype.card F)
      (3 * (Fintype.card ι : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * (r : ℝ))) ≤ (r : ℝ)) :
    (d : ℝ) * (Fintype.card ι : ℝ) / (16 * (r : ℝ)) *
      Real.logb (Fintype.card F)
        (3 * (Fintype.card ι : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * (r : ℝ))) ≤
      (A.rigidity r : ℝ) := by
  have hmin := le_rigidity_of_forall_hammingNorm_vecMul hdist hn hr1 hrn
  have hle :
      (d : ℝ) * (Fintype.card ι : ℝ) / (16 * (r : ℝ)) *
          Real.logb (Fintype.card F)
            (3 * (Fintype.card ι : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * (r : ℝ))) ≤
        (d : ℝ) * (Fintype.card ι : ℝ) / 8 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    calc (d : ℝ) * (Fintype.card ι : ℝ) / (16 * (r : ℝ)) *
            Real.logb (Fintype.card F)
              (3 * (Fintype.card ι : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * (r : ℝ)))
        ≤ (d : ℝ) * (Fintype.card ι : ℝ) / (16 * (r : ℝ)) * (r : ℝ) := by
          exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (d : ℝ) * (Fintype.card ι : ℝ) / 16 := by field_simp
      _ ≤ (d : ℝ) * (Fintype.card ι : ℝ) / 8 := by
          have : 0 ≤ (d : ℝ) * (Fintype.card ι : ℝ) := by positivity
          linarith
  exact (le_min hle le_rfl).trans hmin

/-! ### 3. Generator matrices of good linear codes -/

private lemma rigidity_transpose_le {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (M : _root_.Matrix m n F) (r : ℕ) :
    Mᵀ.rigidity r ≤ M.rigidity r := by
  classical
  obtain ⟨B, hBrk, hBcard⟩ := _root_.Matrix.exists_rigidity_eq M r
  have hBTrk : Bᵀ.rank ≤ r := by
    simpa only [_root_.Matrix.rank_transpose] using hBrk
  have hdiff : _root_.Matrix.diffCount Mᵀ Bᵀ = _root_.Matrix.diffCount M B := by
    rw [_root_.Matrix.diffCount_eq_card_filter, _root_.Matrix.diffCount_eq_card_filter]
    refine Finset.card_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      simp only [_root_.Matrix.transpose_apply] at hp'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      refine ⟨Prod.swap q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.swap_swap q⟩
      simpa only [_root_.Matrix.transpose_apply, Prod.fst_swap, Prod.snd_swap] using hq'
  exact (_root_.Matrix.rigidity_le hBTrk).trans (hdiff.trans hBcard).le

private lemma rigidity_transpose_eq {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (A : _root_.Matrix m n F) (r : ℕ) :
    Aᵀ.rigidity r = A.rigidity r :=
  le_antisymm (rigidity_transpose_le A r)
    (by simpa only [_root_.Matrix.transpose_transpose] using rigidity_transpose_le Aᵀ r)

private lemma linearIndependent_row_of_isGeneratorMatrix {F ι ρ : Type*}
    [Field F] [Fintype ρ] {C : TauCeti.LinearCode F ι} {G : _root_.Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hdim : Fintype.card ρ = Module.finrank F C) :
    LinearIndependent F G.row := by
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hspan : Submodule.span F (Set.range G.row) = C := by
    rw [← _root_.Matrix.generatedBy_eq_span_rows, hgen]
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card ρ = Module.finrank F (Submodule.span F (Set.range G.row))
  rw [hspan, hdim]

private lemma forall_hammingNorm_vecMul_of_isGeneratorMatrix {F ι ρ : Type*}
    [Field F] [DecidableEq F] [Fintype ι] [Fintype ρ]
    {C : TauCeti.LinearCode F ι} {G : _root_.Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    ∀ x : ρ → F, x ≠ 0 → (C : Set (ι → F)).hammingMinDist ≤ hammingNorm (x ᵥ* G) := by
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hinj : Function.Injective fun x : ρ → F ↦ x ᵥ* G :=
    _root_.Matrix.vecMul_injective_iff.mpr hli
  intro x hx
  have hxG_mem : x ᵥ* G ∈ C := by
    rw [← hgen, _root_.Matrix.mem_generatedBy_iff]
    exact ⟨x, rfl⟩
  have hxG_ne : x ᵥ* G ≠ 0 := by
    intro h0
    apply hx
    exact hinj (h0.trans (_root_.Matrix.zero_vecMul G).symm)
  exact Set.hammingMinDist_le_hammingNorm C.zero_mem hxG_mem hxG_ne

/-- **Friedman's rigidity lower bound for generator matrices of linear codes**:
for any linear code `C : TauCeti.LinearCode F ι` of dimension `n = Fintype.card ρ ≥ 4` and any
generator matrix `G : Matrix ρ ι F` of `C`, every `1 ≤ r` with `4 * r ≤ Fintype.card ρ` obeys
`min (d_H(C) * n / 8) (d_H(C) * n / (16 * r) * log_q (3 * n * (q - 1) / (4 * r))) ≤ G.rigidity r`.
-/
theorem le_rigidity_of_isGeneratorMatrix {F ι ρ : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype ρ]
    {C : TauCeti.LinearCode F ι} {G : _root_.Matrix ρ ι F} {r : ℕ}
    (hG : C.IsGeneratorMatrix G) (hdim : Fintype.card ρ = Module.finrank F C)
    (hn : 4 ≤ Fintype.card ρ) (hr1 : 1 ≤ r) (hrn : 4 * r ≤ Fintype.card ρ) :
    min (((C : Set (ι → F)).hammingMinDist : ℝ) * (Fintype.card ρ : ℝ) / 8)
      (((C : Set (ι → F)).hammingMinDist : ℝ) * (Fintype.card ρ : ℝ) / (16 * (r : ℝ)) *
        Real.logb (Fintype.card F)
          (3 * (Fintype.card ρ : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * (r : ℝ)))) ≤
      (G.rigidity r : ℝ) :=
  le_rigidity_of_forall_hammingNorm_vecMul
    (forall_hammingNorm_vecMul_of_isGeneratorMatrix hG
      (linearIndependent_row_of_isGeneratorMatrix hG hdim))
    hn hr1 hrn

/-- **Transpose form of Friedman's rigidity lower bound for generator matrices**:
for any generator matrix `G : Matrix ρ ι F` of a linear code `C` of dimension
`n = Fintype.card ρ ≥ 4`, the transposed matrix `Gᵀ` satisfies the identical rigidity lower bound.
-/
theorem le_rigidity_transpose_of_isGeneratorMatrix {F ι ρ : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype ρ]
    {C : TauCeti.LinearCode F ι} {G : _root_.Matrix ρ ι F} {r : ℕ}
    (hG : C.IsGeneratorMatrix G) (hdim : Fintype.card ρ = Module.finrank F C)
    (hn : 4 ≤ Fintype.card ρ) (hr1 : 1 ≤ r) (hrn : 4 * r ≤ Fintype.card ρ) :
    min (((C : Set (ι → F)).hammingMinDist : ℝ) * (Fintype.card ρ : ℝ) / 8)
      (((C : Set (ι → F)).hammingMinDist : ℝ) * (Fintype.card ρ : ℝ) / (16 * (r : ℝ)) *
        Real.logb (Fintype.card F)
          (3 * (Fintype.card ρ : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * (r : ℝ)))) ≤
      (Gᵀ.rigidity r : ℝ) := by
  rw [rigidity_transpose_eq]
  exact le_rigidity_of_isGeneratorMatrix hG hdim hn hr1 hrn

/-- **Friedman's rigidity lower bound for good linear codes**: if `C` has dimension
`n = Fintype.card ρ ≥ 4` and minimum distance at least `δ * n`, then any generator matrix
`G : Matrix ρ ι F` of `C` satisfies
`min (δ * n ^ 2 / 8) (δ * n ^ 2 / (16 * r) * log_q (3 * n * (q - 1) / (4 * r))) ≤ G.rigidity r`. -/
theorem le_rigidity_of_goodLinearCode {F ι ρ : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype ρ]
    {C : TauCeti.LinearCode F ι} {G : _root_.Matrix ρ ι F} {δ : ℝ} {r : ℕ}
    (hG : C.IsGeneratorMatrix G) (hdim : Fintype.card ρ = Module.finrank F C)
    (hd : δ * (Fintype.card ρ : ℝ) ≤ ((C : Set (ι → F)).hammingMinDist : ℝ))
    (hn : 4 ≤ Fintype.card ρ) (hr1 : 1 ≤ r) (hrn : 4 * r ≤ Fintype.card ρ) :
    min (δ * (Fintype.card ρ : ℝ) ^ 2 / 8)
      (δ * (Fintype.card ρ : ℝ) ^ 2 / (16 * (r : ℝ)) *
        Real.logb (Fintype.card F)
          (3 * (Fintype.card ρ : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * (r : ℝ)))) ≤
      (G.rigidity r : ℝ) := by
  have hbase := le_rigidity_of_isGeneratorMatrix hG hdim hn hr1 hrn
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1_gt : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq2
  have harg_ge : (1 : ℝ) ≤
      3 * (Fintype.card ρ : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * (r : ℝ)) := by
    have h4r : 4 * (r : ℝ) ≤ (Fintype.card ρ : ℝ) := by exact_mod_cast hrn
    have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
      linarith
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    calc (1 : ℝ)
        ≤ 3 := by norm_num
      _ ≤ 3 * ((Fintype.card ρ : ℝ) / (4 * (r : ℝ))) * 1 := by
          have : 1 ≤ (Fintype.card ρ : ℝ) / (4 * (r : ℝ)) := (one_le_div (by positivity)).mpr h4r
          linarith
      _ ≤ 3 * ((Fintype.card ρ : ℝ) / (4 * (r : ℝ))) * ((Fintype.card F : ℝ) - 1) := by
          gcongr
      _ = 3 * (Fintype.card ρ : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * (r : ℝ)) := by ring
  have hlog_nonneg : 0 ≤ Real.logb (Fintype.card F)
      (3 * (Fintype.card ρ : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * (r : ℝ))) :=
    Real.logb_nonneg hq1_gt harg_ge
  have hleft :
      δ * (Fintype.card ρ : ℝ) ^ 2 / 8 ≤
        ((C : Set (ι → F)).hammingMinDist : ℝ) * (Fintype.card ρ : ℝ) / 8 := by
    have hmul : δ * (Fintype.card ρ : ℝ) * (Fintype.card ρ : ℝ) / 8 ≤
        ((C : Set (ι → F)).hammingMinDist : ℝ) * (Fintype.card ρ : ℝ) / 8 := by
      gcongr
    simpa [sq, mul_assoc] using hmul
  have hright :
      δ * (Fintype.card ρ : ℝ) ^ 2 / (16 * (r : ℝ)) *
          Real.logb (Fintype.card F)
            (3 * (Fintype.card ρ : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * (r : ℝ))) ≤
        ((C : Set (ι → F)).hammingMinDist : ℝ) * (Fintype.card ρ : ℝ) / (16 * (r : ℝ)) *
          Real.logb (Fintype.card F)
            (3 * (Fintype.card ρ : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * (r : ℝ))) := by
    have hmul : δ * (Fintype.card ρ : ℝ) * (Fintype.card ρ : ℝ) / (16 * (r : ℝ)) ≤
        ((C : Set (ι → F)).hammingMinDist : ℝ) * (Fintype.card ρ : ℝ) / (16 * (r : ℝ)) := by
      gcongr
    have hmul2 := mul_le_mul_of_nonneg_right hmul hlog_nonneg
    simpa [sq, mul_assoc] using hmul2
  exact (min_le_min hleft hright).trans hbase

/-- **Existence of rigid generator matrices via the linear Varshamov–Gilbert bound**:
for any finite field `F` and `4 ≤ n`, there exists a `[5 * n, n, ≥ ⌈n / 8⌉]` linear code `C`
over `F` with a full-row-rank `n × (5 * n)` generator matrix `G` satisfying Friedman's rigidity
lower bound with `δ = 1 / 8` for all `1 ≤ r` with `4 * r ≤ n`. -/
theorem exists_linearCode_generatorMatrix_rigidity (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (hn : 4 ≤ n) :
    ∃ (C : TauCeti.LinearCode F (Fin (5 * n))) (G : _root_.Matrix (Fin n) (Fin (5 * n)) F),
      C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧
        Module.finrank F C = n ∧
        Nat.ceil ((n : ℝ) / 8) ≤ (C : Set (Fin (5 * n) → F)).hammingMinDist ∧
        ∀ r : ℕ, 1 ≤ r → 4 * r ≤ n →
          min (((1 / 8 : ℝ) * (n : ℝ) ^ 2) / 8)
            (((1 / 8 : ℝ) * (n : ℝ) ^ 2) / (16 * (r : ℝ)) *
              Real.logb (Fintype.card F)
                (3 * (n : ℝ) * ((Fintype.card F : ℝ) - 1) / (4 * (r : ℝ)))) ≤
            (G.rigidity r : ℝ) ∧
          Gᵀ.rigidity r = G.rigidity r := by
  set d : ℕ := Nat.ceil ((n : ℝ) / 8)
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hd1 : 1 ≤ d := by
    rw [Nat.one_le_ceil_iff]
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hvg : d = 1 ∨
      TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card (Fin (5 * n)) - 1) (d - 2) <
        Fintype.card F ^ (Fintype.card (Fin (5 * n)) - n) := by
    by_cases hd_one : d = 1
    · exact Or.inl hd_one
    · right
      have hd2 : 2 ≤ d := by omega
      have hceil_lt : (d : ℝ) < (n : ℝ) / 8 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hm_le : ((d - 2 : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * ((5 * n - 1 : ℕ) : ℝ) := by
        have hdm2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
          rw [Nat.cast_sub hd2, Nat.cast_ofNat]
        have h5n : ((5 * n - 1 : ℕ) : ℝ) = 5 * (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 5 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [hdm2, h5n]
        have hn_ge : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hp1 : (1 / 8 : ℝ) ≤ 1 - (Fintype.card F : ℝ)⁻¹ := by
        have hqR : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
        have hinv : (Fintype.card F : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
          rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) hqR
        linarith
      have hvol_ent := Coding.hammingBallVolume_le_rpow_qaryEntropyBase_of_le
        hq2 (by norm_num) hp1 hm_le
      have hent_le := Coding.qaryEntropyBase_eighth_le hq2
      have hq1_gt : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq2
      have hexp_lt : ((5 * n - 1 : ℕ) : ℝ) * Real.qaryEntropyBase (Fintype.card F) (1 / 8) <
          ((5 * n - n : ℕ) : ℝ) := by
        have h1 : ((5 * n - 1 : ℕ) : ℝ) * Real.qaryEntropyBase (Fintype.card F) (1 / 8) ≤
            ((5 * n - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hent_le (Nat.cast_nonneg _)
        have h5n : ((5 * n - 1 : ℕ) : ℝ) = 5 * (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 5 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have h4n : ((5 * n - n : ℕ) : ℝ) = 4 * (n : ℝ) := by
          have : 5 * n - n = 4 * n := by omega
          rw [this]
          push_cast
          rfl
        rw [h5n] at h1 ⊢
        rw [h4n]
        linarith
      have hrpow_lt :
          (Fintype.card F : ℝ) ^
              (((5 * n - 1 : ℕ) : ℝ) * Real.qaryEntropyBase (Fintype.card F) (1 / 8)) <
            (Fintype.card F : ℝ) ^ ((5 * n - n : ℕ) : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hq1_gt hexp_lt
      have hlt_real :
          (TauCeti.hammingBallVolume (Fintype.card F) (5 * n - 1) (d - 2) : ℝ) <
            ((Fintype.card F ^ (5 * n - n) : ℕ) : ℝ) := by
        calc (TauCeti.hammingBallVolume (Fintype.card F) (5 * n - 1) (d - 2) : ℝ)
            ≤ (Fintype.card F : ℝ) ^
                (((5 * n - 1 : ℕ) : ℝ) * Real.qaryEntropyBase (Fintype.card F) (1 / 8)) := hvol_ent
          _ < (Fintype.card F : ℝ) ^ ((5 * n - n : ℕ) : ℝ) := hrpow_lt
          _ = ((Fintype.card F ^ (5 * n - n) : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
              push_cast
              rfl
      simpa only [Fintype.card_fin] using (by exact_mod_cast hlt_real :
        TauCeti.hammingBallVolume (Fintype.card F) (5 * n - 1) (d - 2) <
          Fintype.card F ^ (5 * n - n))
  obtain ⟨C, hCdim, hCd⟩ :=
    TauCeti.LinearCode.exists_linearCode_hammingMinDist_varshamov_gilbert
      (F := F) (ι := Fin (5 * n)) (k := n) (d := d) (by omega) (by rw [Fintype.card_fin]; omega)
      hd1 hvg
  obtain ⟨G₀, hG₀, hli₀⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  let e : Fin (Module.finrank F C) ≃ Fin n := finCongr hCdim
  let G : _root_.Matrix (Fin n) (Fin (5 * n)) F := G₀.submatrix e.symm id
  have hG : C.IsGeneratorMatrix G := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG₀ ⊢
    ext x
    rw [← hG₀, _root_.Matrix.mem_generatedBy_iff, _root_.Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ e, ?_⟩
      ext j
      simp only [_root_.Matrix.vecMul_apply, dotProduct, _root_.Matrix.col_apply, G,
        _root_.Matrix.submatrix_apply, id_eq, Function.comp_apply]
      have hsum := (e.symm.sum_comp (fun k ↦ a (e k) * G₀ k j)).symm
      simpa only [Equiv.apply_symm_apply] using hsum
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ e.symm, ?_⟩
      ext j
      simp only [_root_.Matrix.vecMul_apply, dotProduct, _root_.Matrix.col_apply, G,
        _root_.Matrix.submatrix_apply, id_eq, Function.comp_apply]
      exact e.symm.sum_comp (fun k ↦ a k * G₀ k j)
  have hli : LinearIndependent F G.row := by
    have hrow : G.row = G₀.row ∘ e.symm := rfl
    rw [hrow]
    exact hli₀.comp e.symm e.symm.injective
  refine ⟨C, G, hG, hli, hCdim, hCd, fun r hr1 hrn ↦ ⟨?_, rigidity_transpose_eq G r⟩⟩
  have hd_real : (1 / 8 : ℝ) * (Fintype.card (Fin n) : ℝ) ≤
      ((C : Set (Fin (5 * n) → F)).hammingMinDist : ℝ) := by
    rw [Fintype.card_fin]
    have h1 : (n : ℝ) / 8 ≤ (d : ℝ) := Nat.le_ceil ((n : ℝ) / 8)
    have h2 : (d : ℝ) ≤ ((C : Set (Fin (5 * n) → F)).hammingMinDist : ℝ) := by exact_mod_cast hCd
    linarith
  simpa only [Fintype.card_fin] using
    le_rigidity_of_goodLinearCode (ρ := Fin n) hG (by rw [Fintype.card_fin, hCdim])
      hd_real (by rw [Fintype.card_fin]; exact hn) hr1 (by rw [Fintype.card_fin]; exact hrn)

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

-- Non-vacuity and sharpness witness for `rpow_div_mul_le_hammingBallVolume` on
-- `q = 2, N = 5, t = 1` and `q = 3, N = 4, t = 2`.
example :
    (((5 : ℝ) * ((2 : ℝ) - 1) / (1 : ℝ)) ^ 1 ≤ (TauCeti.hammingBallVolume 2 5 1 : ℝ)) ∧
    (((4 : ℝ) * ((3 : ℝ) - 1) / (2 : ℝ)) ^ 2 ≤ (TauCeti.hammingBallVolume 3 4 2 : ℝ)) ∧
    TauCeti.hammingBallVolume 2 5 1 = 6 ∧
    TauCeti.hammingBallVolume 3 4 2 = 33 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using rpow_div_mul_le_hammingBallVolume (q := 2) (N := 5) (t := 1)
      (by decide) (by decide) (by decide)
  · simpa using rpow_div_mul_le_hammingBallVolume (q := 3) (N := 4) (t := 2)
      (by decide) (by decide) (by decide)
  · rw [TauCeti.hammingBallVolume_def]; decide
  · rw [TauCeti.hammingBallVolume_def]; decide

-- Non-vacuity witness for `le_rigidity_of_isGeneratorMatrix` and `le_rigidity_of_goodLinearCode` on
-- the `[5, 4, 2]_2` binary single-parity-check code over `ZMod 2`.
example :
    ∃ (C : TauCeti.LinearCode (ZMod 2) (Fin 5)) (G : _root_.Matrix (Fin 4) (Fin 5) (ZMod 2)),
      C.IsGeneratorMatrix G ∧
      Fintype.card (Fin 4) = Module.finrank (ZMod 2) C ∧
      (C : Set (Fin 5 → ZMod 2)).hammingMinDist = 2 ∧
      (1 / 2 : ℝ) * Real.logb 2 3 ≤ (G.rigidity 1 : ℝ) ∧
      (1 : ℝ) ≤ (G.rigidity 1 : ℝ) ∧
      Gᵀ.rigidity 1 = G.rigidity 1 := by
  let C : TauCeti.LinearCode (ZMod 2) (Fin 5) := TauCeti.singleParityCheckCode (ZMod 2) (Fin 5)
  let G : _root_.Matrix (Fin 4) (Fin 5) (ZMod 2) :=
    _root_.Matrix.of fun i j ↦ if i.1 = j.1 then 1 else if j.1 = 4 then 1 else 0
  have hli : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hj := congrFun hg ⟨i.1, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    have hrow : ∀ k : Fin 4, G k ⟨i.1, by omega⟩ = if k = i then 1 else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [G]
      · have hne1 : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
        have hne4 : i.1 ≠ 4 := by omega
        simp [G, hne1, hne4, hki]
    simpa [hrow] using hj
  have hG_sub : G.generatedBy ≤ C := by
    rw [_root_.Matrix.generatedBy_eq_span_rows, Submodule.span_le]
    rintro x ⟨i, rfl⟩
    rw [SetLike.mem_coe, TauCeti.mem_singleParityCheckCode]
    fin_cases i <;> decide
  have hG_dim : Module.finrank (ZMod 2) G.generatedBy = 4 := by
    rw [_root_.Matrix.generatedBy_eq_span_rows]
    have hsp := (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range G.row)) = 4
    exact hsp.trans (Fintype.card_fin 4)
  have hC_lt : C < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hmem : (Pi.single (0 : Fin 5) (1 : ZMod 2)) ∈ C := htop ▸ Submodule.mem_top
    rw [TauCeti.mem_singleParityCheckCode] at hmem
    simp at hmem
  have hC_dim : Module.finrank (ZMod 2) C = 4 := by
    have h1 : 4 ≤ Module.finrank (ZMod 2) C := hG_dim ▸ Submodule.finrank_mono hG_sub
    have h2 : Module.finrank (ZMod 2) C < 5 := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_lt_finrank_of_lt hC_lt
    omega
  have hG_eq : G.generatedBy = C :=
    Submodule.eq_of_le_of_finrank_eq hG_sub (hG_dim.trans hC_dim.symm)
  have hG : C.IsGeneratorMatrix G := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mpr hG_eq
  have hd_ge : 2 ≤ (C : Set (Fin 5 → ZMod 2)).hammingMinDist := by
    have hC_ne : C ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hC_dim
      omega
    have hC_nt : (C : Set (Fin 5 → ZMod 2)).Nontrivial := by
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
      exact ⟨v, hv, 0, C.zero_mem, hv0⟩
    rw [Set.le_hammingMinDist_iff hC_nt]
    intro x hx y hy hne
    have hmem : x - y ∈ C := C.sub_mem hx hy
    have hne0 : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hsum0 : ∑ i : Fin 5, (x - y) i = 0 :=
      (TauCeti.mem_singleParityCheckCode (ZMod 2) (Fin 5)).mp hmem
    have hdist_eq : hammingDist x y = hammingNorm (x - y) := by
      rw [hammingDist_comm, hammingDist_eq_hammingNorm, sub_eq_add_neg, add_comm]
    have hpos : 0 < hammingNorm (x - y) := hammingNorm_pos_iff.mpr hne0
    by_contra hlt
    have h1 : hammingNorm (x - y) = 1 := by omega
    rw [hammingNorm_eq_card_filter, Finset.card_eq_one] at h1
    obtain ⟨j, hj⟩ := h1
    have hj_mem : j ∈ Finset.univ.filter (fun i : Fin 5 ↦ (x - y) i ≠ 0) := by
      rw [hj]; exact Finset.mem_singleton_self j
    have hj_ne : (x - y) j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
    have hsum_eq : ∑ i : Fin 5, (x - y) i = (x - y) j := by
      refine Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
      by_contra hi0
      have hi_mem : i ∈ Finset.univ.filter (fun k : Fin 5 ↦ (x - y) k ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩
      rw [hj, Finset.mem_singleton] at hi_mem
      exact hij hi_mem
    exact hj_ne (hsum_eq.symm.trans hsum0)
  have hd_le : (C : Set (Fin 5 → ZMod 2)).hammingMinDist ≤ 2 := by
    have h0_mem : G 0 ∈ C := by
      rw [← hG_eq, _root_.Matrix.mem_generatedBy_iff]
      refine ⟨Pi.single 0 1, ?_⟩
      ext j
      simp [_root_.Matrix.vecMul_apply, dotProduct, Pi.single_apply]
    have h0_ne : G 0 ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [G] at this
    have hwt : hammingNorm (G 0) = 2 := by
      rw [hammingNorm_eq_card_filter]
      decide
    exact (Set.hammingMinDist_le_hammingNorm C.zero_mem h0_mem h0_ne).trans_eq hwt
  have hd : (C : Set (Fin 5 → ZMod 2)).hammingMinDist = 2 := le_antisymm hd_le hd_ge
  have hrig := le_rigidity_of_isGeneratorMatrix (C := C) (G := G) (r := 1)
    hG (by rw [Fintype.card_fin, hC_dim]) (by decide) (by decide) (by decide)
  have hgood := le_rigidity_of_goodLinearCode (C := C) (G := G) (δ := 1 / 2) (r := 1)
    hG (by rw [Fintype.card_fin, hC_dim]) (by norm_num [hd]) (by decide) (by decide) (by decide)
  have hlog1 : (1 : ℝ) < Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hlog2 : Real.logb 2 3 < 2 := by
    rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num))]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_lt_log (by norm_num) (show (3 : ℝ) < 4 by norm_num)]
  have hrig_sim :
      min (1 : ℝ) ((1 / 2 : ℝ) * Real.logb 2 3) ≤ (G.rigidity 1 : ℝ) := by
    have hsim := hrig
    rw [hd] at hsim
    simp only [Fintype.card_fin, ZMod.card, Nat.cast_ofNat, Nat.cast_one] at hsim
    have hmin_eq1 :
        min ((2 : ℝ) * 4 / 8)
            ((2 : ℝ) * 4 / (16 * 1) * Real.logb 2 (3 * 4 * (2 - 1) / (4 * 1))) =
          min (1 : ℝ) ((1 / 2 : ℝ) * Real.logb 2 3) := by
      congr 1 <;> norm_num
    exact hmin_eq1 ▸ hsim
  have hgood_sim :
      min (1 : ℝ) ((1 / 2 : ℝ) * Real.logb 2 3) ≤ (G.rigidity 1 : ℝ) := by
    have hsim := hgood
    simp only [Fintype.card_fin, ZMod.card, Nat.cast_ofNat, Nat.cast_one] at hsim
    have hmin_eq2 :
        min ((1 / 2 : ℝ) * 4 ^ 2 / 8)
            ((1 / 2 : ℝ) * 4 ^ 2 / (16 * 1) * Real.logb 2 (3 * 4 * (2 - 1) / (4 * 1))) =
          min (1 : ℝ) ((1 / 2 : ℝ) * Real.logb 2 3) := by
      congr 1 <;> norm_num
    exact hmin_eq2 ▸ hsim
  have hmin_eq : min (1 : ℝ) ((1 / 2 : ℝ) * Real.logb 2 3) = (1 / 2 : ℝ) * Real.logb 2 3 :=
    min_eq_right (by linarith)
  have hrig_lb : (1 / 2 : ℝ) * Real.logb 2 3 ≤ (G.rigidity 1 : ℝ) := by
    rwa [hmin_eq] at hrig_sim
  have hrig_pos : (0 : ℝ) < (G.rigidity 1 : ℝ) := by
    have : (0 : ℝ) < (1 / 2 : ℝ) * Real.logb 2 3 := by linarith
    exact this.trans_le (hmin_eq ▸ hgood_sim)
  have hrig_ge1 : (1 : ℝ) ≤ (G.rigidity 1 : ℝ) := by
    have h0_nat : 0 < G.rigidity 1 := by exact_mod_cast hrig_pos
    exact_mod_cast h0_nat
  exact ⟨C, G, hG, by rw [Fintype.card_fin, hC_dim], hd, hrig_lb, hrig_ge1,
    rigidity_transpose_eq G 1⟩

end PaperLib.InformationTheory.Coding

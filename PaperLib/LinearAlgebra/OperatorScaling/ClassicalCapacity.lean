module

public import PaperLib.LinearAlgebra.OperatorScaling.Capacity
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Classical Matrix Capacity, Approximate Fixed Points, and Tensor Multiplicativity

Quantitative theory of classical nonnegative matrix capacity and quantum operator capacity:
- Gurvits--Yianilos classical nonnegative matrix capacity $\mathrm{cap}_{\mathrm{cl}}(B)$, the
  doubly stochastic lower bound $\mathrm{cap}_{\mathrm{cl}}(D) \ge 1$, the Hall-marriage permanent
  deficit decomposition $B = \lambda D + Z$ with $\lambda \ge 1 - \sqrt{n \varepsilon}$, and
  almost-doubly-stochastic capacity lower bounds.
- Converse capacity-near-$1$ bound, $\varepsilon$-approximate fixed points
  $\mathrm{Fixed}(T_A, \varepsilon)$, and approximate capacity minimizer characterizations.
- Exact multiplicativity of operator capacity under Kronecker tensor products.

## Main declarations

- `classicalCapacitySet`, `classicalCapacity`, `classicalCapacitySet_nonempty`,
  `bddBelow_classicalCapacitySet`, `classicalCapacity_nonneg`, `classicalCapacity_le_prod`,
  `one_le_classicalCapacity_of_mem_doublyStochastic`,
  `one_div_card_le_sum_col_sq_of_permanent_zero`.
-/

@[expose] public section

open scoped Kronecker MatrixOrder ComplexOrder

namespace Matrix

section ClassicalCapacity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Set of products `∏ i, (B *ᵥ x) i` over positive unit-product vectors `x : n → ℝ`. -/
def classicalCapacitySet (B : Matrix n n ℝ) : Set ℝ :=
  { r : ℝ | ∃ x : n → ℝ, (∀ i, 0 < x i) ∧ (∏ i, x i = 1) ∧ (∏ i, (B *ᵥ x) i) = r }

omit [DecidableEq n] in
theorem classicalCapacitySet_def (B : Matrix n n ℝ) :
    classicalCapacitySet B =
      { r : ℝ | ∃ x : n → ℝ, (∀ i, 0 < x i) ∧ (∏ i, x i = 1) ∧ (∏ i, (B *ᵥ x) i) = r } :=
  rfl

/-- Gurvits--Yianilos classical capacity $\mathrm{cap}_{\mathrm{cl}}(B) = \inf\{\prod_i (B x)_i \mid
x > 0,\, \prod_i x_i = 1\}$ of a real matrix `B`. -/
noncomputable def classicalCapacity (B : Matrix n n ℝ) : ℝ :=
  sInf (classicalCapacitySet B)

omit [DecidableEq n] in
theorem classicalCapacity_def (B : Matrix n n ℝ) :
    classicalCapacity B = sInf (classicalCapacitySet B) :=
  rfl

omit [DecidableEq n] in
theorem classicalCapacitySet_nonempty (B : Matrix n n ℝ) :
    (classicalCapacitySet B).Nonempty :=
  ⟨∏ i, (B *ᵥ fun _ ↦ 1) i, (fun _ ↦ 1), fun _ ↦ one_pos, Finset.prod_const_one, rfl⟩

omit [DecidableEq n] in
theorem bddBelow_classicalCapacitySet {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    BddBelow (classicalCapacitySet B) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, _, rfl⟩
  exact Finset.prod_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hx j).le

omit [DecidableEq n] in
theorem classicalCapacity_nonneg {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    0 ≤ classicalCapacity B := by
  refine le_csInf (classicalCapacitySet_nonempty B) ?_
  rintro _ ⟨x, hx, _, rfl⟩
  exact Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hx j).le

omit [DecidableEq n] in
theorem classicalCapacity_le_prod {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {x : n → ℝ} (hx : ∀ i, 0 < x i) (hprod : ∏ i, x i = 1) :
    classicalCapacity B ≤ ∏ i, (B *ᵥ x) i := by
  have hm : (∏ i, (B *ᵥ x) i) ∈ classicalCapacitySet B := ⟨x, hx, hprod, rfl⟩
  exact csInf_le (bddBelow_classicalCapacitySet hB) hm

omit [DecidableEq n] in
private lemma prod_univ_le_prod_univ {f g : n → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    ∏ i, f i ≤ ∏ i, g i := by
  have hs : ∀ s : Finset n, ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := fun s ↦ by
    refine Finset.cons_induction (by simp) (fun a t _ ih ↦ ?_) s
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul_le_mul (hfg a) ih (Finset.prod_nonneg fun i _ ↦ hf i) ((hf a).trans (hfg a))
  exact hs Finset.univ

/-- Every doubly stochastic matrix `D` satisfies `1 ≤ classicalCapacity D`. -/
theorem one_le_classicalCapacity_of_mem_doublyStochastic {D : Matrix n n ℝ}
    (hD : D ∈ doublyStochastic ℝ n) :
    1 ≤ classicalCapacity D := by
  refine le_csInf (classicalCapacitySet_nonempty D) ?_
  rintro _ ⟨x, hx, hprod, rfl⟩
  have hrow_le : ∀ i : n, (∏ j : n, (x j) ^ (D i j)) ≤ (D *ᵥ x) i := fun i ↦ by
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun j ↦ D i j) x
      (fun j _ ↦ nonneg_of_mem_doublyStochastic hD) (sum_row_of_mem_doublyStochastic hD i)
      (fun j _ ↦ (hx j).le)
    simpa [mulVec, dotProduct] using hamgm
  have hprod_le : (∏ i : n, ∏ j : n, (x j) ^ (D i j)) ≤ ∏ i : n, (D *ᵥ x) i :=
    prod_univ_le_prod_univ (fun _ ↦ Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hx j).le _)
      hrow_le
  have hswap : (∏ i : n, ∏ j : n, (x j) ^ (D i j)) = 1 := by
    rw [Finset.prod_comm]
    have hcol : ∀ j : n, (∏ i : n, (x j) ^ (D i j)) = x j := fun j ↦ by
      have hsum_rpow : ∀ s : Finset n,
          (∏ i ∈ s, (x j) ^ (D i j)) = (x j) ^ (∑ i ∈ s, D i j) := by
        intro s
        refine Finset.cons_induction (by simp) (fun a s has ih ↦ ?_) s
        rw [Finset.prod_cons, Finset.sum_cons, Real.rpow_add (hx j), ih]
      rw [hsum_rpow Finset.univ, sum_col_of_mem_doublyStochastic hD j, Real.rpow_one]
    simp_rw [hcol]
    exact hprod
  rwa [hswap] at hprod_le

private lemma perm_matrix_mem_doublyStochastic (σ : Equiv.Perm n) :
    (Matrix.of fun i j : n ↦ if i = σ j then (1 : ℝ) else 0) ∈ doublyStochastic ℝ n := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro j _ hj
      split_ifs with h
      · exact absurd (σ.symm_apply_apply j ▸ congrArg σ.symm h).symm hj
      · rfl
    · intro hi; exact absurd (Finset.mem_univ _) hi
  · simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (σ j)]
    · simp
    · intro i _ hi; simp [hi]
    · intro hj; exact absurd (Finset.mem_univ _) hj

private lemma exists_smul_doublyStochastic_add_permanent_zero [Nonempty n] :
    ∀ (k : ℕ) (Z : Matrix n n ℝ),
      (∀ i j, 0 ≤ Z i j) →
      (Finset.univ.filter fun p : n × n ↦ 0 < Z p.1 p.2).card ≤ k →
      ∃ (lam : ℝ) (D R : Matrix n n ℝ),
        0 ≤ lam ∧ D ∈ doublyStochastic ℝ n ∧ (∀ i j, 0 ≤ R i j) ∧
          R.permanent = 0 ∧ Z = lam • D + R
  | 0, Z, hZ, hcard => by
      have hZ0 : Z = 0 := by
        ext i j
        have hle := hZ i j
        by_contra hne
        have hpos : 0 < Z i j := lt_of_le_of_ne hle (Ne.symm hne)
        have hmem : (i, j) ∈ Finset.univ.filter (fun p : n × n ↦ 0 < Z p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        have hpos_card : 0 < (Finset.univ.filter fun p : n × n ↦ 0 < Z p.1 p.2).card :=
          Finset.card_pos.mpr ⟨(i, j), hmem⟩
        omega
      have h1 : (1 : Matrix n n ℝ) =
          Matrix.of fun i j : n ↦ if i = (1 : Equiv.Perm n) j then 1 else 0 := by
        ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      refine ⟨0, 1, 0, le_rfl, ?_, fun _ _ ↦ le_rfl, permanent_zero, by simp [hZ0]⟩
      rw [h1]
      exact perm_matrix_mem_doublyStochastic 1
  | k + 1, Z, hZ, hcard => by
      by_cases hper : Z.permanent = 0
      · have h1 : (1 : Matrix n n ℝ) =
            Matrix.of fun i j : n ↦ if i = (1 : Equiv.Perm n) j then 1 else 0 := by
          ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
        refine ⟨0, 1, Z, le_rfl, ?_, hZ, hper, by simp⟩
        rw [h1]
        exact perm_matrix_mem_doublyStochastic 1
      · have hper_pos : 0 < Z.permanent := by
          have hnn : 0 ≤ Z.permanent := Finset.sum_nonneg fun σ _ ↦
            Finset.prod_nonneg fun i _ ↦ hZ (σ i) i
          exact lt_of_le_of_ne hnn (Ne.symm hper)
        have hex_σ : ∃ σ : Equiv.Perm n, 0 < ∏ i, Z (σ i) i := by
          by_contra! hall
          have hle0 : Z.permanent ≤ 0 := Finset.sum_nonpos fun σ _ ↦ hall σ
          linarith
        obtain ⟨σ, hσ_prod⟩ := hex_σ
        have hσ_pos : ∀ i, 0 < Z (σ i) i := fun i ↦ by
          by_contra! hle0
          have h0 : Z (σ i) i = 0 := le_antisymm hle0 (hZ (σ i) i)
          have hp0 : ∏ j, Z (σ j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
          linarith
        let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Z (σ i) i)
        have hα_pos : 0 < α := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hσ_pos i
        obtain ⟨i₀, _, hi₀⟩ :=
          Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ Z (σ i) i)
        let P : Matrix n n ℝ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
        have hP_ds : P ∈ doublyStochastic ℝ n := perm_matrix_mem_doublyStochastic σ
        let Z' : Matrix n n ℝ := Z - α • P
        have hZ'_nn : ∀ i j, 0 ≤ Z' i j := fun i j ↦ by
          dsimp only [Z', P]
          rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          split_ifs with hij
          · subst hij
            have hle : α ≤ Z (σ j) j := Finset.inf'_le _ (Finset.mem_univ j)
            linarith
          · simp [hZ i j]
        have hsub_ssub : (Finset.univ.filter fun p : n × n ↦ 0 < Z' p.1 p.2) ⊂
            (Finset.univ.filter fun p : n × n ↦ 0 < Z p.1 p.2) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(σ i₀, i₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_pos i₀⟩, ?_⟩
            rw [Finset.mem_filter, not_and]
            intro _
            have hz0 : Z' (σ i₀) i₀ = 0 := by
              have hαeq : α = Z (σ i₀) i₀ := hi₀
              simp [Z', P, hαeq]
            rw [hz0]
            exact lt_irrefl 0
          · intro ⟨i, j⟩ hp
            have hp' : 0 < Z' i j := (Finset.mem_filter.mp hp).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hPij : 0 ≤ (α • P) i j :=
              mul_nonneg hα_pos.le (nonneg_of_mem_doublyStochastic hP_ds)
            have : Z i j = Z' i j + (α • P) i j := by simp [Z']
            linarith
        have hcard' : (Finset.univ.filter fun p : n × n ↦ 0 < Z' p.1 p.2).card ≤ k := by
          have hlt := Finset.card_lt_card hsub_ssub
          omega
        obtain ⟨lam', D', R, hlam', hD'_ds, hR_nn, hR_per, hZ'_eq⟩ :=
          exists_smul_doublyStochastic_add_permanent_zero k Z' hZ'_nn hcard'
        have htot_pos : 0 < α + lam' := by linarith
        let D : Matrix n n ℝ := (α / (α + lam')) • P + (lam' / (α + lam')) • D'
        have hD_ds : D ∈ doublyStochastic ℝ n := by
          refine convex_doublyStochastic hP_ds hD'_ds (by positivity) (by positivity) ?_
          field_simp [htot_pos.ne']
        refine ⟨α + lam', D, R, htot_pos.le, hD_ds, hR_nn, hR_per, ?_⟩
        have hscale : (α + lam') • D = α • P + lam' • D' := by
          simp only [D, smul_add, smul_smul]
          have h1 : (α + lam') * (α / (α + lam')) = α := mul_div_cancel₀ α htot_pos.ne'
          have h2 : (α + lam') * (lam' / (α + lam')) = lam' := mul_div_cancel₀ lam' htot_pos.ne'
          rw [h1, h2]
        calc Z = α • P + Z' := by simp [Z']
          _ = α • P + (lam' • D' + R) := by rw [hZ'_eq]
          _ = (α + lam') • D + R := by rw [hscale, add_assoc]

/-- Hall-marriage lower bound for row-stochastic matrices of permanent zero:
if `C ≥ 0` on a nonempty type `n` has unit row sums and `C.permanent = 0`, then
`1 / card n ≤ ∑ j, ((∑ i, C i j) - 1)^2`. -/
theorem one_div_card_le_sum_col_sq_of_permanent_zero [Nonempty n] {C : Matrix n n ℝ}
    (hC_nn : ∀ i j, 0 ≤ C i j) (hrow : ∀ i, ∑ j, C i j = 1) (hper : C.permanent = 0) :
    1 / (Fintype.card n : ℝ) ≤ ∑ j, ((∑ i, C i j) - 1) ^ 2 := by
  let t : n → Finset n := fun i ↦ Finset.univ.filter fun j ↦ 0 < C i j
  have hnot_hall : ¬ ∀ s : Finset n, s.card ≤ (s.biUnion t).card := by
    intro hhall
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
    let σ : Equiv.Perm n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hpos_σ : 0 < ∏ i, Cᵀ (σ i) i := by
      refine Finset.prod_pos fun i _ ↦ ?_
      have hi := (Finset.mem_filter.mp (hf_mem i)).2
      simpa [σ, transpose_apply] using hi
    have hper_pos : 0 < Cᵀ.permanent := by
      rw [permanent, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
      have hrest : 0 ≤ ∑ τ ∈ Finset.univ.erase σ, ∏ i, Cᵀ (τ i) i :=
        Finset.sum_nonneg fun τ _ ↦ Finset.prod_nonneg fun i _ ↦ hC_nn i (τ i)
      linarith
    rw [permanent_transpose, hper] at hper_pos
    exact lt_irrefl 0 hper_pos
  push Not at hnot_hall
  obtain ⟨S, hS_lt⟩ := hnot_hall
  let T : Finset n := S.biUnion t
  have hsum_ST : (S.card : ℝ) ≤ ∑ j ∈ T, ∑ i : n, C i j := by
    have hrow_T : ∀ i ∈ S, ∑ j ∈ T, C i j = 1 := fun i hiS ↦ by
      rw [← hrow i]
      refine Finset.sum_subset (Finset.subset_univ T) fun j _ hjT ↦ ?_
      have hle0 : C i j ≤ 0 := by
        by_contra! hpos
        exact hjT
          (Finset.mem_biUnion.mpr ⟨i, hiS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩)
      exact le_antisymm hle0 (hC_nn i j)
    calc (S.card : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by simp
      _ = ∑ i ∈ S, ∑ j ∈ T, C i j := Finset.sum_congr rfl fun i hi ↦ (hrow_T i hi).symm
      _ = ∑ j ∈ T, ∑ i ∈ S, C i j := Finset.sum_comm
      _ ≤ ∑ j ∈ T, ∑ i : n, C i j := Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ hC_nn i j
  have hdiff_ge : 1 ≤ ∑ j ∈ T, ((∑ i : n, C i j) - 1) := by
    have hnat : T.card + 1 ≤ S.card := hS_lt
    have hcast : (T.card : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast hnat
    have hsum1 : ∑ j ∈ T, ((∑ i : n, C i j) - 1) = (∑ j ∈ T, ∑ i : n, C i j) - T.card := by
      simp [Finset.sum_sub_distrib]
    linarith
  have hcs : (∑ j ∈ T, ((∑ i : n, C i j) - 1)) ^ 2 ≤
      (T.card : ℝ) * ∑ j ∈ T, ((∑ i : n, C i j) - 1) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1 : ℝ)) (fun j ↦ (∑ i : n, C i j) - 1)
  have hT_le_N : (T.card : ℝ) ≤ Fintype.card n := by exact_mod_cast Finset.card_le_univ T
  have hN_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have h1_le : 1 ≤ (Fintype.card n : ℝ) * ∑ j : n, ((∑ i : n, C i j) - 1) ^ 2 := by
    calc (1 : ℝ) ≤ (∑ j ∈ T, ((∑ i : n, C i j) - 1)) ^ 2 := by nlinarith
      _ ≤ (T.card : ℝ) * ∑ j ∈ T, ((∑ i : n, C i j) - 1) ^ 2 := hcs
      _ ≤ (Fintype.card n : ℝ) * ∑ j ∈ T, ((∑ i : n, C i j) - 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hT_le_N (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ (Fintype.card n : ℝ) * ∑ j : n, ((∑ i : n, C i j) - 1) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) hN_pos.le
  rwa [div_le_iff₀ hN_pos, mul_comm]

/-- **Almost Doubly Stochastic Matrix Decomposition**:
for `B ≥ 0` on a nonempty type `n` with unit row sums and column-sum squared error `≤ ε` (`0 ≤ ε`),
there exist `D ∈ doublyStochastic ℝ n`, `Z ≥ 0`, and `lam ≥ 0` with `1 - √(n * ε) ≤ lam` and
`B = lam • D + Z`. -/
theorem exists_doublyStochastic_decomp [Nonempty n] {B : Matrix n n ℝ} {ε : ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j = 1)
    (hcol : ∑ j, ((∑ i, B i j) - 1) ^ 2 ≤ ε) :
    ∃ (lam : ℝ) (D Z : Matrix n n ℝ),
      0 ≤ lam ∧ 1 - Real.sqrt (Fintype.card n * ε) ≤ lam ∧
        D ∈ doublyStochastic ℝ n ∧ (∀ i j, 0 ≤ Z i j) ∧ B = lam • D + Z := by
  obtain ⟨lam, D, Z, hlam_nn, hD_ds, hZ_nn, hZ_per, hB_eq⟩ :=
    exists_smul_doublyStochastic_add_permanent_zero (Fintype.card (n × n)) B hB_nn
      (Finset.card_le_univ _)
  refine ⟨lam, D, Z, hlam_nn, ?_, hD_ds, hZ_nn, hB_eq⟩
  have hlam_le_one : lam ≤ 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have hr : ∑ j, (lam • D + Z) i₀ j = 1 := hB_eq ▸ hrow i₀
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_row_of_mem_doublyStochastic hD_ds i₀, mul_one] at hr
    have hZ_row_nn : 0 ≤ ∑ j, Z i₀ j := Finset.sum_nonneg fun j _ ↦ hZ_nn i₀ j
    linarith
  by_cases hlam1 : lam = 1
  · subst hlam1
    linarith [Real.sqrt_nonneg (Fintype.card n * ε)]
  · have h1mlam_pos : 0 < 1 - lam := by
      have : lam < 1 := lt_of_le_of_ne hlam_le_one hlam1
      linarith
    let C : Matrix n n ℝ := (1 - lam)⁻¹ • Z
    have hC_nn : ∀ i j, 0 ≤ C i j := fun i j ↦
      mul_nonneg (inv_nonneg.mpr h1mlam_pos.le) (hZ_nn i j)
    have hCrow : ∀ i, ∑ j, C i j = 1 := fun i ↦ by
      have hr : ∑ j, (lam • D + Z) i j = 1 := hB_eq ▸ hrow i
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_row_of_mem_doublyStochastic hD_ds i, mul_one] at hr
      dsimp only [C]
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      have hZr : ∑ j, Z i j = 1 - lam := by linarith
      rw [hZr, inv_mul_cancel₀ h1mlam_pos.ne']
    have hCper : C.permanent = 0 := by
      rw [permanent_smul, hZ_per, mul_zero]
    have hhall := one_div_card_le_sum_col_sq_of_permanent_zero hC_nn hCrow hCper
    have hCcol : ∑ j, ((∑ i, C i j) - 1) ^ 2 =
        (1 - lam)⁻¹ ^ 2 * ∑ j, ((∑ i, B i j) - 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hBj : ∑ i, B i j = lam + ∑ i, Z i j := by
        rw [hB_eq]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, sum_col_of_mem_doublyStochastic hD_ds j, mul_one]
      have hCj : ∑ i, C i j = (1 - lam)⁻¹ * ∑ i, Z i j := by
        dsimp only [C]
        simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [hBj, hCj]
      field_simp [h1mlam_pos.ne']
      ring
    rw [hCcol] at hhall
    have hN_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
    have hsq_le : (1 - lam) ^ 2 ≤ Fintype.card n * ε := by
      have hm := mul_le_mul_of_nonneg_left hhall (sq_nonneg (1 - lam))
      have hrhs : (1 - lam) ^ 2 * ((1 - lam)⁻¹ ^ 2 * ∑ j, ((∑ i, B i j) - 1) ^ 2) =
          ∑ j, ((∑ i, B i j) - 1) ^ 2 := by
        field_simp [h1mlam_pos.ne']
      rw [hrhs] at hm
      have h1 : (1 - lam) ^ 2 / Fintype.card n ≤ ε := by
        simpa [div_eq_mul_inv] using hm.trans hcol
      rwa [div_le_iff₀ hN_pos, mul_comm] at h1
    have hsqrt : 1 - lam ≤ Real.sqrt (Fintype.card n * ε) := by
      rw [← Real.sqrt_sq h1mlam_pos.le]
      exact Real.sqrt_le_sqrt hsq_le
    linarith

omit [DecidableEq n] in
/-- **Classical Almost Doubly Stochastic Capacity Lower Bound** (under the sharp nonnegativity
guard `ε ≤ 1 / card n`). -/
theorem classicalCapacity_ge_of_row_sum_eq_one [Nonempty n] {B : Matrix n n ℝ} {ε : ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j = 1)
    (hcol : ∑ j, ((∑ i, B i j) - 1) ^ 2 ≤ ε) (hε_le : ε ≤ 1 / (Fintype.card n : ℝ)) :
    (1 - Real.sqrt (Fintype.card n * ε)) ^ Fintype.card n ≤ classicalCapacity B := by
  classical
  obtain ⟨lam, D, Z, hlam_nn, hlam_lb, hD_ds, hZ_nn, hB_eq⟩ :=
    exists_doublyStochastic_decomp hB_nn hrow hcol
  have h1_nn : 0 ≤ 1 - Real.sqrt (Fintype.card n * ε) := by
    have hN_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
    have hmul : Fintype.card n * ε ≤ 1 := by
      calc (Fintype.card n : ℝ) * ε ≤ (Fintype.card n : ℝ) * (1 / Fintype.card n) :=
            mul_le_mul_of_nonneg_left hε_le hN_pos.le
        _ = 1 := by field_simp [hN_pos.ne']
    linarith [Real.sqrt_le_one.mpr hmul]
  refine le_csInf (classicalCapacitySet_nonempty B) ?_
  rintro _ ⟨x, hx, hprod, rfl⟩
  have hD_prod : 1 ≤ ∏ i, (D *ᵥ x) i :=
    (one_le_classicalCapacity_of_mem_doublyStochastic hD_ds).trans
      (classicalCapacity_le_prod (fun _ _ ↦ nonneg_of_mem_doublyStochastic hD_ds) hx hprod)
  have hpoint : ∀ i : n, lam * (D *ᵥ x) i ≤ (B *ᵥ x) i := fun i ↦ by
    rw [hB_eq, add_mulVec, smul_mulVec]
    have hZx : 0 ≤ (Z *ᵥ x) i := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hZ_nn i j) (hx j).le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hDx_nn : ∀ i : n, 0 ≤ (D *ᵥ x) i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hD_ds) (hx j).le
  calc (1 - Real.sqrt (Fintype.card n * ε)) ^ Fintype.card n
      ≤ lam ^ Fintype.card n := pow_le_pow_left₀ h1_nn hlam_lb _
    _ ≤ lam ^ Fintype.card n * ∏ i, (D *ᵥ x) i :=
        le_mul_of_one_le_right (pow_nonneg hlam_nn _) hD_prod
    _ = ∏ i, (lam * (D *ᵥ x) i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    _ ≤ ∏ i, (B *ᵥ x) i :=
        prod_univ_le_prod_univ (fun i ↦ mul_nonneg hlam_nn (hDx_nn i)) hpoint

omit [DecidableEq n] in
/-- Column-stochastic dual form of `classicalCapacity_ge_of_row_sum_eq_one` (`∑ i, B i j = 1`
and `∑ i, (r_i - 1)^2 ≤ ε ≤ 1 / card n`). -/
theorem classicalCapacity_ge_of_col_sum_eq_one [Nonempty n] {B : Matrix n n ℝ} {ε : ℝ}
    (hB_nn : ∀ i j, 0 ≤ B i j) (hcol : ∀ j, ∑ i, B i j = 1)
    (hrow : ∑ i, ((∑ j, B i j) - 1) ^ 2 ≤ ε) (hε_le : ε ≤ 1 / (Fintype.card n : ℝ)) :
    (1 - Real.sqrt (Fintype.card n * ε)) ^ Fintype.card n ≤ classicalCapacity B := by
  classical
  obtain ⟨lam, D₀, Z₀, hlam_nn, hlam_lb, hD₀_ds, hZ₀_nn, hBT_eq⟩ :=
    exists_doublyStochastic_decomp (B := Bᵀ) (fun i j ↦ hB_nn j i) hcol hrow
  have hD_ds : D₀ᵀ ∈ doublyStochastic ℝ n := transpose_mem_doublyStochastic_iff.mpr hD₀_ds
  have hB_eq : B = lam • D₀ᵀ + Z₀ᵀ := by
    have := congrArg Matrix.transpose hBT_eq
    simpa [transpose_add, transpose_smul] using this
  have h1_nn : 0 ≤ 1 - Real.sqrt (Fintype.card n * ε) := by
    have hN_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
    have hmul : Fintype.card n * ε ≤ 1 := by
      calc (Fintype.card n : ℝ) * ε ≤ (Fintype.card n : ℝ) * (1 / Fintype.card n) :=
            mul_le_mul_of_nonneg_left hε_le hN_pos.le
        _ = 1 := by field_simp [hN_pos.ne']
    linarith [Real.sqrt_le_one.mpr hmul]
  refine le_csInf (classicalCapacitySet_nonempty B) ?_
  rintro _ ⟨x, hx, hprod, rfl⟩
  have hD_prod : 1 ≤ ∏ i, (D₀ᵀ *ᵥ x) i :=
    (one_le_classicalCapacity_of_mem_doublyStochastic hD_ds).trans
      (classicalCapacity_le_prod (fun _ _ ↦ nonneg_of_mem_doublyStochastic hD_ds) hx hprod)
  have hpoint : ∀ i : n, lam * (D₀ᵀ *ᵥ x) i ≤ (B *ᵥ x) i := fun i ↦ by
    rw [hB_eq, add_mulVec, smul_mulVec]
    have hZx : 0 ≤ (Z₀ᵀ *ᵥ x) i := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hZ₀_nn j i) (hx j).le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hDx_nn : ∀ i : n, 0 ≤ (D₀ᵀ *ᵥ x) i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hD_ds) (hx j).le
  calc (1 - Real.sqrt (Fintype.card n * ε)) ^ Fintype.card n
      ≤ lam ^ Fintype.card n := pow_le_pow_left₀ h1_nn hlam_lb _
    _ ≤ lam ^ Fintype.card n * ∏ i, (D₀ᵀ *ᵥ x) i :=
        le_mul_of_one_le_right (pow_nonneg hlam_nn _) hD_prod
    _ = ∏ i, (lam * (D₀ᵀ *ᵥ x) i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    _ ≤ ∏ i, (B *ᵥ x) i :=
        prod_univ_le_prod_univ (fun i ↦ mul_nonneg hlam_nn (hDx_nn i)) hpoint

end ClassicalCapacity

section QuantumAlmostDSAndFixedPts

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

private lemma sum_diag_hermitian_sq_le_trace_sq {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∑ i : n, ((H i i).re) ^ 2 ≤ ((H ^ 2).trace).re := by
  have hdiag : ∀ i : n, ((H i i).re) ^ 2 ≤ ((H ^ 2) i i).re := fun i ↦ by
    have hii_im : (H i i).im = 0 := by
      have := congrArg Complex.im (hH.apply i i)
      simp at this
      linarith
    have hH2 : (H ^ 2) i i = ∑ j : n, H i j * star (H i j) := by
      rw [sq, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hH.apply i j]
      simp
    rw [hH2, Complex.re_sum]
    have hle := Finset.single_le_sum (f := fun j ↦ (H i j * star (H i j)).re)
      (fun j _ ↦ by
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
          mul_neg, sub_neg_eq_add]
        nlinarith)
      (Finset.mem_univ i)
    have hii_sq : (H i i * star (H i i)).re = ((H i i).re) ^ 2 := by
      simp [Complex.mul_re, hii_im, sq]
    linarith
  simpa [Matrix.trace, Complex.re_sum] using Finset.sum_le_sum fun i _ ↦ hdiag i

/-- **Quantum Almost Doubly Stochastic Capacity Lower Bound** (under `ε ≤ 1 / card n`). -/
theorem operatorCapacity_ge_of_isTracePreserving_trace_sq_le [Nonempty n]
    {A : ι → Matrix n n ℂ} {ε : ℝ}
    (htp : IsTracePreservingKraus A)
    (htr : (((krausApply A 1 - 1) ^ 2).trace).re ≤ ε)
    (hε_le : ε ≤ 1 / (Fintype.card n : ℝ)) :
    (1 - Real.sqrt (Fintype.card n * ε)) ^ Fintype.card n ≤ operatorCapacity A := by
  refine le_csInf (operatorCapacitySet_nonempty A) ?_
  rintro _ ⟨X, hX, hdX, rfl⟩
  set lam := hX.isHermitian.eigenvalues
  set V : Matrix n n ℂ := hX.isHermitian.eigenvectorUnitary.1
  have hlam_pos : ∀ j, 0 < lam j := hX.eigenvalues_pos
  have hlam_prod : ∏ j, lam j = 1 := by
    have hd := congrArg Complex.re hX.isHermitian.det_eq_prod_eigenvalues
    rw [hdX, Complex.one_re] at hd
    have hp : (∏ j, (lam j : ℂ)).re = ∏ j, lam j := by
      rw [← Complex.ofReal_prod Finset.univ (fun j ↦ lam j), Complex.ofReal_re]
    exact hp.symm.trans hd.symm
  set Q := krausApply A X
  have hQ_psd : Q.PosSemidef := hX.posSemidef.krausApply A
  set sig := hQ_psd.isHermitian.eigenvalues
  set U : Matrix n n ℂ := hQ_psd.isHermitian.eigenvectorUnitary.1
  have hQ_det : (Q.det).re = ∏ i, sig i := by
    have hd := congrArg Complex.re hQ_psd.isHermitian.det_eq_prod_eigenvalues
    have hp : (∏ i, (sig i : ℂ)).re = ∏ i, sig i := by
      rw [← Complex.ofReal_prod Finset.univ (fun i ↦ sig i), Complex.ofReal_re]
    exact hd.trans hp
  let E : n → Matrix n n ℂ := fun j ↦ Matrix.of fun r c ↦ V r j * star (V c j)
  have hE_psd : ∀ j, (E j).PosSemidef := fun j ↦ by
    let v : Matrix n Unit ℂ := Matrix.of fun r _ ↦ V r j
    have heq : E j = v * vᴴ := by
      ext r c; simp [E, v, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq]; exact posSemidef_self_mul_conjTranspose v
  have hVV' : V * Vᴴ = 1 := by
    simpa [V, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  have hV'V : Vᴴ * V = 1 := by
    simpa [V, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hQ_psd.isHermitian.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hQ_psd.isHermitian.eigenvectorUnitary
  have hE_sum : ∑ j, E j = 1 := by
    ext r c; rw [Matrix.sum_apply, ← hVV']
    simp [E, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hE_tr : ∀ j, (E j).trace = 1 := fun j ↦ by
    have hjj := congrArg (fun M ↦ M j j) hV'V
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
    rw [← hjj, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [E, Matrix.conjTranspose_apply, mul_comm]
  have hX_decomp : X = ∑ j, (lam j : ℂ) • E j := by
    have hsp : X = V * diagonal (fun j ↦ (lam j : ℂ)) * Vᴴ := by
      simpa [V, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc,
        Function.comp_def] using hX.isHermitian.spectral_theorem
    rw [hsp]; ext r c; rw [Matrix.sum_apply]
    simp only [E, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  let B : Matrix n n ℝ := Matrix.of fun i j ↦ ((Uᴴ * krausApply A (E j) * U) i i).re
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦
    (RCLike.nonneg_iff.mp (((hE_psd j).krausApply A).conjTranspose_mul_mul_same U).diag_nonneg).1
  have hB_col : ∀ j, ∑ i, B i j = 1 := fun j ↦ by
    change ∑ i, ((Uᴴ * krausApply A (E j) * U) i i).re = 1
    rw [← Complex.re_sum]
    change ((Uᴴ * krausApply A (E j) * U).trace).re = 1
    rw [trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul, htp.trace_krausApply (E j),
      hE_tr j, Complex.one_re]
  have hB_row_err : ∑ i, ((∑ j, B i j) - 1) ^ 2 ≤ ε := by
    let H := Uᴴ * (krausApply A 1 - 1) * U
    have hH_herm : H.IsHermitian := by
      have h1 : (krausApply A 1 - 1).IsHermitian :=
        (isHermitian_one.krausApply A).sub isHermitian_one
      dsimp only [H]
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h1.eq,
        Matrix.mul_assoc]
    have hH_diag : ∀ i, (∑ j, B i j) - 1 = (H i i).re := fun i ↦ by
      change (∑ j, ((Uᴴ * krausApply A (E j) * U) i i).re) - 1 = _
      have hlin : ∑ j, krausApply A (E j) = krausApply A (∑ j, E j) :=
        (map_sum (krausMapLin A) E Finset.univ).symm
      rw [← Complex.re_sum, ← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum, hlin, hE_sum]
      have hsub : H = Uᴴ * krausApply A 1 * U - 1 := by
        simp only [H, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU'U]
      have hii := congrArg (fun M ↦ (M i i).re) hsub
      simpa [Matrix.sub_apply, Matrix.one_apply_eq] using hii.symm
    simp_rw [hH_diag]
    have hH2_tr : ((H ^ 2).trace).re = (((krausApply A 1 - 1) ^ 2).trace).re := by
      have hH2 : H ^ 2 = Uᴴ * (krausApply A 1 - 1) ^ 2 * U := by
        have hmid : (Uᴴ * (krausApply A 1 - 1) * U) * (Uᴴ * (krausApply A 1 - 1) * U) =
            Uᴴ * ((krausApply A 1 - 1) * (U * Uᴴ) * (krausApply A 1 - 1)) * U := by
          simp only [Matrix.mul_assoc]
        dsimp only [H]
        rw [sq, hmid, hUU', Matrix.mul_one, ← sq]
      rw [hH2, trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
    exact (sum_diag_hermitian_sq_le_trace_sq hH_herm).trans (hH2_tr ▸ htr)
  have hsig_eq : sig = B *ᵥ lam := by
    ext i
    have hQsp : Uᴴ * Q * U = diagonal (fun k ↦ (sig k : ℂ)) := by
      have hsp : Q = U * diagonal (fun k ↦ (sig k : ℂ)) * Uᴴ := by
        simpa [U, sig, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc,
          Function.comp_def] using hQ_psd.isHermitian.spectral_theorem
      calc Uᴴ * Q * U
          = (Uᴴ * U) * diagonal (fun k ↦ (sig k : ℂ)) * (Uᴴ * U) := by
            rw [hsp]; simp only [Matrix.mul_assoc]
        _ = diagonal (fun k ↦ (sig k : ℂ)) := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
    have hii := congrArg (fun M ↦ (M i i).re) hQsp
    simp only [diagonal_apply_eq, Complex.ofReal_re] at hii
    rw [← hii]
    have hQX : Q = ∑ j, (lam j : ℂ) • krausApply A (E j) := by
      have hlin : krausApply A (∑ j, (lam j : ℂ) • E j) =
          ∑ j, krausApply A ((lam j : ℂ) • E j) :=
        map_sum (krausMapLin A) (fun j ↦ (lam j : ℂ) • E j) Finset.univ
      rw [show Q = krausApply A X from rfl, hX_decomp, hlin]
      exact Finset.sum_congr rfl fun j _ ↦ krausApply_smul A _ _
    rw [hQX, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Complex.re_sum]
    simp only [B, mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
  rw [hQ_det, hsig_eq]
  exact (classicalCapacity_ge_of_col_sum_eq_one hB_nn hB_col hB_row_err hε_le).trans
    (classicalCapacity_le_prod hB_nn hlam_pos hlam_prod)

private lemma log_one_add_le_aux {u : ℝ} (hu_gt : -1 < u) (hu_le : u ≤ 2) :
    Real.log (1 + u) ≤ u - u ^ 2 / 6 := by
  have h1u : 0 < 1 + u := by linarith
  rw [Real.log_le_iff_le_exp h1u]
  by_cases hu0 : u ≤ 0
  · set t := -u
    have ht0 : 0 ≤ t := by linarith
    set z := t / 2 + t ^ 2 / 12
    have hz1 : 0 ≤ 1 - z := by simp only [z, t]; nlinarith
    have hexp_z : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
    have hsq_z : (1 - z) ^ 2 ≤ Real.exp (u - u ^ 2 / 6) := by
      have hmul : (1 - z) ^ 2 ≤ Real.exp (-z) * Real.exp (-z) := by
        simpa [sq] using mul_le_mul hexp_z hexp_z hz1 (Real.exp_pos (-z)).le
      rw [← Real.exp_add] at hmul
      have harg : -z + -z = u - u ^ 2 / 6 := by simp only [z, t]; ring
      rwa [harg] at hmul
    have hid : (1 - z) ^ 2 - (1 + u) = t ^ 2 / 12 + t ^ 3 / 12 + t ^ 4 / 144 := by
      simp only [z, t]; ring
    have hpoly : 1 + u ≤ (1 - z) ^ 2 := by
      nlinarith [sq_nonneg t, pow_nonneg ht0 3, pow_nonneg ht0 4]
    exact hpoly.trans hsq_z
  · push Not at hu0
    set x := u - u ^ 2 / 6
    have hx0 : 0 ≤ x := by simp only [x]; nlinarith
    have hquad := Real.quadratic_le_exp_of_nonneg hx0
    have hid : (1 + x + x ^ 2 / 2) - (1 + u) = u ^ 2 * ((6 - u) ^ 2 - 12) / 72 := by
      simp only [x]; ring
    have h6 : 16 ≤ (6 - u) ^ 2 := by nlinarith
    exact (by nlinarith : 1 + u ≤ 1 + x + x ^ 2 / 2).trans hquad

private lemma posDef_det_re_lt_exp_neg_inv_six_of_one_lt {M : Matrix n n ℂ} (hM : M.PosDef)
    (htr : (M.trace).re = Fintype.card n) (hgt : 1 < (((M - 1) ^ 2).trace).re) :
    (M.det).re < Real.exp (- 1 / 6) := by
  set μ := hM.isHermitian.eigenvalues
  set U : Matrix n n ℂ := hM.isHermitian.eigenvectorUnitary.1
  have hμ : ∀ i, 0 < μ i := hM.eigenvalues_pos
  have hdet : (M.det).re = ∏ i, μ i := by
    have hd := congrArg Complex.re hM.isHermitian.det_eq_prod_eigenvalues
    have hp : (∏ i, (μ i : ℂ)).re = ∏ i, μ i := by
      rw [← Complex.ofReal_prod Finset.univ (fun i ↦ μ i), Complex.ofReal_re]
    exact hd.trans hp
  have hsum : ∑ i, μ i = Fintype.card n := by
    have ht : (M.trace).re = ∑ i, μ i := by
      simpa using congrArg Complex.re hM.isHermitian.trace_eq_sum_eigenvalues
    linarith
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hsq : ∑ i, (μ i - 1) ^ 2 = (((M - 1) ^ 2).trace).re := by
    have hMeq : M = U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by
      simpa [U, μ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc,
        Function.comp_def] using hM.isHermitian.spectral_theorem
    have hd_sub : diagonal (fun i ↦ (μ i : ℂ)) - 1 =
        diagonal (fun i ↦ ((μ i - 1 : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hM1 : M - 1 = U * diagonal (fun i ↦ ((μ i - 1 : ℝ) : ℂ)) * Uᴴ := by
      calc M - 1
          = U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ - U * (1 : Matrix n n ℂ) * Uᴴ := by
            rw [← hMeq, Matrix.mul_one, hUU']
        _ = U * (diagonal (fun i ↦ (μ i : ℂ)) - 1) * Uᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = U * diagonal (fun i ↦ ((μ i - 1 : ℝ) : ℂ)) * Uᴴ := by rw [hd_sub]
    have hM1_sq : (M - 1) ^ 2 = U * diagonal (fun i ↦ (((μ i - 1) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      have hmid : (U * diagonal (fun i ↦ ((μ i - 1 : ℝ) : ℂ)) * Uᴴ) *
          (U * diagonal (fun i ↦ ((μ i - 1 : ℝ) : ℂ)) * Uᴴ) =
          U * (diagonal (fun i ↦ ((μ i - 1 : ℝ) : ℂ)) * (Uᴴ * U) *
            diagonal (fun i ↦ ((μ i - 1 : ℝ) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      rw [sq, hM1, hmid, hU'U, Matrix.mul_one, diagonal_mul_diagonal]
      congr 2; funext i; simp [sq]
    have htr_sq : ((M - 1) ^ 2).trace = ∑ i, (((μ i - 1) ^ 2 : ℝ) : ℂ) := by
      rw [hM1_sq, trace_mul_comm, ← Matrix.mul_assoc, hU'U, Matrix.one_mul, trace_diagonal]
    have hre := congrArg Complex.re htr_sq
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    exact hre.symm
  rw [hdet]
  have hprod_pos : 0 < ∏ i, μ i := Finset.prod_pos fun i _ ↦ hμ i
  rw [← Real.log_lt_iff_lt_exp hprod_pos, Real.log_prod fun i _ ↦ (hμ i).ne']
  set u : n → ℝ := fun i ↦ μ i - 1
  have hu_gt : ∀ i, -1 < u i := fun i ↦ by simp only [u]; linarith [hμ i]
  have hu_sum : ∑ i, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, sub_self]
  have hμ_eq : ∀ i, μ i = 1 + u i := fun i ↦ by simp [u]
  by_cases hall : ∀ i, u i ≤ 2
  · have hterm : ∀ i ∈ (Finset.univ : Finset n), Real.log (μ i) ≤ u i - (u i) ^ 2 / 6 :=
      fun i _ ↦ by rw [hμ_eq i]; exact log_one_add_le_aux (hu_gt i) (hall i)
    have hle := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, hu_sum, zero_sub, ← Finset.sum_div] at hle
    have hsq' : ∑ i, (u i) ^ 2 = (((M - 1) ^ 2).trace).re := hsq
    linarith
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hlog3 : Real.log 3 ≤ 4 / 3 := by
      have h2 := log_one_add_le_aux (u := 2) (by norm_num) le_rfl
      norm_num at h2
      exact h2
    have hq_pos : 0 < (1 + u i₀) / 3 := by linarith
    have hlogq : Real.log ((1 + u i₀) / 3) ≤ (1 + u i₀) / 3 - 1 :=
      Real.log_le_sub_one_of_pos hq_pos
    have hsplit : Real.log (1 + u i₀) = Real.log 3 + Real.log ((1 + u i₀) / 3) := by
      rw [← Real.log_mul (by norm_num) hq_pos.ne']; congr 1; ring
    have hi₀_lt : Real.log (μ i₀) < u i₀ - 1 / 6 := by rw [hμ_eq i₀]; linarith
    have hrest : ∀ i ∈ Finset.univ.erase i₀, Real.log (μ i) ≤ u i := fun i _ ↦ by
      rw [hμ_eq i]
      exact (Real.log_le_sub_one_of_pos (by linarith [hu_gt i])).trans (by linarith)
    have hsum_er := Finset.sum_le_sum hrest
    have hsplit_log := (Finset.add_sum_erase Finset.univ (fun i ↦ Real.log (μ i))
      (Finset.mem_univ i₀)).symm
    have hsplit_u := (Finset.add_sum_erase Finset.univ u (Finset.mem_univ i₀)).symm
    linarith

/-- **Capacity Near $1$ Implies Almost Doubly Stochastic**:
if `T_A` is trace-preserving, `δ ≤ 1 / 6`, and `Real.exp (-δ) ≤ operatorCapacity A`, then
`dsDist A ≤ 6 * δ`. -/
theorem dsDist_le_six_mul_of_operatorCapacity_ge {A : ι → Matrix n n ℂ} {δ : ℝ}
    (htp : IsTracePreservingKraus A) (hδ : δ ≤ 1 / 6)
    (hcap : Real.exp (-δ) ≤ operatorCapacity A) :
    dsDist A ≤ 6 * δ := by
  have hdet_ge : Real.exp (-δ) ≤ ((krausApply A 1).det).re :=
    hcap.trans (operatorCapacity_le_det PosDef.one det_one)
  have hpd : (krausApply A 1).PosDef := by
    refine (posSemidef_krausApply_one A).posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_
    rw [h0, Complex.zero_re] at hdet_ge
    linarith [Real.exp_pos (-δ)]
  have htr : ((krausApply A 1).trace).re = Fintype.card n := by
    rw [htp.trace_krausApply 1]; simp
  by_cases h1 : dsDist A ≤ 1
  · have hle := hpd.det_re_le_exp_neg_min_div_six htr
    rw [← dsDist_of_isTracePreserving htp, min_eq_left h1] at hle
    have hlog := Real.exp_le_exp.mp (hdet_ge.trans hle)
    linarith
  · exfalso
    push Not at h1
    rw [dsDist_of_isTracePreserving htp] at h1
    have hlt := posDef_det_re_lt_exp_neg_inv_six_of_one_lt hpd htr h1
    have hexp_le : Real.exp (- 1 / 6) ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (by linarith)
    linarith

/-- Predicate `C ∈ Fixed(T_A, ε)`: `C` and `T_A(C)` are
positive definite and `tr[(C * T_A^*(T_A(C)⁻¹) - I)^2] ≤ ε`. -/
def IsApproxFixedPt (A : ι → Matrix n n ℂ) (ε : ℝ) (C : Matrix n n ℂ) : Prop :=
  C.PosDef ∧ (krausApply A C).PosDef ∧
    (((C * krausApply (dualKraus A) (krausApply A C)⁻¹ - 1) ^ 2).trace).re ≤ ε

theorem isApproxFixedPt_def (A : ι → Matrix n n ℂ) (ε : ℝ) (C : Matrix n n ℂ) :
    IsApproxFixedPt A ε C ↔
      C.PosDef ∧ (krausApply A C).PosDef ∧
        (((C * krausApply (dualKraus A) (krausApply A C)⁻¹ - 1) ^ 2).trace).re ≤ ε :=
  Iff.rfl

private lemma trace_sq_conj_invSqrt_eq {C : Matrix n n ℂ} (hC : C.PosDef)
    {M : Matrix n n ℂ} :
    (((posSemidefSqrt hC.posSemidef * M * posSemidefSqrt hC.posSemidef - 1) ^ 2).trace).re =
      (((C * M - 1) ^ 2).trace).re := by
  set S := posSemidefSqrt hC.posSemidef
  have hSS : S * S = C := posSemidefSqrt_mul_self hC.posSemidef
  have htr : ((S * M * S - 1) ^ 2).trace = ((C * M - 1) ^ 2).trace := by
    simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    have h1 : (S * M * S).trace = (C * M).trace := by
      rw [trace_mul_comm (S * M) S, ← Matrix.mul_assoc, hSS]
    have h2 : (S * M * S * (S * M * S)).trace = (C * M * (C * M)).trace := by
      have hmid : (M * (S * S) * M * S) * S = M * C * M * C := by
        simp only [Matrix.mul_assoc, hSS]
      calc (S * M * S * (S * M * S)).trace
          = (S * (M * (S * S) * M * S)).trace := by simp only [Matrix.mul_assoc]
        _ = ((M * (S * S) * M * S) * S).trace := trace_mul_comm S _
        _ = (M * C * M * C).trace := by rw [hmid]
        _ = (C * (M * C * M)).trace := trace_mul_comm _ C
        _ = (C * M * (C * M)).trace := by simp only [Matrix.mul_assoc]
    simp [trace_sub, h1, h2]
  rw [htr]

private lemma hermitianInvSqrt_conjTranspose_mul_self {Q : Matrix n n ℂ} (hQ : Q.PosDef) :
    (hermitianInvSqrt Q)ᴴ * hermitianInvSqrt Q = Q⁻¹ := by
  rw [hQ.isHermitian_hermitianInvSqrt.eq]
  have heq : hermitianInvSqrt Q = (posSemidefSqrt hQ.posSemidef)⁻¹ := by
    rw [hermitianInvSqrt_def]
    split_ifs with h
    · rfl
    · exact absurd hQ.posSemidef h
  rw [heq, ← Matrix.mul_inv_rev, posSemidefSqrt_mul_self hQ.posSemidef]

/-- **Approximate Fixed Points Are Approximate Capacity Minimizers** (with `ε ≤ 1 / card n` on
the lower bound). -/
theorem operatorCapacity_bounds_of_isApproxFixedPt [Nonempty n]
    {A : ι → Matrix n n ℂ} {ε : ℝ} {C : Matrix n n ℂ}
    (hfix : IsApproxFixedPt A ε C) :
    (ε ≤ 1 / (Fintype.card n + 1 : ℝ) → ¬ IsRankDecreasingKraus A) ∧
      (ε ≤ 1 / (Fintype.card n : ℝ) →
        (1 - Real.sqrt (Fintype.card n * ε)) ^ Fintype.card n *
            (((krausApply A C).det).re / C.det.re) ≤
          operatorCapacity A) ∧
      operatorCapacity A ≤ ((krausApply A C).det).re / C.det.re := by
  obtain ⟨hC, hTC, htr_le⟩ := hfix
  set S := posSemidefSqrt hC.posSemidef
  have hS_pd : S.PosDef := hC.posDef_posSemidefSqrt
  have hS_herm : S.IsHermitian := posSemidefSqrt_isHermitian hC.posSemidef
  have hSS : S * S = C := posSemidefSqrt_mul_self hC.posSemidef
  set R := hermitianInvSqrt (krausApply A C)
  have hR_pd : R.PosDef := hTC.posDef_hermitianInvSqrt
  have hR_herm : R.IsHermitian := hTC.isHermitian_hermitianInvSqrt
  let Z := scaleKraus R S A
  have hZ_unital : IsUnitalKraus Z := by
    rw [isUnitalKraus_def, krausApply_scaleKraus, hS_herm.eq, Matrix.mul_one, hSS]
    exact hTC.hermitianInvSqrt_mul_self_mul
  have hRR : Rᴴ * R = (krausApply A C)⁻¹ := hermitianInvSqrt_conjTranspose_mul_self hTC
  have hZ_dual_one : krausApply (dualKraus Z) 1 =
      S * krausApply (dualKraus A) (krausApply A C)⁻¹ * S := by
    rw [dualKraus_scaleKraus, krausApply_scaleKraus, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, hS_herm.eq, Matrix.mul_one, hRR]
  have hZ_ds : dsDist Z ≤ ε := by
    rw [dsDist_of_isUnital hZ_unital, hZ_dual_one]
    exact (trace_sq_conj_invSqrt_eq hC).trans_le htr_le
  have hS_norm : ‖S.det‖ ^ 2 = C.det.re := by
    have h1 := congrArg Matrix.det hSS
    rw [det_mul, hS_pd.posSemidef.det_eq_ofReal_re, hC.posSemidef.det_eq_ofReal_re] at h1
    have hre : (S.det).re * (S.det).re = C.det.re := by exact_mod_cast h1
    rw [hS_pd.posSemidef.det_eq_ofReal_re, Complex.norm_real]
    have hpos : 0 ≤ (S.det).re := (RCLike.nonneg_iff.mp hS_pd.posSemidef.det_nonneg).1
    rw [Real.norm_of_nonneg hpos, sq, hre]
  have hZ_cap : operatorCapacity Z =
      (C.det.re / ((krausApply A C).det).re) * operatorCapacity A := by
    rw [operatorCapacity_scaleKraus hR_pd.isUnit hS_pd.isUnit, hTC.norm_sq_det_hermitianInvSqrt,
      hS_norm, div_eq_inv_mul]
  refine ⟨fun hε1 ↦ ?_, fun hεn ↦ ?_, operatorCapacity_le_det_div A hC⟩
  · have hnotZ := not_isRankDecreasingKraus_of_dsDist_le (Or.inr hZ_unital) (hZ_ds.trans hε1)
    rwa [isRankDecreasingKraus_scaleKraus_iff hR_pd.isUnit hS_pd.isUnit] at hnotZ
  · have htp_dual : IsTracePreservingKraus (dualKraus Z) := by
      rw [isTracePreservingKraus_def, dualKraus_dualKraus]; exact (isUnitalKraus_def Z).mp hZ_unital
    have htr_dual : (((krausApply (dualKraus Z) 1 - 1) ^ 2).trace).re ≤ ε := by
      rwa [← dsDist_of_isUnital hZ_unital]
    have hlb_Z : (1 - Real.sqrt (Fintype.card n * ε)) ^ Fintype.card n ≤ operatorCapacity Z := by
      rw [← operatorCapacity_dualKraus Z]
      exact operatorCapacity_ge_of_isTracePreserving_trace_sq_le htp_dual htr_dual hεn
    rw [hZ_cap] at hlb_Z
    have hCpos : 0 < C.det.re := (RCLike.pos_iff.mp hC.det_pos).1
    have hTCpos : 0 < ((krausApply A C).det).re := (RCLike.pos_iff.mp hTC.det_pos).1
    have hmul := mul_le_mul_of_nonneg_right hlb_Z (div_nonneg hTCpos.le hCpos.le)
    calc (1 - Real.sqrt (Fintype.card n * ε)) ^ Fintype.card n *
          (((krausApply A C).det).re / C.det.re)
        ≤ C.det.re / ((krausApply A C).det).re * operatorCapacity A *
            (((krausApply A C).det).re / C.det.re) := hmul
      _ = operatorCapacity A := by field_simp [hCpos.ne', hTCpos.ne']

/-- **Converse Approximate-Minimizer Characterization** (for operators of positive capacity
`0 < operatorCapacity A`). -/
theorem isApproxFixedPt_of_operatorCapacity_ge [Nonempty n]
    {A : ι → Matrix n n ℂ} {δ : ℝ} {C : Matrix n n ℂ}
    (hcap_pos : 0 < operatorCapacity A) (hC : C.PosDef) (hδ : δ ≤ 1 / 6)
    (hcap : Real.exp (-δ) * (((krausApply A C).det).re / C.det.re) ≤ operatorCapacity A) :
    IsApproxFixedPt A (6 * δ) C := by
  have hCpos : 0 < C.det.re := (RCLike.pos_iff.mp hC.det_pos).1
  have hTC_pd : (krausApply A C).PosDef := by
    refine (hC.posSemidef.krausApply A).posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_
    have hle := operatorCapacity_le_det_div A hC
    rw [h0, Complex.zero_re, zero_div] at hle
    linarith
  have hTCpos : 0 < ((krausApply A C).det).re := (RCLike.pos_iff.mp hTC_pd.det_pos).1
  set S := posSemidefSqrt hC.posSemidef
  have hS_pd : S.PosDef := hC.posDef_posSemidefSqrt
  have hS_herm : S.IsHermitian := posSemidefSqrt_isHermitian hC.posSemidef
  have hSS : S * S = C := posSemidefSqrt_mul_self hC.posSemidef
  set R := hermitianInvSqrt (krausApply A C)
  have hR_pd : R.PosDef := hTC_pd.posDef_hermitianInvSqrt
  have hR_herm : R.IsHermitian := hTC_pd.isHermitian_hermitianInvSqrt
  let Z := scaleKraus R S A
  have hZ_unital : IsUnitalKraus Z := by
    rw [isUnitalKraus_def, krausApply_scaleKraus, hS_herm.eq, Matrix.mul_one, hSS]
    exact hTC_pd.hermitianInvSqrt_mul_self_mul
  have hS_norm : ‖S.det‖ ^ 2 = C.det.re := by
    have h1 := congrArg Matrix.det hSS
    rw [det_mul, hS_pd.posSemidef.det_eq_ofReal_re, hC.posSemidef.det_eq_ofReal_re] at h1
    have hre : (S.det).re * (S.det).re = C.det.re := by exact_mod_cast h1
    rw [hS_pd.posSemidef.det_eq_ofReal_re, Complex.norm_real]
    have hpos : 0 ≤ (S.det).re := (RCLike.nonneg_iff.mp hS_pd.posSemidef.det_nonneg).1
    rw [Real.norm_of_nonneg hpos, sq, hre]
  have hZ_cap_ge : Real.exp (-δ) ≤ operatorCapacity (dualKraus Z) := by
    rw [operatorCapacity_dualKraus, operatorCapacity_scaleKraus hR_pd.isUnit hS_pd.isUnit,
      hTC_pd.norm_sq_det_hermitianInvSqrt, hS_norm]
    have hm := mul_le_mul_of_nonneg_left hcap (mul_nonneg (inv_nonneg.mpr hTCpos.le) hCpos.le)
    calc Real.exp (-δ)
        = ((krausApply A C).det.re)⁻¹ * C.det.re *
            (Real.exp (-δ) * (((krausApply A C).det).re / C.det.re)) := by
          field_simp [hCpos.ne', hTCpos.ne']
      _ ≤ ((krausApply A C).det.re)⁻¹ * C.det.re * operatorCapacity A := hm
  have htp_Zdual : IsTracePreservingKraus (dualKraus Z) := by
    rw [isTracePreservingKraus_def, dualKraus_dualKraus]; exact (isUnitalKraus_def Z).mp hZ_unital
  have hds_le := dsDist_le_six_mul_of_operatorCapacity_ge htp_Zdual hδ hZ_cap_ge
  rw [dsDist_dualKraus, dsDist_of_isUnital hZ_unital] at hds_le
  have hRR : Rᴴ * R = (krausApply A C)⁻¹ := hermitianInvSqrt_conjTranspose_mul_self hTC_pd
  have hZ_dual_one : krausApply (dualKraus Z) 1 =
      S * krausApply (dualKraus A) (krausApply A C)⁻¹ * S := by
    rw [dualKraus_scaleKraus, krausApply_scaleKraus, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, hS_herm.eq, Matrix.mul_one, hRR]
  rw [hZ_dual_one, trace_sq_conj_invSqrt_eq hC] at hds_le
  exact ⟨hC, hTC_pd, hds_le⟩

end QuantumAlmostDSAndFixedPts

section TensorMultiplicativity

variable {ι κ n₁ n₂ : Type*} [Fintype ι] [Fintype κ] [Fintype n₁] [Fintype n₂]
  [DecidableEq n₁] [DecidableEq n₂]

omit [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] in
private lemma posDef_kronecker_of_posDef [Finite n₁] [Finite n₂]
    {X : Matrix n₁ n₁ ℂ} {Y : Matrix n₂ n₂ ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    (X ⊗ₖ Y).PosDef := by
  cases nonempty_fintype n₁
  cases nonempty_fintype n₂
  classical
  let R := posSemidefSqrt hX.posSemidef ⊗ₖ posSemidefSqrt hY.posSemidef
  have hRR : R * Rᴴ = X ⊗ₖ Y := by
    simp only [R]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul,
      (posSemidefSqrt_isHermitian hX.posSemidef).eq,
      (posSemidefSqrt_isHermitian hY.posSemidef).eq,
      posSemidefSqrt_mul_self hX.posSemidef, posSemidefSqrt_mul_self hY.posSemidef]
  have hpsd : (X ⊗ₖ Y).PosSemidef := by rw [← hRR]; exact posSemidef_self_mul_conjTranspose R
  have hdet_ne : (X ⊗ₖ Y).det ≠ 0 := by
    rw [det_kronecker]
    exact mul_ne_zero
      (pow_ne_zero _ (hX.posSemidef.posDef_iff_det_ne_zero.mp hX))
      (pow_ne_zero _ (hY.posSemidef.posDef_iff_det_ne_zero.mp hY))
  exact hpsd.posDef_iff_det_ne_zero.mpr hdet_ne

private lemma exists_posDef_det_pow_le_capacity_pow_add
    {γ m : Type*} [Fintype γ] [Fintype m] [DecidableEq m]
    (A : γ → Matrix m m ℂ) (k : ℕ) {E : ℝ} (hE : 0 < E) :
    ∃ X : Matrix m m ℂ, X.PosDef ∧ X.det = 1 ∧
      (((krausApply A X).det).re) ^ k ≤ (operatorCapacity A) ^ k + E := by
  by_cases hk : k = 0
  · refine ⟨1, PosDef.one, det_one, ?_⟩; rw [hk, pow_zero, pow_zero]; linarith
  · set c := ((operatorCapacity A) ^ k + E) ^ (1 / (k : ℝ))
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hc_gt : operatorCapacity A < c := by
      have hlt_pow : (operatorCapacity A) ^ k < (operatorCapacity A) ^ k + E := by linarith
      have hrpow := Real.rpow_lt_rpow (pow_nonneg (operatorCapacity_nonneg A) _) hlt_pow
        (div_pos one_pos hk_pos)
      have h1 : ((operatorCapacity A) ^ k) ^ (1 / (k : ℝ)) = operatorCapacity A := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (operatorCapacity_nonneg A)]
        have hexp : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
        rw [hexp, Real.rpow_one]
      rwa [h1] at hrpow
    obtain ⟨_, ⟨X, hX, hdX, rfl⟩, hX_lt⟩ :=
      exists_lt_of_csInf_lt (operatorCapacitySet_nonempty A) hc_gt
    refine ⟨X, hX, hdX, ?_⟩
    have hXnn : 0 ≤ ((krausApply A X).det).re :=
      (RCLike.nonneg_iff.mp (hX.posSemidef.krausApply A).det_nonneg).1
    have hp := pow_le_pow_left₀ hXnn hX_lt.le k
    have hc_pow : c ^ k = (operatorCapacity A) ^ k + E := by
      have hsum_nn : 0 ≤ (operatorCapacity A) ^ k + E :=
        add_nonneg (pow_nonneg (operatorCapacity_nonneg A) _) hE.le
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nn]
      have hexp : (1 / (k : ℝ)) * (k : ℝ) = 1 := by field_simp [hk_pos.ne']
      rw [hexp, Real.rpow_one]
    rwa [hc_pow] at hp

/-- **Easy Direction of Tensor Multiplicativity** (polynomial
power form): `operatorCapacity (tensorKraus A B) ≤
operatorCapacity A ^ card n₂ * operatorCapacity B ^ card n₁`. -/
theorem operatorCapacity_tensorKraus_le (A : ι → Matrix n₁ n₁ ℂ) (B : κ → Matrix n₂ n₂ ℂ) :
    operatorCapacity (tensorKraus A B) ≤
      (operatorCapacity A) ^ Fintype.card n₂ * (operatorCapacity B) ^ Fintype.card n₁ := by
  by_contra! hgt
  set gap := operatorCapacity (tensorKraus A B) -
    (operatorCapacity A) ^ Fintype.card n₂ * (operatorCapacity B) ^ Fintype.card n₁
  have hgap_pos : 0 < gap := sub_pos.mpr hgt
  have hb0_nn : 0 ≤ (((krausApply B 1).det).re) ^ Fintype.card n₁ :=
    pow_nonneg ((RCLike.nonneg_iff.mp (posSemidef_krausApply_one B).det_nonneg).1) _
  obtain ⟨X, hX, hdX, hX_bound⟩ := exists_posDef_det_pow_le_capacity_pow_add A (Fintype.card n₂)
    (div_pos hgap_pos
      (by positivity : (0 : ℝ) < 2 * ((((krausApply B 1).det).re) ^ Fintype.card n₁ + 1)))
  have hAX_nn : 0 ≤ (((krausApply A X).det).re) ^ Fintype.card n₂ :=
    pow_nonneg ((RCLike.nonneg_iff.mp (hX.posSemidef.krausApply A).det_nonneg).1) _
  obtain ⟨Y, hY, hdY, hY_bound⟩ := exists_posDef_det_pow_le_capacity_pow_add B (Fintype.card n₁)
    (div_pos hgap_pos
      (by positivity : (0 : ℝ) < 2 * ((((krausApply A X).det).re) ^ Fintype.card n₂ + 1)))
  have hXY_pd : (X ⊗ₖ Y).PosDef := posDef_kronecker_of_posDef hX hY
  have hXY_det : (X ⊗ₖ Y).det = 1 := by rw [det_kronecker, hdX, hdY, one_pow, one_pow, mul_one]
  have hcap_le := operatorCapacity_le_det (A := tensorKraus A B) hXY_pd hXY_det
  rw [krausApply_tensorKraus_kronecker, det_kronecker,
    (hX.posSemidef.krausApply A).det_eq_ofReal_re,
    (hY.posSemidef.krausApply B).det_eq_ofReal_re] at hcap_le
  have hcap_le' : operatorCapacity (tensorKraus A B) ≤
      (((krausApply A X).det).re) ^ Fintype.card n₂ *
        (((krausApply B Y).det).re) ^ Fintype.card n₁ := by
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hcap_le
    exact hcap_le
  have hcapB_le : (operatorCapacity B) ^ Fintype.card n₁ ≤
      (((krausApply B 1).det).re) ^ Fintype.card n₁ :=
    pow_le_pow_left₀ (operatorCapacity_nonneg B) (operatorCapacity_le_det PosDef.one det_one) _
  have hstep1 : (((krausApply A X).det).re) ^ Fintype.card n₂ *
      (((krausApply B Y).det).re) ^ Fintype.card n₁ ≤
      (((krausApply A X).det).re) ^ Fintype.card n₂ * (operatorCapacity B) ^ Fintype.card n₁ +
        gap / 2 := by
    have hm := mul_le_mul_of_nonneg_left hY_bound hAX_nn
    have hlt1 : (((krausApply A X).det).re) ^ Fintype.card n₂ /
        ((((krausApply A X).det).re) ^ Fintype.card n₂ + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hdiv : (((krausApply A X).det).re) ^ Fintype.card n₂ *
        (gap / (2 * ((((krausApply A X).det).re) ^ Fintype.card n₂ + 1))) ≤ gap / 2 := by
      have hden_ne : ((((krausApply A X).det).re) ^ Fintype.card n₂ + 1 : ℝ) ≠ 0 := by
        positivity
      have : (((krausApply A X).det).re) ^ Fintype.card n₂ *
          (gap / (2 * ((((krausApply A X).det).re) ^ Fintype.card n₂ + 1))) =
          (gap / 2) * ((((krausApply A X).det).re) ^ Fintype.card n₂ /
            ((((krausApply A X).det).re) ^ Fintype.card n₂ + 1)) := by
        field_simp [hden_ne]
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hlt1
    linarith
  have hstep2 : (((krausApply A X).det).re) ^ Fintype.card n₂ *
      (operatorCapacity B) ^ Fintype.card n₁ <
      (operatorCapacity A) ^ Fintype.card n₂ * (operatorCapacity B) ^ Fintype.card n₁ +
        gap / 2 := by
    have hb_nn : 0 ≤ (operatorCapacity B) ^ Fintype.card n₁ :=
      pow_nonneg (operatorCapacity_nonneg B) _
    have hm := mul_le_mul_of_nonneg_right hX_bound hb_nn
    have hb1_pos : 0 < (((krausApply B 1).det).re) ^ Fintype.card n₁ + 1 := by linarith
    have hlt1 : (operatorCapacity B) ^ Fintype.card n₁ /
        ((((krausApply B 1).det).re) ^ Fintype.card n₁ + 1) < 1 := by
      rw [div_lt_one hb1_pos]; linarith
    have hdiv : gap / (2 * ((((krausApply B 1).det).re) ^ Fintype.card n₁ + 1)) *
        (operatorCapacity B) ^ Fintype.card n₁ < gap / 2 := by
      have : gap / (2 * ((((krausApply B 1).det).re) ^ Fintype.card n₁ + 1)) *
          (operatorCapacity B) ^ Fintype.card n₁ =
          (gap / 2) * ((operatorCapacity B) ^ Fintype.card n₁ /
            ((((krausApply B 1).det).re) ^ Fintype.card n₁ + 1)) := by
        field_simp [hb1_pos.ne']
      rw [this]
      exact mul_lt_of_lt_one_right (by positivity) hlt1
    linarith
  linarith

/-- **Easy Direction of Tensor Multiplicativity** (fractional
power form): `operatorCapacity (tensorKraus A B) ^ (1 / (d₁ * d₂)) ≤
operatorCapacity A ^ (1 / d₁) * operatorCapacity B ^ (1 / d₂)`. -/
theorem operatorCapacity_tensorKraus_rpow_le [Nonempty n₁] [Nonempty n₂]
    (A : ι → Matrix n₁ n₁ ℂ) (B : κ → Matrix n₂ n₂ ℂ) :
    (operatorCapacity (tensorKraus A B)) ^
        (1 / ((Fintype.card n₁ : ℝ) * Fintype.card n₂)) ≤
      (operatorCapacity A) ^ (1 / (Fintype.card n₁ : ℝ)) *
        (operatorCapacity B) ^ (1 / (Fintype.card n₂ : ℝ)) := by
  have hd₁ : (0 : ℝ) < Fintype.card n₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hd₂ : (0 : ℝ) < Fintype.card n₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hle := operatorCapacity_tensorKraus_le A B
  have hrpow := Real.rpow_le_rpow (operatorCapacity_nonneg _) hle (by positivity)
    (z := 1 / ((Fintype.card n₁ : ℝ) * Fintype.card n₂))
  rw [Real.mul_rpow (pow_nonneg (operatorCapacity_nonneg A) _)
    (pow_nonneg (operatorCapacity_nonneg B) _)] at hrpow
  have h1 : ((operatorCapacity A) ^ Fintype.card n₂) ^
      (1 / ((Fintype.card n₁ : ℝ) * Fintype.card n₂)) =
      (operatorCapacity A) ^ (1 / (Fintype.card n₁ : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (operatorCapacity_nonneg A)]
    congr 1; field_simp [hd₁.ne', hd₂.ne']
  have h2 : ((operatorCapacity B) ^ Fintype.card n₁) ^
      (1 / ((Fintype.card n₁ : ℝ) * Fintype.card n₂)) =
      (operatorCapacity B) ^ (1 / (Fintype.card n₂ : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (operatorCapacity_nonneg B)]
    congr 1; field_simp [hd₁.ne', hd₂.ne']
  rwa [h1, h2] at hrpow

/-- Existence of arbitrarily accurate right-normalized scalings for any positive-capacity Kraus
operator: if `0 < operatorCapacity A` and `0 < η`, there exist invertible `B, C` such that
`S = scaleKraus B C A` is trace-preserving and `tr[(S(I) - I)^2] ≤ η`. -/
theorem exists_isTracePreserving_scaleKraus_trace_sq_le [Nonempty n₁]
    {A : ι → Matrix n₁ n₁ ℂ} (hcap : 0 < operatorCapacity A) {η : ℝ} (hη : 0 < η) :
    ∃ B C : Matrix n₁ n₁ ℂ, IsUnit B ∧ IsUnit C ∧
      IsTracePreservingKraus (scaleKraus B C A) ∧
        (((krausApply (scaleKraus B C A) 1 - 1) ^ 2).trace).re ≤ η := by
  set δ := min (η / 6) (1 / 6)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 6 := min_le_right _ _
  have h1m : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set A' := dualKraus A
  have hcap' : 0 < operatorCapacity A' := by rwa [operatorCapacity_dualKraus]
  have hlt_cap' : operatorCapacity A' < operatorCapacity A' / Real.exp (-δ) := by
    rw [lt_div_iff₀ (Real.exp_pos _)]
    exact mul_lt_of_lt_one_right hcap' h1m
  obtain ⟨_, ⟨C', hC', hdC', rfl⟩, hC'_lt⟩ :=
    exists_lt_of_csInf_lt (operatorCapacitySet_nonempty A') hlt_cap'
  have hcap_ge' : Real.exp (-δ) * (((krausApply A' C').det).re / C'.det.re) ≤
      operatorCapacity A' := by
    rw [hdC', Complex.one_re, div_one]
    rw [lt_div_iff₀' (Real.exp_pos _)] at hC'_lt
    exact hC'_lt.le
  obtain ⟨_, hTC', htr6'⟩ := isApproxFixedPt_of_operatorCapacity_ge hcap' hC' hδ_le hcap_ge'
  set S' := posSemidefSqrt hC'.posSemidef
  have hS'_pd : S'.PosDef := hC'.posDef_posSemidefSqrt
  have hS'_herm : S'.IsHermitian := posSemidefSqrt_isHermitian hC'.posSemidef
  have hSS' : S' * S' = C' := posSemidefSqrt_mul_self hC'.posSemidef
  set R' := hermitianInvSqrt (krausApply A' C')
  have hR'_pd : R'.PosDef := hTC'.posDef_hermitianInvSqrt
  have hR'_herm : R'.IsHermitian := hTC'.isHermitian_hermitianInvSqrt
  refine ⟨S', R', hS'_pd.isUnit, hR'_pd.isUnit, ?_, ?_⟩
  · rw [isTracePreservingKraus_def, dualKraus_scaleKraus, hS'_herm.eq, hR'_herm.eq,
      krausApply_scaleKraus, hS'_herm.eq, Matrix.mul_one, hSS']
    exact hTC'.hermitianInvSqrt_mul_self_mul
  · have hRR' : R' * R' = (krausApply A' C')⁻¹ := by
      calc R' * R' = R'ᴴ * R' := by rw [hR'_herm.eq]
        _ = (krausApply A' C')⁻¹ := hermitianInvSqrt_conjTranspose_mul_self hTC'
    have h1_eq : krausApply (scaleKraus S' R' A) 1 =
        S' * krausApply (dualKraus A') (krausApply A' C')⁻¹ * S' := by
      rw [krausApply_scaleKraus, hR'_herm.eq, hS'_herm.eq, Matrix.mul_one, hRR']
      simp [A', dualKraus_dualKraus]
    rw [h1_eq, trace_sq_conj_invSqrt_eq hC']
    have h6le : 6 * δ ≤ η := by simp only [δ]; linarith [min_le_left (η / 6) (1 / 6)]
    exact htr6'.trans h6le

private lemma trace_sq_kronecker_sub_one_le {M₁ : Matrix n₁ n₁ ℂ} {M₂ : Matrix n₂ n₂ ℂ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    (htr₁ : (M₁.trace).re = Fintype.card n₁)
    {η : ℝ} (h1 : (((M₁ - 1) ^ 2).trace).re ≤ η) (h2 : (((M₂ - 1) ^ 2).trace).re ≤ η) :
    (((M₁ ⊗ₖ M₂ - 1) ^ 2).trace).re ≤ 2 * (Fintype.card n₁ + Fintype.card n₂ + η) * η := by
  let K₁ : Matrix (n₁ × n₂) (n₁ × n₂) ℂ := M₁ ⊗ₖ (M₂ - 1)
  let K₂ : Matrix (n₁ × n₂) (n₁ × n₂) ℂ := (M₁ - 1) ⊗ₖ (1 : Matrix n₂ n₂ ℂ)
  have hsum : M₁ ⊗ₖ M₂ - 1 = K₁ + K₂ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [K₁, K₂, Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases h1eq : i₁ = j₁ <;> by_cases h2eq : i₂ = j₂ <;> simp [h1eq, h2eq] <;> ring
  have hK₁_herm : K₁.IsHermitian := by
    dsimp only [K₁]
    rw [IsHermitian, conjTranspose_kronecker, hM₁.eq, conjTranspose_sub, conjTranspose_one, hM₂.eq]
  have hK₂_herm : K₂.IsHermitian := by
    dsimp only [K₂]
    simp only [IsHermitian, conjTranspose_kronecker, conjTranspose_sub, conjTranspose_one, hM₁.eq]
  have htwo : (((K₁ + K₂) ^ 2).trace).re ≤
      2 * ((K₁ ^ 2).trace).re + 2 * ((K₂ ^ 2).trace).re := by
    have hdiff_nn := trace_sq_hermitian_nonneg (hK₁_herm.sub hK₂_herm)
    have hid : ((K₁ + K₂) ^ 2).trace + ((K₁ - K₂) ^ 2).trace =
        ((K₁ ^ 2).trace + (K₂ ^ 2).trace) + ((K₁ ^ 2).trace + (K₂ ^ 2).trace) := by
      simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, trace_add,
        trace_sub]
      abel
    have hre := congrArg Complex.re hid
    simp only [Complex.add_re] at hre
    linarith
  have hK₁_sq : ((K₁ ^ 2).trace).re ≤ (Fintype.card n₁ + η) * η := by
    have hsq1 : K₁ ^ 2 = (M₁ ^ 2) ⊗ₖ ((M₂ - 1) ^ 2) := by
      dsimp only [K₁]; rw [sq, ← mul_kronecker_mul, ← sq, ← sq]
    rw [hsq1, trace_kronecker]
    have hM1_im : ((M₁ ^ 2).trace).im = 0 := by
      have hsq_eq : M₁ ^ 2 = M₁ᴴ * M₁ := by rw [sq, hM₁.eq]
      rw [hsq_eq]
      simpa using (RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self M₁).trace_nonneg).2
    have hM2_im : (((M₂ - 1) ^ 2).trace).im = 0 := by
      have hh : (M₂ - 1).IsHermitian := hM₂.sub isHermitian_one
      have hsq_eq : (M₂ - 1) ^ 2 = (M₂ - 1)ᴴ * (M₂ - 1) := by rw [sq, hh.eq]
      rw [hsq_eq]
      exact (RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (M₂ - 1)).trace_nonneg).2
    have hM1_tr : ((M₁ ^ 2).trace).re ≤ Fintype.card n₁ + η := by
      have hid1 : ((M₁ - 1) ^ 2).trace =
          (M₁ ^ 2).trace - (M₁.trace + M₁.trace) + (1 : Matrix n₁ n₁ ℂ).trace := by
        simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, trace_sub]
        abel
      have hre1 := congrArg Complex.re hid1
      simp only [Complex.sub_re, Complex.add_re, trace_one, Complex.natCast_re, htr₁] at hre1
      linarith
    have hM2_nn : 0 ≤ (((M₂ - 1) ^ 2).trace).re :=
      trace_sq_hermitian_nonneg (hM₂.sub isHermitian_one)
    have hη_nn : 0 ≤ η := hM2_nn.trans h2
    simp only [Complex.mul_re, hM1_im, hM2_im, mul_zero, sub_zero]
    exact mul_le_mul hM1_tr h2 hM2_nn (by positivity)
  have hK₂_sq : ((K₂ ^ 2).trace).re ≤ Fintype.card n₂ * η := by
    have hsq2 : K₂ ^ 2 = ((M₁ - 1) ^ 2) ⊗ₖ (1 : Matrix n₂ n₂ ℂ) := by
      dsimp only [K₂]; rw [sq, ← mul_kronecker_mul, ← sq, Matrix.mul_one]
    rw [hsq2, trace_kronecker, trace_one]
    have hM1_im : (((M₁ - 1) ^ 2).trace).im = 0 := by
      have hh : (M₁ - 1).IsHermitian := hM₁.sub isHermitian_one
      have hsq_eq : (M₁ - 1) ^ 2 = (M₁ - 1)ᴴ * (M₁ - 1) := by rw [sq, hh.eq]
      rw [hsq_eq]
      exact (RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (M₁ - 1)).trace_nonneg).2
    simp only [Complex.mul_re, hM1_im, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (Fintype.card n₂))
  rw [hsum]
  linarith

/-- **Multiplicativity of Operator Capacity under Tensor Products** (polynomial power form):
for nonempty matrix dimensions `n₁, n₂`,
`operatorCapacity (tensorKraus A B) =
operatorCapacity A ^ card n₂ * operatorCapacity B ^ card n₁`. -/
theorem operatorCapacity_tensorKraus [Nonempty n₁] [Nonempty n₂]
    (A : ι → Matrix n₁ n₁ ℂ) (B : κ → Matrix n₂ n₂ ℂ) :
    operatorCapacity (tensorKraus A B) =
      (operatorCapacity A) ^ Fintype.card n₂ * (operatorCapacity B) ^ Fintype.card n₁ := by
  refine le_antisymm (operatorCapacity_tensorKraus_le A B) ?_
  by_cases hA0 : operatorCapacity A = 0
  · rw [hA0, zero_pow Fintype.card_ne_zero, zero_mul]; exact operatorCapacity_nonneg _
  by_cases hB0 : operatorCapacity B = 0
  · rw [hB0, zero_pow Fintype.card_ne_zero, mul_zero]; exact operatorCapacity_nonneg _
  have hA_pos : 0 < operatorCapacity A :=
    lt_of_le_of_ne (operatorCapacity_nonneg A) (Ne.symm hA0)
  have hB_pos : 0 < operatorCapacity B :=
    lt_of_le_of_ne (operatorCapacity_nonneg B) (Ne.symm hB0)
  set d₁ := Fintype.card n₁
  set d₂ := Fintype.card n₂
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr Fintype.card_pos
  by_contra! hlt
  set rhs := (operatorCapacity A) ^ d₂ * (operatorCapacity B) ^ d₁
  have hrhs_pos : 0 < rhs := mul_pos (pow_pos hA_pos _) (pow_pos hB_pos _)
  set θ := 1 - operatorCapacity (tensorKraus A B) / rhs
  have hθ_pos : 0 < θ := sub_pos.mpr ((div_lt_one hrhs_pos).mpr hlt)
  set α_target := min (θ / 2) (1 / 2) / (d₁ * d₂)
  have hα_pos : 0 < α_target := div_pos (lt_min (by positivity) (by norm_num)) (by positivity)
  set η := min 1 (α_target ^ 2 / (2 * d₁ * d₂ * (d₁ + d₂ + 1)))
  have hη_pos : 0 < η := lt_min one_pos (div_pos (sq_pos_of_pos hα_pos) (by positivity))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  obtain ⟨B₁, C₁, hB₁, hC₁, htp₁, htr₁⟩ :=
    exists_isTracePreserving_scaleKraus_trace_sq_le hA_pos hη_pos
  obtain ⟨B₂, C₂, hB₂, hC₂, htp₂, htr₂⟩ :=
    exists_isTracePreserving_scaleKraus_trace_sq_le hB_pos hη_pos
  let S₁ := scaleKraus B₁ C₁ A
  let S₂ := scaleKraus B₂ C₂ B
  let S := tensorKraus S₁ S₂
  have hS_tp : IsTracePreservingKraus S := by
    rw [isTracePreservingKraus_def, dualKraus_tensorKraus, ← one_kronecker_one,
      krausApply_tensorKraus_kronecker]
    have h1 := htp₁; rw [isTracePreservingKraus_def] at h1
    have h2 := htp₂; rw [isTracePreservingKraus_def] at h2
    rw [h1, h2, one_kronecker_one]
  set η' := 2 * ((d₁ : ℝ) + d₂ + η) * η
  have hS_tr : (((krausApply S 1 - 1) ^ 2).trace).re ≤ η' := by
    have h1kr : krausApply S 1 = krausApply S₁ 1 ⊗ₖ krausApply S₂ 1 := by
      rw [← one_kronecker_one, krausApply_tensorKraus_kronecker]
    rw [h1kr]
    have htrS₁ : ((krausApply S₁ 1).trace).re = d₁ := by
      rw [htp₁.trace_krausApply 1]; simp [d₁]
    exact trace_sq_kronecker_sub_one_le (isHermitian_one.krausApply S₁)
      (isHermitian_one.krausApply S₂) htrS₁ htr₁ htr₂
  have hd_prod : Fintype.card (n₁ × n₂) = d₁ * d₂ := Fintype.card_prod n₁ n₂
  have hprod_η' : (Fintype.card (n₁ × n₂) : ℝ) * η' ≤ α_target ^ 2 := by
    rw [hd_prod, Nat.cast_mul]
    have hη_bound : η ≤ α_target ^ 2 / (2 * d₁ * d₂ * (d₁ + d₂ + 1)) := min_le_right _ _
    calc (d₁ : ℝ) * d₂ * (2 * (d₁ + d₂ + η) * η)
        = (2 * d₁ * d₂ * η) * (d₁ + d₂ + η) := by ring
      _ ≤ (2 * d₁ * d₂ * η) * (d₁ + d₂ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * d₁ * d₂ * (d₁ + d₂ + 1)) * η := by ring
      _ ≤ (2 * d₁ * d₂ * (d₁ + d₂ + 1)) *
            (α_target ^ 2 / (2 * d₁ * d₂ * (d₁ + d₂ + 1))) :=
          mul_le_mul_of_nonneg_left hη_bound (by positivity)
      _ = α_target ^ 2 := mul_div_cancel₀ _ (by positivity)
  have hα_le_half : α_target ≤ 1 / 2 := by
    have hmin_le : min (θ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hd12 : (1 : ℝ) ≤ d₁ * d₂ := by
      have h1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast Fintype.card_pos (α := n₁)
      have h2 : (1 : ℝ) ≤ d₂ := by exact_mod_cast Fintype.card_pos (α := n₂)
      nlinarith
    exact (div_le_div₀ (by norm_num) hmin_le zero_lt_one hd12).trans (by norm_num)
  have hη'_le : η' ≤ 1 / (Fintype.card (n₁ × n₂) : ℝ) := by
    have hsq_le1 : α_target ^ 2 ≤ 1 := by nlinarith
    have hN_pos : (0 : ℝ) < Fintype.card (n₁ × n₂) := Nat.cast_pos.mpr Fintype.card_pos
    rw [le_div_iff₀' hN_pos]
    exact hprod_η'.trans hsq_le1
  have hcapS_lb := operatorCapacity_ge_of_isTracePreserving_trace_sq_le hS_tp hS_tr hη'_le
  have hBB_unit : IsUnit (B₁ ⊗ₖ B₂) := (isUnit_iff_isUnit_det _).mpr <| by
    rw [det_kronecker]
    exact IsUnit.mul (((isUnit_iff_isUnit_det _).mp hB₁).pow _)
      (((isUnit_iff_isUnit_det _).mp hB₂).pow _)
  have hCC_unit : IsUnit (C₁ ⊗ₖ C₂) := (isUnit_iff_isUnit_det _).mpr <| by
    rw [det_kronecker]
    exact IsUnit.mul (((isUnit_iff_isUnit_det _).mp hC₁).pow _)
      (((isUnit_iff_isUnit_det _).mp hC₂).pow _)
  set F := (‖B₁.det‖ ^ 2 * ‖C₁.det‖ ^ 2) ^ d₂ * (‖B₂.det‖ ^ 2 * ‖C₂.det‖ ^ 2) ^ d₁
  have hcapS_scale : operatorCapacity S = F * operatorCapacity (tensorKraus A B) := by
    change operatorCapacity (tensorKraus S₁ S₂) = _
    rw [← scaleKraus_tensorKraus B₁ C₁ B₂ C₂ A B, operatorCapacity_scaleKraus hBB_unit hCC_unit,
      det_kronecker, det_kronecker, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow]
    simp only [F]; ring
  have hF_rhs_le : F * rhs ≤ 1 := by
    have hA_scale : (‖B₁.det‖ ^ 2 * ‖C₁.det‖ ^ 2) * operatorCapacity A ≤ 1 := by
      rw [← operatorCapacity_scaleKraus hB₁ hC₁]
      exact operatorCapacity_le_one_of_isTracePreserving_or_isUnital (Or.inl htp₁)
    have hB_scale : (‖B₂.det‖ ^ 2 * ‖C₂.det‖ ^ 2) * operatorCapacity B ≤ 1 := by
      rw [← operatorCapacity_scaleKraus hB₂ hC₂]
      exact operatorCapacity_le_one_of_isTracePreserving_or_isUnital (Or.inl htp₂)
    have h1 := pow_le_pow_left₀ (by positivity) hA_scale d₂
    have h2 := pow_le_pow_left₀ (by positivity) hB_scale d₁
    rw [one_pow] at h1 h2
    have hm := mul_le_mul h1 h2 (by positivity) zero_le_one
    simpa [F, rhs, mul_pow, mul_assoc, mul_left_comm, mul_comm] using hm
  have hbernoulli : 1 - θ / 2 ≤ operatorCapacity S := by
    have hsqrt_le : Real.sqrt (Fintype.card (n₁ × n₂) * η') ≤ α_target := by
      rw [← Real.sqrt_sq hα_pos.le]; exact Real.sqrt_le_sqrt hprod_η'
    have hbern1 : 1 - (Fintype.card (n₁ × n₂) : ℝ) * α_target ≤
        (1 - α_target) ^ Fintype.card (n₁ × n₂) := by
      have hrec : ∀ k : ℕ, 1 - (k : ℝ) * α_target ≤ (1 - α_target) ^ k := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          have hm := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 - α_target)
          have hsq : 0 ≤ (k : ℝ) * α_target ^ 2 := by positivity
          nlinarith
      exact hrec (Fintype.card (n₁ × n₂))
    have hprod_α : (Fintype.card (n₁ × n₂) : ℝ) * α_target = min (θ / 2) (1 / 2) := by
      rw [hd_prod, Nat.cast_mul]; simp only [α_target]; field_simp [hd₁_pos.ne', hd₂_pos.ne']
    calc 1 - θ / 2
        ≤ 1 - (Fintype.card (n₁ × n₂) : ℝ) * α_target := by
            rw [hprod_α]; linarith [min_le_left (θ / 2) (1 / 2)]
      _ ≤ (1 - α_target) ^ Fintype.card (n₁ × n₂) := hbern1
      _ ≤ (1 - Real.sqrt (Fintype.card (n₁ × n₂) * η')) ^ Fintype.card (n₁ × n₂) :=
            pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ operatorCapacity S := hcapS_lb
  have hcomb : (1 - θ / 2) * rhs ≤ operatorCapacity (tensorKraus A B) := by
    calc (1 - θ / 2) * rhs
        ≤ operatorCapacity S * rhs := mul_le_mul_of_nonneg_right hbernoulli hrhs_pos.le
      _ = (F * rhs) * operatorCapacity (tensorKraus A B) := by rw [hcapS_scale]; ring
      _ ≤ 1 * operatorCapacity (tensorKraus A B) :=
          mul_le_mul_of_nonneg_right hF_rhs_le (operatorCapacity_nonneg _)
      _ = operatorCapacity (tensorKraus A B) := one_mul _
  have hdiv := (le_div_iff₀ hrhs_pos).mpr hcomb
  have : 1 - θ = operatorCapacity (tensorKraus A B) / rhs := by simp [θ]
  linarith

/-- **Multiplicativity of Operator Capacity under Tensor Products** (normalized
fractional-power form): for nonempty matrix dimensions `n₁, n₂`,
`operatorCapacity (tensorKraus A B) ^ (1 / card (n₁ × n₂)) =
operatorCapacity A ^ (1 / card n₁) * operatorCapacity B ^ (1 / card n₂)`. -/
theorem operatorCapacity_tensorKraus_rpow [Nonempty n₁] [Nonempty n₂]
    (A : ι → Matrix n₁ n₁ ℂ) (B : κ → Matrix n₂ n₂ ℂ) :
    (operatorCapacity (tensorKraus A B)) ^ (1 / (Fintype.card (n₁ × n₂) : ℝ)) =
      (operatorCapacity A) ^ (1 / (Fintype.card n₁ : ℝ)) *
        (operatorCapacity B) ^ (1 / (Fintype.card n₂ : ℝ)) := by
  have hd₁ : (0 : ℝ) < Fintype.card n₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hd₂ : (0 : ℝ) < Fintype.card n₂ := Nat.cast_pos.mpr Fintype.card_pos
  rw [operatorCapacity_tensorKraus A B, Fintype.card_prod, Nat.cast_mul,
    Real.mul_rpow (pow_nonneg (operatorCapacity_nonneg A) _)
      (pow_nonneg (operatorCapacity_nonneg B) _)]
  have h1 : ((operatorCapacity A) ^ Fintype.card n₂) ^
      (1 / ((Fintype.card n₁ : ℝ) * Fintype.card n₂)) =
      (operatorCapacity A) ^ (1 / (Fintype.card n₁ : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (operatorCapacity_nonneg A)]
    congr 1; field_simp [hd₁.ne', hd₂.ne']
  have h2 : ((operatorCapacity B) ^ Fintype.card n₁) ^
      (1 / ((Fintype.card n₁ : ℝ) * Fintype.card n₂)) =
      (operatorCapacity B) ^ (1 / (Fintype.card n₂ : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (operatorCapacity_nonneg B)]
    congr 1; field_simp [hd₁.ne', hd₂.ne']
  rw [h1, h2]

end TensorMultiplicativity

/-- The classical capacity of the zero matrix on a nonempty index set is `0`. -/
@[simp]
theorem classicalCapacity_zero {n : Type*} [Fintype n] [Nonempty n] :
    classicalCapacity (0 : Matrix n n ℝ) = 0 := by
  classical
  refine le_antisymm ?_ (classicalCapacity_nonneg (fun _ _ ↦ le_rfl))
  have hle := classicalCapacity_le_prod (B := (0 : Matrix n n ℝ)) (fun _ _ ↦ le_rfl)
    (x := fun _ ↦ 1) (fun _ ↦ one_pos) Finset.prod_const_one
  simpa [Finset.prod_const, zero_pow Fintype.card_ne_zero] using hle

end Matrix

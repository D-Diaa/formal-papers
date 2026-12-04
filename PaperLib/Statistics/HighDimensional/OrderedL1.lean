module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

/-!
# Ordered $\ell_1$ Norms, Best $s$-Term Approximation, and Slope Programs

This module develops the deterministic analysis of ordered $\ell_1$ (Slope) norms, best $s$-term
ordered-$\ell_1$ approximation, finite-dimensional $\ell_q$ duality and interpolation bridges, the
approximate-sparsity ordered-$\ell_1$ cone inequality, and global Slope least-squares programs over
$\mathbb{R}^p$:

1. **Nonincreasing magnitude rearrangement (`Matrix.absDecSort`)**: coordinate magnitude sorting on
   `Fin p → ℝ`, permutation and sign invariance, positive homogeneity, $\ell_1$-sum identity,
   top-$s$ subset-sum variational characterization, and top-$s$ subadditivity.
2. **Ordered $\ell_1$ norm (`Matrix.orderedL1Norm`)**: Abel summation by parts, Hardy–Littlewood–
   Pólya rearrangement bounds (`Matrix.sum_mul_abs_comp_perm_le_orderedL1Norm`,
   `Matrix.abs_dotProduct_le_sum_absDecSort_mul`), constant-weight reduction to `Matrix.vecL1Norm`,
   strict positivity, subadditivity, and convexity (`Matrix.convexOn_orderedL1Norm`).
3. **Best $s$-term ordered-$\ell_1$ and $\ell_1$ approximation errors
   (`Matrix.bestSparseOrderedL1Error`, `Matrix.bestSparseL1Error`)**: pointwise magnitude
   interlacing under $s$-sparse perturbations and the attained leading-weight tail formula
   `Matrix.bestSparseOrderedL1Error_eq_sum_tail`.
4. **Finite-dimensional `PiLp` bridges, Hölder bounds, and interpolation**: rearrangement invariance
   (`Matrix.norm_toLp_absDecSort`), exponent antitonicity (`Matrix.norm_toLp_anti`), truncated
   Hölder duality (`Matrix.sum_mul_absDecSort_take_le_norm_toLp`), conjugate-exponent $\ell_2$
   bounds (`Matrix.norm_toLp_conjExponent_take_le_rpow_l2`,
   `Matrix.sqrt_sum_sq_take_le_norm_toLp_conjExponent`), and $\ell_1$–$\ell_2$ interpolation
   (`Matrix.norm_toLp_interp_one_two`).
5. **Approximate-sparsity ordered-$\ell_1$ cone inequality, Slope minimizers, and benchmarks**:
   `Matrix.orderedL1Norm_sub_cone_le`, `Matrix.orderedL1Norm_sub_cone_le_toLp`,
   `Matrix.orderedL1Norm_sub_cone_le_rpow_l2`, `Matrix.slopeObjective`, `Matrix.IsSlopeMinimizer`,
   equivalence with `Matrix.IsLassoMinimizer` for constant weights, coercive existence
   `Matrix.exists_isSlopeMinimizer`, and concrete `Fin 3` / `Fin 2` benchmarks.

## Main declarations

- `Matrix.absDecSort`, `Matrix.sum_absDecSort_eq_vecL1Norm`,
  `Matrix.sum_abs_le_sum_absDecSort_take`, `Matrix.exists_finset_card_eq_sum_absDecSort_take`,
  `Matrix.sum_absDecSort_take_add_le`.
- `Matrix.orderedL1Norm`, `Matrix.orderedL1Norm_eq_zero_iff`,
  `Matrix.sum_mul_abs_comp_perm_le_orderedL1Norm`,
  `Matrix.abs_dotProduct_le_sum_absDecSort_mul`, `Matrix.orderedL1Norm_add_le`,
  `Matrix.orderedL1Norm_sub_le`, `Matrix.convexOn_orderedL1Norm`.
- `Matrix.bestSparseOrderedL1Error`, `Matrix.bestSparseL1Error`,
  `Matrix.bestSparseOrderedL1Error_const`,
  `Matrix.absDecSort_tail_le_absDecSort_sub_of_isSparseVec`,
  `Matrix.bestSparseOrderedL1Error_eq_sum_tail`, `Matrix.bestSparseL1Error_eq_sum_tail`.
- `Matrix.norm_toLp_one`, `Matrix.norm_toLp_two`, `Matrix.norm_toLp_absDecSort`,
  `Matrix.norm_toLp_anti`, `Matrix.sum_mul_absDecSort_take_le_norm_toLp`,
  `Matrix.norm_toLp_conjExponent_take_le_rpow_l2`,
  `Matrix.sqrt_sum_sq_take_le_norm_toLp_conjExponent`, `Matrix.norm_toLp_interp_one_two`.
- `Matrix.orderedL1Norm_sub_cone_le`, `Matrix.orderedL1Norm_sub_cone_le_toLp`,
  `Matrix.orderedL1Norm_sub_cone_le_rpow_l2`, `Matrix.slopeObjective`, `Matrix.IsSlopeMinimizer`,
  `Matrix.isSlopeMinimizer_const_iff_isLassoMinimizer`, `Matrix.exists_isSlopeMinimizer`,
  `Matrix.orderedL1Norm_fin3_benchmark`, `Matrix.bestSparseOrderedL1Error_fin3_benchmark`,
  `Matrix.exists_not_subadditive_orderedL1Norm_of_not_antitone`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Matrix

open PaperLib.Matrix

private lemma filter_val_lt_eq_map_castLE {p s : ℕ} (hs : s ≤ p) :
    (Finset.univ.filter fun j : Fin p ↦ j.1 < s) = Finset.univ.map (Fin.castLEEmb hs) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
  exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩

/-! ### 1. Nonincreasing magnitude rearrangement (`Matrix.absDecSort`) -/

section AbsDecSort

/-- Nonincreasing rearrangement $u^\sharp = (u^\sharp_0, \dots, u^\sharp_{p-1})$ of the coordinate
magnitudes $(|u_0|, \dots, |u_{p-1}|)$ of $u \in \mathbb{R}^p$. -/
noncomputable def absDecSort {p : ℕ} (u : Fin p → ℝ) : Fin p → ℝ :=
  TauCeti.decSort (fun j ↦ |u j|)

/-- Definitional unfolding of `Matrix.absDecSort`. -/
lemma absDecSort_def {p : ℕ} (u : Fin p → ℝ) :
    absDecSort u = TauCeti.decSort (fun j ↦ |u j|) := rfl

@[simp, grind =] lemma absDecSort_zero {p : ℕ} : absDecSort (0 : Fin p → ℝ) = 0 := by
  rw [absDecSort_def, show (fun j : Fin p ↦ |(0 : Fin p → ℝ) j|) = 0 by ext; simp]
  exact TauCeti.decSort_eq_self_of_antitone fun _ _ _ ↦ le_rfl

@[simp, grind =] lemma absDecSort_neg {p : ℕ} (u : Fin p → ℝ) : absDecSort (-u) = absDecSort u := by
  simp only [absDecSort_def, Pi.neg_apply, abs_neg]

@[simp] lemma absDecSort_abs {p : ℕ} (u : Fin p → ℝ) :
    absDecSort (fun j ↦ |u j|) = absDecSort u := by
  simp only [absDecSort_def, abs_abs]

@[simp, grind =] lemma absDecSort_smul {p : ℕ} (c : ℝ) (u : Fin p → ℝ) :
    absDecSort (c • u) = |c| • absDecSort u := by
  rw [absDecSort_def, absDecSort_def,
    show (fun j : Fin p ↦ |(c • u) j|) = fun j ↦ |c| * |u j| by ext; simp [abs_mul],
    TauCeti.decSort_const_mul (abs_nonneg c)]
  rfl

@[simp, grind =] lemma absDecSort_comp_perm {p : ℕ} (u : Fin p → ℝ) (σ : Equiv.Perm (Fin p)) :
    absDecSort (u ∘ σ) = absDecSort u := by
  rw [absDecSort_def, absDecSort_def]
  exact TauCeti.decSort_comp_perm (fun j ↦ |u j|) σ

/-- Every entry of `Matrix.absDecSort u` is nonnegative. -/
lemma absDecSort_nonneg {p : ℕ} (u : Fin p → ℝ) (j : Fin p) : 0 ≤ absDecSort u j := by
  rw [absDecSort_def, TauCeti.decSort_eq_comp_sortDesc]; exact abs_nonneg _

/-- `Matrix.absDecSort u` is antitone (nonincreasing). -/
lemma absDecSort_antitone {p : ℕ} (u : Fin p → ℝ) : Antitone (absDecSort u) := by
  rw [absDecSort_def]; exact TauCeti.decSort_antitone _

/-- An antitone nonnegative tuple coincides with its `Matrix.absDecSort`. -/
lemma absDecSort_eq_self_of_antitone_of_nonneg {p : ℕ} {u : Fin p → ℝ}
    (hu_anti : Antitone u) (hu_nn : ∀ j, 0 ≤ u j) : absDecSort u = u := by
  rw [absDecSort_def, show (fun j : Fin p ↦ |u j|) = u from funext fun j ↦ abs_of_nonneg (hu_nn j)]
  exact TauCeti.decSort_eq_self_of_antitone hu_anti

/-- Coordinatewise magnitude dominance transfers to `Matrix.absDecSort`. -/
lemma absDecSort_mono_abs {p : ℕ} {u v : Fin p → ℝ} (h : ∀ j, |u j| ≤ |v j|) :
    absDecSort u ≤ absDecSort v := by
  rw [absDecSort_def, absDecSort_def]; exact TauCeti.decSort_mono h

/-- Every coordinate magnitude $|u_i|$ is bounded above by `absDecSort u ⟨0, hp⟩` when $p > 0$. -/
lemma abs_le_absDecSort_zero {p : ℕ} (hp : 0 < p) (u : Fin p → ℝ) (i : Fin p) :
    |u i| ≤ absDecSort u ⟨0, hp⟩ := by
  rw [absDecSort_def]; exact TauCeti.le_decSort_zero (fun j ↦ |u j|) hp i

/-- Summing `Matrix.absDecSort u` over all coordinates recovers `Matrix.vecL1Norm u`. -/
@[simp, grind =] lemma sum_absDecSort_eq_vecL1Norm {p : ℕ} (u : Fin p → ℝ) :
    ∑ j, absDecSort u j = vecL1Norm u := by
  rw [absDecSort_def, TauCeti.sum_decSort, vecL1Norm_def]

/-- `Matrix.absDecSort u` is realized by permuting the coordinate magnitudes of `u`. -/
lemma exists_perm_absDecSort {p : ℕ} (u : Fin p → ℝ) :
    ∃ σ : Equiv.Perm (Fin p), absDecSort u = fun j ↦ |u (σ j)| := by
  rw [absDecSort_def]; exact TauCeti.exists_perm_decSort (fun j ↦ |u j|)

/-- **Top-$s$ variational upper bound**: for $s \le p$, the sum of the $s$ largest coordinate
magnitudes bounds $\sum_{i \in S} |u_i|$ over every subset $S$ of cardinality at most $s$. -/
theorem sum_abs_le_sum_absDecSort_take {p s : ℕ} (hs : s ≤ p) (u : Fin p → ℝ)
    {S : Finset (Fin p)} (hS : S.card ≤ s) :
    (∑ i ∈ S, |u i|) ≤ ∑ j : Fin s, absDecSort u (Fin.castLE hs j) := by
  have h1 : (∑ i ∈ S, |u i|) ≤ TauCeti.prefixSum S.card (absDecSort u) := by
    rw [absDecSort_def]; exact TauCeti.sum_le_prefixSum_decSort (fun i ↦ |u i|) S
  rw [← TauCeti.prefixSum_eq_sum_castLE hs (absDecSort u)]
  exact h1.trans (TauCeti.monotone_prefixSum (absDecSort_nonneg u) hS)

/-- **Top-$s$ variational attainment**: for $s \le p$, there exists $S \subseteq \mathrm{Fin}\,p$
of cardinality $s$ whose $\ell_1$ mass equals the top-$s$ sum of `Matrix.absDecSort u`. -/
theorem exists_finset_card_eq_sum_absDecSort_take {p s : ℕ} (hs : s ≤ p) (u : Fin p → ℝ) :
    ∃ S : Finset (Fin p), S.card = s ∧
      (∑ i ∈ S, |u i|) = ∑ j : Fin s, absDecSort u (Fin.castLE hs j) := by
  let σ := Tuple.sortDesc (fun i : Fin p ↦ |u i|)
  refine ⟨Finset.univ.map ((Fin.castLEEmb hs).trans σ.toEmbedding), by simp, ?_⟩
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [absDecSort_def, TauCeti.decSort_eq_comp_sortDesc]; rfl

/-- **Subadditivity of top-$s$ sorted magnitude sums**: for $s \le p$ and $u, v \in \mathbb{R}^p$,
$\sum_{j < s} (u + v)^\sharp_j \le \sum_{j < s} u^\sharp_j + \sum_{j < s} v^\sharp_j$. -/
theorem sum_absDecSort_take_add_le {p s : ℕ} (hs : s ≤ p) (u v : Fin p → ℝ) :
    (∑ j : Fin s, absDecSort (u + v) (Fin.castLE hs j)) ≤
      (∑ j : Fin s, absDecSort u (Fin.castLE hs j)) +
        ∑ j : Fin s, absDecSort v (Fin.castLE hs j) := by
  obtain ⟨S, hScard, hSsum⟩ := exists_finset_card_eq_sum_absDecSort_take hs (u + v)
  rw [← hSsum]
  refine (Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (sum_abs_le_sum_absDecSort_take hs u hScard.le)
    (sum_abs_le_sum_absDecSort_take hs v hScard.le)

end AbsDecSort

/-! ### 2. Ordered $\ell_1$ (Slope) norm (`Matrix.orderedL1Norm`) -/

section OrderedL1Norm

/-- **Ordered $\ell_1$ (Slope) functional** $\|u\|_w = \sum_{j=0}^{p-1} w_j u^\sharp_j$ pairing a
weight vector $w \in \mathbb{R}^p$ with the nonincreasing magnitude rearrangement of $u$. -/
noncomputable def orderedL1Norm {p : ℕ} (w : Fin p → ℝ) (u : Fin p → ℝ) : ℝ :=
  ∑ j : Fin p, w j * absDecSort u j

/-- Definitional unfolding of `Matrix.orderedL1Norm`. -/
lemma orderedL1Norm_def {p : ℕ} (w : Fin p → ℝ) (u : Fin p → ℝ) :
    orderedL1Norm w u = ∑ j : Fin p, w j * absDecSort u j := rfl

@[simp, grind =] lemma orderedL1Norm_zero {p : ℕ} (w : Fin p → ℝ) :
    orderedL1Norm w (0 : Fin p → ℝ) = 0 := by simp [orderedL1Norm_def]

@[simp, grind =] lemma orderedL1Norm_zero_left {p : ℕ} (u : Fin p → ℝ) :
    orderedL1Norm (0 : Fin p → ℝ) u = 0 := by simp [orderedL1Norm_def]

@[simp, grind =] lemma orderedL1Norm_neg {p : ℕ} (w : Fin p → ℝ) (u : Fin p → ℝ) :
    orderedL1Norm w (-u) = orderedL1Norm w u := by simp [orderedL1Norm_def]

@[simp, grind =] lemma orderedL1Norm_smul {p : ℕ} (w : Fin p → ℝ) (c : ℝ) (u : Fin p → ℝ) :
    orderedL1Norm w (c • u) = |c| * orderedL1Norm w u := by
  simp only [orderedL1Norm_def, absDecSort_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] lemma orderedL1Norm_comp_perm {p : ℕ} (w : Fin p → ℝ) (u : Fin p → ℝ)
    (σ : Equiv.Perm (Fin p)) : orderedL1Norm w (u ∘ σ) = orderedL1Norm w u := by
  simp [orderedL1Norm_def]

/-- Constant weights $w \equiv \lambda$ reduce `Matrix.orderedL1Norm` to $\lambda \|u\|_1$. -/
@[simp] lemma orderedL1Norm_const {p : ℕ} (lam : ℝ) (u : Fin p → ℝ) :
    orderedL1Norm (fun _ ↦ lam) u = lam * vecL1Norm u := by
  rw [orderedL1Norm_def, ← Finset.mul_sum, sum_absDecSort_eq_vecL1Norm]

/-- Symmetry of the ordered $\ell_1$ distance $\|u - v\|_w = \|v - u\|_w$. -/
lemma orderedL1Norm_sub_comm {p : ℕ} (w : Fin p → ℝ) (u v : Fin p → ℝ) :
    orderedL1Norm w (u - v) = orderedL1Norm w (v - u) := by
  simpa only [neg_sub] using (orderedL1Norm_neg w (u - v)).symm

/-- Nonnegativity of `Matrix.orderedL1Norm w u` under nonnegative weights $w \ge 0$. -/
lemma orderedL1Norm_nonneg {p : ℕ} {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j) (u : Fin p → ℝ) :
    0 ≤ orderedL1Norm w u :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (absDecSort_nonneg u j)

/-- Monotonicity of `Matrix.orderedL1Norm` in the weight vector $w$. -/
lemma orderedL1Norm_mono_weights {p : ℕ} {w₁ w₂ : Fin p → ℝ} (hw : w₁ ≤ w₂) (u : Fin p → ℝ) :
    orderedL1Norm w₁ u ≤ orderedL1Norm w₂ u :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hw j) (absDecSort_nonneg u j)

/-- Solidness of `Matrix.orderedL1Norm` under coordinatewise magnitude bounds when $w \ge 0$. -/
lemma orderedL1Norm_mono_abs {p : ℕ} {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j) {u v : Fin p → ℝ}
    (huv : ∀ j, |u j| ≤ |v j|) : orderedL1Norm w u ≤ orderedL1Norm w v :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (absDecSort_mono_abs huv j) (hw j)

/-- Strict positivity characterization: when $p > 0$, $w \ge 0$, and $w_0 > 0$,
`Matrix.orderedL1Norm w u = 0` iff $u = 0$. -/
theorem orderedL1Norm_eq_zero_iff {p : ℕ} (hp : 0 < p) {w : Fin p → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hw0 : 0 < w ⟨0, hp⟩) {u : Fin p → ℝ} :
    orderedL1Norm w u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun hu ↦ hu ▸ orderedL1Norm_zero w⟩
  rw [orderedL1Norm_def] at h
  have hterm0 : w ⟨0, hp⟩ * absDecSort u ⟨0, hp⟩ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hw_nn j) (absDecSort_nonneg u j)).mp h ⟨0, hp⟩ (Finset.mem_univ _)
  exact abs_nonpos_iff.mp ((abs_le_absDecSort_zero hp u i).trans_eq
    ((mul_eq_zero.mp hterm0).resolve_left hw0.ne'))

/-- For antitone nonnegative weights $w \ne 0$, `Matrix.orderedL1Norm w u = 0` iff $u = 0$. -/
theorem orderedL1Norm_eq_zero_iff_of_ne_zero {p : ℕ} {w : Fin p → ℝ} (hw_anti : Antitone w)
    (hw_nn : ∀ j, 0 ≤ w j) (hw_ne : w ≠ 0) {u : Fin p → ℝ} :
    orderedL1Norm w u = 0 ↔ u = 0 := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw_ne
  have hp : 0 < p := Fin.pos j₀
  exact orderedL1Norm_eq_zero_iff hp hw_nn
    ((lt_of_le_of_ne (hw_nn j₀) (Ne.symm hj₀)).trans_le (hw_anti (Fin.le_def.mpr (Nat.zero_le _))))

private lemma sum_mul_eq_abel {m : ℕ} (w a : Fin (m + 1) → ℝ) :
    ∑ j : Fin (m + 1), w j * a j =
      (∑ k : Fin m, (w k.castSucc - w k.succ) * TauCeti.prefixSum (k.1 + 1) a) +
        w (Fin.last m) * TauCeti.prefixSum (m + 1) a := by
  have ha : ∀ j : Fin (m + 1), a j = TauCeti.prefixSum (j.1 + 1) a - TauCeti.prefixSum j.1 a :=
    fun j ↦ eq_sub_of_add_eq' (TauCeti.prefixSum_succ j.isLt a).symm
  have hstep : ∑ j : Fin (m + 1), w j * a j =
      (∑ j : Fin (m + 1), w j * TauCeti.prefixSum (j.1 + 1) a) -
        ∑ j : Fin (m + 1), w j * TauCeti.prefixSum j.1 a := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ha j, mul_sub]
  rw [hstep, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, TauCeti.prefixSum_zero,
    mul_zero, zero_add]
  have hsub : (∑ k : Fin m, w k.castSucc * TauCeti.prefixSum (k.1 + 1) a) -
      ∑ k : Fin m, w k.succ * TauCeti.prefixSum (k.1 + 1) a =
      ∑ k : Fin m, (w k.castSucc - w k.succ) * TauCeti.prefixSum (k.1 + 1) a := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (sub_mul _ _ _).symm
  linarith

private lemma sum_mul_le_of_prefixSum_le {p : ℕ} {w : Fin p → ℝ} (hw_anti : Antitone w)
    (hw_nn : ∀ j, 0 ≤ w j) {a b : Fin p → ℝ}
    (hpref : ∀ k ≤ p, TauCeti.prefixSum k a ≤ TauCeti.prefixSum k b) :
    (∑ j : Fin p, w j * a j) ≤ ∑ j : Fin p, w j * b j := by
  cases p with
  | zero => simp
  | succ m =>
    rw [sum_mul_eq_abel w a, sum_mul_eq_abel w b]
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_)
      (mul_le_mul_of_nonneg_left (hpref (m + 1) le_rfl) (hw_nn (Fin.last m)))
    exact mul_le_mul_of_nonneg_left
      (hpref (k.1 + 1) (Nat.succ_le_of_lt (Nat.lt_succ_of_lt k.isLt)))
      (sub_nonneg.mpr (hw_anti (Fin.castSucc_le_succ k)))

/-- **Ordered $\ell_1$ rearrangement inequality**: for antitone nonnegative weights $w$ and any
permutation $\sigma$ of `Fin p`, $\sum_j w_j |u_{\sigma(j)}| \le \|u\|_w$. -/
theorem sum_mul_abs_comp_perm_le_orderedL1Norm {p : ℕ} {w : Fin p → ℝ} (hw_anti : Antitone w)
    (hw_nn : ∀ j, 0 ≤ w j) (u : Fin p → ℝ) (σ : Equiv.Perm (Fin p)) :
    (∑ j : Fin p, w j * |u (σ j)|) ≤ orderedL1Norm w u := by
  rw [orderedL1Norm_def]
  refine sum_mul_le_of_prefixSum_le hw_anti hw_nn fun k hk ↦ ?_
  rw [TauCeti.prefixSum_eq_sum_castLE hk, TauCeti.prefixSum_eq_sum_castLE hk]
  let S : Finset (Fin p) := Finset.univ.map ((Fin.castLEEmb hk).trans σ.toEmbedding)
  have hSsum : (∑ i ∈ S, |u i|) = ∑ j : Fin k, |u (σ (Fin.castLE hk j))| := Finset.sum_map _ _ _
  rw [← hSsum]
  exact sum_abs_le_sum_absDecSort_take hk u (by simp [S])

/-- **Hardy–Littlewood–Pólya inner-product rearrangement inequality**:
$|a \cdot b| \le \sum_j a^\sharp_j b^\sharp_j$ for all $a, b \in \mathbb{R}^p$. -/
theorem abs_dotProduct_le_sum_absDecSort_mul {p : ℕ} (a b : Fin p → ℝ) :
    |dotProduct a b| ≤ ∑ j : Fin p, absDecSort a j * absDecSort b j := by
  obtain ⟨σ, hσ⟩ := exists_perm_absDecSort a
  calc
    |dotProduct a b| ≤ ∑ i : Fin p, |a i| * |b i| := by
      rw [dotProduct]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ (abs_mul (a i) (b i)).le)
    _ = ∑ j : Fin p, absDecSort a j * |b (σ j)| := by
      rw [← Equiv.sum_comp σ (fun i ↦ |a i| * |b i|)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hσ]
    _ ≤ orderedL1Norm (absDecSort a) b :=
      sum_mul_abs_comp_perm_le_orderedL1Norm (absDecSort_antitone a) (absDecSort_nonneg a) b σ
    _ = ∑ j : Fin p, absDecSort a j * absDecSort b j := rfl

/-- **Triangle inequality** for `Matrix.orderedL1Norm` under antitone nonnegative weights. -/
theorem orderedL1Norm_add_le {p : ℕ} {w : Fin p → ℝ} (hw_anti : Antitone w)
    (hw_nn : ∀ j, 0 ≤ w j) (u v : Fin p → ℝ) :
    orderedL1Norm w (u + v) ≤ orderedL1Norm w u + orderedL1Norm w v := by
  obtain ⟨σ, hσ⟩ := exists_perm_absDecSort (u + v)
  calc
    orderedL1Norm w (u + v) = ∑ j : Fin p, w j * |(u + v) (σ j)| := by rw [orderedL1Norm_def, hσ]
    _ ≤ (∑ j : Fin p, w j * |u (σ j)|) + ∑ j : Fin p, w j * |v (σ j)| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le (u (σ j)) (v (σ j))) (hw_nn j)
    _ ≤ orderedL1Norm w u + orderedL1Norm w v :=
      add_le_add (sum_mul_abs_comp_perm_le_orderedL1Norm hw_anti hw_nn u σ)
        (sum_mul_abs_comp_perm_le_orderedL1Norm hw_anti hw_nn v σ)

/-- **Difference triangle inequality** $\|u - v\|_w \le \|u\|_w + \|v\|_w$ under antitone
nonnegative weights. -/
theorem orderedL1Norm_sub_le {p : ℕ} {w : Fin p → ℝ} (hw_anti : Antitone w)
    (hw_nn : ∀ j, 0 ≤ w j) (u v : Fin p → ℝ) :
    orderedL1Norm w (u - v) ≤ orderedL1Norm w u + orderedL1Norm w v := by
  rw [sub_eq_add_neg]
  exact (orderedL1Norm_add_le hw_anti hw_nn u (-v)).trans_eq (by rw [orderedL1Norm_neg])

/-- Reverse triangle inequality $|\|u\|_w - \|v\|_w| \le \|u - v\|_w$ under antitone nonnegative
weights. -/
lemma abs_orderedL1Norm_sub_le {p : ℕ} {w : Fin p → ℝ} (hw_anti : Antitone w)
    (hw_nn : ∀ j, 0 ≤ w j) (u v : Fin p → ℝ) :
    |orderedL1Norm w u - orderedL1Norm w v| ≤ orderedL1Norm w (u - v) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := orderedL1Norm_add_le hw_anti hw_nn v (u - v)
    rw [add_sub_cancel] at h; linarith
  · have h := orderedL1Norm_add_le hw_anti hw_nn u (v - u)
    rw [add_sub_cancel, orderedL1Norm_sub_comm w v u] at h; linarith

/-- **Convexity** of `Matrix.orderedL1Norm w` on $\mathbb{R}^p$ for antitone nonnegative weights. -/
theorem convexOn_orderedL1Norm {p : ℕ} {w : Fin p → ℝ} (hw_anti : Antitone w)
    (hw_nn : ∀ j, 0 ≤ w j) : ConvexOn ℝ Set.univ (orderedL1Norm w) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  refine (orderedL1Norm_add_le hw_anti hw_nn (a • u) (b • v)).trans_eq ?_
  rw [orderedL1Norm_smul, orderedL1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb,
    smul_eq_mul, smul_eq_mul]

end OrderedL1Norm

/-! ### 3. Best $s$-term ordered-$\ell_1$ and $\ell_1$ approximation errors -/

section BestSparseOrderedL1Error

/-- **Best $s$-term ordered-$\ell_1$ approximation error**
$\sigma_{s, w}(\beta) = \inf\{\|\beta - z\|_w : \mathrm{IsSparseVec}\,s\,z\}$. -/
noncomputable def bestSparseOrderedL1Error {p : ℕ} (w : Fin p → ℝ) (s : ℕ) (β : Fin p → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ z : Fin p → ℝ, IsSparseVec s z ∧ r = orderedL1Norm w (β - z)}

/-- Definitional unfolding of `Matrix.bestSparseOrderedL1Error`. -/
lemma bestSparseOrderedL1Error_def {p : ℕ} (w : Fin p → ℝ) (s : ℕ) (β : Fin p → ℝ) :
    bestSparseOrderedL1Error w s β =
      sInf {r : ℝ | ∃ z : Fin p → ℝ, IsSparseVec s z ∧ r = orderedL1Norm w (β - z)} := rfl

/-- **Best $s$-term $\ell_1$ approximation error**
$\sigma_{s, 1}(\beta) = \inf\{\|\beta - z\|_1 : \mathrm{IsSparseVec}\,s\,z\}$. -/
noncomputable def bestSparseL1Error {p : ℕ} (s : ℕ) (β : Fin p → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ z : Fin p → ℝ, IsSparseVec s z ∧ r = vecL1Norm (β - z)}

/-- Definitional unfolding of `Matrix.bestSparseL1Error`. -/
lemma bestSparseL1Error_def {p : ℕ} (s : ℕ) (β : Fin p → ℝ) :
    bestSparseL1Error s β =
      sInf {r : ℝ | ∃ z : Fin p → ℝ, IsSparseVec s z ∧ r = vecL1Norm (β - z)} := rfl

/-- Nonemptiness of the feasible error set in `Matrix.bestSparseOrderedL1Error`. -/
lemma bestSparseOrderedL1Error_set_nonempty {p : ℕ} (w : Fin p → ℝ) (s : ℕ) (β : Fin p → ℝ) :
    {r : ℝ | ∃ z : Fin p → ℝ, IsSparseVec s z ∧ r = orderedL1Norm w (β - z)}.Nonempty :=
  ⟨orderedL1Norm w β, 0, isSparseVec_zero s, by simp⟩

/-- Lower boundedness of the feasible error set in `Matrix.bestSparseOrderedL1Error` when
$w \ge 0$. -/
lemma bddBelow_bestSparseOrderedL1Error_set {p : ℕ} {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j)
    (s : ℕ) (β : Fin p → ℝ) :
    BddBelow {r : ℝ | ∃ z : Fin p → ℝ, IsSparseVec s z ∧ r = orderedL1Norm w (β - z)} :=
  ⟨0, fun _ ⟨z, _, hr⟩ ↦ hr ▸ orderedL1Norm_nonneg hw (β - z)⟩

/-- Nonemptiness of the feasible error set in `Matrix.bestSparseL1Error`. -/
lemma bestSparseL1Error_set_nonempty {p : ℕ} (s : ℕ) (β : Fin p → ℝ) :
    {r : ℝ | ∃ z : Fin p → ℝ, IsSparseVec s z ∧ r = vecL1Norm (β - z)}.Nonempty :=
  ⟨vecL1Norm β, 0, isSparseVec_zero s, by simp⟩

/-- Lower boundedness of the feasible error set in `Matrix.bestSparseL1Error`. -/
lemma bddBelow_bestSparseL1Error_set {p : ℕ} (s : ℕ) (β : Fin p → ℝ) :
    BddBelow {r : ℝ | ∃ z : Fin p → ℝ, IsSparseVec s z ∧ r = vecL1Norm (β - z)} :=
  ⟨0, fun _ ⟨z, _, hr⟩ ↦ hr ▸ vecL1Norm_nonneg (β - z)⟩

/-- `Matrix.bestSparseOrderedL1Error` is nonnegative when $w \ge 0$. -/
lemma bestSparseOrderedL1Error_nonneg {p : ℕ} {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j) (s : ℕ)
    (β : Fin p → ℝ) : 0 ≤ bestSparseOrderedL1Error w s β :=
  le_csInf (bestSparseOrderedL1Error_set_nonempty w s β) fun _ ⟨z, _, hr⟩ ↦
    hr ▸ orderedL1Norm_nonneg hw (β - z)

/-- `Matrix.bestSparseL1Error` is nonnegative. -/
lemma bestSparseL1Error_nonneg {p : ℕ} (s : ℕ) (β : Fin p → ℝ) : 0 ≤ bestSparseL1Error s β :=
  le_csInf (bestSparseL1Error_set_nonempty s β) fun _ ⟨z, _, hr⟩ ↦
    hr ▸ vecL1Norm_nonneg (β - z)

/-- Every $s$-sparse vector $z$ upper-bounds `Matrix.bestSparseOrderedL1Error w s β` when
$w \ge 0$. -/
lemma bestSparseOrderedL1Error_le_of_isSparseVec {p : ℕ} {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j)
    {s : ℕ} (β : Fin p → ℝ) {z : Fin p → ℝ} (hz : IsSparseVec s z) :
    bestSparseOrderedL1Error w s β ≤ orderedL1Norm w (β - z) :=
  csInf_le (bddBelow_bestSparseOrderedL1Error_set hw s β) ⟨z, hz, rfl⟩

/-- Every $s$-sparse vector $z$ upper-bounds `Matrix.bestSparseL1Error s β`. -/
lemma bestSparseL1Error_le_of_isSparseVec {p s : ℕ} (β : Fin p → ℝ) {z : Fin p → ℝ}
    (hz : IsSparseVec s z) : bestSparseL1Error s β ≤ vecL1Norm (β - z) :=
  csInf_le (bddBelow_bestSparseL1Error_set s β) ⟨z, hz, rfl⟩

/-- If $\beta$ is $s$-sparse and $w \ge 0$, then `Matrix.bestSparseOrderedL1Error w s β = 0`. -/
lemma bestSparseOrderedL1Error_eq_zero_of_isSparseVec {p : ℕ} {w : Fin p → ℝ}
    (hw : ∀ j, 0 ≤ w j) {s : ℕ} {β : Fin p → ℝ} (hβ : IsSparseVec s β) :
    bestSparseOrderedL1Error w s β = 0 :=
  le_antisymm ((bestSparseOrderedL1Error_le_of_isSparseVec hw β hβ).trans_eq (by simp))
    (bestSparseOrderedL1Error_nonneg hw s β)

/-- If $\beta$ is $s$-sparse, then `Matrix.bestSparseL1Error s β = 0`. -/
lemma bestSparseL1Error_eq_zero_of_isSparseVec {p s : ℕ} {β : Fin p → ℝ} (hβ : IsSparseVec s β) :
    bestSparseL1Error s β = 0 :=
  le_antisymm ((bestSparseL1Error_le_of_isSparseVec β hβ).trans_eq (by simp))
    (bestSparseL1Error_nonneg s β)

@[simp, grind =] lemma bestSparseOrderedL1Error_zero_right {p : ℕ} {w : Fin p → ℝ}
    (hw : ∀ j, 0 ≤ w j) (s : ℕ) : bestSparseOrderedL1Error w s (0 : Fin p → ℝ) = 0 :=
  bestSparseOrderedL1Error_eq_zero_of_isSparseVec hw (isSparseVec_zero s)

@[simp, grind =] lemma bestSparseL1Error_zero_right {p : ℕ} (s : ℕ) :
    bestSparseL1Error s (0 : Fin p → ℝ) = 0 :=
  bestSparseL1Error_eq_zero_of_isSparseVec (isSparseVec_zero s)

/-- Constant nonnegative weights $\lambda \ge 0$ scale `Matrix.bestSparseL1Error` by $\lambda$. -/
theorem bestSparseOrderedL1Error_const {p : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (s : ℕ)
    (β : Fin p → ℝ) :
    bestSparseOrderedL1Error (fun _ ↦ lam) s β = lam * bestSparseL1Error s β := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [zero_mul]
    have hset : {r : ℝ | ∃ z : Fin p → ℝ, IsSparseVec s z ∧
        r = orderedL1Norm (fun _ ↦ (0 : ℝ)) (β - z)} = {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, orderedL1Norm_const, zero_mul, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨0, isSparseVec_zero s, hr⟩⟩
    rw [bestSparseOrderedL1Error_def, hset, csInf_singleton]
  · refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hlam_pos]
      refine le_csInf (bestSparseL1Error_set_nonempty s β) fun r ⟨z, hz, hr⟩ ↦ ?_
      rw [div_le_iff₀' hlam_pos, hr, ← orderedL1Norm_const lam (β - z)]
      exact bestSparseOrderedL1Error_le_of_isSparseVec (fun _ ↦ hlam) β hz
    · refine le_csInf (bestSparseOrderedL1Error_set_nonempty (fun _ ↦ lam) s β)
        fun r ⟨z, hz, hr⟩ ↦ ?_
      rw [hr, orderedL1Norm_const]
      exact mul_le_mul_of_nonneg_left (bestSparseL1Error_le_of_isSparseVec β hz) hlam

/-- **Magnitude interlacing under $s$-sparse perturbations**: for $s \le p$, any $s$-sparse vector
$z \in \mathbb{R}^p$, and any $k < p - s$, $(\beta - z)^\sharp_k \ge \beta^\sharp_{s + k}$. -/
theorem absDecSort_tail_le_absDecSort_sub_of_isSparseVec {p s : ℕ} (hs : s ≤ p) (β : Fin p → ℝ)
    {z : Fin p → ℝ} (hz : IsSparseVec s z) (k : Fin (p - s)) :
    absDecSort β ⟨s + k.1, by omega⟩ ≤ absDecSort (β - z) ⟨k.1, by omega⟩ := by
  rcases isSparseVec_iff.mp hz with ⟨T, hTcard, hz0⟩
  set a := absDecSort β ⟨s + k.1, by omega⟩
  let σ := Tuple.sortDesc (fun i : Fin p ↦ |β i|)
  let A : Finset (Fin p) :=
    (Finset.univ.filter fun j : Fin p ↦ j.1 < s + k.1 + 1).map σ.toEmbedding
  have hAcard : A.card = s + k.1 + 1 := by
    rw [Finset.card_map, filter_val_lt_eq_map_castLE (by omega : s + k.1 + 1 ≤ p),
      Finset.card_map, Finset.card_fin]
  have hsdiff_card : k.1 < (A \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter A T
    have h2 : (A ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hsub : A \ T ⊆ Finset.univ.filter (fun i : Fin p ↦ a ≤ |(β - z) i|) := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiA, hiT⟩
    rcases Finset.mem_map.mp hiA with ⟨j, hj, rfl⟩
    have hj_lt : j.1 < s + k.1 + 1 := (Finset.mem_filter.mp hj).2
    have hj_le : j ≤ ⟨s + k.1, by omega⟩ := Fin.le_def.mpr (by simp only; omega)
    have hβj : a ≤ |β (σ j)| :=
      (absDecSort_antitone β hj_le).trans_eq
        (by rw [absDecSort_def, TauCeti.decSort_eq_comp_sortDesc]; rfl)
    simp only [Equiv.toEmbedding_apply] at hiT ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, hz0 _ hiT, sub_zero]
    exact hβj
  have hcard_sort : (Finset.univ.filter fun i : Fin p ↦ a ≤ |(β - z) i|).card =
      (Finset.univ.filter fun j : Fin p ↦ a ≤ absDecSort (β - z) j).card :=
    Finset.card_equiv (Tuple.sortDesc (fun i : Fin p ↦ |(β - z) i|)).symm fun i ↦ by
      simp [absDecSort_def, TauCeti.decSort_eq_comp_sortDesc]
  exact (Tuple.lt_card_ge_iff_apply_ge_of_antitone (absDecSort_antitone (β - z))).mp
    (hsdiff_card.trans_le ((Finset.card_le_card hsub).trans_eq hcard_sort))

private def tailFrontPerm {p s : ℕ} (hs : s ≤ p) : Equiv.Perm (Fin p) where
  toFun j := if hj : j.1 < p - s then ⟨s + j.1, by omega⟩ else ⟨j.1 - (p - s), by omega⟩
  invFun i := if hi : i.1 < s then ⟨p - s + i.1, by omega⟩ else ⟨i.1 - s, by omega⟩
  left_inv j := by
    ext
    by_cases hj : j.1 < p - s
    · have h1 : ¬ s + j.1 < s := by omega
      simp [hj, h1]
    · have h2 : j.1 - (p - s) < s := by omega
      simp [hj, h2]; omega
  right_inv i := by
    ext
    by_cases hi : i.1 < s
    · have h1 : ¬ p - s + i.1 < p - s := by omega
      simp [hi, h1]
    · have h2 : i.1 - s < p - s := by omega
      simp [hi, h2]; omega

private def extTailPerm {p s : ℕ} (τ : Equiv.Perm (Fin (p - s))) : Equiv.Perm (Fin p) where
  toFun j := if hj : j.1 < s then j else ⟨s + (τ ⟨j.1 - s, by omega⟩).1, by omega⟩
  invFun j := if hj : j.1 < s then j else ⟨s + (τ.symm ⟨j.1 - s, by omega⟩).1, by omega⟩
  left_inv j := by
    ext; by_cases hj : j.1 < s
    · simp [hj]
    · have hnot : ¬ s + (τ ⟨j.1 - s, by omega⟩).1 < s := by omega
      simp only [hj, ↓reduceDIte, hnot]
      have hsub : (⟨s + (τ ⟨j.1 - s, by omega⟩).1 - s, by omega⟩ : Fin (p - s)) =
          τ ⟨j.1 - s, by omega⟩ := by ext; simp
      rw [hsub, Equiv.symm_apply_apply]; simp; omega
  right_inv j := by
    ext; by_cases hj : j.1 < s
    · simp [hj]
    · have hnot : ¬ s + (τ.symm ⟨j.1 - s, by omega⟩).1 < s := by omega
      simp only [hj, ↓reduceDIte, hnot]
      have hsub : (⟨s + (τ.symm ⟨j.1 - s, by omega⟩).1 - s, by omega⟩ : Fin (p - s)) =
          τ.symm ⟨j.1 - s, by omega⟩ := by ext; simp
      rw [hsub, Equiv.apply_symm_apply]; simp; omega

private lemma absDecSort_sub_vecRestrict_map_eq {p s : ℕ} (hs : s ≤ p) (σ : Equiv.Perm (Fin p))
    (v : Fin p → ℝ) :
    let S : Finset (Fin p) := (Finset.univ.filter fun j : Fin p ↦ j.1 < s).map σ.toEmbedding
    let g : Fin (p - s) → ℝ := TauCeti.decSort (fun k : Fin (p - s) ↦ |v (σ ⟨s + k.1, by omega⟩)|)
    absDecSort (v - vecRestrict S v) =
      fun j : Fin p ↦ if hj : j.1 < p - s then g ⟨j.1, hj⟩ else 0 := by
  intro S g
  let τ := Tuple.sortDesc (fun k : Fin (p - s) ↦ |v (σ ⟨s + k.1, by omega⟩)|)
  let π : Equiv.Perm (Fin p) := σ * extTailPerm τ * tailFrontPerm hs
  let pad : Fin p → ℝ := fun j ↦ if hj : j.1 < p - s then g ⟨j.1, hj⟩ else 0
  have hcomp : (fun j : Fin p ↦ |((v - vecRestrict S v) ∘ π) j|) = pad := by
    ext j
    simp only [Function.comp_apply, π, Equiv.Perm.coe_mul, tailFrontPerm, extTailPerm,
      Equiv.coe_fn_mk, pad]
    by_cases hj : j.1 < p - s
    · have hnot_lt_s : ¬ s + j.1 < s := by omega
      simp only [hj, ↓reduceDIte, hnot_lt_s]
      have hnotS : σ ⟨s + (τ ⟨s + j.1 - s, by omega⟩).1, by omega⟩ ∉ S := by
        simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, σ.injective.eq_iff]
        rintro ⟨i, hi, heq⟩; have := congrArg Fin.val heq; simp at this; omega
      simp only [Pi.sub_apply, vecRestrict_apply, hnotS, ↓reduceIte, sub_zero]
      have harg : (⟨s + (τ ⟨s + j.1 - s, by omega⟩).1, by omega⟩ : Fin p) =
          ⟨s + (τ ⟨j.1, hj⟩).1, by omega⟩ := by ext; simp
      rw [harg, show g = TauCeti.decSort _ from rfl, TauCeti.decSort_eq_comp_sortDesc]; rfl
    · have hlt_s : j.1 - (p - s) < s := by omega
      have hinS : σ ⟨j.1 - (p - s), by omega⟩ ∈ S :=
        Finset.mem_map.mpr ⟨⟨j.1 - (p - s), by omega⟩, Finset.mem_filter.mpr ⟨by simp, hlt_s⟩, rfl⟩
      simp [hj, hlt_s, Pi.sub_apply, vecRestrict_apply, hinS]
  have hg_nn : ∀ k : Fin (p - s), 0 ≤ g k := fun k ↦ by
    rw [show g = TauCeti.decSort _ from rfl, TauCeti.decSort_eq_comp_sortDesc]; exact abs_nonneg _
  have hpad_nn : ∀ j : Fin p, 0 ≤ pad j := fun j ↦ by
    dsimp [pad]; split_ifs with hj
    · exact hg_nn ⟨j.1, hj⟩
    · exact le_rfl
  have hpad_anti : Antitone pad := fun i j hij ↦ by
    dsimp [pad]
    by_cases hj : j.1 < p - s
    · have hi : i.1 < p - s := lt_of_le_of_lt (Fin.le_def.mp hij) hj
      simp only [hi, hj, ↓reduceDIte]
      exact TauCeti.decSort_antitone _ (Fin.le_def.mpr (Fin.le_def.mp hij))
    · by_cases hi : i.1 < p - s
      · simp only [hi, hj, ↓reduceDIte]; exact hg_nn ⟨i.1, hi⟩
      · simp [hi, hj]
  rw [← absDecSort_comp_perm (v - vecRestrict S v) π,
    ← absDecSort_abs ((v - vecRestrict S v) ∘ π), hcomp]
  exact absDecSort_eq_self_of_antitone_of_nonneg hpad_anti hpad_nn

private lemma exists_isSparseVec_orderedL1Norm_eq_tail_sum {p s : ℕ} (hs : s ≤ p)
    (w β : Fin p → ℝ) :
    ∃ z : Fin p → ℝ, IsSparseVec s z ∧ orderedL1Norm w (β - z) =
      ∑ k : Fin (p - s), w ⟨k.1, by omega⟩ * absDecSort β ⟨s + k.1, by omega⟩ := by
  let σ := Tuple.sortDesc (fun i : Fin p ↦ |β i|)
  let S : Finset (Fin p) := (Finset.univ.filter fun j : Fin p ↦ j.1 < s).map σ.toEmbedding
  have hScard : S.card = s := by
    rw [Finset.card_map, filter_val_lt_eq_map_castLE hs, Finset.card_map, Finset.card_fin]
  refine ⟨vecRestrict S β, (isSparseVec_vecRestrict S β).mono hScard.le, ?_⟩
  rw [orderedL1Norm_def, absDecSort_sub_vecRestrict_map_eq hs σ β]
  have hg : TauCeti.decSort (fun k : Fin (p - s) ↦ |β (σ ⟨s + k.1, by omega⟩)|) =
      fun k : Fin (p - s) ↦ absDecSort β ⟨s + k.1, by omega⟩ := by
    have hfun : (fun k : Fin (p - s) ↦ |β (σ ⟨s + k.1, by omega⟩)|) =
        fun k : Fin (p - s) ↦ absDecSort β ⟨s + k.1, by omega⟩ := by
      ext k; rw [absDecSort_def, TauCeti.decSort_eq_comp_sortDesc]; rfl
    rw [hfun]
    exact TauCeti.decSort_eq_self_of_antitone fun a b hab ↦
      absDecSort_antitone β (Fin.le_def.mpr (Nat.add_le_add_left (Fin.le_def.mp hab) s))
  rw [hg]
  have hsub : (∑ k : Fin (p - s), w ⟨k.1, by omega⟩ * absDecSort β ⟨s + k.1, by omega⟩) =
      ∑ j ∈ Finset.univ.map (Fin.castLEEmb (Nat.sub_le p s)),
        w j * (if hj : j.1 < p - s then absDecSort β ⟨s + j.1, by omega⟩ else 0) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.castLEEmb_apply, Fin.val_castLE, k.isLt, ↓reduceDIte]
    rfl
  rw [hsub]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_).symm
  have hge : ¬ j.1 < p - s := fun hlt ↦
    hjnot (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
  simp [hge]

/-- **Exact leading-weight tail formula** for `Matrix.bestSparseOrderedL1Error`: for $s \le p$ and
nonnegative weights $w \ge 0$,
$\sigma_{s, w}(\beta) = \sum_{k < p - s} w_k \beta^\sharp_{s + k}$. -/
theorem bestSparseOrderedL1Error_eq_sum_tail {p s : ℕ} (hs : s ≤ p) {w : Fin p → ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (β : Fin p → ℝ) :
    bestSparseOrderedL1Error w s β =
      ∑ k : Fin (p - s), w ⟨k.1, by omega⟩ * absDecSort β ⟨s + k.1, by omega⟩ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, hsum⟩ := exists_isSparseVec_orderedL1Norm_eq_tail_sum hs w β
    exact (bestSparseOrderedL1Error_le_of_isSparseVec hw_nn β hz).trans_eq hsum
  · refine le_csInf (bestSparseOrderedL1Error_set_nonempty w s β) fun r ⟨z, hz, hr⟩ ↦ ?_
    rw [hr, orderedL1Norm_def]
    calc
      ∑ k : Fin (p - s), w ⟨k.1, by omega⟩ * absDecSort β ⟨s + k.1, by omega⟩
        ≤ ∑ k : Fin (p - s), w ⟨k.1, by omega⟩ * absDecSort (β - z) ⟨k.1, by omega⟩ :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (absDecSort_tail_le_absDecSort_sub_of_isSparseVec hs β hz k) (hw_nn ⟨k.1, by omega⟩)
      _ = ∑ j ∈ Finset.univ.map (Fin.castLEEmb (Nat.sub_le p s)), w j * absDecSort (β - z) j := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ j : Fin p, w j * absDecSort (β - z) j :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦
            mul_nonneg (hw_nn j) (absDecSort_nonneg (β - z) j)

/-- Attainment of `Matrix.bestSparseOrderedL1Error` by an $s$-sparse vector when $s \le p$ and
$w \ge 0$. -/
theorem exists_isSparseVec_orderedL1Norm_eq_bestSparseOrderedL1Error {p s : ℕ} (hs : s ≤ p)
    {w : Fin p → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (β : Fin p → ℝ) :
    ∃ z : Fin p → ℝ, IsSparseVec s z ∧
      orderedL1Norm w (β - z) = bestSparseOrderedL1Error w s β := by
  obtain ⟨z, hz, hsum⟩ := exists_isSparseVec_orderedL1Norm_eq_tail_sum hs w β
  exact ⟨z, hz, hsum.trans (bestSparseOrderedL1Error_eq_sum_tail hs hw_nn β).symm⟩

/-- **Exact tail-sum formula** for `Matrix.bestSparseL1Error`: for $s \le p$,
$\sigma_{s, 1}(\beta) = \sum_{k < p - s} \beta^\sharp_{s + k}$. -/
theorem bestSparseL1Error_eq_sum_tail {p s : ℕ} (hs : s ≤ p) (β : Fin p → ℝ) :
    bestSparseL1Error s β = ∑ k : Fin (p - s), absDecSort β ⟨s + k.1, by omega⟩ := by
  have h1 := bestSparseOrderedL1Error_const (p := p) zero_le_one s β
  rw [one_mul] at h1
  rw [← h1, bestSparseOrderedL1Error_eq_sum_tail hs (fun _ ↦ zero_le_one) β]
  simp

end BestSparseOrderedL1Error

/-! ### 4. Finite-dimensional `PiLp` norm bridges, Hölder bounds, and interpolation -/

section PiLpBridgesAndInterpolation

/-- Bridge from `WithLp 1` norm on `Fin p → ℝ` to `Matrix.vecL1Norm`. -/
theorem norm_toLp_one {p : ℕ} (u : Fin p → ℝ) : ‖WithLp.toLp 1 u‖ = vecL1Norm u := by
  rw [PiLp.norm_eq_of_L1, vecL1Norm_def]; rfl

/-- Bridge from `WithLp 2` norm on `Fin p → ℝ` to `Matrix.vecL2Norm`. -/
theorem norm_toLp_two {p : ℕ} (u : Fin p → ℝ) : ‖WithLp.toLp 2 u‖ = vecL2Norm u :=
  (vecL2Norm_eq_norm_toLp u).symm

/-- Rearrangement invariance of every `PiLp` norm ($1 \le q \le \infty$) under
`Matrix.absDecSort`. -/
theorem norm_toLp_absDecSort {p : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (u : Fin p → ℝ) :
    ‖WithLp.toLp q (absDecSort u)‖ = ‖WithLp.toLp q u‖ := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  obtain ⟨σ, hσ⟩ := exists_perm_absDecSort u
  rw [hσ]
  have habs : ‖WithLp.toLp q (fun j : Fin p ↦ |u (σ j)|)‖ = ‖WithLp.toLp q (u ∘ σ)‖ := by
    rcases q.dichotomy with rfl | hqr
    · simp only [PiLp.norm_eq_ciSup, Function.comp_apply, Real.norm_eq_abs, abs_abs]
    · simp only [PiLp.norm_eq_sum (zero_lt_one.trans_le hqr), Function.comp_apply,
        Real.norm_eq_abs, abs_abs]
  rw [habs, ← (LinearIsometryEquiv.piLpCongrLeft q ℝ ℝ σ.symm).norm_map (WithLp.toLp q u)]
  congr 1

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (hr : 1 ≤ r) :
    (∑ i ∈ s, f i ^ r) ≤ (∑ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Real.zero_rpow (by linarith)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).trans
      (Real.add_rpow_le_rpow_add (hf a (Finset.mem_insert_self a s))
        (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hr)

/-- Antitonicity of finite-dimensional `PiLp` norms in the exponent:
$\|u\|_{q_2} \le \|u\|_{q_1}$ whenever $1 \le q_1 \le q_2 \le \infty$. -/
theorem norm_toLp_anti {p : ℕ} {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂) (u : Fin p → ℝ) :
    ‖WithLp.toLp q₂ u‖ ≤ ‖WithLp.toLp q₁ u‖ := by
  have : Fact (1 ≤ q₁) := ⟨hq₁⟩
  rcases eq_or_ne q₂ ⊤ with rfl | hq₂_top
  · rw [PiLp.norm_eq_ciSup]
    cases isEmpty_or_nonempty (Fin p)
    · rw [Real.iSup_of_isEmpty]; exact norm_nonneg (WithLp.toLp q₁ u)
    · exact ciSup_le fun i ↦ PiLp.norm_apply_le (WithLp.toLp q₁ u) i
  · have hq₁_top : q₁ ≠ ⊤ := ne_top_of_le_ne_top hq₂_top hq
    have hr₁ : 1 ≤ q₁.toReal := by simpa using ENNReal.toReal_mono hq₁_top hq₁
    have hr₁₂ : q₁.toReal ≤ q₂.toReal := ENNReal.toReal_mono hq₂_top hq
    have hr₁_pos : 0 < q₁.toReal := zero_lt_one.trans_le hr₁
    have hr₂_pos : 0 < q₂.toReal := hr₁_pos.trans_le hr₁₂
    rw [PiLp.norm_eq_sum hr₂_pos, PiLp.norm_eq_sum hr₁_pos]
    have hsum : (∑ i : Fin p, ‖u i‖ ^ q₂.toReal) ≤
        (∑ i : Fin p, ‖u i‖ ^ q₁.toReal) ^ (q₂.toReal / q₁.toReal) := by
      calc
        ∑ i : Fin p, ‖u i‖ ^ q₂.toReal
          = ∑ i : Fin p, (‖u i‖ ^ q₁.toReal) ^ (q₂.toReal / q₁.toReal) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [← Real.rpow_mul (norm_nonneg _), div_eq_inv_mul, ← mul_assoc,
                mul_inv_cancel₀ hr₁_pos.ne', one_mul]
        _ ≤ (∑ i : Fin p, ‖u i‖ ^ q₁.toReal) ^ (q₂.toReal / q₁.toReal) :=
          sum_rpow_le_rpow_sum Finset.univ (fun i ↦ ‖u i‖ ^ q₁.toReal)
            (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ((one_le_div hr₁_pos).mpr hr₁₂)
    exact (Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum
      (one_div_nonneg.mpr hr₂_pos.le)).trans_eq <| by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          div_mul_div_cancel₀' hr₂_pos.ne']

private lemma norm_toLp_castLE_le {p s : ℕ} (hs : s ≤ p) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (v : Fin p → ℝ) :
    ‖WithLp.toLp q (fun j : Fin s ↦ v (Fin.castLE hs j))‖ ≤ ‖WithLp.toLp q v‖ := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  rcases q.dichotomy with rfl | hqr
  · rw [PiLp.norm_eq_ciSup]
    cases isEmpty_or_nonempty (Fin s)
    · rw [Real.iSup_of_isEmpty]; exact norm_nonneg (WithLp.toLp ⊤ v)
    · exact ciSup_le fun j ↦ PiLp.norm_apply_le (WithLp.toLp ⊤ v) (Fin.castLE hs j)
  · have hpos : 0 < q.toReal := zero_lt_one.trans_le hqr
    rw [PiLp.norm_eq_sum hpos, PiLp.norm_eq_sum hpos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
      (one_div_nonneg.mpr hpos.le)
    dsimp only [WithLp.ofLp_toLp]
    have hmap : (∑ j : Fin s, ‖v (Fin.castLE hs j)‖ ^ q.toReal) =
        ∑ i ∈ Finset.univ.map (Fin.castLEEmb hs), ‖v i‖ ^ q.toReal := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- **Truncated ordered-$\ell_1$ Hölder bound**: for $s \le p$, $1 < q \le \infty$, and $w \ge 0$,
$\sum_{j < s} w_j u^\sharp_j \le \|w_{[s]}\|_{q'} \|u\|_q$. -/
theorem sum_mul_absDecSort_take_le_norm_toLp {p s : ℕ} (hs : s ≤ p) {q : ℝ≥0∞} (hq : 1 < q)
    (w u : Fin p → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ j : Fin s, w (Fin.castLE hs j) * absDecSort u (Fin.castLE hs j)) ≤
      ‖WithLp.toLp q.conjExponent (fun j : Fin s ↦ w (Fin.castLE hs j))‖ * ‖WithLp.toLp q u‖ := by
  set ws : Fin s → ℝ := fun j ↦ w (Fin.castLE hs j)
  set us : Fin s → ℝ := fun j ↦ absDecSort u (Fin.castLE hs j)
  have hq1 : 1 ≤ q := hq.le
  have hpq : q.HolderConjugate q.conjExponent := ENNReal.HolderConjugate.conjExponent hq1
  have hpq_symm : q.conjExponent.HolderConjugate q := hpq.symm
  have hq'1 : 1 ≤ q.conjExponent := @ENNReal.HolderConjugate.one_le _ _ hpq_symm
  have : Fact (1 ≤ q) := ⟨hq1⟩
  have : Fact (1 ≤ q.conjExponent) := ⟨hq'1⟩
  have hholder_s : (∑ j : Fin s, ws j * us j) ≤
      ‖WithLp.toLp q.conjExponent ws‖ * ‖WithLp.toLp q us‖ := by
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · have hconj_top : (⊤ : ℝ≥0∞).conjExponent = 1 := by simp [ENNReal.conjExponent]
      rw [hconj_top, PiLp.norm_eq_of_L1]
      have hws_sum : (∑ j : Fin s, ‖(WithLp.toLp 1 ws) j‖) = ∑ j : Fin s, ws j :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp [ws, Real.norm_eq_abs, abs_of_nonneg (hw (Fin.castLE hs j))]
      rw [hws_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        ((le_abs_self (us j)).trans (PiLp.norm_apply_le (WithLp.toLp ⊤ us) j))
        (hw (Fin.castLE hs j))
    · have hq'_top : q.conjExponent ≠ ⊤ :=
        ((@ENNReal.HolderConjugate.lt_top_iff_one_lt _ _ hpq_symm).mpr hq).ne
      have hpq_real : q.conjExponent.toReal.HolderConjugate q.toReal :=
        (@ENNReal.HolderConjugate.toReal_of_ne_top _ _ hq_top hq'_top hpq).symm
      rw [PiLp.norm_eq_sum hpq_real.pos, PiLp.norm_eq_sum hpq_real.symm.pos]
      simpa only [PiLp.toLp_apply, Real.norm_eq_abs] using
        Real.inner_le_Lp_mul_Lq Finset.univ ws us hpq_real
  exact hholder_s.trans <| (mul_le_mul_of_nonneg_left (norm_toLp_castLE_le hs hq1 (absDecSort u))
    (norm_nonneg _)).trans_eq (by rw [norm_toLp_absDecSort hq1 u])

private lemma conjExponent_mem_Icc_of_two_le {q : ℝ≥0∞} (hq : 2 ≤ q) :
    1 ≤ q.conjExponent ∧ q.conjExponent ≤ 2 ∧ q⁻¹ + (q.conjExponent)⁻¹ = 1 := by
  have hq1 : 1 ≤ q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq
  have hpq : q.HolderConjugate q.conjExponent := ENNReal.HolderConjugate.conjExponent hq1
  have hpq_symm : q.conjExponent.HolderConjugate q := hpq.symm
  have hadd : q⁻¹ + (q.conjExponent)⁻¹ = 1 :=
    @ENNReal.HolderConjugate.inv_add_inv_eq_one _ _ hpq
  have hq'1 : 1 ≤ q.conjExponent := @ENNReal.HolderConjugate.one_le _ _ hpq_symm
  have hq'2 : q.conjExponent ≤ 2 := by
    have hinv : (2 : ℝ≥0∞)⁻¹ ≤ (q.conjExponent)⁻¹ := by
      rw [← @ENNReal.HolderConjugate.one_sub_inv _ _ hpq,
        ← @ENNReal.HolderConjugate.one_sub_inv 2 2 ENNReal.HolderConjugate.instTwoTwo]
      exact tsub_le_tsub_left (ENNReal.inv_le_inv.mpr hq) 1
    exact ENNReal.inv_le_inv.mp hinv
  exact ⟨hq'1, hq'2, hadd⟩

/-- **Conjugate-exponent $\ell_{q'}$ upper bound via $\ell_2$**: for $1 \le s \le p$ and
$2 \le q \le \infty$, $\|w_{[s]}\|_{q'} \le s^{1/2 - 1/q} (\sum_{j < s} w_j^2)^{1/2}$. -/
theorem norm_toLp_conjExponent_take_le_rpow_l2 {p s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ p)
    {q : ℝ≥0∞} (hq : 2 ≤ q) (w : Fin p → ℝ) :
    ‖WithLp.toLp q.conjExponent (fun j : Fin s ↦ w (Fin.castLE hs j))‖ ≤
      (s : ℝ) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal) *
        Real.sqrt (∑ j : Fin s, (w (Fin.castLE hs j)) ^ 2) := by
  set ws : Fin s → ℝ := fun j ↦ w (Fin.castLE hs j)
  obtain ⟨hq'1, hq'2, hadd_enn⟩ := conjExponent_mem_Icc_of_two_le hq
  have hq'_top : q.conjExponent ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hq'2
  set r : ℝ := q.conjExponent.toReal
  have hr1 : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono hq'_top hq'1
  have hr2 : r ≤ 2 := by simpa [r] using ENNReal.toReal_mono (by norm_num) hq'2
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hexp_eq : (1 / 2 : ℝ) - (q⁻¹).toReal = 1 / r - 1 / 2 := by
    have hq_ne0 : q ≠ 0 := ((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hq).ne'
    have hq'_ne0 : q.conjExponent ≠ 0 := (zero_lt_one.trans_le hq'1).ne'
    have hadd_real : (q⁻¹).toReal + ((q.conjExponent)⁻¹).toReal = 1 := by
      have := congrArg ENNReal.toReal hadd_enn
      rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hq_ne0)
        (ENNReal.inv_ne_top.mpr hq'_ne0), ENNReal.toReal_one] at this
    have hinv_r : ((q.conjExponent)⁻¹).toReal = 1 / r := by rw [ENNReal.toReal_inv, one_div]
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin s ↦ (1 / (s : ℝ))) (fun j : Fin s ↦ ‖ws j‖ ^ r)
    (fun _ _ ↦ one_div_nonneg.mpr hs_pos.le) (by simp [hs_pos.ne'])
    (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ((one_le_div hr_pos).mpr hr2)
  have hjensen' : ((1 / (s : ℝ)) * ∑ j : Fin s, ‖ws j‖ ^ r) ^ (2 / r) ≤
      (1 / (s : ℝ)) * ∑ j : Fin s, (ws j) ^ 2 := by
    rw [← Finset.mul_sum] at hjensen
    refine hjensen.trans_eq (by
      rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hr_pos.ne', Real.rpow_two,
        Real.norm_eq_abs, sq_abs])
  have hsqrt := Real.sqrt_le_sqrt hjensen'
  have hsum_nn : 0 ≤ ∑ j : Fin s, ‖ws j‖ ^ r :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hlhs : Real.sqrt (((1 / (s : ℝ)) * ∑ j : Fin s, ‖ws j‖ ^ r) ^ (2 / r)) =
      ((s : ℝ) ^ (1 / r))⁻¹ * (∑ j : Fin s, ‖ws j‖ ^ r) ^ (1 / r) := by
    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_mul (mul_nonneg (one_div_nonneg.mpr hs_pos.le) hsum_nn),
      show (2 / r) * (1 / 2 : ℝ) = 1 / r by ring,
      Real.mul_rpow (one_div_nonneg.mpr hs_pos.le) hsum_nn, one_div, Real.inv_rpow hs_pos.le]
  have hrhs : Real.sqrt ((1 / (s : ℝ)) * ∑ j : Fin s, (ws j) ^ 2) =
      ((s : ℝ) ^ (1 / 2 : ℝ))⁻¹ * Real.sqrt (∑ j : Fin s, (ws j) ^ 2) := by
    rw [Real.sqrt_mul (one_div_nonneg.mpr hs_pos.le), Real.sqrt_eq_rpow (1 / (s : ℝ)),
      one_div (s : ℝ), Real.inv_rpow hs_pos.le]
  rw [hlhs, hrhs] at hsqrt
  rw [PiLp.norm_eq_sum hr_pos, hexp_eq]
  calc
    (∑ j : Fin s, ‖ws j‖ ^ r) ^ (1 / r)
      = (s : ℝ) ^ (1 / r) * (((s : ℝ) ^ (1 / r))⁻¹ * (∑ j : Fin s, ‖ws j‖ ^ r) ^ (1 / r)) := by
        rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hs_pos _).ne', one_mul]
    _ ≤ (s : ℝ) ^ (1 / r) * (((s : ℝ) ^ (1 / 2 : ℝ))⁻¹ * Real.sqrt (∑ j : Fin s, (ws j) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hs_pos.le _)
    _ = (s : ℝ) ^ (1 / r - 1 / 2) * Real.sqrt (∑ j : Fin s, (ws j) ^ 2) := by
        rw [← mul_assoc, ← div_eq_mul_inv, ← Real.rpow_sub hs_pos]

/-- **Conjugate-exponent $\ell_{q'}$ lower bound via $\ell_2$**: for $s \le p$ and
$2 \le q \le \infty$, $(\sum_{j < s} w_j^2)^{1/2} \le \|w_{[s]}\|_{q'}$. -/
theorem sqrt_sum_sq_take_le_norm_toLp_conjExponent {p s : ℕ} (hs : s ≤ p) {q : ℝ≥0∞}
    (hq : 2 ≤ q) (w : Fin p → ℝ) :
    Real.sqrt (∑ j : Fin s, (w (Fin.castLE hs j)) ^ 2) ≤
      ‖WithLp.toLp q.conjExponent (fun j : Fin s ↦ w (Fin.castLE hs j))‖ := by
  obtain ⟨hq'1, hq'2, _⟩ := conjExponent_mem_Icc_of_two_le hq
  have hl2 : Real.sqrt (∑ j : Fin s, (w (Fin.castLE hs j)) ^ 2) =
      ‖WithLp.toLp 2 (fun j : Fin s ↦ w (Fin.castLE hs j))‖ := by
    rw [PiLp.norm_eq_of_L2]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hl2]
  exact norm_toLp_anti hq'1 hq'2 _

/-- **Littlewood $\ell_1$–$\ell_2$ interpolation**: for $1 \le q \le 2$ and $u \in \mathbb{R}^p$,
$\|u\|_q \le \|u\|_1^{2/q - 1} \|u\|_2^{2 - 2/q}$. -/
theorem norm_toLp_interp_one_two {p : ℕ} {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (u : Fin p → ℝ) :
    ‖WithLp.toLp q u‖ ≤
      (vecL1Norm u) ^ (2 * (q⁻¹).toReal - 1) * (vecL2Norm u) ^ (2 - 2 * (q⁻¹).toReal) := by
  rcases hq1.eq_or_lt with rfl | hq1_lt
  · rw [norm_toLp_one]; norm_num
  · have hq_top : q ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hq2
    set r : ℝ := q.toReal
    have hr1 : 1 < r := by
      simpa [r] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq1_lt
    have hr2 : r ≤ 2 := by simpa [r] using ENNReal.toReal_mono (by norm_num) hq2
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hp_exp : 1 ≤ (r - 1)⁻¹ := by rw [← one_div, le_div_iff₀ (sub_pos.mpr hr1)]; linarith
    have hw_holder := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hp_exp
      (fun i : Fin p ↦ |u i|) (fun i : Fin p ↦ |u i| ^ (r - 1))
      (fun _ ↦ abs_nonneg _) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hlhs : (∑ i : Fin p, |u i| * |u i| ^ (r - 1)) = ∑ i : Fin p, ‖u i‖ ^ r :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.norm_eq_abs, ← Real.rpow_one_add' (abs_nonneg (u i)) (by linarith)]; ring_nf
    have hrhs_sq : (∑ i : Fin p, |u i| * (|u i| ^ (r - 1)) ^ (r - 1)⁻¹) = vecL2NormSq u := by
      rw [vecL2NormSq_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ (sub_pos.mpr hr1).ne',
        Real.rpow_one, ← sq, sq_abs]
    rw [hlhs, hrhs_sq, ← vecL1Norm_def, inv_inv] at hw_holder
    rw [PiLp.norm_eq_sum hr_pos, ENNReal.toReal_inv, ← one_div]
    refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hw_holder (one_div_nonneg.mpr hr_pos.le)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (vecL1Norm_nonneg u) _)
        (Real.rpow_nonneg (vecL2NormSq_nonneg u) _),
      ← Real.rpow_mul (vecL1Norm_nonneg u), ← sq_vecL2Norm u,
      ← Real.rpow_natCast (vecL2Norm u) 2, ← Real.rpow_mul (vecL2Norm_nonneg u),
      ← Real.rpow_mul (vecL2Norm_nonneg u)]
    congr 1 <;> congr 1 <;> (dsimp only [r] at hr_pos ⊢; field_simp [hr_pos.ne']; ring)

end PiLpBridgesAndInterpolation

/-! ### 5. Approximate-sparsity ordered-$\ell_1$ cone inequality, Slope minimizers, and witnesses -/

section ConeInequalityAndSlopeProgram

private lemma orderedL1Norm_sparse_sub_add_le {p s : ℕ} (hs : s ≤ p) {w : Fin p → ℝ}
    (hw_anti : Antitone w) (hw_nn : ∀ j, 0 ≤ w j) {z : Fin p → ℝ} (hz : IsSparseVec s z)
    (u : Fin p → ℝ) :
    orderedL1Norm w z - orderedL1Norm w (z + u) ≤
      (∑ j : Fin s, w (Fin.castLE hs j) * absDecSort u (Fin.castLE hs j)) -
        ∑ j : Fin p with s ≤ j.1, w j * absDecSort u j := by
  let σz := Tuple.sortDesc (fun i : Fin p ↦ |z i|)
  have hz_sort : ∀ j : Fin p, absDecSort z j = |z (σz j)| := fun j ↦ by
    rw [absDecSort_def, TauCeti.decSort_eq_comp_sortDesc]; rfl
  have hz_tail_zero : ∀ j : Fin p, s ≤ j.1 → z (σz j) = 0 := by
    intro j hj; by_contra hne
    have hpos : 0 < absDecSort z j := by rw [hz_sort]; exact abs_pos.mpr hne
    let A : Finset (Fin p) := (Finset.univ.filter fun i : Fin p ↦ i.1 < j.1 + 1).map σz.toEmbedding
    have hAsub : A ⊆ sparseSupport z := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
      have hi_lt : i.1 < j.1 + 1 := (Finset.mem_filter.mp hi).2
      have hij : i ≤ j := Fin.le_def.mpr (by omega)
      have hpos_i : 0 < |z (σz i)| := by
        rw [← hz_sort]; exact hpos.trans_le (absDecSort_antitone z hij)
      exact mem_sparseSupport_iff.mpr (abs_pos.mp hpos_i)
    have hAcard : A.card = j.1 + 1 := by
      rw [Finset.card_map, filter_val_lt_eq_map_castLE (by omega : j.1 + 1 ≤ p),
        Finset.card_map, Finset.card_fin]
    have hle := (Finset.card_le_card hAsub).trans (isSparseVec_iff_card_sparseSupport_le.mp hz)
    omega
  have hz_norm : orderedL1Norm w z =
      ∑ j : Fin s, w (Fin.castLE hs j) * |z (σz (Fin.castLE hs j))| := by
    rw [orderedL1Norm_def]
    have hmap : (∑ j : Fin s, w (Fin.castLE hs j) * |z (σz (Fin.castLE hs j))|) =
        ∑ j ∈ Finset.univ.map (Fin.castLEEmb hs), w j * absDecSort z j := by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hz_sort]; rfl
    rw [hmap]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_).symm
    have hge : s ≤ j.1 := Nat.le_of_not_lt fun hlt ↦
      hjnot (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    rw [hz_sort, hz_tail_zero j hge, abs_zero, mul_zero]
  let τ_tail := Tuple.sortDesc (fun k : Fin (p - s) ↦ |u (σz ⟨s + k.1, by omega⟩)|)
  let ρ : Equiv.Perm (Fin p) := σz * extTailPerm τ_tail
  have hrearr := sum_mul_abs_comp_perm_le_orderedL1Norm hw_anti hw_nn (z + u) ρ
  have hsplit_ρ : (∑ j : Fin p, w j * |(z + u) (ρ j)|) =
      (∑ j : Fin s, w (Fin.castLE hs j) * |(z + u) (σz (Fin.castLE hs j))|) +
        ∑ j : Fin p with s ≤ j.1, w j * |u (ρ j)| := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin p ↦ j.1 < s)
      (fun j ↦ w j * |(z + u) (ρ j)|)]
    congr 1
    · rw [filter_val_lt_eq_map_castLE hs, Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [ρ, extTailPerm, j.isLt]
    · refine Finset.sum_congr (by ext j; simp [not_lt]) fun j hj ↦ ?_
      have hnot : ¬ j.1 < s := not_lt.mpr (Finset.mem_filter.mp hj).2
      have hz0 : z (ρ j) = 0 := hz_tail_zero (extTailPerm τ_tail j) (by simp [extTailPerm, hnot])
      simp [Pi.add_apply, hz0]
  have hhead_lb : orderedL1Norm w z -
      (∑ j : Fin s, w (Fin.castLE hs j) * absDecSort u (Fin.castLE hs j)) ≤
      ∑ j : Fin s, w (Fin.castLE hs j) * |(z + u) (σz (Fin.castLE hs j))| := by
    have hhead_u : (∑ j : Fin s, w (Fin.castLE hs j) * |u (σz (Fin.castLE hs j))|) ≤
        ∑ j : Fin s, w (Fin.castLE hs j) * absDecSort u (Fin.castLE hs j) := by
      refine sum_mul_le_of_prefixSum_le
        (fun (a b : Fin s) hab ↦ hw_anti (Fin.le_def.mpr (Fin.le_def.mp hab)))
        (fun j ↦ hw_nn (Fin.castLE hs j)) fun k hk ↦ ?_
      rw [TauCeti.prefixSum_eq_sum_castLE hk, TauCeti.prefixSum_eq_sum_castLE hk]
      let B : Finset (Fin p) :=
        Finset.univ.map (((Fin.castLEEmb hk).trans (Fin.castLEEmb hs)).trans σz.toEmbedding)
      have hBsum : (∑ i ∈ B, |u i|) =
          ∑ j : Fin k, |u (σz (Fin.castLE hs (Fin.castLE hk j)))| := Finset.sum_map _ _ _
      rw [← hBsum]
      exact sum_abs_le_sum_absDecSort_take (hk.trans hs) u (by simp [B])
    have hrev : orderedL1Norm w z -
        (∑ j : Fin s, w (Fin.castLE hs j) * |u (σz (Fin.castLE hs j))|) ≤
        ∑ j : Fin s, w (Fin.castLE hs j) * |(z + u) (σz (Fin.castLE hs j))| := by
      rw [hz_norm, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn (Fin.castLE hs j))
      simpa [sub_neg_eq_add] using
        abs_sub_abs_le_abs_sub (z (σz (Fin.castLE hs j))) (-u (σz (Fin.castLE hs j)))
    linarith
  have htail_lb : (∑ j : Fin p with s ≤ j.1, w j * absDecSort u j) ≤
      ∑ j : Fin p with s ≤ j.1, w j * |u (ρ j)| := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hge : s ≤ j.1 := (Finset.mem_filter.mp hj).2
    have hnot : ¬ j.1 < s := not_lt.mpr hge
    let k : Fin (p - s) := ⟨j.1 - s, by omega⟩
    let S_z : Finset (Fin p) := (Finset.univ.filter fun i : Fin p ↦ i.1 < s).map σz.toEmbedding
    have hSz_card : S_z.card ≤ s := by
      rw [Finset.card_map, filter_val_lt_eq_map_castLE hs, Finset.card_map, Finset.card_fin]
    have hinterl := absDecSort_tail_le_absDecSort_sub_of_isSparseVec hs u
      ((isSparseVec_vecRestrict S_z u).mono hSz_card) k
    have hpad := congrFun (absDecSort_sub_vecRestrict_map_eq hs σz u) ⟨k.1, by omega⟩
    simp only [k.isLt, ↓reduceDIte] at hpad
    rw [hpad, TauCeti.decSort_eq_comp_sortDesc,
      show (⟨s + k.1, by omega⟩ : Fin p) = j by ext; simp [k]; omega] at hinterl
    have hρ_eq : |u (ρ j)| =
        ((fun m : Fin (p - s) ↦ |u (σz ⟨s + m.1, by omega⟩)|) ∘ τ_tail) ⟨k.1, k.isLt⟩ := by
      simp [ρ, extTailPerm, hnot, k]
    exact mul_le_mul_of_nonneg_left (hinterl.trans_eq hρ_eq.symm) (hw_nn j)
  linarith

/-- **Approximate-sparsity ordered-$\ell_1$ cone inequality** (Bellec–Lecué–Tsybakov / Zhou): for
$s \le p$, $\tau \in \mathbb{R}$, antitone nonnegative weights $w$, and $u = \hat{\beta} - \beta$,
$\tau \|u\|_w + \|\beta\|_w - \|\hat{\beta}\|_w \le (1 + \tau) \sum_{j < s} w_j u^\sharp_j -
(1 - \tau) \sum_{j \ge s} w_j u^\sharp_j + 2 \sigma_{s, w}(\beta)$. -/
theorem orderedL1Norm_sub_cone_le {p s : ℕ} (hs : s ≤ p) (τ : ℝ) {w : Fin p → ℝ}
    (hw_anti : Antitone w) (hw_nn : ∀ j, 0 ≤ w j) (β βHat : Fin p → ℝ) :
    τ * orderedL1Norm w (βHat - β) + orderedL1Norm w β - orderedL1Norm w βHat ≤
      (1 + τ) * (∑ j : Fin s, w (Fin.castLE hs j) * absDecSort (βHat - β) (Fin.castLE hs j)) -
        (1 - τ) * (∑ j : Fin p with s ≤ j.1, w j * absDecSort (βHat - β) j) +
        2 * bestSparseOrderedL1Error w s β := by
  set u := βHat - β
  obtain ⟨z, hz, hz_err⟩ := exists_isSparseVec_orderedL1Norm_eq_bestSparseOrderedL1Error hs hw_nn β
  have h1 : orderedL1Norm w β ≤ orderedL1Norm w z + orderedL1Norm w (β - z) := by
    simpa only [add_sub_cancel] using orderedL1Norm_add_le hw_anti hw_nn z (β - z)
  have h2 : orderedL1Norm w (z + u) ≤ orderedL1Norm w βHat + orderedL1Norm w (β - z) := by
    have h := orderedL1Norm_sub_le hw_anti hw_nn βHat (β - z)
    rwa [show βHat - (β - z) = z + u by ext; simp [u]; ring] at h
  have hsparse := orderedL1Norm_sparse_sub_add_le hs hw_anti hw_nn hz u
  have hsplit_u : orderedL1Norm w u =
      (∑ j : Fin s, w (Fin.castLE hs j) * absDecSort u (Fin.castLE hs j)) +
        ∑ j : Fin p with s ≤ j.1, w j * absDecSort u j := by
    rw [orderedL1Norm_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin p ↦ j.1 < s)
        (fun j ↦ w j * absDecSort u j), filter_val_lt_eq_map_castLE hs, Finset.sum_map]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr (by ext; simp [not_lt]) fun _ _ ↦ rfl)
  rw [hsplit_u, mul_add, add_mul, one_mul, sub_mul, one_mul]
  linarith

/-- **Approximate-sparsity ordered-$\ell_1$ cone inequality with `PiLp` Hölder bound**: for
$s \le p$, $\tau \ge 0$, $1 < q \le \infty$, and antitone nonnegative weights $w$,
$\tau \|u\|_w + \|\beta\|_w - \|\hat{\beta}\|_w \le (1 + \tau) \|w_{[s]}\|_{q'} \|u\|_q -
(1 - \tau) \sum_{j \ge s} w_j u^\sharp_j + 2 \sigma_{s, w}(\beta)$. -/
theorem orderedL1Norm_sub_cone_le_toLp {p s : ℕ} (hs : s ≤ p) {τ : ℝ} (hτ : 0 ≤ τ)
    {q : ℝ≥0∞} (hq : 1 < q) {w : Fin p → ℝ} (hw_anti : Antitone w) (hw_nn : ∀ j, 0 ≤ w j)
    (β βHat : Fin p → ℝ) :
    τ * orderedL1Norm w (βHat - β) + orderedL1Norm w β - orderedL1Norm w βHat ≤
      (1 + τ) * ‖WithLp.toLp q.conjExponent (fun j : Fin s ↦ w (Fin.castLE hs j))‖ *
          ‖WithLp.toLp q (βHat - β)‖ -
        (1 - τ) * (∑ j : Fin p with s ≤ j.1, w j * absDecSort (βHat - β) j) +
        2 * bestSparseOrderedL1Error w s β := by
  have hcone := orderedL1Norm_sub_cone_le hs τ hw_anti hw_nn β βHat
  have hmul : (1 + τ) *
      (∑ j : Fin s, w (Fin.castLE hs j) * absDecSort (βHat - β) (Fin.castLE hs j)) ≤
      (1 + τ) * ‖WithLp.toLp q.conjExponent (fun j : Fin s ↦ w (Fin.castLE hs j))‖ *
        ‖WithLp.toLp q (βHat - β)‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_mul_absDecSort_take_le_norm_toLp hs hq w (βHat - β) hw_nn)
      (by linarith)
  linarith

/-- **Approximate-sparsity ordered-$\ell_1$ cone inequality with $s^{1/2 - 1/q}$ $\ell_2$-weight
bound**: for $1 \le s \le p$, $\tau \in [0, 1]$, and $2 \le q \le \infty$. -/
theorem orderedL1Norm_sub_cone_le_rpow_l2 {p s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {q : ℝ≥0∞} (hq : 2 ≤ q) {w : Fin p → ℝ}
    (hw_anti : Antitone w) (hw_nn : ∀ j, 0 ≤ w j) (β βHat : Fin p → ℝ) :
    τ * orderedL1Norm w (βHat - β) + orderedL1Norm w β - orderedL1Norm w βHat ≤
      (1 + τ) * (s : ℝ) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal) *
          Real.sqrt (∑ j : Fin s, (w (Fin.castLE hs j)) ^ 2) * ‖WithLp.toLp q (βHat - β)‖ +
        2 * bestSparseOrderedL1Error w s β := by
  have hq1 : 1 < q := (by norm_num : (1 : ℝ≥0∞) < 2).trans_le hq
  have : Fact (1 ≤ q) := ⟨hq1.le⟩
  have hcone := orderedL1Norm_sub_cone_le_toLp hs hτ.1 hq1 hw_anti hw_nn β βHat
  have htail_nn : 0 ≤ (1 - τ) * (∑ j : Fin p with s ≤ j.1, w j * absDecSort (βHat - β) j) :=
    mul_nonneg (sub_nonneg.mpr hτ.2)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nn j) (absDecSort_nonneg (βHat - β) j))
  have hmul : (1 + τ) * ‖WithLp.toLp q.conjExponent (fun j : Fin s ↦ w (Fin.castLE hs j))‖ *
      ‖WithLp.toLp q (βHat - β)‖ ≤
      (1 + τ) * (s : ℝ) ^ ((1 / 2 : ℝ) - (q⁻¹).toReal) *
        Real.sqrt (∑ j : Fin s, (w (Fin.castLE hs j)) ^ 2) * ‖WithLp.toLp q (βHat - β)‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_toLp_conjExponent_take_le_rpow_l2 hs1 hs hq w)
      (by linarith [hτ.1])
  linarith

/-- **Slope least-squares objective**
$\mathcal{S}_{X, y, w}(\beta) = \frac{1}{n}\|y - X\beta\|_2^2 + 2\|\beta\|_w$. -/
noncomputable def slopeObjective {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (w : Fin p → ℝ) (β : Fin p → ℝ) : ℝ :=
  (1 / (n : ℝ)) * vecL2NormSq (y - X *ᵥ β) + 2 * orderedL1Norm w β

/-- Definitional unfolding of `Matrix.slopeObjective`. -/
lemma slopeObjective_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (w : Fin p → ℝ) (β : Fin p → ℝ) :
    slopeObjective X y w β =
      (1 / (n : ℝ)) * vecL2NormSq (y - X *ᵥ β) + 2 * orderedL1Norm w β := rfl

@[simp, grind =] lemma slopeObjective_zero_right {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (w : Fin p → ℝ) :
    slopeObjective X y w 0 = (1 / (n : ℝ)) * vecL2NormSq y := by simp [slopeObjective_def]

@[simp, grind =] lemma slopeObjective_zero_weights {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : Fin p → ℝ) :
    slopeObjective X y 0 β = (1 / (n : ℝ)) * vecL2NormSq (y - X *ᵥ β) := by
  simp [slopeObjective_def]

/-- `Matrix.slopeObjective` is nonnegative whenever $w \ge 0$. -/
lemma slopeObjective_nonneg {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {w : Fin p → ℝ} (hw : ∀ j, 0 ≤ w j) (β : Fin p → ℝ) :
    0 ≤ slopeObjective X y w β :=
  add_nonneg (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n)) (vecL2NormSq_nonneg _))
    (mul_nonneg zero_le_two (orderedL1Norm_nonneg hw β))

/-- For $n > 0$ and constant weights $w \equiv \lambda$, `Matrix.slopeObjective` equals twice
`Matrix.lassoObjective`. -/
@[simp] lemma slopeObjective_const {n p : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) (β : Fin p → ℝ) :
    slopeObjective X y (fun _ ↦ lam) β = 2 * lassoObjective X y lam β := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [slopeObjective_def, lassoObjective_def, orderedL1Norm_const, vecL2NormSq_def,
    Fintype.card_fin]
  change 1 / (n : ℝ) * ∑ i : Fin n, (y i - (X *ᵥ β) i) ^ 2 + 2 * (lam * vecL1Norm β) = _
  field_simp [hn0]

/-- Global optimality predicate characterizing **Slope minimizers** over $\mathbb{R}^p$. -/
def IsSlopeMinimizer {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (w : Fin p → ℝ)
    (βHat : Fin p → ℝ) : Prop :=
  ∀ β : Fin p → ℝ, slopeObjective X y w βHat ≤ slopeObjective X y w β

/-- Definitional unfolding of `Matrix.IsSlopeMinimizer`. -/
lemma isSlopeMinimizer_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (w : Fin p → ℝ) (βHat : Fin p → ℝ) :
    IsSlopeMinimizer X y w βHat =
      (∀ β : Fin p → ℝ, slopeObjective X y w βHat ≤ slopeObjective X y w β) := rfl

@[simp, grind =] lemma isSlopeMinimizer_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {y : Fin n → ℝ} {w : Fin p → ℝ} {βHat : Fin p → ℝ} :
    IsSlopeMinimizer X y w βHat ↔
      ∀ β : Fin p → ℝ, slopeObjective X y w βHat ≤ slopeObjective X y w β := Iff.rfl

/-- Applying global optimality of a Slope minimizer to an arbitrary competitor $\beta$. -/
lemma IsSlopeMinimizer.le {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {w : Fin p → ℝ} {βHat : Fin p → ℝ} (h : IsSlopeMinimizer X y w βHat) (β : Fin p → ℝ) :
    slopeObjective X y w βHat ≤ slopeObjective X y w β := h β

/-- **Slope basic inequality**: for $y = X\beta + \varepsilon$ and any Slope minimizer
$\hat{\beta}$, $\frac{1}{n}\|X(\hat{\beta} - \beta)\|_2^2 \le
\frac{2}{n}\varepsilon \cdot X(\hat{\beta} - \beta) + 2(\|\beta\|_w - \|\hat{\beta}\|_w)$. -/
theorem IsSlopeMinimizer.basic_inequality {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {β βHat : Fin p → ℝ} {ε : Fin n → ℝ} {w : Fin p → ℝ}
    (hMin : IsSlopeMinimizer X (X *ᵥ β + ε) w βHat) :
    (1 / (n : ℝ)) * vecL2NormSq (X *ᵥ (βHat - β)) ≤
      (2 / (n : ℝ)) * dotProduct ε (X *ᵥ (βHat - β)) +
        2 * (orderedL1Norm w β - orderedL1Norm w βHat) := by
  have hopt := hMin.le β
  rw [slopeObjective_def, slopeObjective_def, add_sub_cancel_left,
    show (X *ᵥ β + ε) - X *ᵥ βHat = ε - X *ᵥ (βHat - β) by ext; simp [mulVec_sub]; ring,
    vecL2NormSq_sub] at hopt
  have hscale : (1 / (n : ℝ)) *
      (vecL2NormSq ε - 2 * dotProduct ε (X *ᵥ (βHat - β)) + vecL2NormSq (X *ᵥ (βHat - β))) =
      (1 / (n : ℝ)) * vecL2NormSq ε - (2 / (n : ℝ)) * dotProduct ε (X *ᵥ (βHat - β)) +
        (1 / (n : ℝ)) * vecL2NormSq (X *ᵥ (βHat - β)) := by ring
  linarith

/-- For $n > 0$ and constant weights $w \equiv \lambda$, Slope minimizers coincide with Lasso
minimizers (`Matrix.IsLassoMinimizer`). -/
theorem isSlopeMinimizer_const_iff_isLassoMinimizer {n p : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ) (βHat : Fin p → ℝ) :
    IsSlopeMinimizer X y (fun _ ↦ lam) βHat ↔ IsLassoMinimizer X y lam βHat := by
  rw [isSlopeMinimizer_iff, isLassoMinimizer_iff]
  exact forall_congr' fun β ↦ by
    rw [slopeObjective_const hn, slopeObjective_const hn]
    exact mul_le_mul_iff_right₀ zero_lt_two

private lemma continuous_orderedL1Norm {p : ℕ} {w : Fin p → ℝ} (hw_anti : Antitone w)
    (hw_nn : ∀ j, 0 ≤ w j) : Continuous (orderedL1Norm w) := by
  let K : ℝ≥0 := ⟨∑ j : Fin p, w j, Finset.sum_nonneg fun j _ ↦ hw_nn j⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun u v ↦ ?_).continuous
  rw [Real.dist_eq]
  change |orderedL1Norm w u - orderedL1Norm w v| ≤ (∑ j : Fin p, w j) * dist u v
  refine (abs_orderedL1Norm_sub_le hw_anti hw_nn u v).trans ?_
  obtain ⟨σ, hσ⟩ := exists_perm_absDecSort (u - v)
  rw [orderedL1Norm_def, hσ, Finset.sum_mul, dist_eq_norm]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) (σ j)) (hw_nn j)

/-- **Existence of a global Slope minimizer** for antitone strictly positive weights $w > 0$. -/
theorem exists_isSlopeMinimizer {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {w : Fin p → ℝ} (hw_anti : Antitone w) (hw_pos : ∀ j, 0 < w j) :
    ∃ βHat : Fin p → ℝ, IsSlopeMinimizer X y w βHat := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ⟨0, fun β ↦ by rw [Subsingleton.elim β 0]⟩
  · have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ (hw_pos j).le
    set wmin : ℝ := w ⟨p - 1, by omega⟩
    have hwmin_pos : 0 < wmin := hw_pos ⟨p - 1, by omega⟩
    have hwmin_le : ∀ j : Fin p, wmin ≤ w j := fun j ↦
      hw_anti (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
    set R : ℝ := slopeObjective X y w 0 / (2 * wmin)
    have hR_nn : 0 ≤ R :=
      div_nonneg (slopeObjective_nonneg X y hw_nn 0) (mul_nonneg zero_le_two hwmin_pos.le)
    let K : Set (Fin p → ℝ) := Metric.closedBall 0 R
    have h0K : (0 : Fin p → ℝ) ∈ K := by simp [K, hR_nn]
    have hcont : Continuous (slopeObjective X y w) := by
      have hcont_ls :
          Continuous (fun β : Fin p → ℝ ↦ (1 / (n : ℝ)) * vecL2NormSq (y - X *ᵥ β)) := by
        simp only [vecL2NormSq_def, Pi.sub_apply, mulVec, dotProduct]
        fun_prop
      exact hcont_ls.add (continuous_const.mul (continuous_orderedL1Norm hw_anti hw_nn))
    obtain ⟨βHat, _, hminK⟩ :=
      (isCompact_closedBall (0 : Fin p → ℝ) R).exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
    refine ⟨βHat, fun β ↦ ?_⟩
    by_cases hβK : β ∈ K
    · exact hminK hβK
    · have hnorm_gt : R < ‖β‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hβK
      have hnorm_le_l1 : ‖β‖ ≤ vecL1Norm β :=
        (pi_norm_le_iff_of_nonneg (vecL1Norm_nonneg β)).mpr fun j ↦ by
          rw [vecL1Norm_def, Real.norm_eq_abs]
          exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (β i)) (Finset.mem_univ j)
      have hl1_le_ord : wmin * vecL1Norm β ≤ orderedL1Norm w β := by
        rw [← orderedL1Norm_const wmin β]; exact orderedL1Norm_mono_weights hwmin_le β
      have h1 : slopeObjective X y w 0 = 2 * wmin * R := by dsimp [R]; field_simp [hwmin_pos.ne']
      have h2 : 2 * wmin * R < 2 * orderedL1Norm w β := by
        linarith [mul_lt_mul_of_pos_left hnorm_gt hwmin_pos,
          mul_le_mul_of_nonneg_left hnorm_le_l1 hwmin_pos.le]
      have hls_nn : 0 ≤ (1 / (n : ℝ)) * vecL2NormSq (y - X *ᵥ β) :=
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n)) (vecL2NormSq_nonneg _)
      exact (hminK h0K).trans (by rw [h1, slopeObjective_def X y w β]; linarith)

/-- Concrete `Fin 3` benchmark for `Matrix.orderedL1Norm`:
$\|(1, -4, 2)\|_{(3, 2, 1)} = 3 \cdot 4 + 2 \cdot 2 + 1 \cdot 1 = 17$. -/
theorem orderedL1Norm_fin3_benchmark :
    orderedL1Norm ![3, 2, 1] ![1, -4, 2] = 17 := by
  let u : Fin 3 → ℝ := ![1, -4, 2]
  let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  have hcomp : (fun j : Fin 3 ↦ |(u ∘ σ) j|) = ![4, 2, 1] := by
    ext j; fin_cases j <;> simp [u, σ, Equiv.swap_apply_def]
  have hsort : absDecSort u = ![4, 2, 1] := by
    rw [← absDecSort_comp_perm u σ, ← absDecSort_abs (u ∘ σ), hcomp]
    exact absDecSort_eq_self_of_antitone_of_nonneg
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num)
      (fun j ↦ by fin_cases j <;> simp)
  rw [orderedL1Norm_def, hsort, Fin.sum_univ_three]
  norm_num

/-- Concrete `Fin 3` benchmark for `Matrix.bestSparseOrderedL1Error`:
$\sigma_{2, (100, 2, 1)}(1, 1, 1) = 100$, demonstrating that the single remaining coordinate is
weighted by the leading weight $w_0 = 100$ rather than the tail weight $w_2 = 1$. -/
theorem bestSparseOrderedL1Error_fin3_benchmark :
    bestSparseOrderedL1Error ![100, 2, 1] 2 ![1, 1, 1] = 100 := by
  have hw_nn : ∀ j : Fin 3, 0 ≤ (![100, 2, 1] : Fin 3 → ℝ) j := fun j ↦ by
    fin_cases j <;> simp
  rw [bestSparseOrderedL1Error_eq_sum_tail (by omega : 2 ≤ 3) hw_nn]
  have hsort : absDecSort (![1, 1, 1] : Fin 3 → ℝ) = ![1, 1, 1] :=
    absDecSort_eq_self_of_antitone_of_nonneg
      (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp)
      (fun j ↦ by fin_cases j <;> simp)
  rw [hsort, Fin.sum_univ_one]
  norm_num

/-- Sharpness witness on `Fin 2`: when `Antitone w` is omitted, nonnegative weights $w = (0, 1)$
violate the triangle inequality for `Matrix.orderedL1Norm`. -/
theorem exists_not_subadditive_orderedL1Norm_of_not_antitone :
    ∃ w u v : Fin 2 → ℝ, (∀ j, 0 ≤ w j) ∧
      orderedL1Norm w u + orderedL1Norm w v < orderedL1Norm w (u + v) := by
  refine ⟨![0, 1], ![1, 0], ![0, 1], fun j ↦ by fin_cases j <;> simp, ?_⟩
  have hu : absDecSort (![1, 0] : Fin 2 → ℝ) = ![1, 0] :=
    absDecSort_eq_self_of_antitone_of_nonneg
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun j ↦ by fin_cases j <;> simp)
  have hv : absDecSort (![0, 1] : Fin 2 → ℝ) = ![1, 0] := by
    rw [← absDecSort_comp_perm (![0, 1] : Fin 2 → ℝ) (Equiv.swap 0 1),
      show ((![0, 1] : Fin 2 → ℝ) ∘ Equiv.swap 0 1) = ![1, 0] by ext j; fin_cases j <;> simp, hu]
  have huv : (![1, 0] : Fin 2 → ℝ) + ![0, 1] = ![1, 1] := by ext j; fin_cases j <;> simp
  have h11 : absDecSort (![1, 1] : Fin 2 → ℝ) = ![1, 1] :=
    absDecSort_eq_self_of_antitone_of_nonneg
      (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp)
      (fun j ↦ by fin_cases j <;> simp)
  rw [huv, orderedL1Norm_def, orderedL1Norm_def, orderedL1Norm_def, hu, hv, h11, Fin.sum_univ_two]
  norm_num

end ConeInequalityAndSlopeProgram

end Matrix

module

public import PaperLib.Analysis.Matrix.FactorizationNorm
public import PaperLib.Probability.Decision.OnlineRegret.WeightedLittlestone

/-!
# Matrix Factorization Norm Bounds via Littlestone Dimensions and Hilbert Averaging

This module establishes combinatorial lower bounds on the matrix factorization ($\gamma_2$) norm
from binary and $\alpha$-weighted Littlestone dimensions via perceptron-style path selection,
together with the Hilbert-space variance identity and averaging norm-reduction lemma used in
iterative Schur-multiplier decompositions, and nontrivial equality and separation witnesses.

## Main declarations

- `Matrix.sqrt_le_gammaTwoNorm_of_hasLittlestoneDimGe`,
  `Matrix.le_gammaTwoNorm_sq_of_hasLittlestoneDimGe`: binary Littlestone lower bound
  $\sqrt{d} \le \gamma_2(A)$ and $d \le \gamma_2(A)^2$ for $\{-1, 1\}$-valued matrices.
- `Matrix.alpha_mul_sqrt_div_le_gammaTwoNorm_of_hasWeightedLittlestoneDimGe`,
  `Matrix.alpha_mul_sqrt_matrixWeightedLittlestoneDim_div_le_gammaTwoNorm`,
  `Matrix.le_four_mul_gammaTwoNorm_add_one_pow_four_div_sq`,
  `Matrix.matrixWeightedLittlestoneDim_le_four_mul_gammaTwoNorm_add_one_pow_four_div_sq`:
  $\alpha$-weighted Littlestone lower bound $\alpha \sqrt{d} / (2(M + 1)) - 1 \le \gamma_2(A)$
  and quartic upper bound $d \le 4(\gamma_2(A) + 1)^4 / \alpha^2$.
- `Matrix.sum_sq_sub_avg_eq`, `Matrix.two_mul_sq_mul_card_filter_norm_sub_avg_le`,
  `Matrix.sq_mul_card_div_le_card_filter_norm_sub_avg`: Hilbert-space variance identity and
  averaging norm reduction $c^2 |\iota| \le 2 \gamma^2 |S|$.
- `Matrix.exists_nontrivial_gammaTwoNorm_eq_sqrt_littlestoneDim`,
  `Matrix.hadamardTwoMatrix_littlestone_witness`,
  `Matrix.gammaTwoNorm_const_one_littlestone_eq_zero`,
  `Matrix.exists_nontrivial_averaging_norm_reduction_witness`: nontrivial equality, separation,
  and zero-dimension witnesses.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Matrix

noncomputable section

/-! ### 1. Binary Littlestone Lower Bound on $\gamma_2$ -/

section BinaryLittlestone

private lemma exists_path_norm_sum_sq_le {X E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : X → E} (hu : ∀ x, ‖u x‖ ≤ 1) :
    ∀ {d : ℕ} (T : ProbabilityTheory.MistakeTree X d) (s : E),
      ∃ b : Fin d → Bool,
        ‖s + ∑ i : Fin d, (if b i then (1 : ℝ) else -1) • u (T.queryAt b i)‖ ^ 2 ≤
          ‖s‖ ^ 2 + d := by
  intro d T
  induction T with
  | leaf =>
    intro s
    exact ⟨Fin.elim0, by simp⟩
  | node x left right ihL ihR =>
    intro s
    have hux : ‖u x‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hu x) 2
    by_cases hle : ⟪s, u x⟫_ℝ ≤ 0
    · have hs' : ‖s + u x‖ ^ 2 ≤ ‖s‖ ^ 2 + 1 := by
        rw [norm_add_sq_real]
        linarith
      obtain ⟨b', hb'⟩ := ihR (s + u x)
      refine ⟨Fin.cons true b', ?_⟩
      have hsum :
          s + ∑ i : Fin (_ + 1),
            (if (Fin.cons true b' : Fin (_ + 1) → Bool) i then (1 : ℝ) else -1) •
              u ((ProbabilityTheory.MistakeTree.node x left right).queryAt
                (Fin.cons true b') i) =
            (s + u x) + ∑ j : Fin _,
              (if b' j then (1 : ℝ) else -1) • u (right.queryAt b' j) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, ↓reduceIte, ProbabilityTheory.MistakeTree.queryAt_node_zero,
          one_smul, Fin.cons_succ, ProbabilityTheory.MistakeTree.queryAt_node_succ]
        abel
      rw [hsum]
      exact hb'.trans (by push_cast; linarith)
    · have hgt : 0 < ⟪s, u x⟫_ℝ := lt_of_not_ge hle
      have hs' : ‖s - u x‖ ^ 2 ≤ ‖s‖ ^ 2 + 1 := by
        rw [norm_sub_sq_real]
        linarith
      obtain ⟨b', hb'⟩ := ihL (s - u x)
      refine ⟨Fin.cons false b', ?_⟩
      have hsum :
          s + ∑ i : Fin (_ + 1),
            (if (Fin.cons false b' : Fin (_ + 1) → Bool) i then (1 : ℝ) else -1) •
              u ((ProbabilityTheory.MistakeTree.node x left right).queryAt
                (Fin.cons false b') i) =
            (s - u x) + ∑ j : Fin _,
              (if b' j then (1 : ℝ) else -1) • u (left.queryAt b' j) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte,
          ProbabilityTheory.MistakeTree.queryAt_node_zero, neg_smul, one_smul, Fin.cons_succ,
          ProbabilityTheory.MistakeTree.queryAt_node_succ]
        abel
      rw [hsum]
      exact hb'.trans (by push_cast; linarith)

/-- **Binary Littlestone lower bound on $\gamma_2$**: if every entry of `A : Matrix X Y ℝ` lies in
`{-1, 1}` and its column class `Set.range fun y x ↦ decide (A x y = 1)` shatters a mistake tree
of depth `d`, then `Real.sqrt d ≤ A.gammaTwoNorm`. -/
theorem sqrt_le_gammaTwoNorm_of_hasLittlestoneDimGe {X Y : Type*} [Fintype X] [Fintype Y]
    {A : Matrix X Y ℝ} (hA : ∀ x y, A x y = 1 ∨ A x y = -1) {d : ℕ}
    (hdim : ProbabilityTheory.HasLittlestoneDimGe (Set.range fun y x ↦ decide (A x y = 1)) d) :
    Real.sqrt d ≤ A.gammaTwoNorm := by
  by_cases hd : d = 0
  · subst hd
    simpa using gammaTwoNorm_nonneg A
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  rw [ProbabilityTheory.hasLittlestoneDimGe_def] at hdim
  obtain ⟨T, hT⟩ := hdim
  obtain ⟨t, u, v, huv, hu, hv⟩ := exists_gammaTwo_inner_factorization_one A
  obtain ⟨b, hb⟩ := exists_path_norm_sum_sq_le hu T 0
  have hb0 :
      ‖∑ i : Fin d, (if b i then (1 : ℝ) else -1) • u (T.queryAt b i)‖ ^ 2 ≤ d := by
    simpa using hb
  have hnorm_sum :
      ‖∑ i : Fin d, (if b i then (1 : ℝ) else -1) • u (T.queryAt b i)‖ ≤ Real.sqrt d :=
    Real.le_sqrt_of_sq_le hb0
  rw [ProbabilityTheory.MistakeTree.shatteredBy_iff_forall_path] at hT
  obtain ⟨h, ⟨y, rfl⟩, hpath⟩ := hT b
  have hprod (i : Fin d) :
      (if b i then (1 : ℝ) else -1) * A (T.queryAt b i) y = 1 := by
    have hi := hpath i
    rcases hA (T.queryAt b i) y with h1 | hm1
    · have hb_true : b i = true := by simpa [h1] using hi.symm
      simp [hb_true, h1]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      have hb_false : b i = false := by simpa [hm1, hne] using hi.symm
      simp [hb_false, hm1]
  have hinner_eq :
      (d : ℝ) =
        ⟪∑ i : Fin d, (if b i then (1 : ℝ) else -1) • u (T.queryAt b i), v y⟫_ℝ := by
    calc (d : ℝ)
        = ∑ _i : Fin d, (1 : ℝ) := by simp
      _ = ∑ i : Fin d, (if b i then (1 : ℝ) else -1) * A (T.queryAt b i) y :=
          Finset.sum_congr rfl fun i _ ↦ (hprod i).symm
      _ = ∑ i : Fin d, (if b i then (1 : ℝ) else -1) * ⟪u (T.queryAt b i), v y⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [huv]
      _ = ∑ i : Fin d, ⟪(if b i then (1 : ℝ) else -1) • u (T.queryAt b i), v y⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
      _ = ⟪∑ i : Fin d, (if b i then (1 : ℝ) else -1) • u (T.queryAt b i), v y⟫_ℝ :=
          (sum_inner _ _ _).symm
  have hmul_le : Real.sqrt d * Real.sqrt d ≤ Real.sqrt d * A.gammaTwoNorm := by
    calc Real.sqrt d * Real.sqrt d
        = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      _ = ⟪∑ i : Fin d, (if b i then (1 : ℝ) else -1) • u (T.queryAt b i), v y⟫_ℝ := hinner_eq
      _ ≤ ‖∑ i : Fin d, (if b i then (1 : ℝ) else -1) • u (T.queryAt b i)‖ * ‖v y‖ :=
          real_inner_le_norm _ _
      _ ≤ Real.sqrt d * A.gammaTwoNorm :=
          mul_le_mul hnorm_sum (hv y) (norm_nonneg _) (Real.sqrt_nonneg d)
  exact le_of_mul_le_mul_left hmul_le hsqrt_pos

/-- Squared form of the binary Littlestone lower bound on $\gamma_2$: under the hypotheses of
`Matrix.sqrt_le_gammaTwoNorm_of_hasLittlestoneDimGe`, `(d : ℝ) ≤ A.gammaTwoNorm ^ 2`. -/
theorem le_gammaTwoNorm_sq_of_hasLittlestoneDimGe {X Y : Type*} [Fintype X] [Fintype Y]
    {A : Matrix X Y ℝ} (hA : ∀ x y, A x y = 1 ∨ A x y = -1) {d : ℕ}
    (hdim : ProbabilityTheory.HasLittlestoneDimGe (Set.range fun y x ↦ decide (A x y = 1)) d) :
    (d : ℝ) ≤ A.gammaTwoNorm ^ 2 := by
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg d)
    (sqrt_le_gammaTwoNorm_of_hasLittlestoneDimGe hA hdim) 2
  rwa [Real.sq_sqrt (Nat.cast_nonneg d)] at hsq

end BinaryLittlestone

/-! ### 2. Weighted Littlestone Lower Bound on $\gamma_2$ -/

section WeightedLittlestone

private lemma exists_weighted_path_norm_sum_sq_le {X E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : X → ℝ → E} {M : ℝ}
    (hu : ∀ x w, |w| ≤ M → ‖u x w‖ ≤ M + 1) :
    ∀ {d : ℕ} (T : ProbabilityTheory.WeightedMistakeTree X d),
      (∀ b i, |T.weightAt b i| ≤ M) → ∀ (s : E),
      ∃ b : Fin d → Bool,
        ‖s + ∑ i : Fin d, (if b i then (-1 : ℝ) else 1) •
            u (T.queryAt b i) (T.weightAt b i)‖ ^ 2 ≤
          ‖s‖ ^ 2 + d * (M + 1) ^ 2 := by
  intro d T
  induction T with
  | leaf =>
    intro _ s
    exact ⟨Fin.elim0, by simp⟩
  | node x w left right ihL ihR =>
    intro hw s
    have hw0 : |w| ≤ M := by
      simpa using hw (fun _ ↦ false) 0
    have hL : ∀ b i, |left.weightAt b i| ≤ M := fun b i ↦ by
      simpa using hw (Fin.cons false b) i.succ
    have hR : ∀ b i, |right.weightAt b i| ≤ M := fun b i ↦ by
      simpa using hw (Fin.cons true b) i.succ
    have huw : ‖u x w‖ ^ 2 ≤ (M + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hu x w hw0) 2
    by_cases hle : ⟪s, u x w⟫_ℝ ≤ 0
    · have hs' : ‖s + u x w‖ ^ 2 ≤ ‖s‖ ^ 2 + (M + 1) ^ 2 := by
        rw [norm_add_sq_real]
        linarith
      obtain ⟨b', hb'⟩ := ihL hL (s + u x w)
      refine ⟨Fin.cons false b', ?_⟩
      have hsum :
          s + ∑ i : Fin (_ + 1),
            (if (Fin.cons false b' : Fin (_ + 1) → Bool) i then (-1 : ℝ) else 1) •
              u ((ProbabilityTheory.WeightedMistakeTree.node x w left right).queryAt
                  (Fin.cons false b') i)
                ((ProbabilityTheory.WeightedMistakeTree.node x w left right).weightAt
                  (Fin.cons false b') i) =
            (s + u x w) + ∑ j : Fin _,
              (if b' j then (-1 : ℝ) else 1) •
                u (left.queryAt b' j) (left.weightAt b' j) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte,
          ProbabilityTheory.WeightedMistakeTree.queryAt_node_zero,
          ProbabilityTheory.WeightedMistakeTree.weightAt_node_zero, one_smul, Fin.cons_succ,
          ProbabilityTheory.WeightedMistakeTree.queryAt_node_succ,
          ProbabilityTheory.WeightedMistakeTree.weightAt_node_succ]
        abel
      rw [hsum]
      exact hb'.trans (by push_cast; nlinarith)
    · have hgt : 0 < ⟪s, u x w⟫_ℝ := lt_of_not_ge hle
      have hs' : ‖s - u x w‖ ^ 2 ≤ ‖s‖ ^ 2 + (M + 1) ^ 2 := by
        rw [norm_sub_sq_real]
        linarith
      obtain ⟨b', hb'⟩ := ihR hR (s - u x w)
      refine ⟨Fin.cons true b', ?_⟩
      have hsum :
          s + ∑ i : Fin (_ + 1),
            (if (Fin.cons true b' : Fin (_ + 1) → Bool) i then (-1 : ℝ) else 1) •
              u ((ProbabilityTheory.WeightedMistakeTree.node x w left right).queryAt
                  (Fin.cons true b') i)
                ((ProbabilityTheory.WeightedMistakeTree.node x w left right).weightAt
                  (Fin.cons true b') i) =
            (s - u x w) + ∑ j : Fin _,
              (if b' j then (-1 : ℝ) else 1) •
                u (right.queryAt b' j) (right.weightAt b' j) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, ↓reduceIte,
          ProbabilityTheory.WeightedMistakeTree.queryAt_node_zero,
          ProbabilityTheory.WeightedMistakeTree.weightAt_node_zero, neg_smul, one_smul,
          Fin.cons_succ, ProbabilityTheory.WeightedMistakeTree.queryAt_node_succ,
          ProbabilityTheory.WeightedMistakeTree.weightAt_node_succ]
        abel
      rw [hsum]
      exact hb'.trans (by push_cast; nlinarith)

/-- **Weighted Littlestone lower bound on $\gamma_2$**: if `A : Matrix X Y ℝ` has all entries
bounded by `|A x y| ≤ M` (`0 ≤ M`) and its column class `Set.range fun y x ↦ A x y`
$\alpha$-shatters a weighted mistake tree of depth `d` at margin `0 < α`, then
`α * Real.sqrt d / (2 * (M + 1)) - 1 ≤ A.gammaTwoNorm`. -/
theorem alpha_mul_sqrt_div_le_gammaTwoNorm_of_hasWeightedLittlestoneDimGe
    {X Y : Type*} [Fintype X] [Fintype Y] {A : Matrix X Y ℝ} {α M : ℝ}
    (hα : 0 < α) (hM0 : 0 ≤ M) (hM : ∀ x y, |A x y| ≤ M) {d : ℕ}
    (hdim : ProbabilityTheory.HasWeightedLittlestoneDimGe (Set.range fun y x ↦ A x y) α d) :
    α * Real.sqrt d / (2 * (M + 1)) - 1 ≤ A.gammaTwoNorm := by
  have hden_pos : 0 < 2 * (M + 1) := by linarith
  by_cases hd : d = 0
  · subst hd
    have hγ := gammaTwoNorm_nonneg A
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_div, zero_sub]
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  rw [ProbabilityTheory.hasWeightedLittlestoneDimGe_def] at hdim
  obtain ⟨T, hT⟩ := hdim
  obtain ⟨t, u₀, v₀, huv, hu₀, hv₀⟩ := exists_gammaTwo_inner_factorization_one A
  let u : X → ℝ → EuclideanSpace ℝ (Fin t ⊕ Unit) := fun x w ↦
    WithLp.toLp 2 (Sum.elim (u₀ x).ofLp fun _ ↦ w)
  let v : Y → EuclideanSpace ℝ (Fin t ⊕ Unit) := fun y ↦
    WithLp.toLp 2 (Sum.elim (v₀ y).ofLp fun _ ↦ (-1 : ℝ))
  have hu_le : ∀ x w, |w| ≤ M → ‖u x w‖ ≤ M + 1 := by
    intro x w hw
    have hsq : ‖u x w‖ ^ 2 ≤ (M + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Finset.univ_unique (α := Unit),
        Finset.sum_singleton]
      have hu₀_sq : ∑ k : Fin t, ‖(u₀ x).ofLp k‖ ^ 2 ≤ 1 := by
        rw [← EuclideanSpace.norm_sq_eq]
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hu₀ x) 2
      have hw_sq : w ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs w]
        exact pow_le_pow_left₀ (abs_nonneg w) hw 2
      have hsimp :
          ∑ a : Fin t, ‖(u x w).ofLp (Sum.inl a)‖ ^ 2 +
            ‖(u x w).ofLp (Sum.inr ())‖ ^ 2 =
            ∑ k : Fin t, ‖(u₀ x).ofLp k‖ ^ 2 + w ^ 2 := by
        simp [u]
      rw [hsimp]
      nlinarith
    exact (abs_le_of_sq_le_sq' hsq (by linarith)).2
  have hv_le : ∀ y, ‖v y‖ ≤ A.gammaTwoNorm + 1 := by
    intro y
    have hsq : ‖v y‖ ^ 2 ≤ (A.gammaTwoNorm + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Finset.univ_unique (α := Unit),
        Finset.sum_singleton]
      have hv₀_sq : ∑ k : Fin t, ‖(v₀ y).ofLp k‖ ^ 2 ≤ A.gammaTwoNorm ^ 2 := by
        rw [← EuclideanSpace.norm_sq_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hv₀ y) 2
      have hsimp :
          ∑ a : Fin t, ‖(v y).ofLp (Sum.inl a)‖ ^ 2 +
            ‖(v y).ofLp (Sum.inr ())‖ ^ 2 =
            ∑ k : Fin t, ‖(v₀ y).ofLp k‖ ^ 2 + 1 := by
        simp [v]
      rw [hsimp]
      nlinarith [gammaTwoNorm_nonneg A]
    exact (abs_le_of_sq_le_sq' hsq (by linarith [gammaTwoNorm_nonneg A])).2
  have huv_sub : ∀ x w y, ⟪u x w, v y⟫_ℝ = A x y - w := by
    intro x w y
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Finset.univ_unique (α := Unit),
      Finset.sum_singleton]
    have hleft :
        ∑ a : Fin t, ⟪(u x w).ofLp (Sum.inl a), (v y).ofLp (Sum.inl a)⟫_ℝ = A x y := by
      rw [huv, PiLp.inner_apply]
      rfl
    have hright : ⟪(u x w).ofLp (Sum.inr ()), (v y).ofLp (Sum.inr ())⟫_ℝ = -w := by
      simp [u, v]
    rw [hleft, hright, sub_eq_add_neg]
  have hw_le : ∀ b i, |T.weightAt b i| ≤ M :=
    hT.abs_weight_le hα (fun _ ⟨y, hy⟩ x ↦ hy ▸ hM x y)
  obtain ⟨b, hb⟩ := exists_weighted_path_norm_sum_sq_le hu_le T hw_le 0
  have hb0 :
      ‖∑ i : Fin d, (if b i then (-1 : ℝ) else 1) •
          u (T.queryAt b i) (T.weightAt b i)‖ ^ 2 ≤ (d : ℝ) * (M + 1) ^ 2 := by
    simpa using hb
  have hnorm_sum :
      ‖∑ i : Fin d, (if b i then (-1 : ℝ) else 1) •
          u (T.queryAt b i) (T.weightAt b i)‖ ≤ Real.sqrt d * (M + 1) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc ‖∑ i : Fin d, (if b i then (-1 : ℝ) else 1) •
            u (T.queryAt b i) (T.weightAt b i)‖ ^ 2
        ≤ (d : ℝ) * (M + 1) ^ 2 := hb0
      _ = (Real.sqrt d * (M + 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hd_pos.le]
  rw [ProbabilityTheory.WeightedMistakeTree.alphaShatteredBy_iff_forall_path] at hT
  obtain ⟨f, ⟨y, rfl⟩, hpath⟩ := hT b
  have hmargin (i : Fin d) :
      α / 2 ≤ (if b i then (-1 : ℝ) else 1) * (A (T.queryAt b i) y - T.weightAt b i) := by
    have hi := hpath i
    cases hbi : b i <;> simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> linarith
  have hsum_ge :
      (d : ℝ) * (α / 2) ≤
        ⟪∑ i : Fin d, (if b i then (-1 : ℝ) else 1) •
            u (T.queryAt b i) (T.weightAt b i), v y⟫_ℝ := by
    calc (d : ℝ) * (α / 2)
        = ∑ _i : Fin d, α / 2 := by simp
      _ ≤ ∑ i : Fin d,
            (if b i then (-1 : ℝ) else 1) * (A (T.queryAt b i) y - T.weightAt b i) :=
          Finset.sum_le_sum fun i _ ↦ hmargin i
      _ = ∑ i : Fin d,
            (if b i then (-1 : ℝ) else 1) *
              ⟪u (T.queryAt b i) (T.weightAt b i), v y⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [huv_sub]
      _ = ∑ i : Fin d,
            ⟪(if b i then (-1 : ℝ) else 1) •
                u (T.queryAt b i) (T.weightAt b i), v y⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
      _ = ⟪∑ i : Fin d, (if b i then (-1 : ℝ) else 1) •
              u (T.queryAt b i) (T.weightAt b i), v y⟫_ℝ :=
          (sum_inner _ _ _).symm
  have hcs :
      Real.sqrt d * (α * Real.sqrt d / 2) ≤
        Real.sqrt d * ((M + 1) * (A.gammaTwoNorm + 1)) := by
    calc Real.sqrt d * (α * Real.sqrt d / 2)
        = (Real.sqrt d * Real.sqrt d) * (α / 2) := by ring
      _ = (d : ℝ) * (α / 2) := by rw [Real.mul_self_sqrt hd_pos.le]
      _ ≤ ⟪∑ i : Fin d, (if b i then (-1 : ℝ) else 1) •
              u (T.queryAt b i) (T.weightAt b i), v y⟫_ℝ := hsum_ge
      _ ≤ ‖∑ i : Fin d, (if b i then (-1 : ℝ) else 1) •
              u (T.queryAt b i) (T.weightAt b i)‖ * ‖v y‖ := real_inner_le_norm _ _
      _ ≤ (Real.sqrt d * (M + 1)) * (A.gammaTwoNorm + 1) :=
          mul_le_mul hnorm_sum (hv_le y) (norm_nonneg _) (by positivity)
      _ = Real.sqrt d * ((M + 1) * (A.gammaTwoNorm + 1)) := by ring
  have hstep : α * Real.sqrt d / 2 ≤ (M + 1) * (A.gammaTwoNorm + 1) :=
    le_of_mul_le_mul_left hcs hsqrt_pos
  have hdiv : α * Real.sqrt d / (2 * (M + 1)) ≤ A.gammaTwoNorm + 1 := by
    rw [div_le_iff₀ hden_pos]
    linarith
  linarith

/-- Corollary of `Matrix.alpha_mul_sqrt_div_le_gammaTwoNorm_of_hasWeightedLittlestoneDimGe`
for `ProbabilityTheory.matrixWeightedLittlestoneDim A α`. -/
theorem alpha_mul_sqrt_matrixWeightedLittlestoneDim_div_le_gammaTwoNorm
    {X Y : Type*} [Fintype X] [Fintype Y] (A : Matrix X Y ℝ) {α M : ℝ}
    (hα : 0 < α) (hM0 : 0 ≤ M) (hM : ∀ x y, |A x y| ≤ M) :
    α * Real.sqrt (ProbabilityTheory.matrixWeightedLittlestoneDim A α) / (2 * (M + 1)) - 1 ≤
      A.gammaTwoNorm := by
  by_cases hY : Nonempty Y
  · exact alpha_mul_sqrt_div_le_gammaTwoNorm_of_hasWeightedLittlestoneDimGe hα hM0 hM
      (ProbabilityTheory.hasWeightedLittlestoneDimGe_of_le_matrixWeightedLittlestoneDim A hα
        le_rfl)
  · rw [not_nonempty_iff] at hY
    have hdim0 : ProbabilityTheory.matrixWeightedLittlestoneDim A α = 0 := by
      rw [ProbabilityTheory.matrixWeightedLittlestoneDim_def,
        ProbabilityTheory.weightedLittlestoneDim_def]
      have hemp :
          { d : ℕ | ProbabilityTheory.HasWeightedLittlestoneDimGe
              (Set.range fun y x ↦ A x y) α d } = ∅ := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hd
        obtain ⟨_, y, _⟩ := hd.nonempty
        exact hY.false y
      rw [hemp, csSup_empty, Nat.bot_eq_zero]
    rw [hdim0]
    have hγ := gammaTwoNorm_nonneg A
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_div, zero_sub]
    linarith

/-- **Quartic $\gamma_2$ upper bound on weighted Littlestone depth**: if the column class of
`A : Matrix X Y ℝ` $\alpha$-shatters depth `d` at margin `0 < α`, then
`(d : ℝ) ≤ 4 * (A.gammaTwoNorm + 1) ^ 4 / α ^ 2`. -/
theorem le_four_mul_gammaTwoNorm_add_one_pow_four_div_sq
    {X Y : Type*} [Fintype X] [Fintype Y] {A : Matrix X Y ℝ} {α : ℝ} (hα : 0 < α) {d : ℕ}
    (hdim : ProbabilityTheory.HasWeightedLittlestoneDimGe (Set.range fun y x ↦ A x y) α d) :
    (d : ℝ) ≤ 4 * (A.gammaTwoNorm + 1) ^ 4 / α ^ 2 := by
  have hγ := gammaTwoNorm_nonneg A
  have hbound := alpha_mul_sqrt_div_le_gammaTwoNorm_of_hasWeightedLittlestoneDimGe hα hγ
    (fun x y ↦ by simpa [Real.norm_eq_abs] using norm_entry_le_gammaTwoNorm A x y) hdim
  have hden_pos : 0 < 2 * (A.gammaTwoNorm + 1) := by positivity
  have hmul : α * Real.sqrt d ≤ 2 * (A.gammaTwoNorm + 1) ^ 2 := by
    have hdiv : α * Real.sqrt d / (2 * (A.gammaTwoNorm + 1)) ≤ A.gammaTwoNorm + 1 := by linarith
    calc α * Real.sqrt d
        ≤ (A.gammaTwoNorm + 1) * (2 * (A.gammaTwoNorm + 1)) := (div_le_iff₀ hden_pos).mp hdiv
      _ = 2 * (A.gammaTwoNorm + 1) ^ 2 := by ring
  have hsq : α ^ 2 * (d : ℝ) ≤ 4 * (A.gammaTwoNorm + 1) ^ 4 := by
    have hpow := pow_le_pow_left₀ (by positivity) hmul 2
    calc α ^ 2 * (d : ℝ)
        = (α * Real.sqrt d) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      _ ≤ (2 * (A.gammaTwoNorm + 1) ^ 2) ^ 2 := hpow
      _ = 4 * (A.gammaTwoNorm + 1) ^ 4 := by ring
  exact (le_div_iff₀ (sq_pos_of_pos hα)).mpr (by linarith)

/-- **Quartic $\gamma_2$ upper bound on `ProbabilityTheory.matrixWeightedLittlestoneDim`**: for
any matrix `A : Matrix X Y ℝ` and `0 < α`,
`(ProbabilityTheory.matrixWeightedLittlestoneDim A α : ℝ) ≤
4 * (A.gammaTwoNorm + 1) ^ 4 / α ^ 2`. -/
theorem matrixWeightedLittlestoneDim_le_four_mul_gammaTwoNorm_add_one_pow_four_div_sq
    {X Y : Type*} [Fintype X] [Fintype Y] (A : Matrix X Y ℝ) {α : ℝ} (hα : 0 < α) :
    (ProbabilityTheory.matrixWeightedLittlestoneDim A α : ℝ) ≤
      4 * (A.gammaTwoNorm + 1) ^ 4 / α ^ 2 := by
  by_cases hY : Nonempty Y
  · exact le_four_mul_gammaTwoNorm_add_one_pow_four_div_sq hα
      (ProbabilityTheory.hasWeightedLittlestoneDimGe_of_le_matrixWeightedLittlestoneDim A hα
        le_rfl)
  · rw [not_nonempty_iff] at hY
    have hdim0 : ProbabilityTheory.matrixWeightedLittlestoneDim A α = 0 := by
      rw [ProbabilityTheory.matrixWeightedLittlestoneDim_def,
        ProbabilityTheory.weightedLittlestoneDim_def]
      have hemp :
          { d : ℕ | ProbabilityTheory.HasWeightedLittlestoneDimGe
              (Set.range fun y x ↦ A x y) α d } = ∅ := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hd
        obtain ⟨_, y, _⟩ := hd.nonempty
        exact hY.false y
      rw [hemp, csSup_empty, Nat.bot_eq_zero]
    rw [hdim0, Nat.cast_zero]
    have hγ := gammaTwoNorm_nonneg A
    positivity

end WeightedLittlestone

/-! ### 3. Hilbert-Space Averaging Norm Reduction -/

section HilbertAveraging

/-- **Hilbert-space variance identity**: for any finite family `v : ι → E` in a real inner product
space with empirical mean `vAvg = (Fintype.card ι : ℝ)⁻¹ • ∑ i, v i`,
`∑ i, ‖v i - vAvg‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 - (Fintype.card ι : ℝ) * ‖vAvg‖ ^ 2`. -/
theorem sum_sq_sub_avg_eq {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (v : ι → E) :
    ∑ i : ι, ‖v i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, v j‖ ^ 2 =
      ∑ i : ι, ‖v i‖ ^ 2 -
        (Fintype.card ι : ℝ) * ‖(Fintype.card ι : ℝ)⁻¹ • ∑ j, v j‖ ^ 2 := by
  by_cases hι : IsEmpty ι
  · simp
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero ι _ (not_isEmpty_iff.mp hι))
  let vAvg : E := (Fintype.card ι : ℝ)⁻¹ • ∑ j, v j
  have hsum_eq : ∑ i : ι, v i = (Fintype.card ι : ℝ) • vAvg := by
    simp [vAvg, smul_smul, mul_inv_cancel₀ hcard_ne]
  have hinner : ⟪∑ i : ι, v i, vAvg⟫_ℝ = (Fintype.card ι : ℝ) * ‖vAvg‖ ^ 2 := by
    rw [hsum_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
  calc ∑ i : ι, ‖v i - vAvg‖ ^ 2
      = ∑ i : ι, (‖v i‖ ^ 2 - 2 * ⟪v i, vAvg⟫_ℝ + ‖vAvg‖ ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ norm_sub_sq_real (v i) vAvg
    _ = ∑ i : ι, ‖v i‖ ^ 2 - 2 * ∑ i : ι, ⟪v i, vAvg⟫_ℝ + ∑ _i : ι, ‖vAvg‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ i : ι, ‖v i‖ ^ 2 - 2 * ⟪∑ i : ι, v i, vAvg⟫_ℝ +
          (Fintype.card ι : ℝ) * ‖vAvg‖ ^ 2 := by
        rw [← sum_inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ i : ι, ‖v i‖ ^ 2 - (Fintype.card ι : ℝ) * ‖vAvg‖ ^ 2 := by
        rw [hinner]
        ring

/-- **Hilbert-space averaging norm reduction (division-free)**: if `v : ι → E` satisfies
`‖v i‖ ≤ γ` for all `i : ι` and `c = ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, v i‖`, then the set `S` of
indices where `‖v i - vAvg‖ ^ 2 ≤ ‖v i‖ ^ 2 - c ^ 2 / 2` satisfies
`c ^ 2 * (Fintype.card ι : ℝ) ≤ 2 * γ ^ 2 * (S.card : ℝ)`. -/
theorem two_mul_sq_mul_card_filter_norm_sub_avg_le
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (v : ι → E) {γ : ℝ} (hγ : ∀ i, ‖v i‖ ≤ γ) :
    ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, v i‖ ^ 2 * (Fintype.card ι : ℝ) ≤
      2 * γ ^ 2 *
        ((Finset.univ.filter fun i ↦
          ‖v i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, v j‖ ^ 2 ≤
            ‖v i‖ ^ 2 - ‖(Fintype.card ι : ℝ)⁻¹ • ∑ j, v j‖ ^ 2 / 2).card : ℝ) := by
  classical
  let vAvg : E := (Fintype.card ι : ℝ)⁻¹ • ∑ j, v j
  let c : ℝ := ‖vAvg‖
  let S : Finset ι := Finset.univ.filter fun i ↦ ‖v i - vAvg‖ ^ 2 ≤ ‖v i‖ ^ 2 - c ^ 2 / 2
  have hvar : (Fintype.card ι : ℝ) * c ^ 2 = ∑ i : ι, (‖v i‖ ^ 2 - ‖v i - vAvg‖ ^ 2) := by
    rw [Finset.sum_sub_distrib, sum_sq_sub_avg_eq v]
    ring
  have hsplit :
      ∑ i : ι, (‖v i‖ ^ 2 - ‖v i - vAvg‖ ^ 2) =
        ∑ i ∈ S, (‖v i‖ ^ 2 - ‖v i - vAvg‖ ^ 2) +
          ∑ i ∈ Sᶜ, (‖v i‖ ^ 2 - ‖v i - vAvg‖ ^ 2) :=
    (Finset.sum_add_sum_compl S _).symm
  have hS : ∑ i ∈ S, (‖v i‖ ^ 2 - ‖v i - vAvg‖ ^ 2) ≤ (S.card : ℝ) * γ ^ 2 := by
    calc ∑ i ∈ S, (‖v i‖ ^ 2 - ‖v i - vAvg‖ ^ 2)
        ≤ ∑ _i ∈ S, γ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hsq : ‖v i‖ ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hγ i) 2
            linarith [sq_nonneg ‖v i - vAvg‖]
      _ = (S.card : ℝ) * γ ^ 2 := by simp
  have hSc :
      ∑ i ∈ Sᶜ, (‖v i‖ ^ 2 - ‖v i - vAvg‖ ^ 2) ≤ (Fintype.card ι : ℝ) * (c ^ 2 / 2) := by
    have hle_Sc : ∑ i ∈ Sᶜ, (‖v i‖ ^ 2 - ‖v i - vAvg‖ ^ 2) ≤ (Sᶜ.card : ℝ) * (c ^ 2 / 2) := by
      calc ∑ i ∈ Sᶜ, (‖v i‖ ^ 2 - ‖v i - vAvg‖ ^ 2)
          ≤ ∑ _i ∈ Sᶜ, (c ^ 2 / 2) := Finset.sum_le_sum fun i hi ↦ by
              have hnot : ¬ (‖v i - vAvg‖ ^ 2 ≤ ‖v i‖ ^ 2 - c ^ 2 / 2) := fun hmem ↦
                (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
              linarith
        _ = (Sᶜ.card : ℝ) * (c ^ 2 / 2) := by simp
    have hcard_le : (Sᶜ.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast (Finset.card_le_univ Sᶜ)
    exact hle_Sc.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
  have hcomb :
      (Fintype.card ι : ℝ) * c ^ 2 ≤ (S.card : ℝ) * γ ^ 2 + (Fintype.card ι : ℝ) * (c ^ 2 / 2) :=
    by linarith
  change c ^ 2 * (Fintype.card ι : ℝ) ≤ 2 * γ ^ 2 * (S.card : ℝ)
  linarith

/-- **Hilbert-space averaging norm reduction (division form)**: under `0 < γ` and `∀ i, ‖v i‖ ≤ γ`,
`‖vAvg‖ ^ 2 * (Fintype.card ι : ℝ) / (2 * γ ^ 2) ≤ (S.card : ℝ)`. -/
theorem sq_mul_card_div_le_card_filter_norm_sub_avg
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (v : ι → E) {γ : ℝ} (hγ_pos : 0 < γ) (hγ : ∀ i, ‖v i‖ ≤ γ) :
    ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, v i‖ ^ 2 * (Fintype.card ι : ℝ) / (2 * γ ^ 2) ≤
      ((Finset.univ.filter fun i ↦
        ‖v i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, v j‖ ^ 2 ≤
          ‖v i‖ ^ 2 - ‖(Fintype.card ι : ℝ)⁻¹ • ∑ j, v j‖ ^ 2 / 2).card : ℝ) := by
  have hden_pos : 0 < 2 * γ ^ 2 := by positivity
  rw [div_le_iff₀ hden_pos]
  exact (two_mul_sq_mul_card_filter_norm_sub_avg_le v hγ).trans_eq (by ring)

end HilbertAveraging

/-! ### 4. Nontrivial Equality, Separation, and Zero-Dimension Witnesses -/

section Witnesses

/-- **Nontrivial exact equality witness** for `Matrix.sqrt_le_gammaTwoNorm_of_hasLittlestoneDimGe`:
on `Bool × (Bool → Bool)`, the full Boolean evaluation sign matrix `A x y = ±1` shatters depth `2`
and attains `A.gammaTwoNorm = Real.sqrt 2`. -/
theorem exists_nontrivial_gammaTwoNorm_eq_sqrt_littlestoneDim :
    ∃ (X : Type) (_ : Fintype X) (_ : Nontrivial X)
      (Y : Type) (_ : Fintype Y) (_ : Nontrivial Y) (A : Matrix X Y ℝ),
      (∀ x y, A x y = 1 ∨ A x y = -1) ∧
        ProbabilityTheory.HasLittlestoneDimGe (Set.range fun y x ↦ decide (A x y = 1)) 2 ∧
        A.gammaTwoNorm = Real.sqrt 2 := by
  let A : Matrix Bool (Bool → Bool) ℝ := Matrix.of fun x y ↦ if y x then 1 else -1
  have hA : ∀ x y, A x y = 1 ∨ A x y = -1 := by
    intro x y
    dsimp [A]
    split_ifs <;> simp
  have hrange : (Set.range fun y x ↦ decide (A x y = 1)) = Set.univ := by
    ext f
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    refine ⟨f, funext fun x ↦ ?_⟩
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    cases hfx : f x <;> simp [A, hfx, hne]
  have hdim : ProbabilityTheory.HasLittlestoneDimGe (Set.range fun y x ↦ decide (A x y = 1)) 2 := by
    rw [hrange]
    let T₀ : ProbabilityTheory.MistakeTree Bool 2 :=
      .node false (.node true .leaf .leaf) (.node true .leaf .leaf)
    rw [ProbabilityTheory.hasLittlestoneDimGe_def]
    refine ⟨T₀, ?_⟩
    rw [ProbabilityTheory.MistakeTree.shatteredBy_iff_forall_path]
    intro b
    refine ⟨fun x ↦ if x = false then b 0 else b 1, trivial, fun i ↦ ?_⟩
    fin_cases i
    · simp [T₀]
    · have hq : T₀.queryAt b 1 = true := by
        change T₀.queryAt b (0 : Fin 1).succ = true
        rw [ProbabilityTheory.MistakeTree.queryAt_node_succ]
        cases b 0 <;> simp
      simp [hq]
  have hge : Real.sqrt 2 ≤ A.gammaTwoNorm :=
    sqrt_le_gammaTwoNorm_of_hasLittlestoneDimGe hA hdim
  have hle : A.gammaTwoNorm ≤ Real.sqrt 2 := by
    let u : Bool → EuclideanSpace ℝ (Fin 2) := fun x ↦
      PiLp.single 2 (if x then 1 else 0) (1 : ℝ)
    let v : (Bool → Bool) → EuclideanSpace ℝ (Fin 2) := fun y ↦
      WithLp.toLp 2 fun k ↦ if k = 0 then (if y false then (1 : ℝ) else -1)
        else (if y true then (1 : ℝ) else -1)
    have huv : ∀ x y, A x y = ⟪u x, v y⟫_ℝ := by
      intro x y
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      cases x <;> simp [A, u, v]
    have hu : ∀ x, ‖u x‖ ≤ 1 := by
      intro x
      simp [u, PiLp.norm_single]
    have hv : ∀ y, ‖v y‖ ≤ Real.sqrt 2 := by
      intro y
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      refine Real.sqrt_le_sqrt ?_
      cases y false <;> cases y true <;> norm_num [v]
    simpa using gammaTwoNorm_le_of_inner_eq zero_le_one (Real.sqrt_nonneg 2) huv hu hv
  exact ⟨Bool, inferInstance, inferInstance, Bool → Bool, inferInstance, inferInstance, A,
    hA, hdim, le_antisymm hle hge⟩

/-- **Nontrivial strict separation witness** on `hadamardTwoMatrix ℝ`: `hadamardTwoMatrix ℝ` has
entries in `{-1, 1}`, binary Littlestone depth `1`, `2`-weighted Littlestone dimension `1`, and
strictly exceeds `1`: `Real.sqrt 1 < (hadamardTwoMatrix ℝ).gammaTwoNorm = Real.sqrt 2`, while
satisfying the quartic upper bound. -/
theorem hadamardTwoMatrix_littlestone_witness :
    (∀ i j, hadamardTwoMatrix ℝ i j = 1 ∨ hadamardTwoMatrix ℝ i j = -1) ∧
      ProbabilityTheory.HasLittlestoneDimGe
        (Set.range fun j i ↦ decide (hadamardTwoMatrix ℝ i j = 1)) 1 ∧
      ProbabilityTheory.matrixWeightedLittlestoneDim (hadamardTwoMatrix ℝ) 2 = 1 ∧
      Real.sqrt 1 < (hadamardTwoMatrix ℝ).gammaTwoNorm ∧
      (hadamardTwoMatrix ℝ).gammaTwoNorm = Real.sqrt 2 ∧
      ((ProbabilityTheory.matrixWeightedLittlestoneDim (hadamardTwoMatrix ℝ) 2 : ℝ) ≤
        4 * ((hadamardTwoMatrix ℝ).gammaTwoNorm + 1) ^ 4 / (2 : ℝ) ^ 2) := by
  let H := hadamardTwoMatrix ℝ
  have hH : ∀ i j, H i j = 1 ∨ H i j = -1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hbin :
      ProbabilityTheory.HasLittlestoneDimGe (Set.range fun j i ↦ decide (H i j = 1)) 1 := by
    rw [ProbabilityTheory.hasLittlestoneDimGe_succ_iff]
    refine ⟨1, ?_, ?_⟩
    · rw [ProbabilityTheory.hasLittlestoneDimGe_zero_iff]
      refine ⟨fun i ↦ decide (H i 1 = 1), ⟨1, rfl⟩, ?_⟩
      have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [H, hne]
    · rw [ProbabilityTheory.hasLittlestoneDimGe_zero_iff]
      refine ⟨fun i ↦ decide (H i 0 = 1), ⟨0, rfl⟩, ?_⟩
      simp [H]
  have hbin_w :
      ProbabilityTheory.HasWeightedLittlestoneDimGe (Set.range fun j i ↦ H i j) 2 1 := by
    rw [ProbabilityTheory.hasWeightedLittlestoneDimGe_succ_iff]
    refine ⟨1, 0, ?_, ?_⟩
    · rw [ProbabilityTheory.hasWeightedLittlestoneDimGe_zero_iff]
      refine ⟨fun i ↦ H i 0, ⟨0, rfl⟩, ?_⟩
      norm_num [H]
    · rw [ProbabilityTheory.hasWeightedLittlestoneDimGe_zero_iff]
      refine ⟨fun i ↦ H i 1, ⟨1, rfl⟩, ?_⟩
      norm_num [H]
  have hwdim : ProbabilityTheory.matrixWeightedLittlestoneDim H 2 = 1 := by
    refine le_antisymm ?_ ?_
    · rw [ProbabilityTheory.matrixWeightedLittlestoneDim_def,
        ProbabilityTheory.weightedLittlestoneDim_le_iff
          (ProbabilityTheory.bddAbove_hasWeightedLittlestoneDimGe_matrix H (by norm_num))]
      rw [ProbabilityTheory.hasWeightedLittlestoneDimGe_def]
      rintro ⟨T2, hT2⟩
      have hcard := ProbabilityTheory.two_pow_le_card_of_alphaShatteredBy H hT2 (by norm_num)
      norm_num at hcard
    · rw [ProbabilityTheory.matrixWeightedLittlestoneDim_def]
      exact (ProbabilityTheory.le_weightedLittlestoneDim_iff (Set.range_nonempty _)
        (ProbabilityTheory.bddAbove_hasWeightedLittlestoneDimGe_matrix H (by norm_num))).mpr hbin_w
  have hγ := (gammaTwoNorm_hadamardTwoMatrix ℝ).2
  refine ⟨hH, hbin, hwdim, ?_, hγ.1,
    matrixWeightedLittlestoneDim_le_four_mul_gammaTwoNorm_add_one_pow_four_div_sq H (by norm_num)⟩
  simpa using hγ.2

/-- **Negative / zero-dimension witness** on arbitrary nontrivial finite carriers `X` and `Y`:
the all-ones matrix `J = Matrix.of (1 : X → Y → ℝ)` has `J.gammaTwoNorm = 1`, shatters no binary
mistake tree of depth `1`, and has `matrixWeightedLittlestoneDim J α = 0` for every `0 < α`. -/
theorem gammaTwoNorm_const_one_littlestone_eq_zero {X Y : Type*} [Fintype X] [Fintype Y]
    [Nontrivial X] [Nontrivial Y] :
    (Matrix.of (1 : X → Y → ℝ)).gammaTwoNorm = 1 ∧
      ¬ ProbabilityTheory.HasLittlestoneDimGe
          (Set.range fun y x ↦ decide ((Matrix.of (1 : X → Y → ℝ)) x y = 1)) 1 ∧
      ∀ α : ℝ, 0 < α →
        ¬ ProbabilityTheory.HasWeightedLittlestoneDimGe
            (Set.range fun y x ↦ (Matrix.of (1 : X → Y → ℝ)) x y) α 1 ∧
          ProbabilityTheory.matrixWeightedLittlestoneDim (Matrix.of (1 : X → Y → ℝ)) α = 0 := by
  let J : Matrix X Y ℝ := Matrix.of (1 : X → Y → ℝ)
  have hnot_bin :
      ¬ ProbabilityTheory.HasLittlestoneDimGe (Set.range fun y x ↦ decide (J x y = 1)) 1 := by
    rw [ProbabilityTheory.hasLittlestoneDimGe_succ_iff]
    rintro ⟨x, h0, _⟩
    rw [ProbabilityTheory.hasLittlestoneDimGe_zero_iff] at h0
    obtain ⟨_, ⟨y, rfl⟩, hyx⟩ := h0
    simp [J] at hyx
  refine ⟨gammaTwoNorm_of_const_one, hnot_bin, fun α hα ↦ ?_⟩
  have hnot_w :
      ¬ ProbabilityTheory.HasWeightedLittlestoneDimGe (Set.range fun y x ↦ J x y) α 1 := by
    rw [ProbabilityTheory.hasWeightedLittlestoneDimGe_succ_iff]
    rintro ⟨x, w, hL, hR⟩
    rw [ProbabilityTheory.hasWeightedLittlestoneDimGe_zero_iff] at hL hR
    obtain ⟨_, ⟨y₁, rfl⟩, hy₁⟩ := hL
    obtain ⟨_, ⟨y₂, rfl⟩, hy₂⟩ := hR
    simp only [J, Matrix.of_apply, Pi.one_apply] at hy₁ hy₂
    linarith
  have hdim0 : ProbabilityTheory.matrixWeightedLittlestoneDim J α = 0 := by
    have hle : ProbabilityTheory.matrixWeightedLittlestoneDim J α ≤ 0 := by
      rw [ProbabilityTheory.matrixWeightedLittlestoneDim_def,
        ProbabilityTheory.weightedLittlestoneDim_le_iff
          (ProbabilityTheory.bddAbove_hasWeightedLittlestoneDimGe_matrix J hα)]
      exact hnot_w
    exact Nat.eq_zero_of_le_zero hle
  exact ⟨hnot_w, hdim0⟩

/-- **Nontrivial averaging reduction witnesses** on `Fin 2 → ℝ`:
(i) `![(1 : ℝ), 0]` has empirical mean `1 / 2`, reduction set of cardinality `1`, and satisfies
the strict norm-reduction bound;
(ii) `![(1 : ℝ), -1]` has empirical mean `0` (`c = 0`), where both sides of the division-free
bound vanish. -/
theorem exists_nontrivial_averaging_norm_reduction_witness :
    (let v : Fin 2 → ℝ := ![1, 0]
    let vAvg := (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i, v i
    let S := Finset.univ.filter fun i ↦ ‖v i - vAvg‖ ^ 2 ≤ ‖v i‖ ^ 2 - ‖vAvg‖ ^ 2 / 2
    ‖vAvg‖ = 1 / 2 ∧ S.card = 1 ∧
      ‖vAvg‖ ^ 2 * (Fintype.card (Fin 2) : ℝ) / (2 * (1 : ℝ) ^ 2) ≤ (S.card : ℝ)) ∧
    (let w : Fin 2 → ℝ := ![1, -1]
    let wAvg := (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i, w i
    ‖wAvg‖ = 0 ∧
      ‖wAvg‖ ^ 2 * (Fintype.card (Fin 2) : ℝ) = 0) := by
  refine ⟨?_, ?_⟩
  · let v : Fin 2 → ℝ := ![1, 0]
    have hv : ∀ i, ‖v i‖ ≤ (1 : ℝ) := by
      intro i
      fin_cases i <;> norm_num [v]
    have hvAvg : (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i, v i = (1 / 2 : ℝ) := by
      rw [Fintype.card_fin, Fin.sum_univ_two]
      norm_num [v]
    have hcard :
        (Finset.univ.filter fun i ↦
          ‖v i - (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j, v j‖ ^ 2 ≤
            ‖v i‖ ^ 2 - ‖(Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j, v j‖ ^ 2 / 2).card = 1 := by
      rw [hvAvg]
      have hset :
          (Finset.univ.filter fun i : Fin 2 ↦
            ‖v i - (1 / 2 : ℝ)‖ ^ 2 ≤ ‖v i‖ ^ 2 - ‖(1 / 2 : ℝ)‖ ^ 2 / 2) = {0} := by
        ext i
        fin_cases i <;> norm_num [v]
      rw [hset, Finset.card_singleton]
    have hdiv := sq_mul_card_div_le_card_filter_norm_sub_avg v zero_lt_one hv
    refine ⟨by rw [hvAvg]; norm_num, hcard, hdiv⟩
  · let w : Fin 2 → ℝ := ![1, -1]
    have hwAvg : (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i, w i = 0 := by
      rw [Fintype.card_fin, Fin.sum_univ_two]
      norm_num [w]
    exact ⟨by rw [hwAvg, norm_zero], by rw [hwAvg, norm_zero]; norm_num⟩

end Witnesses

end

end Matrix

module

public import PaperLib.NumberTheory.Zsqrtd.ComplexRadix

/-!
# Restricted Digit Sets, Fundamental Tiles, and Gilbert's Allowable State Bounds

Theory of restricted digit sets $C_D$, the fundamental radix tile
$S = C_{\Lambda_b}$ in base $b = -n + i$ ($n \ge 1$), and Gilbert's finite allowable state sets
governing equivalent radix expansions:

1. **Restricted digit sets and tiles**: `Complex.oneSidedRadixEval`,
   `Complex.restrictedDigitSet`, `Complex.gaussianRadixTile`, compactness of every $C_D$
   (`Complex.isCompact_restrictedDigitSet`), and geometric diameter/norm bounds on $S$ and $S - S$.
2. **Gilbert's allowable states (Gilbert, 1982, Proposition 1)**:
   `GaussianInt.radixDiffStates` (at most $11$ states: $7$ for $n \neq 2$, $11$ for $n = 2$),
   necessary and sufficient characterization `Complex.radixEval_eq_iff_radixIntPart_sub_mem`,
   integer difference bound `GaussianInt.mem_radixDiffStates_of_eq_sub_gaussianRadixTile`, and
   tile-lattice intersection `GaussianInt.eq_zero_of_mem_gaussianRadixTile`
   ($\mathbb{Z}[i] \cap S = \{0\}$ for all $n \ge 2$).

## Main declarations

- `Complex.oneSidedRadixEval`, `Complex.restrictedDigitSet`, `Complex.gaussianRadixTile`,
  `Complex.norm_le_of_mem_gaussianRadixTile`, `Complex.norm_sub_le_of_mem_gaussianRadixTile`,
  `Complex.continuous_oneSidedRadixEval`, `Complex.isCompact_restrictedDigitSet`,
  `Complex.isCompact_gaussianRadixTile`.
- `GaussianInt.radixDiffStates`, `GaussianInt.card_radixDiffStates_le`,
  `GaussianInt.neg_mem_radixDiffStates`.
- `Complex.radixEval_eq_iff_radixIntPart_sub_mem`,
  `GaussianInt.mem_radixDiffStates_of_eq_sub_gaussianRadixTile`,
  `GaussianInt.eq_zero_of_mem_gaussianRadixTile`.
-/

public section

open Filter Topology

namespace Complex

open GaussianInt

/-- Evaluation of a one-sided base-$(-n+i)$ fractional digit sequence
$\sum_{k=0}^\infty d_k b_n^{-(k+1)} \in \mathbb{C}$. -/
noncomputable def oneSidedRadixEval (n : ℕ) (d : ℕ → ℕ) : ℂ :=
  ∑' k : ℕ, (d k : ℂ) * ((radixBase n : GaussianInt) : ℂ) ^ (-(k : ℤ) - 1)

/-- Definitional formula for `Complex.oneSidedRadixEval`. -/
theorem oneSidedRadixEval_def (n : ℕ) (d : ℕ → ℕ) :
    oneSidedRadixEval n d =
      ∑' k : ℕ, (d k : ℂ) * ((radixBase n : GaussianInt) : ℂ) ^ (-(k : ℤ) - 1) := by
  unfold oneSidedRadixEval
  rfl

/-- The base-$(-n+i)$ restricted digit set
$C_D = \{\sum_{k=0}^\infty d_k b_n^{-(k+1)} : d_k \in D\} \subseteq \mathbb{C}$. -/
def restrictedDigitSet (n : ℕ) (D : Finset ℕ) : Set ℂ :=
  {z | ∃ d : ℕ → ℕ, (∀ k : ℕ, d k ∈ D) ∧ z = oneSidedRadixEval n d}

/-- Definitional formula for `Complex.restrictedDigitSet`. -/
theorem restrictedDigitSet_def (n : ℕ) (D : Finset ℕ) :
    restrictedDigitSet n D =
      {z | ∃ d : ℕ → ℕ, (∀ k : ℕ, d k ∈ D) ∧ z = oneSidedRadixEval n d} := by
  unfold restrictedDigitSet
  rfl

/-- Membership characterization for `Complex.restrictedDigitSet`. -/
theorem mem_restrictedDigitSet {n : ℕ} {D : Finset ℕ} {z : ℂ} :
    z ∈ restrictedDigitSet n D ↔
      ∃ d : ℕ → ℕ, (∀ k : ℕ, d k ∈ D) ∧ z = oneSidedRadixEval n d :=
  restrictedDigitSet_def n D ▸ Iff.rfl

/-- The fundamental tile $S = C_{\Lambda_b} \subseteq \mathbb{C}$ for base $-n + i$. -/
def gaussianRadixTile (n : ℕ) : Set ℂ :=
  restrictedDigitSet n (radixDigitSet n)

/-- Definitional formula for `Complex.gaussianRadixTile`. -/
theorem gaussianRadixTile_def (n : ℕ) :
    gaussianRadixTile n = restrictedDigitSet n (radixDigitSet n) := by
  unfold gaussianRadixTile
  rfl

/-- Monotonicity of `Complex.restrictedDigitSet n` in the digit set $D$. -/
theorem restrictedDigitSet_mono {n : ℕ} {D₁ D₂ : Finset ℕ} (hD : D₁ ⊆ D₂) :
    restrictedDigitSet n D₁ ⊆ restrictedDigitSet n D₂ := by
  rintro z ⟨d, hd, rfl⟩
  exact ⟨d, fun k ↦ hD (hd k), rfl⟩

/-- Every restricted digit set with $D \subseteq \Lambda_b$ is contained in
`Complex.gaussianRadixTile n`. -/
theorem restrictedDigitSet_subset_gaussianRadixTile {n : ℕ} {D : Finset ℕ}
    (hD : D ⊆ radixDigitSet n) :
    restrictedDigitSet n D ⊆ gaussianRadixTile n := by
  rw [gaussianRadixTile_def]
  exact restrictedDigitSet_mono hD

/-- Norm bound $\|s\| \le \frac{n^2}{\|b_n\| - 1} = \|b_n\| + 1$ for every $s \in S$. -/
theorem norm_le_of_mem_gaussianRadixTile {n : ℕ} (hn : 1 ≤ n) {s : ℂ}
    (hs : s ∈ gaussianRadixTile n) :
    ‖s‖ ≤ ‖((radixBase n : GaussianInt) : ℂ)‖ + 1 := by
  rw [gaussianRadixTile_def, mem_restrictedDigitSet] at hs
  obtain ⟨d, hd, rfl⟩ := hs
  rw [← sq_div_norm_radixBase_sub_one hn, oneSidedRadixEval_def]
  exact norm_radixTailSum_le hn hd

/-- Difference norm bound $\|s_1 - s_2\| \le \|b_n\| + 1$ for any $s_1, s_2 \in S$. -/
theorem norm_sub_le_of_mem_gaussianRadixTile {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℂ}
    (hs₁ : s₁ ∈ gaussianRadixTile n) (hs₂ : s₂ ∈ gaussianRadixTile n) :
    ‖s₁ - s₂‖ ≤ ‖((radixBase n : GaussianInt) : ℂ)‖ + 1 := by
  rw [gaussianRadixTile_def, mem_restrictedDigitSet] at hs₁ hs₂
  obtain ⟨d₁, hd₁, rfl⟩ := hs₁
  obtain ⟨d₂, hd₂, rfl⟩ := hs₂
  rw [oneSidedRadixEval_def, oneSidedRadixEval_def]
  let β : ℝ := ‖((radixBase n : GaussianInt) : ℂ)‖
  let r : ℝ := β⁻¹
  have hb1 : 1 < β := one_lt_norm_radixBase hn
  have hr0 : 0 ≤ r := inv_nonneg.mpr (_root_.norm_nonneg _)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hb1
  have hr_sub : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have hβ0 : β ≠ 0 := by linarith
  have hsum₁ := summable_radixTailTerm hn hd₁
  have hsum₂ := summable_radixTailTerm hn hd₂
  rw [← hsum₁.tsum_sub hsum₂]
  have hgeom : ((n : ℝ) ^ 2 * r) * (1 - r)⁻¹ = β + 1 := by
    have hbr : β - 1 = β * (1 - r) := by
      dsimp only [r]; rw [mul_sub, mul_one, mul_inv_cancel₀ hβ0]
    have hr_eq : r * (1 - r)⁻¹ = (β - 1)⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      calc
        (β - 1) * (r * (1 - r)⁻¹) = (β * r) * ((1 - r) * (1 - r)⁻¹) := by rw [hbr]; ring
        _ = 1 * 1 := by dsimp only [r]; rw [mul_inv_cancel₀ hβ0, mul_inv_cancel₀ hr_sub]
        _ = 1 := mul_one 1
    rw [mul_assoc, hr_eq, ← div_eq_mul_inv, sq_div_norm_radixBase_sub_one hn]
  have hhas : HasSum (fun j : ℕ ↦ (n : ℝ) ^ 2 * r ^ (j + 1)) (β + 1) := by
    rw [← hgeom]
    exact ((hasSum_geometric_of_lt_one hr0 hr1).mul_left ((n : ℝ) ^ 2 * r)).congr_fun fun j ↦ by
      rw [pow_succ']
      ring
  refine tsum_of_norm_bounded hhas fun j ↦ ?_
  have h1_le : (d₁ j : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast mem_radixDigitSet.mp (hd₁ j)
  have h2_le : (d₂ j : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast mem_radixDigitSet.mp (hd₂ j)
  have hdiff_le : ‖((d₁ j : ℂ) - (d₂ j : ℂ))‖ ≤ (n : ℝ) ^ 2 := by
    have hsub_real : ((d₁ j : ℂ) - (d₂ j : ℂ)) = (((d₁ j : ℝ) - (d₂ j : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsub_real, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [show (0 : ℝ) ≤ d₁ j from Nat.cast_nonneg _,
      show (0 : ℝ) ≤ d₂ j from Nat.cast_nonneg _]
  rw [← sub_mul, norm_mul, norm_zpow,
    show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    ← inv_pow]
  exact mul_le_mul_of_nonneg_right hdiff_le (pow_nonneg hr0 _)

/-- Continuity of `fun d : ℕ → ↥D ↦ oneSidedRadixEval n (fun k ↦ (d k).1)` whenever
$D \subseteq \Lambda_b$ and $n \ge 1$. -/
theorem continuous_oneSidedRadixEval {n : ℕ} (hn : 1 ≤ n) {D : Finset ℕ}
    (hD : D ⊆ radixDigitSet n) :
    Continuous (fun d : ℕ → ↥(D : Set ℕ) ↦ oneSidedRadixEval n (fun k ↦ (d k).1)) := by
  rw [continuous_iff_continuousAt]
  intro d
  rw [Metric.continuousAt_iff']
  intro ε hε
  let b : ℂ := ((radixBase n : GaussianInt) : ℂ)
  have hb1 : 1 < ‖b‖ := one_lt_norm_radixBase hn
  have hb_ne : b ≠ 0 := toComplex_radixBase_ne_zero n
  let C : ℝ := ‖b‖ + 1
  have hC_pos : 0 < C := by positivity
  have hpow : Tendsto (fun K : ℕ ↦ ‖b‖ ^ (-(K : ℤ))) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (_root_.norm_nonneg _))
      (inv_lt_one_of_one_lt₀ hb1)
    exact h1.congr fun K ↦ by rw [zpow_neg, zpow_natCast, ← inv_pow]
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hpow.eventually (gt_mem_nhds (div_pos hε hC_pos)))
  have hK_lt : ‖b‖ ^ (-(K : ℤ)) * C < ε :=
    (lt_div_iff₀ hC_pos).mp (hK K le_rfl)
  let U : Set (ℕ → ↥(D : Set ℕ)) := (Finset.range K : Set ℕ).pi (fun k ↦ {d k})
  have hU_open : IsOpen U :=
    isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _
  filter_upwards [hU_open.mem_nhds fun _ _ ↦ rfl] with d' hd'
  have hagree : ∀ k < K, (d' k).1 = (d k).1 := fun k hk ↦
    congrArg Subtype.val (hd' k (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)))
  have hs₁ := summable_radixTailTerm hn (fun k ↦ hD (d' k).2)
  have hs₂ := summable_radixTailTerm hn (fun k ↦ hD (d k).2)
  rw [dist_eq_norm, oneSidedRadixEval_def, oneSidedRadixEval_def, ← hs₁.tsum_sub hs₂,
    ← (hs₁.sub hs₂).sum_add_tsum_nat_add K]
  have hhead : ∑ k ∈ Finset.range K,
      (((d' k).1 : ℂ) * b ^ (-(k : ℤ) - 1) - ((d k).1 : ℂ) * b ^ (-(k : ℤ) - 1)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [hagree k (Finset.mem_range.mp hk)]
  rw [hhead, zero_add]
  have htail_eq : (∑' k : ℕ, (((d' (k + K)).1 : ℂ) * b ^ (-((k + K : ℕ) : ℤ) - 1) -
      ((d (k + K)).1 : ℂ) * b ^ (-((k + K : ℕ) : ℤ) - 1))) =
      b ^ (-(K : ℤ)) * (oneSidedRadixEval n (fun k ↦ (d' (k + K)).1) -
        oneSidedRadixEval n (fun k ↦ (d (k + K)).1)) := by
    have ht1 := summable_radixTailTerm hn (fun k ↦ hD (d' (k + K)).2)
    have ht2 := summable_radixTailTerm hn (fun k ↦ hD (d (k + K)).2)
    rw [oneSidedRadixEval_def, oneSidedRadixEval_def, ← ht1.tsum_sub ht2, ← tsum_mul_left]
    refine congrArg tsum (funext fun k ↦ ?_)
    rw [show -((k + K : ℕ) : ℤ) - 1 = -(K : ℤ) + (-(k : ℤ) - 1) by push_cast; ring,
      zpow_add₀ hb_ne]
    ring
  rw [htail_eq, norm_mul, norm_zpow]
  have hdiff_le : ‖oneSidedRadixEval n (fun k ↦ (d' (k + K)).1) -
      oneSidedRadixEval n (fun k ↦ (d (k + K)).1)‖ ≤ C :=
    norm_sub_le_of_mem_gaussianRadixTile hn
      (gaussianRadixTile_def n ▸ mem_restrictedDigitSet.mpr ⟨_, fun k ↦ hD (d' (k + K)).2, rfl⟩)
      (gaussianRadixTile_def n ▸ mem_restrictedDigitSet.mpr ⟨_, fun k ↦ hD (d (k + K)).2, rfl⟩)
  exact (mul_le_mul_of_nonneg_left hdiff_le (zpow_nonneg (_root_.norm_nonneg _) _)).trans_lt hK_lt

/-- Every restricted digit set $C_D$ with $D \subseteq \Lambda_b$ and $n \ge 1$ is compact. -/
theorem isCompact_restrictedDigitSet {n : ℕ} (hn : 1 ≤ n) {D : Finset ℕ}
    (hD : D ⊆ radixDigitSet n) :
    IsCompact (restrictedDigitSet n D) := by
  have himg : restrictedDigitSet n D =
      Set.range (fun d : ℕ → ↥(D : Set ℕ) ↦ oneSidedRadixEval n (fun k ↦ (d k).1)) := by
    ext z
    simp only [mem_restrictedDigitSet, Set.mem_range]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨fun k ↦ ⟨d k, hd k⟩, rfl⟩
    · rintro ⟨d, rfl⟩
      exact ⟨fun k ↦ (d k).1, fun k ↦ (d k).2, rfl⟩
  rw [himg]
  exact isCompact_range (continuous_oneSidedRadixEval hn hD)

/-- Every restricted digit set $C_D$ with $D \subseteq \Lambda_b$ and $n \ge 1$ is closed. -/
theorem isClosed_restrictedDigitSet {n : ℕ} (hn : 1 ≤ n) {D : Finset ℕ}
    (hD : D ⊆ radixDigitSet n) :
    IsClosed (restrictedDigitSet n D) :=
  (isCompact_restrictedDigitSet hn hD).isClosed

/-- Every restricted digit set $C_D$ with $D \subseteq \Lambda_b$ and $n \ge 1$ is bounded. -/
theorem isBounded_restrictedDigitSet {n : ℕ} (hn : 1 ≤ n) {D : Finset ℕ}
    (hD : D ⊆ radixDigitSet n) :
    Bornology.IsBounded (restrictedDigitSet n D) :=
  (isCompact_restrictedDigitSet hn hD).isBounded

/-- The fundamental tile `Complex.gaussianRadixTile n` is compact for $n \ge 1$. -/
theorem isCompact_gaussianRadixTile {n : ℕ} (hn : 1 ≤ n) :
    IsCompact (gaussianRadixTile n) := by
  rw [gaussianRadixTile_def]
  exact isCompact_restrictedDigitSet hn Finset.Subset.rfl

end Complex

namespace GaussianInt

open Complex

/-- Gilbert's finite allowable state-difference set for base $b = -n + i$:
$\{0, \pm 1, \pm(2+i), \pm(1+i), \pm i, \pm(2+2i)\}$ when $n = 2$, and
$\{0, \pm 1, \pm(n+i), \pm(n-1+i)\}$ when $n \neq 2$. -/
def radixDiffStates (n : ℕ) : Finset GaussianInt :=
  if n = 2 then
    {0, 1, -1, ⟨2, 1⟩, -⟨2, 1⟩, ⟨1, 1⟩, -⟨1, 1⟩, ⟨0, 1⟩, -⟨0, 1⟩, ⟨2, 2⟩, -⟨2, 2⟩}
  else
    {0, 1, -1, ⟨(n : ℤ), 1⟩, -⟨(n : ℤ), 1⟩, ⟨(n : ℤ) - 1, 1⟩, -⟨(n : ℤ) - 1, 1⟩}

/-- Definitional formula for `GaussianInt.radixDiffStates`. -/
theorem radixDiffStates_def (n : ℕ) :
    radixDiffStates n =
      if n = 2 then
        {0, 1, -1, ⟨2, 1⟩, -⟨2, 1⟩, ⟨1, 1⟩, -⟨1, 1⟩, ⟨0, 1⟩, -⟨0, 1⟩, ⟨2, 2⟩, -⟨2, 2⟩}
      else
        {0, 1, -1, ⟨(n : ℤ), 1⟩, -⟨(n : ℤ), 1⟩, ⟨(n : ℤ) - 1, 1⟩, -⟨(n : ℤ) - 1, 1⟩} := by
  unfold radixDiffStates
  rfl

/-- Cardinality of `GaussianInt.radixDiffStates n` is always at most $11$. -/
theorem card_radixDiffStates_le (n : ℕ) : (radixDiffStates n).card ≤ 11 := by
  rw [radixDiffStates_def]
  split_ifs with h
  · decide
  · exact (Finset.card_insert_le _ _).trans (by
      calc
        ({1, -1, ⟨(n : ℤ), 1⟩, -⟨(n : ℤ), 1⟩, ⟨(n : ℤ) - 1, 1⟩,
            -⟨(n : ℤ) - 1, 1⟩} : Finset GaussianInt).card + 1
          ≤ 6 + 1 := Nat.add_le_add_right
            (Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right
              (Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right
                (Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right
                  (Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right
                    (Finset.card_insert_le _ _ |>.trans (by simp)) 1)) 1)) 1)) 1)) 1
        _ ≤ 11 := by omega)

/-- Membership in `GaussianInt.radixDiffStates n` is symmetric under negation. -/
theorem neg_mem_radixDiffStates {n : ℕ} {w : GaussianInt} (hw : w ∈ radixDiffStates n) :
    -w ∈ radixDiffStates n := by
  rw [radixDiffStates_def] at hw ⊢
  split_ifs at hw ⊢
  · revert w hw; decide
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma norm_le_of_mem_radixDiffStates {n : ℕ} (hn : 1 ≤ n) {w : GaussianInt}
    (hw : w ∈ radixDiffStates n) :
    ‖(w : ℂ)‖ ≤ (n : ℝ) + 2 := by
  have hnorm : w.norm ≤ ((n : ℤ) + 2) ^ 2 := by
    rw [radixDiffStates_def] at hw
    split_ifs at hw with hn2
    · subst hn2
      have : w ∈ ({0, 1, -1, ⟨2, 1⟩, -⟨2, 1⟩, ⟨1, 1⟩, -⟨1, 1⟩,
          ⟨0, 1⟩, -⟨0, 1⟩, ⟨2, 2⟩, -⟨2, 2⟩} : Finset GaussianInt) := hw
      revert w this; decide
    · have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Zsqrtd.norm_def, Zsqrtd.re_zero, Zsqrtd.im_zero, Zsqrtd.re_one,
          Zsqrtd.im_one, Zsqrtd.re_neg, Zsqrtd.im_neg] <;>
        nlinarith [sq_nonneg (n : ℤ)]
  have hsq : ‖(w : ℂ)‖ ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm]
    exact_mod_cast hnorm
  nlinarith [_root_.norm_nonneg (w : ℂ)]

private def validPairStepConst (n : ℕ) (b w w' : GaussianInt) : Bool :=
  let bw := b * w
  w'.im == bw.im && Int.natAbs (w'.re - bw.re) ≤ n ^ 2

private def validPairStep (n : ℕ) (w w' : GaussianInt) : Bool :=
  validPairStepConst n (radixBase n) w w'

private lemma validPairStep_true {n : ℕ} {w w' : GaussianInt} {δ : ℤ}
    (hrec : w' = radixBase n * w + (δ : GaussianInt)) (hδ : |δ| ≤ (n : ℤ) ^ 2) :
    validPairStep n w w' = true := by
  have hre := congrArg Zsqrtd.re hrec
  have him := congrArg Zsqrtd.im hrec
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
    add_zero] at hre him
  dsimp only [validPairStep, validPairStepConst]
  rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨him, ?_⟩
  have hsub : w'.re - (radixBase n * w).re = δ := by linarith
  rw [hsub]
  zify
  exact hδ

private def diskList (r : ℕ) : List GaussianInt :=
  (List.range (2 * r + 1)).flatMap fun a : ℕ ↦
    (List.range (2 * r + 1)).map fun b : ℕ ↦ ⟨(a : ℤ) - r, (b : ℤ) - r⟩

private lemma mem_diskList {r : ℕ} {z : GaussianInt} (hre : -(r : ℤ) ≤ z.re ∧ z.re ≤ r)
    (him : -(r : ℤ) ≤ z.im ∧ z.im ≤ r) : z ∈ diskList r := by
  have ha : (z.re + r).toNat < 2 * r + 1 := by omega
  have hb : (z.im + r).toNat < 2 * r + 1 := by omega
  rw [diskList, List.mem_flatMap]
  refine ⟨(z.re + r).toNat, List.mem_range.mpr ha,
    List.mem_map.mpr ⟨(z.im + r).toNat, List.mem_range.mpr hb, ?_⟩⟩
  ext <;> dsimp only [] <;> omega

private def stepList (n : ℕ) (b : GaussianInt) (L : List GaussianInt) : List GaussianInt :=
  L.filter (fun u ↦ L.any (fun v ↦ validPairStepConst n b u v))

private lemma prune_one_step {w : ℤ → GaussianInt}
    (hbd : ∀ k : ℤ, (w k).norm ≤ 5)
    (hstep : ∀ k : ℤ, validPairStep 1 (w k) (w (k - 1)) = true)
    (k : ℤ) : w k ∈ radixDiffStates 1 := by
  have hmem_disk : ∀ j : ℤ, w j ∈ diskList 2 := fun j ↦ by
    have hw5 := hbd j
    have hw_def : (w j).norm = (w j).re ^ 2 + (w j).im ^ 2 := by rw [Zsqrtd.norm_def]; ring
    have hre_bd : -(2 : ℤ) ≤ (w j).re ∧ (w j).re ≤ 2 := by
      constructor
      · by_contra h; have hle : (w j).re ≤ -3 := (by omega); nlinarith [sq_nonneg (w j).im]
      · by_contra h; have hge : 3 ≤ (w j).re := (by omega); nlinarith [sq_nonneg (w j).im]
    have him_bd : -(2 : ℤ) ≤ (w j).im ∧ (w j).im ≤ 2 := by
      constructor
      · by_contra h; have hle : (w j).im ≤ -3 := (by omega); nlinarith [sq_nonneg (w j).re]
      · by_contra h; have hge : 3 ≤ (w j).im := (by omega); nlinarith [sq_nonneg (w j).re]
    exact mem_diskList hre_bd him_bd
  have hstep_c : ∀ j : ℤ, validPairStepConst 1 ⟨-1, 1⟩ (w j) (w (j - 1)) = true := fun j ↦ by
    simpa [validPairStep, radixBase_def] using hstep j
  have hkeep : ∀ L : List GaussianInt, (∀ j : ℤ, w j ∈ L) →
      ∀ j : ℤ, w j ∈ stepList 1 ⟨-1, 1⟩ L := fun L hL j ↦
    List.mem_filter.mpr ⟨hL j, List.any_eq_true.mpr ⟨w (j - 1), hL (j - 1), hstep_c j⟩⟩
  have h5 := hkeep _ (hkeep _ (hkeep _ (hkeep _ (hkeep (diskList 2) hmem_disk)))) k
  have hdec : ∀ u ∈ stepList 1 ⟨-1, 1⟩ (stepList 1 ⟨-1, 1⟩ (stepList 1 ⟨-1, 1⟩
      (stepList 1 ⟨-1, 1⟩ (stepList 1 ⟨-1, 1⟩ (diskList 2))))),
      u ∈ ([0, 1, -1, ⟨1, 1⟩, -⟨1, 1⟩, ⟨0, 1⟩, -⟨0, 1⟩] : List GaussianInt) := by decide
  have hmem := hdec (w k) h5
  rw [radixDiffStates_def, ite_eq_right (by omega)]
  simpa using hmem

private lemma prune_two_step {w : ℤ → GaussianInt}
    (hbd : ∀ k : ℤ, (w k).norm ≤ 10)
    (hstep : ∀ k : ℤ, validPairStep 2 (w k) (w (k - 1)) = true)
    (k : ℤ) : w k ∈ radixDiffStates 2 := by
  have hmem_disk : ∀ j : ℤ, w j ∈ diskList 3 := fun j ↦ by
    have hw10 := hbd j
    have hw_def : (w j).norm = (w j).re ^ 2 + (w j).im ^ 2 := by rw [Zsqrtd.norm_def]; ring
    have hre_bd : -(3 : ℤ) ≤ (w j).re ∧ (w j).re ≤ 3 := by
      constructor
      · by_contra h; have hle : (w j).re ≤ -4 := (by omega); nlinarith [sq_nonneg (w j).im]
      · by_contra h; have hge : 4 ≤ (w j).re := (by omega); nlinarith [sq_nonneg (w j).im]
    have him_bd : -(3 : ℤ) ≤ (w j).im ∧ (w j).im ≤ 3 := by
      constructor
      · by_contra h; have hle : (w j).im ≤ -4 := (by omega); nlinarith [sq_nonneg (w j).re]
      · by_contra h; have hge : 4 ≤ (w j).im := (by omega); nlinarith [sq_nonneg (w j).re]
    exact mem_diskList hre_bd him_bd
  have hstep_c : ∀ j : ℤ, validPairStepConst 2 ⟨-2, 1⟩ (w j) (w (j - 1)) = true := fun j ↦ by
    simpa [validPairStep, radixBase_def] using hstep j
  have hkeep : ∀ L : List GaussianInt, (∀ j : ℤ, w j ∈ L) →
      ∀ j : ℤ, w j ∈ stepList 2 ⟨-2, 1⟩ L := fun L hL j ↦
    List.mem_filter.mpr ⟨hL j, List.any_eq_true.mpr ⟨w (j - 1), hL (j - 1), hstep_c j⟩⟩
  have h2 := hkeep _ (hkeep (diskList 3) hmem_disk) k
  have hdec : ∀ u ∈ stepList 2 ⟨-2, 1⟩ (stepList 2 ⟨-2, 1⟩ (diskList 3)),
      u ∈ ([0, 1, -1, ⟨2, 1⟩, -⟨2, 1⟩, ⟨1, 1⟩, -⟨1, 1⟩,
        ⟨0, 1⟩, -⟨0, 1⟩, ⟨2, 2⟩, -⟨2, 2⟩] : List GaussianInt) := by decide
  have hmem := hdec (w k) h2
  simp only [radixDiffStates_def, ↓reduceIte]
  simpa using hmem

private lemma ge_three_states {n : ℕ} (hn : 3 ≤ n) {w : ℤ → GaussianInt} {δ : ℤ → ℤ}
    (hbd : ∀ k : ℤ, (w k).norm ≤ (n : ℤ) ^ 2 + 2 * n + 3)
    (hrec : ∀ k : ℤ, w (k - 1) = radixBase n * w k + (δ k : GaussianInt))
    (hδ : ∀ k : ℤ, |δ k| ≤ (n : ℤ) ^ 2)
    (k : ℤ) : w k ∈ radixDiffStates n := by
  have hn3 : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have hre_bd : ∀ j : ℤ, |(w j).re| ≤ (n : ℤ) + 1 := fun j ↦ by
    have hj := hbd j
    have hw_def : (w j).norm = (w j).re ^ 2 + (w j).im ^ 2 := by rw [Zsqrtd.norm_def]; ring
    have hsq : (w j).re ^ 2 < ((n : ℤ) + 2) ^ 2 := by nlinarith [sq_nonneg (w j).im]
    rw [abs_le]
    constructor <;> nlinarith
  have him_bd : ∀ j : ℤ, |(w j).im| ≤ (n : ℤ) + 1 := fun j ↦ by
    have hj := hbd j
    have hw_def : (w j).norm = (w j).re ^ 2 + (w j).im ^ 2 := by rw [Zsqrtd.norm_def]; ring
    have hsq : (w j).im ^ 2 < ((n : ℤ) + 2) ^ 2 := by nlinarith [sq_nonneg (w j).re]
    rw [abs_le]
    constructor <;> nlinarith
  have him_rec : ∀ j : ℤ, (w (j - 1)).im = (w j).re - (n : ℤ) * (w j).im := fun j ↦ by
    have h := congrArg Zsqrtd.im (hrec j)
    simp only [Zsqrtd.im_add, Zsqrtd.im_mul, radixBase_re, radixBase_im,
      Zsqrtd.im_intCast, add_zero] at h
    linarith
  have hre_rec : ∀ j : ℤ, (w (j - 1)).re = -(n : ℤ) * (w j).re - (w j).im + δ j := fun j ↦ by
    have h := congrArg Zsqrtd.re (hrec j)
    simp only [Zsqrtd.re_add, Zsqrtd.re_mul, radixBase_re, radixBase_im,
      Zsqrtd.re_intCast] at h
    linarith
  have him_le1 : ∀ j : ℤ, |(w j).im| ≤ 1 := fun j ↦ by
    by_contra hgt
    push Not at hgt
    have hj2 : 2 ≤ |(w j).im| := by omega
    have hj_def : (w j).norm = (w j).re ^ 2 + (w j).im ^ 2 := by rw [Zsqrtd.norm_def]; ring
    have hsq_im : 4 ≤ (w j).im ^ 2 := by nlinarith [sq_abs (w j).im]
    have hsq_re : (w j).re ^ 2 < ((n : ℤ) + 1) ^ 2 := by nlinarith [hbd j]
    have hre_le_n : |(w j).re| ≤ n := by
      rw [abs_le]
      constructor <;> nlinarith
    have him1 : (n : ℤ) ≤ |(w (j - 1)).im| := by
      have h1 := him_rec j
      have h2 := abs_sub_abs_le_abs_sub ((n : ℤ) * (w j).im) (w j).re
      rw [abs_sub_comm, ← h1] at h2
      have hmul : (n : ℤ) * 2 ≤ |(n : ℤ) * (w j).im| := by
        rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ n)]
        exact mul_le_mul_of_nonneg_left hj2 (by omega)
      linarith
    have hj1_def : (w (j - 1)).norm = (w (j - 1)).re ^ 2 + (w (j - 1)).im ^ 2 := by
      rw [Zsqrtd.norm_def]; ring
    have hsq_im1 : (n : ℤ) ^ 2 ≤ (w (j - 1)).im ^ 2 := by
      nlinarith [sq_abs (w (j - 1)).im]
    have hsq_re1 : (w (j - 1)).re ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith [hbd (j - 1)]
    have hre1_le : |(w (j - 1)).re| ≤ n := by
      rw [abs_le]
      constructor <;> nlinarith
    have him2 : (n : ℤ) ^ 2 - n ≤ |(w (j - 1 - 1)).im| := by
      have h1 := him_rec (j - 1)
      have h2 := abs_sub_abs_le_abs_sub ((n : ℤ) * (w (j - 1)).im) (w (j - 1)).re
      rw [abs_sub_comm, ← h1] at h2
      have hmul : (n : ℤ) * n ≤ |(n : ℤ) * (w (j - 1)).im| := by
        rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ n)]
        exact mul_le_mul_of_nonneg_left him1 (by omega)
      linarith
    have := him_bd (j - 1 - 1)
    nlinarith
  have hkm : |(w k).im| ≤ 1 := him_le1 k
  have hk1m : |(w (k - 1)).im| ≤ 1 := him_le1 (k - 1)
  have him_cases : (w k).im = -1 ∨ (w k).im = 0 ∨ (w k).im = 1 := by
    rw [abs_le] at hkm
    omega
  have hmem_iff : ∀ u : GaussianInt,
      u = 0 ∨ u = 1 ∨ u = -1 ∨ u = ⟨(n : ℤ), 1⟩ ∨ u = -⟨(n : ℤ), 1⟩ ∨
        u = ⟨(n : ℤ) - 1, 1⟩ ∨ u = -⟨(n : ℤ) - 1, 1⟩ → u ∈ radixDiffStates n := by
    intro u hu
    rw [radixDiffStates_def, ite_eq_right (by omega)]
    simpa [Finset.mem_insert, Finset.mem_singleton] using hu
  apply hmem_iff
  rcases him_cases with hy | hy | hy
  · have hrx : (w k).re = -(n : ℤ) - 1 ∨ (w k).re = -(n : ℤ) ∨ (w k).re = -(n : ℤ) + 1 := by
      have := him_rec k
      rw [hy] at this
      have := abs_le.mp hk1m
      omega
    rcases hrx with hx | hx | hx
    · exfalso
      have him_k1 : (w (k - 1)).im = -1 := by rw [him_rec k, hx, hy]; ring
      have hre_k1 : (w (k - 1)).re ≥ (n : ℤ) + 1 := by
        have hδ_ge : -((n : ℤ) ^ 2) ≤ δ k := (abs_le.mp (hδ k)).1
        rw [hre_rec k, hx, hy]
        nlinarith
      have him_k2 := him_rec (k - 1)
      rw [him_k1] at him_k2
      have := abs_le.mp (him_le1 (k - 1 - 1))
      linarith [show (k - 1 - 1 : ℤ) = k - 2 by ring]
    · right; right; right; right; left; ext <;> simp [hx, hy]
    · right; right; right; right; right; right; ext <;> simp [hx, hy]; ring
  · have hrx : (w k).re = -1 ∨ (w k).re = 0 ∨ (w k).re = 1 := by
      have := him_rec k
      rw [hy, mul_zero, sub_zero] at this
      have := abs_le.mp hk1m
      omega
    rcases hrx with hx | hx | hx
    · right; right; left; ext <;> simp [hx, hy]
    · left; ext <;> simp [hx, hy]
    · right; left; ext <;> simp [hx, hy]
  · have hrx : (w k).re = (n : ℤ) - 1 ∨ (w k).re = (n : ℤ) ∨ (w k).re = (n : ℤ) + 1 := by
      have := him_rec k
      rw [hy] at this
      have := abs_le.mp hk1m
      omega
    rcases hrx with hx | hx | hx
    · right; right; right; right; right; left; ext <;> simp [hx, hy]
    · right; right; right; left; ext <;> simp [hx, hy]
    · exfalso
      have him_k1 : (w (k - 1)).im = 1 := by rw [him_rec k, hx, hy]; ring
      have hre_k1 : (w (k - 1)).re ≤ -((n : ℤ) + 1) := by
        have hδ_le : δ k ≤ (n : ℤ) ^ 2 := (abs_le.mp (hδ k)).2
        rw [hre_rec k, hx, hy]
        nlinarith
      have him_k2 := him_rec (k - 1)
      rw [him_k1] at him_k2
      have := abs_le.mp (him_le1 (k - 1 - 1))
      linarith [show (k - 1 - 1 : ℤ) = k - 2 by ring]

end GaussianInt

namespace Complex

open GaussianInt

/-- **Gilbert Proposition 1 (1982)**: for $n \ge 1$, two base-$(-n+i)$ radix expansions $p$ and
$q$ evaluate to the same complex number if and only if
$p(k) - q(k) \in \mathrm{radixDiffStates}\,n$ for all $k \in \mathbb{Z}$. -/
theorem radixEval_eq_iff_radixIntPart_sub_mem {n : ℕ} (hn : 1 ≤ n) {p q : ℤ → ℕ}
    (hp : IsRadixExp n p) (hq : IsRadixExp n q) :
    radixEval n p = radixEval n q ↔
      ∀ k : ℤ, radixIntPart n p k - radixIntPart n q k ∈ GaussianInt.radixDiffStates n := by
  let b : ℂ := ((radixBase n : GaussianInt) : ℂ)
  have hb1 : 1 < ‖b‖ := one_lt_norm_radixBase hn
  have hb_ne : b ≠ 0 := toComplex_radixBase_ne_zero n
  constructor
  · intro heq
    let w : ℤ → GaussianInt := fun k ↦ radixIntPart n p k - radixIntPart n q k
    let δ : ℤ → ℤ := fun k ↦ (p (k - 1) : ℤ) - (q (k - 1) : ℤ)
    have hrec : ∀ k : ℤ, w (k - 1) = radixBase n * w k + (δ k : GaussianInt) := fun k ↦ by
      have hp1 := radixIntPart_rec hp (k - 1)
      have hq1 := radixIntPart_rec hq (k - 1)
      rw [sub_add_cancel] at hp1 hq1
      dsimp only [w, δ]
      rw [hp1, hq1]
      ext <;> simp <;> ring
    have hδ : ∀ k : ℤ, |δ k| ≤ (n : ℤ) ^ 2 := fun k ↦ by
      have hp_le : (p (k - 1) : ℤ) ≤ (n : ℤ) ^ 2 := by
        exact_mod_cast mem_radixDigitSet.mp ((isRadixExp_iff.mp hp).1 (k - 1))
      have hq_le : (q (k - 1) : ℤ) ≤ (n : ℤ) ^ 2 := by
        exact_mod_cast mem_radixDigitSet.mp ((isRadixExp_iff.mp hq).1 (k - 1))
      dsimp only [δ]
      rw [abs_le]
      constructor <;> omega
    have hnorm_real : ∀ k : ℤ, ‖((w k : GaussianInt) : ℂ)‖ ≤ ‖b‖ + 1 := fun k ↦ by
      have hp_ev := radixEval_eq_zpow_mul hn hp k
      have hq_ev := radixEval_eq_zpow_mul hn hq k
      rw [heq, hq_ev] at hp_ev
      have hmul := mul_left_cancel₀ (zpow_ne_zero k hb_ne) hp_ev
      have hw_eq : ((w k : GaussianInt) : ℂ) =
          radixTailSum n q k - radixTailSum n p k := by
        dsimp only [w]
        rw [GaussianInt.toComplex_sub]
        calc
          (radixIntPart n p k : ℂ) - (radixIntPart n q k : ℂ)
            = ((radixIntPart n p k : ℂ) + radixTailSum n p k) -
                (radixTailSum n p k + (radixIntPart n q k : ℂ)) := by ring
          _ = ((radixIntPart n q k : ℂ) + radixTailSum n q k) -
                (radixTailSum n p k + (radixIntPart n q k : ℂ)) := by rw [hmul]
          _ = radixTailSum n q k - radixTailSum n p k := by ring
      have hs1 : radixTailSum n q k ∈ gaussianRadixTile n := by
        rw [gaussianRadixTile_def, mem_restrictedDigitSet]
        exact ⟨fun j ↦ q (k - (j : ℤ) - 1), fun j ↦ (isRadixExp_iff.mp hq).1 _,
          by rw [radixTailSum_def, oneSidedRadixEval_def]⟩
      have hs2 : radixTailSum n p k ∈ gaussianRadixTile n := by
        rw [gaussianRadixTile_def, mem_restrictedDigitSet]
        exact ⟨fun j ↦ p (k - (j : ℤ) - 1), fun j ↦ (isRadixExp_iff.mp hp).1 _,
          by rw [radixTailSum_def, oneSidedRadixEval_def]⟩
      rw [hw_eq]
      exact norm_sub_le_of_mem_gaussianRadixTile hn hs1 hs2
    have hnorm_sq_real : ∀ k : ℤ, ((w k).norm : ℝ) ≤ (‖b‖ + 1) ^ 2 := fun k ↦ by
      rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (_root_.norm_nonneg _) (hnorm_real k) 2
    by_cases hn1 : n = 1
    · subst hn1
      have hbd1 : ∀ k : ℤ, (w k).norm ≤ 5 := fun k ↦ by
        have hlt : ((w k).norm : ℝ) < 6 := by
          have hsq : ‖b‖ ^ 2 = 2 := by
            simpa [b] using (norm_radixBase_sq 1).trans (by norm_num)
          have hsqrt : (‖b‖ + 1) ^ 2 = 3 + 2 * ‖b‖ := by nlinarith
          have h2b : 2 * ‖b‖ < 3 := by nlinarith [_root_.norm_nonneg b]
          linarith [hnorm_sq_real k]
        exact Int.lt_add_one_iff.mp (by exact_mod_cast hlt : (w k).norm < 5 + 1)
      exact GaussianInt.prune_one_step hbd1 fun k ↦
        GaussianInt.validPairStep_true (hrec k) (hδ k)
    · by_cases hn2 : n = 2
      · subst hn2
        have hbd2 : ∀ k : ℤ, (w k).norm ≤ 10 := fun k ↦ by
          have hlt : ((w k).norm : ℝ) < 11 := by
            have hsq : ‖b‖ ^ 2 = 5 := by
              simpa [b] using (norm_radixBase_sq 2).trans (by norm_num)
            have hsqrt : (‖b‖ + 1) ^ 2 = 6 + 2 * ‖b‖ := by nlinarith
            have h2b : 2 * ‖b‖ < 5 := by nlinarith [_root_.norm_nonneg b]
            linarith [hnorm_sq_real k]
          exact Int.lt_add_one_iff.mp (by exact_mod_cast hlt : (w k).norm < 10 + 1)
        exact GaussianInt.prune_two_step hbd2 fun k ↦
          GaussianInt.validPairStep_true (hrec k) (hδ k)
      · have hbd3 : ∀ k : ℤ, (w k).norm ≤ (n : ℤ) ^ 2 + 2 * n + 3 := fun k ↦ by
          have hlt : ((w k).norm : ℝ) < (n : ℝ) ^ 2 + 2 * n + 4 := by
            have hlt_b : ‖b‖ < (n : ℝ) + 1 := norm_radixBase_lt hn
            have hsq : ‖b‖ ^ 2 = (n : ℝ) ^ 2 + 1 := norm_radixBase_sq n
            nlinarith [hnorm_sq_real k]
          have hlt_int : (w k).norm < (n : ℤ) ^ 2 + 2 * n + 4 := by exact_mod_cast hlt
          omega
        exact GaussianInt.ge_three_states (by omega) hbd3 hrec hδ
  · intro hall
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    let C : ℝ := ((n : ℝ) + 2) + (‖b‖ + 1)
    have hC_pos : 0 < C := by positivity
    have hpow_tend : Tendsto (fun m : ℕ ↦ ‖b‖ ^ (-(m : ℤ))) atTop (𝓝 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (_root_.norm_nonneg _))
        (inv_lt_one_of_one_lt₀ hb1)
      exact h1.congr fun m ↦ by rw [zpow_neg, zpow_natCast, ← inv_pow]
    obtain ⟨m, hm⟩ := eventually_atTop.mp (hpow_tend.eventually (gt_mem_nhds (div_pos hε hC_pos)))
    have hm_lt : ‖b‖ ^ (-(m : ℤ)) * C < ε := (lt_div_iff₀ hC_pos).mp (hm m le_rfl)
    have hdiff_eq : radixEval n p - radixEval n q =
        b ^ (-(m : ℤ)) * (((radixIntPart n p (-(m : ℤ)) - radixIntPart n q (-(m : ℤ)) :
          GaussianInt) : ℂ) + (radixTailSum n p (-(m : ℤ)) - radixTailSum n q (-(m : ℤ)))) := by
      rw [radixEval_eq_zpow_mul hn hp (-(m : ℤ)), radixEval_eq_zpow_mul hn hq (-(m : ℤ)),
        GaussianInt.toComplex_sub]
      ring
    rw [dist_eq_norm, hdiff_eq, norm_mul, norm_zpow]
    have hw_bd : ‖((radixIntPart n p (-(m : ℤ)) - radixIntPart n q (-(m : ℤ)) :
        GaussianInt) : ℂ)‖ ≤ (n : ℝ) + 2 :=
      GaussianInt.norm_le_of_mem_radixDiffStates hn (hall (-(m : ℤ)))
    have hs1 : radixTailSum n p (-(m : ℤ)) ∈ gaussianRadixTile n := by
      rw [gaussianRadixTile_def, mem_restrictedDigitSet]
      exact ⟨fun j ↦ p (-(m : ℤ) - (j : ℤ) - 1), fun j ↦ (isRadixExp_iff.mp hp).1 _,
        by rw [radixTailSum_def, oneSidedRadixEval_def]⟩
    have hs2 : radixTailSum n q (-(m : ℤ)) ∈ gaussianRadixTile n := by
      rw [gaussianRadixTile_def, mem_restrictedDigitSet]
      exact ⟨fun j ↦ q (-(m : ℤ) - (j : ℤ) - 1), fun j ↦ (isRadixExp_iff.mp hq).1 _,
        by rw [radixTailSum_def, oneSidedRadixEval_def]⟩
    have htail_bd := norm_sub_le_of_mem_gaussianRadixTile hn hs1 hs2
    have hinner_bd : ‖((radixIntPart n p (-(m : ℤ)) - radixIntPart n q (-(m : ℤ)) :
        GaussianInt) : ℂ) + (radixTailSum n p (-(m : ℤ)) - radixTailSum n q (-(m : ℤ)))‖ ≤ C :=
      (norm_add_le _ _).trans (add_le_add hw_bd htail_bd)
    exact (mul_le_mul_of_nonneg_left hinner_bd (zpow_nonneg (_root_.norm_nonneg _) _)).trans
      hm_lt.le

end Complex

namespace GaussianInt

open Complex

private lemma exists_twoSided_pair_of_eq_sub {n : ℕ} (hn : 1 ≤ n) {g : GaussianInt}
    {d₁ d₂ : ℕ → ℕ} (hd₁ : ∀ k, d₁ k ∈ radixDigitSet n) (hd₂ : ∀ k, d₂ k ∈ radixDigitSet n)
    (hg : (g : ℂ) = oneSidedRadixEval n d₁ - oneSidedRadixEval n d₂) :
    ∃ p q : ℤ → ℕ, IsRadixExp n p ∧ IsRadixExp n q ∧
      radixEval n p = radixEval n q ∧
      radixIntPart n p 0 = g ∧ radixIntPart n q 0 = 0 ∧
      (∀ k : ℕ, p (-(k + 1 : ℕ)) = d₂ k) ∧ (∀ k : ℕ, q (-(k + 1 : ℕ)) = d₁ k) := by
  obtain ⟨k, c, hc_mem, hc_van, hgc⟩ := GaussianInt.exists_radix_expansion hn g
  let p : ℤ → ℕ := fun j ↦ if 0 ≤ j then c j.toNat else d₂ ((-j - 1).toNat)
  let q : ℤ → ℕ := fun j ↦ if 0 ≤ j then 0 else d₁ ((-j - 1).toNat)
  have hp_mem : ∀ j : ℤ, p j ∈ radixDigitSet n := fun j ↦ by
    dsimp only [p]; split_ifs with h0
    · exact hc_mem _
    · exact hd₂ _
  have hp_van : ∀ j : ℤ, (k : ℤ) ≤ j → p j = 0 := fun j hj ↦ by
    dsimp only [p]; split_ifs with h0
    · exact hc_van _ (by omega)
    · omega
  have hq_mem : ∀ j : ℤ, q j ∈ radixDigitSet n := fun j ↦ by
    dsimp only [q]; split_ifs with h0
    · exact zero_mem_radixDigitSet n
    · exact hd₁ _
  have hq_van : ∀ j : ℤ, (0 : ℤ) ≤ j → q j = 0 := fun j hj ↦ by
    dsimp only [q]
    split_ifs
    rfl
  have hp_exp : IsRadixExp n p := isRadixExp_iff.mpr ⟨hp_mem, k, hp_van⟩
  have hq_exp : IsRadixExp n q := isRadixExp_iff.mpr ⟨hq_mem, 0, hq_van⟩
  have hp_int0 : radixIntPart n p 0 = g := by
    apply GaussianInt.toComplex_injective
    rw [radixIntPart_eq_sum_of_vanish (Int.natCast_nonneg k) hp_van, sub_zero,
      Int.toNat_natCast, hgc]
    simp only [map_sum, map_mul, map_pow, map_natCast, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
    dsimp only [p]
    split_ifs
    rw [Int.toNat_natCast]
  have hq_int0 : radixIntPart n q 0 = 0 :=
    radixIntPart_eq_zero_of_le (le_refl 0) hq_van
  have hp_neg : ∀ j : ℕ, p (0 - (j : ℤ) - 1) = d₂ j := fun j ↦ by
    dsimp only [p]
    split_ifs
    · omega
    · rw [show (-(0 - (j : ℤ) - 1) - 1).toNat = j by omega]
  have hq_neg : ∀ j : ℕ, q (0 - (j : ℤ) - 1) = d₁ j := fun j ↦ by
    dsimp only [q]
    split_ifs
    · omega
    · rw [show (-(0 - (j : ℤ) - 1) - 1).toNat = j by omega]
  have hp_tail0 : radixTailSum n p 0 = oneSidedRadixEval n d₂ := by
    rw [radixTailSum_def, oneSidedRadixEval_def]
    refine congrArg tsum (funext fun j ↦ ?_)
    rw [hp_neg j]
  have hq_tail0 : radixTailSum n q 0 = oneSidedRadixEval n d₁ := by
    rw [radixTailSum_def, oneSidedRadixEval_def]
    refine congrArg tsum (funext fun j ↦ ?_)
    rw [hq_neg j]
  have heval : radixEval n p = radixEval n q := by
    rw [radixEval_def, radixEval_def, hp_int0, hq_int0, hp_tail0, hq_tail0, hg]
    simp only [GaussianInt.toComplex_zero, zero_add]
    ring
  refine ⟨p, q, hp_exp, hq_exp, heval, hp_int0, hq_int0, ?_, ?_⟩
  · intro j
    rw [show (-(j + 1 : ℕ) : ℤ) = 0 - (j : ℤ) - 1 by push_cast; ring]
    exact hp_neg j
  · intro j
    rw [show (-(j + 1 : ℕ) : ℤ) = 0 - (j : ℤ) - 1 by push_cast; ring]
    exact hq_neg j

/-- For $n \ge 1$ and $g \in \mathbb{Z}[i]$, if $(g : \mathbb{C}) = s_1 - s_2$ with
$s_1, s_2 \in S$, then $g \in \mathrm{radixDiffStates}\,n$. -/
theorem mem_radixDiffStates_of_eq_sub_gaussianRadixTile {n : ℕ} (hn : 1 ≤ n)
    {g : GaussianInt} {s₁ s₂ : ℂ} (hs₁ : s₁ ∈ gaussianRadixTile n)
    (hs₂ : s₂ ∈ gaussianRadixTile n) (hg : (g : ℂ) = s₁ - s₂) :
    g ∈ radixDiffStates n := by
  rw [gaussianRadixTile_def, mem_restrictedDigitSet] at hs₁ hs₂
  obtain ⟨d₁, hd₁, rfl⟩ := hs₁
  obtain ⟨d₂, hd₂, rfl⟩ := hs₂
  obtain ⟨p, q, hp_exp, hq_exp, heval, hp0, hq0, _⟩ :=
    exists_twoSided_pair_of_eq_sub hn hd₁ hd₂ hg
  have hall := (radixEval_eq_iff_radixIntPart_sub_mem hn hp_exp hq_exp).mp heval 0
  rwa [hp0, hq0, sub_zero] at hall

/-- For $n \ge 2$, the fundamental tile $S = C_{\Lambda_b}$ meets $\mathbb{Z}[i]$ only at $0$:
$\mathbb{Z}[i] \cap S = \{0\}$. -/
theorem eq_zero_of_mem_gaussianRadixTile {n : ℕ} (hn : 2 ≤ n) {g : GaussianInt}
    (hg : (g : ℂ) ∈ gaussianRadixTile n) :
    g = 0 := by
  have hn1 : 1 ≤ n := by omega
  rw [gaussianRadixTile_def, mem_restrictedDigitSet] at hg
  obtain ⟨d, hd, hgd⟩ := hg
  have hzero_eval : oneSidedRadixEval n (fun _ ↦ 0) = 0 := by
    rw [oneSidedRadixEval_def, show (fun j : ℕ ↦ ((0 : ℕ) : ℂ) * _) = fun _ ↦ 0 from
      funext fun j ↦ by simp, tsum_zero]
  have hsub : (g : ℂ) = oneSidedRadixEval n d - oneSidedRadixEval n (fun _ ↦ 0) := by
    rw [hgd, hzero_eval, sub_zero]
  obtain ⟨p, q, hp_exp, hq_exp, heval, hp0, hq0, hp_neg, hq_neg⟩ :=
    exists_twoSided_pair_of_eq_sub hn1 hd (fun _ ↦ zero_mem_radixDigitSet n) hsub
  have hall := (radixEval_eq_iff_radixIntPart_sub_mem hn1 hp_exp hq_exp).mp heval
  let w : ℕ → GaussianInt := fun j ↦ radixIntPart n p (-(j : ℤ)) - radixIntPart n q (-(j : ℤ))
  have hw_mem : ∀ j : ℕ, w j ∈ radixDiffStates n := fun j ↦ hall (-(j : ℤ))
  have hw_step : ∀ j : ℕ,
      w (j + 1) = radixBase n * w j - (d j : GaussianInt) := fun j ↦ by
    have hq_rec := radixIntPart_rec hq_exp (-(j + 1 : ℕ))
    rw [show (-(j + 1 : ℕ) : ℤ) + 1 = -(j : ℤ) by push_cast; ring, hq_neg j] at hq_rec
    have hp_rec := radixIntPart_rec hp_exp (-(j + 1 : ℕ))
    rw [show (-(j + 1 : ℕ) : ℤ) + 1 = -(j : ℤ) by push_cast; ring, hp_neg j,
      Nat.cast_zero, add_zero] at hp_rec
    dsimp only [w]
    rw [hp_rec, hq_rec]
    ring
  have hw0 : w 0 = g := by
    simp [w, hp0, hq0]
  rw [← hw0]
  by_cases hn2 : n = 2
  · subst hn2
    let b2 : GaussianInt := ⟨-2, 1⟩
    let isZeroStep (u v : GaussianInt) : Bool :=
      (b2 * u).im == v.im && ((b2 * u).re - v.re ≥ 0 && (b2 * u).re - v.re ≤ 4)
    have hstep_b : ∀ j : ℕ, isZeroStep (w j) (w (j + 1)) = true := fun j ↦ by
      have hj := hw_step j
      have hb2 : radixBase 2 = b2 := by
        rw [radixBase_def]
        rfl
      rw [hb2] at hj
      have hd_le : (d j : ℤ) ≤ 4 := by exact_mod_cast mem_radixDigitSet.mp (hd j)
      have him := congrArg Zsqrtd.im hj
      have hre := congrArg Zsqrtd.re hj
      simp only [Zsqrtd.im_sub, Zsqrtd.re_sub, Zsqrtd.natCast_val, sub_zero] at him hre
      dsimp only [isZeroStep]
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨him.symm, by linarith [Int.natCast_nonneg (d j)], by linarith⟩
    let states2 : List GaussianInt :=
      [0, 1, -1, ⟨2, 1⟩, -⟨2, 1⟩, ⟨1, 1⟩, -⟨1, 1⟩, ⟨0, 1⟩, -⟨0, 1⟩, ⟨2, 2⟩, -⟨2, 2⟩]
    have hw_list : ∀ j : ℕ, w j ∈ states2 := fun j ↦ by
      have hm := hw_mem j
      simp only [radixDiffStates_def, ↓reduceIte] at hm
      simpa [states2] using hm
    let stepZero (L : List GaussianInt) : List GaussianInt :=
      L.filter (fun u ↦ L.any (fun v ↦ isZeroStep u v))
    have hkeep0 : ∀ L : List GaussianInt, (∀ j : ℕ, w j ∈ L) →
        ∀ j : ℕ, w j ∈ stepZero L := fun L hL j ↦
      List.mem_filter.mpr ⟨hL j, List.any_eq_true.mpr ⟨w (j + 1), hL (j + 1), hstep_b j⟩⟩
    have h5 := hkeep0 _ (hkeep0 _ (hkeep0 _ (hkeep0 _ (hkeep0 states2 hw_list)))) 0
    have hdec : ∀ u ∈ stepZero (stepZero (stepZero (stepZero (stepZero states2)))),
        u = 0 := by decide
    exact hdec (w 0) h5
  · have hn3 : 3 ≤ n := by omega
    have hno_pos : ∀ u : GaussianInt, u ∈ radixDiffStates n →
        (∃ v ∈ radixDiffStates n, (radixBase n * u).im = v.im ∧
          0 ≤ (radixBase n * u).re - v.re ∧ (radixBase n * u).re - v.re ≤ (n : ℤ) ^ 2) →
        u = 0 ∨ u = ⟨-1, 0⟩ ∨ u = ⟨-(n : ℤ), -1⟩ ∨ u = ⟨-((n : ℤ) - 1), -1⟩ := by
      intro u hu ⟨v, hv, him_eq, hre0, _⟩
      rw [radixDiffStates_def, ite_eq_right (by omega)] at hu hv
      have hn_pos : (0 : ℤ) < n := by omega
      have step_im_eq : ∀ u v : GaussianInt,
          u ∈ ({1, ⟨(n : ℤ), 1⟩, ⟨(n : ℤ) - 1, 1⟩} : Finset GaussianInt) →
          v ∈ ({0, 1, -1, ⟨(n : ℤ), 1⟩, -⟨(n : ℤ), 1⟩, ⟨(n : ℤ) - 1, 1⟩,
            -⟨(n : ℤ) - 1, 1⟩} : Finset GaussianInt) →
          (radixBase n * u).im = v.im →
          (radixBase n * u).re - v.re ≥ 0 → False := by
        intro u' v' hu' hv' him' hre'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
        rcases hu' with rfl | rfl | rfl <;>
          rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [Zsqrtd.im_mul, Zsqrtd.re_mul, radixBase_re, radixBase_im,
            Zsqrtd.re_zero, Zsqrtd.im_zero, Zsqrtd.re_one, Zsqrtd.im_one,
            Zsqrtd.re_neg, Zsqrtd.im_neg] at him' hre' <;> nlinarith
      by_contra hnot
      have hu_pos : u ∈ ({1, ⟨(n : ℤ), 1⟩, ⟨(n : ℤ) - 1, 1⟩} : Finset GaussianInt) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hnot (Or.inl rfl))
        · exact Or.inl rfl
        · exact False.elim (hnot (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inl rfl)
        · exact False.elim (hnot (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr rfl)
        · exact False.elim (hnot (Or.inr (Or.inr (Or.inr (by ext <;> simp)))))
      exact step_im_eq u v hu_pos hv him_eq hre0
    have hchain : ∀ j : ℕ,
        (radixBase n * w j).im = (w (j + 1)).im ∧
          0 ≤ (radixBase n * w j).re - (w (j + 1)).re ∧
            (radixBase n * w j).re - (w (j + 1)).re ≤ (n : ℤ) ^ 2 := fun j ↦ by
      have hj := hw_step j
      have hd_le : (d j : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast mem_radixDigitSet.mp (hd j)
      have him := congrArg Zsqrtd.im hj
      have hre := congrArg Zsqrtd.re hj
      simp only [Zsqrtd.im_sub, Zsqrtd.re_sub, Zsqrtd.natCast_val, sub_zero] at him hre
      exact ⟨him.symm, by linarith [Int.natCast_nonneg (d j)], by linarith⟩
    have hnot_neg1_m1 : ∀ j : ℕ, w j ≠ ⟨-(n : ℤ), -1⟩ := fun j hj ↦ by
      have hc := hchain j
      have hw1 : w (j + 1) = ⟨1, 0⟩ := by
        have hmem1 := hw_mem (j + 1)
        rw [radixDiffStates_def, ite_eq_right (by omega)] at hmem1
        rw [hj] at hc
        simp only [Zsqrtd.im_mul, Zsqrtd.re_mul, radixBase_re, radixBase_im] at hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
        rcases hmem1 with h | h | h | h | h | h | h <;> rw [h] at hc <;>
          simp only [Zsqrtd.re_zero, Zsqrtd.im_zero, Zsqrtd.re_one, Zsqrtd.im_one,
            Zsqrtd.re_neg, Zsqrtd.im_neg] at hc
        · nlinarith
        · exact h
        · nlinarith
        · omega
        · omega
        · omega
        · omega
      have hcontra := hno_pos (w (j + 1)) (hw_mem (j + 1))
        ⟨w (j + 2), hw_mem (j + 2), hchain (j + 1)⟩
      rw [hw1] at hcontra
      rcases hcontra with h | h | h | h <;> have hre := congrArg Zsqrtd.re h <;>
        have him := congrArg Zsqrtd.im h <;> simp at hre him
    have hnot_nm1_m1 : ∀ j : ℕ, w j ≠ ⟨-((n : ℤ) - 1), -1⟩ := fun j hj ↦ by
      have hc := hchain j
      have hw1_cases : w (j + 1) = ⟨(n : ℤ), 1⟩ ∨ w (j + 1) = ⟨(n : ℤ) - 1, 1⟩ := by
        have hmem1 := hw_mem (j + 1)
        rw [radixDiffStates_def, ite_eq_right (by omega)] at hmem1
        rw [hj] at hc
        simp only [Zsqrtd.im_mul, Zsqrtd.re_mul, radixBase_re, radixBase_im] at hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
        rcases hmem1 with h | h | h | h | h | h | h <;> rw [h] at hc <;>
          simp only [Zsqrtd.re_zero, Zsqrtd.im_zero, Zsqrtd.re_one, Zsqrtd.im_one,
            Zsqrtd.re_neg, Zsqrtd.im_neg] at hc
        · omega
        · omega
        · omega
        · exact Or.inl h
        · omega
        · exact Or.inr h
        · omega
      have hcontra := hno_pos (w (j + 1)) (hw_mem (j + 1))
        ⟨w (j + 2), hw_mem (j + 2), hchain (j + 1)⟩
      rcases hw1_cases with hw1 | hw1 <;> rw [hw1] at hcontra <;>
        rcases hcontra with h | h | h | h <;> have hre := congrArg Zsqrtd.re h <;>
        have him := congrArg Zsqrtd.im h <;> simp at hre him
    have hnot_m1_0 : ∀ j : ℕ, w j ≠ ⟨-1, 0⟩ := fun j hj ↦ by
      have hc := hchain j
      have hmem1 := hw_mem (j + 1)
      rw [radixDiffStates_def, ite_eq_right (by omega)] at hmem1
      rw [hj] at hc
      simp only [Zsqrtd.im_mul, Zsqrtd.re_mul, radixBase_re, radixBase_im] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
      rcases hmem1 with h | h | h | h | h | h | h <;> rw [h] at hc <;>
        simp only [Zsqrtd.re_zero, Zsqrtd.im_zero, Zsqrtd.re_one, Zsqrtd.im_one,
          Zsqrtd.re_neg, Zsqrtd.im_neg] at hc
      · omega
      · omega
      · omega
      · omega
      · exact hnot_neg1_m1 (j + 1) (by rw [h]; ext <;> simp)
      · omega
      · exact hnot_nm1_m1 (j + 1) (by rw [h]; ext <;> simp)
    have h0_cases := hno_pos (w 0) (hw_mem 0) ⟨w 1, hw_mem 1, hchain 0⟩
    rcases h0_cases with h | h | h | h
    · exact h
    · exact False.elim (hnot_m1_0 0 h)
    · exact False.elim (hnot_neg1_m1 0 h)
    · exact False.elim (hnot_nm1_m1 0 h)

end GaussianInt

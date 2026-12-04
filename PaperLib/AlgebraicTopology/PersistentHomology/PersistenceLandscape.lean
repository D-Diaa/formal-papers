module

public import PaperLib.AlgebraicTopology.PersistentHomology.LinftyBottleneck
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Persistence Landscapes and $\infty$-Landscape Bottleneck Stability

This module constructs persistence landscapes $\lambda_D(k, t)$ via level-set order statistics of
piecewise-linear tent functions $\Lambda_{(b, d)}(t) = \max(\min(t - b, d - t), 0)$, defines the
landscape supremum norm $\|\lambda_D\|_\infty$, layer and total $p$-norms $\|\lambda_{D,k}\|_p$ and
$\|\lambda_D\|_p = \sum_{k=0}^\infty \|\lambda_{D,k}\|_p$, and landscape distances $\Lambda_p$,
$\Lambda_\infty$, and proves Bubenik's supremum-norm identity $2\|\lambda_D\|_\infty =
\max_i (d_i - b_i)_+$ and $\infty$-landscape bottleneck stability
$\Lambda_\infty(D_1, D_2) \le d_{B,\infty}(D_1, D_2)$.

## Main declarations

- `AlgebraicTopology.tentFunction`, `AlgebraicTopology.abs_tentFunction_sub_le_abs`,
  `AlgebraicTopology.abs_tentFunction_sub_le_dist`: piecewise-linear tent function and $1$-Lipschitz
  regularity in $t$ and diagram point $p$.
- `AlgebraicTopology.diagramLandscape`,
  `AlgebraicTopology.le_diagramLandscape_iff_of_pos`,
  `AlgebraicTopology.abs_diagramLandscape_sub_le_abs`,
  `AlgebraicTopology.diagramLandscape_congr_of_offDiagMultiset_eq`: persistence landscape
  $\lambda_D(k, t)$, order-statistic characterization, $1$-Lipschitz regularity, and off-diagonal
  multiset invariance.
- `AlgebraicTopology.landscapeSupNorm`, `AlgebraicTopology.landscapeLayerLpNorm`,
  `AlgebraicTopology.landscapeLpNorm`, `AlgebraicTopology.tsum_landscapeLayerLpNorm_eq`,
  `AlgebraicTopology.landscapeLpDist`, `AlgebraicTopology.landscapeSupDist`: landscape norms and
  distances for $1 \le p \le \infty$.
- `AlgebraicTopology.two_mul_landscapeSupNorm_eq`,
  `AlgebraicTopology.abs_diagramLandscape_sub_le_linftyBottleneckDist`,
  `AlgebraicTopology.landscapeSupDist_le_linftyBottleneckDist`,
  `AlgebraicTopology.abs_landscapeSupNorm_sub_le_linftyBottleneckDist`: Bubenik's supremum-norm
  identity and $\infty$-landscape bottleneck stability theorem.
-/

public section

namespace AlgebraicTopology

/-! ### Tent functions and persistence landscapes -/

section PersistenceLandscape

variable {ι ι₁ ι₂ : Type*}

/-- Piecewise-linear tent function $\Lambda_{(b, d)}(t) = \max(\min(t - b, d - t), 0)$ associated
to a planar birth-death point $p = (b, d) \in \mathbb{R} \times \mathbb{R}$. -/
def tentFunction (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  max (min (t - p.1) (p.2 - t)) 0

/-- Definitional unfolding of `tentFunction`. -/
lemma tentFunction_def (p : ℝ × ℝ) (t : ℝ) :
    tentFunction p t = max (min (t - p.1) (p.2 - t)) 0 := by rfl

/-- On a diagonal point `(b, b)`, `tentFunction` vanishes identically. -/
@[simp, grind =]
lemma tentFunction_diagonal (b t : ℝ) : tentFunction (b, b) t = 0 := by
  rw [tentFunction_def, max_eq_right_iff]
  by_cases ht : t ≤ b
  · exact (min_le_left _ _).trans (sub_nonpos.mpr ht)
  · exact (min_le_right _ _).trans (sub_nonpos.mpr (le_of_not_ge ht))

/-- Nonnegativity of `tentFunction`. -/
lemma tentFunction_nonneg (p : ℝ × ℝ) (t : ℝ) : 0 ≤ tentFunction p t :=
  le_max_right _ _

/-- `tentFunction p t` vanishes for $t \le p_1$. -/
lemma tentFunction_eq_zero_of_le_fst {p : ℝ × ℝ} {t : ℝ} (ht : t ≤ p.1) :
    tentFunction p t = 0 := by
  rw [tentFunction_def, max_eq_right_iff]
  exact (min_le_left _ _).trans (sub_nonpos.mpr ht)

/-- `tentFunction p t` vanishes for $p_2 \le t$. -/
lemma tentFunction_eq_zero_of_snd_le {p : ℝ × ℝ} {t : ℝ} (ht : p.2 ≤ t) :
    tentFunction p t = 0 := by
  rw [tentFunction_def, max_eq_right_iff]
  exact (min_le_right _ _).trans (sub_nonpos.mpr ht)

/-- `tentFunction p t` vanishes whenever $p$ is not a birth-death pair ($p_2 \le p_1$). -/
lemma tentFunction_eq_zero_of_not_isBirthDeathPair {p : ℝ × ℝ} (hp : ¬ IsBirthDeathPair p) (t : ℝ) :
    tentFunction p t = 0 := by
  rw [isBirthDeathPair_iff, not_le] at hp
  by_cases ht : t ≤ p.1
  · exact tentFunction_eq_zero_of_le_fst ht
  · exact tentFunction_eq_zero_of_snd_le (by linarith)

/-- At the midpoint $(b + d)/2$ of a birth-death pair $p = (b, d)$, `tentFunction` attains
$(d - b)/2$. -/
lemma tentFunction_midpoint {p : ℝ × ℝ} (hp : IsBirthDeathPair p) :
    tentFunction p ((p.1 + p.2) / 2) = (p.2 - p.1) / 2 := by
  have h1 : (p.1 + p.2) / 2 - p.1 = (p.2 - p.1) / 2 := by ring
  have h2 : p.2 - (p.1 + p.2) / 2 = (p.2 - p.1) / 2 := by ring
  rw [tentFunction_def, h1, h2, min_self, max_eq_left (div_nonneg (sub_nonneg.mpr hp) zero_le_two)]

/-- Upper bound `tentFunction p t ≤ max (p.2 - p.1) 0 / 2` for all $t \in \mathbb{R}$. -/
lemma tentFunction_le_half_pos_lifespan (p : ℝ × ℝ) (t : ℝ) :
    tentFunction p t ≤ max (p.2 - p.1) 0 / 2 := by
  rw [tentFunction_def, max_le_iff]
  refine ⟨?_, div_nonneg (le_max_right _ _) zero_le_two⟩
  by_cases hp : p.1 ≤ p.2
  · rw [max_eq_left (sub_nonneg.mpr hp)]
    have hsum : (t - p.1) + (p.2 - t) = p.2 - p.1 := by ring
    linarith [min_le_left (t - p.1) (p.2 - t), min_le_right (t - p.1) (p.2 - t)]
  · push Not at hp
    by_cases ht : t ≤ p.1
    · exact (min_le_left _ _).trans
        (by linarith [div_nonneg (le_max_right (p.2 - p.1) 0) zero_le_two])
    · exact (min_le_right _ _).trans
        (by linarith [div_nonneg (le_max_right (p.2 - p.1) 0) zero_le_two])

/-- Upper bound `tentFunction p t ≤ dist p (diagonalProj p)` by $L^\infty$ diagonal distance. -/
lemma tentFunction_le_dist_diagonalProj (p : ℝ × ℝ) (t : ℝ) :
    tentFunction p t ≤ dist p (diagonalProj p) := by
  refine (tentFunction_le_half_pos_lifespan p t).trans ?_
  rw [dist_diagonalProj]
  exact div_le_div_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) zero_le_two

private lemma max_zero_sub_max_zero_le (a b : ℝ) :
    max a 0 - max b 0 ≤ |a - b| := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [max_eq_left ha, max_eq_left hb]; exact le_abs_self _
  · push Not at hb
    rw [max_eq_left ha, max_eq_right hb.le, sub_zero]
    exact le_trans (by linarith) (le_abs_self (a - b))
  · push Not at ha
    rw [max_eq_right ha.le, max_eq_left hb, zero_sub]
    linarith [abs_nonneg (a - b)]
  · push Not at ha hb
    rw [max_eq_right ha.le, max_eq_right hb.le, sub_self]
    exact abs_nonneg _

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_sub_le_iff]
  exact ⟨max_zero_sub_max_zero_le a b, abs_sub_comm a b ▸ max_zero_sub_max_zero_le b a⟩

private lemma min_sub_min_le_max (a₁ b₁ a₂ b₂ : ℝ) :
    min a₁ b₁ - min a₂ b₂ ≤ max |a₁ - a₂| |b₁ - b₂| := by
  by_cases h : a₂ ≤ b₂
  · rw [min_eq_left h]
    exact (sub_le_sub_right (min_le_left a₁ b₁) a₂).trans
      ((le_abs_self _).trans (le_max_left _ _))
  · push Not at h
    rw [min_eq_right h.le]
    exact (sub_le_sub_right (min_le_right a₁ b₁) b₂).trans
      ((le_abs_self _).trans (le_max_right _ _))

private lemma abs_min_sub_min_le_max (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_sub_le_iff]
  refine ⟨min_sub_min_le_max a₁ b₁ a₂ b₂, ?_⟩
  rw [abs_sub_comm a₁ a₂, abs_sub_comm b₁ b₂]
  exact min_sub_min_le_max a₂ b₂ a₁ b₁

/-- `tentFunction p` is $1$-Lipschitz in the filtration parameter $t \in \mathbb{R}$. -/
theorem abs_tentFunction_sub_le_abs (p : ℝ × ℝ) (t₁ t₂ : ℝ) :
    |tentFunction p t₁ - tentFunction p t₂| ≤ |t₁ - t₂| := by
  rw [tentFunction_def, tentFunction_def]
  refine (abs_max_zero_sub_max_zero_le _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  have h1 : |(t₁ - p.1) - (t₂ - p.1)| = |t₁ - t₂| := by ring_nf
  have h2 : |(p.2 - t₁) - (p.2 - t₂)| = |t₁ - t₂| := by
    rw [show (p.2 - t₁) - (p.2 - t₂) = -(t₁ - t₂) by ring, abs_neg]
  rw [h1, h2, max_self]

/-- `tentFunction · t` is $1$-Lipschitz in the diagram point $p \in (\mathbb{R}^2, L^\infty)$. -/
theorem abs_tentFunction_sub_le_dist (p q : ℝ × ℝ) (t : ℝ) :
    |tentFunction p t - tentFunction q t| ≤ dist p q := by
  rw [tentFunction_def, tentFunction_def, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine (abs_max_zero_sub_max_zero_le _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  have h1 : |(t - p.1) - (t - q.1)| = |p.1 - q.1| := by
    rw [show (t - p.1) - (t - q.1) = -(p.1 - q.1) by ring, abs_neg]
  have h2 : |(p.2 - t) - (q.2 - t)| = |p.2 - q.2| := by ring_nf
  rw [h1, h2]

/-- Persistence landscape $\lambda_D : \mathbb{N} \times \mathbb{R} \to \mathbb{R}$ of a finite
persistence diagram $D : \iota \to \mathbb{R} \times \mathbb{R}$, defined as the supremum of all
$r \ge 0$ exceeded by at least $k + 1$ tent functions $\Lambda_{D(i)}(t)$ (0-indexed $k$-th
largest value, padded by $0$). -/
noncomputable def diagramLandscape [Fintype ι] (D : ι → ℝ × ℝ) (k : ℕ) (t : ℝ) : ℝ := by
  classical
  exact sSup {r : ℝ | 0 ≤ r ∧ k + 1 ≤ (Finset.univ.filter fun i ↦ r ≤ tentFunction (D i) t).card}

/-- Definitional unfolding of `diagramLandscape`. -/
lemma diagramLandscape_def [Fintype ι] (D : ι → ℝ × ℝ) (k : ℕ) (t : ℝ) :
    diagramLandscape D k t =
      sSup {r : ℝ | 0 ≤ r ∧
        k + 1 ≤ Nat.card {i : ι // r ≤ tentFunction (D i) t}} := by
  classical
  dsimp [diagramLandscape]
  congr 1 with r
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  rw [Nat.subtype_card (Finset.univ.filter fun i : ι ↦ r ≤ tentFunction (D i) t)
    (fun i ↦ by simp)]

private lemma bddAbove_landscapeLevelSet [Finite ι] (D : ι → ℝ × ℝ) (k : ℕ) (t : ℝ) :
    BddAbove
      {r : ℝ | 0 ≤ r ∧ k + 1 ≤ Nat.card {i : ι // r ≤ tentFunction (D i) t}} := by
  let _ := Fintype.ofFinite ι
  classical
  refine ⟨if h : (Finset.univ : Finset ι).Nonempty then
    Finset.univ.sup' h (fun i ↦ tentFunction (D i) t) else 0, ?_⟩
  rintro r ⟨_, hcard⟩
  rw [Nat.subtype_card (Finset.univ.filter fun i : ι ↦ r ≤ tentFunction (D i) t)
    (fun i ↦ by simp)] at hcard
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hcard)
  have hi' := (Finset.mem_filter.mp hi).2
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [dite_eq_left hne]
  exact hi'.trans (Finset.le_sup' (fun j ↦ tentFunction (D j) t) (Finset.mem_univ i))

/-- Nonnegativity of `diagramLandscape`. -/
lemma diagramLandscape_nonneg [Fintype ι] (D : ι → ℝ × ℝ) (k : ℕ) (t : ℝ) :
    0 ≤ diagramLandscape D k t := by
  rw [diagramLandscape_def]
  set S : Set ℝ :=
    {r : ℝ | 0 ≤ r ∧ k + 1 ≤ Nat.card {i : ι // r ≤ tentFunction (D i) t}}
  by_cases hS : S.Nonempty
  · obtain ⟨r, hr⟩ := hS
    exact hr.1.trans (le_csSup (bddAbove_landscapeLevelSet D k t) hr)
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]

/-- Monotonicity in layer index $k$: $\lambda_D(k + 1, t) \le \lambda_D(k, t)$. -/
theorem diagramLandscape_antitone_nat [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) :
    Antitone (fun k : ℕ ↦ diagramLandscape D k t) := by
  intro k₁ k₂ hk
  dsimp only
  rw [diagramLandscape_def, diagramLandscape_def]
  set S₂ : Set ℝ :=
    {r : ℝ | 0 ≤ r ∧ k₂ + 1 ≤ Nat.card {i : ι // r ≤ tentFunction (D i) t}}
  by_cases hS₂ : S₂.Nonempty
  · exact csSup_le hS₂ fun r ⟨hr0, hrcard⟩ ↦
      le_csSup (bddAbove_landscapeLevelSet D k₁ t) ⟨hr0, by omega⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hS₂, Real.sSup_empty, ← diagramLandscape_def]
    exact diagramLandscape_nonneg D k₁ t

/-- For $k \ge |\iota|$, `diagramLandscape D k t = 0`. -/
theorem diagramLandscape_eq_zero_of_card_le [Fintype ι] (D : ι → ℝ × ℝ) {k : ℕ}
    (hk : Fintype.card ι ≤ k) (t : ℝ) :
    diagramLandscape D k t = 0 := by
  classical
  rw [diagramLandscape_def]
  have hemp :
      {r : ℝ | 0 ≤ r ∧ k + 1 ≤ Nat.card {i : ι // r ≤ tentFunction (D i) t}} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro _
    rw [Nat.subtype_card (Finset.univ.filter fun i : ι ↦ r ≤ tentFunction (D i) t)
      (fun i ↦ by simp)]
    have hle : (Finset.univ.filter fun i ↦ r ≤ tentFunction (D i) t).card ≤ Fintype.card ι :=
      (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    omega
  rw [hemp, Real.sSup_empty]

/-- On an empty index type, `diagramLandscape` vanishes identically. -/
@[simp, grind =]
lemma diagramLandscape_of_isEmpty [Fintype ι] [IsEmpty ι]
    (D : ι → ℝ × ℝ) (k : ℕ) (t : ℝ) : diagramLandscape D k t = 0 :=
  diagramLandscape_eq_zero_of_card_le D (by simp) t

/-- Exact order-statistic characterization for positive thresholds $r > 0$:
$r \le \lambda_D(k, t)$ if and only if at least $k + 1$ bars have tent value $\ge r$ at $t$. -/
theorem le_diagramLandscape_iff_of_pos [Fintype ι] (D : ι → ℝ × ℝ) (k : ℕ) (t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    r ≤ diagramLandscape D k t ↔
      k + 1 ≤ (Finset.univ.filter fun i ↦ r ≤ tentFunction (D i) t).card := by
  classical
  rw [diagramLandscape_def]
  set S : Set ℝ :=
    {r' : ℝ | 0 ≤ r' ∧ k + 1 ≤ Nat.card {i : ι // r' ≤ tentFunction (D i) t}}
  constructor
  · intro hle
    have hS : S.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hle
      linarith
    by_contra hnot
    push Not at hnot
    let T_out := Finset.univ.filter fun i : ι ↦ tentFunction (D i) t < r
    let M : ℝ :=
      if hT : T_out.Nonempty then T_out.sup' hT (fun i ↦ tentFunction (D i) t) else 0
    have hM_lt : M < r := by
      dsimp only [M]
      split_ifs with hT
      · rw [Finset.sup'_lt_iff hT]
        intro i hi
        exact (Finset.mem_filter.mp hi).2
      · exact hr
    have hupper : ∀ r' ∈ S, r' ≤ M := by
      rintro r' ⟨_, hrcard⟩
      rw [Nat.subtype_card (Finset.univ.filter fun i : ι ↦ r' ≤ tentFunction (D i) t)
        (fun i ↦ by simp)] at hrcard
      by_contra hgt
      push Not at hgt
      have hsub : (Finset.univ.filter fun i : ι ↦ r' ≤ tentFunction (D i) t) ⊆
          (Finset.univ.filter fun i : ι ↦ r ≤ tentFunction (D i) t) := by
        intro i hi
        have hri := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        by_contra hlt_r
        push Not at hlt_r
        have hiT : i ∈ T_out := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt_r⟩
        have hleM : tentFunction (D i) t ≤ M := by
          dsimp only [M]; rw [dite_eq_left ⟨i, hiT⟩]
          exact Finset.le_sup' (fun j ↦ tentFunction (D j) t) hiT
        linarith
      have hle_card := Finset.card_le_card hsub
      omega
    have hsup_le : sSup S ≤ M := csSup_le hS hupper
    linarith
  · intro hcard
    refine le_csSup (bddAbove_landscapeLevelSet D k t) ⟨hr.le, ?_⟩
    rw [Nat.subtype_card (Finset.univ.filter fun i : ι ↦ r ≤ tentFunction (D i) t)
      (fun i ↦ by simp)]
    exact hcard

/-- Layer $0$ of `diagramLandscape` equals the pointwise supremum of `tentFunction (D i) t`. -/
theorem diagramLandscape_zero_eq_sup [Fintype ι] (D : ι → ℝ × ℝ) (t : ℝ) :
    diagramLandscape D 0 t =
      if h : (Finset.univ : Finset ι).Nonempty then
        Finset.univ.sup' h (fun i ↦ tentFunction (D i) t)
      else 0 := by
  split_ifs with hne
  · apply le_antisymm
    · by_cases hpos : 0 < diagramLandscape D 0 t
      · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
          ((le_diagramLandscape_iff_of_pos D 0 t hpos).mp le_rfl)
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hi' := Finset.mem_filter.mp (hSsub hi)
        exact hi'.2.trans (Finset.le_sup' (fun j ↦ tentFunction (D j) t) (Finset.mem_univ i))
      · push Not at hpos
        obtain ⟨i⟩ := hne
        exact hpos.trans ((tentFunction_nonneg (D i) t).trans
          (Finset.le_sup' (fun j ↦ tentFunction (D j) t) (Finset.mem_univ i)))
    · rw [Finset.sup'_le_iff]
      intro i _
      by_cases hpos : 0 < tentFunction (D i) t
      · rw [le_diagramLandscape_iff_of_pos D 0 t hpos]
        exact Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
      · push Not at hpos
        exact hpos.trans (diagramLandscape_nonneg D 0 t)
  · have hemp : IsEmpty ι := ⟨fun i ↦ hne ⟨i, Finset.mem_univ i⟩⟩
    exact diagramLandscape_eq_zero_of_card_le D (by simp) t

/-- `diagramLandscape D k` is $1$-Lipschitz in $t \in \mathbb{R}$. -/
theorem abs_diagramLandscape_sub_le_abs [Fintype ι] (D : ι → ℝ × ℝ) (k : ℕ) (t₁ t₂ : ℝ) :
    |diagramLandscape D k t₁ - diagramLandscape D k t₂| ≤ |t₁ - t₂| := by
  suffices h : ∀ s₁ s₂ : ℝ, diagramLandscape D k s₁ ≤ diagramLandscape D k s₂ + |s₁ - s₂| by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [h t₁ t₂], by linarith [abs_sub_comm t₁ t₂, h t₂ t₁]⟩
  intro s₁ s₂
  by_cases hle : diagramLandscape D k s₁ ≤ |s₁ - s₂|
  · linarith [diagramLandscape_nonneg D k s₂]
  · push Not at hle
    have hpos : 0 < diagramLandscape D k s₁ := lt_of_le_of_lt (abs_nonneg _) hle
    have hpos' : 0 < diagramLandscape D k s₁ - |s₁ - s₂| := sub_pos.mpr hle
    have hcard := (le_diagramLandscape_iff_of_pos D k s₁ hpos).mp le_rfl
    rw [← sub_le_iff_le_add, le_diagramLandscape_iff_of_pos D k s₂ hpos']
    refine hcard.trans (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hlip := abs_tentFunction_sub_le_abs (D i) s₁ s₂
    linarith [(le_abs_self _).trans hlip]

/-- Diagrams with identical off-diagonal multisets have identical persistence landscapes. -/
theorem diagramLandscape_congr_of_offDiagMultiset_eq [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ}
    (h : offDiagMultiset D₁ = offDiagMultiset D₂) (k : ℕ) (t : ℝ) :
    diagramLandscape D₁ k t = diagramLandscape D₂ k t := by
  classical
  have hcard_eq : ∀ r : ℝ, 0 < r →
      (Finset.univ.filter fun i ↦ r ≤ tentFunction (D₁ i) t).card =
        (Finset.univ.filter fun j ↦ r ≤ tentFunction (D₂ j) t).card := by
    intro r hr
    have h1 : (Finset.univ.filter fun i ↦ r ≤ tentFunction (D₁ i) t).card =
        Multiset.card ((offDiagMultiset D₁).filter fun p ↦ r ≤ tentFunction p t) := by
      rw [Finset.card_def, offDiagMultiset_def, Multiset.filter_filter,
        Multiset.filter_map, Multiset.card_map]
      congr 1
      refine Multiset.filter_congr fun i _ ↦ ?_
      refine ⟨fun hri ↦ ⟨hri, fun heq ↦ ?_⟩, And.left⟩
      have h0 := tentFunction_le_half_pos_lifespan (D₁ i) t
      rw [heq, sub_self, max_self, zero_div] at h0
      exact not_lt_of_ge (hri.trans h0) hr
    have h2 : (Finset.univ.filter fun j ↦ r ≤ tentFunction (D₂ j) t).card =
        Multiset.card ((offDiagMultiset D₂).filter fun p ↦ r ≤ tentFunction p t) := by
      rw [Finset.card_def, offDiagMultiset_def, Multiset.filter_filter,
        Multiset.filter_map, Multiset.card_map]
      congr 1
      refine Multiset.filter_congr fun j _ ↦ ?_
      refine ⟨fun hrj ↦ ⟨hrj, fun heq ↦ ?_⟩, And.left⟩
      have h0 := tentFunction_le_half_pos_lifespan (D₂ j) t
      rw [heq, sub_self, max_self, zero_div] at h0
      exact not_lt_of_ge (hrj.trans h0) hr
    rw [h1, h2, h]
  apply le_antisymm
  · by_cases hpos : 0 < diagramLandscape D₁ k t
    · rw [le_diagramLandscape_iff_of_pos D₂ k t hpos, ← hcard_eq _ hpos]
      exact (le_diagramLandscape_iff_of_pos D₁ k t hpos).mp le_rfl
    · push Not at hpos; exact hpos.trans (diagramLandscape_nonneg D₂ k t)
  · by_cases hpos : 0 < diagramLandscape D₂ k t
    · rw [le_diagramLandscape_iff_of_pos D₁ k t hpos, hcard_eq _ hpos]
      exact (le_diagramLandscape_iff_of_pos D₂ k t hpos).mp le_rfl
    · push Not at hpos; exact hpos.trans (diagramLandscape_nonneg D₁ k t)

/-! ### Landscape norms, landscape distances, and Bubenik's stability theorems -/

/-- Landscape $\infty$-norm $\|\lambda_D\|_\infty = \sup_{k \in \mathbb{N}, t \in \mathbb{R}}
\lambda_D(k, t)$ of a finite persistence diagram $D : \iota \to \mathbb{R} \times \mathbb{R}$. -/
noncomputable def landscapeSupNorm [Fintype ι] (D : ι → ℝ × ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    Finset.univ.sup' h (fun i ↦ max ((D i).2 - (D i).1) 0 / 2)
  else 0

/-- Definitional unfolding of `landscapeSupNorm`. -/
lemma landscapeSupNorm_def [Fintype ι] (D : ι → ℝ × ℝ) :
    landscapeSupNorm D =
      if h : (Finset.univ : Finset ι).Nonempty then
        Finset.univ.sup' h (fun i ↦ max ((D i).2 - (D i).1) 0 / 2)
      else 0 := by rfl

/-- On an empty index type, `landscapeSupNorm` evaluates to $0$. -/
@[simp, grind =]
lemma landscapeSupNorm_of_isEmpty [Fintype ι] [IsEmpty ι] (D : ι → ℝ × ℝ) :
    landscapeSupNorm D = 0 := by simp [landscapeSupNorm_def]

/-- Nonnegativity of `landscapeSupNorm`. -/
lemma landscapeSupNorm_nonneg [Fintype ι] (D : ι → ℝ × ℝ) : 0 ≤ landscapeSupNorm D := by
  rw [landscapeSupNorm_def]
  split_ifs with hne
  · obtain ⟨i⟩ := hne
    exact (div_nonneg (le_max_right _ _) zero_le_two).trans
      (Finset.le_sup' (fun j ↦ max ((D j).2 - (D j).1) 0 / 2) (Finset.mem_univ i))
  · exact le_rfl

/-- Pointwise bound $\lambda_D(k, t) \le \|\lambda_D\|_\infty$. -/
theorem diagramLandscape_le_landscapeSupNorm [Fintype ι] (D : ι → ℝ × ℝ) (k : ℕ) (t : ℝ) :
    diagramLandscape D k t ≤ landscapeSupNorm D := by
  have hk0 : diagramLandscape D k t ≤ diagramLandscape D 0 t :=
    diagramLandscape_antitone_nat D t (Nat.zero_le k)
  refine hk0.trans ?_
  rw [diagramLandscape_zero_eq_sup, landscapeSupNorm_def]
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    intro i _
    exact (tentFunction_le_half_pos_lifespan (D i) t).trans
      (Finset.le_sup' (fun j ↦ max ((D j).2 - (D j).1) 0 / 2) (Finset.mem_univ i))
  · exact le_rfl

/-- Every bar $(b_i, d_i)$ satisfies $\max(d_i - b_i, 0)/2 \le \|\lambda_D\|_\infty$, realized by
$\lambda_D(0, (b_i + d_i)/2)$. -/
theorem half_pos_lifespan_le_diagramLandscape_zero [Fintype ι] (D : ι → ℝ × ℝ) (i : ι) :
    max ((D i).2 - (D i).1) 0 / 2 ≤ diagramLandscape D 0 (((D i).1 + (D i).2) / 2) := by
  by_cases hp : IsBirthDeathPair (D i)
  · rw [max_eq_left (sub_nonneg.mpr hp), ← tentFunction_midpoint hp,
      diagramLandscape_zero_eq_sup]
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
    rw [dite_eq_left hne]
    exact Finset.le_sup' (fun j ↦ tentFunction (D j) (((D i).1 + (D i).2) / 2))
      (Finset.mem_univ i)
  · rw [isBirthDeathPair_iff, not_le] at hp
    rw [max_eq_right (sub_nonpos.mpr hp.le), zero_div]
    exact diagramLandscape_nonneg D 0 _

/-- Variational supremum characterization:
$\|\lambda_D\|_\infty = \sup \{ \lambda_D(k, t) \mid k \in \mathbb{N},\, t \in \mathbb{R} \}$. -/
theorem landscapeSupNorm_eq_sSup [Fintype ι] (D : ι → ℝ × ℝ) :
    landscapeSupNorm D = sSup {r : ℝ | ∃ (k : ℕ) (t : ℝ), diagramLandscape D k t = r} := by
  set S : Set ℝ := {r : ℝ | ∃ (k : ℕ) (t : ℝ), diagramLandscape D k t = r}
  have hne : S.Nonempty := ⟨diagramLandscape D 0 0, 0, 0, rfl⟩
  have hbdd : BddAbove S :=
    ⟨landscapeSupNorm D, by
      rintro _ ⟨k, t, rfl⟩; exact diagramLandscape_le_landscapeSupNorm D k t⟩
  apply le_antisymm
  · rw [landscapeSupNorm_def]
    split_ifs with hneι
    · rw [Finset.sup'_le_iff]
      intro i _
      exact (half_pos_lifespan_le_diagramLandscape_zero D i).trans
        (le_csSup hbdd ⟨0, ((D i).1 + (D i).2) / 2, rfl⟩)
    · exact (diagramLandscape_nonneg D 0 0).trans (le_csSup hbdd ⟨0, 0, rfl⟩)
  · exact csSup_le hne
      (by rintro _ ⟨k, t, rfl⟩; exact diagramLandscape_le_landscapeSupNorm D k t)

/-- **Bubenik's Supremum-Norm Identity (Proposition 5)**: $2\|\lambda_D\|_\infty$ equals the
maximum positive bar length $\max_i (d_i - b_i)_+$ in the persistence diagram $D$. -/
theorem two_mul_landscapeSupNorm_eq [Fintype ι] (D : ι → ℝ × ℝ) :
    2 * landscapeSupNorm D =
      if h : (Finset.univ : Finset ι).Nonempty then
        Finset.univ.sup' h (fun i ↦ max ((D i).2 - (D i).1) 0)
      else 0 := by
  rw [landscapeSupNorm_def]
  split_ifs with hne
  · apply le_antisymm
    · have hle : Finset.univ.sup' hne (fun i ↦ max ((D i).2 - (D i).1) 0 / 2) ≤
          Finset.univ.sup' hne (fun i ↦ max ((D i).2 - (D i).1) 0) / 2 := by
        rw [Finset.sup'_le_iff]
        intro i _
        exact div_le_div_of_nonneg_right
          (Finset.le_sup' (fun j ↦ max ((D j).2 - (D j).1) 0) (Finset.mem_univ i)) zero_le_two
      linarith
    · rw [Finset.sup'_le_iff]
      intro i _
      have hi := Finset.le_sup' (fun j ↦ max ((D j).2 - (D j).1) 0 / 2) (Finset.mem_univ i)
      linarith
  · ring

/-- Layer $p$-norm $\|\lambda_{D,k}\|_p = (\int_{\mathbb{R}} |\lambda_D(k, t)|^p\,dt)^{1/p}$ for
$1 \le p < \infty$. -/
noncomputable def landscapeLayerLpNorm [Fintype ι] (D : ι → ℝ × ℝ) (p : ℝ) (k : ℕ) : ℝ :=
  (∫ t : ℝ, |diagramLandscape D k t| ^ p) ^ (1 / p)

/-- Definitional unfolding of `landscapeLayerLpNorm`. -/
lemma landscapeLayerLpNorm_def [Fintype ι] (D : ι → ℝ × ℝ) (p : ℝ) (k : ℕ) :
    landscapeLayerLpNorm D p k = (∫ t : ℝ, |diagramLandscape D k t| ^ p) ^ (1 / p) := by rfl

/-- Nonnegativity of `landscapeLayerLpNorm`. -/
lemma landscapeLayerLpNorm_nonneg [Fintype ι] (D : ι → ℝ × ℝ) (p : ℝ) (k : ℕ) :
    0 ≤ landscapeLayerLpNorm D p k :=
  Real.rpow_nonneg (MeasureTheory.integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- For `0 < p` and $k \ge |\iota|$, the layer $p$-norm vanishes. -/
theorem landscapeLayerLpNorm_eq_zero_of_card_le [Fintype ι] (D : ι → ℝ × ℝ) {p : ℝ} (hp : 0 < p)
    {k : ℕ} (hk : Fintype.card ι ≤ k) :
    landscapeLayerLpNorm D p k = 0 := by
  rw [landscapeLayerLpNorm_def]
  simp [diagramLandscape_eq_zero_of_card_le D hk, Real.zero_rpow hp.ne',
    Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Landscape $p$-norm $\|\lambda_D\|_p = \sum_{k=0}^{|\iota|-1} \|\lambda_{D,k}\|_p$ for
$1 \le p < \infty$. -/
noncomputable def landscapeLpNorm [Fintype ι] (D : ι → ℝ × ℝ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (Fintype.card ι), landscapeLayerLpNorm D p k

/-- Definitional unfolding of `landscapeLpNorm`. -/
lemma landscapeLpNorm_def [Fintype ι] (D : ι → ℝ × ℝ) (p : ℝ) :
    landscapeLpNorm D p =
      ∑ k ∈ Finset.range (Fintype.card ι), landscapeLayerLpNorm D p k := by rfl

/-- On an empty index type, `landscapeLpNorm` evaluates to $0$. -/
@[simp, grind =]
lemma landscapeLpNorm_of_isEmpty [Fintype ι] [IsEmpty ι] (D : ι → ℝ × ℝ) (p : ℝ) :
    landscapeLpNorm D p = 0 := by simp [landscapeLpNorm_def]

/-- Summability of `landscapeLayerLpNorm D p` over $k \in \mathbb{N}$ for `0 < p`. -/
theorem summable_landscapeLayerLpNorm [Fintype ι] (D : ι → ℝ × ℝ) {p : ℝ} (hp : 0 < p) :
    Summable (landscapeLayerLpNorm D p) := by
  refine summable_of_ne_finset_zero (s := Finset.range (Fintype.card ι)) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact landscapeLayerLpNorm_eq_zero_of_card_le D hp hk

/-- Equivalence between `landscapeLpNorm D p` and the infinite series
$\sum_{k=0}^\infty \|\lambda_{D,k}\|_p$ for `0 < p`. -/
theorem tsum_landscapeLayerLpNorm_eq [Fintype ι] (D : ι → ℝ × ℝ) {p : ℝ} (hp : 0 < p) :
    (∑' k : ℕ, landscapeLayerLpNorm D p k) = landscapeLpNorm D p := by
  rw [tsum_eq_sum (s := Finset.range (Fintype.card ι)), landscapeLpNorm_def]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  exact landscapeLayerLpNorm_eq_zero_of_card_le D hp hk

/-- $p$-landscape distance $\Lambda_p(D_1, D_2) = \|\lambda_{D_1} - \lambda_{D_2}\|_p$ for
$1 \le p < \infty$. -/
noncomputable def landscapeLpDist [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (max (Fintype.card ι₁) (Fintype.card ι₂)),
    (∫ t : ℝ, |diagramLandscape D₁ k t - diagramLandscape D₂ k t| ^ p) ^ (1 / p)

/-- Definitional unfolding of `landscapeLpDist`. -/
lemma landscapeLpDist_def [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (p : ℝ) :
    landscapeLpDist D₁ D₂ p =
      ∑ k ∈ Finset.range (max (Fintype.card ι₁) (Fintype.card ι₂)),
        (∫ t : ℝ,
          |diagramLandscape D₁ k t - diagramLandscape D₂ k t| ^ p) ^ (1 / p) := by rfl

/-- On empty index types, `landscapeLpDist` evaluates to $0$. -/
@[simp, grind =]
lemma landscapeLpDist_of_isEmpty [Fintype ι₁] [Fintype ι₂] [IsEmpty ι₁] [IsEmpty ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (p : ℝ) :
    landscapeLpDist D₁ D₂ p = 0 := by simp [landscapeLpDist_def]

/-- $\infty$-landscape distance $\Lambda_\infty(D_1, D_2) = \|\lambda_{D_1} - \lambda_{D_2}\|_\infty
= \sup_{k \in \mathbb{N}, t \in \mathbb{R}} |\lambda_{D_1}(k, t) - \lambda_{D_2}(k, t)|$. -/
noncomputable def landscapeSupDist [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (k : ℕ) (t : ℝ), |diagramLandscape D₁ k t - diagramLandscape D₂ k t| = r}

/-- Definitional unfolding of `landscapeSupDist`. -/
lemma landscapeSupDist_def [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    landscapeSupDist D₁ D₂ =
      sSup {r : ℝ | ∃ (k : ℕ) (t : ℝ),
        |diagramLandscape D₁ k t - diagramLandscape D₂ k t| = r} := by rfl

/-- Reflexivity of `landscapeSupDist`: $\Lambda_\infty(D, D) = 0$. -/
@[simp, grind =]
lemma landscapeSupDist_self [Fintype ι] (D : ι → ℝ × ℝ) :
    landscapeSupDist D D = 0 := by
  simp [landscapeSupDist_def]

private lemma diagramLandscape_le_add_linftyBottleneckDist
    {α β : Type*} [Fintype α] [Fintype β]
    (A : α → ℝ × ℝ) (B : β → ℝ × ℝ) (k : ℕ) (t : ℝ) :
    diagramLandscape A k t ≤ diagramLandscape B k t + linftyBottleneckDist A B := by
  set δ := linftyBottleneckDist A B
  have hδ : 0 ≤ δ := linftyBottleneckDist_nonneg A B
  by_cases hle : diagramLandscape A k t ≤ δ
  · linarith [diagramLandscape_nonneg B k t]
  · push Not at hle
    have hpos : 0 < diagramLandscape A k t := lt_of_le_of_lt hδ hle
    have hpos' : 0 < diagramLandscape A k t - δ := sub_pos.mpr hle
    have hcard := (le_diagramLandscape_iff_of_pos A k t hpos).mp le_rfl
    obtain ⟨m, hm⟩ := exists_pequiv_linftyMatchingCost_eq A B
    rcases (linftyMatchingCost_le_iff A B m δ).mp hm.le with ⟨_, hL, _⟩
    rw [← sub_le_iff_le_add, le_diagramLandscape_iff_of_pos B k t hpos']
    let S := Finset.univ.filter fun i : α ↦ diagramLandscape A k t ≤ tentFunction (A i) t
    have hS_defined : ∀ i ∈ S, ∃ j : β, m i = some j ∧
        diagramLandscape A k t - δ ≤ tentFunction (B j) t := by
      intro i hi
      have hAi : diagramLandscape A k t ≤ tentFunction (A i) t :=
        (Finset.mem_filter.mp hi).2
      rcases hmi : m i with _ | j
      · have hcost := hL i
        rw [linftyMatchingLeftCost_of_eq_none _ _ _ hmi] at hcost
        have hdiag := tentFunction_le_dist_diagonalProj (A i) t
        linarith
      · refine ⟨j, rfl, ?_⟩
        have hcost := hL i
        rw [linftyMatchingLeftCost_of_eq_some _ _ _ hmi] at hcost
        have hlip := abs_tentFunction_sub_le_dist (A i) (B j) t
        linarith [(le_abs_self _).trans hlip]
    classical
    choose f hf using hS_defined
    let T : Finset β := S.attach.image fun x ↦ f x.1 x.2
    have hinj : Set.InjOn (fun x : {i : α // i ∈ S} ↦ f x.1 x.2) ↑S.attach := by
      intro x _ y _ hxy
      dsimp only at hxy
      apply Subtype.ext
      have h1 : m x.1 = some (f y.1 y.2) := by
        rw [← hxy]; exact (hf x.1 x.2).1
      have h2 : m y.1 = some (f y.1 y.2) := (hf y.1 y.2).1
      exact m.inj h1 h2
    have hT_card : S.card = T.card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
    have hT_sub : T ⊆ Finset.univ.filter fun j : β ↦
        diagramLandscape A k t - δ ≤ tentFunction (B j) t := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨x, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf x.1 x.2).2⟩
    exact hcard.trans (hT_card.le.trans (Finset.card_le_card hT_sub))

/-- Pointwise $\infty$-landscape stability: for every $k \in \mathbb{N}$ and $t \in \mathbb{R}$,
$|\lambda_{D_1}(k, t) - \lambda_{D_2}(k, t)| \le d_{B,\infty}(D_1, D_2)$. -/
theorem abs_diagramLandscape_sub_le_linftyBottleneckDist [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (k : ℕ) (t : ℝ) :
    |diagramLandscape D₁ k t - diagramLandscape D₂ k t| ≤ linftyBottleneckDist D₁ D₂ := by
  rw [abs_sub_le_iff]
  exact ⟨by linarith [diagramLandscape_le_add_linftyBottleneckDist D₁ D₂ k t],
    by linarith [linftyBottleneckDist_comm D₁ D₂,
      diagramLandscape_le_add_linftyBottleneckDist D₂ D₁ k t]⟩

/-- Nonnegativity of `landscapeSupDist`. -/
lemma landscapeSupDist_nonneg [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : 0 ≤ landscapeSupDist D₁ D₂ := by
  rw [landscapeSupDist_def]
  set S : Set ℝ :=
    {r : ℝ | ∃ (k : ℕ) (t : ℝ), |diagramLandscape D₁ k t - diagramLandscape D₂ k t| = r}
  have hbdd : BddAbove S :=
    ⟨linftyBottleneckDist D₁ D₂, by
      rintro _ ⟨k, t, rfl⟩
      exact abs_diagramLandscape_sub_le_linftyBottleneckDist D₁ D₂ k t⟩
  exact (abs_nonneg _).trans
    (le_csSup hbdd ⟨0, 0, rfl⟩)

/-- **Bubenik's $\infty$-Landscape Stability Theorem (Theorem 13)**:
$\Lambda_\infty(D_1, D_2) = \|\lambda_{D_1} - \lambda_{D_2}\|_\infty \le d_{B,\infty}(D_1, D_2)$. -/
theorem landscapeSupDist_le_linftyBottleneckDist [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    landscapeSupDist D₁ D₂ ≤ linftyBottleneckDist D₁ D₂ := by
  rw [landscapeSupDist_def]
  set S : Set ℝ :=
    {r : ℝ | ∃ (k : ℕ) (t : ℝ), |diagramLandscape D₁ k t - diagramLandscape D₂ k t| = r}
  have hne : S.Nonempty :=
    ⟨|diagramLandscape D₁ 0 0 - diagramLandscape D₂ 0 0|, 0, 0, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨k, t, rfl⟩
  exact abs_diagramLandscape_sub_le_linftyBottleneckDist D₁ D₂ k t

private lemma landscapeSupNorm_le_add_linftyBottleneckDist
    {α β : Type*} [Fintype α] [Fintype β]
    (A : α → ℝ × ℝ) (B : β → ℝ × ℝ) :
    landscapeSupNorm A ≤ landscapeSupNorm B + linftyBottleneckDist A B := by
  rw [landscapeSupNorm_eq_sSup]
  set S : Set ℝ := {r : ℝ | ∃ (k : ℕ) (t : ℝ), diagramLandscape A k t = r}
  have hne : S.Nonempty := ⟨diagramLandscape A 0 0, 0, 0, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨k, t, rfl⟩
  have h1 := abs_diagramLandscape_sub_le_linftyBottleneckDist A B k t
  have h2 := diagramLandscape_le_landscapeSupNorm B k t
  linarith [(le_abs_self _).trans h1]

/-- $1$-Lipschitz stability of `landscapeSupNorm` with respect to `linftyBottleneckDist`:
$|\|\lambda_{D_1}\|_\infty - \|\lambda_{D_2}\|_\infty| \le d_{B,\infty}(D_1, D_2)$. -/
theorem abs_landscapeSupNorm_sub_le_linftyBottleneckDist [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    |landscapeSupNorm D₁ - landscapeSupNorm D₂| ≤ linftyBottleneckDist D₁ D₂ := by
  rw [abs_sub_le_iff]
  exact ⟨by linarith [landscapeSupNorm_le_add_linftyBottleneckDist D₁ D₂],
    by linarith [linftyBottleneckDist_comm D₁ D₂,
      landscapeSupNorm_le_add_linftyBottleneckDist D₂ D₁]⟩

end PersistenceLandscape

end AlgebraicTopology

end

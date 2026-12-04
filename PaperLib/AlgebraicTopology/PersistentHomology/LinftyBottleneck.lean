module

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace

/-!
# $L^\infty$ Diagonal-Padded Bottleneck Distance and Diagram Space $\mathcal{D}_\infty$

This module develops the diagonal-padded $L^\infty$ bottleneck distance `linftyBottleneckDist` on
finite planar persistence diagrams and constructs the quotient metric space $\mathcal{D}_\infty$
(`AlgebraicTopology.DiagramSpace`) of finite planar diagrams modulo zero $L^\infty$ bottleneck
distance, establishing equivalence with `IsDiagBottleneckMatched`, $2$-equivalence with the
planar $\ell_1$ bottleneck distance `planarBottleneckDist`, exact off-diagonal multiset
characterization, reindexing and diagonal-padding invariance, and $1$-Lipschitz continuity of the
diagram quotient map.

## Main declarations

- `AlgebraicTopology.linftyMatchingLeftCost`, `AlgebraicTopology.linftyMatchingRightCost`,
  `AlgebraicTopology.linftyMatchingCost`, `AlgebraicTopology.linftyBottleneckDist`: $L^\infty$
  diagonal-padded matching costs and bottleneck distance on finite planar persistence diagrams.
- `AlgebraicTopology.linftyBottleneckDist_le_iff`,
  `AlgebraicTopology.linftyBottleneckDist_le_planarBottleneckDist`,
  `AlgebraicTopology.planarBottleneckDist_le_two_mul_linftyBottleneckDist`,
  `AlgebraicTopology.linftyBottleneckDist_eq_zero_iff_offDiagMultiset_eq`: characterization via
  `IsDiagBottleneckMatched`, comparison with `planarBottleneckDist`, and zero-distance invariant.
- `AlgebraicTopology.instSetoidRawPlanarDiagramLinfty`, `AlgebraicTopology.DiagramSpace`,
  `AlgebraicTopology.DiagramSpace.ofFamily`, `AlgebraicTopology.DiagramSpace.instMetricSpace`,
  `AlgebraicTopology.DiagramSpace.instNontrivial`, `AlgebraicTopology.DiagramSpace.dist_ofFamily`,
  `AlgebraicTopology.DiagramSpace.offDiagMultiset`,
  `AlgebraicTopology.DiagramSpace.lipschitzWith_ofFamily`: quotient metric space
  $\mathcal{D}_\infty$ and its off-diagonal multiset and Lipschitz properties.
-/

public section

namespace AlgebraicTopology

/-! ### $L^\infty$ diagonal-padded bottleneck distance -/

section LinftyBottleneck

variable {ι ι₁ ι₂ ι₃ κ : Type*}

/-- Left index $L^\infty$ matching cost of $i \in \iota_1$ under $m : \iota_1 \simeq. \iota_2$,
equal to $\mathrm{dist}(D_1(i), D_2(j))$ when $m(i) = \mathrm{some}\,j$ and
$\mathrm{dist}(D_1(i), \pi_\Delta(D_1(i)))$ when $m(i) = \mathrm{none}$. -/
noncomputable def linftyMatchingLeftCost (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) (i : ι₁) : ℝ :=
  match m i with
  | some j => dist (D₁ i) (D₂ j)
  | none => dist (D₁ i) (diagonalProj (D₁ i))

/-- Definitional unfolding of `linftyMatchingLeftCost`. -/
lemma linftyMatchingLeftCost_def (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) (i : ι₁) :
    linftyMatchingLeftCost D₁ D₂ m i =
      match m i with
      | some j => dist (D₁ i) (D₂ j)
      | none => dist (D₁ i) (diagonalProj (D₁ i)) := by rfl

/-- Evaluation of `linftyMatchingLeftCost` when `m i = some j`. -/
lemma linftyMatchingLeftCost_of_eq_some (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {i : ι₁} {j : ι₂} (h : m i = some j) :
    linftyMatchingLeftCost D₁ D₂ m i = dist (D₁ i) (D₂ j) := by
  simp [linftyMatchingLeftCost_def, h]

/-- Evaluation of `linftyMatchingLeftCost` when `m i = none`. -/
@[simp, grind =]
lemma linftyMatchingLeftCost_of_eq_none (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {i : ι₁} (h : m i = none) :
    linftyMatchingLeftCost D₁ D₂ m i = dist (D₁ i) (diagonalProj (D₁ i)) := by
  simp [linftyMatchingLeftCost_def, h]

/-- Nonnegativity of `linftyMatchingLeftCost`. -/
lemma linftyMatchingLeftCost_nonneg (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    (i : ι₁) : 0 ≤ linftyMatchingLeftCost D₁ D₂ m i := by
  rcases h : m i with _ | j
  · rw [linftyMatchingLeftCost_of_eq_none _ _ _ h]; exact dist_nonneg
  · rw [linftyMatchingLeftCost_of_eq_some _ _ _ h]; exact dist_nonneg

/-- Right index $L^\infty$ matching cost of $j \in \iota_2$ under $m : \iota_1 \simeq. \iota_2$,
equal to $\mathrm{dist}(D_1(i), D_2(j))$ when $m^{-1}(j) = \mathrm{some}\,i$ and
$\mathrm{dist}(D_2(j), \pi_\Delta(D_2(j)))$ when $m^{-1}(j) = \mathrm{none}$. -/
noncomputable def linftyMatchingRightCost (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) (j : ι₂) : ℝ :=
  match m.symm j with
  | some i => dist (D₁ i) (D₂ j)
  | none => dist (D₂ j) (diagonalProj (D₂ j))

/-- Definitional unfolding of `linftyMatchingRightCost`. -/
lemma linftyMatchingRightCost_def (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) (j : ι₂) :
    linftyMatchingRightCost D₁ D₂ m j =
      match m.symm j with
      | some i => dist (D₁ i) (D₂ j)
      | none => dist (D₂ j) (diagonalProj (D₂ j)) := by rfl

/-- Evaluation of `linftyMatchingRightCost` when `m.symm j = some i`. -/
lemma linftyMatchingRightCost_of_symm_eq_some (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) {j : ι₂} {i : ι₁} (h : m.symm j = some i) :
    linftyMatchingRightCost D₁ D₂ m j = dist (D₁ i) (D₂ j) := by
  simp [linftyMatchingRightCost_def, h]

/-- Evaluation of `linftyMatchingRightCost` when `m.symm j = none`. -/
@[simp, grind =]
lemma linftyMatchingRightCost_of_symm_eq_none (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) {j : ι₂} (h : m.symm j = none) :
    linftyMatchingRightCost D₁ D₂ m j = dist (D₂ j) (diagonalProj (D₂ j)) := by
  simp [linftyMatchingRightCost_def, h]

/-- Duality between `linftyMatchingRightCost` on `m` and `linftyMatchingLeftCost` on `m.symm`. -/
lemma linftyMatchingRightCost_eq_leftCost_symm (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) (j : ι₂) :
    linftyMatchingRightCost D₁ D₂ m j = linftyMatchingLeftCost D₂ D₁ m.symm j := by
  rcases h : m.symm j with _ | i
  · rw [linftyMatchingRightCost_of_symm_eq_none _ _ _ h,
      linftyMatchingLeftCost_of_eq_none _ _ _ h]
  · rw [linftyMatchingRightCost_of_symm_eq_some _ _ _ h,
      linftyMatchingLeftCost_of_eq_some _ _ _ h, dist_comm]

/-- Nonnegativity of `linftyMatchingRightCost`. -/
lemma linftyMatchingRightCost_nonneg (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    (j : ι₂) : 0 ≤ linftyMatchingRightCost D₁ D₂ m j := by
  rw [linftyMatchingRightCost_eq_leftCost_symm]
  exact linftyMatchingLeftCost_nonneg D₂ D₁ m.symm j

/-- Total diagonal-padded $L^\infty$ matching cost of $m : \iota_1 \simeq. \iota_2$, taking value
$0$ on empty index factors. -/
noncomputable def linftyMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) : ℝ :=
  max
    (if h₁ : (Finset.univ : Finset ι₁).Nonempty then
      Finset.univ.sup' h₁ (linftyMatchingLeftCost D₁ D₂ m) else 0)
    (if h₂ : (Finset.univ : Finset ι₂).Nonempty then
      Finset.univ.sup' h₂ (linftyMatchingRightCost D₁ D₂ m) else 0)

/-- Definitional unfolding of `linftyMatchingCost`. -/
lemma linftyMatchingCost_def [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    linftyMatchingCost D₁ D₂ m =
      max
        (if h₁ : (Finset.univ : Finset ι₁).Nonempty then
          Finset.univ.sup' h₁ (linftyMatchingLeftCost D₁ D₂ m) else 0)
        (if h₂ : (Finset.univ : Finset ι₂).Nonempty then
          Finset.univ.sup' h₂ (linftyMatchingRightCost D₁ D₂ m) else 0) := by rfl

/-- On empty left and right index types, `linftyMatchingCost` evaluates to $0$. -/
@[simp, grind =]
lemma linftyMatchingCost_of_isEmpty [Fintype ι₁] [Fintype ι₂] [IsEmpty ι₁] [IsEmpty ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    linftyMatchingCost D₁ D₂ m = 0 := by simp [linftyMatchingCost_def]

/-- Every left index $L^\infty$ cost is bounded above by `linftyMatchingCost`. -/
lemma linftyMatchingLeftCost_le_linftyMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (i : ι₁) :
    linftyMatchingLeftCost D₁ D₂ m i ≤ linftyMatchingCost D₁ D₂ m := by
  have hne : (Finset.univ : Finset ι₁).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [linftyMatchingCost_def, dite_eq_left hne]
  exact (Finset.le_sup' (linftyMatchingLeftCost D₁ D₂ m) (Finset.mem_univ i)).trans
    (le_max_left _ _)

/-- Every right index $L^\infty$ cost is bounded above by `linftyMatchingCost`. -/
lemma linftyMatchingRightCost_le_linftyMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (j : ι₂) :
    linftyMatchingRightCost D₁ D₂ m j ≤ linftyMatchingCost D₁ D₂ m := by
  have hne : (Finset.univ : Finset ι₂).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [linftyMatchingCost_def, dite_eq_left hne]
  exact (Finset.le_sup' (linftyMatchingRightCost D₁ D₂ m) (Finset.mem_univ j)).trans
    (le_max_right _ _)

/-- Nonnegativity of `linftyMatchingCost`. -/
lemma linftyMatchingCost_nonneg [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    0 ≤ linftyMatchingCost D₁ D₂ m := by
  rw [linftyMatchingCost_def]
  by_cases h₁ : (Finset.univ : Finset ι₁).Nonempty
  · obtain ⟨i, hi⟩ := h₁
    rw [dite_eq_left ⟨i, hi⟩]
    exact ((linftyMatchingLeftCost_nonneg D₁ D₂ m i).trans
      (Finset.le_sup' (linftyMatchingLeftCost D₁ D₂ m) hi)).trans (le_max_left _ _)
  · rw [dite_eq_right h₁]; exact le_max_left _ _

/-- Exact upper-bound characterization of `linftyMatchingCost` across all finite index types. -/
@[grind =]
theorem linftyMatchingCost_le_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (δ : ℝ) :
    linftyMatchingCost D₁ D₂ m ≤ δ ↔
      0 ≤ δ ∧ (∀ i : ι₁, linftyMatchingLeftCost D₁ D₂ m i ≤ δ) ∧
        (∀ j : ι₂, linftyMatchingRightCost D₁ D₂ m j ≤ δ) := by
  constructor
  · intro h
    exact ⟨(linftyMatchingCost_nonneg D₁ D₂ m).trans h,
      fun i ↦ (linftyMatchingLeftCost_le_linftyMatchingCost D₁ D₂ m i).trans h,
      fun j ↦ (linftyMatchingRightCost_le_linftyMatchingCost D₁ D₂ m j).trans h⟩
  · rintro ⟨hδ, hL, hR⟩
    rw [linftyMatchingCost_def, max_le_iff]
    constructor
    · split_ifs with h₁
      · exact (Finset.sup'_le_iff h₁ _).mpr fun i _ ↦ hL i
      · exact hδ
    · split_ifs with h₂
      · exact (Finset.sup'_le_iff h₂ _).mpr fun j _ ↦ hR j
      · exact hδ

/-- Upper bound criterion for `linftyMatchingCost` from matched and unmatched bounds. -/
lemma linftyMatchingCost_le_of_bounds [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {m : ι₁ ≃. ι₂} {δ : ℝ} (hδ : 0 ≤ δ)
    (hpair : ∀ i j, m i = some j → dist (D₁ i) (D₂ j) ≤ δ)
    (hleft : ∀ i, m i = none → dist (D₁ i) (diagonalProj (D₁ i)) ≤ δ)
    (hright : ∀ j, m.symm j = none → dist (D₂ j) (diagonalProj (D₂ j)) ≤ δ) :
    linftyMatchingCost D₁ D₂ m ≤ δ := by
  rw [linftyMatchingCost_le_iff]
  refine ⟨hδ, fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases h : m i with _ | j
    · rw [linftyMatchingLeftCost_of_eq_none _ _ _ h]; exact hleft i h
    · rw [linftyMatchingLeftCost_of_eq_some _ _ _ h]; exact hpair i j h
  · rcases h : m.symm j with _ | i
    · rw [linftyMatchingRightCost_of_symm_eq_none _ _ _ h]; exact hright j h
    · rw [linftyMatchingRightCost_of_symm_eq_some _ _ _ h]
      exact hpair i j ((m.eq_some_iff).mp h)

/-- Symmetry of `linftyMatchingCost` under `PEquiv.symm`. -/
lemma linftyMatchingCost_symm [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    linftyMatchingCost D₂ D₁ m.symm = linftyMatchingCost D₁ D₂ m := by
  apply le_antisymm <;> rw [linftyMatchingCost_le_iff]
  · refine ⟨linftyMatchingCost_nonneg D₁ D₂ m, fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [← linftyMatchingRightCost_eq_leftCost_symm]
      exact linftyMatchingRightCost_le_linftyMatchingCost D₁ D₂ m j
    · rw [linftyMatchingRightCost_eq_leftCost_symm, PEquiv.symm_symm]
      exact linftyMatchingLeftCost_le_linftyMatchingCost D₁ D₂ m i
  · refine ⟨linftyMatchingCost_nonneg D₂ D₁ m.symm, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h := linftyMatchingRightCost_le_linftyMatchingCost D₂ D₁ m.symm i
      rwa [linftyMatchingRightCost_eq_leftCost_symm, PEquiv.symm_symm] at h
    · rw [linftyMatchingRightCost_eq_leftCost_symm]
      exact linftyMatchingLeftCost_le_linftyMatchingCost D₂ D₁ m.symm j

/-- Diagonal-padded $L^\infty$ bottleneck distance
$d_{B,\infty}(D_1, D_2) = \min_{m : \iota_1 \simeq. \iota_2}
\mathrm{cost}_{\Delta,\infty}(m; D_1, D_2)$
on finite planar persistence diagrams. -/
noncomputable def linftyBottleneckDist [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (linftyMatchingCost D₁ D₂)

/-- Definitional unfolding of `linftyBottleneckDist`. -/
lemma linftyBottleneckDist_def [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    linftyBottleneckDist D₁ D₂ =
      Finset.univ.inf' Finset.univ_nonempty (linftyMatchingCost D₁ D₂) := by rfl

/-- Attainment of `linftyBottleneckDist` by an optimal partial equivalence
$m : \iota_1 \simeq. \iota_2$. -/
theorem exists_pequiv_linftyMatchingCost_eq [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    ∃ m : ι₁ ≃. ι₂, linftyMatchingCost D₁ D₂ m = linftyBottleneckDist D₁ D₂ := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (linftyMatchingCost D₁ D₂)
  exact ⟨m, hm.symm⟩

/-- Every partial equivalence has $L^\infty$ matching cost at least `linftyBottleneckDist`. -/
lemma linftyBottleneckDist_le_linftyMatchingCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    linftyBottleneckDist D₁ D₂ ≤ linftyMatchingCost D₁ D₂ m :=
  Finset.inf'_le (linftyMatchingCost D₁ D₂) (Finset.mem_univ m)

/-- Existential upper-bound characterization of `linftyBottleneckDist D₁ D₂ ≤ δ`. -/
@[simp, grind =]
lemma linftyBottleneckDist_le_iff_exists [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    linftyBottleneckDist D₁ D₂ ≤ δ ↔ ∃ m : ι₁ ≃. ι₂, linftyMatchingCost D₁ D₂ m ≤ δ := by
  rw [linftyBottleneckDist_def, Finset.inf'_le_iff]
  exact ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, Finset.mem_univ m, hm⟩⟩

/-- Exact equivalence between `linftyBottleneckDist D₁ D₂ ≤ δ` and `IsDiagBottleneckMatched`. -/
theorem linftyBottleneckDist_le_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    linftyBottleneckDist D₁ D₂ ≤ δ ↔ IsDiagBottleneckMatched D₁ D₂ δ := by
  rw [linftyBottleneckDist_le_iff_exists, isDiagBottleneckMatched_iff]
  constructor
  · rintro ⟨m, hm⟩
    rcases (linftyMatchingCost_le_iff D₁ D₂ m δ).mp hm with ⟨hδ, hL, hR⟩
    refine ⟨hδ, m, fun i j hij ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have h := hL i; rwa [linftyMatchingLeftCost_of_eq_some _ _ _ hij] at h
    · have h := hL i; rwa [linftyMatchingLeftCost_of_eq_none _ _ _ hi] at h
    · have h := hR j; rwa [linftyMatchingRightCost_of_symm_eq_none _ _ _ hj] at h
  · rintro ⟨hδ, m, hpair, hleft, hright⟩
    exact ⟨m, linftyMatchingCost_le_of_bounds hδ hpair hleft hright⟩

/-- Universal lower-bound characterization of `δ ≤ linftyBottleneckDist D₁ D₂`. -/
@[simp, grind =]
lemma le_linftyBottleneckDist_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    δ ≤ linftyBottleneckDist D₁ D₂ ↔ ∀ m : ι₁ ≃. ι₂, δ ≤ linftyMatchingCost D₁ D₂ m := by
  rw [linftyBottleneckDist_def, Finset.le_inf'_iff]
  exact ⟨fun h m ↦ h m (Finset.mem_univ m), fun h m _ ↦ h m⟩

/-- Nonnegativity of `linftyBottleneckDist`. -/
theorem linftyBottleneckDist_nonneg [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : 0 ≤ linftyBottleneckDist D₁ D₂ :=
  (le_linftyBottleneckDist_iff D₁ D₂ 0).mpr (linftyMatchingCost_nonneg D₁ D₂)

/-- Reflexivity of `linftyBottleneckDist`: $d_{B,\infty}(D, D) = 0$. -/
@[simp, grind =]
theorem linftyBottleneckDist_self [Fintype ι] (D : ι → ℝ × ℝ) :
    linftyBottleneckDist D D = 0 := by
  refine le_antisymm ?_ (linftyBottleneckDist_nonneg D D)
  exact (linftyBottleneckDist_le_iff D D 0).mpr (IsDiagBottleneckMatched.refl D)

/-- Symmetry of `linftyBottleneckDist`. -/
theorem linftyBottleneckDist_comm [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    linftyBottleneckDist D₁ D₂ = linftyBottleneckDist D₂ D₁ := by
  apply le_antisymm <;> rw [linftyBottleneckDist_le_iff]
  · exact ((linftyBottleneckDist_le_iff D₂ D₁ _).mp le_rfl).symm
  · exact ((linftyBottleneckDist_le_iff D₁ D₂ _).mp le_rfl).symm

/-- Triangle inequality for `linftyBottleneckDist`. -/
theorem linftyBottleneckDist_triangle [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (D₃ : ι₃ → ℝ × ℝ) :
    linftyBottleneckDist D₁ D₃ ≤
      linftyBottleneckDist D₁ D₂ + linftyBottleneckDist D₂ D₃ := by
  rw [linftyBottleneckDist_le_iff]
  exact ((linftyBottleneckDist_le_iff D₁ D₂ _).mp le_rfl).trans
    ((linftyBottleneckDist_le_iff D₂ D₃ _).mp le_rfl)

/-- Comparison with planar $\ell_1$ bottleneck distance:
$d_{B,\infty}(D_1, D_2) \le d_{B,\ell_1}(D_1, D_2)$. -/
theorem linftyBottleneckDist_le_planarBottleneckDist [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    linftyBottleneckDist D₁ D₂ ≤ planarBottleneckDist D₁ D₂ :=
  (linftyBottleneckDist_le_iff D₁ D₂ _).mpr
    (isDiagBottleneckMatched_of_planarBottleneckDist_le le_rfl)

/-- Comparison with planar $\ell_1$ bottleneck distance:
$d_{B,\ell_1}(D_1, D_2) \le 2 d_{B,\infty}(D_1, D_2)$. -/
theorem planarBottleneckDist_le_two_mul_linftyBottleneckDist [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    planarBottleneckDist D₁ D₂ ≤ 2 * linftyBottleneckDist D₁ D₂ :=
  ((linftyBottleneckDist_le_iff D₁ D₂ _).mp le_rfl).planarBottleneckDist_le_two_mul

/-- Zero-distance characterization for `linftyBottleneckDist`: $d_{B,\infty}(D_1, D_2) = 0$ if and
only if $D_1$ and $D_2$ have identical off-diagonal multisets. -/
theorem linftyBottleneckDist_eq_zero_iff_offDiagMultiset_eq [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    linftyBottleneckDist D₁ D₂ = 0 ↔ offDiagMultiset D₁ = offDiagMultiset D₂ := by
  rw [← planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq]
  constructor
  · intro h
    refine le_antisymm ?_ (planarBottleneckDist_nonneg D₁ D₂)
    have h2 := planarBottleneckDist_le_two_mul_linftyBottleneckDist D₁ D₂
    linarith
  · intro h
    refine le_antisymm ?_ (linftyBottleneckDist_nonneg D₁ D₂)
    have h1 := linftyBottleneckDist_le_planarBottleneckDist D₁ D₂
    linarith

/-- Reindexing invariance of `linftyBottleneckDist` along bijections. -/
theorem linftyBottleneckDist_comp_equiv [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ ≃ ι₁) :
    linftyBottleneckDist (D₁ ∘ e₁) D₂ = linftyBottleneckDist D₁ D₂ := by
  apply le_antisymm
  · refine (linftyBottleneckDist_triangle (D₁ ∘ e₁) D₁ D₂).trans ?_
    have h0 : linftyBottleneckDist (D₁ ∘ e₁) D₁ = 0 := by
      rw [linftyBottleneckDist_eq_zero_iff_offDiagMultiset_eq,
        ← planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq,
        planarBottleneckDist_comp_equiv_left, planarBottleneckDist_self]
    linarith
  · refine (linftyBottleneckDist_triangle D₁ (D₁ ∘ e₁) D₂).trans ?_
    have h0 : linftyBottleneckDist D₁ (D₁ ∘ e₁) = 0 := by
      rw [linftyBottleneckDist_eq_zero_iff_offDiagMultiset_eq,
        ← planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq,
        planarBottleneckDist_comp_equiv_right, planarBottleneckDist_self]
    linarith

/-! ### Quotient metric space $\mathcal{D}_\infty$ -/

/-- $L^\infty$ bottleneck zero-distance setoid on `RawPlanarDiagram`. -/
@[expose] noncomputable def instSetoidRawPlanarDiagramLinfty : Setoid RawPlanarDiagram where
  r x y := linftyBottleneckDist x.2 y.2 = 0
  iseqv :=
    { refl := fun x ↦ linftyBottleneckDist_self x.2
      symm := fun {x y} h ↦ linftyBottleneckDist_comm x.2 y.2 ▸ h
      trans := fun {x y z} hxy hyz ↦
        le_antisymm ((linftyBottleneckDist_triangle x.2 y.2 z.2).trans (by linarith))
          (linftyBottleneckDist_nonneg x.2 z.2) }

/-- Quotient metric space $\mathcal{D}_\infty$ of finite planar persistence diagrams equipped with
the $L^\infty$ bottleneck distance $d_{B,\infty}$. -/
@[expose] def DiagramSpace : Type := Quotient instSetoidRawPlanarDiagramLinfty

/-- Definitional unfolding of `DiagramSpace`. -/
lemma diagramSpace_def : DiagramSpace = Quotient instSetoidRawPlanarDiagramLinfty := by rfl

namespace DiagramSpace

/-- Quotient class $[D] \in \mathcal{D}_\infty$ of a finite planar diagram
$D : \iota \to \mathbb{R} \times \mathbb{R}$. -/
noncomputable def ofFamily [Fintype ι] (D : ι → ℝ × ℝ) : DiagramSpace :=
  @Quotient.mk' RawPlanarDiagram instSetoidRawPlanarDiagramLinfty
    ⟨Fintype.card ι, D ∘ (Fintype.equivFin ι).symm⟩

/-- Definitional unfolding of `DiagramSpace.ofFamily`. -/
lemma ofFamily_def [Fintype ι] (D : ι → ℝ × ℝ) :
    ofFamily D =
      @Quotient.mk' RawPlanarDiagram instSetoidRawPlanarDiagramLinfty
        ⟨Fintype.card ι, D ∘ (Fintype.equivFin ι).symm⟩ := by rfl

/-- Metric space structure on `DiagramSpace` with
$\mathrm{dist}([D_1], [D_2]) = d_{B,\infty}(D_1, D_2)$. -/
noncomputable instance instMetricSpace : MetricSpace DiagramSpace where
  dist := @Quotient.lift₂ RawPlanarDiagram RawPlanarDiagram ℝ
    instSetoidRawPlanarDiagramLinfty instSetoidRawPlanarDiagramLinfty
    (fun x y ↦ linftyBottleneckDist x.2 y.2)
    fun a₁ b₁ a₂ b₂ hx hy ↦ by
      apply le_antisymm
      · calc linftyBottleneckDist a₁.2 b₁.2
            ≤ linftyBottleneckDist a₁.2 a₂.2 + linftyBottleneckDist a₂.2 b₁.2 :=
              linftyBottleneckDist_triangle a₁.2 a₂.2 b₁.2
          _ ≤ linftyBottleneckDist a₁.2 a₂.2 +
                (linftyBottleneckDist a₂.2 b₂.2 + linftyBottleneckDist b₂.2 b₁.2) :=
              add_le_add_right (linftyBottleneckDist_triangle a₂.2 b₂.2 b₁.2) _
          _ = linftyBottleneckDist a₂.2 b₂.2 := by
              rw [linftyBottleneckDist_comm b₂.2 b₁.2, hx, hy]; ring
      · calc linftyBottleneckDist a₂.2 b₂.2
            ≤ linftyBottleneckDist a₂.2 a₁.2 + linftyBottleneckDist a₁.2 b₂.2 :=
              linftyBottleneckDist_triangle a₂.2 a₁.2 b₂.2
          _ ≤ linftyBottleneckDist a₂.2 a₁.2 +
                (linftyBottleneckDist a₁.2 b₁.2 + linftyBottleneckDist b₁.2 b₂.2) :=
              add_le_add_right (linftyBottleneckDist_triangle a₁.2 b₁.2 b₂.2) _
          _ = linftyBottleneckDist a₁.2 b₁.2 := by
              rw [linftyBottleneckDist_comm a₂.2 a₁.2, hx, hy]; ring
  dist_self p := by
    induction p using Quotient.ind
    exact linftyBottleneckDist_self _
  dist_comm p q := by
    induction p using Quotient.ind; induction q using Quotient.ind
    exact linftyBottleneckDist_comm _ _
  dist_triangle p q r := by
    induction p using Quotient.ind; induction q using Quotient.ind
    induction r using Quotient.ind
    exact linftyBottleneckDist_triangle _ _ _
  eq_of_dist_eq_zero {p q} h := by
    induction p using Quotient.ind; induction q using Quotient.ind
    exact @Quotient.sound RawPlanarDiagram instSetoidRawPlanarDiagramLinfty _ _ h

/-- Exact distance formula `dist (ofFamily D₁) (ofFamily D₂) = linftyBottleneckDist D₁ D₂`. -/
@[simp, grind =]
theorem dist_ofFamily [Fintype ι₁] [Fintype ι₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    dist (ofFamily D₁) (ofFamily D₂) = linftyBottleneckDist D₁ D₂ := by
  change linftyBottleneckDist (D₁ ∘ (Fintype.equivFin ι₁).symm)
    (D₂ ∘ (Fintype.equivFin ι₂).symm) = linftyBottleneckDist D₁ D₂
  rw [linftyBottleneckDist_comp_equiv, linftyBottleneckDist_comm,
    linftyBottleneckDist_comp_equiv, linftyBottleneckDist_comm]

/-- Equality criterion in `DiagramSpace`: `ofFamily D₁ = ofFamily D₂` iff
`linftyBottleneckDist D₁ D₂ = 0`. -/
@[simp, grind =]
theorem ofFamily_eq_ofFamily_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    ofFamily D₁ = ofFamily D₂ ↔ linftyBottleneckDist D₁ D₂ = 0 := by
  rw [← dist_eq_zero, dist_ofFamily]

/-- `DiagramSpace` is nontrivial. -/
instance instNontrivial : Nontrivial DiagramSpace := by
  refine ⟨ofFamily (isEmptyElim : Fin 0 → ℝ × ℝ), ofFamily (fun _ : Fin 1 ↦ yAxisPoint 1), ?_⟩
  rw [ne_eq, ofFamily_eq_ofFamily_iff, linftyBottleneckDist_eq_zero_iff_offDiagMultiset_eq,
    ← planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq,
    ← PlanarDiagramSpace.ofFamily_eq_ofFamily_iff]
  intro h
  have h1 : (1 : ℝ) ≤ dist (PlanarDiagramSpace.ofFamily (isEmptyElim : Fin 0 → ℝ × ℝ))
      (PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ yAxisPoint 1)) := by
    rw [PlanarDiagramSpace.dist_ofFamily, le_planarBottleneckDist_iff]
    intro m
    have hm0 : m.symm 0 = none := by
      rcases hm : m.symm 0 with _ | i
      · rfl
      · exact Fin.elim0 i
    have hR := planarMatchingRightCost_le_planarMatchingCost
      (isEmptyElim : Fin 0 → ℝ × ℝ) (fun _ : Fin 1 ↦ yAxisPoint 1) m 0
    rw [planarMatchingRightCost_of_symm_eq_none _ _ _ hm0] at hR
    simpa using hR
  rw [h, dist_self] at h1
  linarith

/-- Well-defined off-diagonal multiset invariant descended to `DiagramSpace`. -/
noncomputable def offDiagMultiset : DiagramSpace → Multiset (ℝ × ℝ) :=
  @Quotient.lift RawPlanarDiagram (Multiset (ℝ × ℝ)) instSetoidRawPlanarDiagramLinfty
    (fun x ↦ AlgebraicTopology.offDiagMultiset x.2)
    fun x y h ↦ (linftyBottleneckDist_eq_zero_iff_offDiagMultiset_eq x.2 y.2).mp h

/-- Definitional unfolding of `DiagramSpace.offDiagMultiset`. -/
lemma offDiagMultiset_def' (p : DiagramSpace) :
    offDiagMultiset p =
      @Quotient.lift RawPlanarDiagram (Multiset (ℝ × ℝ)) instSetoidRawPlanarDiagramLinfty
        (fun x ↦ AlgebraicTopology.offDiagMultiset x.2)
        (fun x y h ↦ (linftyBottleneckDist_eq_zero_iff_offDiagMultiset_eq x.2 y.2).mp h) p := by
  rfl

/-- Evaluation of `DiagramSpace.offDiagMultiset` on `ofFamily D`. -/
@[simp, grind =]
theorem offDiagMultiset_ofFamily [Fintype ι] (D : ι → ℝ × ℝ) :
    offDiagMultiset (ofFamily D) = AlgebraicTopology.offDiagMultiset D := by
  change AlgebraicTopology.offDiagMultiset (D ∘ (Fintype.equivFin ι).symm) =
    AlgebraicTopology.offDiagMultiset D
  rw [← linftyBottleneckDist_eq_zero_iff_offDiagMultiset_eq,
    linftyBottleneckDist_comp_equiv, linftyBottleneckDist_self]

/-- Injectivity of the off-diagonal multiset map on `DiagramSpace`. -/
theorem offDiagMultiset_injective : Function.Injective offDiagMultiset := by
  intro p q h
  induction p using Quotient.ind
  induction q using Quotient.ind
  exact @Quotient.sound RawPlanarDiagram instSetoidRawPlanarDiagramLinfty _ _
    ((linftyBottleneckDist_eq_zero_iff_offDiagMultiset_eq _ _).mpr h)

/-- Bijective reindexing preserves classes in `DiagramSpace`: `[D ∘ e] = [D]`. -/
@[simp, grind =]
theorem ofFamily_comp_equiv [Fintype ι] [Fintype κ] (D : ι → ℝ × ℝ) (e : κ ≃ ι) :
    ofFamily (D ∘ e) = ofFamily D := by
  rw [ofFamily_eq_ofFamily_iff, linftyBottleneckDist_comp_equiv, linftyBottleneckDist_self]

/-- Appending any diagonal family preserves classes in `DiagramSpace`:
$[D \sqcup \Delta_K] = [D]$. -/
theorem ofFamily_sumElim_diagonal_right [Fintype ι] [Fintype κ] (D : ι → ℝ × ℝ)
    {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    ofFamily (Sum.elim D ΔK) = ofFamily D := by
  rw [ofFamily_eq_ofFamily_iff, linftyBottleneckDist_eq_zero_iff_offDiagMultiset_eq,
    ← planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq,
    ← PlanarDiagramSpace.ofFamily_eq_ofFamily_iff]
  exact PlanarDiagramSpace.ofFamily_sumElim_diagonal_right D hΔ

/-- The quotient map $D \mapsto [D]$ from $(\iota \to \mathbb{R} \times \mathbb{R}, L^\infty)$ to
`DiagramSpace` is $1$-Lipschitz. -/
theorem lipschitzWith_ofFamily [Fintype ι] :
    LipschitzWith 1 (ofFamily : (ι → ℝ × ℝ) → DiagramSpace) := by
  refine LipschitzWith.of_dist_le_mul fun D₁ D₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_ofFamily]
  refine (linftyBottleneckDist_le_linftyMatchingCost D₁ D₂ (PEquiv.refl ι)).trans ?_
  refine linftyMatchingCost_le_of_bounds dist_nonneg (fun i j hij ↦ ?_) (by simp) (by simp)
  simp only [PEquiv.refl_apply, Option.some.injEq] at hij; subst hij
  exact dist_le_pi_dist D₁ D₂ i

end DiagramSpace

end LinftyBottleneck

end AlgebraicTopology

end

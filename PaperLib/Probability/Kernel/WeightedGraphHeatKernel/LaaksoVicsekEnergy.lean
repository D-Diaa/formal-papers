module

import Mathlib.Algebra.Order.Chebyshev
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.LaaksoVicsek

/-!
# Cell-Level Metric, Resistance, Poincaré, and Cutoff Sobolev Inequalities

This module establishes the scale-by-scale metric and analytic inequalities on the finite level-`n`
Laakso–Vicsek cells `lvGraph M op n` constructed in `LaaksoVicsek.lean`: cell connectivity,
diameter bound `lvGraph_dist_le`, boundary separation `lvGraph_dist_left_right_ge`,
boundary-mean resistance estimates, the degree-weighted cell Poincaré inequality
`lv_cell_poincare`, the exact Dirichlet energy `lvDirEnergy_lvHarm` of the cell harmonic function
`lvHarm`, and the cell cutoff Sobolev inequality `lv_cell_cutoffSobolev`.

## References

* M. T. Barlow, *Which values of the volume growth and escape time exponent are possible for a
  graph?*, Rev. Mat. Iberoam. **20** (2004), no. 1, 1–31, `doi:10.4171/RMI/378`.
* M. T. Barlow and R. F. Bass, *Stability of parabolic Harnack inequalities*, Trans. Amer. Math.
  Soc. **356** (2004), no. 4, 1501–1533, `doi:10.1090/S0002-9947-03-03414-7`.
* M. T. Barlow, *Random Walks and Heat Kernels on Graphs*, LMS Lecture Note Ser. **438**,
  Cambridge Univ. Press, 2017, `doi:10.1017/9781107415690`.

## Tags

weighted graph, Laakso graph, Vicsek graph, resistance, Poincare inequality, cutoff Sobolev
-/

public section

namespace PaperLib.ProbabilityTheory.WeightedGraphWalk

/-! ### Section 1: Cell Connectivity, Diameter, and Boundary Separation -/

section CellMetricBounds

private def stepGraph (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (k : StepKind) :
    SimpleGraph (StepVert (stepNextBdy M (lvBdySize M op n) k)
      (StepIntV M (lvBdySize M op n) (LVIntV M op n) k)) where
  Adj u v := ∃ i : CopyIdx M k, ∃ u' v' : LVVert M op n,
    lvAdj M op n u' v' ∧
    u = stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i u' ∧
    v = stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i v'
  symm := ⟨fun _ _ ⟨i, u', v', h, hu, hv⟩ ↦ ⟨i, v', u', lvAdj_symm h, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨i, u', v', h, hu, hv⟩ ↦ by
    have huv := stepEmbedCopy_injective _ _ _ k i (hu.symm.trans hv)
    subst huv
    exact lvAdj_irrefl u' h⟩

private abbrev stepEmbedHom (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (k : StepKind)
    (i : CopyIdx M k) :
    lvGraph M op n →g stepGraph M op n k where
  toFun := stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i
  map_rel' hadj := ⟨i, _, _, hadj, rfl, rfl⟩

private lemma stepEmbedWalk_le {M : ℕ} {op : ℕ → StepKind} {n : ℕ} {k : StepKind}
    (i : CopyIdx M k) {u' v' : LVVert M op n}
    {u v : StepVert (stepNextBdy M (lvBdySize M op n) k)
      (StepIntV M (lvBdySize M op n) (LVIntV M op n) k)} {d : ℕ}
    (q : (lvGraph M op n).Walk u' v') (hq : q.length ≤ d)
    (hu : stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i u' = u)
    (hv : stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i v' = v) :
    ∃ p : (stepGraph M op n k).Walk u v, p.length ≤ d := by
  refine ⟨(q.map (stepEmbedHom M op n k i)).copy hu hv, ?_⟩
  rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
  exact hq

/-- Combined boundary-reachability (`≤ 2 ^ n`) and diameter (`≤ 2 ^ (n + 1) - 1`) on every
level-`n` cell. -/
theorem lvGraph_bdy_and_diam {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    (∀ u : LVVert M op n, ∃ w : Fin (lvBdySize M op n),
      ∃ p : (lvGraph M op n).Walk u (lvLeft w), p.length ≤ 2 ^ n) ∧
    (∀ u : LVVert M op n, ∃ w : Fin (lvBdySize M op n),
      ∃ p : (lvGraph M op n).Walk u (lvRight w), p.length ≤ 2 ^ n) ∧
    (∀ u v : LVVert M op n,
      ∃ p : (lvGraph M op n).Walk u v, p.length ≤ 2 ^ (n + 1) - 1) := by
  induction n with
  | zero =>
    have hLR : (lvGraph M op 0).Adj (lvLeft ⟨0, zero_lt_one⟩) (lvRight ⟨0, zero_lt_one⟩) :=
      Or.inl ⟨rfl, rfl⟩
    have hRL : (lvGraph M op 0).Adj (lvRight ⟨0, zero_lt_one⟩) (lvLeft ⟨0, zero_lt_one⟩) :=
      Or.inr ⟨rfl, rfl⟩
    refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_⟩
    · rcases u with w | w | x
      · exact ⟨w, .nil, by simp⟩
      · fin_cases w; exact ⟨⟨0, zero_lt_one⟩, .cons hRL .nil, by simp⟩
      · exact x.elim
    · rcases u with w | w | x
      · fin_cases w; exact ⟨⟨0, zero_lt_one⟩, .cons hLR .nil, by simp⟩
      · exact ⟨w, .nil, by simp⟩
      · exact x.elim
    · rcases u with w₁ | w₁ | x <;> rcases v with w₂ | w₂ | y
      · fin_cases w₁; fin_cases w₂; exact ⟨.nil, by simp⟩
      · fin_cases w₁; fin_cases w₂; exact ⟨.cons hLR .nil, by simp⟩
      · exact y.elim
      · fin_cases w₁; fin_cases w₂; exact ⟨.cons hRL .nil, by simp⟩
      · fin_cases w₁; fin_cases w₂; exact ⟨.nil, by simp⟩
      · exact y.elim
      · exact x.elim
      · exact x.elim
      · exact x.elim
  | succ n ih =>
    rcases ih with ⟨ihL, ihR, ihD⟩
    have hstep : ∀ (k : StepKind),
        (∀ u, ∃ w : Fin (stepNextBdy M (lvBdySize M op n) k),
          ∃ p : (stepGraph M op n k).Walk u (lvLeft w), p.length ≤ 2 ^ (n + 1)) ∧
        (∀ u, ∃ w : Fin (stepNextBdy M (lvBdySize M op n) k),
          ∃ p : (stepGraph M op n k).Walk u (lvRight w), p.length ≤ 2 ^ (n + 1)) ∧
        (∀ u v, ∃ p : (stepGraph M op n k).Walk u v, p.length ≤ 2 ^ (n + 2) - 1) := by
      intro k
      have htoMid : ∀ u, ∃ w : Fin (lvBdySize M op n),
          ∃ p : (stepGraph M op n k).Walk u (lvInt (stepMid k w)), p.length ≤ 2 ^ n := by
        intro u
        obtain ⟨i, u', rfl⟩ := stepEmbedCopy_surj hM k u
        cases k with
        | series =>
          cases i
          · obtain ⟨w, q, hq⟩ := ihR u'
            exact ⟨w, stepEmbedWalk_le false q hq rfl rfl⟩
          · obtain ⟨w, q, hq⟩ := ihL u'
            exact ⟨w, stepEmbedWalk_le true q hq rfl rfl⟩
        | parallel =>
          rcases i with ⟨t, j⟩
          cases t
          · obtain ⟨w, q, hq⟩ := ihR u'
            exact ⟨w, stepEmbedWalk_le (false, j) q hq rfl rfl⟩
          · obtain ⟨w, q, hq⟩ := ihL u'
            exact ⟨w, stepEmbedWalk_le (true, j) q hq rfl rfl⟩
        | branch =>
          rcases i with t | j
          · cases t
            · obtain ⟨w, q, hq⟩ := ihR u'
              exact ⟨w, stepEmbedWalk_le (Sum.inl false) q hq rfl rfl⟩
            · obtain ⟨w, q, hq⟩ := ihL u'
              exact ⟨w, stepEmbedWalk_le (Sum.inl true) q hq rfl rfl⟩
          · obtain ⟨w, q, hq⟩ := ihL u'
            exact ⟨w, stepEmbedWalk_le (Sum.inr j) q hq rfl rfl⟩
      have hmidToL : ∀ w : Fin (lvBdySize M op n),
          ∃ w' : Fin (stepNextBdy M (lvBdySize M op n) k),
            ∃ p : (stepGraph M op n k).Walk (lvInt (stepMid k w)) (lvLeft w'),
              p.length ≤ 2 ^ n := by
        intro w
        obtain ⟨a, q, hq⟩ := ihL (lvRight w)
        cases k with
        | series => exact ⟨a, stepEmbedWalk_le false q hq rfl rfl⟩
        | parallel =>
          exact ⟨finProdFinEquiv (⟨0, hM⟩, a),
            stepEmbedWalk_le (false, ⟨0, hM⟩) q hq rfl rfl⟩
        | branch => exact ⟨a, stepEmbedWalk_le (Sum.inl false) q hq rfl rfl⟩
      have hmidToR : ∀ w : Fin (lvBdySize M op n),
          ∃ w' : Fin (stepNextBdy M (lvBdySize M op n) k),
            ∃ p : (stepGraph M op n k).Walk (lvInt (stepMid k w)) (lvRight w'),
              p.length ≤ 2 ^ n := by
        intro w
        obtain ⟨b, q, hq⟩ := ihR (lvLeft w)
        cases k with
        | series => exact ⟨b, stepEmbedWalk_le true q hq rfl rfl⟩
        | parallel =>
          exact ⟨finProdFinEquiv (⟨0, hM⟩, b),
            stepEmbedWalk_le (true, ⟨0, hM⟩) q hq rfl rfl⟩
        | branch => exact ⟨b, stepEmbedWalk_le (Sum.inl true) q hq rfl rfl⟩
      have hmidWalk : ∀ w₁ w₂ : Fin (lvBdySize M op n),
          ∃ p : (stepGraph M op n k).Walk (lvInt (stepMid k w₁)) (lvInt (stepMid k w₂)),
            p.length ≤ 2 ^ (n + 1) - 1 := by
        intro w₁ w₂
        obtain ⟨q, hq⟩ := ihD (lvRight w₁) (lvRight w₂)
        have h1 : stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k (leftZeroCopy M hM k)
            (lvRight w₁) = lvInt (stepMid k w₁) := by cases k <;> rfl
        have h2 : stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k (leftZeroCopy M hM k)
            (lvRight w₂) = lvInt (stepMid k w₂) := by cases k <;> rfl
        exact stepEmbedWalk_le (leftZeroCopy M hM k) q hq h1 h2
      refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_⟩
      · obtain ⟨w, p₁, hp₁⟩ := htoMid u
        obtain ⟨w', p₂, hp₂⟩ := hmidToL w
        exact ⟨w', p₁.append p₂, by rw [SimpleGraph.Walk.length_append, pow_succ']; omega⟩
      · obtain ⟨w, p₁, hp₁⟩ := htoMid u
        obtain ⟨w', p₂, hp₂⟩ := hmidToR w
        exact ⟨w', p₁.append p₂, by rw [SimpleGraph.Walk.length_append, pow_succ']; omega⟩
      · obtain ⟨w₁, p₁, hp₁⟩ := htoMid u
        obtain ⟨w₂, p₂, hp₂⟩ := htoMid v
        obtain ⟨pm, hpm⟩ := hmidWalk w₁ w₂
        refine ⟨(p₁.append pm).append p₂.reverse, ?_⟩
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
          SimpleGraph.Walk.length_reverse]
        have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
        have hpow : 2 ^ (n + 2) = 2 ^ n + 2 ^ (n + 1) + 2 ^ n := by ring
        omega
    exact hstep (op n)

/-- Every level-`n` Laakso–Vicsek cell graph is connected when `1 ≤ M`. -/
theorem lvGraph_connected {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    (lvGraph M op n).Connected :=
  { preconnected := fun u v ↦ by
      obtain ⟨p, _⟩ := (lvGraph_bdy_and_diam hM op n).2.2 u v
      exact ⟨p⟩
    nonempty := ⟨lvLeft ⟨0, lvBdySize_pos hM op n⟩⟩ }

/-- Diameter bound `dist(u, v) ≤ 2 ^ (n + 1) - 1` for every pair of vertices in
`lvGraph M op n`. -/
theorem lvGraph_dist_le {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ)
    (u v : LVVert M op n) :
    (lvGraph M op n).dist u v ≤ 2 ^ (n + 1) - 1 := by
  obtain ⟨p, hp⟩ := (lvGraph_bdy_and_diam hM op n).2.2 u v
  exact (SimpleGraph.dist_le p).trans hp

/-- Boundary separation `2 ^ n ≤ dist(lvLeft a, lvRight b)` in `lvGraph M op n`. -/
theorem lvGraph_dist_left_right_ge {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ)
    (a b : Fin (lvBdySize M op n)) :
    2 ^ n ≤ (lvGraph M op n).dist (lvLeft a) (lvRight b) := by
  have hreach : (lvGraph M op n).Reachable (lvLeft a) (lvRight b) :=
    (lvGraph_connected hM op n).preconnected _ _
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [← hp]
  exact lvGraph_walk_left_right_ge p

end CellMetricBounds

/-! ### Section 2: Cell Resistance, Poincaré, and Cutoff Sobolev Inequalities -/

section CellAnalytic

/-- Directed-edge Dirichlet energy $\sum_{u \sim v} (f(u) - f(v))^2$ on the level-`n` cell. -/
noncomputable def lvDirEnergy (M : ℕ) (op : ℕ → StepKind) (n : ℕ)
    (f : LVVert M op n → ℝ) : ℝ :=
  ∑ u : LVVert M op n, ∑ v : LVVert M op n, if lvAdj M op n u v then (f u - f v) ^ 2 else 0

/-- Definitional formula for `lvDirEnergy`. -/
lemma lvDirEnergy_def (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (f : LVVert M op n → ℝ) :
    lvDirEnergy M op n f =
      ∑ u : LVVert M op n, ∑ v : LVVert M op n,
        if lvAdj M op n u v then (f u - f v) ^ 2 else 0 := by rfl

/-- Nonnegativity of `lvDirEnergy`. -/
theorem lvDirEnergy_nonneg (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (f : LVVert M op n → ℝ) :
    0 ≤ lvDirEnergy M op n f :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact sq_nonneg _; exact le_rfl]

/-- Constant functions have zero Dirichlet energy. -/
@[simp] theorem lvDirEnergy_const (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (c : ℝ) :
    lvDirEnergy M op n (fun _ ↦ c) = 0 := by
  simp [lvDirEnergy]

/-- Exact additivity of `lvDirEnergy` across subcell copies. -/
theorem lvDirEnergy_succ (M : ℕ) (op : ℕ → StepKind) (n : ℕ)
    (f : LVVert M op (n + 1) → ℝ) :
    lvDirEnergy M op (n + 1) f =
      ∑ i : CopyIdx M (op n), lvDirEnergy M op n (f ∘ lvEmbedCopy M op n i) :=
  lvSum_succ M op n (fun u v ↦ (f u - f v) ^ 2)

/-- Degree-weighted mean of `f` on the level-`n` cell. -/
noncomputable def lvCellMean (M : ℕ) (op : ℕ → StepKind) (n : ℕ)
    (f : LVVert M op n → ℝ) : ℝ :=
  (1 / (2 * (lvEdgeCount M op n : ℝ))) * ∑ u : LVVert M op n, f u * lvDeg M op n u

/-- Left-boundary average of `f` on the level-`n` cell. -/
noncomputable def lvLeftMean (M : ℕ) (op : ℕ → StepKind) (n : ℕ)
    (f : LVVert M op n → ℝ) : ℝ :=
  (1 / (lvBdySize M op n : ℝ)) * ∑ w : Fin (lvBdySize M op n), f (lvLeft w)

/-- Definitional formula for `lvLeftMean`. -/
lemma lvLeftMean_def (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (f : LVVert M op n → ℝ) :
    lvLeftMean M op n f =
      (1 / (lvBdySize M op n : ℝ)) * ∑ w : Fin (lvBdySize M op n), f (lvLeft w) := by rfl

/-- Right-boundary average of `f` on the level-`n` cell. -/
noncomputable def lvRightMean (M : ℕ) (op : ℕ → StepKind) (n : ℕ)
    (f : LVVert M op n → ℝ) : ℝ :=
  (1 / (lvBdySize M op n : ℝ)) * ∑ w : Fin (lvBdySize M op n), f (lvRight w)

/-- Definitional formula for `lvRightMean`. -/
lemma lvRightMean_def (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (f : LVVert M op n → ℝ) :
    lvRightMean M op n f =
      (1 / (lvBdySize M op n : ℝ)) * ∑ w : Fin (lvBdySize M op n), f (lvRight w) := by rfl

private lemma sum_fin_lvBdySize_zero (M : ℕ) (op : ℕ → StepKind)
    (g : Fin (lvBdySize M op 0) → ℝ) :
    ∑ w : Fin (lvBdySize M op 0), g w = g ⟨0, zero_lt_one⟩ := by
  change ∑ w : Fin 1, g w = g (0 : Fin 1)
  exact Fin.sum_univ_one g

private lemma sum_lvVert_zero (M : ℕ) (op : ℕ → StepKind) (g : LVVert M op 0 → ℝ) :
    ∑ u : LVVert M op 0, g u =
      g (lvLeft ⟨0, zero_lt_one⟩) + g (lvRight ⟨0, zero_lt_one⟩) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, sum_fin_lvBdySize_zero, sum_fin_lvBdySize_zero]
  have hE : ∑ x : LVIntV M op 0, g (lvInt x) = 0 := by change ∑ x : Empty, _ = 0; simp
  rw [hE, add_zero]

private lemma lvLeftMean_zero (M : ℕ) (op : ℕ → StepKind) (f : LVVert M op 0 → ℝ) :
    lvLeftMean M op 0 f = f (lvLeft ⟨0, zero_lt_one⟩) := by
  rw [lvLeftMean, sum_fin_lvBdySize_zero]
  change (1 / ((1 : ℕ) : ℝ)) * _ = _
  rw [Nat.cast_one, div_one, one_mul]

private lemma lvRightMean_zero (M : ℕ) (op : ℕ → StepKind) (f : LVVert M op 0 → ℝ) :
    lvRightMean M op 0 f = f (lvRight ⟨0, zero_lt_one⟩) := by
  rw [lvRightMean, sum_fin_lvBdySize_zero]
  change (1 / ((1 : ℕ) : ℝ)) * _ = _
  rw [Nat.cast_one, div_one, one_mul]

private lemma lvAdj_zero_left_left (M : ℕ) (op : ℕ → StepKind) :
    ¬ lvAdj M op 0 (lvLeft ⟨0, zero_lt_one⟩) (lvLeft ⟨0, zero_lt_one⟩) :=
  lvAdj_irrefl _

private lemma lvAdj_zero_right_right (M : ℕ) (op : ℕ → StepKind) :
    ¬ lvAdj M op 0 (lvRight ⟨0, zero_lt_one⟩) (lvRight ⟨0, zero_lt_one⟩) :=
  lvAdj_irrefl _

private lemma lvAdj_zero_left_right (M : ℕ) (op : ℕ → StepKind) :
    lvAdj M op 0 (lvLeft ⟨0, zero_lt_one⟩) (lvRight ⟨0, zero_lt_one⟩) :=
  Or.inl ⟨rfl, rfl⟩

private lemma lvAdj_zero_right_left (M : ℕ) (op : ℕ → StepKind) :
    lvAdj M op 0 (lvRight ⟨0, zero_lt_one⟩) (lvLeft ⟨0, zero_lt_one⟩) :=
  Or.inr ⟨rfl, rfl⟩

private lemma lvDirEnergy_zero (M : ℕ) (op : ℕ → StepKind) (f : LVVert M op 0 → ℝ) :
    lvDirEnergy M op 0 f =
      2 * (f (lvLeft ⟨0, zero_lt_one⟩) - f (lvRight ⟨0, zero_lt_one⟩)) ^ 2 := by
  rw [lvDirEnergy, sum_lvVert_zero]
  simp_rw [sum_lvVert_zero]
  rw [ite_eq_right (lvAdj_zero_left_left M op), ite_eq_left (lvAdj_zero_left_right M op),
    ite_eq_left (lvAdj_zero_right_left M op), ite_eq_right (lvAdj_zero_right_right M op)]
  ring

private lemma lvCellMean_zero (M : ℕ) (op : ℕ → StepKind) (f : LVVert M op 0 → ℝ) :
    lvCellMean M op 0 f =
      (f (lvLeft ⟨0, zero_lt_one⟩) + f (lvRight ⟨0, zero_lt_one⟩)) / 2 := by
  rw [lvCellMean, lvEdgeCount_zero, sum_lvVert_zero,
    (lvDeg_bdy_eq_one M op 0).1 ⟨0, zero_lt_one⟩,
    (lvDeg_bdy_eq_one M op 0).2 ⟨0, zero_lt_one⟩, Nat.cast_one]
  ring

/-- `lvCellMean` on level `n + 1` is the uniform average of the subcell means. -/
theorem lvCellMean_succ {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ)
    (f : LVVert M op (n + 1) → ℝ) :
    lvCellMean M op (n + 1) f =
      (1 / (stepCopyCount M (op n) : ℝ)) *
        ∑ i : CopyIdx M (op n), lvCellMean M op n (f ∘ lvEmbedCopy M op n i) := by
  have hEn : (0 : ℝ) < (lvEdgeCount M op n : ℝ) := by exact_mod_cast lvEdgeCount_pos hM op n
  have hC : (0 : ℝ) < (stepCopyCount M (op n) : ℝ) := by
    cases op n <;>
      simp only [stepCopyCount_series, stepCopyCount_parallel, stepCopyCount_branch] <;>
      positivity
  simp only [lvCellMean, lvDeg_sum_succ, lvEdgeCount_succ, Nat.cast_mul, Function.comp_apply]
  rw [← Finset.mul_sum]
  field_simp [hEn.ne', hC.ne']

private noncomputable def stepLeftMean (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (k : StepKind)
    (f : StepVert (stepNextBdy M (lvBdySize M op n) k)
      (StepIntV M (lvBdySize M op n) (LVIntV M op n) k) → ℝ) : ℝ :=
  (1 / (stepNextBdy M (lvBdySize M op n) k : ℝ)) *
    ∑ w : Fin (stepNextBdy M (lvBdySize M op n) k), f (lvLeft w)

private noncomputable def stepRightMean (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (k : StepKind)
    (f : StepVert (stepNextBdy M (lvBdySize M op n) k)
      (StepIntV M (lvBdySize M op n) (LVIntV M op n) k) → ℝ) : ℝ :=
  (1 / (stepNextBdy M (lvBdySize M op n) k : ℝ)) *
    ∑ w : Fin (stepNextBdy M (lvBdySize M op n) k), f (lvRight w)

private noncomputable def stepMidMean (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (k : StepKind)
    (f : StepVert (stepNextBdy M (lvBdySize M op n) k)
      (StepIntV M (lvBdySize M op n) (LVIntV M op n) k) → ℝ) : ℝ :=
  (1 / (lvBdySize M op n : ℝ)) * ∑ w : Fin (lvBdySize M op n), f (lvInt (stepMid k w))

/-- Sharp quadratic resistance bound between left and right boundary means:
`(lvLeftMean - lvRightMean)^2 ≤ (1 / 2) * lvCellRes * lvDirEnergy`. -/
theorem lv_sq_leftMean_sub_rightMean_le {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) :
    ∀ (n : ℕ) (f : LVVert M op n → ℝ),
      (lvLeftMean M op n f - lvRightMean M op n f) ^ 2 ≤
        (1 / 2) * lvCellRes M op n * lvDirEnergy M op n f
  | 0, f => by
    rw [lvLeftMean_zero, lvRightMean_zero, lvCellRes_zero, lvDirEnergy_zero]
    nlinarith [sq_nonneg (f (lvLeft ⟨0, zero_lt_one⟩) - f (lvRight ⟨0, zero_lt_one⟩))]
  | n + 1, f => by
    have ih := lv_sq_leftMean_sub_rightMean_le (M := M) hM op n
    have hRn : 0 ≤ lvCellRes M op n := (lvCellRes_pos hM op n).le
    have hb_pos : (0 : ℝ) < (lvBdySize M op n : ℝ) := by exact_mod_cast lvBdySize_pos hM op n
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hstep : ∀ (k : StepKind)
        (g : StepVert (stepNextBdy M (lvBdySize M op n) k)
          (StepIntV M (lvBdySize M op n) (LVIntV M op n) k) → ℝ),
        (stepLeftMean M op n k g - stepRightMean M op n k g) ^ 2 ≤
          (1 / 2) * (stepResMult M k * lvCellRes M op n) *
            ∑ i : CopyIdx M k,
              lvDirEnergy M op n
                (g ∘ stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i) := by
      intro k g
      let midMean := stepMidMean M op n k g
      cases k with
      | series =>
        rw [stepResMult_series, sum_copyIdx_series]
        have h0 := ih (g ∘ stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .series false)
        have h1 := ih (g ∘ stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .series true)
        change (stepLeftMean M op n .series g - midMean) ^ 2 ≤ _ at h0
        change (midMean - stepRightMean M op n .series g) ^ 2 ≤ _ at h1
        set a := stepLeftMean M op n .series g - midMean
        set b := midMean - stepRightMean M op n .series g
        have hab : stepLeftMean M op n .series g - stepRightMean M op n .series g = a + b := by
          ring
        rw [hab]
        nlinarith [sq_nonneg (a - b)]
      | parallel =>
        rw [stepResMult_parallel, sum_copyIdx_parallel]
        let emb := stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .parallel
        have hL : stepLeftMean M op n .parallel g =
            (1 / (M : ℝ)) * ∑ j : Fin M, lvLeftMean M op n (g ∘ emb (false, j)) := by
          simp only [stepLeftMean, lvLeftMean, Nat.cast_mul, Function.comp_apply]
          rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← Finset.mul_sum]
          change (1 / ((M : ℝ) * (lvBdySize M op n : ℝ))) * _ = _
          field_simp [hMpos.ne', hb_pos.ne']
          rfl
        have hR : stepRightMean M op n .parallel g =
            (1 / (M : ℝ)) * ∑ j : Fin M, lvRightMean M op n (g ∘ emb (true, j)) := by
          simp only [stepRightMean, lvRightMean, Nat.cast_mul, Function.comp_apply]
          rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← Finset.mul_sum]
          change (1 / ((M : ℝ) * (lvBdySize M op n : ℝ))) * _ = _
          field_simp [hMpos.ne', hb_pos.ne']
          rfl
        rw [hL, hR, ← mul_sub, ← Finset.sum_sub_distrib, mul_pow]
        have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M)))
          (f := fun j ↦ lvLeftMean M op n (g ∘ emb (false, j)) -
            lvRightMean M op n (g ∘ emb (true, j)))
        rw [Finset.card_univ, Fintype.card_fin] at hcs
        have hterm : ∀ j : Fin M,
            (lvLeftMean M op n (g ∘ emb (false, j)) -
              lvRightMean M op n (g ∘ emb (true, j))) ^ 2 ≤
            lvCellRes M op n *
              (lvDirEnergy M op n (g ∘ emb (false, j)) +
               lvDirEnergy M op n (g ∘ emb (true, j))) := fun j ↦ by
          have h0 := ih (g ∘ emb (false, j))
          have h1 := ih (g ∘ emb (true, j))
          change (lvLeftMean M op n (g ∘ emb (false, j)) - midMean) ^ 2 ≤ _ at h0
          change (midMean - lvRightMean M op n (g ∘ emb (true, j))) ^ 2 ≤ _ at h1
          set a := lvLeftMean M op n (g ∘ emb (false, j)) - midMean
          set b := midMean - lvRightMean M op n (g ∘ emb (true, j))
          have hab : lvLeftMean M op n (g ∘ emb (false, j)) -
              lvRightMean M op n (g ∘ emb (true, j)) = a + b := by ring
          rw [hab]
          nlinarith [sq_nonneg (a - b)]
        calc (1 / (M : ℝ)) ^ 2 * (∑ j : Fin M, _) ^ 2
            ≤ (1 / (M : ℝ)) ^ 2 * ((M : ℝ) * ∑ j : Fin M, _) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ ≤ (1 / (M : ℝ)) ^ 2 * ((M : ℝ) * ∑ j : Fin M,
                lvCellRes M op n *
                  (lvDirEnergy M op n (g ∘ emb (false, j)) +
                   lvDirEnergy M op n (g ∘ emb (true, j)))) := by
              gcongr with j; exact hterm j
          _ = (1 / 2) * (2 / (M : ℝ) * lvCellRes M op n) *
                (∑ j : Fin M, lvDirEnergy M op n (g ∘ emb (false, j)) +
                 ∑ j : Fin M, lvDirEnergy M op n (g ∘ emb (true, j))) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
              field_simp [hMpos.ne']
      | branch =>
        rw [stepResMult_branch, sum_copyIdx_branch]
        let emb := stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .branch
        have h0 := ih (g ∘ emb (Sum.inl false))
        have h1 := ih (g ∘ emb (Sum.inl true))
        change (stepLeftMean M op n .branch g - midMean) ^ 2 ≤ _ at h0
        change (midMean - stepRightMean M op n .branch g) ^ 2 ≤ _ at h1
        have hhang : 0 ≤ ∑ j : Fin (2 * M - 2), lvDirEnergy M op n (g ∘ emb (Sum.inr j)) :=
          Finset.sum_nonneg fun _ _ ↦ lvDirEnergy_nonneg _ _ _ _
        set a := stepLeftMean M op n .branch g - midMean
        set b := midMean - stepRightMean M op n .branch g
        have hab : stepLeftMean M op n .branch g - stepRightMean M op n .branch g = a + b := by
          ring
        rw [hab]
        nlinarith [sq_nonneg (a - b)]
    rw [lvCellRes_succ, lvDirEnergy_succ]
    exact hstep (op n) f

private lemma sq_branch_weighted_cs {M : ℕ} (hM : 1 ≤ M) {R E₀ E₁ Eh a b c S : ℝ}
    (hR : 0 ≤ R) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hEh : 0 ≤ Eh)
    (ha : a ^ 2 ≤ R * E₀) (hb : b ^ 2 ≤ R * E₀) (hc : c ^ 2 ≤ R * E₁)
    (hS : S ^ 2 ≤ (2 * (M : ℝ) - 2) * R * Eh) (hS1 : M = 1 → S = 0) :
    ((a + (2 * (M : ℝ) - 1) * b + c + S) / (2 * (M : ℝ))) ^ 2 ≤
      2 * R * (E₀ + E₁ + Eh) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  rw [div_pow, div_le_iff₀ (by positivity)]
  by_cases hM_eq1 : M = 1
  · have hS0 : S = 0 := hS1 hM_eq1
    subst hM_eq1
    simp only [Nat.cast_one, hS0]
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2 * c)]
  · have hM_gt1 : 1 < (M : ℝ) := by
      have : 2 ≤ M := by omega
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
      linarith
    have hd_pos : 0 < 2 * (M : ℝ) - 2 := by linarith
    have h2 : (a + (2 * (M : ℝ) - 1) * b + c + S) ^ 2 ≤
        (4 * (M : ℝ) - 1) *
          (a ^ 2 + (2 * (M : ℝ) - 1) * b ^ 2 + c ^ 2 + S ^ 2 / (2 * (M : ℝ) - 2)) := by
      have hq1 := mul_nonneg (by linarith : 0 ≤ 2 * (M : ℝ) - 1) (sq_nonneg (a - b))
      have hq2 := sq_nonneg (a - c)
      have hq3 := mul_nonneg (by linarith : 0 ≤ 2 * (M : ℝ) - 1) (sq_nonneg (b - c))
      have hq4 := sq_nonneg ((2 * (M : ℝ) - 2) * a - S)
      have hq5 := mul_nonneg (by linarith : 0 ≤ 2 * (M : ℝ) - 1)
        (sq_nonneg ((2 * (M : ℝ) - 2) * b - S))
      have hq6 := sq_nonneg ((2 * (M : ℝ) - 2) * c - S)
      have hmul : (2 * (M : ℝ) - 2) * (a + (2 * (M : ℝ) - 1) * b + c + S) ^ 2 ≤
          (2 * (M : ℝ) - 2) * ((4 * (M : ℝ) - 1) *
            (a ^ 2 + (2 * (M : ℝ) - 1) * b ^ 2 + c ^ 2 + S ^ 2 / (2 * (M : ℝ) - 2))) := by
        have hdiv : (2 * (M : ℝ) - 2) * (S ^ 2 / (2 * (M : ℝ) - 2)) = S ^ 2 :=
          mul_div_cancel₀ _ hd_pos.ne'
        nlinarith
      exact le_of_mul_le_mul_left hmul hd_pos
    have hSdiv : S ^ 2 / (2 * (M : ℝ) - 2) ≤ R * Eh :=
      (div_le_iff₀ hd_pos).mpr (by linarith)
    have hsum_bound : a ^ 2 + (2 * (M : ℝ) - 1) * b ^ 2 + c ^ 2 + S ^ 2 / (2 * (M : ℝ) - 2) ≤
        (2 * (M : ℝ)) * R * (E₀ + E₁ + Eh) := by nlinarith
    have h4M : (4 * (M : ℝ) - 1) * (2 * (M : ℝ)) ≤ 2 * (2 * (M : ℝ)) ^ 2 := by nlinarith
    have hRHS_nn : 0 ≤ R * (E₀ + E₁ + Eh) := mul_nonneg hR (by linarith)
    nlinarith

/-- Quadratic resistance bound from each boundary mean to the cell mean:
`(lvLeftMean - lvCellMean)^2 ≤ (1 / 2) * lvCellRes * lvDirEnergy` and
`(lvRightMean - lvCellMean)^2 ≤ (1 / 2) * lvCellRes * lvDirEnergy`. -/
theorem lv_sq_bdyMean_sub_cellMean_le {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) :
    ∀ (n : ℕ) (f : LVVert M op n → ℝ),
      (lvLeftMean M op n f - lvCellMean M op n f) ^ 2 ≤
        (1 / 2) * lvCellRes M op n * lvDirEnergy M op n f ∧
      (lvRightMean M op n f - lvCellMean M op n f) ^ 2 ≤
        (1 / 2) * lvCellRes M op n * lvDirEnergy M op n f
  | 0, f => by
    rw [lvLeftMean_zero, lvRightMean_zero, lvCellMean_zero M, lvCellRes, lvDirEnergy_zero]
    constructor <;>
      nlinarith [sq_nonneg (f (lvLeft ⟨0, zero_lt_one⟩) - f (lvRight ⟨0, zero_lt_one⟩))]
  | n + 1, f => by
    have ih := lv_sq_bdyMean_sub_cellMean_le (M := M) hM op n
    have hLR := lv_sq_leftMean_sub_rightMean_le (M := M) hM op n
    have hRn : 0 ≤ lvCellRes M op n := (lvCellRes_pos hM op n).le
    have hb_pos : (0 : ℝ) < (lvBdySize M op n : ℝ) := by exact_mod_cast lvBdySize_pos hM op n
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hstep : ∀ (k : StepKind)
        (g : StepVert (stepNextBdy M (lvBdySize M op n) k)
          (StepIntV M (lvBdySize M op n) (LVIntV M op n) k) → ℝ),
        let cMean := (1 / (stepCopyCount M k : ℝ)) *
          ∑ i : CopyIdx M k,
            lvCellMean M op n (g ∘ stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i)
        let dirE := ∑ i : CopyIdx M k,
          lvDirEnergy M op n (g ∘ stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i)
        (stepLeftMean M op n k g - cMean) ^ 2 ≤
          (1 / 2) * (stepResMult M k * lvCellRes M op n) * dirE ∧
        (stepRightMean M op n k g - cMean) ^ 2 ≤
          (1 / 2) * (stepResMult M k * lvCellRes M op n) * dirE := by
      intro k g
      dsimp only
      let midMean := stepMidMean M op n k g
      cases k with
      | series =>
        rw [stepResMult_series, stepCopyCount_series, sum_copyIdx_series, sum_copyIdx_series]
        let emb := stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .series
        let g₀ := g ∘ emb false
        let g₁ := g ∘ emb true
        have h0L := (ih g₀).1; have h0R := (ih g₀).2; have h0LR := hLR g₀
        have h1L := (ih g₁).1; have h1R := (ih g₁).2; have h1LR := hLR g₁
        change (midMean - lvCellMean M op n g₀) ^ 2 ≤ _ at h0R
        change (lvLeftMean M op n g₀ - midMean) ^ 2 ≤ _ at h0LR
        change (midMean - lvCellMean M op n g₁) ^ 2 ≤ _ at h1L
        change (midMean - lvRightMean M op n g₁) ^ 2 ≤ _ at h1LR
        change (lvLeftMean M op n g₀ - _) ^ 2 ≤ _ ∧ (lvRightMean M op n g₁ - _) ^ 2 ≤ _
        constructor
        · set a := lvLeftMean M op n g₀ - lvCellMean M op n g₀
          set b := lvLeftMean M op n g₀ - midMean
          set c := midMean - lvCellMean M op n g₁
          have heq : lvLeftMean M op n g₀ -
              (1 / ((2 : ℕ) : ℝ)) * (lvCellMean M op n g₀ + lvCellMean M op n g₁) =
              (a + b + c) / 2 := by push_cast; ring
          rw [heq]
          nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2 * c)]
        · set a := lvRightMean M op n g₁ - lvCellMean M op n g₁
          set b := lvRightMean M op n g₁ - midMean
          set c := midMean - lvCellMean M op n g₀
          have heq : lvRightMean M op n g₁ -
              (1 / ((2 : ℕ) : ℝ)) * (lvCellMean M op n g₀ + lvCellMean M op n g₁) =
              (a + b + c) / 2 := by push_cast; ring
          rw [heq]
          have h1RL : b ^ 2 ≤ (1 / 2) * lvCellRes M op n * lvDirEnergy M op n g₁ := by
            rw [show b ^ 2 = (midMean - lvRightMean M op n g₁) ^ 2 by dsimp only [b]; ring]
            exact h1LR
          nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2 * c)]
      | parallel =>
        rw [stepResMult_parallel, stepCopyCount_parallel, sum_copyIdx_parallel,
          sum_copyIdx_parallel]
        let emb := stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .parallel
        have hL : stepLeftMean M op n .parallel g =
            (1 / (M : ℝ)) * ∑ j : Fin M, lvLeftMean M op n (g ∘ emb (false, j)) := by
          simp only [stepLeftMean, lvLeftMean, Nat.cast_mul, Function.comp_apply]
          rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← Finset.mul_sum]
          change (1 / ((M : ℝ) * (lvBdySize M op n : ℝ))) * _ = _
          field_simp [hMpos.ne', hb_pos.ne']
          rfl
        have hR : stepRightMean M op n .parallel g =
            (1 / (M : ℝ)) * ∑ j : Fin M, lvRightMean M op n (g ∘ emb (true, j)) := by
          simp only [stepRightMean, lvRightMean, Nat.cast_mul, Function.comp_apply]
          rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← Finset.mul_sum]
          change (1 / ((M : ℝ) * (lvBdySize M op n : ℝ))) * _ = _
          field_simp [hMpos.ne', hb_pos.ne']
          rfl
        rw [hL, hR, Nat.cast_mul, Nat.cast_ofNat]
        constructor
        · have hsplit : (1 / (M : ℝ)) *
              ∑ j : Fin M, lvLeftMean M op n (g ∘ emb (false, j)) -
              1 / (2 * (M : ℝ)) *
                (∑ j : Fin M, lvCellMean M op n (g ∘ emb (false, j)) +
                 ∑ j : Fin M, lvCellMean M op n (g ∘ emb (true, j))) =
              (1 / (2 * (M : ℝ))) * ∑ j : Fin M,
                ((lvLeftMean M op n (g ∘ emb (false, j)) -
                  lvCellMean M op n (g ∘ emb (false, j))) +
                 (lvLeftMean M op n (g ∘ emb (false, j)) - midMean) +
                 (midMean - lvCellMean M op n (g ∘ emb (true, j)))) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
          rw [hsplit, mul_pow]
          have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M)))
            (f := fun j ↦
              (lvLeftMean M op n (g ∘ emb (false, j)) -
                lvCellMean M op n (g ∘ emb (false, j))) +
              (lvLeftMean M op n (g ∘ emb (false, j)) - midMean) +
              (midMean - lvCellMean M op n (g ∘ emb (true, j))))
          rw [Finset.card_univ, Fintype.card_fin] at hcs
          have hterm : ∀ j : Fin M,
              ((lvLeftMean M op n (g ∘ emb (false, j)) -
                lvCellMean M op n (g ∘ emb (false, j))) +
               (lvLeftMean M op n (g ∘ emb (false, j)) - midMean) +
               (midMean - lvCellMean M op n (g ∘ emb (true, j)))) ^ 2 ≤
              4 * lvCellRes M op n *
                (lvDirEnergy M op n (g ∘ emb (false, j)) +
                 lvDirEnergy M op n (g ∘ emb (true, j))) := fun j ↦ by
            have h0L := (ih (g ∘ emb (false, j))).1
            have h0LR := hLR (g ∘ emb (false, j))
            have h1L := (ih (g ∘ emb (true, j))).1
            change (lvLeftMean M op n (g ∘ emb (false, j)) - midMean) ^ 2 ≤ _ at h0LR
            change (midMean - lvCellMean M op n (g ∘ emb (true, j))) ^ 2 ≤ _ at h1L
            set a := lvLeftMean M op n (g ∘ emb (false, j)) -
              lvCellMean M op n (g ∘ emb (false, j))
            set b := lvLeftMean M op n (g ∘ emb (false, j)) - midMean
            set c := midMean - lvCellMean M op n (g ∘ emb (true, j))
            nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2 * c)]
          calc (1 / (2 * (M : ℝ))) ^ 2 * (∑ j : Fin M, _) ^ 2
              ≤ (1 / (2 * (M : ℝ))) ^ 2 * ((M : ℝ) * ∑ j : Fin M, _) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
            _ ≤ (1 / (2 * (M : ℝ))) ^ 2 * ((M : ℝ) * ∑ j : Fin M,
                  4 * lvCellRes M op n *
                    (lvDirEnergy M op n (g ∘ emb (false, j)) +
                     lvDirEnergy M op n (g ∘ emb (true, j)))) := by
                gcongr with j; exact hterm j
            _ = (1 / 2) * (2 / (M : ℝ) * lvCellRes M op n) *
                  (∑ j : Fin M, lvDirEnergy M op n (g ∘ emb (false, j)) +
                   ∑ j : Fin M, lvDirEnergy M op n (g ∘ emb (true, j))) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib]
                field_simp [hMpos.ne']; ring
        · have hsplit : (1 / (M : ℝ)) *
              ∑ j : Fin M, lvRightMean M op n (g ∘ emb (true, j)) -
              1 / (2 * (M : ℝ)) *
                (∑ j : Fin M, lvCellMean M op n (g ∘ emb (false, j)) +
                 ∑ j : Fin M, lvCellMean M op n (g ∘ emb (true, j))) =
              (1 / (2 * (M : ℝ))) * ∑ j : Fin M,
                ((lvRightMean M op n (g ∘ emb (true, j)) -
                  lvCellMean M op n (g ∘ emb (true, j))) +
                 (lvRightMean M op n (g ∘ emb (true, j)) - midMean) +
                 (midMean - lvCellMean M op n (g ∘ emb (false, j)))) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
          rw [hsplit, mul_pow]
          have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M)))
            (f := fun j ↦
              (lvRightMean M op n (g ∘ emb (true, j)) -
                lvCellMean M op n (g ∘ emb (true, j))) +
              (lvRightMean M op n (g ∘ emb (true, j)) - midMean) +
              (midMean - lvCellMean M op n (g ∘ emb (false, j))))
          rw [Finset.card_univ, Fintype.card_fin] at hcs
          have hterm : ∀ j : Fin M,
              ((lvRightMean M op n (g ∘ emb (true, j)) -
                lvCellMean M op n (g ∘ emb (true, j))) +
               (lvRightMean M op n (g ∘ emb (true, j)) - midMean) +
               (midMean - lvCellMean M op n (g ∘ emb (false, j)))) ^ 2 ≤
              4 * lvCellRes M op n *
                (lvDirEnergy M op n (g ∘ emb (false, j)) +
                 lvDirEnergy M op n (g ∘ emb (true, j))) := fun j ↦ by
            have h1R := (ih (g ∘ emb (true, j))).2
            have h1LR := hLR (g ∘ emb (true, j))
            have h0R := (ih (g ∘ emb (false, j))).2
            change (midMean - lvRightMean M op n (g ∘ emb (true, j))) ^ 2 ≤ _ at h1LR
            change (midMean - lvCellMean M op n (g ∘ emb (false, j))) ^ 2 ≤ _ at h0R
            set a := lvRightMean M op n (g ∘ emb (true, j)) -
              lvCellMean M op n (g ∘ emb (true, j))
            set b := lvRightMean M op n (g ∘ emb (true, j)) - midMean
            set c := midMean - lvCellMean M op n (g ∘ emb (false, j))
            have h1RL : b ^ 2 ≤
                (1 / 2) * lvCellRes M op n * lvDirEnergy M op n (g ∘ emb (true, j)) := by
              rw [show b ^ 2 = (midMean - lvRightMean M op n (g ∘ emb (true, j))) ^ 2 by
                dsimp only [b]; ring]
              exact h1LR
            nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2 * c)]
          calc (1 / (2 * (M : ℝ))) ^ 2 * (∑ j : Fin M, _) ^ 2
              ≤ (1 / (2 * (M : ℝ))) ^ 2 * ((M : ℝ) * ∑ j : Fin M, _) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
            _ ≤ (1 / (2 * (M : ℝ))) ^ 2 * ((M : ℝ) * ∑ j : Fin M,
                  4 * lvCellRes M op n *
                    (lvDirEnergy M op n (g ∘ emb (false, j)) +
                     lvDirEnergy M op n (g ∘ emb (true, j)))) := by
                gcongr with j; exact hterm j
            _ = (1 / 2) * (2 / (M : ℝ) * lvCellRes M op n) *
                  (∑ j : Fin M, lvDirEnergy M op n (g ∘ emb (false, j)) +
                   ∑ j : Fin M, lvDirEnergy M op n (g ∘ emb (true, j))) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib]
                field_simp [hMpos.ne']; ring
      | branch =>
        rw [stepResMult_branch, stepCopyCount_branch, sum_copyIdx_branch, sum_copyIdx_branch,
          Nat.cast_mul, Nat.cast_ofNat]
        let emb := stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .branch
        let g₀ := g ∘ emb (Sum.inl false)
        let g₁ := g ∘ emb (Sum.inl true)
        have hRn_half : 0 ≤ (1 / 2) * lvCellRes M op n := by positivity
        have hcard_hang : ((2 * M - 2 : ℕ) : ℝ) = 2 * (M : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        set S_hang := ∑ j : Fin (2 * M - 2), (midMean - lvCellMean M op n (g ∘ emb (Sum.inr j)))
        set E_hang := ∑ j : Fin (2 * M - 2), lvDirEnergy M op n (g ∘ emb (Sum.inr j))
        have hE_hang_nn : 0 ≤ E_hang := Finset.sum_nonneg fun _ _ ↦ lvDirEnergy_nonneg _ _ _ _
        have hhang_cs : S_hang ^ 2 ≤
            (2 * (M : ℝ) - 2) * ((1 / 2) * lvCellRes M op n) * E_hang := by
          have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (2 * M - 2))))
            (f := fun j ↦ midMean - lvCellMean M op n (g ∘ emb (Sum.inr j)))
          rw [Finset.card_univ, Fintype.card_fin, hcard_hang] at hcs
          have hle : ∑ j : Fin (2 * M - 2),
              (midMean - lvCellMean M op n (g ∘ emb (Sum.inr j))) ^ 2 ≤
              (1 / 2) * lvCellRes M op n * E_hang := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj := (ih (g ∘ emb (Sum.inr j))).1
            exact hj
          have hd_nn : 0 ≤ 2 * (M : ℝ) - 2 := by
            have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
            linarith
          calc S_hang ^ 2
              ≤ (2 * (M : ℝ) - 2) * ∑ j : Fin (2 * M - 2), _ := hcs
            _ ≤ (2 * (M : ℝ) - 2) * ((1 / 2) * lvCellRes M op n * E_hang) :=
                mul_le_mul_of_nonneg_left hle hd_nn
            _ = (2 * (M : ℝ) - 2) * ((1 / 2) * lvCellRes M op n) * E_hang := by ring
        have hS1 : M = 1 → S_hang = 0 := fun hM1 ↦ by subst hM1; simp [S_hang]
        have hsum_mid : (∑ j : Fin (2 * M - 2), lvCellMean M op n (g ∘ emb (Sum.inr j))) =
            (2 * (M : ℝ) - 2) * midMean - S_hang := by
          have h1 : S_hang = (2 * (M : ℝ) - 2) * midMean -
              ∑ j : Fin (2 * M - 2), lvCellMean M op n (g ∘ emb (Sum.inr j)) := by
            dsimp only [S_hang]
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, hcard_hang]
          linarith
        have h0L := (ih g₀).1; have h0R := (ih g₀).2; have h0LR := hLR g₀
        have h1L := (ih g₁).1; have h1R := (ih g₁).2; have h1LR := hLR g₁
        change (midMean - lvCellMean M op n g₀) ^ 2 ≤ _ at h0R
        change (lvLeftMean M op n g₀ - midMean) ^ 2 ≤ _ at h0LR
        change (midMean - lvCellMean M op n g₁) ^ 2 ≤ _ at h1L
        change (midMean - lvRightMean M op n g₁) ^ 2 ≤ _ at h1LR
        change (lvLeftMean M op n g₀ - _) ^ 2 ≤ _ ∧ (lvRightMean M op n g₁ - _) ^ 2 ≤ _
        constructor
        · set a := lvLeftMean M op n g₀ - lvCellMean M op n g₀
          set b := lvLeftMean M op n g₀ - midMean
          set c := midMean - lvCellMean M op n g₁
          have heq : lvLeftMean M op n g₀ -
              1 / (2 * (M : ℝ)) * (lvCellMean M op n g₀ + lvCellMean M op n g₁ +
                ∑ j : Fin (2 * M - 2), lvCellMean M op n (g ∘ emb (Sum.inr j))) =
              (a + (2 * (M : ℝ) - 1) * b + c + S_hang) / (2 * (M : ℝ)) := by
            rw [hsum_mid]; field_simp [hMpos.ne']; ring
          rw [heq]
          have hres := sq_branch_weighted_cs hM hRn_half (lvDirEnergy_nonneg _ _ _ _)
            (lvDirEnergy_nonneg _ _ _ _) hE_hang_nn h0L h0LR h1L hhang_cs hS1
          linarith
        · set a := lvRightMean M op n g₁ - lvCellMean M op n g₁
          set b := lvRightMean M op n g₁ - midMean
          set c := midMean - lvCellMean M op n g₀
          have heq : lvRightMean M op n g₁ -
              1 / (2 * (M : ℝ)) * (lvCellMean M op n g₀ + lvCellMean M op n g₁ +
                ∑ j : Fin (2 * M - 2), lvCellMean M op n (g ∘ emb (Sum.inr j))) =
              (a + (2 * (M : ℝ) - 1) * b + c + S_hang) / (2 * (M : ℝ)) := by
            rw [hsum_mid]; field_simp [hMpos.ne']; ring
          have h1RL : b ^ 2 ≤ (1 / 2) * lvCellRes M op n * lvDirEnergy M op n g₁ := by
            rw [show b ^ 2 = (midMean - lvRightMean M op n g₁) ^ 2 by dsimp only [b]; ring]
            exact h1LR
          rw [heq]
          have hres := sq_branch_weighted_cs hM hRn_half (lvDirEnergy_nonneg _ _ _ _)
            (lvDirEnergy_nonneg _ _ _ _) hE_hang_nn h1R h1RL h0R hhang_cs hS1
          linarith
    rw [lvCellRes_succ, lvDirEnergy_succ, lvCellMean_succ hM]
    exact hstep (op n) f

private lemma sum_sq_sub_mean_le_copy_energy {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind)
    (n : ℕ) (f : LVVert M op (n + 1) → ℝ) :
    ∑ i : CopyIdx M (op n),
      (lvCellMean M op n (f ∘ lvEmbedCopy M op n i) - lvCellMean M op (n + 1) f) ^ 2 ≤
    lvCellRes M op n * lvDirEnergy M op (n + 1) f := by
  let midMean : ℝ := stepMidMean M op n (op n) f
  have hmin : ∑ i : CopyIdx M (op n),
      (lvCellMean M op n (f ∘ lvEmbedCopy M op n i) - lvCellMean M op (n + 1) f) ^ 2 ≤
      ∑ i : CopyIdx M (op n),
        (lvCellMean M op n (f ∘ lvEmbedCopy M op n i) - midMean) ^ 2 := by
    have hmean := lvCellMean_succ hM op n f
    have hCpos : (0 : ℝ) < (stepCopyCount M (op n) : ℝ) := by
      cases op n <;> simp only [stepCopyCount_series, stepCopyCount_parallel,
        stepCopyCount_branch] <;> positivity
    have hzero : ∑ i : CopyIdx M (op n),
        (lvCellMean M op n (f ∘ lvEmbedCopy M op n i) - lvCellMean M op (n + 1) f) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_copyIdx hM (op n),
        nsmul_eq_mul, hmean]
      field_simp [hCpos.ne']; ring
    have hexpand : ∑ i : CopyIdx M (op n),
        (lvCellMean M op n (f ∘ lvEmbedCopy M op n i) - midMean) ^ 2 =
        ∑ i : CopyIdx M (op n),
          (lvCellMean M op n (f ∘ lvEmbedCopy M op n i) - lvCellMean M op (n + 1) f) ^ 2 +
        (stepCopyCount M (op n) : ℝ) * (lvCellMean M op (n + 1) f - midMean) ^ 2 := by
      have hterm : ∀ i : CopyIdx M (op n),
          (lvCellMean M op n (f ∘ lvEmbedCopy M op n i) - midMean) ^ 2 =
          (lvCellMean M op n (f ∘ lvEmbedCopy M op n i) - lvCellMean M op (n + 1) f) ^ 2 +
          2 * (lvCellMean M op (n + 1) f - midMean) *
            (lvCellMean M op n (f ∘ lvEmbedCopy M op n i) - lvCellMean M op (n + 1) f) +
          (lvCellMean M op (n + 1) f - midMean) ^ 2 := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, card_copyIdx hM (op n), nsmul_eq_mul]
    linarith [mul_nonneg hCpos.le (sq_nonneg (lvCellMean M op (n + 1) f - midMean))]
  refine hmin.trans ?_
  rw [lvDirEnergy_succ, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hstep : ∀ (k : StepKind) (i : CopyIdx M k)
      (g : StepVert (stepNextBdy M (lvBdySize M op n) k)
        (StepIntV M (lvBdySize M op n) (LVIntV M op n) k) → ℝ),
      (lvCellMean M op n (g ∘ stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i) -
        stepMidMean M op n k g) ^ 2 ≤
      lvCellRes M op n *
        lvDirEnergy M op n (g ∘ stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i) := by
    intro k i g
    have hb := lv_sq_bdyMean_sub_cellMean_le hM op n
      (g ∘ stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i)
    have hnn : 0 ≤ lvCellRes M op n *
        lvDirEnergy M op n (g ∘ stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i) :=
      mul_nonneg (lvCellRes_pos hM op n).le (lvDirEnergy_nonneg _ _ _ _)
    cases k with
    | series =>
      cases i
      · rw [sub_sq_comm]; exact hb.2.trans (by rw [mul_assoc]; linarith)
      · rw [sub_sq_comm]; exact hb.1.trans (by rw [mul_assoc]; linarith)
    | parallel =>
      rcases i with ⟨t, j⟩
      cases t
      · rw [sub_sq_comm]; exact hb.2.trans (by rw [mul_assoc]; linarith)
      · rw [sub_sq_comm]; exact hb.1.trans (by rw [mul_assoc]; linarith)
    | branch =>
      rcases i with t | j
      · cases t
        · rw [sub_sq_comm]; exact hb.2.trans (by rw [mul_assoc]; linarith)
        · rw [sub_sq_comm]; exact hb.1.trans (by rw [mul_assoc]; linarith)
      · rw [sub_sq_comm]; exact hb.1.trans (by rw [mul_assoc]; linarith)
  exact hstep (op n) i f

/-- **Cell $L^2$ Poincaré inequality**: on every level-`n` Laakso–Vicsek cell, the
degree-weighted variance of `f` is bounded by $2 E_n R_n \cdot \mathcal{E}_n(f)$. -/
theorem lv_cell_poincare {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) :
    ∀ (n : ℕ) (f : LVVert M op n → ℝ),
      ∑ u : LVVert M op n, (f u - lvCellMean M op n f) ^ 2 * lvDeg M op n u ≤
        2 * (lvEdgeCount M op n : ℝ) * lvCellRes M op n * lvDirEnergy M op n f
  | 0, f => by
    rw [sum_lvVert_zero,
      (lvDeg_bdy_eq_one M op 0).1 ⟨0, zero_lt_one⟩,
      (lvDeg_bdy_eq_one M op 0).2 ⟨0, zero_lt_one⟩,
      lvCellMean_zero M, lvDirEnergy_zero, lvEdgeCount_zero, lvCellRes_zero, Nat.cast_one]
    nlinarith [sq_nonneg (f (lvLeft ⟨0, zero_lt_one⟩) - f (lvRight ⟨0, zero_lt_one⟩))]
  | n + 1, f => by
    have ih := lv_cell_poincare (M := M) hM op n
    have hEn_pos : (0 : ℝ) < (lvEdgeCount M op n : ℝ) := by
      exact_mod_cast lvEdgeCount_pos hM op n
    rw [lvDeg_sum_succ M op n (fun u ↦ (f u - lvCellMean M op (n + 1) f) ^ 2)]
    have hdecomp : ∀ i : CopyIdx M (op n),
        ∑ u' : LVVert M op n,
          (f (lvEmbedCopy M op n i u') - lvCellMean M op (n + 1) f) ^ 2 * lvDeg M op n u' =
        ∑ u' : LVVert M op n,
          (f (lvEmbedCopy M op n i u') - lvCellMean M op n (f ∘ lvEmbedCopy M op n i)) ^ 2 *
            lvDeg M op n u' +
        2 * (lvEdgeCount M op n : ℝ) *
          (lvCellMean M op n (f ∘ lvEmbedCopy M op n i) - lvCellMean M op (n + 1) f) ^ 2 := by
      intro i
      let g := f ∘ lvEmbedCopy M op n i
      have hzero : ∑ u' : LVVert M op n, (g u' - lvCellMean M op n g) * lvDeg M op n u' = 0 := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, lvDeg_sum_eq_two_mul_edgeCount hM op n,
          lvCellMean]
        field_simp [hEn_pos.ne']; ring
      have hterm : ∀ u' : LVVert M op n,
          (g u' - lvCellMean M op (n + 1) f) ^ 2 * lvDeg M op n u' =
          (g u' - lvCellMean M op n g) ^ 2 * lvDeg M op n u' +
          2 * (lvCellMean M op n g - lvCellMean M op (n + 1) f) *
            ((g u' - lvCellMean M op n g) * lvDeg M op n u') +
          (lvCellMean M op n g - lvCellMean M op (n + 1) f) ^ 2 * lvDeg M op n u' :=
        fun _ ↦ by ring
      change ∑ u' : LVVert M op n, (g u' - lvCellMean M op (n + 1) f) ^ 2 * lvDeg M op n u' = _
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
        lvDeg_sum_eq_two_mul_edgeCount hM op n]
      dsimp only [g, Function.comp_apply]; ring
    simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ i : CopyIdx M (op n), ∑ u' : LVVert M op n,
        (f (lvEmbedCopy M op n i u') - lvCellMean M op n (f ∘ lvEmbedCopy M op n i)) ^ 2 *
          lvDeg M op n u' ≤
        2 * (lvEdgeCount M op n : ℝ) * lvCellRes M op n * lvDirEnergy M op (n + 1) f := by
      rw [lvDirEnergy_succ, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ ih (f ∘ lvEmbedCopy M op n i)
    have h2 : 2 * (lvEdgeCount M op n : ℝ) *
        ∑ i : CopyIdx M (op n),
          (lvCellMean M op n (f ∘ lvEmbedCopy M op n i) - lvCellMean M op (n + 1) f) ^ 2 ≤
        2 * (lvEdgeCount M op n : ℝ) * (lvCellRes M op n * lvDirEnergy M op (n + 1) f) :=
      mul_le_mul_of_nonneg_left (sum_sq_sub_mean_le_copy_energy hM op n f) (by positivity)
    have hmono := four_mul_lvEdgeCount_mul_lvCellRes_le hM op n
    have hE_nn := lvDirEnergy_nonneg M op (n + 1) f
    calc _ ≤ 4 * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) *
            lvDirEnergy M op (n + 1) f := by linarith
      _ ≤ ((lvEdgeCount M op (n + 1) : ℝ) * lvCellRes M op (n + 1)) *
            lvDirEnergy M op (n + 1) f := mul_le_mul_of_nonneg_right hmono hE_nn
      _ ≤ 2 * (lvEdgeCount M op (n + 1) : ℝ) * lvCellRes M op (n + 1) *
            lvDirEnergy M op (n + 1) f := by
          have hprod_nn : 0 ≤ (lvEdgeCount M op (n + 1) : ℝ) * lvCellRes M op (n + 1) :=
            mul_nonneg (Nat.cast_nonneg _) (lvCellRes_pos hM op (n + 1)).le
          nlinarith

/-- Exact harmonic Dirichlet energy $\mathcal{E}_n(h_n) = 2 / R_n$. -/
theorem lvDirEnergy_lvHarm {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    lvDirEnergy M op n (lvHarm M op n) = 2 / lvCellRes M op n := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  induction n with
  | zero =>
    rw [lvDirEnergy_zero, lvCellRes_zero, lvHarm_left, lvHarm_right]
    norm_num
  | succ n ih =>
    have hRn : lvCellRes M op n ≠ 0 := (lvCellRes_pos hM op n).ne'
    have hscale : ∀ (c : ℝ) (g : LVVert M op n → ℝ),
        lvDirEnergy M op n (fun u ↦ (c + g u) / 2) = (1 / 4) * lvDirEnergy M op n g := by
      intro c g
      simp only [lvDirEnergy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring
    have hscale0 : ∀ (g : LVVert M op n → ℝ),
        lvDirEnergy M op n (fun u ↦ g u / 2) = (1 / 4) * lvDirEnergy M op n g := fun g ↦ by
      simpa using hscale 0 g
    have hstep : ∀ (k : StepKind),
        ∑ i : CopyIdx M k,
          lvDirEnergy M op n (stepHarm (fun x ↦ lvHarm M op n (lvInt x)) k ∘
            stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i) =
        2 / (stepResMult M k * lvCellRes M op n) := by
      intro k
      cases k with
      | series =>
        rw [stepResMult_series, sum_copyIdx_series]
        have h0 : stepHarm (fun x ↦ lvHarm M op n (lvInt x)) .series ∘
            stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .series false =
            fun u ↦ lvHarm M op n u / 2 := funext (lvHarm_stepEmbedCopy M op n .series false)
        have h1 : stepHarm (fun x ↦ lvHarm M op n (lvInt x)) .series ∘
            stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .series true =
            fun u ↦ (1 + lvHarm M op n u) / 2 := funext (lvHarm_stepEmbedCopy M op n .series true)
        rw [h0, h1, hscale0, hscale, ih]
        field_simp [hRn]; ring
      | parallel =>
        rw [stepResMult_parallel, sum_copyIdx_parallel]
        have h0 : ∀ j : Fin M,
            lvDirEnergy M op n (stepHarm (fun x ↦ lvHarm M op n (lvInt x)) .parallel ∘
              stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .parallel (false, j)) =
            (1 / 4) * (2 / lvCellRes M op n) := fun j ↦ by
          have hc : stepHarm (fun x ↦ lvHarm M op n (lvInt x)) .parallel ∘
              stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .parallel (false, j) =
              fun u ↦ lvHarm M op n u / 2 :=
            funext (lvHarm_stepEmbedCopy M op n .parallel (false, j))
          rw [hc, hscale0, ih]
        have h1 : ∀ j : Fin M,
            lvDirEnergy M op n (stepHarm (fun x ↦ lvHarm M op n (lvInt x)) .parallel ∘
              stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .parallel (true, j)) =
            (1 / 4) * (2 / lvCellRes M op n) := fun j ↦ by
          have hc : stepHarm (fun x ↦ lvHarm M op n (lvInt x)) .parallel ∘
              stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .parallel (true, j) =
              fun u ↦ (1 + lvHarm M op n u) / 2 :=
            funext (lvHarm_stepEmbedCopy M op n .parallel (true, j))
          rw [hc, hscale, ih]
        simp only [h0, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hRn, hMpos.ne']; ring
      | branch =>
        rw [stepResMult_branch, sum_copyIdx_branch]
        have h0 : stepHarm (fun x ↦ lvHarm M op n (lvInt x)) .branch ∘
            stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .branch (Sum.inl false) =
            fun u ↦ lvHarm M op n u / 2 :=
          funext (lvHarm_stepEmbedCopy M op n .branch (Sum.inl false))
        have h1 : stepHarm (fun x ↦ lvHarm M op n (lvInt x)) .branch ∘
            stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .branch (Sum.inl true) =
            fun u ↦ (1 + lvHarm M op n u) / 2 :=
          funext (lvHarm_stepEmbedCopy M op n .branch (Sum.inl true))
        have h2 : ∀ j : Fin (2 * M - 2),
            lvDirEnergy M op n (stepHarm (fun x ↦ lvHarm M op n (lvInt x)) .branch ∘
              stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .branch (Sum.inr j)) = 0 := by
          intro j
          have hc : stepHarm (fun x ↦ lvHarm M op n (lvInt x)) .branch ∘
              stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) .branch (Sum.inr j) =
              fun _ ↦ (1 / 2 : ℝ) :=
            funext (lvHarm_stepEmbedCopy M op n .branch (Sum.inr j))
          rw [hc]
          exact lvDirEnergy_const M op n (1 / 2)
        rw [h0, h1, hscale0, hscale, ih, Finset.sum_eq_zero fun j _ ↦ h2 j, add_zero]
        field_simp [hRn]; ring
    rw [lvDirEnergy_succ, lvCellRes_succ]
    exact hstep (op n)

private lemma lv_cell_cs_centered {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) :
    ∀ (n : ℕ) (f : LVVert M op n → ℝ),
      ∑ u : LVVert M op n, ∑ v : LVVert M op n,
        (if lvAdj M op n u v then
          (f u - lvCellMean M op n f) ^ 2 * (lvHarm M op n u - lvHarm M op n v) ^ 2
        else 0) ≤
      2 * lvDirEnergy M op n f
  | 0, f => by
    rw [sum_lvVert_zero]
    simp_rw [sum_lvVert_zero]
    rw [ite_eq_right (lvAdj_zero_left_left M op), ite_eq_left (lvAdj_zero_left_right M op),
      ite_eq_left (lvAdj_zero_right_left M op), ite_eq_right (lvAdj_zero_right_right M op),
      (lvHarm_bdy M op 0 ⟨0, zero_lt_one⟩).1, (lvHarm_bdy M op 0 ⟨0, zero_lt_one⟩).2,
      lvCellMean_zero M, lvDirEnergy_zero]
    nlinarith [sq_nonneg (f (lvLeft ⟨0, zero_lt_one⟩) - f (lvRight ⟨0, zero_lt_one⟩))]
  | n + 1, f => by
    have ih := lv_cell_cs_centered (M := M) hM op n
    have hRn_pos : 0 < lvCellRes M op n := lvCellRes_pos hM op n
    rw [lvSum_succ M op n (fun u v ↦
      (f u - lvCellMean M op (n + 1) f) ^ 2 * (lvHarm M op (n + 1) u - lvHarm M op (n + 1) v) ^ 2)]
    have hdiff_sq : ∀ (i : CopyIdx M (op n)) (u' v' : LVVert M op n),
        (lvHarm M op (n + 1) (lvEmbedCopy M op n i u') -
          lvHarm M op (n + 1) (lvEmbedCopy M op n i v')) ^ 2 ≤
        (1 / 4) * (lvHarm M op n u' - lvHarm M op n v') ^ 2 := fun i u' v' ↦ by
      have hstep : ∀ (k : StepKind) (i : CopyIdx M k),
          (stepHarm (fun x ↦ lvHarm M op n (lvInt x)) k
              (stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i u') -
            stepHarm (fun x ↦ lvHarm M op n (lvInt x)) k
              (stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i v')) ^ 2 ≤
          (1 / 4) * (lvHarm M op n u' - lvHarm M op n v') ^ 2 := by
        intro k i
        rw [lvHarm_stepEmbedCopy M op n k i u', lvHarm_stepEmbedCopy M op n k i v']
        cases k with
        | series => cases i <;> [ring_nf; ring_nf] <;> exact le_rfl
        | parallel => rcases i with ⟨t, _⟩; cases t <;> [ring_nf; ring_nf] <;> exact le_rfl
        | branch =>
          rcases i with t | _
          · cases t <;> [ring_nf; ring_nf] <;> exact le_rfl
          · simp only [sub_self, zero_pow two_ne_zero]; positivity
      exact hstep (op n) i
    have hcopy : ∀ i : CopyIdx M (op n),
        ∑ u' : LVVert M op n, ∑ v' : LVVert M op n,
          (if lvAdj M op n u' v' then
            (f (lvEmbedCopy M op n i u') - lvCellMean M op (n + 1) f) ^ 2 *
              (lvHarm M op (n + 1) (lvEmbedCopy M op n i u') -
                lvHarm M op (n + 1) (lvEmbedCopy M op n i v')) ^ 2
          else 0) ≤
        lvDirEnergy M op n (f ∘ lvEmbedCopy M op n i) +
          (1 / lvCellRes M op n) *
            (lvCellMean M op n (f ∘ lvEmbedCopy M op n i) - lvCellMean M op (n + 1) f) ^ 2 := by
      intro i
      let g := f ∘ lvEmbedCopy M op n i
      have h1 : ∑ u' : LVVert M op n, ∑ v' : LVVert M op n,
          (if lvAdj M op n u' v' then
            (g u' - lvCellMean M op (n + 1) f) ^ 2 *
              (lvHarm M op (n + 1) (lvEmbedCopy M op n i u') -
                lvHarm M op (n + 1) (lvEmbedCopy M op n i v')) ^ 2
          else 0) ≤
          ∑ u' : LVVert M op n, ∑ v' : LVVert M op n,
            (if lvAdj M op n u' v' then
              (1 / 2) * (g u' - lvCellMean M op n g) ^ 2 *
                (lvHarm M op n u' - lvHarm M op n v') ^ 2 +
              (1 / 2) * (lvCellMean M op n g - lvCellMean M op (n + 1) f) ^ 2 *
                (lvHarm M op n u' - lvHarm M op n v') ^ 2
            else 0) := by
        refine Finset.sum_le_sum fun u' _ ↦ Finset.sum_le_sum fun v' _ ↦ ?_
        split_ifs
        · have hsq : (g u' - lvCellMean M op (n + 1) f) ^ 2 ≤
              2 * (g u' - lvCellMean M op n g) ^ 2 +
              2 * (lvCellMean M op n g - lvCellMean M op (n + 1) f) ^ 2 := by
            set a := g u' - lvCellMean M op n g
            set b := lvCellMean M op n g - lvCellMean M op (n + 1) f
            have hab : g u' - lvCellMean M op (n + 1) f = a + b := by ring
            rw [hab]; nlinarith [sq_nonneg (a - b)]
          calc (g u' - lvCellMean M op (n + 1) f) ^ 2 *
                (lvHarm M op (n + 1) (lvEmbedCopy M op n i u') -
                  lvHarm M op (n + 1) (lvEmbedCopy M op n i v')) ^ 2
              ≤ (g u' - lvCellMean M op (n + 1) f) ^ 2 *
                  ((1 / 4) * (lvHarm M op n u' - lvHarm M op n v') ^ 2) :=
                mul_le_mul_of_nonneg_left (hdiff_sq i u' v') (sq_nonneg _)
            _ ≤ (2 * (g u' - lvCellMean M op n g) ^ 2 +
                  2 * (lvCellMean M op n g - lvCellMean M op (n + 1) f) ^ 2) *
                  ((1 / 4) * (lvHarm M op n u' - lvHarm M op n v') ^ 2) :=
                mul_le_mul_of_nonneg_right hsq (by positivity)
            _ = _ := by ring
        · exact le_rfl
      have hsplit : ∑ u' : LVVert M op n, ∑ v' : LVVert M op n,
          (if lvAdj M op n u' v' then
            (1 / 2) * (g u' - lvCellMean M op n g) ^ 2 * (lvHarm M op n u' - lvHarm M op n v') ^ 2 +
            (1 / 2) * (lvCellMean M op n g - lvCellMean M op (n + 1) f) ^ 2 *
              (lvHarm M op n u' - lvHarm M op n v') ^ 2
          else 0) =
          (1 / 2) * (∑ u' : LVVert M op n, ∑ v' : LVVert M op n,
            if lvAdj M op n u' v' then
              (g u' - lvCellMean M op n g) ^ 2 * (lvHarm M op n u' - lvHarm M op n v') ^ 2
            else 0) +
          (1 / 2) * (lvCellMean M op n g - lvCellMean M op (n + 1) f) ^ 2 *
            lvDirEnergy M op n (lvHarm M op n) := by
        simp only [lvDirEnergy, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v' _ ↦ ?_
        split_ifs <;> ring
      calc _ ≤ _ := h1
        _ = _ := hsplit
        _ ≤ (1 / 2) * (2 * lvDirEnergy M op n g) +
            (1 / 2) * (lvCellMean M op n g - lvCellMean M op (n + 1) f) ^ 2 *
              (2 / lvCellRes M op n) := by
            rw [lvDirEnergy_lvHarm hM op n]
            gcongr
            exact ih g
        _ = lvDirEnergy M op n g +
            (1 / lvCellRes M op n) * (lvCellMean M op n g - lvCellMean M op (n + 1) f) ^ 2 := by
            ring
    calc ∑ i : CopyIdx M (op n), _
        ≤ ∑ i : CopyIdx M (op n),
            (lvDirEnergy M op n (f ∘ lvEmbedCopy M op n i) +
              (1 / lvCellRes M op n) *
                (lvCellMean M op n (f ∘ lvEmbedCopy M op n i) -
                  lvCellMean M op (n + 1) f) ^ 2) := Finset.sum_le_sum fun i _ ↦ hcopy i
      _ = lvDirEnergy M op (n + 1) f +
          (1 / lvCellRes M op n) *
            ∑ i : CopyIdx M (op n),
              (lvCellMean M op n (f ∘ lvEmbedCopy M op n i) - lvCellMean M op (n + 1) f) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, lvDirEnergy_succ]
      _ ≤ lvDirEnergy M op (n + 1) f +
          (1 / lvCellRes M op n) * (lvCellRes M op n * lvDirEnergy M op (n + 1) f) := by
          gcongr
          exact sum_sq_sub_mean_le_copy_energy hM op n f
      _ = 2 * lvDirEnergy M op (n + 1) f := by field_simp [hRn_pos.ne']; ring

/-- **Cell cutoff Sobolev inequality**: on every level-`n` Laakso–Vicsek cell, the explicit
harmonic function `lvHarm M op n` satisfies the exact scale-invariant cutoff Sobolev estimate with
constants $(4, 2 / (E_n R_n))$. -/
theorem lv_cell_cutoffSobolev {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ)
    (f : LVVert M op n → ℝ) :
    ∑ u : LVVert M op n, ∑ v : LVVert M op n,
      (if lvAdj M op n u v then f u ^ 2 * (lvHarm M op n u - lvHarm M op n v) ^ 2 else 0) ≤
    4 * lvDirEnergy M op n f +
      (2 / ((lvEdgeCount M op n : ℝ) * lvCellRes M op n)) *
        ∑ u : LVVert M op n, f u ^ 2 * lvDeg M op n u := by
  have hEn_pos : (0 : ℝ) < (lvEdgeCount M op n : ℝ) := by exact_mod_cast lvEdgeCount_pos hM op n
  have hRn_pos : 0 < lvCellRes M op n := lvCellRes_pos hM op n
  have hmean_sq : (lvCellMean M op n f) ^ 2 ≤
      (1 / (2 * (lvEdgeCount M op n : ℝ))) * ∑ u : LVVert M op n, f u ^ 2 * lvDeg M op n u := by
    have hnonneg : 0 ≤ ∑ u : LVVert M op n, (f u - lvCellMean M op n f) ^ 2 * lvDeg M op n u :=
      Finset.sum_nonneg fun u _ ↦
        mul_nonneg (sq_nonneg _) (by linarith [(lvDeg_bounds hM op n u).1])
    have hexpand : ∑ u : LVVert M op n, (f u - lvCellMean M op n f) ^ 2 * lvDeg M op n u =
        (∑ u : LVVert M op n, f u ^ 2 * lvDeg M op n u) -
        2 * (lvEdgeCount M op n : ℝ) * (lvCellMean M op n f) ^ 2 := by
      have hterm : ∀ u : LVVert M op n,
          (f u - lvCellMean M op n f) ^ 2 * lvDeg M op n u =
          f u ^ 2 * lvDeg M op n u - 2 * lvCellMean M op n f * (f u * lvDeg M op n u) +
          (lvCellMean M op n f) ^ 2 * lvDeg M op n u := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        lvDeg_sum_eq_two_mul_edgeCount hM op n]
      have hsum_f : ∑ u : LVVert M op n, f u * lvDeg M op n u =
          2 * (lvEdgeCount M op n : ℝ) * lvCellMean M op n f := by
        rw [lvCellMean]; field_simp [hEn_pos.ne']
      rw [hsum_f]; ring
    rw [hexpand] at hnonneg
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have h1 : ∑ u : LVVert M op n, ∑ v : LVVert M op n,
      (if lvAdj M op n u v then f u ^ 2 * (lvHarm M op n u - lvHarm M op n v) ^ 2 else 0) ≤
      2 * (∑ u : LVVert M op n, ∑ v : LVVert M op n,
        if lvAdj M op n u v then
          (f u - lvCellMean M op n f) ^ 2 * (lvHarm M op n u - lvHarm M op n v) ^ 2
        else 0) +
      2 * (lvCellMean M op n f) ^ 2 * lvDirEnergy M op n (lvHarm M op n) := by
    simp only [lvDirEnergy, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs
    · have hsq :
          f u ^ 2 ≤ 2 * (f u - lvCellMean M op n f) ^ 2 + 2 * (lvCellMean M op n f) ^ 2 := by
        nlinarith [sq_nonneg (f u - 2 * lvCellMean M op n f)]
      have hh : 0 ≤ (lvHarm M op n u - lvHarm M op n v) ^ 2 := sq_nonneg _
      nlinarith
    · norm_num
  calc _ ≤ 2 * (2 * lvDirEnergy M op n f) +
          2 * ((1 / (2 * (lvEdgeCount M op n : ℝ))) *
            ∑ u : LVVert M op n, f u ^ 2 * lvDeg M op n u) * (2 / lvCellRes M op n) := by
        refine h1.trans (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left (lv_cell_cs_centered hM op n f) zero_le_two
        · rw [lvDirEnergy_lvHarm hM op n]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmean_sq zero_le_two) (by positivity)
    _ = 4 * lvDirEnergy M op n f +
        (2 / ((lvEdgeCount M op n : ℝ) * lvCellRes M op n)) *
          ∑ u : LVVert M op n, f u ^ 2 * lvDeg M op n u := by
        field_simp [hEn_pos.ne', hRn_pos.ne']; ring

end CellAnalytic

end PaperLib.ProbabilityTheory.WeightedGraphWalk

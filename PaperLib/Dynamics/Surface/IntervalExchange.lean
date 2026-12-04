module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Dynamics.Ergodic.Conservative
import TauCeti.Algebra.BigOperators.Finset.PartialSum

/-!
# Interval Exchange Transformations and First-Return Subinterval Induction

This module develops one-dimensional interval exchange transformations $T = T_{(\lambda, \pi)}$ on
half-open real intervals $I = [0, |\lambda|)$:

1. **Bundled interval exchange transformations (`Dynamics.IntervalExchange`)**: positive length
   vectors $\lambda : \mathrm{Fin}\,d \to \mathbb{R}$ ($d \ge 1$), permutations
   $\pi \in \mathrm{Sym}(\mathrm{Fin}\,d)$, cumulative partition endpoints
   $\beta_i = \sum_{j < i} \lambda_j$, half-open continuity subintervals
   $I_i = [\beta_i, \beta_{i+1})$, interior discontinuity set
   $D_T = \{\beta_1, \dots, \beta_{d-1}\}$, translation vectors
   $w_i = \sum_{\pi(j) < \pi(i)} \lambda_j - \sum_{j < i} \lambda_j$, explicit
   piecewise-translation evaluation on $\mathbb{R}$ (identity outside $I$), and the inverse
   interval exchange transformation $T^{-1} = T_{(\lambda \circ \pi^{-1}, \pi^{-1})}$.
2. **Measure-preserving bijectivity**: bijectivity `Set.BijOn T T.domain T.domain`, global and
   restricted Borel Lebesgue measure preservation (`MeasureTheory.MeasurePreserving`), and explicit
   inversion via `T.symm`.
3. **First-return recurrence and Rauzy--Veech subinterval induction**: Poincaré recurrence of every
   point of any nonempty half-open subinterval $J = [a, b) \subseteq I$, the induced first-return
   time `T.firstReturnTime a b` and first-return map `T.firstReturnMap a b`, bijectivity of
   `T.firstReturnMap a b` on $J$, and decomposition of $J$ into $1 \le M \le d + 2$ half-open
   intervals on each of which the first-return time is constant and the first-return map acts by
   translation (`T.exists_firstReturn_partition`, `T.exists_firstReturn_partition_with_steps`).

## Main declarations

- `Dynamics.IntervalExchange`: interval exchange transformation on $d \ge 1$ half-open subintervals.
- `Dynamics.IntervalExchange.totalLength`, `Dynamics.IntervalExchange.domain`,
  `Dynamics.IntervalExchange.partEndpoint`, `Dynamics.IntervalExchange.subinterval`,
  `Dynamics.IntervalExchange.discontinuities`, `Dynamics.IntervalExchange.translation`,
  `Dynamics.IntervalExchange.symm`: geometric partition data, translations, and explicit inverse.
- `Dynamics.IntervalExchange.bijOn_domain`, `Dynamics.IntervalExchange.measurePreserving_volume`,
  `Dynamics.IntervalExchange.measurePreserving_restrict_domain`: bijectivity and Lebesgue measure
  preservation.
- `Dynamics.IntervalExchange.exists_iterate_mem_Ico`, `Dynamics.IntervalExchange.firstReturnTime`,
  `Dynamics.IntervalExchange.firstReturnMap`, `Dynamics.IntervalExchange.bijOn_firstReturnMap`,
  `Dynamics.IntervalExchange.exists_firstReturn_partition`,
  `Dynamics.IntervalExchange.exists_firstReturn_partition_with_steps`: first-return recurrence and
  piecewise-translation induction on $M \le d + 2$ subintervals.
- `Dynamics.IntervalExchange.exists_nontrivial_intervalExchange`: nontrivial two-interval exchange
  witness on $[0, 1)$ with nonempty discontinuity set and non-identity action.
-/

@[expose] public section

namespace Dynamics

open Function MeasureTheory Set

section IntervalHelpers

private lemma iUnion_Ico_strictMono {M : ℕ} {γ : Fin (M + 1) → ℝ} (hγ : StrictMono γ) :
    (⋃ ℓ : Fin M, Ico (γ ℓ.castSucc) (γ ℓ.succ)) = Ico (γ 0) (γ (Fin.last M)) := by
  induction M with
  | zero =>
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hlast, Ico_self, iUnion_of_empty]
  | succ m ih =>
    have hunion : (⋃ ℓ : Fin (m + 1), Ico (γ ℓ.castSucc) (γ ℓ.succ)) =
        (⋃ j : Fin m, Ico (γ j.castSucc.castSucc) (γ j.succ.castSucc)) ∪
          Ico (γ (Fin.last m).castSucc) (γ (Fin.last m).succ) := by
      ext x
      simp only [mem_iUnion, mem_union]
      refine ⟨fun ⟨ℓ, hℓ⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Fin.eq_castSucc_or_eq_last ℓ with ⟨j, rfl⟩ | rfl
        · exact Or.inl ⟨j, by simpa only [Fin.succ_castSucc] using hℓ⟩
        · exact Or.inr (by simpa only [Fin.succ_last] using hℓ)
      · rcases h with ⟨j, hj⟩ | hlast
        · exact ⟨j.castSucc, by simpa only [Fin.succ_castSucc] using hj⟩
        · exact ⟨Fin.last m, by simpa only [Fin.succ_last] using hlast⟩
    have h_ih := ih (γ := fun j : Fin (m + 1) ↦ γ j.castSucc)
      (fun i j hij ↦ hγ (Fin.castSucc_lt_castSucc_iff.mpr hij))
    simp only [Fin.castSucc_zero] at h_ih
    rw [hunion, h_ih, Fin.succ_last]
    exact Ico_union_Ico_eq_Ico (hγ.monotone (Fin.zero_le _)) (hγ.monotone (Fin.le_last _))

private lemma pairwiseDisjoint_Ico_strictMono {M : ℕ} {γ : Fin (M + 1) → ℝ} (hγ : StrictMono γ) :
    (univ : Set (Fin M)).PairwiseDisjoint (fun ℓ ↦ Ico (γ ℓ.castSucc) (γ ℓ.succ)) := by
  intro i _ j _ hij
  rw [Function.onFun, disjoint_iff_inf_le]
  intro x ⟨⟨hxi1, hxi2⟩, ⟨hxj1, hxj2⟩⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact False.elim (by linarith [hγ.monotone (Fin.succ_le_castSucc_iff.mpr hlt)])
  · exact False.elim (by linarith [hγ.monotone (Fin.succ_le_castSucc_iff.mpr hgt)])

private lemma Ioo_bounds_of_subset {a b c d : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ioo c d) :
    c ≤ a ∧ b ≤ d := by
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    obtain ⟨w, hw1, hw2⟩ := exists_between (lt_min hab hlt)
    exact (hw2.trans_le (min_le_right b c)).not_gt
      (hsub ⟨hw1, hw2.trans_le (min_le_left b c)⟩).1
  · by_contra! hlt
    obtain ⟨w, hw1, hw2⟩ := exists_between (max_lt hab hlt)
    exact ((le_max_right a d).trans_lt hw1).not_gt
      (hsub ⟨(le_max_left a d).trans_lt hw1, hw2⟩).2

private lemma exists_Ioo_subset_Ioo_of_strictMono {d : ℕ} (hd : 1 ≤ d)
    {β : Fin (d + 1) → ℝ} {u v : ℝ} (huv : u < v)
    (hsub : Ioo u v ⊆ Ioo (β 0) (β (Fin.last d)))
    (hdisj : ∀ i : Fin d, 1 ≤ i.val → β i.castSucc ∉ Ioo u v) :
    ∃ i : Fin d, Ioo u v ⊆ Ioo (β i.castSucc) (β i.succ) := by
  have hbds := Ioo_bounds_of_subset huv hsub
  let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ β i.castSucc ≤ u)
  have h0_mem : (⟨0, hd⟩ : Fin d) ∈ S := by
    rw [Finset.mem_filter]
    have hc : (⟨0, hd⟩ : Fin d).castSucc = 0 := rfl
    exact ⟨Finset.mem_univ _, hc ▸ hbds.1⟩
  let i : Fin d := S.max' ⟨⟨0, hd⟩, h0_mem⟩
  have hiu : β i.castSucc ≤ u := (Finset.mem_filter.mp (S.max'_mem _)).2
  have hvi : v ≤ β i.succ := by
    by_cases hlast : i.val + 1 = d
    · have hsucc : i.succ = Fin.last d := Fin.ext (by simp [Fin.val_succ, Fin.val_last, hlast])
      exact hsucc ▸ hbds.2
    · let j : Fin d := ⟨i.val + 1, by omega⟩
      have hj_eq : j.castSucc = i.succ := Fin.ext (by simp [j, Fin.val_succ])
      rw [← hj_eq]
      have hj_not : j ∉ S := fun hjS ↦ by
        have hle := Fin.le_def.mp (S.le_max' j hjS)
        dsimp [j] at hle
        omega
      have huj : u < β j.castSucc :=
        lt_of_not_ge fun hle ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
      exact le_of_not_gt fun hlt ↦ hdisj j (by dsimp [j]; omega) ⟨huj, hlt⟩
  exact ⟨i, fun x ⟨hx1, hx2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma exists_partition_of_finset {a b : ℝ} (hab : a < b) (C : Finset ℝ)
    (hC : ∀ x ∈ C, a < x ∧ x < b) :
    ∃ (M : ℕ) (γ : Fin (M + 1) → ℝ),
      1 ≤ M ∧ M = C.card + 1 ∧ γ 0 = a ∧ γ (Fin.last M) = b ∧ StrictMono γ ∧
      ∀ ℓ : Fin M, ∀ x ∈ C, x ∉ Ioo (γ ℓ.castSucc) (γ ℓ.succ) := by
  classical
  let S : Finset ℝ := insert a (insert b C)
  have ha_not : a ∉ insert b C := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hab.ne, fun haC ↦ (hC a haC).1.ne rfl⟩
  have hcard : S.card = (C.card + 1) + 1 := by
    rw [Finset.card_insert_of_notMem ha_not,
      Finset.card_insert_of_notMem (fun hbC ↦ (hC b hbC).2.ne rfl)]
  let M := C.card + 1
  let e : Fin (M + 1) ↪o ℝ := S.orderEmbOfFin hcard
  refine ⟨M, e, Nat.succ_le_succ (Nat.zero_le _), rfl, ?_, ?_, e.strictMono, ?_⟩
  · change e ⟨0, Nat.succ_pos _⟩ = a
    rw [Finset.orderEmbOfFin_zero hcard (Nat.succ_pos _)]
    refine le_antisymm (Finset.min'_le S a (Finset.mem_insert_self a _))
      (Finset.le_min' S _ _ fun y hy ↦ ?_)
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact le_rfl
    · rcases Finset.mem_insert.mp hy' with rfl | hyC
      · exact hab.le
      · exact (hC y hyC).1.le
  · have hlast : Fin.last M = ⟨M + 1 - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ := rfl
    change e (Fin.last M) = b
    rw [hlast, Finset.orderEmbOfFin_last hcard (Nat.succ_pos _)]
    refine le_antisymm (Finset.max'_le S _ _ fun y hy ↦ ?_)
      (Finset.le_max' S b (Finset.mem_insert_of_mem (Finset.mem_insert_self b C)))
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hab.le
    · rcases Finset.mem_insert.mp hy' with rfl | hyC
      · exact le_rfl
      · exact (hC y hyC).2.le
  · intro ℓ x hxC ⟨h1, h2⟩
    have hxS : x ∈ (S : Set ℝ) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxC)
    rw [← Finset.range_orderEmbOfFin S hcard] at hxS
    obtain ⟨k, rfl⟩ := hxS
    have hlt1 : ℓ.val < k.val := by
      simpa only [Fin.lt_def, Fin.val_castSucc] using e.strictMono.lt_iff_lt.mp h1
    have hlt2 : k.val < ℓ.val + 1 := by
      simpa only [Fin.lt_def, Fin.val_succ] using e.strictMono.lt_iff_lt.mp h2
    omega

private lemma iUnion_Ico_eq_Ico_of_sum_length {M : ℕ} {a b : ℝ}
    {u v : Fin M → ℝ} (huv : ∀ ℓ, u ℓ < v ℓ)
    (hsub : ∀ ℓ, Ico (u ℓ) (v ℓ) ⊆ Ico a b)
    (hdisj : (univ : Set (Fin M)).PairwiseDisjoint (fun ℓ ↦ Ico (u ℓ) (v ℓ)))
    (hsum : ∑ ℓ : Fin M, (v ℓ - u ℓ) = b - a) :
    (⋃ ℓ : Fin M, Ico (u ℓ) (v ℓ)) = Ico a b := by
  refine Subset.antisymm (iUnion_subset hsub) fun y hy ↦ ?_
  by_contra hy_not
  let S_gt : Finset (Fin M) := Finset.univ.filter (fun ℓ ↦ y < u ℓ)
  let δ : ℝ :=
    if hne : S_gt.Nonempty then min (b - y) (S_gt.inf' hne (fun ℓ ↦ u ℓ - y)) else b - y
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · refine lt_min (by linarith [hy.2]) (Finset.lt_inf'_iff _ |>.mpr fun ℓ hℓ ↦ ?_)
      linarith [(Finset.mem_filter.mp hℓ).2]
    · linarith [hy.2]
  let U := ⋃ ℓ : Fin M, Ico (u ℓ) (v ℓ)
  have hIco_sub : Ico y (y + δ) ⊆ Ico a b \ U := by
    intro z ⟨hzy, hzd⟩
    have hδ_le_b : δ ≤ b - y := by
      dsimp only [δ]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    refine ⟨⟨by linarith [hy.1], by linarith⟩, ?_⟩
    rw [mem_iUnion]
    rintro ⟨ℓ, hzℓ1, hzℓ2⟩
    by_cases hyu : y < u ℓ
    · have hℓS : ℓ ∈ S_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hyu⟩
      have hδ_le_u : δ ≤ u ℓ - y := by
        dsimp only [δ]
        split_ifs with hne
        · exact (min_le_right _ _).trans (Finset.inf'_le _ hℓS)
        · exact (hne ⟨ℓ, hℓS⟩).elim
      linarith
    · have hvy : v ℓ ≤ y := le_of_not_gt fun hlt ↦
        hy_not (mem_iUnion.mpr ⟨ℓ, le_of_not_gt hyu, hlt⟩)
      linarith
  have hvol_U : volume U = ENNReal.ofReal (b - a) := by
    rw [measure_iUnion (fun i j hij ↦ hdisj (mem_univ i) (mem_univ j) hij)
      (fun _ ↦ measurableSet_Ico), tsum_fintype]
    simp_rw [Real.volume_Ico]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ sub_nonneg.mpr (huv ℓ).le), hsum]
  have hle : volume U + volume (Ico y (y + δ)) ≤ volume (Ico a b) := by
    rw [← measure_union (disjoint_left.mpr fun z hzU hzI ↦ (hIco_sub hzI).2 hzU) measurableSet_Ico]
    exact measure_mono (union_subset (iUnion_subset hsub) (hIco_sub.trans sdiff_subset))
  rw [hvol_U, Real.volume_Ico, Real.volume_Ico, add_sub_cancel_left] at hle
  exact ((ENNReal.lt_add_right ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.mpr hδ_pos).ne').not_ge hle).elim

end IntervalHelpers

/-- An interval exchange transformation on $d \ge 1$ half-open subintervals, specified by a
strictly positive length vector $\lambda : \mathrm{Fin}\,d \to \mathbb{R}$ and a permutation
$\pi \in \mathrm{Sym}(\mathrm{Fin}\,d)$. -/
@[ext]
structure IntervalExchange (d : ℕ) where
  /-- The number of exchanged subintervals is at least $1$. -/
  one_le : 1 ≤ d
  /-- The positive length vector $\lambda : \mathrm{Fin}\,d \to \mathbb{R}$. -/
  length : Fin d → ℝ
  /-- Strict positivity $\lambda_i > 0$ of every subinterval length. -/
  length_pos : ∀ i : Fin d, 0 < length i
  /-- The permutation $\pi : \mathrm{Equiv.Perm}(\mathrm{Fin}\,d)$ reordering the subintervals. -/
  perm : Equiv.Perm (Fin d)

namespace IntervalExchange

variable {d : ℕ}

/-- Total interval length $|\lambda| = \sum_{i=0}^{d-1} \lambda_i$. -/
def totalLength (T : IntervalExchange d) : ℝ := ∑ i : Fin d, T.length i

/-- Definitional unfolding of `totalLength`. -/
theorem totalLength_def (T : IntervalExchange d) : T.totalLength = ∑ i : Fin d, T.length i := rfl

/-- The total length $|\lambda|$ of an interval exchange transformation is strictly positive. -/
theorem totalLength_pos (T : IntervalExchange d) : 0 < T.totalLength :=
  Finset.sum_pos (fun i _ ↦ T.length_pos i) ⟨⟨0, T.one_le⟩, Finset.mem_univ _⟩

/-- The half-open domain interval $I = [0, |\lambda|)$ of an interval exchange transformation. -/
def domain (T : IntervalExchange d) : Set ℝ := Ico 0 T.totalLength

/-- Definitional unfolding of `domain`. -/
theorem domain_def (T : IntervalExchange d) : T.domain = Ico 0 T.totalLength := rfl

/-- Membership characterization of `IntervalExchange.domain`: $x \in I$ iff $0 \le x < |\lambda|$.
-/
@[simp, grind =]
theorem mem_domain_iff {T : IntervalExchange d} {x : ℝ} :
    x ∈ T.domain ↔ 0 ≤ x ∧ x < T.totalLength := Iff.rfl

/-- The left endpoint $0$ lies in $I = [0, |\lambda|)$. -/
theorem zero_mem_domain (T : IntervalExchange d) : (0 : ℝ) ∈ T.domain :=
  ⟨le_rfl, T.totalLength_pos⟩

/-- The domain $I = [0, |\lambda|)$ is Borel measurable. -/
theorem measurableSet_domain (T : IntervalExchange d) : MeasurableSet T.domain := measurableSet_Ico

/-- Cumulative partition endpoint $\beta_i = \sum_{j < i} \lambda_j$ for
$i \in \mathrm{Fin}(d + 1)$. -/
def partEndpoint (T : IntervalExchange d) (i : Fin (d + 1)) : ℝ :=
  ∑ j : Fin d with j.val < i.val, T.length j

/-- Definitional unfolding of `partEndpoint`. -/
theorem partEndpoint_def (T : IntervalExchange d) (i : Fin (d + 1)) :
    T.partEndpoint i = ∑ j : Fin d with j.val < i.val, T.length j := rfl

private lemma partEndpoint_eq_prefixSum (T : IntervalExchange d) (i : Fin (d + 1)) :
    T.partEndpoint i = TauCeti.prefixSum i.val T.length :=
  (TauCeti.prefixSum_def i.val T.length).symm

/-- The initial partition endpoint satisfies $\beta_0 = 0$. -/
@[simp, grind =]
theorem partEndpoint_zero (T : IntervalExchange d) : T.partEndpoint 0 = 0 := by
  rw [partEndpoint_eq_prefixSum, Fin.val_zero, TauCeti.prefixSum_zero]

/-- The final partition endpoint satisfies $\beta_d = |\lambda|$. -/
@[simp, grind =]
theorem partEndpoint_last (T : IntervalExchange d) :
    T.partEndpoint (Fin.last d) = T.totalLength := by
  rw [partEndpoint_eq_prefixSum, Fin.val_last, TauCeti.prefixSum_of_le le_rfl, totalLength_def]

/-- Recurrence relation $\beta_{i+1} = \beta_i + \lambda_i$ for cumulative partition endpoints. -/
@[simp, grind =]
theorem partEndpoint_succ (T : IntervalExchange d) (i : Fin d) :
    T.partEndpoint i.succ = T.partEndpoint i.castSucc + T.length i := by
  rw [partEndpoint_eq_prefixSum, partEndpoint_eq_prefixSum, Fin.val_succ, Fin.val_castSucc,
    TauCeti.prefixSum_succ i.isLt]

/-- The cumulative partition endpoints $\beta_0 < \beta_1 < \dots < \beta_d$ are strictly
increasing. -/
theorem strictMono_partEndpoint (T : IntervalExchange d) : StrictMono T.partEndpoint :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by rw [partEndpoint_succ]; linarith [T.length_pos i]

/-- Every cumulative partition endpoint $\beta_i$ is nonnegative. -/
theorem partEndpoint_nonneg (T : IntervalExchange d) (i : Fin (d + 1)) :
    0 ≤ T.partEndpoint i :=
  T.partEndpoint_zero ▸ T.strictMono_partEndpoint.monotone (Fin.zero_le i)

/-- Every cumulative partition endpoint $\beta_i$ is bounded above by $|\lambda|$. -/
theorem partEndpoint_le_totalLength (T : IntervalExchange d) (i : Fin (d + 1)) :
    T.partEndpoint i ≤ T.totalLength :=
  T.partEndpoint_last ▸ T.strictMono_partEndpoint.monotone (Fin.le_last i)

/-- The $i$-th half-open continuity subinterval $I_i = [\beta_i, \beta_{i+1})$. -/
def subinterval (T : IntervalExchange d) (i : Fin d) : Set ℝ :=
  Ico (T.partEndpoint i.castSucc) (T.partEndpoint i.succ)

/-- Definitional unfolding of `subinterval`. -/
theorem subinterval_def (T : IntervalExchange d) (i : Fin d) :
    T.subinterval i = Ico (T.partEndpoint i.castSucc) (T.partEndpoint i.succ) := rfl

/-- Membership characterization of `IntervalExchange.subinterval`:
$x \in I_i$ iff $\beta_i \le x < \beta_{i+1}$. -/
@[simp, grind =]
theorem mem_subinterval_iff {T : IntervalExchange d} {i : Fin d} {x : ℝ} :
    x ∈ T.subinterval i ↔ T.partEndpoint i.castSucc ≤ x ∧ x < T.partEndpoint i.succ := Iff.rfl

/-- The left endpoint $\beta_i$ belongs to $I_i = [\beta_i, \beta_{i+1})$. -/
theorem left_mem_subinterval (T : IntervalExchange d) (i : Fin d) :
    T.partEndpoint i.castSucc ∈ T.subinterval i :=
  ⟨le_rfl, T.strictMono_partEndpoint i.castSucc_lt_succ⟩

/-- Every continuity subinterval $I_i$ is Borel measurable. -/
theorem measurableSet_subinterval (T : IntervalExchange d) (i : Fin d) :
    MeasurableSet (T.subinterval i) := measurableSet_Ico

/-- The continuity subintervals $I_0, \dots, I_{d-1}$ union to $I = [0, |\lambda|)$. -/
@[simp]
theorem iUnion_subinterval_eq_domain (T : IntervalExchange d) :
    (⋃ i : Fin d, T.subinterval i) = T.domain := by
  simpa only [subinterval_def, domain_def, partEndpoint_zero, partEndpoint_last] using
    iUnion_Ico_strictMono T.strictMono_partEndpoint

/-- Every continuity subinterval $I_i$ is contained in $I = [0, |\lambda|)$. -/
theorem subinterval_subset_domain (T : IntervalExchange d) (i : Fin d) :
    T.subinterval i ⊆ T.domain :=
  T.iUnion_subinterval_eq_domain ▸ subset_iUnion T.subinterval i

/-- The continuity subintervals $I_0, \dots, I_{d-1}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_subinterval (T : IntervalExchange d) :
    (univ : Set (Fin d)).PairwiseDisjoint T.subinterval :=
  pairwiseDisjoint_Ico_strictMono T.strictMono_partEndpoint

/-- Membership in two continuity subintervals $I_i$ and $I_j$ forces $i = j$. -/
theorem subinterval_eq_of_mem {T : IntervalExchange d} {i j : Fin d} {x : ℝ}
    (hi : x ∈ T.subinterval i) (hj : x ∈ T.subinterval j) : i = j := by
  by_contra hij
  exact disjoint_left.mp (T.pairwiseDisjoint_subinterval (mem_univ i) (mem_univ j) hij) hi hj

/-- Every point of $I = [0, |\lambda|)$ belongs to some continuity subinterval $I_i$. -/
theorem exists_mem_subinterval_of_mem_domain {T : IntervalExchange d} {x : ℝ}
    (hx : x ∈ T.domain) : ∃ i : Fin d, x ∈ T.subinterval i := by
  rwa [← T.iUnion_subinterval_eq_domain, mem_iUnion] at hx

/-- The interior discontinuity set
$D_T = \{\beta_1, \dots, \beta_{d-1}\} \subseteq (0, |\lambda|)$. -/
def discontinuities (T : IntervalExchange d) : Set ℝ :=
  {x : ℝ | ∃ i : Fin d, 1 ≤ i.val ∧ x = T.partEndpoint i.castSucc}

/-- Definitional unfolding of `discontinuities`. -/
theorem discontinuities_def (T : IntervalExchange d) :
    T.discontinuities = {x : ℝ | ∃ i : Fin d, 1 ≤ i.val ∧ x = T.partEndpoint i.castSucc} := rfl

/-- Membership characterization of `IntervalExchange.discontinuities`. -/
@[simp, grind =]
theorem mem_discontinuities_iff {T : IntervalExchange d} {x : ℝ} :
    x ∈ T.discontinuities ↔ ∃ i : Fin d, 1 ≤ i.val ∧ x = T.partEndpoint i.castSucc := Iff.rfl

/-- Every interior discontinuity point lies strictly inside $(0, |\lambda|)$. -/
theorem discontinuities_subset_Ioo (T : IntervalExchange d) :
    T.discontinuities ⊆ Ioo 0 T.totalLength := by
  rintro x ⟨i, hi, rfl⟩
  have h0lt : (0 : Fin (d + 1)) < i.castSucc := by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_castSucc]; omega
  rw [← T.partEndpoint_zero, ← T.partEndpoint_last]
  exact ⟨T.strictMono_partEndpoint h0lt, T.strictMono_partEndpoint (Fin.castSucc_lt_last i)⟩

/-- Every interior discontinuity point belongs to $I = [0, |\lambda|)$. -/
theorem discontinuities_subset_domain (T : IntervalExchange d) :
    T.discontinuities ⊆ T.domain := T.discontinuities_subset_Ioo.trans Ioo_subset_Ico_self

/-- The interior discontinuity set $D_T$ is finite. -/
theorem finite_discontinuities (T : IntervalExchange d) : T.discontinuities.Finite := by
  refine ((finite_univ : (univ : Set (Fin d)).Finite).image
    (fun i : Fin d ↦ T.partEndpoint i.castSucc)).subset ?_
  rintro x ⟨i, _, rfl⟩
  exact ⟨i, mem_univ i, rfl⟩

/-- Any nonempty open subinterval $(u, v) \subseteq (0, |\lambda|)$ avoiding $D_T$ lies inside a
single open continuity subinterval $(\beta_i, \beta_{i+1})$. -/
theorem exists_Ioo_subset_of_disjoint_discontinuities {T : IntervalExchange d} {u v : ℝ}
    (huv : u < v) (hsub : Ioo u v ⊆ Ioo 0 T.totalLength)
    (hdisj : ∀ z ∈ T.discontinuities, z ∉ Ioo u v) :
    ∃ i : Fin d, Ioo u v ⊆ Ioo (T.partEndpoint i.castSucc) (T.partEndpoint i.succ) :=
  exists_Ioo_subset_Ioo_of_strictMono T.one_le huv
    (by rwa [T.partEndpoint_zero, T.partEndpoint_last])
    (fun i hi ↦ hdisj _ ⟨i, hi, rfl⟩)

/-- Translation vector $w_i = \sum_{\pi(j) < \pi(i)} \lambda_j - \sum_{j < i} \lambda_j$. -/
def translation (T : IntervalExchange d) (i : Fin d) : ℝ :=
  (∑ j : Fin d with T.perm j < T.perm i, T.length j) - ∑ j : Fin d with j < i, T.length j

/-- Definitional unfolding of `translation`. -/
theorem translation_def (T : IntervalExchange d) (i : Fin d) :
    T.translation i = (∑ j : Fin d with T.perm j < T.perm i, T.length j) -
      ∑ j : Fin d with j < i, T.length j := rfl

/-- Shifting $\beta_i$ by $w_i$ yields the cumulative length $\sum_{\pi(j) < \pi(i)} \lambda_j$. -/
theorem partEndpoint_add_translation (T : IntervalExchange d) (i : Fin d) :
    T.partEndpoint i.castSucc + T.translation i =
      ∑ j : Fin d with T.perm j < T.perm i, T.length j := by
  have hsum : (∑ j : Fin d with j.val < i.castSucc.val, T.length j) =
      ∑ j : Fin d with j < i, T.length j := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
    exact Fin.lt_def.symm
  rw [partEndpoint_def, hsum, translation_def, add_sub_cancel]

/-- Piecewise-translation action $T(x) = x + w_i$ for $x \in I_i$ and $T(x) = x$ outside $I$. -/
noncomputable def apply (T : IntervalExchange d) (x : ℝ) : ℝ :=
  x + ∑ i : Fin d, (T.subinterval i).indicator (fun _ ↦ T.translation i) x

/-- Coercion of an interval exchange transformation to its ambient map
$\mathbb{R} \to \mathbb{R}$. -/
noncomputable instance instCoeFun : CoeFun (IntervalExchange d) (fun _ ↦ ℝ → ℝ) where
  coe := apply

/-- Definitional unfolding of `apply`. -/
theorem apply_def (T : IntervalExchange d) (x : ℝ) :
    T x = x + ∑ i : Fin d, (T.subinterval i).indicator (fun _ ↦ T.translation i) x := rfl

/-- On the $i$-th continuity subinterval $I_i$, $T$ translates by $w_i$. -/
theorem apply_of_mem_subinterval (T : IntervalExchange d) {i : Fin d} {x : ℝ}
    (hx : x ∈ T.subinterval i) : T x = x + T.translation i := by
  rw [apply_def, Finset.sum_eq_single i]
  · rw [indicator_of_mem hx]
  · exact fun j _ hji ↦ indicator_of_notMem (fun hxj ↦ hji (T.subinterval_eq_of_mem hxj hx)) _
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Evaluating $T$ at the left partition endpoint $\beta_i$ gives $\beta_i + w_i$. -/
@[simp, grind =]
theorem apply_partEndpoint_castSucc_eq_add (T : IntervalExchange d) (i : Fin d) :
    T (T.partEndpoint i.castSucc) = T.partEndpoint i.castSucc + T.translation i :=
  T.apply_of_mem_subinterval (T.left_mem_subinterval i)

/-- Outside its domain $I = [0, |\lambda|)$, $T$ acts as the identity. -/
@[simp, grind =]
theorem apply_of_notMem_domain (T : IntervalExchange d) {x : ℝ} (hx : x ∉ T.domain) :
    T x = x := by
  rw [apply_def, Finset.sum_eq_zero, add_zero]
  exact fun i _ ↦ indicator_of_notMem (fun hxi ↦ hx (T.subinterval_subset_domain i hxi)) _

/-- Every interval exchange transformation is Borel measurable as a map
$\mathbb{R} \to \mathbb{R}$. -/
theorem measurable_coe (T : IntervalExchange d) : Measurable (T : ℝ → ℝ) :=
  measurable_id.add <| Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.indicator (T.measurableSet_subinterval i)

/-- The inverse interval exchange transformation $T_{(\lambda \circ \pi^{-1}, \pi^{-1})}$. -/
def symm (T : IntervalExchange d) : IntervalExchange d where
  one_le := T.one_le
  length i := T.length (T.perm.symm i)
  length_pos i := T.length_pos (T.perm.symm i)
  perm := T.perm.symm

/-- Definitional unfolding of `symm`. -/
theorem symm_def (T : IntervalExchange d) :
    T.symm = ⟨T.one_le, fun i ↦ T.length (T.perm.symm i),
      fun i ↦ T.length_pos (T.perm.symm i), T.perm.symm⟩ := rfl

/-- The $i$-th subinterval length of `T.symm` equals `T.length (T.perm.symm i)`. -/
@[simp, grind =]
theorem symm_length (T : IntervalExchange d) (i : Fin d) :
    T.symm.length i = T.length (T.perm.symm i) := rfl

/-- The permutation of `T.symm` equals `T.perm.symm`. -/
@[simp, grind =]
theorem symm_perm (T : IntervalExchange d) : T.symm.perm = T.perm.symm := rfl

/-- Taking the inverse of `IntervalExchange.symm` recovers `T`. -/
@[simp, grind =]
theorem symm_symm (T : IntervalExchange d) : T.symm.symm = T := by
  ext i <;> simp [symm]

/-- `T.symm` has the same total length $|\lambda|$ as `T`. -/
@[simp, grind =]
theorem symm_totalLength (T : IntervalExchange d) : T.symm.totalLength = T.totalLength :=
  Equiv.sum_comp T.perm.symm T.length

/-- `T.symm` has the same domain $I = [0, |\lambda|)$ as `T`. -/
@[simp, grind =]
theorem symm_domain (T : IntervalExchange d) : T.symm.domain = T.domain := by
  rw [domain_def, domain_def, symm_totalLength]

private lemma sum_symm_length_filter (T : IntervalExchange d) (P : Fin d → Prop)
    [DecidablePred P] [DecidablePred (fun j ↦ P (T.perm j))] :
    (∑ j : Fin d with P j, T.symm.length j) = ∑ j : Fin d with P (T.perm j), T.length j := by
  refine Finset.sum_nbij' (fun j ↦ T.perm.symm j) (fun j ↦ T.perm j) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa using hj
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · exact fun j _ ↦ T.perm.apply_symm_apply j
  · exact fun j _ ↦ T.perm.symm_apply_apply j
  · exact fun _ _ ↦ rfl

/-- Left endpoint of the $\pi(i)$-th subinterval of $T^{-1}$ equals $\beta_i + w_i$. -/
theorem symm_partEndpoint_castSucc_perm (T : IntervalExchange d) (i : Fin d) :
    T.symm.partEndpoint (T.perm i).castSucc = T.partEndpoint i.castSucc + T.translation i := by
  rw [partEndpoint_add_translation, partEndpoint_def, sum_symm_length_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
  exact Fin.lt_def.symm

/-- Right endpoint of the $\pi(i)$-th subinterval of $T^{-1}$ equals $\beta_{i+1} + w_i$. -/
theorem symm_partEndpoint_succ_perm (T : IntervalExchange d) (i : Fin d) :
    T.symm.partEndpoint (T.perm i).succ = T.partEndpoint i.succ + T.translation i := by
  rw [partEndpoint_succ, symm_partEndpoint_castSucc_perm, symm_length, T.perm.symm_apply_apply,
    partEndpoint_succ]
  ring

/-- Translation vector of $T^{-1}$ on its $\pi(i)$-th subinterval equals $-w_i$. -/
theorem symm_translation_perm (T : IntervalExchange d) (i : Fin d) :
    T.symm.translation (T.perm i) = -T.translation i := by
  rw [translation_def, sum_symm_length_filter, sum_symm_length_filter, translation_def]
  have h1 : (∑ j : Fin d with T.symm.perm (T.perm j) < T.symm.perm (T.perm i), T.length j) =
      ∑ j : Fin d with j < i, T.length j := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp [symm_perm]
  rw [h1]
  ring

/-- Image of $I_i$ under $T$ is the $\pi(i)$-th subinterval of $T^{-1}$. -/
theorem image_subinterval (T : IntervalExchange d) (i : Fin d) :
    T '' T.subinterval i = T.symm.subinterval (T.perm i) := by
  rw [EqOn.image_eq fun y hy ↦ T.apply_of_mem_subinterval hy, subinterval_def,
    image_add_const_Ico, subinterval_def, symm_partEndpoint_castSucc_perm,
    symm_partEndpoint_succ_perm]

/-- Image $T(\beta_i)$ equals the $\pi(i)$-th left partition endpoint of $T^{-1}$. -/
theorem apply_partEndpoint_castSucc (T : IntervalExchange d) (i : Fin d) :
    T (T.partEndpoint i.castSucc) = T.symm.partEndpoint (T.perm i).castSucc := by
  rw [T.apply_partEndpoint_castSucc_eq_add, symm_partEndpoint_castSucc_perm]

/-- Every interval exchange transformation maps $I = [0, |\lambda|)$ into itself. -/
theorem mapsTo_domain (T : IntervalExchange d) : MapsTo T T.domain T.domain := by
  intro x hx
  obtain ⟨i, hxi⟩ := T.exists_mem_subinterval_of_mem_domain hx
  have hy : T x ∈ T.symm.subinterval (T.perm i) := T.image_subinterval i ▸ mem_image_of_mem T hxi
  exact T.symm_domain ▸ T.symm.subinterval_subset_domain (T.perm i) hy

/-- Left-inverse cancellation $T^{-1}(T(x)) = x$ on all of $\mathbb{R}$. -/
@[simp, grind =]
theorem symm_apply_apply (T : IntervalExchange d) (x : ℝ) : T.symm (T x) = x := by
  by_cases hx : x ∈ T.domain
  · obtain ⟨i, hxi⟩ := T.exists_mem_subinterval_of_mem_domain hx
    have hTx : T x ∈ T.symm.subinterval (T.perm i) :=
      T.image_subinterval i ▸ mem_image_of_mem T hxi
    rw [T.symm.apply_of_mem_subinterval hTx, T.apply_of_mem_subinterval hxi,
      T.symm_translation_perm i]
    ring
  · rw [T.apply_of_notMem_domain hx, T.symm.apply_of_notMem_domain (by rwa [T.symm_domain])]

/-- Right-inverse cancellation $T(T^{-1}(x)) = x$ on all of $\mathbb{R}$. -/
@[simp, grind =]
theorem apply_symm_apply (T : IntervalExchange d) (x : ℝ) : T (T.symm x) = x := by
  have h := T.symm.symm_apply_apply x
  rwa [T.symm_symm] at h

/-- Every interval exchange transformation is globally injective on $\mathbb{R}$. -/
theorem injective_coe (T : IntervalExchange d) : Injective (T : ℝ → ℝ) :=
  Function.LeftInverse.injective T.symm_apply_apply

/-- Iterated left-inverse cancellation $(T^{-1})^n(T^n(x)) = x$. -/
theorem iterate_symm_iterate (T : IntervalExchange d) (n : ℕ) (x : ℝ) :
    (T.symm : ℝ → ℝ)^[n] ((T : ℝ → ℝ)^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', T.symm_apply_apply, ih]

/-- Iterated right-inverse cancellation $T^n((T^{-1})^n(x)) = x$. -/
theorem iterate_apply_symm_iterate (T : IntervalExchange d) (n : ℕ) (x : ℝ) :
    (T : ℝ → ℝ)^[n] ((T.symm : ℝ → ℝ)^[n] x) = x := by
  have h := T.symm.iterate_symm_iterate n x
  rwa [T.symm_symm] at h

/-- Every iterate $T^n$ maps $I = [0, |\lambda|)$ into itself. -/
theorem mapsTo_iterate_domain (T : IntervalExchange d) (n : ℕ) :
    MapsTo (T : ℝ → ℝ)^[n] T.domain T.domain := T.mapsTo_domain.iterate n

/-- Every interval exchange transformation restricts to a bijection of $I = [0, |\lambda|)$ with
explicit inverse $T_{(\lambda \circ \pi^{-1}, \pi^{-1})}$. -/
theorem bijOn_domain (T : IntervalExchange d) : BijOn T T.domain T.domain :=
  ⟨T.mapsTo_domain, T.injective_coe.injOn, fun y hy ↦
    ⟨T.symm y, T.symm_domain ▸ T.symm.mapsTo_domain (T.symm_domain.symm ▸ hy),
      T.apply_symm_apply y⟩⟩

/-- Every interval exchange transformation preserves one-dimensional Borel Lebesgue measure on
$\mathbb{R}$. -/
theorem measurePreserving_volume (T : IntervalExchange d) :
    MeasurePreserving T volume volume := by
  refine ⟨T.measurable_coe, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply T.measurable_coe hs]
  let J : Fin d → Set ℝ := fun i ↦ T.symm.subinterval (T.perm i)
  have hJ_disj : (univ : Set (Fin d)).PairwiseDisjoint J := fun i _ j _ hij ↦
    T.symm.pairwiseDisjoint_subinterval (mem_univ _) (mem_univ _) (T.perm.injective.ne hij)
  have hJ_union : (⋃ i, J i) = T.domain := by
    rw [← T.symm_domain, ← T.symm.iUnion_subinterval_eq_domain]
    exact T.perm.surjective.iUnion_comp T.symm.subinterval
  have hpre_compl : T.domainᶜ ∩ (T ⁻¹' s) = T.domainᶜ ∩ s := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_preimage]
    exact ⟨fun ⟨hxD, hxT⟩ ↦ ⟨hxD, T.apply_of_notMem_domain hxD ▸ hxT⟩,
      fun ⟨hxD, hxs⟩ ↦ ⟨hxD, by rwa [T.apply_of_notMem_domain hxD]⟩⟩
  have hvol_i : ∀ i, volume ((T ⁻¹' s) ∩ T.subinterval i) = volume (s ∩ J i) := fun i ↦ by
    have heq : (fun y ↦ y + (-T.translation i)) ⁻¹' ((T ⁻¹' s) ∩ T.subinterval i) = s ∩ J i := by
      ext y
      simp only [mem_preimage, mem_inter_iff, J, ← T.image_subinterval i, mem_image]
      refine ⟨fun ⟨hTy, hyI⟩ ↦ ?_, fun ⟨hys, x, hxI, hxy⟩ ↦ ?_⟩
      · rw [T.apply_of_mem_subinterval hyI, neg_add_cancel_right] at hTy
        refine ⟨hTy, y + -T.translation i, hyI, ?_⟩
        rw [T.apply_of_mem_subinterval hyI, neg_add_cancel_right]
      · subst hxy
        rw [T.apply_of_mem_subinterval hxI] at hys ⊢
        have hx_eq : x + T.translation i + -T.translation i = x := by ring
        rw [hx_eq]
        exact ⟨by rwa [T.apply_of_mem_subinterval hxI], hxI⟩
    rw [← heq, measure_preimage_add_right]
  have hsplit1 : volume (T ⁻¹' s) =
      volume ((T ⁻¹' s) ∩ T.domain) + volume (T.domainᶜ ∩ (T ⁻¹' s)) := by
    rw [← measure_inter_add_sdiff (T ⁻¹' s) T.measurableSet_domain, sdiff_eq_compl_inter]
  have hsplit2 : volume s = volume (s ∩ T.domain) + volume (T.domainᶜ ∩ s) := by
    rw [← measure_inter_add_sdiff s T.measurableSet_domain, sdiff_eq_compl_inter]
  have hdisj_pre : Pairwise (Function.onFun Disjoint fun i ↦ (T ⁻¹' s) ∩ T.subinterval i) :=
    fun i j hij ↦ (T.pairwiseDisjoint_subinterval (mem_univ i) (mem_univ j) hij).mono
      inter_subset_right inter_subset_right
  have hdisj_s : Pairwise (Function.onFun Disjoint fun i ↦ s ∩ J i) :=
    fun i j hij ↦ (hJ_disj (mem_univ i) (mem_univ j) hij).mono
      inter_subset_right inter_subset_right
  rw [hsplit1, hsplit2, hpre_compl,
    show (T ⁻¹' s) ∩ T.domain = ⋃ i, ((T ⁻¹' s) ∩ T.subinterval i) by
      rw [← T.iUnion_subinterval_eq_domain, inter_iUnion],
    show s ∩ T.domain = ⋃ i, (s ∩ J i) by rw [← hJ_union, inter_iUnion],
    measure_iUnion hdisj_pre
      (fun i ↦ (hs.preimage T.measurable_coe).inter (T.measurableSet_subinterval i)),
    measure_iUnion hdisj_s (fun i ↦ hs.inter (T.symm.measurableSet_subinterval (T.perm i)))]
  simp_rw [hvol_i]

/-- Every interval exchange transformation preserves Lebesgue measure restricted to its domain
$I = [0, |\lambda|)$. -/
theorem measurePreserving_restrict_domain (T : IntervalExchange d) :
    MeasurePreserving T (volume.restrict T.domain) (volume.restrict T.domain) := by
  have hpre : T ⁻¹' T.domain = T.domain := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ T.mapsTo_domain hx⟩
    by_contra hnx
    rw [mem_preimage, T.apply_of_notMem_domain hnx] at hx
    exact hnx hx
  simpa only [hpre] using T.measurePreserving_volume.restrict_preimage T.measurableSet_domain

/-- Single-step rigid translation of $[u, v)$ when $(u, v) \subseteq (0, |\lambda|)$ avoids
$D_T$. -/
theorem step_translate_of_disjoint_discontinuities (T : IntervalExchange d) {u v : ℝ}
    (huv : u < v) (hIoo : Ioo u v ⊆ Ioo 0 T.totalLength)
    (hdisj : ∀ z ∈ T.discontinuities, z ∉ Ioo u v) :
    ∃ i : Fin d, (∀ y ∈ Ico u v, T y = y + T.translation i) ∧
      u + T.translation i ∈ Ico 0 T.totalLength ∧ v + T.translation i ≤ T.totalLength := by
  obtain ⟨i, hi_sub⟩ := T.exists_Ioo_subset_of_disjoint_discontinuities huv hIoo hdisj
  have hbds := Ioo_bounds_of_subset huv hi_sub
  refine ⟨i, fun y hy ↦ T.apply_of_mem_subinterval ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_, ?_⟩
  · have hmem : u + T.translation i ∈ T.symm.subinterval (T.perm i) := by
      rw [mem_subinterval_iff, T.symm_partEndpoint_castSucc_perm, T.symm_partEndpoint_succ_perm]
      exact ⟨by linarith [hbds.1], by linarith [hbds.2]⟩
    simpa only [domain_def, T.symm_totalLength] using
      T.symm.subinterval_subset_domain (T.perm i) hmem
  · have h1 := T.symm.partEndpoint_le_totalLength (T.perm i).succ
    rw [T.symm_totalLength, T.symm_partEndpoint_succ_perm] at h1
    linarith [hbds.2]

/-! ### First-Return Recurrence and Subinterval Induction -/

section FirstReturn

/-- Every nonempty open subinterval $(u, v) \subseteq I$ returns to meet itself under a positive
iterate of $T$. -/
theorem exists_iterate_inter_Ioo_nonempty (T : IntervalExchange d) {u v : ℝ}
    (hu0 : 0 ≤ u) (huv : u < v) (hvL : v ≤ T.totalLength) :
    ∃ n ≥ 1, (Ioo u v ∩ (T : ℝ → ℝ)^[n] '' Ioo u v).Nonempty := by
  have hfin : IsFiniteMeasure (volume.restrict T.domain) :=
    ⟨by rw [Measure.restrict_apply_univ, domain_def, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have hcons : Conservative T (volume.restrict T.domain) :=
    T.measurePreserving_restrict_domain.conservative
  have hsub : Ioo u v ⊆ T.domain := fun x ⟨hx1, hx2⟩ ↦ ⟨hu0.trans hx1.le, hx2.trans_le hvL⟩
  have hpos : (volume.restrict T.domain) (Ioo u v) ≠ 0 := by
    rw [Measure.restrict_eq_self volume hsub, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne'
  obtain ⟨x, hx, m, hm0, hxm⟩ :=
    hcons.exists_mem_iterate_mem measurableSet_Ioo.nullMeasurableSet hpos
  exact ⟨m, Nat.pos_of_ne_zero hm0, (T : ℝ → ℝ)^[m] x, hxm, x, hx, rfl⟩

private noncomputable def backwardHitSet (T : IntervalExchange d) (a b : ℝ) : Finset ℝ := by
  classical
  let S_fin : Finset ℝ :=
    T.finite_discontinuities.toFinset.filter (fun s ↦ s ∉ Ico a b) ∪
      ({a, b} : Finset ℝ).filter (fun s ↦ 0 < s ∧ s < T.totalLength)
  exact (S_fin.biUnion fun s ↦
    if h : ∃ m : ℕ, 1 ≤ m ∧ (T.symm : ℝ → ℝ)^[m] s ∈ Ico a b then
      {(T.symm : ℝ → ℝ)^[Nat.find h] s}
    else ∅).filter (fun x ↦ a < x ∧ x < b)

private noncomputable def cutFinset (T : IntervalExchange d) (a b : ℝ) : Finset ℝ := by
  classical
  exact T.finite_discontinuities.toFinset.filter (fun x ↦ a < x ∧ x < b) ∪ T.backwardHitSet a b

private lemma card_cutFinset_le (T : IntervalExchange d) {a b : ℝ} :
    (T.cutFinset a b).card ≤ d + 1 := by
  classical
  let D_fin := T.finite_discontinuities.toFinset
  have hD_card : D_fin.card ≤ d - 1 := by
    let f : Fin (d - 1) → ℝ := fun k ↦
      T.partEndpoint (⟨k.val + 1, by have := T.one_le; omega⟩ : Fin d).castSucc
    have hsub : D_fin ⊆ Finset.univ.image f := fun x hx ↦ by
      rcases mem_discontinuities_iff.mp (T.finite_discontinuities.mem_toFinset.mp hx) with
        ⟨i, hi1, rfl⟩
      refine Finset.mem_image.mpr ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp [f]; congr 1; ext; simp only [Fin.val_castSucc]; omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  let D_in := D_fin.filter (fun x ↦ a < x ∧ x < b)
  let D_out := D_fin.filter (fun s ↦ s ∉ Ico a b)
  have hD_disj : Disjoint D_in D_out := Finset.disjoint_left.mpr fun x hxin hxout ↦
    (Finset.mem_filter.mp hxout).2 ⟨(Finset.mem_filter.mp hxin).2.1.le,
      (Finset.mem_filter.mp hxin).2.2⟩
  have hD_sum : D_in.card + D_out.card ≤ D_fin.card := by
    rw [← Finset.card_union_of_disjoint hD_disj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  let E_ab := ({a, b} : Finset ℝ).filter (fun s ↦ 0 < s ∧ s < T.totalLength)
  have hE_card : E_ab.card ≤ 2 := (Finset.card_filter_le _ _).trans (Finset.card_insert_le a {b})
  have hB_le : (T.backwardHitSet a b).card ≤ (D_out ∪ E_ab).card := by
    dsimp only [backwardHitSet]
    refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum (g := fun _ ↦ 1) fun s _ ↦ ?_).trans ?_
    · split_ifs <;> simp
    · simp only [Finset.sum_const, smul_eq_mul, mul_one, D_out, D_fin, E_ab, le_rfl]
  have hS_le : (D_out ∪ E_ab).card ≤ D_out.card + 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left hE_card _)
  have htot : (T.cutFinset a b).card ≤ D_in.card + (T.backwardHitSet a b).card := by
    simpa only [cutFinset, D_in, D_fin] using Finset.card_union_le D_in (T.backwardHitSet a b)
  have hd1 := T.one_le
  omega

private lemma mem_backwardHitSet_of_first_hit {T : IntervalExchange d} {a b s y : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hJ : y ∈ Ioo a b)
    (hs : (s ∈ T.discontinuities ∧ s ∉ Ico a b) ∨ ((s = a ∨ s = b) ∧ 0 < s ∧ s < T.totalLength))
    (hy : (T : ℝ → ℝ)^[m] y = s)
    (havoid : ∀ j : ℕ, 1 ≤ j → j < m → (T : ℝ → ℝ)^[j] y ∉ Ico a b) :
    y ∈ T.backwardHitSet a b := by
  classical
  have hsymm_m : (T.symm : ℝ → ℝ)^[m] s = y := by rw [← hy, T.iterate_symm_iterate]
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (T.symm : ℝ → ℝ)^[k] s ∈ Ico a b :=
    ⟨m, hm, hsymm_m ▸ Ioo_subset_Ico_self hJ⟩
  have hmin : Nat.find hex = m := by
    refine le_antisymm (Nat.find_min' hex ⟨hm, hsymm_m ▸ Ioo_subset_Ico_self hJ⟩) ?_
    by_contra! hlt
    let k0 := Nat.find hex
    have hk_spec : 1 ≤ k0 ∧ (T.symm : ℝ → ℝ)^[k0] s ∈ Ico a b := Nat.find_spec hex
    have hk_lt : k0 < m := hlt
    have hs_eq : s = (T : ℝ → ℝ)^[k0 + (m - k0)] y := by
      rw [Nat.add_sub_of_le hk_lt.le]; exact hy.symm
    have heq : (T.symm : ℝ → ℝ)^[k0] s = (T : ℝ → ℝ)^[m - k0] y := by
      rw [hs_eq, Function.iterate_add_apply, T.iterate_symm_iterate]
    exact havoid (m - k0) (by omega) (by omega) (heq ▸ hk_spec.2)
  dsimp only [backwardHitSet]
  refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s, ?_, ?_⟩, hJ.1, hJ.2⟩
  · rw [Finset.mem_union]
    rcases hs with ⟨hsD, hsJ⟩ | ⟨hsab, hs0, hsL⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨T.finite_discontinuities.mem_toFinset.mpr hsD, hsJ⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨by rcases hsab with rfl | rfl <;> simp, hs0, hsL⟩)
  · split_ifs; rw [hmin, hsymm_m, Finset.mem_singleton]

private lemma open_branch_step_induction (T : IntervalExchange d) {a b u v : ℝ}
    (ha0 : 0 ≤ a) (hbL : b ≤ T.totalLength) (huv : u < v) (hsub : Ioo u v ⊆ Ioo a b)
    (hcut : ∀ x ∈ T.cutFinset a b, x ∉ Ioo u v) :
    ∀ n : ℕ, 1 ≤ n →
      (∀ j : ℕ, 1 ≤ j → j < n → Disjoint ((T : ℝ → ℝ)^[j] '' Ioo u v) (Ico a b)) →
      (∃ c : ℝ, (∀ y ∈ Ico u v, (T : ℝ → ℝ)^[n] y = y + c) ∧
        u + c ∈ Ico 0 T.totalLength ∧ v + c ≤ T.totalLength ∧
        (Ico (u + c) (v + c) ⊆ Ico a b ∨ Disjoint (Ico (u + c) (v + c)) (Ico a b))) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    intro havoid
    have hbds_ab := Ioo_bounds_of_subset huv hsub
    have hstep : ∀ c₀ : ℝ,
        (∀ y ∈ Ico u v, (T : ℝ → ℝ)^[k] y = y + c₀) →
        Ioo (u + c₀) (v + c₀) ⊆ Ioo 0 T.totalLength →
        (∀ z ∈ T.discontinuities, z ∉ Ioo (u + c₀) (v + c₀)) →
        ∃ c : ℝ, (∀ y ∈ Ico u v, (T : ℝ → ℝ)^[k + 1] y = y + c) ∧
          u + c ∈ Ico 0 T.totalLength ∧ v + c ≤ T.totalLength ∧
          (Ico (u + c) (v + c) ⊆ Ico a b ∨ Disjoint (Ico (u + c) (v + c)) (Ico a b)) := by
      intro c₀ hk_eq hk_Ioo hk_disjD
      obtain ⟨i, hi_eq, hu_dom, hv_dom⟩ :=
        T.step_translate_of_disjoint_discontinuities (by linarith) hk_Ioo hk_disjD
      let c := c₀ + T.translation i
      have hIco_on : ∀ y ∈ Ico u v, (T : ℝ → ℝ)^[k + 1] y = y + c := fun y hy ↦ by
        rw [Function.iterate_succ_apply', hk_eq y hy,
          hi_eq _ ⟨by linarith [hy.1], by linarith [hy.2]⟩]
        ring
      have h_no_ab : ∀ s, (s = a ∨ s = b) → 0 < s → s < T.totalLength →
          s ∉ Ioo (u + c) (v + c) := by
        intro s hsab hs0 hsL hs_in
        let y := s - c
        have hy_uv : y ∈ Ioo u v := ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩
        have hTy : (T : ℝ → ℝ)^[k + 1] y = s := by
          rw [hIco_on y (Ioo_subset_Ico_self hy_uv)]; dsimp [y]; ring
        have havoid_y : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (T : ℝ → ℝ)^[j] y ∉ Ico a b :=
          fun j hj1 hjk hj_in ↦
            disjoint_left.mp (havoid j hj1 hjk) (mem_image_of_mem _ hy_uv) hj_in
        exact hcut y (Finset.mem_union_right _ (T.mem_backwardHitSet_of_first_hit (Nat.succ_pos k)
          (hsub hy_uv) (Or.inr ⟨hsab, hs0, hsL⟩) hTy havoid_y)) hy_uv
      have huc_pos : 0 ≤ u + c := by simpa [c, add_assoc] using hu_dom.1
      have hvc_le : v + c ≤ T.totalLength := by simpa [c, add_assoc] using hv_dom
      refine ⟨c, hIco_on, ⟨huc_pos, by simpa [c, add_assoc] using hu_dom.2⟩, hvc_le, ?_⟩
      by_cases h_le_a : v + c ≤ a
      · exact Or.inr (disjoint_left.mpr fun z hz1 hz2 ↦ by linarith [hz1.2, hz2.1])
      · by_cases h_ge_b : b ≤ u + c
        · exact Or.inr (disjoint_left.mpr fun z hz1 hz2 ↦ by linarith [hz1.1, hz2.2])
        · push Not at h_le_a h_ge_b
          have ha_le : a ≤ u + c := le_of_not_gt fun hlt_a ↦
            h_no_ab a (Or.inl rfl) (by linarith) (by linarith) ⟨hlt_a, h_le_a⟩
          have hb_ge : v + c ≤ b := le_of_not_gt fun hgt_b ↦
            h_no_ab b (Or.inr rfl) (by linarith) (by linarith) ⟨h_ge_b, hgt_b⟩
          exact Or.inl fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · refine hstep 0 (fun y _ ↦ by simp)
        (fun z hz ↦ ⟨by linarith [hz.1, hbds_ab.1], by linarith [hz.2, hbds_ab.2]⟩)
        fun z hzD hz_in ↦ ?_
      rw [add_zero, add_zero] at hz_in
      exact hcut z (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨T.finite_discontinuities.mem_toFinset.mpr hzD, (hsub hz_in).1, (hsub hz_in).2⟩)) hz_in
    · obtain ⟨c₀, hk_eq, hu_dom, hv_dom, h_or⟩ :=
        ih hk_pos (fun j hj1 hjk ↦ havoid j hj1 (Nat.lt_succ_of_lt hjk))
      have hk_disj_J := havoid k hk_pos (Nat.lt_succ_self k)
      have hk_disj_Ico : Disjoint (Ico (u + c₀) (v + c₀)) (Ico a b) := by
        refine h_or.resolve_left fun hsub_J ↦ ?_
        obtain ⟨m, hm1, hm2⟩ := exists_between huv
        exact disjoint_left.mp hk_disj_J (mem_image_of_mem _ ⟨hm1, hm2⟩)
          (hk_eq m ⟨hm1.le, hm2⟩ ▸ hsub_J ⟨by linarith, by linarith⟩)
      refine hstep c₀ hk_eq (fun z hz ↦ ⟨by linarith [hz.1, hu_dom.1], by linarith [hz.2]⟩)
        fun z hzD hz_in ↦ ?_
      let y := z - c₀
      have hy_uv : y ∈ Ioo u v := ⟨by linarith [hz_in.1], by linarith [hz_in.2]⟩
      have hTy : (T : ℝ → ℝ)^[k] y = z := by
        rw [hk_eq y (Ioo_subset_Ico_self hy_uv)]; dsimp [y]; ring
      exact hcut y (Finset.mem_union_right _ (T.mem_backwardHitSet_of_first_hit hk_pos (hsub hy_uv)
        (Or.inl ⟨hzD, disjoint_left.mp hk_disj_Ico (Ioo_subset_Ico_self hz_in)⟩) hTy
        (fun j hj1 hjk hj_in ↦ disjoint_left.mp (havoid j hj1 (Nat.lt_succ_of_lt hjk))
          (mem_image_of_mem _ hy_uv) hj_in))) hy_uv

private lemma exists_branch_firstReturn (T : IntervalExchange d) {a b u v : ℝ}
    (ha0 : 0 ≤ a) (hbL : b ≤ T.totalLength) (huv : u < v) (hsub : Ioo u v ⊆ Ioo a b)
    (hcut : ∀ x ∈ T.cutFinset a b, x ∉ Ioo u v) :
    ∃ (n : ℕ) (c : ℝ), 1 ≤ n ∧
      (∀ y ∈ Ico u v, (T : ℝ → ℝ)^[n] y = y + c) ∧
      Ico (u + c) (v + c) ⊆ Ico a b ∧
      (∀ j : ℕ, 1 ≤ j → j < n → ∀ y ∈ Ico u v, (T : ℝ → ℝ)^[j] y ∉ Ico a b) ∧
      (∀ j : ℕ, j < n → ∃ c_j : ℝ, ∀ y ∈ Ico u v, (T : ℝ → ℝ)^[j] y = y + c_j) := by
  classical
  have hbds := Ioo_bounds_of_subset huv hsub
  obtain ⟨m, hm1, z, hz1, x, hx, hzx⟩ :=
    T.exists_iterate_inter_Ioo_nonempty (ha0.trans hbds.1) huv (hbds.2.trans hbL)
  have hex : ∃ n : ℕ, 1 ≤ n ∧ ¬ Disjoint ((T : ℝ → ℝ)^[n] '' Ioo u v) (Ico a b) :=
    ⟨m, hm1, not_disjoint_iff.mpr ⟨z, ⟨x, hx, hzx⟩, Ioo_subset_Ico_self (hsub hz1)⟩⟩
  let n := Nat.find hex
  have hn_spec := Nat.find_spec hex
  have havoid : ∀ j : ℕ, 1 ≤ j → j < n → Disjoint ((T : ℝ → ℝ)^[j] '' Ioo u v) (Ico a b) := by
    intro j hj1 hjn; by_contra hnot; exact Nat.find_min hex hjn ⟨hj1, hnot⟩
  obtain ⟨c, htrans, _, _, h_or⟩ :=
    T.open_branch_step_induction ha0 hbL huv hsub hcut n hn_spec.1 havoid
  have hsub_J : Ico (u + c) (v + c) ⊆ Ico a b := by
    refine h_or.resolve_right fun hdisj ↦ hn_spec.2 (disjoint_left.mpr fun w hw hJ ↦ ?_)
    rcases hw with ⟨y, hy, rfl⟩
    change (T : ℝ → ℝ)^[n] y ∈ Ico a b at hJ
    rw [htrans y (Ioo_subset_Ico_self hy)] at hJ
    exact disjoint_left.mp hdisj ⟨by linarith [hy.1], by linarith [hy.2]⟩ hJ
  refine ⟨n, c, hn_spec.1, htrans, hsub_J, fun j hj1 hjn y hy ↦ ?_, fun j hjn ↦ ?_⟩
  · obtain ⟨c_j, htrans_j, _, _, h_or_j⟩ :=
      T.open_branch_step_induction ha0 hbL huv hsub hcut j hj1
        (fun r hr1 hrj ↦ havoid r hr1 (hrj.trans hjn))
    have hdisj_j : Disjoint (Ico (u + c_j) (v + c_j)) (Ico a b) := by
      refine h_or_j.resolve_left fun hsub_j ↦ ?_
      obtain ⟨w, hw1, hw2⟩ := exists_between huv
      exact disjoint_left.mp (havoid j hj1 hjn) (mem_image_of_mem _ ⟨hw1, hw2⟩)
        (htrans_j w ⟨hw1.le, hw2⟩ ▸ hsub_j ⟨by linarith, by linarith⟩)
    rw [htrans_j y hy]; exact disjoint_left.mp hdisj_j ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj1
    · exact ⟨0, fun y _ ↦ by simp⟩
    · obtain ⟨c_j, htrans_j, _, _, _⟩ := T.open_branch_step_induction ha0 hbL huv hsub hcut j hj1
        (fun r hr1 hrj ↦ havoid r hr1 (hrj.trans hjn))
      exact ⟨c_j, htrans_j⟩

/-- Every point of any nonempty half-open subinterval $J = [a, b) \subseteq I$ returns to $J$
under a positive iterate of $T$. -/
theorem exists_iterate_mem_Ico (T : IntervalExchange d) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hbL : b ≤ T.totalLength) {y : ℝ} (hy : y ∈ Ico a b) :
    ∃ n : ℕ, 1 ≤ n ∧ (T : ℝ → ℝ)^[n] y ∈ Ico a b := by
  classical
  have hcut_in : ∀ x ∈ T.cutFinset a b, a < x ∧ x < b := fun x hx ↦ by
    simp only [cutFinset, backwardHitSet, Finset.mem_union, Finset.mem_filter] at hx
    rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  obtain ⟨M, γ, _, _, hγ0, hγM, hγ_mono, hγ_cut⟩ :=
    exists_partition_of_finset hab (T.cutFinset a b) hcut_in
  have hy_un : y ∈ ⋃ ℓ : Fin M, Ico (γ ℓ.castSucc) (γ ℓ.succ) := by
    rwa [iUnion_Ico_strictMono hγ_mono, hγ0, hγM]
  obtain ⟨ℓ, hyℓ⟩ := mem_iUnion.mp hy_un
  have hℓ_sub : Ioo (γ ℓ.castSucc) (γ ℓ.succ) ⊆ Ioo a b := fun z hz ↦
    ⟨(hγ0 ▸ hγ_mono.monotone (Fin.zero_le ℓ.castSucc)).trans_lt hz.1,
     hz.2.trans_le (hγM ▸ hγ_mono.monotone (Fin.le_last ℓ.succ))⟩
  obtain ⟨n, c, hn1, htrans, hsub_J, _, _⟩ :=
    T.exists_branch_firstReturn ha0 hbL (hγ_mono ℓ.castSucc_lt_succ) hℓ_sub (hγ_cut ℓ)
  exact ⟨n, hn1, htrans y hyℓ ▸ hsub_J ⟨by linarith [hyℓ.1], by linarith [hyℓ.2]⟩⟩

/-- First-return time $r_J(y) = \min\{n \ge 1 \mid T^n(y) \in [a, b)\}$ for $y \in [a, b)$
(taking value $0$ when $\{n \ge 1 \mid T^n(y) \in [a, b)\}$ is empty). -/
noncomputable def firstReturnTime (T : IntervalExchange d) (a b y : ℝ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ (T : ℝ → ℝ)^[n] y ∈ Ico a b}

/-- Definitional unfolding of `firstReturnTime`. -/
theorem firstReturnTime_def (T : IntervalExchange d) (a b y : ℝ) :
    T.firstReturnTime a b y = sInf {n : ℕ | 1 ≤ n ∧ (T : ℝ → ℝ)^[n] y ∈ Ico a b} := rfl

/-- For $y \in [a, b) \subseteq I$, $r_J(y) \ge 1$ and $T^{r_J(y)}(y) \in [a, b)$. -/
theorem firstReturnTime_spec (T : IntervalExchange d) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hbL : b ≤ T.totalLength) {y : ℝ} (hy : y ∈ Ico a b) :
    1 ≤ T.firstReturnTime a b y ∧ (T : ℝ → ℝ)^[T.firstReturnTime a b y] y ∈ Ico a b :=
  have hne : ({n : ℕ | 1 ≤ n ∧ (T : ℝ → ℝ)^[n] y ∈ Ico a b}).Nonempty :=
    T.exists_iterate_mem_Ico ha0 hab hbL hy
  Nat.sInf_mem hne

/-- Any positive return time $n \ge 1$ with $T^n(y) \in [a, b)$ bounds `firstReturnTime` above. -/
theorem firstReturnTime_le (T : IntervalExchange d) {a b y : ℝ} {n : ℕ}
    (hn1 : 1 ≤ n) (hmem : (T : ℝ → ℝ)^[n] y ∈ Ico a b) :
    T.firstReturnTime a b y ≤ n := Nat.sInf_le ⟨hn1, hmem⟩

/-- Positive iterates strictly before `firstReturnTime` avoid $[a, b)$. -/
theorem iterate_notMem_of_lt_firstReturnTime (T : IntervalExchange d) {a b y : ℝ} {j : ℕ}
    (hj1 : 1 ≤ j) (hjl : j < T.firstReturnTime a b y) :
    (T : ℝ → ℝ)^[j] y ∉ Ico a b :=
  fun hmem ↦ hjl.not_ge (T.firstReturnTime_le hj1 hmem)

/-- Characterization of `firstReturnTime` as the unique minimal positive return iterate. -/
theorem firstReturnTime_eq_of_minimal (T : IntervalExchange d) {a b y : ℝ} {n : ℕ}
    (hn1 : 1 ≤ n) (hmem : (T : ℝ → ℝ)^[n] y ∈ Ico a b)
    (hmin : ∀ j : ℕ, 1 ≤ j → j < n → (T : ℝ → ℝ)^[j] y ∉ Ico a b) :
    T.firstReturnTime a b y = n := by
  have hne : ({k : ℕ | 1 ≤ k ∧ (T : ℝ → ℝ)^[k] y ∈ Ico a b}).Nonempty := ⟨n, hn1, hmem⟩
  have hspec := Nat.sInf_mem hne
  exact le_antisymm (T.firstReturnTime_le hn1 hmem)
    (le_of_not_gt fun hlt ↦ hmin _ hspec.1 hlt hspec.2)

/-- Induced first-return map $T_J(y) = T^{r_J(y)}(y)$ on $J = [a, b)$. -/
noncomputable def firstReturnMap (T : IntervalExchange d) (a b y : ℝ) : ℝ :=
  (T : ℝ → ℝ)^[T.firstReturnTime a b y] y

/-- Definitional unfolding of `firstReturnMap`. -/
theorem firstReturnMap_def (T : IntervalExchange d) (a b : ℝ) :
    T.firstReturnMap a b = fun y ↦ (T : ℝ → ℝ)^[T.firstReturnTime a b y] y := rfl

/-- Evaluation of `firstReturnMap` at a point `y`: $T_J(y) = T^{r_J(y)}(y)$. -/
@[simp, grind =]
theorem firstReturnMap_apply (T : IntervalExchange d) (a b y : ℝ) :
    T.firstReturnMap a b y = (T : ℝ → ℝ)^[T.firstReturnTime a b y] y := rfl

/-- The induced first-return map $T_J$ maps $[a, b)$ into $[a, b)$. -/
theorem mapsTo_firstReturnMap (T : IntervalExchange d) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hbL : b ≤ T.totalLength) :
    MapsTo (T.firstReturnMap a b) (Ico a b) (Ico a b) :=
  fun _ hy ↦ (T.firstReturnTime_spec ha0 hab hbL hy).2

/-- The induced first-return map $T_J$ is injective on $[a, b)$. -/
theorem injOn_firstReturnMap (T : IntervalExchange d) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hbL : b ≤ T.totalLength) :
    InjOn (T.firstReturnMap a b) (Ico a b) := by
  have haux : ∀ {x y : ℝ}, x ∈ Ico a b → T.firstReturnMap a b x = T.firstReturnMap a b y →
      T.firstReturnTime a b x < T.firstReturnTime a b y → False := by
    intro x y hx hxy hpq
    simp only [firstReturnMap_apply] at hxy
    let p := T.firstReturnTime a b x
    let q := T.firstReturnTime a b y
    have heq : (T : ℝ → ℝ)^[p] x = (T : ℝ → ℝ)^[p] ((T : ℝ → ℝ)^[q - p] y) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hpq.le]
      exact hxy
    have hp1 := (T.firstReturnTime_spec ha0 hab hbL hx).1
    exact T.iterate_notMem_of_lt_firstReturnTime (by omega) (by omega)
      (T.injective_coe.iterate p heq ▸ hx)
  intro x hx y hy hxy
  rcases lt_trichotomy (T.firstReturnTime a b x) (T.firstReturnTime a b y) with hlt | heq | hgt
  · exact (haux hx hxy hlt).elim
  · simp only [firstReturnMap_apply] at hxy
    exact T.injective_coe.iterate (T.firstReturnTime a b x) (heq ▸ hxy)
  · exact (haux hy hxy.symm hgt).elim

/-- Strengthened first-return subinterval decomposition recording both the induced first-return
translations on $J = \bigsqcup_{\ell=0}^{M-1} [\gamma_\ell, \gamma_{\ell+1})$ ($1 \le M \le d + 2$)
and rigid translation of every intermediate Kakutani tower level
$T^j([\gamma_\ell, \gamma_{\ell+1}))$ for $0 \le j < r_\ell$. -/
theorem exists_firstReturn_partition_with_steps (T : IntervalExchange d) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hbL : b ≤ T.totalLength) :
    ∃ (M : ℕ) (γ : Fin (M + 1) → ℝ) (r : Fin M → ℕ) (v : Fin M → ℝ),
      1 ≤ M ∧ M ≤ d + 2 ∧ γ 0 = a ∧ γ (Fin.last M) = b ∧ StrictMono γ ∧
      (⋃ ℓ : Fin M, Ico (γ ℓ.castSucc) (γ ℓ.succ)) = Ico a b ∧
      (univ : Set (Fin M)).PairwiseDisjoint (fun ℓ ↦ Ico (γ ℓ.castSucc) (γ ℓ.succ)) ∧
      (∀ ℓ : Fin M, 1 ≤ r ℓ ∧ ∀ y ∈ Ico (γ ℓ.castSucc) (γ ℓ.succ),
        T.firstReturnTime a b y = r ℓ ∧ T.firstReturnMap a b y = y + v ℓ) ∧
      (∀ (ℓ : Fin M) (j : ℕ), j < r ℓ →
        ∃ c_j : ℝ, ∀ y ∈ Ico (γ ℓ.castSucc) (γ ℓ.succ), (T : ℝ → ℝ)^[j] y = y + c_j) ∧
      BijOn (T.firstReturnMap a b) (Ico a b) (Ico a b) := by
  classical
  have hcut_in : ∀ x ∈ T.cutFinset a b, a < x ∧ x < b := fun x hx ↦ by
    simp only [cutFinset, backwardHitSet, Finset.mem_union, Finset.mem_filter] at hx
    rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  obtain ⟨M, γ, hM1, hM_eq, hγ0, hγM, hγ_mono, hγ_cut⟩ :=
    exists_partition_of_finset hab (T.cutFinset a b) hcut_in
  have hM_le : M ≤ d + 2 := by have hc := T.card_cutFinset_le (a := a) (b := b); omega
  have h_branch := fun ℓ : Fin M ↦ T.exists_branch_firstReturn ha0 hbL (hγ_mono ℓ.castSucc_lt_succ)
    (fun z hz ↦ ⟨(hγ0 ▸ hγ_mono.monotone (Fin.zero_le ℓ.castSucc)).trans_lt hz.1,
      hz.2.trans_le (hγM ▸ hγ_mono.monotone (Fin.le_last ℓ.succ))⟩) (hγ_cut ℓ)
  let r : Fin M → ℕ := fun ℓ ↦ (h_branch ℓ).choose
  let v : Fin M → ℝ := fun ℓ ↦ (h_branch ℓ).choose_spec.choose
  have hrv := fun ℓ ↦ (h_branch ℓ).choose_spec.choose_spec
  have hconst : ∀ ℓ : Fin M, 1 ≤ r ℓ ∧ ∀ y ∈ Ico (γ ℓ.castSucc) (γ ℓ.succ),
      T.firstReturnTime a b y = r ℓ ∧ T.firstReturnMap a b y = y + v ℓ := fun ℓ ↦ by
    refine ⟨(hrv ℓ).1, fun y hy ↦ ?_⟩
    have htime := T.firstReturnTime_eq_of_minimal (hrv ℓ).1
      ((hrv ℓ).2.1 y hy ▸ (hrv ℓ).2.2.1 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (fun j hj1 hjr ↦ (hrv ℓ).2.2.2.1 j hj1 hjr y hy)
    exact ⟨htime, by rw [firstReturnMap_apply, htime, (hrv ℓ).2.1 y hy]⟩
  have hunion_part : (⋃ ℓ : Fin M, Ico (γ ℓ.castSucc) (γ ℓ.succ)) = Ico a b := by
    rw [iUnion_Ico_strictMono hγ_mono, hγ0, hγM]
  have hdisj_part := pairwiseDisjoint_Ico_strictMono hγ_mono
  have hinj := T.injOn_firstReturnMap ha0 hab hbL
  have him_eq : ∀ ℓ : Fin M, (T.firstReturnMap a b) '' Ico (γ ℓ.castSucc) (γ ℓ.succ) =
      Ico (γ ℓ.castSucc + v ℓ) (γ ℓ.succ + v ℓ) :=
    fun ℓ ↦ (EqOn.image_eq fun y hy ↦ ((hconst ℓ).2 y hy).2).trans (image_add_const_Ico _ _ _)
  have him_disj : (univ : Set (Fin M)).PairwiseDisjoint
      (fun ℓ ↦ Ico (γ ℓ.castSucc + v ℓ) (γ ℓ.succ + v ℓ)) := by
    intro i _ j _ hij
    rw [Function.onFun, ← him_eq i, ← him_eq j]
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have heq := hinj (hunion_part ▸ mem_iUnion.mpr ⟨i, hx⟩)
      (hunion_part ▸ mem_iUnion.mpr ⟨j, hy⟩) hxy.symm
    exact disjoint_left.mp (hdisj_part (mem_univ i) (mem_univ j) hij) hx (heq ▸ hy)
  have hsum_len : ∑ ℓ : Fin M, ((γ ℓ.succ + v ℓ) - (γ ℓ.castSucc + v ℓ)) = b - a := by
    simp_rw [show ∀ ℓ : Fin M, (γ ℓ.succ + v ℓ) - (γ ℓ.castSucc + v ℓ) =
      γ ℓ.succ - γ ℓ.castSucc from fun _ ↦ by ring]
    have htel : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
        (∑ ℓ : Fin n, (f ℓ.succ - f ℓ.castSucc)) = f (Fin.last n) - f 0 := by
      intro n f
      induction n with
      | zero =>
        have h0 : Fin.last 0 = (0 : Fin 1) := rfl
        simp [h0]
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        have hstep := ih (fun j ↦ f j.castSucc)
        simp only [Fin.succ_castSucc, Fin.castSucc_zero] at hstep ⊢
        rw [hstep, Fin.succ_last]
        ring
    rw [htel M γ, hγM, hγ0]
  have him_union : (⋃ ℓ : Fin M, Ico (γ ℓ.castSucc + v ℓ) (γ ℓ.succ + v ℓ)) = Ico a b :=
    iUnion_Ico_eq_Ico_of_sum_length (fun ℓ ↦ by linarith [hγ_mono ℓ.castSucc_lt_succ])
      (fun ℓ ↦ (hrv ℓ).2.2.1) him_disj hsum_len
  have hbij : BijOn (T.firstReturnMap a b) (Ico a b) (Ico a b) := by
    refine ⟨T.mapsTo_firstReturnMap ha0 hab hbL, hinj, fun z hz ↦ ?_⟩
    rcases mem_iUnion.mp (him_union.symm ▸ hz) with ⟨ℓ, hzℓ⟩
    rcases him_eq ℓ ▸ hzℓ with ⟨y, hy, rfl⟩
    exact ⟨y, hunion_part ▸ mem_iUnion.mpr ⟨ℓ, hy⟩, rfl⟩
  exact ⟨M, γ, r, v, hM1, hM_le, hγ0, hγM, hγ_mono, hunion_part, hdisj_part, hconst,
    fun ℓ ↦ (hrv ℓ).2.2.2.2, hbij⟩

/-- First-return subinterval induction: for every nonempty $J = [a, b) \subseteq I$, $J$
partitions into $1 \le M \le d + 2$ half-open intervals $[\gamma_\ell, \gamma_{\ell+1})$ on each
of which `firstReturnTime` is constant and `firstReturnMap` acts by translation, and
`firstReturnMap` restricts to a bijection of $J$. -/
theorem exists_firstReturn_partition (T : IntervalExchange d) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hbL : b ≤ T.totalLength) :
    ∃ (M : ℕ) (γ : Fin (M + 1) → ℝ) (r : Fin M → ℕ) (v : Fin M → ℝ),
      1 ≤ M ∧ M ≤ d + 2 ∧ γ 0 = a ∧ γ (Fin.last M) = b ∧ StrictMono γ ∧
      (⋃ ℓ : Fin M, Ico (γ ℓ.castSucc) (γ ℓ.succ)) = Ico a b ∧
      (univ : Set (Fin M)).PairwiseDisjoint (fun ℓ ↦ Ico (γ ℓ.castSucc) (γ ℓ.succ)) ∧
      (∀ ℓ : Fin M, 1 ≤ r ℓ ∧ ∀ y ∈ Ico (γ ℓ.castSucc) (γ ℓ.succ),
        T.firstReturnTime a b y = r ℓ ∧ T.firstReturnMap a b y = y + v ℓ) ∧
      BijOn (T.firstReturnMap a b) (Ico a b) (Ico a b) := by
  obtain ⟨M, γ, r, v, h1, h2, h3, h4, h5, h6, h7, h8, _, h10⟩ :=
    T.exists_firstReturn_partition_with_steps ha0 hab hbL
  exact ⟨M, γ, r, v, h1, h2, h3, h4, h5, h6, h7, h8, h10⟩

/-- The induced first-return map $T_J$ on any nonempty half-open subinterval
$J = [a, b) \subseteq I$ is a bijection of $J$. -/
theorem bijOn_firstReturnMap (T : IntervalExchange d) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hbL : b ≤ T.totalLength) :
    BijOn (T.firstReturnMap a b) (Ico a b) (Ico a b) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbij⟩ :=
    T.exists_firstReturn_partition ha0 hab hbL
  exact hbij

end FirstReturn

/-- Nontriviality witness: there exists a two-interval exchange transformation on $[0, 1)$ with
nonempty interior discontinuity set and non-identity action on its domain. -/
theorem exists_nontrivial_intervalExchange :
    ∃ T : IntervalExchange 2, T.totalLength = 1 ∧ T.discontinuities.Nonempty ∧
      ∃ x ∈ T.domain, T x ≠ x := by
  let T : IntervalExchange 2 :=
    { one_le := by decide
      length := ![1 / 2, 1 / 2]
      length_pos := fun i ↦ by fin_cases i <;> norm_num
      perm := Equiv.swap 0 1 }
  have hlen : T.totalLength = 1 := by
    rw [totalLength_def, Fin.sum_univ_two]; dsimp [T]; norm_num
  have h0_sub : (0 : ℝ) ∈ T.subinterval 0 := by
    rw [mem_subinterval_iff, show (0 : Fin 2).castSucc = 0 from rfl, partEndpoint_zero,
      partEndpoint_succ, show (0 : Fin 2).castSucc = 0 from rfl, partEndpoint_zero, zero_add]
    exact ⟨le_rfl, by dsimp [T]; norm_num⟩
  have hT0 : T 0 = 1 / 2 := by
    rw [T.apply_of_mem_subinterval h0_sub, translation_def, zero_add]
    have h1 : (∑ j : Fin 2 with T.perm j < T.perm 0, T.length j) = 1 / 2 := by
      rw [Finset.sum_filter, Fin.sum_univ_two]; simp [T]
    have h2 : (∑ j : Fin 2 with j < 0, T.length j) = 0 := by simp
    rw [h1, h2, sub_zero]
  refine ⟨T, hlen, ⟨T.partEndpoint (1 : Fin 2).castSucc, ⟨1, le_rfl, rfl⟩⟩,
    0, T.zero_mem_domain, by rw [hT0]; norm_num⟩

end IntervalExchange

end Dynamics

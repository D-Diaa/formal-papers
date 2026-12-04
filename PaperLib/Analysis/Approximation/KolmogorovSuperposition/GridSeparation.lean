module

public import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Defs

import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Shifted Rational Grids and Kahane's Baire-Category Inner Separation Theorem

This module constructs the shifted rational grid cubes on the `d`-dimensional unit cube
`Fin d → I` (`I := unitInterval = Set.Icc (0 : ℝ) 1`), proves Kolmogorov's `(d + 1)`-fold
pigeonhole multiplicity covering theorem, and establishes Kahane's Baire-category existence
theorem for universal monotone continuous inner coordinate functions separating the grid cubes
under the coordinate sums `ContinuousMap.kolmogorovInnerSum`.

## Main declarations

* `ContinuousMap.kolmogorovGridLeft`, `ContinuousMap.kolmogorovGridRight`: left and right
  endpoints of the `k`-th interval in the `q`-th shifted rational grid of mesh parameter `m`.
* `ContinuousMap.kolmogorovGridCube`: the `k`-indexed `d`-dimensional closed grid cube in
  `Fin d → I` for shift `q : Fin (2 * d + 1)`.
* `ContinuousMap.kolmogorovGridLeft_le_right`, `ContinuousMap.kolmogorovGridRight_lt_succ_left`:
  nonemptiness and strict separation of consecutive intervals in each shifted grid.
* `ContinuousMap.isCompact_kolmogorovGridCube`, `ContinuousMap.kolmogorovGridCube_dist_le`,
  `ContinuousMap.pairwise_disjoint_kolmogorovGridCube`: compactness, diameter bound `≤ 1 / m`,
  and pairwise disjointness of grid cubes for a fixed shift `q`.
* `ContinuousMap.exists_finset_kolmogorovGridCube_cover`: every point `x : Fin d → I` lies in
  a grid cube for at least `d + 1` shifts `q : Fin (2 * d + 1)`.
* `ContinuousMap.exists_monotone_separating_kolmogorovInnerSum`: existence of universal
  monotone continuous inner functions `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)` separating grid
  cubes at arbitrarily fine scales `m ≥ m₀ + 1` via the Baire category theorem.
* `ContinuousMap.exists_separating_box_cover_kolmogorovInnerSum`: existence of universal
  monotone continuous inner functions together with separating compact box covers of mesh `< δ`
  and multiplicity at least `d + 1` for every `δ > 0`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology unitInterval

namespace ContinuousMap

/-! ### Section 1: Shifted Rational Grids and Cube Geometry -/

/-- Left endpoint of the `k`-th interval in the `q`-th shifted rational grid of mesh parameter
`m` in dimension `d`. -/
def kolmogorovGridLeft (d m : ℕ) (q : Fin (2 * d + 1)) (k : Fin (m + 2)) : ℝ :=
  ((((2 * d + 1) * k.1 + q.1 : ℕ) : ℝ) - (2 * d + 1 : ℝ)) / (((2 * d + 1) * m : ℕ) : ℝ)

/-- Right endpoint of the `k`-th interval in the `q`-th shifted rational grid of mesh parameter
`m` in dimension `d`. -/
def kolmogorovGridRight (d m : ℕ) (q : Fin (2 * d + 1)) (k : Fin (m + 2)) : ℝ :=
  ((((2 * d + 1) * k.1 + q.1 : ℕ) : ℝ) - 1) / (((2 * d + 1) * m : ℕ) : ℝ)

/-- The `k`-indexed `d`-dimensional closed grid cube in `Fin d → I` for shift
`q : Fin (2 * d + 1)` and mesh parameter `m`. -/
def kolmogorovGridCube (d m : ℕ) (q : Fin (2 * d + 1)) (k : Fin d → Fin (m + 2)) :
    Set (Fin d → I) :=
  {x : Fin d → I | ∀ p : Fin d,
    (x p : ℝ) ∈ Set.Icc (kolmogorovGridLeft d m q (k p)) (kolmogorovGridRight d m q (k p))}

theorem kolmogorovGridLeft_def (d m : ℕ) (q : Fin (2 * d + 1)) (k : Fin (m + 2)) :
    kolmogorovGridLeft d m q k =
      ((((2 * d + 1) * k.1 + q.1 : ℕ) : ℝ) - (2 * d + 1 : ℝ)) /
        (((2 * d + 1) * m : ℕ) : ℝ) := by
  rfl

theorem kolmogorovGridRight_def (d m : ℕ) (q : Fin (2 * d + 1)) (k : Fin (m + 2)) :
    kolmogorovGridRight d m q k =
      ((((2 * d + 1) * k.1 + q.1 : ℕ) : ℝ) - 1) / (((2 * d + 1) * m : ℕ) : ℝ) := by
  rfl

theorem kolmogorovGridCube_def (d m : ℕ) (q : Fin (2 * d + 1)) (k : Fin d → Fin (m + 2)) :
    kolmogorovGridCube d m q k =
      {x : Fin d → I | ∀ p : Fin d, (x p : ℝ) ∈
        Set.Icc (kolmogorovGridLeft d m q (k p)) (kolmogorovGridRight d m q (k p))} := by
  rfl

@[simp, grind =]
theorem mem_kolmogorovGridCube {d m : ℕ} {q : Fin (2 * d + 1)} {k : Fin d → Fin (m + 2)}
    {x : Fin d → I} :
    x ∈ kolmogorovGridCube d m q k ↔
      ∀ p : Fin d, (x p : ℝ) ∈
        Set.Icc (kolmogorovGridLeft d m q (k p)) (kolmogorovGridRight d m q (k p)) :=
  Iff.rfl

private lemma gridDenom_pos (d : ℕ) {m : ℕ} (hm : 0 < m) :
    (0 : ℝ) < (((2 * d + 1) * m : ℕ) : ℝ) := by
  exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hm

/-- Each shifted grid interval has left endpoint at most its right endpoint when `0 < m`. -/
theorem kolmogorovGridLeft_le_right {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1))
    (k : Fin (m + 2)) :
    kolmogorovGridLeft d m q k ≤ kolmogorovGridRight d m q k := by
  rw [kolmogorovGridLeft_def, kolmogorovGridRight_def]
  refine div_le_div_of_nonneg_right ?_ (gridDenom_pos d hm).le
  linarith [Nat.cast_nonneg (α := ℝ) d]

/-- Consecutive intervals in the same shifted grid are strictly separated when `0 < m`. -/
theorem kolmogorovGridRight_lt_succ_left {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1))
    (i : Fin (m + 1)) :
    kolmogorovGridRight d m q i.castSucc < kolmogorovGridLeft d m q i.succ := by
  rw [kolmogorovGridRight_def, kolmogorovGridLeft_def]
  refine div_lt_div_of_pos_right ?_ (gridDenom_pos d hm)
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  ring_nf
  linarith

private lemma kolmogorovGridLeft_mono {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1)) :
    Monotone (kolmogorovGridLeft d m q) := by
  intro k₁ k₂ hk
  rw [kolmogorovGridLeft_def, kolmogorovGridLeft_def]
  refine div_le_div_of_nonneg_right ?_ (gridDenom_pos d hm).le
  have hk' : k₁.1 ≤ k₂.1 := Fin.le_def.mp hk
  gcongr

private lemma kolmogorovGridRight_mono {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1)) :
    Monotone (kolmogorovGridRight d m q) := by
  intro k₁ k₂ hk
  rw [kolmogorovGridRight_def, kolmogorovGridRight_def]
  refine div_le_div_of_nonneg_right ?_ (gridDenom_pos d hm).le
  have hk' : k₁.1 ≤ k₂.1 := Fin.le_def.mp hk
  gcongr

/-- Every shifted rational grid cube is compact in `Fin d → I`. -/
theorem isCompact_kolmogorovGridCube (d m : ℕ) (q : Fin (2 * d + 1))
    (k : Fin d → Fin (m + 2)) :
    IsCompact (kolmogorovGridCube d m q k) := by
  refine IsClosed.isCompact ?_
  have hEq :
      kolmogorovGridCube d m q k =
        ⋂ p : Fin d, (fun x : Fin d → I ↦ (x p : ℝ)) ⁻¹'
          Set.Icc (kolmogorovGridLeft d m q (k p)) (kolmogorovGridRight d m q (k p)) := by
    ext x
    simp [mem_kolmogorovGridCube]
  rw [hEq]
  exact isClosed_iInter fun p ↦
    isClosed_Icc.preimage (continuous_subtype_val.comp (continuous_apply p))

/-- Any two points in the same shifted grid cube have distance at most `1 / m`. -/
theorem kolmogorovGridCube_dist_le {d m : ℕ} (hm : 0 < m) {q : Fin (2 * d + 1)}
    {k : Fin d → Fin (m + 2)} {x y : Fin d → I}
    (hx : x ∈ kolmogorovGridCube d m q k) (hy : y ∈ kolmogorovGridCube d m q k) :
    dist x y ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [dist_pi_le_iff (by positivity)]
  intro p
  have hxp := mem_kolmogorovGridCube.mp hx p
  have hyp := mem_kolmogorovGridCube.mp hy p
  have hsub : kolmogorovGridRight d m q (k p) - kolmogorovGridLeft d m q (k p) ≤ 1 / (m : ℝ) := by
    have hQ_pos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
    rw [kolmogorovGridRight_def, kolmogorovGridLeft_def, ← sub_div,
      show ((((2 * d + 1) * (k p).1 + q.1 : ℕ) : ℝ) - 1) -
          ((((2 * d + 1) * (k p).1 + q.1 : ℕ) : ℝ) - (2 * d + 1 : ℝ)) = 2 * (d : ℝ) by ring,
      Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      div_le_div_iff₀ (by positivity) hm_pos]
    nlinarith
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
  constructor <;> linarith [hxp.1, hxp.2, hyp.1, hyp.2]

/-- Distinct `k`-tuples yield disjoint grid cubes for a fixed shift `q` when `0 < m`. -/
theorem pairwise_disjoint_kolmogorovGridCube {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1)) :
    Pairwise (Disjoint on kolmogorovGridCube d m q) := by
  intro k₁ k₂ hne
  dsimp only [onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hcoord : ∃ p : Fin d, k₁ p ≠ k₂ p := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨p, hp⟩ := hcoord
  have h1 := mem_kolmogorovGridCube.mp hx₁ p
  have h2 := mem_kolmogorovGridCube.mp hx₂ p
  have hlt : ∀ {a b : Fin (m + 2)}, a < b →
      kolmogorovGridRight d m q a < kolmogorovGridLeft d m q b := by
    intro a b hab
    let i : Fin (m + 1) := ⟨a.1, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
    have hi_eq : i.castSucc = a := Fin.ext rfl
    have hstep := kolmogorovGridRight_lt_succ_left hm q i
    rw [hi_eq] at hstep
    exact hstep.trans_le (kolmogorovGridLeft_mono hm q hab)
  rcases lt_or_gt_of_ne hp with hab | hba
  · linarith [h1.2, h2.1, hlt hab]
  · linarith [h1.1, h2.2, hlt hba]

/-! ### Section 2: Pigeonhole Covering Multiplicity -/

private lemma exists_grid_interval_of_ne {d m : ℕ} (hm : 0 < m) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ qBad : Fin (2 * d + 1), ∀ q : Fin (2 * d + 1), q ≠ qBad →
      ∃ k : Fin (m + 2),
        t ∈ Set.Icc (kolmogorovGridLeft d m q k) (kolmogorovGridRight d m q k) := by
  let Q : ℕ := 2 * d + 1
  have hQ_pos : 0 < Q := Nat.succ_pos _
  let u : ℝ := ((Q * m : ℕ) : ℝ) * t
  have hu_le : u ≤ ((Q * m : ℕ) : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) ht1
  let n : ℕ := Nat.floor u
  have hn_le : (n : ℝ) ≤ u := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ht0)
  have hu_lt : u < (n : ℝ) + 1 := Nat.lt_floor_add_one u
  have hn_le_nat : n ≤ Q * m := by rw [← @Nat.cast_le ℝ]; exact hn_le.trans hu_le
  let j₀ : ℕ := (n + 1) / Q
  let r₀ : ℕ := (n + 1) % Q
  have hdiv : n + 1 = Q * j₀ + r₀ := (Nat.div_add_mod (n + 1) Q).symm
  have hr₀_lt : r₀ < Q := Nat.mod_lt _ hQ_pos
  refine ⟨⟨r₀, hr₀_lt⟩, fun q hq ↦ ?_⟩
  have hne_val : q.1 ≠ r₀ := fun h ↦ hq (Fin.ext h)
  have hdenom_pos : (0 : ℝ) < ((Q * m : ℕ) : ℝ) := gridDenom_pos d hm
  have hinterval : ∀ k : Fin (m + 2), Q * k.1 + q.1 ≤ n + Q → n + 2 ≤ Q * k.1 + q.1 →
      t ∈ Set.Icc (kolmogorovGridLeft d m q k) (kolmogorovGridRight d m q k) := by
    intro k hkL hkR
    have hQ_eq : ((Q : ℕ) : ℝ) = (2 * d + 1 : ℝ) := by push_cast [Q]; rfl
    have hu_eq : t * (((2 * d + 1) * m : ℕ) : ℝ) = u := by dsimp [u, Q]; ring
    have hkL_r : ((Q * k.1 + q.1 : ℕ) : ℝ) ≤ (n : ℝ) + (Q : ℝ) := by exact_mod_cast hkL
    have hkR_r : (n : ℝ) + 2 ≤ ((Q * k.1 + q.1 : ℕ) : ℝ) := by exact_mod_cast hkR
    dsimp only [Q] at hkL_r hkR_r
    rw [hQ_eq] at hkL_r
    exact ⟨by rw [kolmogorovGridLeft_def, div_le_iff₀ hdenom_pos, hu_eq]; linarith,
      by rw [kolmogorovGridRight_def, le_div_iff₀ hdenom_pos, hu_eq]; linarith⟩
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · have hj₀_le : j₀ ≤ m := Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left hQ_pos).mp
      (by nlinarith [show r₀ ≥ 1 by omega]))
    let k : Fin (m + 2) := ⟨j₀ + 1, by omega⟩
    have hmul : Q * k.1 = Q * j₀ + Q := by change Q * (j₀ + 1) = Q * j₀ + Q; ring
    exact ⟨k, hinterval k (by omega) (by omega)⟩
  · have hj₀_le : j₀ ≤ m + 1 := Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left hQ_pos).mp
      (by nlinarith))
    let k : Fin (m + 2) := ⟨j₀, by omega⟩
    have hmul : Q * k.1 = Q * j₀ := rfl
    have hq_lt : q.1 < Q := q.isLt
    exact ⟨k, hinterval k (by omega) (by omega)⟩

/-- **Kolmogorov's `(d + 1)`-fold pigeonhole covering theorem**: for any `0 < m` and any point
`x : Fin d → I`, there is a subset `A : Finset (Fin (2 * d + 1))` of cardinality at least `d + 1`
such that `x` lies in a `q`-shifted grid cube for every `q ∈ A`. -/
theorem exists_finset_kolmogorovGridCube_cover {d m : ℕ} (hm : 0 < m) (x : Fin d → I) :
    ∃ A : Finset (Fin (2 * d + 1)),
      d + 1 ≤ A.card ∧
      ∀ q ∈ A, ∃ k : Fin d → Fin (m + 2), x ∈ kolmogorovGridCube d m q k := by
  classical
  choose qBad hqBad using fun p : Fin d ↦ exists_grid_interval_of_ne hm (x p).2.1 (x p).2.2
  let bad : Finset (Fin (2 * d + 1)) := Finset.univ.image qBad
  let A : Finset (Fin (2 * d + 1)) := Finset.univ \ bad
  refine ⟨A, ?_, fun q hq ↦ ?_⟩
  · have hbad_card : bad.card ≤ d := (Finset.card_image_le).trans (by simp)
    have hA_card : A.card = (2 * d + 1) - bad.card := by simp [A, Finset.card_sdiff]
    omega
  · have hq_not_bad : ∀ p : Fin d, q ≠ qBad p := fun p heq ↦
      (Finset.mem_sdiff.mp hq).2 (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, heq.symm⟩)
    choose k hk using fun p ↦ hqBad p q (hq_not_bad p)
    exact ⟨k, mem_kolmogorovGridCube.mpr hk⟩

/-! ### Section 3: Baire-Category Existence of Separating Inner Functions -/

private def monotoneInnerSet (d : ℕ) : Set (Fin (2 * d + 1) → Fin d → C(I, ℝ)) :=
  {φ | ∀ q p, Monotone (φ q p)}

private lemma isClosed_monotoneInnerSet (d : ℕ) : IsClosed (monotoneInnerSet d) := by
  have hEq : monotoneInnerSet d =
      ⋂ (q : Fin (2 * d + 1)) (p : Fin d) (a : I) (b : I) (_ : a ≤ b),
        {φ : Fin (2 * d + 1) → Fin d → C(I, ℝ) | φ q p a ≤ φ q p b} := by
    ext φ; simp only [monotoneInnerSet, Set.mem_ofPred_eq, Set.mem_iInter]; rfl
  rw [hEq]
  refine isClosed_iInter fun q ↦ isClosed_iInter fun p ↦ isClosed_iInter fun a ↦
    isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦ ?_
  have heval : ∀ t : I, Continuous (fun φ : Fin (2 * d + 1) → Fin d → C(I, ℝ) ↦ φ q p t) :=
    fun t ↦ (continuous_iff_continuousAt.mpr fun _ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun _ hg ↦ (ContinuousMap.dist_apply_le_dist t).trans_lt hg⟩).comp
      ((continuous_apply p).comp (continuous_apply q))
  exact isClosed_le (heval a) (heval b)

private def separatingAtScale (d m : ℕ) : Set (monotoneInnerSet d) :=
  {φ | ∀ q : Fin (2 * d + 1),
    Pairwise (Disjoint on fun k : Fin d → Fin (m + 2) ↦
      (kolmogorovInnerSum φ.1 q) '' kolmogorovGridCube d m q k)}

private lemma isOpen_separatingAtScale (d m : ℕ) : IsOpen (separatingAtScale d m) := by
  have hEq : separatingAtScale d m =
      ⋂ (q : Fin (2 * d + 1)) (k₁ : Fin d → Fin (m + 2))
        (k₂ : Fin d → Fin (m + 2)) (_ : k₁ ≠ k₂),
        {φ : monotoneInnerSet d |
          Disjoint ((kolmogorovInnerSum φ.1 q) '' kolmogorovGridCube d m q k₁)
            ((kolmogorovInnerSum φ.1 q) '' kolmogorovGridCube d m q k₂)} := by
    ext φ; simp [separatingAtScale, Pairwise]
  rw [hEq]
  refine isOpen_iInter_of_finite fun q ↦ isOpen_iInter_of_finite fun k₁ ↦
    isOpen_iInter_of_finite fun k₂ ↦ isOpen_iInter_of_finite fun _ ↦ ?_
  rw [Metric.isOpen_iff]
  intro φ hφ
  by_cases hne :
      (kolmogorovGridCube d m q k₁).Nonempty ∧ (kolmogorovGridCube d m q k₂).Nonempty
  · rcases hne with ⟨hne₁, hne₂⟩
    let f : (Fin d → I) × (Fin d → I) → ℝ := fun z ↦
      |kolmogorovInnerSum φ.1 q z.1 - kolmogorovInnerSum φ.1 q z.2|
    have hf_cont : Continuous f :=
      (((kolmogorovInnerSum φ.1 q).continuous.comp continuous_fst).sub
        ((kolmogorovInnerSum φ.1 q).continuous.comp continuous_snd)).abs
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      ((isCompact_kolmogorovGridCube d m q k₁).prod
        (isCompact_kolmogorovGridCube d m q k₂)).exists_isMinOn
        (hne₁.prod hne₂) hf_cont.continuousOn
    let δ : ℝ := f z₀
    have hδ_pos : 0 < δ := abs_pos.mpr <| sub_ne_zero.mpr fun heq ↦
      Set.disjoint_left.mp hφ ⟨z₀.1, hz₀_mem.1, rfl⟩ ⟨z₀.2, hz₀_mem.2, heq.symm⟩
    let r : ℝ := δ / (2 * ((d : ℝ) + 1))
    refine ⟨r, div_pos hδ_pos (by positivity), fun ψ hψ ↦ ?_⟩
    rw [Metric.mem_ball] at hψ
    have hsum_err : ∀ x : Fin d → I,
        |kolmogorovInnerSum ψ.1 q x - kolmogorovInnerSum φ.1 q x| ≤ (d : ℝ) * r := by
      intro x
      simp only [kolmogorovInnerSum_apply, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p : Fin d, |ψ.1 q p (x p) - φ.1 q p (x p)|
          ≤ ∑ _p : Fin d, r := Finset.sum_le_sum fun p _ ↦ by
            have h1 : dist (ψ.1 q p (x p)) (φ.1 q p (x p)) ≤ dist (ψ.1 q p) (φ.1 q p) :=
              ContinuousMap.dist_apply_le_dist (x p)
            have h2 := (dist_le_pi_dist (ψ.1 q) (φ.1 q) p).trans (dist_le_pi_dist ψ.1 φ.1 q)
            rw [Real.dist_eq] at h1
            exact (h1.trans h2).trans hψ.le
        _ = (d : ℝ) * r := by simp
    rw [Set.mem_ofPred_eq, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hy_eq⟩
    have hmin : δ ≤ f (x, y) := hz₀_min ⟨hx, hy⟩
    have h2dr : 2 * (d : ℝ) * r < δ := by
      dsimp [r]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) d, hδ_pos]
    have htri : f (x, y) ≤ |kolmogorovInnerSum ψ.1 q x - kolmogorovInnerSum φ.1 q x| +
        |kolmogorovInnerSum ψ.1 q y - kolmogorovInnerSum φ.1 q y| := by
      dsimp only [f]
      have heq : kolmogorovInnerSum φ.1 q x - kolmogorovInnerSum φ.1 q y =
          (kolmogorovInnerSum ψ.1 q y - kolmogorovInnerSum φ.1 q y) -
            (kolmogorovInnerSum ψ.1 q x - kolmogorovInnerSum φ.1 q x) := by linarith
      rw [heq]
      linarith [abs_sub (kolmogorovInnerSum ψ.1 q y - kolmogorovInnerSum φ.1 q y)
        (kolmogorovInnerSum ψ.1 q x - kolmogorovInnerSum φ.1 q x)]
    linarith [hsum_err x, hsum_err y]
  · refine ⟨1, zero_lt_one, fun ψ _ ↦ ?_⟩
    rw [not_and_or, Set.not_nonempty_iff_eq_empty, Set.not_nonempty_iff_eq_empty] at hne
    rw [Set.mem_ofPred_eq]
    rcases hne with h1 | h2
    · simp [h1]
    · simp [h2]

private lemma exists_add_injective_of_injective {α : Type*} [Finite α] {K : ℕ}
    {l u : Fin K → ℝ} (hlu : ∀ k, l k < u k) {S : α → ℝ} (hS : Function.Injective S) :
    ∃ c : Fin K → ℝ, (∀ k, l k < c k ∧ c k < u k) ∧
      Function.Injective (fun p : Fin K × α ↦ c p.1 + S p.2) := by
  have hprefix : ∀ n ≤ K, ∃ f : Fin K → ℝ,
      (∀ k : Fin K, k.1 < n → l k < f k ∧ f k < u k) ∧
      ∀ k₁ k₂ : Fin K, k₁.1 < n → k₂.1 < n → k₁ ≠ k₂ →
        ∀ a₁ a₂ : α, f k₁ + S a₁ ≠ f k₂ + S a₂ := by
    intro n
    induction n with
    | zero => exact fun _ ↦ ⟨fun _ ↦ 0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
        fun _ _ hk₁ ↦ absurd hk₁ (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨f, hf_b, hf_inj⟩ := ih (Nat.le_of_succ_le hn)
      let kn : Fin K := ⟨n, hn⟩
      let bad : Set ℝ := Set.range fun p : Fin n × α × α ↦
        f ⟨p.1.1, lt_trans p.1.2 hn⟩ + S p.2.2 - S p.2.1
      have hbad_fin : bad.Finite := Set.finite_range _
      obtain ⟨v, hv_Ioo, hv_not_bad⟩ :=
        ((Set.Ioo_infinite (hlu kn)).sdiff hbad_fin).nonempty
      have havoid : ∀ k' : Fin K, k'.1 < n → ∀ a b : α, v + S a ≠ f k' + S b := by
        intro k' hk' a b heq
        apply hv_not_bad
        refine ⟨(⟨k'.1, hk'⟩, a, b), ?_⟩
        have hfin : (⟨k'.1, lt_trans hk' hn⟩ : Fin K) = k' := Fin.ext rfl
        dsimp only; rw [hfin]; linarith
      refine ⟨Function.update f kn v, fun k hk ↦ ?_, fun k₁ k₂ hk₁ hk₂ hne a₁ a₂ ↦ ?_⟩
      · by_cases heq : k = kn
        · subst heq; simpa using hv_Ioo
        · rw [Function.update_of_ne heq]
          exact hf_b k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) fun h ↦ heq (Fin.ext h))
      · by_cases h1 : k₁ = kn
        · have h2 : k₂ ≠ kn := by rintro rfl; exact hne h1
          have hk₂_lt : k₂.1 < n :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk₂) fun h ↦ h2 (Fin.ext h)
          rw [h1, Function.update_self, Function.update_of_ne h2]
          exact havoid k₂ hk₂_lt a₁ a₂
        · have hk₁_lt : k₁.1 < n :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk₁) fun h ↦ h1 (Fin.ext h)
          by_cases h2 : k₂ = kn
          · rw [h2, Function.update_self, Function.update_of_ne h1]
            exact (havoid k₁ hk₁_lt a₂ a₁).symm
          · have hk₂_lt : k₂.1 < n :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk₂) fun h ↦ h2 (Fin.ext h)
            rw [Function.update_of_ne h1, Function.update_of_ne h2]
            exact hf_inj k₁ k₂ hk₁_lt hk₂_lt hne a₁ a₂
  obtain ⟨c, hc_b, hc_inj⟩ := hprefix K le_rfl
  refine ⟨c, fun k ↦ hc_b k k.isLt, fun p₁ p₂ hp ↦ ?_⟩
  rcases eq_or_ne p₁.1 p₂.1 with h1 | h1
  · dsimp only at hp; rw [h1] at hp
    exact Prod.ext h1 (hS (add_left_cancel hp))
  · exact False.elim (hc_inj p₁.1 p₂.1 p₁.1.isLt p₂.1.isLt h1 p₁.2 p₂.2 hp)

private lemma exists_pi_sum_injective (d K : ℕ)
    (l u : Fin d → Fin K → ℝ) (hlu : ∀ p k, l p k < u p k) :
    ∃ c : Fin d → Fin K → ℝ,
      (∀ p k, l p k < c p k ∧ c p k < u p k) ∧
      Function.Injective (fun idx : Fin d → Fin K ↦ ∑ p : Fin d, c p (idx p)) := by
  induction d with
  | zero =>
    exact ⟨fun p ↦ Fin.elim0 p, fun p ↦ Fin.elim0 p, fun _ _ _ ↦ funext fun p ↦ Fin.elim0 p⟩
  | succ d ih =>
    obtain ⟨cTail, hcTail_b, hcTail_inj⟩ :=
      ih (fun p ↦ l p.succ) (fun p ↦ u p.succ) (fun p k ↦ hlu p.succ k)
    obtain ⟨cHead, hcHead_b, hcHead_inj⟩ :=
      exists_add_injective_of_injective (hlu 0) hcTail_inj
    refine ⟨Fin.cons cHead cTail, fun p k ↦ Fin.cases (hcHead_b k) (fun p' ↦ hcTail_b p' k) p,
      fun idx₁ idx₂ hsum ↦ ?_⟩
    have hsum' : cHead (idx₁ 0) + ∑ p : Fin d, cTail p (idx₁ p.succ) =
        cHead (idx₂ 0) + ∑ p : Fin d, cTail p (idx₂ p.succ) := by
      simpa [Fin.sum_univ_succ] using hsum
    have hp := @hcHead_inj (idx₁ 0, fun p ↦ idx₁ p.succ) (idx₂ 0, fun p ↦ idx₂ p.succ) hsum'
    funext p
    exact Fin.cases (congrArg Prod.fst hp) (fun p' ↦ congrFun (congrArg Prod.snd hp) p') p

private def unitRamp (a b t : ℝ) : ℝ := max 0 (min 1 ((t - a) / (b - a)))

private lemma monotone_unitRamp {a b : ℝ} (hab : a < b) : Monotone (unitRamp a b) := by
  intro _ _ hst; have hden : 0 < b - a := sub_pos.mpr hab; unfold unitRamp; gcongr

private lemma unitRamp_eq_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : unitRamp a b t = 0 := by
  have hle : (t - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le
  simp [unitRamp, min_eq_right (hle.trans zero_le_one), hle]

private lemma unitRamp_eq_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : unitRamp a b t = 1 := by
  have hge : 1 ≤ (t - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  simp [unitRamp, min_eq_left hge]

private lemma kolmogorovGridLeft_mem_Icc {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1))
    (k : Fin (m + 2)) : kolmogorovGridLeft d m q k ∈ Set.Icc (-1 : ℝ) 3 := by
  have hden := gridDenom_pos d hm
  have hq_nn : (0 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_nonneg _
  have hq_le : (q.1 : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp q.isLt
  have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
  have hk_le : (k.1 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hQ : (0 : ℝ) ≤ 2 * (d : ℝ) + 1 := by positivity
  rw [Set.mem_Icc, kolmogorovGridLeft_def, le_div_iff₀ hden, div_le_iff₀ hden]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  constructor <;> nlinarith

private lemma kolmogorovGridLeft_zero_le_zero {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1)) :
    kolmogorovGridLeft d m q 0 ≤ 0 := by
  rw [kolmogorovGridLeft_def]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (gridDenom_pos d hm).le
  have hq : (q.1 : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp q.isLt
  simp only [Fin.val_zero, mul_zero, zero_add]
  linarith

private lemma kolmogorovGridLeft_last_ge_one {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1)) :
    1 ≤ kolmogorovGridLeft d m q (Fin.last (m + 1)) := by
  rw [kolmogorovGridLeft_def, one_le_div (gridDenom_pos d hm)]
  have hq : (0 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_nonneg _
  simp only [Fin.val_last, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linarith

private lemma kolmogorovGridLeft_succ_sub {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1))
    (i : Fin (m + 1)) :
    kolmogorovGridLeft d m q i.succ - kolmogorovGridLeft d m q i.castSucc = 1 / (m : ℝ) := by
  rw [kolmogorovGridLeft_def, kolmogorovGridLeft_def, ← sub_div]
  have hQ_ne : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  field_simp [hQ_ne, hm_ne]
  ring

private lemma exists_mem_Icc_step {m : ℕ} (a : Fin (m + 2) → ℝ) {t : ℝ}
    (ht0 : a 0 ≤ t) (ht1 : t ≤ a (Fin.last (m + 1))) :
    ∃ i : Fin (m + 1), t ∈ Set.Icc (a i.castSucc) (a i.succ) := by
  have haux : ∀ n (hn : n ≤ m), t ≤ a ⟨n + 1, by omega⟩ →
      ∃ i : Fin (m + 1), i.1 ≤ n ∧ t ∈ Set.Icc (a i.castSucc) (a i.succ) := by
    intro n
    induction n with
    | zero =>
      exact fun _ hle ↦ ⟨⟨0, Nat.succ_pos _⟩, le_rfl, by simpa using ht0, by simpa using hle⟩
    | succ n ih =>
      intro hn hle
      by_cases hmid : t ≤ a ⟨n + 1, by omega⟩
      · obtain ⟨i, hi_le, hi_mem⟩ := ih (Nat.le_of_succ_le hn) hmid
        exact ⟨i, Nat.le_succ_of_le hi_le, hi_mem⟩
      · push Not at hmid
        exact ⟨⟨n + 1, by omega⟩, le_rfl, by simpa using hmid.le, by simpa using hle⟩
  obtain ⟨i, _, hi⟩ := haux m le_rfl (by simpa [Fin.last] using ht1)
  exact ⟨i, hi⟩

private lemma fin_telesc_sum {m : ℕ} (a : Fin (m + 2) → ℝ) (k : Fin (m + 2)) :
    a 0 + ∑ i : Fin (m + 1), (if i.1 < k.1 then a i.succ - a i.castSucc else 0) = a k := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hsplit : ∀ i : Fin (m + 1),
        (if i.1 < j.succ.1 then a i.succ - a i.castSucc else 0) =
        (if i.1 < j.castSucc.1 then a i.succ - a i.castSucc else 0) +
        (if i = j then a i.succ - a i.castSucc else 0) := by
      intro i
      by_cases hlt : i.1 < j.1
      · have hne : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
        simp [hlt, hne, Nat.lt_succ_of_lt hlt]
      · by_cases heq : i = j
        · subst heq; simp
        · have hnot : ¬ i.1 < j.1 + 1 := fun h ↦
            hlt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) fun h' ↦ heq (Fin.ext h'))
          simp [hlt, heq, hnot]
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith

private lemma dense_iUnion_separatingAtScale (d m₀ : ℕ) :
    Dense (⋃ (m : ℕ) (_ : m₀ + 1 ≤ m), separatingAtScale d m) := by
  rw [Metric.dense_iff]
  intro φ ε hε
  let ext : Fin (2 * d + 1) → Fin d → ℝ → ℝ :=
    fun q p t ↦ φ.1 q p (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hext_cont : ∀ q p, Continuous (ext q p) :=
    fun q p ↦ (φ.1 q p).continuous.comp continuous_projIcc
  have hext_mono : ∀ q p, Monotone (ext q p) :=
    fun q p ↦ (φ.2 q p).comp (monotone_projIcc zero_le_one)
  have huc : ∀ (qp : Fin (2 * d + 1) × Fin d),
      ∃ ρ > 0, ∀ s ∈ Set.Icc (-1 : ℝ) 3, ∀ t ∈ Set.Icc (-1 : ℝ) 3,
        |s - t| < ρ → |ext qp.1 qp.2 s - ext qp.1 qp.2 t| < ε / 2 := by
    intro qp
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hext_cont qp.1 qp.2).continuousOn)
      (ε / 2) (half_pos hε)
    exact ⟨ρ, hρ_pos, fun s hs t ht hst ↦ by
      simpa [Real.dist_eq] using hρ s hs t ht (by simpa [Real.dist_eq] using hst)⟩
  choose ρ hρ_pos hρ using huc
  let ρ₀ : ℝ :=
    if hd : 0 < d then Finset.univ.inf' ⟨(0, ⟨0, hd⟩), Finset.mem_univ _⟩ ρ else 1
  have hρ₀_pos : 0 < ρ₀ := by
    by_cases hd : 0 < d
    · simp only [ρ₀, hd, ↓reduceDIte]
      exact (Finset.lt_inf'_iff _).mpr fun qp _ ↦ hρ_pos qp
    · simp [ρ₀, hd]
  have hρ₀_le : ∀ q p, ρ₀ ≤ ρ (q, p) := fun q p ↦ by
    have hd : 0 < d := Fin.pos p
    simp only [ρ₀, hd, ↓reduceDIte]
    exact Finset.inf'_le ρ (Finset.mem_univ (q, p))
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hρ₀_pos
  let m : ℕ := max (m₀ + 1) (N + 1)
  have hm_ge : m₀ + 1 ≤ m := le_max_left _ _
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.succ_pos m₀) hm_ge
  have hm_inv_lt : 1 / (m : ℝ) < ρ₀ :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast le_max_right (m₀ + 1) (N + 1))).trans_lt hN
  let y : Fin (2 * d + 1) → Fin d → Fin (m + 2) → ℝ :=
    fun q p k ↦ ext q p (kolmogorovGridLeft d m q k)
  let l : Fin (2 * d + 1) → Fin d → Fin (m + 2) → ℝ :=
    fun q p k ↦ y q p k + (k.1 : ℝ) / ((m + 2 : ℕ) : ℝ) * (ε / 2)
  let u : Fin (2 * d + 1) → Fin d → Fin (m + 2) → ℝ :=
    fun q p k ↦ y q p k + ((k.1 + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * (ε / 2)
  have hlu : ∀ q p k, l q p k < u q p k := fun q p k ↦ by
    dsimp [l, u]
    have hlt : (k.1 : ℝ) / ((m + 2 : ℕ) : ℝ) < ((k.1 + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (by simp) (by positivity)
    nlinarith [half_pos hε]
  choose c hc_bounds hc_inj using fun q ↦
    exists_pi_sum_injective d (m + 2) (l q) (u q) (hlu q)
  have hc_mono : ∀ q p (i : Fin (m + 1)), c q p i.castSucc ≤ c q p i.succ := fun q p i ↦ by
    have hy : y q p i.castSucc ≤ y q p i.succ :=
      hext_mono q p (kolmogorovGridLeft_mono hm_pos q i.castSucc_le_succ)
    have hcoeff : u q p i.castSucc ≤ l q p i.succ := by dsimp [u, l]; linarith [hy]
    exact ((hc_bounds q p i.castSucc).2.trans_le hcoeff).le.trans (hc_bounds q p i.succ).1.le
  let g : Fin (2 * d + 1) → Fin d → ℝ → ℝ := fun q p t ↦
    c q p 0 + ∑ i : Fin (m + 1), (c q p i.succ - c q p i.castSucc) *
      unitRamp (kolmogorovGridRight d m q i.castSucc) (kolmogorovGridLeft d m q i.succ) t
  have hg_cont : ∀ q p, Continuous (g q p) := fun q p ↦ by
    have hramp : ∀ i : Fin (m + 1), Continuous
        (unitRamp (kolmogorovGridRight d m q i.castSucc) (kolmogorovGridLeft d m q i.succ)) :=
      fun _ ↦ by unfold unitRamp; fun_prop
    fun_prop
  have hg_mono : ∀ q p, Monotone (g q p) := fun q p _ _ hst ↦
    add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (monotone_unitRamp (kolmogorovGridRight_lt_succ_left hm_pos q i) hst)
      (sub_nonneg.mpr (hc_mono q p i)))
  have hg_const : ∀ q p (k : Fin (m + 2)) (t : ℝ),
      t ∈ Set.Icc (kolmogorovGridLeft d m q k) (kolmogorovGridRight d m q k) →
      g q p t = c q p k := by
    intro q p k t ht
    have hterm : ∀ i : Fin (m + 1),
        (c q p i.succ - c q p i.castSucc) *
          unitRamp (kolmogorovGridRight d m q i.castSucc)
            (kolmogorovGridLeft d m q i.succ) t =
        if i.1 < k.1 then c q p i.succ - c q p i.castSucc else 0 := by
      intro i
      have hsep := kolmogorovGridRight_lt_succ_left hm_pos q i
      split_ifs with hik
      · rw [unitRamp_eq_one hsep ((kolmogorovGridLeft_mono hm_pos q hik).trans ht.1), mul_one]
      · have hik_le : k ≤ i.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt hik)
        rw [unitRamp_eq_zero hsep (ht.2.trans (kolmogorovGridRight_mono hm_pos q hik_le)),
          mul_zero]
    simp only [g, hterm]
    exact fin_telesc_sum (c q p) k
  let ψ : monotoneInnerSet d :=
    ⟨fun q p ↦ ⟨fun t : I ↦ g q p (t : ℝ), (hg_cont q p).comp continuous_subtype_val⟩,
      fun q p _ _ hab ↦ hg_mono q p (Subtype.coe_le_coe.mpr hab)⟩
  have hψ_sep : ψ ∈ separatingAtScale d m := by
    intro q k₁ k₂ hne
    dsimp only [onFun]; rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hy_eq⟩
    have hx_sum : kolmogorovInnerSum ψ.1 q x = ∑ p : Fin d, c q p (k₁ p) := by
      rw [kolmogorovInnerSum_apply]
      exact Finset.sum_congr rfl fun p _ ↦
        hg_const q p (k₁ p) (x p : ℝ) (mem_kolmogorovGridCube.mp hx p)
    have hy_sum : kolmogorovInnerSum ψ.1 q y = ∑ p : Fin d, c q p (k₂ p) := by
      rw [kolmogorovInnerSum_apply]
      exact Finset.sum_congr rfl fun p _ ↦
        hg_const q p (k₂ p) (y p : ℝ) (mem_kolmogorovGridCube.mp hy p)
    exact hne (hc_inj q (hy_sum.symm.trans (hy_eq.trans hx_sum)).symm)
  have hdist : dist ψ φ < ε := by
    change dist ψ.1 φ.1 < ε
    rw [dist_pi_lt_iff hε]; intro q; rw [dist_pi_lt_iff hε]; intro p
    rw [ContinuousMap.dist_lt_iff_of_nonempty]; intro t
    obtain ⟨i, hi⟩ := exists_mem_Icc_step (kolmogorovGridLeft d m q)
      ((kolmogorovGridLeft_zero_le_zero hm_pos q).trans t.2.1)
      (t.2.2.trans (kolmogorovGridLeft_last_ge_one hm_pos q))
    have ht_Icc : (t : ℝ) ∈ Set.Icc (-1 : ℝ) 3 := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have hstep_len := kolmogorovGridLeft_succ_sub hm_pos q i
    have herr_L : |y q p i.castSucc - ext q p (t : ℝ)| < ε / 2 := by
      refine hρ (q, p) _ (kolmogorovGridLeft_mem_Icc hm_pos q _) _ ht_Icc ?_
      have hsub : |kolmogorovGridLeft d m q i.castSucc - (t : ℝ)| ≤ 1 / (m : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi.1)]; linarith [hi.2, hstep_len]
      exact hsub.trans_lt (hm_inv_lt.trans_le (hρ₀_le q p))
    have herr_R : |y q p i.succ - ext q p (t : ℝ)| < ε / 2 := by
      refine hρ (q, p) _ (kolmogorovGridLeft_mem_Icc hm_pos q _) _ ht_Icc ?_
      have hsub : |kolmogorovGridLeft d m q i.succ - (t : ℝ)| ≤ 1 / (m : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hi.2)]; linarith [hi.1, hstep_len]
      exact hsub.trans_lt (hm_inv_lt.trans_le (hρ₀_le q p))
    have hg_lo : c q p i.castSucc ≤ g q p (t : ℝ) := by
      rw [← hg_const q p i.castSucc _ ⟨le_rfl, kolmogorovGridLeft_le_right hm_pos q _⟩]
      exact hg_mono q p hi.1
    have hg_hi : g q p (t : ℝ) ≤ c q p i.succ := by
      rw [← hg_const q p i.succ _ ⟨le_rfl, kolmogorovGridLeft_le_right hm_pos q _⟩]
      exact hg_mono q p hi.2
    have hc_lo : y q p i.castSucc < c q p i.castSucc := by
      have h1 := (hc_bounds q p i.castSucc).1; dsimp [l] at h1
      have h0 : 0 ≤ (i.1 : ℝ) / ((m + 2 : ℕ) : ℝ) * (ε / 2) := by positivity
      linarith
    have hc_hi : c q p i.succ < y q p i.succ + ε / 2 := by
      have h2 := (hc_bounds q p i.succ).2; dsimp [u] at h2
      have hle1 : ((i.1 + 1 + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast i.succ.isLt
      have hmul : ((i.1 + 1 + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * (ε / 2) ≤ ε / 2 := by
        nlinarith [half_pos hε]
      linarith
    have hext_val : ext q p (t : ℝ) = φ.1 q p t := by simp [ext, Set.projIcc_val zero_le_one]
    rw [Real.dist_eq, show ψ.1 q p t = g q p (t : ℝ) from rfl, ← hext_val, abs_lt]
    rw [abs_lt] at herr_L herr_R
    constructor <;> linarith
  exact ⟨ψ, by simpa [Metric.mem_ball, dist_comm] using hdist,
    Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm_ge, hψ_sep⟩⟩⟩

/-- **Kahane's Baire-category separation theorem**: for every dimension `d : ℕ`, there exist
monotone continuous inner coordinate functions `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)` whose
coordinate sums `kolmogorovInnerSum φ q` separate all distinct `q`-shifted grid cubes at
infinitely many scales `m ≥ m₀ + 1`. -/
theorem exists_monotone_separating_kolmogorovInnerSum (d : ℕ) :
    ∃ φ : Fin (2 * d + 1) → Fin d → C(I, ℝ),
      (∀ q p, Monotone (φ q p)) ∧
      ∀ m₀ : ℕ, ∃ m ≥ m₀ + 1, ∀ q : Fin (2 * d + 1),
        Pairwise (Disjoint on fun k : Fin d → Fin (m + 2) ↦
          (kolmogorovInnerSum φ q) '' kolmogorovGridCube d m q k) := by
  have hclosed : IsClosed (monotoneInnerSet d) := isClosed_monotoneInnerSet d
  have hcm : TopologicalSpace.IsCompletelyMetrizableSpace (monotoneInnerSet d) :=
    hclosed.isCompletelyMetrizableSpace
  have hbaire : BaireSpace (monotoneInnerSet d) :=
    BaireSpace.of_completelyPseudoMetrizable
  have hne : Nonempty (monotoneInnerSet d) := ⟨⟨0, fun _ _ _ _ _ ↦ le_rfl⟩⟩
  have hopen : ∀ m₀ : ℕ, IsOpen (⋃ (m : ℕ) (_ : m₀ + 1 ≤ m), separatingAtScale d m) :=
    fun m₀ ↦ isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ isOpen_separatingAtScale d m
  have hd : ∀ m₀ : ℕ, Dense (⋃ (m : ℕ) (_ : m₀ + 1 ≤ m), separatingAtScale d m) :=
    fun m₀ ↦ dense_iUnion_separatingAtScale d m₀
  have hdense : Dense (⋂ m₀ : ℕ, ⋃ (m : ℕ) (_ : m₀ + 1 ≤ m), separatingAtScale d m) :=
    dense_iInter_of_isOpen_nat hopen hd
  obtain ⟨φ, hφ⟩ := hdense.nonempty
  refine ⟨φ.1, φ.2, fun m₀ ↦ ?_⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hφ m₀)
  obtain ⟨hm_ge, hsep⟩ := Set.mem_iUnion.mp hm
  exact ⟨m, hm_ge, hsep⟩

/-- **Separating compact box cover theorem**: for every dimension `d : ℕ`, there exist universal
monotone continuous inner functions `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)` such that for
every mesh `δ > 0`, there exist `N : ℕ` and compact boxes `B q i ⊆ Fin d → I` of diameter `< δ`
whose `kolmogorovInnerSum φ q`-images are pairwise disjoint for each `q`, and such that every
point `x : Fin d → I` is covered by `B q i` for at least `d + 1` shifts `q`. -/
theorem exists_separating_box_cover_kolmogorovInnerSum (d : ℕ) :
    ∃ φ : Fin (2 * d + 1) → Fin d → C(I, ℝ),
      (∀ q p, Monotone (φ q p)) ∧
      ∀ δ > 0, ∃ (N : ℕ) (B : Fin (2 * d + 1) → Fin N → Set (Fin d → I)),
        (∀ q i, IsCompact (B q i)) ∧
        (∀ q i, ∀ x ∈ B q i, ∀ y ∈ B q i, dist x y < δ) ∧
        (∀ q, Pairwise (Disjoint on fun i : Fin N ↦ (kolmogorovInnerSum φ q) '' B q i)) ∧
        (∀ x : Fin d → I, ∃ A : Finset (Fin (2 * d + 1)),
          d + 1 ≤ A.card ∧ ∀ q ∈ A, ∃ i : Fin N, x ∈ B q i) := by
  obtain ⟨φ, hmono, hsep⟩ := exists_monotone_separating_kolmogorovInnerSum d
  refine ⟨φ, hmono, fun δ hδ ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hδ
  obtain ⟨m, hm_ge, hm_sep⟩ := hsep m₀
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.succ_pos m₀) hm_ge
  have hm_lt : 1 / (m : ℝ) < δ :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm_ge)).trans_lt hm₀
  let N : ℕ := Fintype.card (Fin d → Fin (m + 2))
  let e : (Fin d → Fin (m + 2)) ≃ Fin N := Fintype.equivFin (Fin d → Fin (m + 2))
  refine ⟨N, fun q i ↦ kolmogorovGridCube d m q (e.symm i),
    fun q i ↦ isCompact_kolmogorovGridCube d m q (e.symm i),
    fun q i x hx y hy ↦ (kolmogorovGridCube_dist_le hm_pos hx hy).trans_lt hm_lt,
    fun q i j hij ↦ hm_sep q (e.symm.injective.ne hij), fun x ↦ ?_⟩
  obtain ⟨A, hA_card, hA_cov⟩ := exists_finset_kolmogorovGridCube_cover hm_pos x
  refine ⟨A, hA_card, fun q hq ↦ ?_⟩
  obtain ⟨k, hk⟩ := hA_cov q hq
  exact ⟨e k, by simpa using hk⟩

end ContinuousMap

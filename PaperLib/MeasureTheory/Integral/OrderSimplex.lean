module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Fin.InsertNth

/-!
# Ordered Simplices: Coordinate Slicing, Fubini Decomposition, and Euclidean Volume

This module develops reusable measure-theoretic and geometric infrastructure for the $N$-dimensional
ordered simplex
$$\Delta_N(a, b) = \{ m \in [a, b]^N : m_0 \le m_1 \le \dots \le m_{N-1} \}$$
equipped with Lebesgue volume on `Fin N → ℝ`:
1. Definition of `MeasureTheory.orderSimplex` together with the slice endpoint functions
   `MeasureTheory.orderSimplexLowerBound` and `MeasureTheory.orderSimplexUpperBound`.
2. Borel measurability (`MeasureTheory.measurableSet_orderSimplex`), closedness
   (`MeasureTheory.isClosed_orderSimplex`), and compactness
   (`MeasureTheory.isCompact_orderSimplex`).
3. Coordinate-insertion characterization (`MeasureTheory.orderSimplex_insertNth_mem_iff`) relating
   membership of `Fin.insertNth x u m'` in `orderSimplex (N + 1) a b` to `m' ∈ orderSimplex N a b`
   and `u ∈ Set.Icc (orderSimplexLowerBound a m' x) (orderSimplexUpperBound b m' x)`.
4. Iterated Fubini slice decomposition (`MeasureTheory.setIntegral_orderSimplex_succ`) for
   Bochner set integrals over `orderSimplex (N + 1) a b`.
5. Exact Euclidean Lebesgue volume (`MeasureTheory.volume_real_orderSimplex` and
   `MeasureTheory.volume_orderSimplex`), establishing
   $\mathrm{vol}(\Delta_N(a, b)) = (b - a)^N / N!$ for all $a \le b$ and $N \in \mathbb{N}$.

## Main declarations

- `MeasureTheory.orderSimplex`: the ordered simplex $\{m : \mathrm{Fin}\,N \to \mathbb{R} \mid
  \mathrm{Monotone}\,m \land \forall i,\, m_i \in [a, b]\}$.
- `MeasureTheory.orderSimplexLowerBound`, `MeasureTheory.orderSimplexUpperBound`: lower and upper
  endpoints for the $x$-th coordinate slice of `orderSimplex (N + 1) a b`.
- `MeasureTheory.measurableSet_orderSimplex`, `MeasureTheory.isClosed_orderSimplex`,
  `MeasureTheory.isCompact_orderSimplex`: regularity of `orderSimplex N a b`.
- `MeasureTheory.orderSimplex_insertNth_mem_iff`: membership equivalence for inserting a coordinate
  into an $(N + 1)$-tuple.
- `MeasureTheory.setIntegral_orderSimplex_succ`: Fubini slice theorem reducing set integrals over
  `orderSimplex (N + 1) a b` to iterated integrals over `orderSimplex N a b` and the $x$-th slice.
- `MeasureTheory.volume_real_orderSimplex`, `MeasureTheory.volume_orderSimplex`: exact Lebesgue
  volume $(b - a)^N / N!$ of `orderSimplex N a b` for $a \le b$.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace MeasureTheory

section OrderSimplex

/-- The ordered simplex `{m : Fin N → ℝ | Monotone m ∧ ∀ i, m i ∈ Set.Icc a b}` in `[a, b]^N`. -/
@[expose] def orderSimplex (N : ℕ) (a b : ℝ) : Set (Fin N → ℝ) :=
  {m | Monotone m ∧ ∀ i, m i ∈ Set.Icc a b}

/-- Definitional characterization of `orderSimplex`. -/
theorem orderSimplex_def (N : ℕ) (a b : ℝ) :
    orderSimplex N a b = {m | Monotone m ∧ ∀ i, m i ∈ Set.Icc a b} :=
  rfl

/-- Membership characterization for `orderSimplex`. -/
@[simp, grind =]
theorem mem_orderSimplex {N : ℕ} {a b : ℝ} {m : Fin N → ℝ} :
    m ∈ orderSimplex N a b ↔ Monotone m ∧ ∀ i, m i ∈ Set.Icc a b :=
  Iff.rfl

/-- Lower endpoint `m'_{x-1}` (with `m'_{-1} := a`) for the `x`-th coordinate slice of
`orderSimplex (N + 1) a b`. -/
def orderSimplexLowerBound {N : ℕ} (a : ℝ) (m' : Fin N → ℝ) (x : Fin (N + 1)) : ℝ :=
  if h : x.val = 0 then a else m' ⟨x.val - 1, by omega⟩

/-- Upper endpoint `m'_x` (with `m'_N := b`) for the `x`-th coordinate slice of
`orderSimplex (N + 1) a b`. -/
def orderSimplexUpperBound {N : ℕ} (b : ℝ) (m' : Fin N → ℝ) (x : Fin (N + 1)) : ℝ :=
  if h : x.val = N then b else m' ⟨x.val, by omega⟩

/-- Lower slice bound at site `0` evaluates to the left endpoint `a`. -/
@[simp]
theorem orderSimplexLowerBound_zero {N : ℕ} (a : ℝ) (m' : Fin N → ℝ) :
    orderSimplexLowerBound a m' 0 = a := by
  simp [orderSimplexLowerBound]

/-- Upper slice bound at the last site evaluates to the right endpoint `b`. -/
@[simp]
theorem orderSimplexUpperBound_last {N : ℕ} (b : ℝ) (m' : Fin N → ℝ) :
    orderSimplexUpperBound b m' (Fin.last N) = b := by
  simp [orderSimplexUpperBound]

/-- Lower slice bound at a positive site `x` reduces to the preceding coordinate `m'_{x-1}`. -/
@[simp]
theorem orderSimplexLowerBound_of_pos {N : ℕ} (a : ℝ) (m' : Fin N → ℝ)
    (x : Fin (N + 1)) (hx : 0 < x.val) :
    orderSimplexLowerBound a m' x = m' ⟨x.val - 1, by omega⟩ := by
  simp [orderSimplexLowerBound, Nat.ne_of_gt hx]

/-- Upper slice bound at a non-last site `x < N` reduces to the coordinate `m'_x`. -/
@[simp]
theorem orderSimplexUpperBound_of_lt {N : ℕ} (b : ℝ) (m' : Fin N → ℝ)
    (x : Fin (N + 1)) (hx : x.val < N) :
    orderSimplexUpperBound b m' x = m' ⟨x.val, by omega⟩ := by
  simp [orderSimplexUpperBound, Nat.ne_of_lt hx]

/-- When `a ≤ b` and `m' ∈ orderSimplex N a b`, the lower slice bound does not exceed the upper
slice bound. -/
theorem orderSimplexLowerBound_le_upperBound {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    {m' : Fin N → ℝ} (hm' : m' ∈ orderSimplex N a b) (x : Fin (N + 1)) :
    orderSimplexLowerBound a m' x ≤ orderSimplexUpperBound b m' x := by
  unfold orderSimplexLowerBound orderSimplexUpperBound
  split_ifs with h0 hN
  · exact hab
  · exact (hm'.2 ⟨x.val, by omega⟩).1
  · exact (hm'.2 ⟨x.val - 1, by omega⟩).2
  · exact hm'.1 (Fin.mk_le_mk.mpr (by omega))

private lemma a_le_orderSimplexLowerBound {N : ℕ} {a b : ℝ} {m' : Fin N → ℝ}
    (hm' : m' ∈ orderSimplex N a b) (x : Fin (N + 1)) :
    a ≤ orderSimplexLowerBound a m' x := by
  unfold orderSimplexLowerBound
  split_ifs with h0
  · exact le_rfl
  · exact (hm'.2 ⟨x.val - 1, by omega⟩).1

private lemma orderSimplexUpperBound_le_b {N : ℕ} {a b : ℝ} {m' : Fin N → ℝ}
    (hm' : m' ∈ orderSimplex N a b) (x : Fin (N + 1)) :
    orderSimplexUpperBound b m' x ≤ b := by
  unfold orderSimplexUpperBound
  split_ifs with hN
  · exact le_rfl
  · exact (hm'.2 ⟨x.val, by omega⟩).2

/-- `orderSimplex N a b` is closed in `Fin N → ℝ`. -/
theorem isClosed_orderSimplex (N : ℕ) (a b : ℝ) : IsClosed (orderSimplex N a b) := by
  have heq : orderSimplex N a b =
      (⋂ (i : Fin N) (j : Fin N) (_ : i ≤ j), {m : Fin N → ℝ | m i ≤ m j}) ∩
        Set.Icc (fun _ : Fin N ↦ a) (fun _ : Fin N ↦ b) := by
    ext m
    simp [Monotone, Pi.le_def, forall_and]
  rw [heq]
  refine IsClosed.inter ?_ isClosed_Icc
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le (continuous_apply i) (continuous_apply j)

/-- `orderSimplex N a b` is Borel measurable in `Fin N → ℝ`. -/
theorem measurableSet_orderSimplex (N : ℕ) (a b : ℝ) : MeasurableSet (orderSimplex N a b) :=
  (isClosed_orderSimplex N a b).measurableSet

/-- `orderSimplex N a b` is compact in `Fin N → ℝ`. -/
theorem isCompact_orderSimplex (N : ℕ) (a b : ℝ) : IsCompact (orderSimplex N a b) :=
  (isCompact_univ_pi fun _ : Fin N ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_orderSimplex N a b) fun _ hm i _ ↦ hm.2 i

/-- Inserting `u` at position `x` into `m' : Fin N → ℝ` produces an element of
`orderSimplex (N + 1) a b` if and only if `m' ∈ orderSimplex N a b` and `u` lies between
`orderSimplexLowerBound a m' x` and `orderSimplexUpperBound b m' x`. -/
theorem orderSimplex_insertNth_mem_iff {N : ℕ} (a b : ℝ) (x : Fin (N + 1))
    (m' : Fin N → ℝ) (u : ℝ) :
    x.insertNth u m' ∈ orderSimplex (N + 1) a b ↔
      m' ∈ orderSimplex N a b ∧
        u ∈ Set.Icc (orderSimplexLowerBound a m' x) (orderSimplexUpperBound b m' x) := by
  constructor
  · rintro ⟨hmono, hIcc⟩
    refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, ?_, ?_⟩
    · have h1 := hmono (Fin.succAbove_le_succAbove_iff (p := x).mpr hij)
      simpa using h1
    · simpa using hIcc (x.succAbove i)
    · unfold orderSimplexLowerBound
      split_ifs with hx0
      · simpa using (hIcc x).1
      · let j : Fin N := ⟨x.val - 1, by omega⟩
        have hs : x.succAbove j = ⟨x.val - 1, by omega⟩ := by
          ext
          rw [Fin.succAbove_of_castSucc_lt x j
            (Fin.lt_def.mpr (by change x.val - 1 < x.val; omega))]
          rfl
        have hle : x.succAbove j ≤ x := by
          rw [hs]
          exact Fin.le_def.mpr (by change x.val - 1 ≤ x.val; omega)
        have h1 := hmono hle
        simpa using h1
    · unfold orderSimplexUpperBound
      split_ifs with hxN
      · simpa using (hIcc x).2
      · let j : Fin N := ⟨x.val, by omega⟩
        have hs : x.succAbove j = ⟨x.val + 1, by omega⟩ := by
          ext
          rw [Fin.succAbove_of_le_castSucc x j
            (Fin.le_def.mpr (by change x.val ≤ x.val; exact le_rfl))]
          rfl
        have hle : x ≤ x.succAbove j := by
          rw [hs]
          exact Fin.le_def.mpr (by change x.val ≤ x.val + 1; omega)
        have h1 := hmono hle
        simpa using h1
  · rintro ⟨hm', hu_lo, hu_hi⟩
    refine ⟨?_, ?_⟩
    · rw [Fin.monotone_iff_le_succ]
      intro k
      by_cases h1 : k.val + 1 < x.val
      · let j₁ : Fin N := ⟨k.val, by omega⟩
        let j₂ : Fin N := ⟨k.val + 1, by omega⟩
        have hs₁ : x.succAbove j₁ = k.castSucc := by
          ext
          exact congr_arg Fin.val <| Fin.succAbove_of_castSucc_lt x j₁
            (Fin.lt_def.mpr (by change k.val < x.val; omega))
        have hs₂ : x.succAbove j₂ = k.succ := by
          ext
          exact congr_arg Fin.val <| Fin.succAbove_of_castSucc_lt x j₂
            (Fin.lt_def.mpr (by change k.val + 1 < x.val; omega))
        rw [← hs₁, ← hs₂, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        exact hm'.1 (Fin.mk_le_mk.mpr (by omega))
      · by_cases h2 : k.val + 1 = x.val
        · let j : Fin N := ⟨x.val - 1, by omega⟩
          have hs : x.succAbove j = k.castSucc := by
            ext
            rw [Fin.succAbove_of_castSucc_lt x j
              (Fin.lt_def.mpr (by change x.val - 1 < x.val; omega))]
            change x.val - 1 = k.val
            omega
          have hk : k.succ = x := by
            ext; exact h2
          rw [← hs, hk, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
          have hpos : 0 < x.val := by omega
          simpa [orderSimplexLowerBound_of_pos a m' x hpos, j] using hu_lo
        · by_cases h3 : k.val = x.val
          · let j : Fin N := ⟨x.val, by omega⟩
            have hk : k.castSucc = x := by
              ext; exact h3
            have hs : x.succAbove j = k.succ := by
              ext
              rw [Fin.succAbove_of_le_castSucc x j
                (Fin.le_def.mpr (by change x.val ≤ x.val; exact le_rfl))]
              change x.val + 1 = k.val + 1
              omega
            rw [hk, ← hs, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            have hlt : x.val < N := by omega
            simpa [orderSimplexUpperBound_of_lt b m' x hlt, j] using hu_hi
          · let j₁ : Fin N := ⟨k.val - 1, by omega⟩
            let j₂ : Fin N := ⟨k.val, by omega⟩
            have hs₁ : x.succAbove j₁ = k.castSucc := by
              ext
              rw [Fin.succAbove_of_le_castSucc x j₁
                (Fin.le_def.mpr (by change x.val ≤ k.val - 1; omega))]
              change (k.val - 1) + 1 = k.val
              omega
            have hs₂ : x.succAbove j₂ = k.succ := by
              ext
              exact congr_arg Fin.val <| Fin.succAbove_of_le_castSucc x j₂
                (Fin.le_def.mpr (by change x.val ≤ k.val; omega))
            rw [← hs₁, ← hs₂, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
            exact hm'.1 (Fin.mk_le_mk.mpr (by omega))
    · intro i
      induction i using x.succAboveCases with
      | x =>
        rw [Fin.insertNth_apply_same]
        exact ⟨(a_le_orderSimplexLowerBound hm' x).trans hu_lo,
          hu_hi.trans (orderSimplexUpperBound_le_b hm' x)⟩
      | p j =>
        rw [Fin.insertNth_apply_succAbove]
        exact hm'.2 j

private lemma measurable_orderSimplexLowerBound {N : ℕ} (a : ℝ) (x : Fin (N + 1)) :
    Measurable fun m' : Fin N → ℝ ↦ orderSimplexLowerBound a m' x := by
  unfold orderSimplexLowerBound
  split_ifs with h0
  · exact measurable_const
  · exact measurable_pi_apply _

private lemma measurable_orderSimplexUpperBound {N : ℕ} (b : ℝ) (x : Fin (N + 1)) :
    Measurable fun m' : Fin N → ℝ ↦ orderSimplexUpperBound b m' x := by
  unfold orderSimplexUpperBound
  split_ifs with hN
  · exact measurable_const
  · exact measurable_pi_apply _

/-- Fubini slice decomposition for set integrals over `orderSimplex (N + 1) a b` along any
coordinate `x : Fin (N + 1)`. -/
theorem setIntegral_orderSimplex_succ {N : ℕ} {a b : ℝ} (x : Fin (N + 1))
    {g : (Fin (N + 1) → ℝ) → ℝ} (hg : IntegrableOn g (orderSimplex (N + 1) a b) volume) :
    ∫ m in orderSimplex (N + 1) a b, g m =
      ∫ m' in orderSimplex N a b,
        ∫ u in Set.Icc (orderSimplexLowerBound a m' x) (orderSimplexUpperBound b m' x),
          g (x.insertNth u m') := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) x
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) x).symm
  let S : Set (ℝ × (Fin N → ℝ)) :=
    {p | p.2 ∈ orderSimplex N a b ∧
      p.1 ∈ Set.Icc (orderSimplexLowerBound a p.2 x) (orderSimplexUpperBound b p.2 x)}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × (Fin N → ℝ) | p.2 ∈ orderSimplex N a b} :=
      (measurableSet_orderSimplex N a b).preimage measurable_snd
    have h2 : MeasurableSet
        {p : ℝ × (Fin N → ℝ) | orderSimplexLowerBound a p.2 x ≤ p.1} :=
      measurableSet_le ((measurable_orderSimplexLowerBound a x).comp measurable_snd) measurable_fst
    have h3 : MeasurableSet
        {p : ℝ × (Fin N → ℝ) | p.1 ≤ orderSimplexUpperBound b p.2 x} :=
      measurableSet_le measurable_fst ((measurable_orderSimplexUpperBound b x).comp measurable_snd)
    exact h1.inter (h2.inter h3)
  have hpre : e.symm ⁻¹' orderSimplex (N + 1) a b = S := by
    ext ⟨u, m'⟩
    exact orderSimplex_insertNth_mem_iff a b x m' u
  have hint_S : IntegrableOn (fun p ↦ g (e.symm p)) S (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hg
  have hint_ind : Integrable (S.indicator fun p ↦ g (e.symm p)) (volume.prod volume) :=
    (integrable_indicator_iff hS_meas).mpr hint_S
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding g
    (orderSimplex (N + 1) a b), hpre, ← integral_indicator hS_meas,
    integral_prod_symm _ hint_ind]
  have hind_eq : ∀ m' : Fin N → ℝ,
      (fun u : ℝ ↦ S.indicator (fun p ↦ g (e.symm p)) (u, m')) =
        fun u : ℝ ↦
          (orderSimplex N a b).indicator
            (fun m'' ↦ (Set.Icc (orderSimplexLowerBound a m'' x)
              (orderSimplexUpperBound b m'' x)).indicator
              (fun v ↦ g (x.insertNth v m'')) u) m' := by
    intro m'
    ext u
    by_cases hm' : m' ∈ orderSimplex N a b
    · by_cases hu : u ∈ Set.Icc (orderSimplexLowerBound a m' x) (orderSimplexUpperBound b m' x)
      · have hmem : (u, m') ∈ S := ⟨hm', hu⟩
        simp [hmem, hm', hu, e]
      · have hmem : (u, m') ∉ S := fun h ↦ hu h.2
        simp [hmem, hm', hu]
    · have hmem : (u, m') ∉ S := fun h ↦ hm' h.1
      simp [hmem, hm']
  simp_rw [hind_eq]
  have houter : ∀ m' : Fin N → ℝ,
      (∫ u : ℝ, (orderSimplex N a b).indicator
        (fun m'' ↦ (Set.Icc (orderSimplexLowerBound a m'' x)
          (orderSimplexUpperBound b m'' x)).indicator (fun v ↦ g (x.insertNth v m'')) u) m') =
      (orderSimplex N a b).indicator
        (fun m'' ↦ ∫ u in Set.Icc (orderSimplexLowerBound a m'' x)
          (orderSimplexUpperBound b m'' x), g (x.insertNth u m'')) m' := by
    intro m'
    by_cases hm' : m' ∈ orderSimplex N a b
    · simp [hm', integral_indicator measurableSet_Icc]
    · simp [hm']
  simp_rw [houter]
  rw [integral_indicator (measurableSet_orderSimplex N a b)]

private lemma integral_Icc_sub_pow {l b : ℝ} (hlb : l ≤ b) (k : ℕ) :
    ∫ u in Set.Icc l b, (b - u) ^ k = (b - l) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlb,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ k) b, sub_self, integral_pow,
    zero_pow (Nat.succ_ne_zero k), sub_zero]
  norm_cast

private def simplexTailWeight (N : ℕ) (a b : ℝ) (k : ℕ) (m : Fin N → ℝ) : ℝ :=
  if h : N = 0 then (b - a) ^ k else (b - m ⟨N - 1, by omega⟩) ^ k

private lemma continuous_simplexTailWeight (N : ℕ) (a b : ℝ) (k : ℕ) :
    Continuous (simplexTailWeight N a b k) := by
  unfold simplexTailWeight
  split_ifs with h0
  · exact continuous_const
  · exact (continuous_const.sub (continuous_apply _)).pow k

private lemma integral_simplexTailWeight (N : ℕ) {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    ∫ m in orderSimplex N a b, simplexTailWeight N a b k m =
      (b - a) ^ (N + k) * (k.factorial : ℝ) / ((N + k).factorial : ℝ) := by
  induction N generalizing k with
  | zero =>
    have huniv : orderSimplex 0 a b = Set.univ := by
      ext m
      simp [Monotone]
    have hvol : volume.real (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      simp [Measure.real, volume_pi]
    have hfk : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp [huniv, simplexTailWeight, hvol, hfk]
  | succ N ih =>
    have hint : IntegrableOn (simplexTailWeight (N + 1) a b k)
        (orderSimplex (N + 1) a b) volume :=
      (continuous_simplexTailWeight (N + 1) a b k).continuousOn.integrableOn_compact
        (isCompact_orderSimplex (N + 1) a b)
    rw [setIntegral_orderSimplex_succ (Fin.last N) hint]
    have hinner : ∀ m' ∈ orderSimplex N a b,
        (∫ u in Set.Icc (orderSimplexLowerBound a m' (Fin.last N))
          (orderSimplexUpperBound b m' (Fin.last N)),
            simplexTailWeight (N + 1) a b k ((Fin.last N).insertNth u m')) =
        simplexTailWeight N a b (k + 1) m' / ((k + 1 : ℕ) : ℝ) := by
      intro m' hm'
      have hle : orderSimplexLowerBound a m' (Fin.last N) ≤ b := by
        simpa using orderSimplexLowerBound_le_upperBound hab hm' (Fin.last N)
      have hval : ∀ u : ℝ,
          simplexTailWeight (N + 1) a b k ((Fin.last N).insertNth u m') = (b - u) ^ k := by
        intro u
        simp [simplexTailWeight, Fin.last]
      simp_rw [orderSimplexUpperBound_last, hval]
      rw [integral_Icc_sub_pow hle k]
      congr 1
      unfold orderSimplexLowerBound simplexTailWeight
      by_cases hN : N = 0
      · subst hN
        rfl
      · simp [hN]
    rw [setIntegral_congr_fun (measurableSet_orderSimplex N a b) hinner,
      MeasureTheory.integral_div, ih (k + 1)]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, div_div, show N + (k + 1) = (N + 1) + k by omega]
    field_simp [hk1]

/-- The real Euclidean Lebesgue volume of `orderSimplex N a b` for `a ≤ b` is `(b - a)^N / N!`. -/
theorem volume_real_orderSimplex (N : ℕ) {a b : ℝ} (hab : a ≤ b) :
    volume.real (orderSimplex N a b) = (b - a) ^ N / (N.factorial : ℝ) := by
  have h0 := integral_simplexTailWeight N hab 0
  have h1 : ∀ m : Fin N → ℝ, simplexTailWeight N a b 0 m = 1 := by
    intro m
    unfold simplexTailWeight
    split_ifs <;> simp
  simp_rw [h1] at h0
  simpa using h0

/-- The extended-valued Euclidean Lebesgue volume of `orderSimplex N a b` for `a ≤ b` is
`ENNReal.ofReal ((b - a)^N / N!)`. -/
theorem volume_orderSimplex (N : ℕ) {a b : ℝ} (hab : a ≤ b) :
    volume (orderSimplex N a b) = ENNReal.ofReal ((b - a) ^ N / (N.factorial : ℝ)) := by
  rw [← volume_real_orderSimplex N hab, measureReal_def, ENNReal.ofReal_toReal]
  exact (isCompact_orderSimplex N a b).measure_lt_top.ne

end OrderSimplex

end MeasureTheory

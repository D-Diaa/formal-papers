module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Fin.Basic

/-!
# Ordered Threshold Quantizers and Symmetric Boundary Shifts

Reusable infrastructure for discrete ordered threshold quantizers mapping an ordered input
alphabet `Fin N` to `Fin M` via non-decreasing integer thresholds
`0 = τ 0 ≤ τ 1 ≤ ⋯ ≤ τ M = N`, together with finiteness, monotone reconstruction,
cluster-reflection symmetry, parity and existence criteria for symmetric quantizers, and single- or
symmetric-pair boundary shift operators.

## Main declarations

- `PaperLib.InformationTheory.ThresholdQuantizer`: `@[ext]` structure of monotone boundary
  thresholds `τ : Fin (M + 1) → ℕ` with `τ 0 = 0` and `τ M = N`, equipped with `@[simp]` bounds
  (`τ_zero_simp`, `τ_last_simp`, `τ_le`) and finiteness instance
  `PaperLib.InformationTheory.ThresholdQuantizer.instFiniteThresholdQuantizer`.
- `PaperLib.InformationTheory.ThresholdQuantizer.apply`, `apply_def`, `apply_spec`,
  `le_apply_iff`, `apply_lt_iff`, `apply_eq_iff`, `monotone_apply`: canonical quantizer evaluation
  returning the largest cluster index `k : Fin M` with `τ k ≤ y`, its monotonicity, and interval
  characterizations.
- `PaperLib.InformationTheory.ThresholdQuantizer.ofMonotone`, `ofMonotone_τ`, `apply_ofMonotone`:
  explicit reconstruction of a threshold quantizer from a map `Fin N → Fin M`, realizing any
  monotone map.
- `PaperLib.InformationTheory.ThresholdQuantizer.IsSymmetric`, `isSymmetric_def`,
  `isSymmetric_iff`, `isSymmetric_midpoint`, `isSymmetric_even_imp_even`, `exists_symmetric`,
  `exists_symmetric_iff`, `exists_symmetric_even`, `apply_rev`: threshold reflection symmetry
  `τ k + τ (M - k) = N`, midpoint and parity properties, existence characterization for
  `1 ≤ M ≤ N`, and the cluster reflection theorem `q.apply (N - 1 - y) = M - 1 - q.apply y`.
- `PaperLib.InformationTheory.ThresholdQuantizer.shiftLeftAt`, `shiftLeftAt_τ`,
  `apply_sub_one_of_lt`, `shiftLeftAt_apply_boundary`, `shiftLeftAt_apply_ne`,
  `shiftLeftAt_apply`, `shiftRightAt`, `shiftRightAt_τ`, `apply_boundary_of_lt`,
  `shiftRightAt_apply_boundary`, `shiftRightAt_apply_ne`, `shiftRightAt_apply`, `symShiftLeft`,
  `symShiftLeft_τ`, `isSymmetric_symShiftLeft`, `symShiftLeft_apply`, `symShiftRight`,
  `symShiftRight_τ`, `isSymmetric_symShiftRight`, `symShiftRight_apply`: interior boundary shift
  operators moving a single boundary element between adjacent clusters while fixing all other
  inputs, and symmetric pair shifts preserving `IsSymmetric`.
-/

public section

namespace PaperLib.InformationTheory

/-- An ordered threshold quantizer partitioning `{0, ..., N - 1}` into `M` contiguous
half-open intervals `[τ k, τ (k + 1))` determined by non-decreasing boundary thresholds
`0 = τ 0 ≤ τ 1 ≤ ⋯ ≤ τ M = N`. -/
@[ext]
structure ThresholdQuantizer (N M : ℕ) where
  /-- Non-decreasing boundary sequence `τ : Fin (M + 1) → ℕ`. -/
  τ : Fin (M + 1) → ℕ
  /-- Left endpoint condition `τ 0 = 0`. -/
  τ_zero : τ 0 = 0
  /-- Right endpoint condition `τ M = N`. -/
  τ_last : τ ⟨M, Nat.lt_succ_self M⟩ = N
  /-- Monotonicity of the threshold sequence. -/
  monotone : Monotone τ

namespace ThresholdQuantizer

section Basic

variable {N M : ℕ}

/-- Simplification lemma for the left endpoint threshold `q.τ 0 = 0`. -/
@[simp]
theorem τ_zero_simp (q : ThresholdQuantizer N M) : q.τ 0 = 0 :=
  q.τ_zero

/-- Simplification lemma for the right endpoint threshold `q.τ M = N`. -/
@[simp]
theorem τ_last_simp (q : ThresholdQuantizer N M) :
    q.τ ⟨M, Nat.lt_succ_self M⟩ = N :=
  q.τ_last

/-- Every threshold `q.τ k` is bounded above by `N`. -/
@[simp]
theorem τ_le (q : ThresholdQuantizer N M) (k : Fin (M + 1)) : q.τ k ≤ N :=
  (q.monotone (Fin.le_last k)).trans_eq q.τ_last

/-- Evaluation map of a threshold quantizer `q : ThresholdQuantizer N M` for `M ≠ 0`, mapping
`y : Fin N` to the largest cluster index `k : Fin M` such that `q.τ k ≤ y`. -/
@[expose]
def apply (q : ThresholdQuantizer N M) [NeZero M] (y : Fin N) : Fin M :=
  Finset.max' (Finset.univ.filter fun k : Fin M ↦ q.τ k.castSucc ≤ y.val)
    ⟨⟨0, NeZero.pos M⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h0 : (⟨0, NeZero.pos M⟩ : Fin M).castSucc = 0 := Fin.ext rfl
      rw [h0, q.τ_zero]
      exact Nat.zero_le y.val⟩⟩

/-- Definitional unfolding of `ThresholdQuantizer.apply`. -/
theorem apply_def (q : ThresholdQuantizer N M) [NeZero M] (y : Fin N) :
    q.apply y = Finset.max' (Finset.univ.filter fun k : Fin M ↦ q.τ k.castSucc ≤ y.val)
      ⟨⟨0, NeZero.pos M⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h0 : (⟨0, NeZero.pos M⟩ : Fin M).castSucc = 0 := Fin.ext rfl
        rw [h0, q.τ_zero]
        exact Nat.zero_le y.val⟩⟩ :=
  rfl

/-- Fundamental interval property of `q.apply y`: `y` lies in `[q.τ k, q.τ (k + 1))`
for `k = q.apply y`. -/
theorem apply_spec (q : ThresholdQuantizer N M) [NeZero M] (y : Fin N) :
    q.τ (q.apply y).castSucc ≤ y.val ∧ y.val < q.τ (q.apply y).succ := by
  let S : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ q.τ k.castSucc ≤ y.val
  have hS : S.Nonempty := ⟨⟨0, NeZero.pos M⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have h0 : (⟨0, NeZero.pos M⟩ : Fin M).castSucc = 0 := Fin.ext rfl
    rw [h0, q.τ_zero]
    exact Nat.zero_le y.val⟩⟩
  have hmem : q.apply y ∈ S := Finset.max'_mem S hS
  refine ⟨(Finset.mem_filter.mp hmem).2, ?_⟩
  by_contra hnot
  push Not at hnot
  set k : Fin M := q.apply y
  rcases Nat.lt_or_eq_of_le k.isLt with hk | hk
  · let k' : Fin M := ⟨k.val + 1, hk⟩
    have hcast : k'.castSucc = k.succ := Fin.ext rfl
    have hk'_mem : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast ▸ hnot⟩
    have hle : k' ≤ k := Finset.le_max' S k' hk'_mem
    have : k.val + 1 ≤ k.val := hle
    omega
  · have hlast : k.succ = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hk
    rw [hlast, q.τ_last] at hnot
    exact absurd (lt_of_le_of_lt hnot y.isLt) (lt_irrefl N)

/-- Lower bound characterization `k ≤ q.apply y ↔ q.τ k.castSucc ≤ y.val`. -/
theorem le_apply_iff (q : ThresholdQuantizer N M) [NeZero M] (k : Fin M) (y : Fin N) :
    k ≤ q.apply y ↔ q.τ k.castSucc ≤ y.val := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have hcast : k.castSucc ≤ (q.apply y).castSucc := Fin.castSucc_le_castSucc_iff.mpr hk
    exact (q.monotone hcast).trans (q.apply_spec y).1
  · exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)

/-- Strict upper bound characterization `q.apply y < k ↔ y.val < q.τ k.castSucc`. -/
theorem apply_lt_iff (q : ThresholdQuantizer N M) [NeZero M] (y : Fin N) (k : Fin M) :
    q.apply y < k ↔ y.val < q.τ k.castSucc := by
  rw [← not_le, ← not_le, q.le_apply_iff k y]

/-- Exact fiber characterization `q.apply y = k ↔ q.τ k.castSucc ≤ y.val ∧ y.val < q.τ k.succ`. -/
theorem apply_eq_iff (q : ThresholdQuantizer N M) [NeZero M] (y : Fin N) (k : Fin M) :
    q.apply y = k ↔ q.τ k.castSucc ≤ y.val ∧ y.val < q.τ k.succ := by
  refine ⟨fun h ↦ h ▸ q.apply_spec y, fun ⟨hk1, hk2⟩ ↦ ?_⟩
  rcases lt_trichotomy (q.apply y) k with hlt | rfl | hgt
  · have hle : (q.apply y).succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    exact absurd (lt_of_lt_of_le (q.apply_spec y).2 ((q.monotone hle).trans hk1)) (lt_irrefl _)
  · rfl
  · have hle : k.succ ≤ (q.apply y).castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    exact absurd (lt_of_lt_of_le hk2 ((q.monotone hle).trans (q.apply_spec y).1)) (lt_irrefl _)

/-- A threshold quantizer evaluation map `q.apply : Fin N → Fin M` is monotone. -/
theorem monotone_apply (q : ThresholdQuantizer N M) [NeZero M] : Monotone q.apply := by
  intro y₁ y₂ hy
  rw [q.le_apply_iff]
  exact (q.apply_spec y₁).1.trans hy

/-- Construct a `ThresholdQuantizer N M` from a map `f : Fin N → Fin M` by setting
`τ k = #{y : Fin N | f y < k}`. -/
@[expose]
def ofMonotone (f : Fin N → Fin M) : ThresholdQuantizer N M where
  τ k := (Finset.univ.filter fun y : Fin N ↦ (f y).val < k.val).card
  τ_zero := by simp
  τ_last := by
    have hfilt : (Finset.univ.filter fun y : Fin N ↦ (f y).val < M) = Finset.univ := by
      ext y
      simp
    rw [hfilt]
    simp
  monotone := by
    intro a b hab
    refine Finset.card_le_card fun y hy ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact lt_of_lt_of_le hy hab

/-- Definitional threshold formula for `ThresholdQuantizer.ofMonotone`. -/
@[simp]
theorem ofMonotone_τ (f : Fin N → Fin M) (k : Fin (M + 1)) :
    (ofMonotone f).τ k = (Finset.univ.filter fun y : Fin N ↦ (f y).val < k.val).card :=
  rfl

/-- Every monotone map `f : Fin N → Fin M` is realized by `(ofMonotone f).apply`. -/
@[simp]
theorem apply_ofMonotone [NeZero M] (f : Fin N → Fin M) (hf : Monotone f) (y : Fin N) :
    (ofMonotone f).apply y = f y := by
  rw [apply_eq_iff, ofMonotone_τ, ofMonotone_τ]
  refine ⟨?_, ?_⟩
  · let T : Finset (Fin N) := Finset.univ.filter fun y' : Fin N ↦ y'.val < y.val
    have hsub : (Finset.univ.filter fun y' : Fin N ↦ (f y').val < (f y).val) ⊆ T := by
      intro y' hy'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hy' ⊢
      by_contra hnot
      push Not at hnot
      have hle : (f y).val ≤ (f y').val := hf (Fin.le_def.mpr hnot)
      omega
    let g : Fin y.val → Fin N := fun i ↦ ⟨i.val, lt_trans i.isLt y.isLt⟩
    have hinj : Function.Injective g := fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)
    have himg : T = Finset.univ.image g := by
      ext y'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, T, g]
      exact ⟨fun hy' ↦ ⟨⟨y'.val, hy'⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
    calc
      (Finset.univ.filter fun y' : Fin N ↦ (f y').val < (f y).val).card
          ≤ T.card := Finset.card_le_card hsub
      _ = y.val := by rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · let T' : Finset (Fin N) := Finset.univ.filter fun y' : Fin N ↦ y'.val < y.val + 1
    have hsub : T' ⊆ Finset.univ.filter fun y' : Fin N ↦ (f y').val < (f y).val + 1 := by
      intro y' hy'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T'] at hy' ⊢
      have hle : (f y').val ≤ (f y).val := hf (Fin.le_def.mpr (Nat.lt_succ_iff.mp hy'))
      omega
    let g' : Fin (y.val + 1) → Fin N := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt y.isLt⟩
    have hinj : Function.Injective g' := fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)
    have himg : T' = Finset.univ.image g' := by
      ext y'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, T', g']
      exact ⟨fun hy' ↦ ⟨⟨y'.val, hy'⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
    calc
      y.val < y.val + 1 := Nat.lt_succ_self y.val
      _ = T'.card := by rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
      _ ≤ (Finset.univ.filter fun y' : Fin N ↦ (f y').val < (f y).val + 1).card :=
          Finset.card_le_card hsub

/-- Finiteness of `ThresholdQuantizer N M` via the canonical injection into
`Fin (M + 1) → Fin (N + 1)`. -/
instance instFiniteThresholdQuantizer (N M : ℕ) : Finite (ThresholdQuantizer N M) :=
  Finite.of_injective
    (fun q : ThresholdQuantizer N M ↦ fun k : Fin (M + 1) ↦
      (⟨q.τ k, Nat.lt_succ_of_le (q.τ_le k)⟩ : Fin (N + 1)))
    fun _ _ h ↦ ThresholdQuantizer.ext (funext fun k ↦ Fin.mk.inj (congrFun h k))

end Basic

section Symmetry

variable {N M : ℕ}

/-- A threshold quantizer `q : ThresholdQuantizer N M` is **symmetric** if its boundary
thresholds satisfy `q.τ k + q.τ (M - k) = N` for every `k : Fin (M + 1)`. -/
@[expose]
def IsSymmetric (q : ThresholdQuantizer N M) : Prop :=
  ∀ k : Fin (M + 1), q.τ k + q.τ ⟨M - k.val, Nat.sub_lt_succ M k.val⟩ = N

/-- Definitional unfolding of `ThresholdQuantizer.IsSymmetric`. -/
theorem isSymmetric_def (q : ThresholdQuantizer N M) :
    q.IsSymmetric = ∀ k : Fin (M + 1),
      q.τ k + q.τ ⟨M - k.val, Nat.sub_lt_succ M k.val⟩ = N :=
  rfl

/-- Characterization of `ThresholdQuantizer.IsSymmetric`. -/
theorem isSymmetric_iff (q : ThresholdQuantizer N M) :
    q.IsSymmetric ↔ ∀ k : Fin (M + 1),
      q.τ k + q.τ ⟨M - k.val, Nat.sub_lt_succ M k.val⟩ = N :=
  Iff.rfl

/-- Midpoint identity for a symmetric threshold quantizer `q : ThresholdQuantizer (2 * c) (2 * h)`:
the center threshold satisfies `q.τ h = c`. -/
theorem isSymmetric_midpoint {c h : ℕ} (q : ThresholdQuantizer (2 * c) (2 * h))
    (hsymm : q.IsSymmetric) :
    q.τ ⟨h, by omega⟩ = c := by
  have hm := hsymm ⟨h, by omega⟩
  have heq : (⟨2 * h - h, Nat.sub_lt_succ (2 * h) h⟩ : Fin (2 * h + 1)) =
      ⟨h, by omega⟩ := by
    ext
    dsimp
    omega
  rw [heq] at hm
  omega

/-- If `q : ThresholdQuantizer N M` is symmetric and `M` is even, then `N` is even. -/
theorem isSymmetric_even_imp_even (q : ThresholdQuantizer N M) (hsymm : q.IsSymmetric)
    (hM : Even M) : Even N := by
  rcases hM with ⟨h, rfl⟩
  have hm := hsymm ⟨h, by omega⟩
  have heq : (⟨h + h - h, Nat.sub_lt_succ (h + h) h⟩ : Fin (h + h + 1)) = ⟨h, by omega⟩ := by
    ext
    dsimp
    omega
  rw [heq] at hm
  exact ⟨q.τ ⟨h, by omega⟩, by omega⟩

/-- Existence of a symmetric threshold quantizer for `1 ≤ M ≤ N` whenever `Even M → Even N`. -/
theorem exists_symmetric (N M : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) (heven : Even M → Even N) :
    ∃ q : ThresholdQuantizer N M, q.IsSymmetric := by
  let τ : Fin (M + 1) → ℕ := fun k ↦
    if 2 * k.val < M then k.val
    else if 2 * k.val = M then N / 2
    else N - (M - k.val)
  have hτ_zero : τ 0 = 0 := by
    simp [τ, show 0 < M by omega]
  have hτ_last : τ ⟨M, Nat.lt_succ_self M⟩ = N := by
    dsimp [τ]
    split_ifs <;> omega
  have hτ_mono : Monotone τ := by
    intro a b hab
    dsimp [τ]
    have ha := a.isLt
    have hb := b.isLt
    have hab_val : a.val ≤ b.val := hab
    split_ifs <;> omega
  refine ⟨⟨τ, hτ_zero, hτ_last, hτ_mono⟩, fun k ↦ ?_⟩
  dsimp [τ]
  have hk := k.isLt
  by_cases h2 : 2 * k.val = M
  · obtain ⟨c, rfl⟩ := heven ⟨k.val, by omega⟩
    split_ifs <;> omega
  · split_ifs <;> omega

/-- Exact characterization of when `ThresholdQuantizer N M` admits a symmetric quantizer for
`1 ≤ M ≤ N`: a symmetric quantizer exists if and only if `Even M → Even N`. -/
theorem exists_symmetric_iff (hM : 1 ≤ M) (hMN : M ≤ N) :
    (∃ q : ThresholdQuantizer N M, q.IsSymmetric) ↔ (Even M → Even N) :=
  ⟨fun ⟨q, hsymm⟩ ↦ q.isSymmetric_even_imp_even hsymm,
    fun heven ↦ exists_symmetric N M hM hMN heven⟩

/-- Existence of a symmetric threshold quantizer for all even dimensions `N = 2 * c` and
`M = 2 * h` with `1 ≤ h ≤ c`. -/
theorem exists_symmetric_even {c h : ℕ} (hh : 1 ≤ h) (hc : h ≤ c) :
    ∃ q : ThresholdQuantizer (2 * c) (2 * h), q.IsSymmetric :=
  exists_symmetric (2 * c) (2 * h) (by omega) (by omega) fun _ ↦ ⟨c, by omega⟩

/-- **Exact Cluster Reflection Theorem**: for a symmetric threshold quantizer
`q : ThresholdQuantizer N M` with `N ≠ 0` and `M ≠ 0`, reflecting the input index `y ↦ N - 1 - y`
reflects the assigned cluster `k ↦ M - 1 - k`. -/
theorem apply_rev (q : ThresholdQuantizer N M) [NeZero N] [NeZero M]
    (hsymm : q.IsSymmetric) (y : Fin N) :
    q.apply ⟨N - 1 - y.val, by have := NeZero.pos N; omega⟩ =
      ⟨M - 1 - (q.apply y).val, by have := NeZero.pos M; omega⟩ := by
  have hy := y.isLt
  have hk := (q.apply y).isLt
  have hk1 : q.τ (q.apply y).castSucc ≤ y.val := (q.apply_spec y).1
  have hk2 : y.val < q.τ (q.apply y).succ := (q.apply_spec y).2
  have hs_succ := hsymm (q.apply y).succ
  have hs_cast := hsymm (q.apply y).castSucc
  have hcast : (⟨M - 1 - (q.apply y).val, by have := NeZero.pos M; omega⟩ : Fin M).castSucc =
      ⟨M - (q.apply y).succ.val, Nat.sub_lt_succ M (q.apply y).succ.val⟩ := by
    simp [Fin.ext_iff]; omega
  have hsucc : (⟨M - 1 - (q.apply y).val, by have := NeZero.pos M; omega⟩ : Fin M).succ =
      ⟨M - (q.apply y).castSucc.val, Nat.sub_lt_succ M (q.apply y).castSucc.val⟩ := by
    simp [Fin.ext_iff]; omega
  rw [q.apply_eq_iff, hcast, hsucc]
  dsimp only
  exact ⟨by omega, by omega⟩

end Symmetry

section Shifts

variable {N M : ℕ}

/-- Shift an interior threshold `q.τ t` (`0 < t < M`) left by `1`, assuming
`q.τ (t - 1) < q.τ t` so monotonicity is preserved. -/
@[expose]
def shiftLeftAt (q : ThresholdQuantizer N M) (t : Fin (M + 1))
    (ht0 : 0 < t.val) (htM : t.val < M)
    (h : q.τ ⟨t.val - 1, by omega⟩ < q.τ t) : ThresholdQuantizer N M where
  τ k := if k = t then q.τ t - 1 else q.τ k
  τ_zero := by
    have h0t : (0 : Fin (M + 1)) ≠ t := fun h0 ↦ by simp [← h0] at ht0
    simp [h0t]
  τ_last := by
    have hMt : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) ≠ t := fun hM ↦ by
      have : M = t.val := congrArg Fin.val hM
      omega
    simp [hMt]
  monotone := by
    intro a b hab
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · exact (Nat.sub_le _ _).trans (q.monotone (ha ▸ hab))
    · have hat : a.val ≤ t.val - 1 := by
        have : a < t := lt_of_le_of_ne (hab.trans_eq hb) ha
        omega
      exact (q.monotone (Fin.le_def.mpr hat)).trans (Nat.le_sub_one_of_lt h)
    · exact q.monotone hab

/-- Threshold evaluation lemma for `ThresholdQuantizer.shiftLeftAt`. -/
@[simp]
theorem shiftLeftAt_τ (q : ThresholdQuantizer N M) (t : Fin (M + 1))
    (ht0 : 0 < t.val) (htM : t.val < M)
    (h : q.τ ⟨t.val - 1, by omega⟩ < q.τ t) (k : Fin (M + 1)) :
    (q.shiftLeftAt t ht0 htM h).τ k = if k = t then q.τ t - 1 else q.τ k :=
  rfl

/-- Before shifting `q.τ t` left, the element `q.τ t - 1` belongs to cluster `t - 1`. -/
theorem apply_sub_one_of_lt (q : ThresholdQuantizer N M) [NeZero M] (t : Fin (M + 1))
    (ht0 : 0 < t.val) (htM : t.val < M)
    (h : q.τ ⟨t.val - 1, by omega⟩ < q.τ t) :
    q.apply ⟨q.τ t - 1, by have := q.τ_le t; omega⟩ = ⟨t.val - 1, by omega⟩ := by
  rw [q.apply_eq_iff]
  have hcast : (⟨t.val - 1, by omega⟩ : Fin M).castSucc = ⟨t.val - 1, by omega⟩ :=
    Fin.ext rfl
  have hsucc : (⟨t.val - 1, by omega⟩ : Fin M).succ = t := Fin.ext (by simp; omega)
  rw [hcast, hsucc]
  exact ⟨Nat.le_sub_one_of_lt h, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) h) Nat.one_pos⟩

/-- Shifting `q.τ t` left by `1` moves `q.τ t - 1` into cluster `t`. -/
theorem shiftLeftAt_apply_boundary (q : ThresholdQuantizer N M) [NeZero M] (t : Fin (M + 1))
    (ht0 : 0 < t.val) (htM : t.val < M)
    (h : q.τ ⟨t.val - 1, by omega⟩ < q.τ t) :
    (q.shiftLeftAt t ht0 htM h).apply ⟨q.τ t - 1, by have := q.τ_le t; omega⟩ =
      ⟨t.val, htM⟩ := by
  have hq' : ∀ x, (q.shiftLeftAt t ht0 htM h).τ x = if x = t then q.τ t - 1 else q.τ x :=
    fun _ ↦ rfl
  rw [(q.shiftLeftAt t ht0 htM h).apply_eq_iff, hq', hq']
  have hcast : (⟨t.val, htM⟩ : Fin M).castSucc = t := Fin.ext rfl
  have hsucc : (⟨t.val, htM⟩ : Fin M).succ = ⟨t.val + 1, by omega⟩ := Fin.ext rfl
  have hne : (⟨t.val + 1, by omega⟩ : Fin (M + 1)) ≠ t := by simp [Fin.ext_iff]
  rw [hcast, hsucc]
  simp only [hne, ↓reduceIte]
  have hmono : q.τ t ≤ q.τ ⟨t.val + 1, by omega⟩ :=
    q.monotone (Fin.le_def.mpr (Nat.le_succ t.val))
  exact ⟨le_rfl, by omega⟩

/-- Shifting `q.τ t` left by `1` leaves every input `y ≠ q.τ t - 1` in its original cluster. -/
theorem shiftLeftAt_apply_ne (q : ThresholdQuantizer N M) [NeZero M] (t : Fin (M + 1))
    (ht0 : 0 < t.val) (htM : t.val < M)
    (h : q.τ ⟨t.val - 1, by omega⟩ < q.τ t) {y : Fin N} (hy : y.val ≠ q.τ t - 1) :
    (q.shiftLeftAt t ht0 htM h).apply y = q.apply y := by
  have hq' : ∀ x, (q.shiftLeftAt t ht0 htM h).τ x = if x = t then q.τ t - 1 else q.τ x :=
    fun _ ↦ rfl
  rw [(q.shiftLeftAt t ht0 htM h).apply_eq_iff, hq', hq']
  let k : Fin M := q.apply y
  have hk1 : q.τ k.castSucc ≤ y.val := (q.apply_spec y).1
  have hk2 : y.val < q.τ k.succ := (q.apply_spec y).2
  change (if k.castSucc = t then q.τ t - 1 else q.τ k.castSucc) ≤ y.val ∧
    y.val < if k.succ = t then q.τ t - 1 else q.τ k.succ
  split_ifs with hcast hsucc hsucc'
  · have : k.castSucc = k.succ := hcast.trans hsucc.symm
    rw [Fin.ext_iff] at this
    simp at this
  · exact ⟨(Nat.sub_le _ _).trans (hcast ▸ hk1), hk2⟩
  · have hlt : y.val < q.τ t := hsucc' ▸ hk2
    exact ⟨hk1, by omega⟩
  · exact ⟨hk1, hk2⟩

/-- Complete pointwise characterization of `(q.shiftLeftAt t ht0 htM h).apply`. -/
theorem shiftLeftAt_apply (q : ThresholdQuantizer N M) [NeZero M] (t : Fin (M + 1))
    (ht0 : 0 < t.val) (htM : t.val < M)
    (h : q.τ ⟨t.val - 1, by omega⟩ < q.τ t) (y : Fin N) :
    (q.shiftLeftAt t ht0 htM h).apply y =
      if y.val = q.τ t - 1 then ⟨t.val, htM⟩ else q.apply y := by
  split_ifs with hy
  · have hy_eq : y = ⟨q.τ t - 1, by have := q.τ_le t; omega⟩ := Fin.ext hy
    rw [hy_eq]
    exact q.shiftLeftAt_apply_boundary t ht0 htM h
  · exact q.shiftLeftAt_apply_ne t ht0 htM h hy

/-- Shift an interior threshold `q.τ t` (`0 < t < M`) right by `1`, assuming
`q.τ t < q.τ (t + 1)` so monotonicity is preserved. -/
@[expose]
def shiftRightAt (q : ThresholdQuantizer N M) (t : Fin (M + 1))
    (ht0 : 0 < t.val) (htM : t.val < M)
    (h : q.τ t < q.τ ⟨t.val + 1, by omega⟩) : ThresholdQuantizer N M where
  τ k := if k = t then q.τ t + 1 else q.τ k
  τ_zero := by
    have h0t : (0 : Fin (M + 1)) ≠ t := fun h0 ↦ by simp [← h0] at ht0
    simp [h0t]
  τ_last := by
    have hMt : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) ≠ t := fun hM ↦ by
      have : M = t.val := congrArg Fin.val hM
      omega
    simp [hMt]
  monotone := by
    intro a b hab
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · have htb : t.val + 1 ≤ b.val := by
        have : t < b := lt_of_le_of_ne (ha ▸ hab) (Ne.symm hb)
        omega
      exact h.trans_le (q.monotone (Fin.le_def.mpr htb))
    · exact (q.monotone (hb ▸ hab)).trans (Nat.le_succ _)
    · exact q.monotone hab

/-- Threshold evaluation lemma for `ThresholdQuantizer.shiftRightAt`. -/
@[simp]
theorem shiftRightAt_τ (q : ThresholdQuantizer N M) (t : Fin (M + 1))
    (ht0 : 0 < t.val) (htM : t.val < M)
    (h : q.τ t < q.τ ⟨t.val + 1, by omega⟩) (k : Fin (M + 1)) :
    (q.shiftRightAt t ht0 htM h).τ k = if k = t then q.τ t + 1 else q.τ k :=
  rfl

/-- Before shifting `q.τ t` right, the element `q.τ t` belongs to cluster `t`. -/
theorem apply_boundary_of_lt (q : ThresholdQuantizer N M) [NeZero M] (t : Fin (M + 1))
    (htM : t.val < M) (h : q.τ t < q.τ ⟨t.val + 1, by omega⟩) :
    q.apply ⟨q.τ t, by have := q.τ_le ⟨t.val + 1, by omega⟩; omega⟩ = ⟨t.val, htM⟩ := by
  rw [q.apply_eq_iff]
  have hcast : (⟨t.val, htM⟩ : Fin M).castSucc = t := Fin.ext rfl
  have hsucc : (⟨t.val, htM⟩ : Fin M).succ = ⟨t.val + 1, by omega⟩ := Fin.ext rfl
  rw [hcast, hsucc]
  exact ⟨le_rfl, h⟩

/-- Shifting `q.τ t` right by `1` moves `q.τ t` into cluster `t - 1`. -/
theorem shiftRightAt_apply_boundary (q : ThresholdQuantizer N M) [NeZero M] (t : Fin (M + 1))
    (ht0 : 0 < t.val) (htM : t.val < M)
    (h : q.τ t < q.τ ⟨t.val + 1, by omega⟩) :
    (q.shiftRightAt t ht0 htM h).apply
        ⟨q.τ t, by have := q.τ_le ⟨t.val + 1, by omega⟩; omega⟩ =
      ⟨t.val - 1, by omega⟩ := by
  have hq' : ∀ x, (q.shiftRightAt t ht0 htM h).τ x = if x = t then q.τ t + 1 else q.τ x :=
    fun _ ↦ rfl
  rw [(q.shiftRightAt t ht0 htM h).apply_eq_iff, hq', hq']
  have hcast : (⟨t.val - 1, by omega⟩ : Fin M).castSucc = ⟨t.val - 1, by omega⟩ :=
    Fin.ext rfl
  have hsucc : (⟨t.val - 1, by omega⟩ : Fin M).succ = t := Fin.ext (by simp; omega)
  have hne : (⟨t.val - 1, by omega⟩ : Fin (M + 1)) ≠ t := by simp [Fin.ext_iff]; omega
  rw [hcast, hsucc]
  simp only [hne, ↓reduceIte]
  have hmono : q.τ ⟨t.val - 1, by omega⟩ ≤ q.τ t :=
    q.monotone (Fin.le_def.mpr (Nat.sub_le t.val 1))
  exact ⟨hmono, Nat.lt_succ_self (q.τ t)⟩

/-- Shifting `q.τ t` right by `1` leaves every input `y ≠ q.τ t` in its original cluster. -/
theorem shiftRightAt_apply_ne (q : ThresholdQuantizer N M) [NeZero M] (t : Fin (M + 1))
    (ht0 : 0 < t.val) (htM : t.val < M)
    (h : q.τ t < q.τ ⟨t.val + 1, by omega⟩) {y : Fin N} (hy : y.val ≠ q.τ t) :
    (q.shiftRightAt t ht0 htM h).apply y = q.apply y := by
  have hq' : ∀ x, (q.shiftRightAt t ht0 htM h).τ x = if x = t then q.τ t + 1 else q.τ x :=
    fun _ ↦ rfl
  rw [(q.shiftRightAt t ht0 htM h).apply_eq_iff, hq', hq']
  let k : Fin M := q.apply y
  have hk1 : q.τ k.castSucc ≤ y.val := (q.apply_spec y).1
  have hk2 : y.val < q.τ k.succ := (q.apply_spec y).2
  change (if k.castSucc = t then q.τ t + 1 else q.τ k.castSucc) ≤ y.val ∧
    y.val < if k.succ = t then q.τ t + 1 else q.τ k.succ
  split_ifs with hcast hsucc hsucc'
  · have : k.castSucc = k.succ := hcast.trans hsucc.symm
    rw [Fin.ext_iff] at this
    simp at this
  · have hge : q.τ t ≤ y.val := hcast ▸ hk1
    exact ⟨by omega, hk2⟩
  · exact ⟨hk1, lt_of_lt_of_le (hsucc' ▸ hk2) (Nat.le_succ _)⟩
  · exact ⟨hk1, hk2⟩

/-- Complete pointwise characterization of `(q.shiftRightAt t ht0 htM h).apply`. -/
theorem shiftRightAt_apply (q : ThresholdQuantizer N M) [NeZero M] (t : Fin (M + 1))
    (ht0 : 0 < t.val) (htM : t.val < M)
    (h : q.τ t < q.τ ⟨t.val + 1, by omega⟩) (y : Fin N) :
    (q.shiftRightAt t ht0 htM h).apply y =
      if y.val = q.τ t then ⟨t.val - 1, by omega⟩ else q.apply y := by
  split_ifs with hy
  · have hy_eq : y = ⟨q.τ t, by have := q.τ_le ⟨t.val + 1, by omega⟩; omega⟩ := Fin.ext hy
    rw [hy_eq]
    exact q.shiftRightAt_apply_boundary t ht0 htM h
  · exact q.shiftRightAt_apply_ne t ht0 htM h hy

/-- Symmetric pair shift moving the left-half threshold `q.τ t` (`0 < 2 * t < M`) left by `1`
and its reflected partner `q.τ (M - t)` right by `1`. -/
def symShiftLeft (q : ThresholdQuantizer N M) (hsymm : q.IsSymmetric)
    (t : Fin (M + 1)) (ht0 : 0 < t.val) (ht_half : 2 * t.val < M)
    (h : q.τ ⟨t.val - 1, by omega⟩ < q.τ t) : ThresholdQuantizer N M :=
  (q.shiftLeftAt t ht0 (by omega) h).shiftRightAt
    ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ (by dsimp; omega) (by dsimp; omega) (by
      have hne1 : (⟨M - t.val, Nat.sub_lt_succ M t.val⟩ : Fin (M + 1)) ≠ t := by
        simp [Fin.ext_iff]; omega
      have hne2 : (⟨(M - t.val) + 1, by omega⟩ : Fin (M + 1)) ≠ t := by
        simp [Fin.ext_iff]; omega
      simp only [shiftLeftAt_τ, hne1, hne2, ↓reduceIte]
      have hs1 := hsymm t
      have hs2 := hsymm ⟨t.val - 1, by omega⟩
      have heq2 : (⟨M - (t.val - 1), Nat.sub_lt_succ M (t.val - 1)⟩ : Fin (M + 1)) =
          ⟨(M - t.val) + 1, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      rw [heq2] at hs2
      omega)

/-- Threshold evaluation lemma for `ThresholdQuantizer.symShiftLeft`. -/
@[simp]
theorem symShiftLeft_τ (q : ThresholdQuantizer N M) (hsymm : q.IsSymmetric)
    (t : Fin (M + 1)) (ht0 : 0 < t.val) (ht_half : 2 * t.val < M)
    (h : q.τ ⟨t.val - 1, by omega⟩ < q.τ t) (k : Fin (M + 1)) :
    (q.symShiftLeft hsymm t ht0 ht_half h).τ k =
      if k = ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ then
        q.τ ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ + 1
      else if k = t then q.τ t - 1 else q.τ k := by
  let t' : Fin (M + 1) := ⟨M - t.val, Nat.sub_lt_succ M t.val⟩
  have hne : t' ≠ t := by simp [t', Fin.ext_iff]; omega
  rw [symShiftLeft, shiftRightAt_τ, shiftLeftAt_τ]
  by_cases h1 : k = t'
  · subst h1; simp [t', hne]
  · by_cases h2 : k = t
    · subst h2; simp [t', h1]
    · simp [t', h1, h2]

private lemma isSymmetric_of_pair_shift {N M : ℕ} (q q' : ThresholdQuantizer N M)
    (hsymm : q.IsSymmetric) (t : Fin (M + 1))
    (h1 : q'.τ t + q'.τ ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ = N)
    (hother : ∀ k : Fin (M + 1), k ≠ t → k.val ≠ M - t.val → q'.τ k = q.τ k) :
    q'.IsSymmetric := by
  intro k
  have hk_le : k.val ≤ M := Nat.lt_succ_iff.mp k.isLt
  let t' : Fin (M + 1) := ⟨M - t.val, Nat.sub_lt_succ M t.val⟩
  let k' : Fin (M + 1) := ⟨M - k.val, Nat.sub_lt_succ M k.val⟩
  change q'.τ k + q'.τ k' = N
  by_cases hkt : k = t
  · subst hkt; exact h1
  · by_cases hkt' : k.val = M - t.val
    · have hk_eq : k = t' := Fin.ext hkt'
      have hk'_eq : k' = t := Fin.ext (by simp [k']; omega)
      rw [hk_eq, hk'_eq, add_comm]
      exact h1
    · have hk't : k' ≠ t := fun h ↦ hkt' (by
        have := congrArg Fin.val h; simp [k'] at this; omega)
      have hk't' : k'.val ≠ M - t.val := fun h ↦ hkt (Fin.ext (by simp [k'] at h; omega))
      rw [hother k hkt hkt', hother k' hk't hk't']
      exact hsymm k

/-- The symmetric left pair shift preserves `ThresholdQuantizer.IsSymmetric`. -/
theorem isSymmetric_symShiftLeft (q : ThresholdQuantizer N M) (hsymm : q.IsSymmetric)
    (t : Fin (M + 1)) (ht0 : 0 < t.val) (ht_half : 2 * t.val < M)
    (h : q.τ ⟨t.val - 1, by omega⟩ < q.τ t) :
    (q.symShiftLeft hsymm t ht0 ht_half h).IsSymmetric := by
  refine isSymmetric_of_pair_shift q _ hsymm t ?_ fun k hkt hkt' ↦ ?_
  · have hne : t ≠ ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ := by simp [Fin.ext_iff]; omega
    have hsymm_t := hsymm t
    simp only [symShiftLeft_τ, hne, ↓reduceIte]
    omega
  · have hne' : k ≠ ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ := fun heq ↦
      hkt' (congrArg Fin.val heq)
    simp only [symShiftLeft_τ, hne', hkt, ↓reduceIte]

/-- Pointwise evaluation formula for `ThresholdQuantizer.symShiftLeft`, showing that it moves
`q.τ t - 1` into cluster `t` and `q.τ (M - t)` into cluster `M - t - 1` while fixing all
other inputs. -/
theorem symShiftLeft_apply (q : ThresholdQuantizer N M) [NeZero M] (hsymm : q.IsSymmetric)
    (t : Fin (M + 1)) (ht0 : 0 < t.val) (ht_half : 2 * t.val < M)
    (h : q.τ ⟨t.val - 1, by omega⟩ < q.τ t) (y : Fin N) :
    (q.symShiftLeft hsymm t ht0 ht_half h).apply y =
      if y.val = q.τ ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ then
        ⟨M - t.val - 1, by omega⟩
      else if y.val = q.τ t - 1 then ⟨t.val, by omega⟩
      else q.apply y := by
  have hne : (⟨M - t.val, Nat.sub_lt_succ M t.val⟩ : Fin (M + 1)) ≠ t := by
    simp [Fin.ext_iff]; omega
  dsimp only [symShiftLeft]
  rw [shiftRightAt_apply, shiftLeftAt_apply, shiftLeftAt_τ]
  simp [hne]

/-- Symmetric pair shift moving the left-half threshold `q.τ t` (`0 < 2 * t < M`) right by `1`
and its reflected partner `q.τ (M - t)` left by `1`. -/
def symShiftRight (q : ThresholdQuantizer N M) (hsymm : q.IsSymmetric)
    (t : Fin (M + 1)) (ht0 : 0 < t.val) (ht_half : 2 * t.val < M)
    (h : q.τ t < q.τ ⟨t.val + 1, by omega⟩)
    (hmid : 2 * t.val + 1 = M → q.τ t + 1 < q.τ ⟨t.val + 1, by omega⟩) :
    ThresholdQuantizer N M :=
  (q.shiftRightAt t ht0 (by omega) h).shiftLeftAt
    ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ (by dsimp; omega) (by dsimp; omega) (by
      have hne1 : (⟨M - t.val, Nat.sub_lt_succ M t.val⟩ : Fin (M + 1)) ≠ t := by
        simp [Fin.ext_iff]; omega
      simp only [shiftRightAt_τ, hne1, ↓reduceIte]
      split_ifs with hprev
      · rw [Fin.ext_iff] at hprev
        have heq : (⟨t.val + 1, by omega⟩ : Fin (M + 1)) =
            ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ := Fin.ext (by simp; dsimp at hprev; omega)
        rw [← heq]
        exact hmid (by dsimp at hprev; omega)
      · have hs1 := hsymm t
        have hs2 := hsymm ⟨t.val + 1, by omega⟩
        have heq2 : (⟨M - (t.val + 1), Nat.sub_lt_succ M (t.val + 1)⟩ : Fin (M + 1)) =
            ⟨(M - t.val) - 1, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        rw [heq2] at hs2
        omega)

/-- Threshold evaluation lemma for `ThresholdQuantizer.symShiftRight`. -/
@[simp]
theorem symShiftRight_τ (q : ThresholdQuantizer N M) (hsymm : q.IsSymmetric)
    (t : Fin (M + 1)) (ht0 : 0 < t.val) (ht_half : 2 * t.val < M)
    (h : q.τ t < q.τ ⟨t.val + 1, by omega⟩)
    (hmid : 2 * t.val + 1 = M → q.τ t + 1 < q.τ ⟨t.val + 1, by omega⟩) (k : Fin (M + 1)) :
    (q.symShiftRight hsymm t ht0 ht_half h hmid).τ k =
      if k = ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ then
        q.τ ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ - 1
      else if k = t then q.τ t + 1 else q.τ k := by
  let t' : Fin (M + 1) := ⟨M - t.val, Nat.sub_lt_succ M t.val⟩
  have hne : t' ≠ t := by simp [t', Fin.ext_iff]; omega
  rw [symShiftRight, shiftLeftAt_τ, shiftRightAt_τ]
  by_cases h1 : k = t'
  · subst h1; simp [t', hne]
  · by_cases h2 : k = t
    · subst h2; simp [t', h1]
    · simp [t', h1, h2]

/-- The symmetric right pair shift preserves `ThresholdQuantizer.IsSymmetric`. -/
theorem isSymmetric_symShiftRight (q : ThresholdQuantizer N M) (hsymm : q.IsSymmetric)
    (t : Fin (M + 1)) (ht0 : 0 < t.val) (ht_half : 2 * t.val < M)
    (h : q.τ t < q.τ ⟨t.val + 1, by omega⟩)
    (hmid : 2 * t.val + 1 = M → q.τ t + 1 < q.τ ⟨t.val + 1, by omega⟩) :
    (q.symShiftRight hsymm t ht0 ht_half h hmid).IsSymmetric := by
  refine isSymmetric_of_pair_shift q _ hsymm t ?_ fun k hkt hkt' ↦ ?_
  · have hne : t ≠ ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ := by simp [Fin.ext_iff]; omega
    have hs1 := hsymm t
    have hs2 := hsymm ⟨t.val + 1, by omega⟩
    have hle : q.τ ⟨M - (t.val + 1), Nat.sub_lt_succ M (t.val + 1)⟩ ≤
        q.τ ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ :=
      q.monotone (Fin.le_def.mpr (by dsimp; omega))
    simp only [symShiftRight_τ, hne, ↓reduceIte]
    omega
  · have hne' : k ≠ ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ := fun heq ↦
      hkt' (congrArg Fin.val heq)
    simp only [symShiftRight_τ, hne', hkt, ↓reduceIte]

/-- Pointwise evaluation formula for `ThresholdQuantizer.symShiftRight`, showing that it moves
`q.τ (M - t) - 1` into cluster `M - t` and `q.τ t` into cluster `t - 1` while fixing all
other inputs. -/
theorem symShiftRight_apply (q : ThresholdQuantizer N M) [NeZero M] (hsymm : q.IsSymmetric)
    (t : Fin (M + 1)) (ht0 : 0 < t.val) (ht_half : 2 * t.val < M)
    (h : q.τ t < q.τ ⟨t.val + 1, by omega⟩)
    (hmid : 2 * t.val + 1 = M → q.τ t + 1 < q.τ ⟨t.val + 1, by omega⟩) (y : Fin N) :
    (q.symShiftRight hsymm t ht0 ht_half h hmid).apply y =
      if y.val = q.τ ⟨M - t.val, Nat.sub_lt_succ M t.val⟩ - 1 then
        ⟨M - t.val, by omega⟩
      else if y.val = q.τ t then ⟨t.val - 1, by omega⟩
      else q.apply y := by
  have hne : (⟨M - t.val, Nat.sub_lt_succ M t.val⟩ : Fin (M + 1)) ≠ t := by
    simp [Fin.ext_iff]; omega
  dsimp only [symShiftRight]
  rw [shiftLeftAt_apply, shiftRightAt_apply, shiftRightAt_τ]
  simp [hne]

end Shifts

end ThresholdQuantizer

end PaperLib.InformationTheory

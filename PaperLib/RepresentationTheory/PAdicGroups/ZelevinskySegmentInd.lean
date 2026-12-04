module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bernstein--Zelevinsky Segment Induction and Generic Classification for $\mathrm{GL}_n(E_v)$

Over a non-archimedean local field $E_v$ with residue cardinality $q_v \ge 2$, the irreducible
generic and tempered smooth representations of $\mathrm{GL}_n(E_v)$ are parametrized by generalized
Steinberg segments $\Delta = \mathrm{St}_b(\sigma)$ along consecutive unramified twists of unitary
supercuspidal representations $\sigma$ of $\mathrm{GL}_d(E_v)$, combined via normalized parabolic
induction $\Delta_1 \times \cdots \times \Delta_r$ under Zelevinsky's linking criterion.

## Main declarations

* Segments and duality: `CuspidalSegment`, `termTwist`, `centerTwist`, `segGLRank`, `IsProperSeg`,
  `IsTemperedSeg`, `dualSeg`, `segTwistFinset`, `dualSeg_dualSeg`, `sum_segTwistFinset`,
  `isTemperedSeg_iff_twist_sum_zero`.
* Linking and link merging: `SameCuspCoset`, `PrecedesSeg`, `AreLinked`, `mergedUnionSeg`,
  `mergedInterSeg`, `precedesSeg_dualSeg_iff`, `not_areLinked_of_center_zero`,
  `merged_segGLRank_conservation`, `lt_merged_segQuadMoment`, `lt_merged_segCubicMoment`.
* Parabolic induction and classification: `ParabolicSegmentInd`, `indGLRank`, `centralTwistSum`,
  `IsAdmissibleInd`, `IsUnlinkedInd`, `IsStandardOrdered`, `IsGenericIrreducibleInd`,
  `IsTemperedGenericInd`, `segCharPoly`, `indCharPoly`, `whittakerMult`,
  `whittakerMult_eq_one_of_admissible`, `linked_has_nontrivial_subquotient`,
  `isGenericIrreducible_of_tempered`, `tempered_multiplicity_recovery`,
  `tempered_perm_of_indCharPoly_eq`.
* Ground constructions and sharpness: `steinbergSegGL2`, `steinbergSegGL3`, `cuspDepthTwoGL2`,
  `linkedLeftSeg`, `linkedRightSeg`, `temperedGL4Ind`, `temperedGL6Ind`, `reducibleLinkedGL2Ind`,
  `nontemperedUnlinkedGL4Ind`, `degenerateQOneGL2Ind`.

## References

* I. N. Bernstein and A. V. Zelevinsky (1977), *Induced representations of reductive
  $\mathfrak{p}$-adic groups. I*, Ann. Sci. École Norm. Sup. (4) 10, 441--472.
* A. V. Zelevinsky (1980), *Induced representations of reductive $\mathfrak{p}$-adic groups. II.
  On irreducible representations of $\mathrm{GL}(n)$*, Ann. Sci. École Norm. Sup. (4) 13, 165--210,
  Theorem 6.1 and Theorem 9.7.
* C. J. Bushnell and G. Henniart (2006), *The Local Langlands Conjecture for $\mathrm{GL}(2)$*,
  Grundlehren der mathematischen Wissenschaften, vol. 335, Springer.
-/

@[expose] public section

namespace RepresentationTheory.PAdicGroups.ZelevinskySegmentInd

/-! ### Generalized Steinberg segments and twist support -/

/-- A generalized Steinberg cuspidal segment $\Delta = \mathrm{St}_b(\sigma|\det|_v^e)$ over a
non-archimedean local field $E_v$, recording the unitary supercuspidal inertial line
`cuspLine`, supercuspidal rank $d = \mathrm{cuspRank}$, segment length $b = \mathrm{segLen}$,
and initial rational determinant-twist exponent $e = \mathrm{initTwist}$. -/
structure CuspidalSegment where
  /-- Identifier of the basepoint unitary supercuspidal equivalence class $\sigma$. -/
  cuspLine : ℕ
  /-- General linear rank $d$ of the underlying supercuspidal representation $\sigma$. -/
  cuspRank : ℕ
  /-- Number $b$ of consecutive unit-spaced determinant twists in the segment. -/
  segLen : ℕ
  /-- Initial unramified determinant-twist exponent $e \in \mathbb{Q}$. -/
  initTwist : ℚ
private theorem cuspidalSegment_ext {s₁ s₂ : CuspidalSegment}
    (hline : s₁.cuspLine = s₂.cuspLine) (hrank : s₁.cuspRank = s₂.cuspRank)
    (hlen : s₁.segLen = s₂.segLen) (hinit : s₁.initTwist = s₂.initTwist) : s₁ = s₂ := by
  cases s₁
  cases s₂
  simp only [CuspidalSegment.mk.injEq] at *
  exact ⟨hline, hrank, hlen, hinit⟩
/-- Terminal unramified determinant-twist exponent $e + (b - 1) \in \mathbb{Q}$ of a segment. -/
def termTwist (s : CuspidalSegment) : ℚ := s.initTwist + ((s.segLen : ℚ) - 1)
/-- Central unramified determinant-twist exponent $e + (b - 1) / 2 \in \mathbb{Q}$ of a segment. -/
def centerTwist (s : CuspidalSegment) : ℚ := s.initTwist + ((s.segLen : ℚ) - 1) / 2
/-- Ambient general linear rank $b \cdot d$ of $\mathrm{St}_b(\sigma)$ on $\mathrm{GL}_{bd}$. -/
def segGLRank (s : CuspidalSegment) : ℕ := s.segLen * s.cuspRank
/-- A segment is proper when both its supercuspidal rank $d$ and length $b$ are positive. -/
def IsProperSeg (s : CuspidalSegment) : Prop := 1 ≤ s.cuspRank ∧ 1 ≤ s.segLen
/-- A cuspidal segment is tempered when it is proper and its central twist exponent vanishes. -/
def IsTemperedSeg (s : CuspidalSegment) : Prop := IsProperSeg s ∧ centerTwist s = 0
/-- Contragredient segment $\Delta^\vee$ reflecting $[e, e + b - 1]$ to $[-(e + b - 1), -e]$. -/
def dualSeg (s : CuspidalSegment) : CuspidalSegment where
  cuspLine := s.cuspLine
  cuspRank := s.cuspRank
  segLen := s.segLen
  initTwist := -termTwist s
/-- Finite set $\{e + k \mid 0 \le k < b\} \subset \mathbb{Q}$ of twist exponents in a segment. -/
def segTwistFinset (s : CuspidalSegment) : Finset ℚ :=
  (Finset.range s.segLen).image (fun k : ℕ => s.initTwist + (k : ℚ))
/-- Positive ambient general linear rank $b d \ge 1$ implies segment validity. -/
theorem isProperSeg_of_pos_segGLRank {s : CuspidalSegment} (hr : 1 ≤ segGLRank s) :
    IsProperSeg s :=
  ⟨Nat.pos_of_ne_zero fun h => by simp [segGLRank, h] at hr,
    Nat.pos_of_ne_zero fun h => by simp [segGLRank, h] at hr⟩
/-- The central twist exponent is the arithmetic midpoint of the initial and terminal twists. -/
theorem centerTwist_eq_midpoint (s : CuspidalSegment) :
    centerTwist s = (s.initTwist + termTwist s) / 2 := by
  unfold termTwist centerTwist
  ring
/-- Contragredient duality on cuspidal segments is an exact involution. -/
@[scoped simp]
theorem dualSeg_dualSeg (s : CuspidalSegment) : dualSeg (dualSeg s) = s := by
  refine cuspidalSegment_ext rfl rfl rfl ?_
  simp only [dualSeg, termTwist]
  ring
/-- The terminal twist of the contragredient segment is the negated initial twist. -/
@[scoped simp]
theorem termTwist_dualSeg (s : CuspidalSegment) : termTwist (dualSeg s) = -s.initTwist := by
  simp only [dualSeg, termTwist]
  ring
/-- Contragredient duality negates the central twist exponent. -/
@[scoped simp]
theorem centerTwist_dualSeg (s : CuspidalSegment) : centerTwist (dualSeg s) = -centerTwist s := by
  simp only [centerTwist, dualSeg, termTwist]
  ring
/-- Contragredient duality preserves the ambient general linear group rank. -/
@[scoped simp]
theorem segGLRank_dualSeg (s : CuspidalSegment) : segGLRank (dualSeg s) = segGLRank s := rfl
/-- The contragredient of a tempered segment is tempered. -/
theorem isTemperedSeg_dualSeg {s : CuspidalSegment} (hs : IsTemperedSeg s) :
    IsTemperedSeg (dualSeg s) :=
  ⟨hs.1, by rw [centerTwist_dualSeg, hs.2, neg_zero]⟩
/-- A cuspidal segment is fixed by twist reflection if and only if its central twist vanishes. -/
theorem dualSeg_eq_self_iff (s : CuspidalSegment) : dualSeg s = s ↔ centerTwist s = 0 := by
  refine ⟨fun h => ?_, fun hc => cuspidalSegment_ext rfl rfl rfl ?_⟩
  · have hc : centerTwist (dualSeg s) = centerTwist s := congrArg centerTwist h
    rw [centerTwist_dualSeg] at hc
    linarith
  · simp only [dualSeg, termTwist]
    linarith [show s.initTwist + ((s.segLen : ℚ) - 1) / 2 = 0 from hc]
private theorem shift_natCast_injective (e : ℚ) :
    Function.Injective (fun k : ℕ => e + (k : ℚ)) :=
  fun k₁ k₂ (h : e + (k₁ : ℚ) = e + (k₂ : ℚ)) => Nat.cast_injective (add_left_cancel h)
/-- The cardinality of the twist support of a segment equals its segment length. -/
@[scoped simp]
theorem card_segTwistFinset (s : CuspidalSegment) : (segTwistFinset s).card = s.segLen :=
  (Finset.card_image_of_injective _ (shift_natCast_injective s.initTwist)).trans
    (Finset.card_range s.segLen)
/-- Membership in `segTwistFinset` corresponds to integer-step offsets below `segLen`. -/
theorem mem_segTwistFinset_iff (s : CuspidalSegment) (x : ℚ) :
    x ∈ segTwistFinset s ↔ ∃ k : ℕ, k < s.segLen ∧ s.initTwist + (k : ℚ) = x := by
  unfold segTwistFinset
  simp only [Finset.mem_image, Finset.mem_range]
/-- For every valid segment, both endpoint twists belong to `segTwistFinset`. -/
theorem endpoints_mem_segTwistFinset {s : CuspidalSegment} (hs : IsProperSeg s) :
    s.initTwist ∈ segTwistFinset s ∧ termTwist s ∈ segTwistFinset s := by
  rw [mem_segTwistFinset_iff, mem_segTwistFinset_iff]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs.2)
  refine ⟨⟨0, hs.2, by simp⟩, ⟨k, hk ▸ Nat.lt_succ_self k, ?_⟩⟩
  unfold termTwist
  rw [hk]
  push_cast
  ring
private theorem mem_segTwistFinset_neg_dual {s : CuspidalSegment} {x : ℚ}
    (hx : x ∈ segTwistFinset s) : -x ∈ segTwistFinset (dualSeg s) := by
  rw [mem_segTwistFinset_iff] at hx ⊢
  rcases hx with ⟨k, hk, rfl⟩
  obtain ⟨j, hj⟩ := Nat.le.dest (Nat.succ_le_of_lt hk)
  refine ⟨j, ?_, ?_⟩
  · change j < s.segLen
    rw [← hj, add_comm (k + 1) j]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos k)
  · change -termTwist s + (j : ℚ) = -(s.initTwist + (k : ℚ))
    unfold termTwist
    rw [← hj]
    push_cast
    ring
/-- Twist support of the contragredient segment reflects twist exponents by negation. -/
theorem neg_mem_segTwistFinset_dualSeg_iff (s : CuspidalSegment) (x : ℚ) :
    -x ∈ segTwistFinset (dualSeg s) ↔ x ∈ segTwistFinset s := by
  refine ⟨fun hx => ?_, mem_segTwistFinset_neg_dual⟩
  have h2 : -(-x) ∈ segTwistFinset (dualSeg (dualSeg s)) := mem_segTwistFinset_neg_dual hx
  rwa [neg_neg, dualSeg_dualSeg] at h2
private theorem sum_range_arith_shift (e : ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (e + (k : ℚ))) = (n : ℚ) * (e + ((n : ℚ) - 1) / 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring
/-- Gauss arithmetic progression formula for the sum of all twist exponents in a segment. -/
theorem sum_segTwistFinset (s : CuspidalSegment) :
    (∑ x ∈ segTwistFinset s, x) = (s.segLen : ℚ) * centerTwist s := by
  unfold segTwistFinset centerTwist
  rw [Finset.sum_image (shift_natCast_injective s.initTwist).injOn]
  exact sum_range_arith_shift s.initTwist s.segLen
/-- For a valid cuspidal segment, vanishing of `centerTwist` is equivalent to vanishing of the sum
of all twist exponents in `segTwistFinset`. -/
theorem isTemperedSeg_iff_twist_sum_zero {s : CuspidalSegment} (hs : IsProperSeg s) :
    centerTwist s = 0 ↔ (∑ x ∈ segTwistFinset s, x) = 0 := by
  rw [sum_segTwistFinset]
  have hpos : (1 : ℚ) ≤ (s.segLen : ℚ) := by exact_mod_cast hs.2
  have hne : (s.segLen : ℚ) ≠ 0 := by linarith
  exact ⟨fun hc => by rw [hc, mul_zero], fun hsum => (mul_eq_zero.mp hsum).resolve_left hne⟩
/-- The initial twist of a tempered segment of length $b$ equals $-(b - 1) / 2$. -/
theorem temperedSeg_initTwist_eq {s : CuspidalSegment} (hs : IsTemperedSeg s) :
    s.initTwist = -(((s.segLen : ℚ) - 1) / 2) := by
  have hc : centerTwist s = 0 := hs.2
  unfold centerTwist at hc
  linarith

/-! ### Zelevinsky segment linking, tempered unlinkedness, and elementary link merging -/

/-- Two cuspidal segments lie in the same supercuspidal $\mathbb{Z}$-coset when they share the same
inertial line, the same supercuspidal rank, and integer-spaced initial twists. -/
def SameCuspCoset (s₁ s₂ : CuspidalSegment) : Prop :=
  s₁.cuspLine = s₂.cuspLine ∧ s₁.cuspRank = s₂.cuspRank ∧
    ∃ m : ℤ, s₂.initTwist - s₁.initTwist = (m : ℚ)
/-- Zelevinsky's directed precedence relation $\Delta_1 \prec \Delta_2$ on a common supercuspidal
$\mathbb{Z}$-coset: $e_1 < e_2$, $t_1 < t_2$, and $e_2 \le t_1 + 1$. -/
def PrecedesSeg (s₁ s₂ : CuspidalSegment) : Prop :=
  SameCuspCoset s₁ s₂ ∧ s₁.initTwist < s₂.initTwist ∧
    termTwist s₁ < termTwist s₂ ∧ s₂.initTwist ≤ termTwist s₁ + 1
/-- Two cuspidal segments are linked in Zelevinsky's sense when one precedes the other. -/
def AreLinked (s₁ s₂ : CuspidalSegment) : Prop := PrecedesSeg s₁ s₂ ∨ PrecedesSeg s₂ s₁
/-- Elementary merged union segment $\Delta_1 \cup \Delta_2$ for a directed link $\Delta_1 \prec
\Delta_2$, covering from $e_1$ continuously through $t_2$. -/
def mergedUnionSeg (s₁ s₂ : CuspidalSegment) : CuspidalSegment where
  cuspLine := s₁.cuspLine
  cuspRank := s₁.cuspRank
  segLen := (termTwist s₂ - s₁.initTwist + 1).num.toNat
  initTwist := s₁.initTwist
/-- Elementary overlap intersection segment $\Delta_1 \cap \Delta_2$ for a directed link $\Delta_1
\prec \Delta_2$, covering from $e_2$ through $t_1$ (length $0$ when juxtaposed). -/
def mergedInterSeg (s₁ s₂ : CuspidalSegment) : CuspidalSegment where
  cuspLine := s₁.cuspLine
  cuspRank := s₁.cuspRank
  segLen := (termTwist s₁ - s₂.initTwist + 1).num.toNat
  initTwist := s₂.initTwist
/-- Quadratic segment-length moment $b^2 \in \mathbb{Q}$ increasing strictly under link merging. -/
def segQuadMoment (s : CuspidalSegment) : ℚ := (s.segLen : ℚ) ^ 2
/-- Cubic within-segment dispersion moment $b^3 - b \in \mathbb{Q}$. -/
def segCubicMoment (s : CuspidalSegment) : ℚ := (s.segLen : ℚ) ^ 3 - (s.segLen : ℚ)
/-- Equivalence-relation laws (reflexivity, symmetry, transitivity) for `SameCuspCoset`. -/
theorem sameCuspCoset_equiv (s₁ s₂ s₃ : CuspidalSegment) :
    SameCuspCoset s₁ s₁ ∧ (SameCuspCoset s₁ s₂ → SameCuspCoset s₂ s₁) ∧
      (SameCuspCoset s₁ s₂ → SameCuspCoset s₂ s₃ → SameCuspCoset s₁ s₃) := by
  refine ⟨⟨rfl, rfl, ⟨0, by simp⟩⟩, ?_, ?_⟩
  · rintro ⟨hl, hr, ⟨m, hm⟩⟩
    refine ⟨hl.symm, hr.symm, ⟨-m, ?_⟩⟩
    push_cast
    linarith
  · rintro ⟨hl₁, hr₁, ⟨m₁, hm₁⟩⟩ ⟨hl₂, hr₂, ⟨m₂, hm₂⟩⟩
    refine ⟨hl₁.trans hl₂, hr₁.trans hr₂, ⟨m₁ + m₂, ?_⟩⟩
    push_cast
    linarith
/-- Irreflexivity of Zelevinsky's directed segment precedence relation. -/
theorem not_precedesSeg_self (s : CuspidalSegment) : ¬ PrecedesSeg s s :=
  fun h => lt_irrefl s.initTwist h.2.1
/-- Every directed Zelevinsky link $\Delta_1 \prec \Delta_2$ strictly increases `centerTwist`. -/
theorem centerTwist_lt_of_precedesSeg {s₁ s₂ : CuspidalSegment} (h : PrecedesSeg s₁ s₂) :
    centerTwist s₁ < centerTwist s₂ := by
  rw [centerTwist_eq_midpoint s₁, centerTwist_eq_midpoint s₂]
  linarith [h.2.1, h.2.2.1]
/-- Asymmetry of Zelevinsky's directed segment precedence relation. -/
theorem not_precedesSeg_symm {s₁ s₂ : CuspidalSegment} (h : PrecedesSeg s₁ s₂) :
    ¬ PrecedesSeg s₂ s₁ := fun h' => lt_asymm h.2.1 h'.2.1
/-- Symmetry of Zelevinsky's segment linking relation. -/
theorem areLinked_comm (s₁ s₂ : CuspidalSegment) : AreLinked s₁ s₂ ↔ AreLinked s₂ s₁ := or_comm
private theorem precedesSeg_dualSeg_of {s₁ s₂ : CuspidalSegment} (h : PrecedesSeg s₂ s₁) :
    PrecedesSeg (dualSeg s₁) (dualSeg s₂) := by
  rcases h with ⟨⟨hl, hr, ⟨m, hm⟩⟩, hinit, hterm, hstep⟩
  have hstep' : (dualSeg s₂).initTwist ≤ termTwist (dualSeg s₁) + 1 := by
    rw [termTwist_dualSeg]
    change -termTwist s₂ ≤ -s₁.initTwist + 1
    linarith
  have hterm' : termTwist (dualSeg s₁) < termTwist (dualSeg s₂) := by
    rw [termTwist_dualSeg, termTwist_dualSeg]
    exact neg_lt_neg hinit
  refine ⟨⟨hl.symm, hr.symm, ⟨m + (s₁.segLen : ℤ) - (s₂.segLen : ℤ), ?_⟩⟩,
    neg_lt_neg hterm, hterm', hstep'⟩
  change -termTwist s₂ - -termTwist s₁ = _
  unfold termTwist
  push_cast
  linarith
/-- Contragredient duality reverses Zelevinsky's directed segment precedence relation. -/
theorem precedesSeg_dualSeg_iff (s₁ s₂ : CuspidalSegment) :
    PrecedesSeg (dualSeg s₁) (dualSeg s₂) ↔ PrecedesSeg s₂ s₁ := by
  refine ⟨fun h => ?_, precedesSeg_dualSeg_of⟩
  have hd : PrecedesSeg (dualSeg (dualSeg s₂)) (dualSeg (dualSeg s₁)) := precedesSeg_dualSeg_of h
  rwa [dualSeg_dualSeg, dualSeg_dualSeg] at hd
/-- Contragredient duality preserves Zelevinsky's symmetric linking relation. -/
theorem areLinked_dualSeg_iff (s₁ s₂ : CuspidalSegment) :
    AreLinked (dualSeg s₁) (dualSeg s₂) ↔ AreLinked s₁ s₂ := by
  unfold AreLinked
  rw [precedesSeg_dualSeg_iff, precedesSeg_dualSeg_iff, or_comm]
/-- Zelevinsky's Tempered Unlinkedness (directed form): two segments with vanishing central twist
cannot satisfy $\Delta_1 \prec \Delta_2$. -/
theorem not_precedesSeg_of_center_zero {s₁ s₂ : CuspidalSegment}
    (h₁ : centerTwist s₁ = 0) (h₂ : centerTwist s₂ = 0) : ¬ PrecedesSeg s₁ s₂ := by
  intro h
  linarith [centerTwist_lt_of_precedesSeg h]
/-- Zelevinsky's Tempered Unlinkedness Theorem: any two segments with vanishing central twist
exponents are unlinked. -/
theorem not_areLinked_of_center_zero {s₁ s₂ : CuspidalSegment}
    (h₁ : centerTwist s₁ = 0) (h₂ : centerTwist s₂ = 0) : ¬ AreLinked s₁ s₂ := by
  rintro (h | h)
  · exact not_precedesSeg_of_center_zero h₁ h₂ h
  · exact not_precedesSeg_of_center_zero h₂ h₁ h
/-- Any two tempered cuspidal segments are mutually unlinked. -/
theorem not_areLinked_of_isTemperedSeg {s₁ s₂ : CuspidalSegment}
    (h₁ : IsTemperedSeg s₁) (h₂ : IsTemperedSeg s₂) : ¬ AreLinked s₁ s₂ :=
  not_areLinked_of_center_zero h₁.2 h₂.2
private theorem rat_int_toNat_spec {q : ℚ} {z : ℤ} (hq : q = (z : ℚ)) (hz : (0 : ℚ) ≤ q) :
    (q.num.toNat : ℤ) = z ∧ (q.num.toNat : ℚ) = q := by
  have hz0 : 0 ≤ z := by
    rw [hq] at hz
    exact_mod_cast hz
  have hcast : (q.num.toNat : ℤ) = z := by
    rw [hq, Rat.num_intCast]
    exact Int.toNat_of_nonneg hz0
  have hq_cast : (q.num.toNat : ℚ) = (z : ℚ) := by exact_mod_cast hcast
  exact ⟨hcast, hq_cast.trans hq.symm⟩
private theorem rat_pos_int_toNat {q : ℚ} {z : ℤ} (hq : q = (z : ℚ)) (hp : (0 : ℚ) < q) :
    1 ≤ q.num.toNat ∧ (q.num.toNat : ℚ) = q := by
  have hsp := rat_int_toNat_spec hq (le_of_lt hp)
  have hz_pos : (0 : ℤ) < z := by
    rw [hq] at hp
    exact_mod_cast hp
  have h1 : 1 ≤ q.num.toNat := by
    have hz1 : (1 : ℤ) ≤ (q.num.toNat : ℤ) := hsp.1.symm ▸ hz_pos
    exact_mod_cast hz1
  exact ⟨h1, hsp.2⟩
private def linkShiftNat (s₁ s₂ : CuspidalSegment) : ℕ := (s₂.initTwist - s₁.initTwist).num.toNat
private def linkRightExcNat (s₁ s₂ : CuspidalSegment) : ℕ :=
  (termTwist s₂ - termTwist s₁).num.toNat
private theorem linkShiftNat_spec {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    1 ≤ linkShiftNat s₁ s₂ ∧ s₂.initTwist = s₁.initTwist + (linkShiftNat s₁ s₂ : ℚ) := by
  rcases hp with ⟨⟨_, _, ⟨m, hm⟩⟩, hinit, _, _⟩
  unfold linkShiftNat
  have hsp := rat_pos_int_toNat hm (by linarith)
  exact ⟨hsp.1, by linarith [hsp.2]⟩
private theorem linkRightExcNat_spec {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    1 ≤ linkRightExcNat s₁ s₂ ∧
      termTwist s₂ = termTwist s₁ + (linkRightExcNat s₁ s₂ : ℚ) := by
  rcases hp with ⟨⟨_, _, ⟨m, hm⟩⟩, _, hterm, _⟩
  unfold linkRightExcNat
  have hd_eq : termTwist s₂ - termTwist s₁ = ((m + (s₂.segLen : ℤ) - (s₁.segLen : ℤ) : ℤ) : ℚ) := by
    unfold termTwist
    push_cast
    linarith
  have hsp := rat_pos_int_toNat hd_eq (by linarith)
  exact ⟨hsp.1, by linarith [hsp.2]⟩
private theorem inter_segLen_cast {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    ((mergedInterSeg s₁ s₂).segLen : ℚ) = termTwist s₁ - s₂.initTwist + 1 := by
  rcases hp with ⟨⟨_, _, ⟨m, hm⟩⟩, _, _, hstep⟩
  have hv_eq : termTwist s₁ - s₂.initTwist + 1 = (((s₁.segLen : ℤ) - m : ℤ) : ℚ) := by
    unfold termTwist
    push_cast
    linarith
  exact (rat_int_toNat_spec hv_eq (by linarith)).2
private theorem union_segLen_cast {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    ((mergedUnionSeg s₁ s₂).segLen : ℚ) = termTwist s₂ - s₁.initTwist + 1 := by
  let u : ℕ := (mergedInterSeg s₁ s₂).segLen + linkShiftNat s₁ s₂ + linkRightExcNat s₁ s₂
  have hu_eq : termTwist s₂ - s₁.initTwist + 1 = ((u : ℤ) : ℚ) := by
    unfold u
    push_cast
    linarith [(linkShiftNat_spec hp).2, (linkRightExcNat_spec hp).2, inter_segLen_cast hp]
  exact (rat_int_toNat_spec hu_eq (by linarith [hp.2.1, hp.2.2.1, hp.2.2.2])).2
private theorem left_segLen_decomp {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    s₁.segLen = (mergedInterSeg s₁ s₂).segLen + linkShiftNat s₁ s₂ := by
  refine Nat.cast_injective (R := ℚ) ?_
  have hinter := inter_segLen_cast hp
  unfold termTwist at hinter
  push_cast
  linarith [(linkShiftNat_spec hp).2, hinter]
private theorem right_segLen_decomp {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    s₂.segLen = (mergedInterSeg s₁ s₂).segLen + linkRightExcNat s₁ s₂ := by
  refine Nat.cast_injective (R := ℚ) ?_
  have hexc := (linkRightExcNat_spec hp).2
  have hinter := inter_segLen_cast hp
  unfold termTwist at hexc hinter
  push_cast
  linarith [hexc, hinter]
private theorem union_segLen_decomp {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    (mergedUnionSeg s₁ s₂).segLen =
      (mergedInterSeg s₁ s₂).segLen + linkShiftNat s₁ s₂ + linkRightExcNat s₁ s₂ := by
  refine Nat.cast_injective (R := ℚ) ?_
  push_cast
  linarith [(linkShiftNat_spec hp).2, (linkRightExcNat_spec hp).2,
    inter_segLen_cast hp, union_segLen_cast hp]
/-- For valid linked segments $\Delta_1 \prec \Delta_2$, the merged union segment is valid. -/
theorem isProperSeg_mergedUnionSeg {s₁ s₂ : CuspidalSegment}
    (hv₁ : IsProperSeg s₁) (hp : PrecedesSeg s₁ s₂) : IsProperSeg (mergedUnionSeg s₁ s₂) := by
  refine ⟨hv₁.1, ?_⟩
  rw [union_segLen_decomp hp]
  exact le_trans (linkShiftNat_spec hp).1
    (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
/-- Terminal twist of the merged union segment $\Delta_1 \cup \Delta_2$ equals `termTwist s₂`. -/
theorem termTwist_mergedUnionSeg {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    termTwist (mergedUnionSeg s₁ s₂) = termTwist s₂ := by
  change s₁.initTwist + (((mergedUnionSeg s₁ s₂).segLen : ℚ) - 1) = termTwist s₂
  rw [union_segLen_cast hp]
  ring
/-- Additive segment-length conservation across Zelevinsky elementary link merging. -/
theorem merged_segLen_conservation {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    (mergedUnionSeg s₁ s₂).segLen + (mergedInterSeg s₁ s₂).segLen = s₁.segLen + s₂.segLen := by
  rw [union_segLen_decomp hp, left_segLen_decomp hp, right_segLen_decomp hp]
  ring
/-- General linear rank conservation across Zelevinsky elementary link merging. -/
theorem merged_segGLRank_conservation {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    segGLRank (mergedUnionSeg s₁ s₂) + segGLRank (mergedInterSeg s₁ s₂) =
      segGLRank s₁ + segGLRank s₂ := by
  change (mergedUnionSeg s₁ s₂).segLen * s₁.cuspRank +
      (mergedInterSeg s₁ s₂).segLen * s₁.cuspRank =
    s₁.segLen * s₁.cuspRank + s₂.segLen * s₂.cuspRank
  rw [hp.1.2.1.symm, ← add_mul, ← add_mul, merged_segLen_conservation hp]
/-- Twist support of `mergedUnionSeg s₁ s₂` equals the union of the two linked twist supports. -/
theorem segTwistFinset_mergedUnionSeg {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    segTwistFinset (mergedUnionSeg s₁ s₂) = segTwistFinset s₁ ∪ segTwistFinset s₂ := by
  ext x
  rw [Finset.mem_union, mem_segTwistFinset_iff, mem_segTwistFinset_iff, mem_segTwistFinset_iff]
  have hshift := (linkShiftNat_spec hp).2
  have hinit : (mergedUnionSeg s₁ s₂).initTwist = s₁.initTwist := rfl
  rw [hinit, union_segLen_decomp hp, left_segLen_decomp hp, right_segLen_decomp hp]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases hlt : k < (mergedInterSeg s₁ s₂).segLen + linkShiftNat s₁ s₂
    · exact Or.inl ⟨k, hlt, rfl⟩
    · push Not at hlt
      obtain ⟨j, hj⟩ := Nat.le.dest (le_trans (Nat.le_add_left _ _) hlt)
      refine Or.inr ⟨j, ?_, ?_⟩
      · have hk' : linkShiftNat s₁ s₂ + j <
            linkShiftNat s₁ s₂ + ((mergedInterSeg s₁ s₂).segLen + linkRightExcNat s₁ s₂) := by
          rw [← hj, add_comm ((mergedInterSeg s₁ s₂).segLen) (linkShiftNat s₁ s₂),
            add_assoc] at hk
          exact hk
        exact Nat.lt_of_add_lt_add_left hk'
      · rw [hshift, ← hj]
        push_cast
        ring
  · rintro (⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨k, lt_of_lt_of_le hk (Nat.le_add_right _ _), rfl⟩
    · refine ⟨linkShiftNat s₁ s₂ + j, ?_, ?_⟩
      · rw [add_comm ((mergedInterSeg s₁ s₂).segLen) (linkShiftNat s₁ s₂), add_assoc]
        exact Nat.add_lt_add_left hj (linkShiftNat s₁ s₂)
      · rw [hshift]
        push_cast
        ring
/-- Twist support of `mergedInterSeg s₁ s₂` equals the intersection of the linked twist supports.
-/
theorem segTwistFinset_mergedInterSeg {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    segTwistFinset (mergedInterSeg s₁ s₂) = segTwistFinset s₁ ∩ segTwistFinset s₂ := by
  ext x
  rw [Finset.mem_inter, mem_segTwistFinset_iff, mem_segTwistFinset_iff, mem_segTwistFinset_iff]
  have hshift := (linkShiftNat_spec hp).2
  have hinit : (mergedInterSeg s₁ s₂).initTwist = s₂.initTwist := rfl
  rw [hinit, left_segLen_decomp hp, right_segLen_decomp hp]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨linkShiftNat s₁ s₂ + j, ?_, ?_⟩, ⟨j, lt_of_lt_of_le hj (Nat.le_add_right _ _), rfl⟩⟩
    · rw [add_comm]
      exact Nat.add_lt_add_right hj (linkShiftNat s₁ s₂)
    · rw [hshift]
      push_cast
      ring
  · rintro ⟨⟨k, hk, hxk⟩, ⟨j, _, hxj⟩⟩
    have hkj : k = linkShiftNat s₁ s₂ + j := Nat.cast_injective (R := ℚ) (by
      push_cast
      linarith)
    rw [hkj, add_comm] at hk
    exact ⟨j, Nat.lt_of_add_lt_add_right hk, hxj⟩
/-- The merged union segment and overlap intersection segment produced from any link $\Delta_1
\prec \Delta_2$ are strictly nested and hence mutually unlinked. -/
theorem not_areLinked_merged_pair {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    ¬ AreLinked (mergedUnionSeg s₁ s₂) (mergedInterSeg s₁ s₂) := by
  have hu_term : termTwist (mergedUnionSeg s₁ s₂) = termTwist s₂ := termTwist_mergedUnionSeg hp
  have hi_term : termTwist (mergedInterSeg s₁ s₂) = termTwist s₁ := by
    change s₂.initTwist + (((mergedInterSeg s₁ s₂).segLen : ℚ) - 1) = termTwist s₁
    rw [inter_segLen_cast hp]
    ring
  rintro (h₁ | h₂)
  · have hlt : termTwist (mergedUnionSeg s₁ s₂) < termTwist (mergedInterSeg s₁ s₂) := h₁.2.2.1
    rw [hu_term, hi_term] at hlt
    exact lt_asymm hp.2.2.1 hlt
  · exact lt_asymm hp.2.1 h₂.2.1
/-- Strict increase of the quadratic segment-length moment under Zelevinsky link merging. -/
theorem lt_merged_segQuadMoment {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    segQuadMoment s₁ + segQuadMoment s₂ <
      segQuadMoment (mergedUnionSeg s₁ s₂) + segQuadMoment (mergedInterSeg s₁ s₂) := by
  unfold segQuadMoment
  rw [left_segLen_decomp hp, right_segLen_decomp hp, union_segLen_decomp hp]
  push_cast
  have hk₁ : (1 : ℚ) ≤ (linkShiftNat s₁ s₂ : ℚ) := by exact_mod_cast (linkShiftNat_spec hp).1
  have hk₂ : (1 : ℚ) ≤ (linkRightExcNat s₁ s₂ : ℚ) := by exact_mod_cast (linkRightExcNat_spec hp).1
  nlinarith
/-- Strict increase of the cubic within-segment dispersion moment $b^3 - b$ under link merging. -/
theorem lt_merged_segCubicMoment {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) :
    segCubicMoment s₁ + segCubicMoment s₂ <
      segCubicMoment (mergedUnionSeg s₁ s₂) + segCubicMoment (mergedInterSeg s₁ s₂) := by
  unfold segCubicMoment
  rw [left_segLen_decomp hp, right_segLen_decomp hp, union_segLen_decomp hp]
  push_cast
  have hk₁ : (1 : ℚ) ≤ (linkShiftNat s₁ s₂ : ℚ) := by exact_mod_cast (linkShiftNat_spec hp).1
  have hk₂ : (1 : ℚ) ≤ (linkRightExcNat s₁ s₂ : ℚ) := by exact_mod_cast (linkRightExcNat_spec hp).1
  let vq : ℚ := ((mergedInterSeg s₁ s₂).segLen : ℚ)
  let a : ℚ := (linkShiftNat s₁ s₂ : ℚ)
  let b : ℚ := (linkRightExcNat s₁ s₂ : ℚ)
  have hv : (0 : ℚ) ≤ vq := Nat.cast_nonneg _
  have hab : (1 : ℚ) ≤ a * b := by nlinarith
  have hdiff : ((vq + a + b) ^ 3 - (vq + a + b) + (vq ^ 3 - vq)) -
      ((vq + a) ^ 3 - (vq + a) + ((vq + b) ^ 3 - (vq + b))) = 3 * a * b * (2 * vq + a + b) := by
    ring
  nlinarith

/-! ### Parabolic segment induction, Whittaker exactness, and generic classification -/

/-- Normalized parabolic induction $\Delta_1 \times \cdots \times \Delta_r$ of generalized
Steinberg segments over a non-archimedean local field $E_v$ of residue cardinality `qCard`. -/
structure ParabolicSegmentInd where
  /-- Cardinality $q_v$ of the residue field $\mathfrak{o}_v / \mathfrak{p}_v$ of $E_v$. -/
  qCard : ℕ
  /-- Ordered multisegment $[\Delta_1, \dots, \Delta_r]$ of inducing Steinberg segments. -/
  segments : List CuspidalSegment
/-- Ambient general linear group rank $\sum_i b_i d_i$ of a parabolic segment induction. -/
def indGLRank (I : ParabolicSegmentInd) : ℕ := (I.segments.map segGLRank).sum
/-- Rank-weighted central twist sum $\sum_i (b_i d_i)\, c(\Delta_i) \in \mathbb{Q}$. -/
def centralTwistSum (I : ParabolicSegmentInd) : ℚ :=
  (I.segments.map fun s : CuspidalSegment => (segGLRank s : ℚ) * centerTwist s).sum
/-- Admissibility of a parabolic segment induction ($q_v \ge 2$, nonempty valid segments). -/
def IsAdmissibleInd (I : ParabolicSegmentInd) : Prop :=
  2 ≤ I.qCard ∧ I.segments ≠ [] ∧ ∀ s ∈ I.segments, IsProperSeg s
/-- Pairwise unlinkedness of all segment factors in a parabolic segment induction. -/
def IsUnlinkedInd (I : ParabolicSegmentInd) : Prop :=
  I.segments.Pairwise (fun s₁ s₂ : CuspidalSegment => ¬ AreLinked s₁ s₂)
/-- Standard Langlands--Zelevinsky ordering with nonincreasing central twist exponents. -/
def IsStandardOrdered (I : ParabolicSegmentInd) : Prop :=
  I.segments.Pairwise (fun s₁ s₂ : CuspidalSegment => centerTwist s₂ ≤ centerTwist s₁)
/-- Zelevinsky's generic irreducibility criterion (Zelevinsky 1980, Theorem 9.7): an admissible
parabolic induction of generalized Steinberg segments is irreducible iff pairwise unlinked. -/
def IsGenericIrreducibleInd (I : ParabolicSegmentInd) : Prop :=
  IsAdmissibleInd I ∧ IsUnlinkedInd I
/-- Tempered generic parabolic segment induction: admissible with every segment tempered. -/
def IsTemperedGenericInd (I : ParabolicSegmentInd) : Prop :=
  IsAdmissibleInd I ∧ ∀ s ∈ I.segments, IsTemperedSeg s
/-- Contragredient parabolic induction $\Delta_r^\vee \times \cdots \times \Delta_1^\vee$. -/
def dualInd (I : ParabolicSegmentInd) : ParabolicSegmentInd where
  qCard := I.qCard
  segments := I.segments.reverse.map dualSeg
/-- Monic Grothendieck twist polynomial $\prod_{x \in \Delta} (X - x)^d \in \mathbb{Q}[X]$ of a
cuspidal segment along supercuspidal inertial line `line`. -/
noncomputable def segCharPoly (s : CuspidalSegment) (line : ℕ) : Polynomial ℚ :=
  if s.cuspLine = line then
    ∏ x ∈ segTwistFinset s, (Polynomial.X - Polynomial.C x) ^ s.cuspRank
  else 1
/-- Monic Grothendieck twist polynomial of a parabolic segment induction along `line`. -/
noncomputable def indCharPoly (I : ParabolicSegmentInd) (line : ℕ) : Polynomial ℚ :=
  (I.segments.map fun s : CuspidalSegment => segCharPoly s line).prod
/-- Total supercuspidal rank of segments of length `len` on inertial line `line` inside `I`. -/
def lineLenRankSum (I : ParabolicSegmentInd) (line len : ℕ) : ℕ :=
  (I.segments.map fun s : CuspidalSegment =>
    if s.cuspLine = line ∧ s.segLen = len then s.cuspRank else 0).sum
/-- Bernstein--Zelevinsky derivative polynomial $\sum_{j=0}^{b} X^{j d} \in \mathbb{N}[X]$ of a
valid generalized Steinberg segment (and $0$ on degenerate invalid segments). -/
noncomputable def segDerivPoly (s : CuspidalSegment) : Polynomial ℕ :=
  if 1 ≤ s.cuspRank ∧ 1 ≤ s.segLen then
    ∑ j ∈ Finset.range (s.segLen + 1), (Polynomial.X : Polynomial ℕ) ^ (j * s.cuspRank)
  else 0
/-- Multiplicative Bernstein--Zelevinsky Leibnitz derivative polynomial of a parabolic induction. -/
noncomputable def indDerivPoly (I : ParabolicSegmentInd) : Polynomial ℕ :=
  if 2 ≤ I.qCard ∧ I.segments ≠ [] then (I.segments.map segDerivPoly).prod else 0
/-- Rodier Whittaker multiplicity $\dim \mathrm{Wh}(\Delta_1 \times \cdots \times \Delta_r)$,
realized via top Bernstein--Zelevinsky derivative exactness as the degree-`indGLRank`
coefficient of `indDerivPoly`. -/
noncomputable def whittakerMult (I : ParabolicSegmentInd) : ℕ :=
  (indDerivPoly I).coeff (indGLRank I)
/-- Contragredient duality on parabolic segment inductions is an exact involution. -/
@[scoped simp]
theorem dualInd_dualInd (I : ParabolicSegmentInd) : dualInd (dualInd I) = I := by
  cases I with
  | mk q L => simp [dualInd, List.map_reverse, Function.comp_def]
/-- Contragredient parabolic induction preserves ambient general linear rank. -/
theorem indGLRank_dualInd (I : ParabolicSegmentInd) : indGLRank (dualInd I) = indGLRank I := by
  unfold indGLRank dualInd
  simp [List.map_reverse, Function.comp_def]
/-- Contragredient parabolic induction negates the rank-weighted central twist sum. -/
theorem centralTwistSum_dualInd (I : ParabolicSegmentInd) :
    centralTwistSum (dualInd I) = -centralTwistSum I := by
  unfold centralTwistSum dualInd
  simp only [List.map_reverse, List.sum_reverse, List.map_map]
  induction I.segments with
  | nil => simp
  | cons s tl ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, segGLRank_dualSeg,
      centerTwist_dualSeg, ih]
    ring
/-- Contragredient parabolic induction preserves tempered generic inductions. -/
theorem isTemperedGenericInd_dualInd {I : ParabolicSegmentInd} (hI : IsTemperedGenericInd I) :
    IsTemperedGenericInd (dualInd I) := by
  rcases hI with ⟨⟨hq, hne, hval⟩, htemp⟩
  refine ⟨⟨hq, by simp [dualInd, hne], fun s hs => ?_⟩, fun s hs => ?_⟩
  · rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    exact hval t (List.mem_reverse.mp ht)
  · rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    exact isTemperedSeg_dualSeg (htemp t (List.mem_reverse.mp ht))
/-- Multiplicativity of `indCharPoly` across segment list concatenation. -/
theorem indCharPoly_append (q : ℕ) (L₁ L₂ : List CuspidalSegment) (line : ℕ) :
    indCharPoly { qCard := q, segments := L₁ ++ L₂ } line =
      indCharPoly { qCard := q, segments := L₁ } line *
        indCharPoly { qCard := q, segments := L₂ } line := by
  unfold indCharPoly
  simp [List.map_append, List.prod_append]
/-- Invariance of `segCharPoly` product across Zelevinsky elementary link merging. -/
theorem segCharPoly_merged_eq_mul {s₁ s₂ : CuspidalSegment} (hp : PrecedesSeg s₁ s₂) (line : ℕ) :
    segCharPoly (mergedUnionSeg s₁ s₂) line * segCharPoly (mergedInterSeg s₁ s₂) line =
      segCharPoly s₁ line * segCharPoly s₂ line := by
  classical
  unfold segCharPoly
  change (if s₁.cuspLine = line then
      ∏ x ∈ segTwistFinset (mergedUnionSeg s₁ s₂), (Polynomial.X - Polynomial.C x) ^ s₁.cuspRank
    else 1) * (if s₁.cuspLine = line then
      ∏ x ∈ segTwistFinset (mergedInterSeg s₁ s₂), (Polynomial.X - Polynomial.C x) ^ s₁.cuspRank
    else 1) = _
  rw [hp.1.1.symm, hp.1.2.1.symm]
  by_cases hl : s₁.cuspLine = line
  · simp only [hl, ↓reduceIte, segTwistFinset_mergedUnionSeg hp,
      segTwistFinset_mergedInterSeg hp, Finset.prod_union_inter]
  · simp [hl]
/-- Permutation of segments preserves ambient general linear rank `indGLRank`. -/
theorem indGLRank_eq_of_perm {I₁ I₂ : ParabolicSegmentInd}
    (hp : List.Perm I₁.segments I₂.segments) : indGLRank I₁ = indGLRank I₂ :=
  (hp.map segGLRank).sum_eq
/-- Permutation of segments preserves the rank-weighted central twist sum `centralTwistSum`. -/
theorem centralTwistSum_eq_of_perm {I₁ I₂ : ParabolicSegmentInd}
    (hp : List.Perm I₁.segments I₂.segments) : centralTwistSum I₁ = centralTwistSum I₂ :=
  (hp.map fun s : CuspidalSegment => (segGLRank s : ℚ) * centerTwist s).sum_eq
/-- Permutation of segments preserves admissibility when residue cardinalities match. -/
theorem isAdmissibleInd_iff_of_perm {I₁ I₂ : ParabolicSegmentInd} (hq : I₁.qCard = I₂.qCard)
    (hp : List.Perm I₁.segments I₂.segments) : IsAdmissibleInd I₁ ↔ IsAdmissibleInd I₂ := by
  unfold IsAdmissibleInd
  rw [hq]
  refine and_congr Iff.rfl (and_congr ?_
    ⟨fun h s hs => h s (hp.mem_iff.mpr hs), fun h s hs => h s (hp.mem_iff.mp hs)⟩)
  refine ⟨fun hne₁ hnil₂ => ?_, fun hne₂ hnil₁ => ?_⟩
  · rw [hnil₂] at hp
    exact hne₁ hp.eq_nil
  · rw [hnil₁] at hp
    exact hne₂ hp.symm.eq_nil
/-- Permutation of segments preserves pairwise unlinkedness `IsUnlinkedInd`. -/
theorem isUnlinkedInd_iff_of_perm {I₁ I₂ : ParabolicSegmentInd}
    (hp : List.Perm I₁.segments I₂.segments) : IsUnlinkedInd I₁ ↔ IsUnlinkedInd I₂ :=
  hp.pairwise_iff (fun {a b} hab hba => hab ((areLinked_comm b a).mp hba))
/-- Permutation of segments preserves generic irreducibility `IsGenericIrreducibleInd`. -/
theorem isGenericIrreducibleInd_iff_of_perm {I₁ I₂ : ParabolicSegmentInd}
    (hq : I₁.qCard = I₂.qCard) (hp : List.Perm I₁.segments I₂.segments) :
    IsGenericIrreducibleInd I₁ ↔ IsGenericIrreducibleInd I₂ :=
  and_congr (isAdmissibleInd_iff_of_perm hq hp) (isUnlinkedInd_iff_of_perm hp)
/-- Permutation of segments preserves tempered generic induction `IsTemperedGenericInd`. -/
theorem isTemperedGenericInd_iff_of_perm {I₁ I₂ : ParabolicSegmentInd}
    (hq : I₁.qCard = I₂.qCard) (hp : List.Perm I₁.segments I₂.segments) :
    IsTemperedGenericInd I₁ ↔ IsTemperedGenericInd I₂ :=
  and_congr (isAdmissibleInd_iff_of_perm hq hp)
    ⟨fun h s hs => h s (hp.mem_iff.mpr hs), fun h s hs => h s (hp.mem_iff.mp hs)⟩
/-- Permutation of segments preserves the Grothendieck twist polynomial `indCharPoly`. -/
theorem indCharPoly_eq_of_perm {I₁ I₂ : ParabolicSegmentInd}
    (hp : List.Perm I₁.segments I₂.segments) (line : ℕ) :
    indCharPoly I₁ line = indCharPoly I₂ line :=
  (hp.map fun s : CuspidalSegment => segCharPoly s line).prod_eq
/-- Every parabolic segment induction admits a segment permutation into standard nonincreasing
central-twist order. -/
theorem exists_standardOrdered_perm (I : ParabolicSegmentInd) :
    ∃ J : ParabolicSegmentInd,
      J.qCard = I.qCard ∧ List.Perm J.segments I.segments ∧ IsStandardOrdered J := by
  let r : CuspidalSegment → CuspidalSegment → Prop := fun s₁ s₂ => centerTwist s₂ ≤ centerTwist s₁
  refine ⟨{ qCard := I.qCard, segments := List.insertionSort r I.segments },
    rfl, List.perm_insertionSort r I.segments, ?_⟩
  exact @List.pairwise_insertionSort CuspidalSegment r
    (fun s₁ s₂ => inferInstanceAs (Decidable (centerTwist s₂ ≤ centerTwist s₁)))
    ⟨fun s₁ s₂ => le_total (centerTwist s₂) (centerTwist s₁)⟩
    ⟨fun s₁ s₂ s₃ h₁₂ h₂₃ => le_trans h₂₃ h₁₂⟩ I.segments
/-- Uniqueness of the central-twist profile of standard-ordered parabolic inductions up to
same-center segment permutation. -/
theorem centerTwist_profile_unique_of_perm {I₁ I₂ : ParabolicSegmentInd}
    (h₁ : IsStandardOrdered I₁) (h₂ : IsStandardOrdered I₂)
    (hp : List.Perm I₁.segments I₂.segments) :
    I₁.segments.map centerTwist = I₂.segments.map centerTwist := by
  have hp₁ : (I₁.segments.map centerTwist).Pairwise (fun x y : ℚ => y ≤ x) :=
    List.Pairwise.map centerTwist (fun {a b} (h : centerTwist b ≤ centerTwist a) => h) h₁
  have hp₂ : (I₂.segments.map centerTwist).Pairwise (fun x y : ℚ => y ≤ x) :=
    List.Pairwise.map centerTwist (fun {a b} (h : centerTwist b ≤ centerTwist a) => h) h₂
  exact (hp.map centerTwist).eq_of_pairwise
    (fun {x y} hx hy hxy hyx => by
      rcases List.mem_map.mp hx with ⟨sx, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨sy, _, rfl⟩
      exact le_antisymm hyx hxy)
    hp₁ hp₂
private theorem monic_deg_geom (n d : ℕ) (hd : 1 ≤ d) :
    (∑ j ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℕ) ^ (j * d)).Monic ∧
      (∑ j ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℕ) ^ (j * d)).natDegree = n * d := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hlt :
        (∑ j ∈ Finset.range (m + 1), (Polynomial.X : Polynomial ℕ) ^ (j * d)).natDegree <
          ((Polynomial.X : Polynomial ℕ) ^ ((m + 1) * d)).natDegree := by
      rw [ih.2, Polynomial.natDegree_X_pow]
      nlinarith
    have hmon : ((Polynomial.X : Polynomial ℕ) ^ ((m + 1) * d)).Monic := Polynomial.monic_X_pow _
    rw [add_comm]
    refine ⟨hmon.add_of_left (Polynomial.degree_lt_degree hlt), ?_⟩
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
/-- For every valid cuspidal segment, its Bernstein--Zelevinsky derivative polynomial is monic of
degree equal to its ambient general linear rank. -/
theorem segDerivPoly_monic_deg {s : CuspidalSegment} (hs : IsProperSeg s) :
    (segDerivPoly s).Monic ∧ (segDerivPoly s).natDegree = segGLRank s := by
  unfold segDerivPoly segGLRank
  rw [ite_eq_left ⟨hs.1, hs.2⟩]
  exact monic_deg_geom s.segLen s.cuspRank hs.1
private theorem list_segDerivPoly_monic_deg :
    ∀ {L : List CuspidalSegment}, (∀ s ∈ L, IsProperSeg s) →
      ((L.map segDerivPoly).prod).Monic ∧
        ((L.map segDerivPoly).prod).natDegree = (L.map segGLRank).sum
  | [], _ => ⟨Polynomial.monic_one, by simp⟩
  | s :: tl, hval => by
    have hs := segDerivPoly_monic_deg (hval s List.mem_cons_self)
    have htl := list_segDerivPoly_monic_deg (fun t ht => hval t (List.mem_cons_of_mem s ht))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨hs.1.mul htl.1, by rw [hs.1.natDegree_mul htl.1, hs.2, htl.2]⟩
/-- Rodier Whittaker Multiplicity-One Theorem: every admissible parabolic segment induction has
Whittaker multiplicity equal to $1$. -/
theorem whittakerMult_eq_one_of_admissible {I : ParabolicSegmentInd} (hI : IsAdmissibleInd I) :
    whittakerMult I = 1 := by
  rcases hI with ⟨hq, hne, hval⟩
  unfold whittakerMult indDerivPoly indGLRank
  rw [ite_eq_left ⟨hq, hne⟩]
  have hm := list_segDerivPoly_monic_deg hval
  rw [← hm.2]
  exact hm.1.leadingCoeff
/-- Inadmissible parabolic segment inductions have vanishing Whittaker multiplicity. -/
theorem whittakerMult_zero_of_inadmissible {I : ParabolicSegmentInd}
    (hI : ¬ IsAdmissibleInd I) : whittakerMult I = 0 := by
  unfold whittakerMult indDerivPoly
  by_cases hcond : 2 ≤ I.qCard ∧ I.segments ≠ []
  · rw [ite_eq_left hcond]
    have hnot_all : ¬ ∀ s ∈ I.segments, IsProperSeg s := fun hall => hI ⟨hcond.1, hcond.2, hall⟩
    push Not at hnot_all
    rcases hnot_all with ⟨s, hs, hnval⟩
    have hzero_mem : (0 : Polynomial ℕ) ∈ I.segments.map segDerivPoly :=
      List.mem_map.mpr ⟨s, hs, ite_eq_right hnval⟩
    rw [List.prod_eq_zero hzero_mem, Polynomial.coeff_zero]
  · rw [ite_eq_right hcond, Polynomial.coeff_zero]
/-- Positive Whittaker multiplicity forces admissibility of the parabolic segment induction. -/
theorem isAdmissibleInd_of_whittaker_pos {I : ParabolicSegmentInd}
    (hw : 1 ≤ whittakerMult I) : IsAdmissibleInd I := by
  by_contra hnadm
  rw [whittakerMult_zero_of_inadmissible hnadm] at hw
  exact absurd hw (by decide)
private theorem geom_mul_sub_one_int (Y : Polynomial ℤ) (m : ℕ) :
    (∑ i ∈ Finset.range m, Y ^ i) * (Y - 1) = Y ^ m - 1 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring
private theorem geom_split_nat (d v k₁ k₂ : ℕ) (hd : 1 ≤ d) :
    (∑ i ∈ Finset.range (v + k₁ + 1), (Polynomial.X : Polynomial ℕ) ^ (i * d)) *
        (∑ j ∈ Finset.range (v + k₂ + 1), (Polynomial.X : Polynomial ℕ) ^ (j * d)) =
      (∑ i ∈ Finset.range (v + k₁ + k₂ + 1), (Polynomial.X : Polynomial ℕ) ^ (i * d)) *
          (∑ j ∈ Finset.range (v + 1), (Polynomial.X : Polynomial ℕ) ^ (j * d)) +
        (Polynomial.X : Polynomial ℕ) ^ ((v + 1) * d) *
          (∑ i ∈ Finset.range k₁, (Polynomial.X : Polynomial ℕ) ^ (i * d)) *
          (∑ j ∈ Finset.range k₂, (Polynomial.X : Polynomial ℕ) ^ (j * d)) := by
  apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
  let Y : Polynomial ℤ := (Polynomial.X : Polynomial ℤ) ^ d
  have hpow (m : ℕ) : Polynomial.map (Nat.castRingHom ℤ)
      (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℕ) ^ (i * d)) =
      ∑ i ∈ Finset.range m, Y ^ i := by simp [Y, Polynomial.map_sum, pow_mul, mul_comm]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, hpow]
  rw [show (Polynomial.X : Polynomial ℤ) ^ ((v + 1) * d) = Y ^ (v + 1) by
    simp [Y, pow_mul, mul_comm]]
  have hmon : (Y - 1).Monic := Polynomial.monic_X_pow_sub_C (1 : ℤ) (Nat.ne_of_gt hd)
  apply mul_right_cancel₀ (hmon.mul hmon).ne_zero
  have h1 := geom_mul_sub_one_int Y (v + k₁ + 1)
  have h2 := geom_mul_sub_one_int Y (v + k₂ + 1)
  have h3 := geom_mul_sub_one_int Y (v + k₁ + k₂ + 1)
  have h4 := geom_mul_sub_one_int Y (v + 1)
  have h5 := geom_mul_sub_one_int Y k₁
  have h6 := geom_mul_sub_one_int Y k₂
  calc
    (∑ i ∈ Finset.range (v + k₁ + 1), Y ^ i) * (∑ j ∈ Finset.range (v + k₂ + 1), Y ^ j) *
        ((Y - 1) * (Y - 1))
      = (Y ^ (v + k₁ + 1) - 1) * (Y ^ (v + k₂ + 1) - 1) := by
          rw [← h1, ← h2]
          ring
    _ = (Y ^ (v + k₁ + k₂ + 1) - 1) * (Y ^ (v + 1) - 1) +
          Y ^ (v + 1) * (Y ^ k₁ - 1) * (Y ^ k₂ - 1) := by
          simp only [pow_add, pow_one]
          ring
    _ = ((∑ i ∈ Finset.range (v + k₁ + k₂ + 1), Y ^ i) * (∑ j ∈ Finset.range (v + 1), Y ^ j) +
          Y ^ (v + 1) * (∑ i ∈ Finset.range k₁, Y ^ i) * (∑ j ∈ Finset.range k₂, Y ^ j)) *
          ((Y - 1) * (Y - 1)) := by
          rw [← h3, ← h4, ← h5, ← h6]
          ring
private theorem exists_perm_linked_front :
    ∀ {L : List CuspidalSegment},
      ¬ L.Pairwise (fun s₁ s₂ : CuspidalSegment => ¬ AreLinked s₁ s₂) →
      ∃ s₁ s₂ : CuspidalSegment, ∃ R : List CuspidalSegment,
        PrecedesSeg s₁ s₂ ∧ List.Perm L (s₁ :: s₂ :: R)
  | [], h => False.elim (h List.Pairwise.nil)
  | s :: tl, h => by
    rw [List.pairwise_cons] at h
    push Not at h
    by_cases hhead : ∃ b ∈ tl, AreLinked s b
    · rcases hhead with ⟨b, hb, hlink⟩
      obtain ⟨tl₁, tl₂, rfl⟩ := List.append_of_mem hb
      have hperm_tl : List.Perm (tl₁ ++ b :: tl₂) (b :: (tl₁ ++ tl₂)) := List.perm_middle
      rcases hlink with hp | hp
      · exact ⟨s, b, tl₁ ++ tl₂, hp, hperm_tl.cons s⟩
      · exact ⟨b, s, tl₁ ++ tl₂, hp, (hperm_tl.cons s).trans (List.Perm.swap b s (tl₁ ++ tl₂))⟩
    · push Not at hhead
      obtain ⟨s₁, s₂, R, hp, hperm⟩ := exists_perm_linked_front (h hhead)
      exact ⟨s₁, s₂, s :: R, hp, (hperm.cons s).trans
        ((List.Perm.swap s₁ s (s₂ :: R)).trans ((List.Perm.swap s₂ s R).cons s₁))⟩
/-- Linked Reducibility & Non-Generic Subquotient Splitting (Zelevinsky 1980, Theorem 4.2 & 9.7):
every admissible parabolic induction containing a linked pair splits its Bernstein--Zelevinsky
derivative polynomial into a generic piece carrying Whittaker multiplicity $1$ and a nontrivial
non-generic subquotient piece with vanishing top Whittaker multiplicity. -/
theorem linked_has_nontrivial_subquotient {I : ParabolicSegmentInd}
    (hI : IsAdmissibleInd I) (hlink : ¬ IsUnlinkedInd I) :
    ∃ pGen pSub : Polynomial ℕ, indDerivPoly I = pGen + pSub ∧
      pGen.coeff (indGLRank I) = 1 ∧ pSub ≠ 0 ∧ pSub.coeff (indGLRank I) = 0 := by
  obtain ⟨s₁, s₂, R, hp, hperm⟩ := exists_perm_linked_front hlink
  rcases hI with ⟨hq, hne, hval⟩
  have hv₁ : IsProperSeg s₁ := hval s₁ (hperm.mem_iff.mpr List.mem_cons_self)
  have hv₂ : IsProperSeg s₂ :=
    hval s₂ (hperm.mem_iff.mpr (List.mem_cons_of_mem s₁ List.mem_cons_self))
  have hmR := list_segDerivPoly_monic_deg (fun t ht =>
    hval t (hperm.mem_iff.mpr (List.mem_cons_of_mem s₁ (List.mem_cons_of_mem s₂ ht))))
  let d : ℕ := s₁.cuspRank
  let v : ℕ := (mergedInterSeg s₁ s₂).segLen
  let k₁ : ℕ := linkShiftNat s₁ s₂
  let k₂ : ℕ := linkRightExcNat s₁ s₂
  obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (linkShiftNat_spec hp).1)
  obtain ⟨m₂, hm₂⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (linkRightExcNat_spec hp).1)
  let pR : Polynomial ℕ := (R.map segDerivPoly).prod
  let qMain : Polynomial ℕ :=
    (∑ i ∈ Finset.range (v + k₁ + k₂ + 1), (Polynomial.X : Polynomial ℕ) ^ (i * d)) *
      (∑ j ∈ Finset.range (v + 1), (Polynomial.X : Polynomial ℕ) ^ (j * d))
  let qExc : Polynomial ℕ := (Polynomial.X : Polynomial ℕ) ^ ((v + 1) * d) *
    (∑ i ∈ Finset.range k₁, (Polynomial.X : Polynomial ℕ) ^ (i * d)) *
    (∑ j ∈ Finset.range k₂, (Polynomial.X : Polynomial ℕ) ^ (j * d))
  have hprod_eq : indDerivPoly I = (qMain + qExc) * pR := by
    unfold indDerivPoly
    rw [ite_eq_left ⟨hq, hne⟩, (hperm.map segDerivPoly).prod_eq]
    have hsd₁ : segDerivPoly s₁ =
        ∑ i ∈ Finset.range (v + k₁ + 1), (Polynomial.X : Polynomial ℕ) ^ (i * d) := by
      unfold segDerivPoly
      rw [ite_eq_left ⟨hv₁.1, hv₁.2⟩, left_segLen_decomp hp]
    have hsd₂ : segDerivPoly s₂ =
        ∑ j ∈ Finset.range (v + k₂ + 1), (Polynomial.X : Polynomial ℕ) ^ (j * d) := by
      unfold segDerivPoly
      rw [ite_eq_left ⟨hv₂.1, hv₂.2⟩, right_segLen_decomp hp, hp.1.2.1.symm]
    simp only [List.map_cons, List.prod_cons, hsd₁, hsd₂, ← mul_assoc]
    rw [geom_split_nat d v k₁ k₂ hv₁.1]
  have hmU := monic_deg_geom (v + k₁ + k₂) d hv₁.1
  have hmV := monic_deg_geom v d hv₁.1
  have hm₁_mon := monic_deg_geom m₁ d hv₁.1
  have hm₂_mon := monic_deg_geom m₂ d hv₁.1
  have hmX : ((Polynomial.X : Polynomial ℕ) ^ ((v + 1) * d)).Monic := Polynomial.monic_X_pow _
  have hmSub : (qExc * pR).Monic := by
    unfold qExc
    rw [show k₁ = m₁ + 1 from hm₁, show k₂ = m₂ + 1 from hm₂]
    exact ((hmX.mul hm₁_mon.1).mul hm₂_mon.1).mul hmR.1
  refine ⟨qMain * pR, qExc * pR, by rw [hprod_eq, add_mul], ?_, hmSub.ne_zero, ?_⟩
  · have hmGen : (qMain * pR).Monic := (hmU.1.mul hmV.1).mul hmR.1
    have hdegGen : (qMain * pR).natDegree = indGLRank I := by
      rw [(hmU.1.mul hmV.1).natDegree_mul hmR.1, hmU.1.natDegree_mul hmV.1, hmU.2, hmV.2, hmR.2]
      unfold indGLRank
      rw [(hperm.map segGLRank).sum_eq]
      simp only [List.map_cons, List.sum_cons, segGLRank, left_segLen_decomp hp,
        right_segLen_decomp hp, hp.1.2.1.symm, v, k₁, k₂, d]
      ring
    rw [← hdegGen]
    exact hmGen.leadingCoeff
  · have hdegSub : (qExc * pR).natDegree < indGLRank I := by
      unfold qExc
      rw [show k₁ = m₁ + 1 from hm₁, show k₂ = m₂ + 1 from hm₂,
        ((hmX.mul hm₁_mon.1).mul hm₂_mon.1).natDegree_mul hmR.1,
        (hmX.mul hm₁_mon.1).natDegree_mul hm₂_mon.1, hmX.natDegree_mul hm₁_mon.1,
        Polynomial.natDegree_X_pow, hm₁_mon.2, hm₂_mon.2, hmR.2]
      unfold indGLRank
      rw [(hperm.map segGLRank).sum_eq]
      simp only [List.map_cons, List.sum_cons, segGLRank, left_segLen_decomp hp,
        right_segLen_decomp hp, hp.1.2.1.symm, v, hm₁, hm₂, d]
      change ((v + 1) * d + m₁ * d + m₂ * d) + (R.map segGLRank).sum <
        (v + (m₁ + 1)) * d + ((v + (m₂ + 1)) * d + (R.map segGLRank).sum)
      have hd : 1 ≤ d := hv₁.1
      nlinarith
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hdegSub
/-- Full Tempered Classification (Irreducibility): every tempered parabolic segment induction is
automatically pairwise unlinked and hence generic and irreducible. -/
theorem isGenericIrreducible_of_tempered {I : ParabolicSegmentInd} (hI : IsTemperedGenericInd I) :
    IsGenericIrreducibleInd I := by
  refine ⟨hI.1, List.pairwise_iff_forall_sublist.mpr fun {a b} hsub => ?_⟩
  exact not_areLinked_of_isTemperedSeg (hI.2 a (hsub.subset List.mem_cons_self))
    (hI.2 b (hsub.subset (List.mem_cons_of_mem a List.mem_cons_self)))
/-- Every tempered parabolic segment induction has vanishing central twist sum. -/
theorem centralTwistSum_zero_of_tempered {I : ParabolicSegmentInd} (hI : IsTemperedGenericInd I) :
    centralTwistSum I = 0 := by
  unfold centralTwistSum
  refine List.sum_eq_zero fun z hz => ?_
  rcases List.mem_map.mp hz with ⟨s, hs, rfl⟩
  rw [(hI.2 s hs).2, mul_zero]
private theorem rootMult_X_sub_C_pow (a y : ℚ) (d : ℕ) :
    Polynomial.rootMultiplicity y ((Polynomial.X - Polynomial.C a) ^ d) =
      if y = a then d else 0 := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hm : (((Polynomial.X - Polynomial.C a) ^ n) * (Polynomial.X - Polynomial.C a)).Monic :=
      ((Polynomial.monic_X_sub_C a).pow n).mul (Polynomial.monic_X_sub_C a)
    rw [Polynomial.rootMultiplicity_mul hm.ne_zero, ih, Polynomial.rootMultiplicity_X_sub_C]
    by_cases hya : y = a
    · subst hya
      simp
    · simp [hya]
private theorem segCharPoly_monic_rootMult (s : CuspidalSegment) (line : ℕ) (y : ℚ) :
    (segCharPoly s line).Monic ∧
      Polynomial.rootMultiplicity y (segCharPoly s line) =
        if s.cuspLine = line ∧ y ∈ segTwistFinset s then s.cuspRank else 0 := by
  classical
  unfold segCharPoly
  by_cases hl : s.cuspLine = line
  · rw [ite_eq_left hl]
    induction segTwistFinset s using Finset.induction with
    | empty => exact ⟨Polynomial.monic_one, by simp [hl]⟩
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha]
      have hm : (((Polynomial.X - Polynomial.C a) ^ s.cuspRank) *
          ∏ x ∈ T, (Polynomial.X - Polynomial.C x) ^ s.cuspRank).Monic :=
        ((Polynomial.monic_X_sub_C a).pow s.cuspRank).mul ih.1
      refine ⟨hm, ?_⟩
      rw [Polynomial.rootMultiplicity_mul hm.ne_zero, rootMult_X_sub_C_pow, ih.2]
      by_cases hya : y = a
      · subst hya
        simp [hl, ha]
      · simp [hl, hya]
  · simp [hl, Polynomial.monic_one]
private theorem list_segCharPoly_monic_rootMult (line : ℕ) (y : ℚ) :
    ∀ L : List CuspidalSegment,
      ((L.map fun s : CuspidalSegment => segCharPoly s line).prod).Monic ∧
        Polynomial.rootMultiplicity y
            ((L.map fun s : CuspidalSegment => segCharPoly s line).prod) =
          (L.map fun s : CuspidalSegment =>
            if s.cuspLine = line ∧ y ∈ segTwistFinset s then s.cuspRank else 0).sum
  | [] => ⟨Polynomial.monic_one, by simp⟩
  | s :: tl => by
    have hs := segCharPoly_monic_rootMult s line y
    have htl := list_segCharPoly_monic_rootMult line y tl
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hm := hs.1.mul htl.1
    exact ⟨hm, by rw [Polynomial.rootMultiplicity_mul hm.ne_zero, hs.2, htl.2]⟩
/-- Twist-reflection symmetry of root multiplicities of `indCharPoly` for tempered parabolic
inductions. -/
theorem indCharPoly_rootMult_symm {I : ParabolicSegmentInd} (hI : IsTemperedGenericInd I)
    (line : ℕ) (x : ℚ) :
    Polynomial.rootMultiplicity (-x) (indCharPoly I line) =
      Polynomial.rootMultiplicity x (indCharPoly I line) := by
  classical
  unfold indCharPoly
  rw [(list_segCharPoly_monic_rootMult line (-x) I.segments).2,
    (list_segCharPoly_monic_rootMult line x I.segments).2]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  have hdual : dualSeg s = s := (dualSeg_eq_self_iff s).mpr (hI.2 s hs).2
  have hmem : -x ∈ segTwistFinset s ↔ x ∈ segTwistFinset s := by
    conv_lhs => rw [← hdual]
    exact neg_mem_segTwistFinset_dualSeg_iff s x
  simp [hmem]
private theorem tempered_half_mem_iff {s : CuspidalSegment} (hs : IsTemperedSeg s) (m₀ : ℕ) :
    (m₀ : ℚ) / 2 ∈ segTwistFinset s ↔ ∃ j : ℕ, s.segLen = (m₀ + 1) + 2 * j := by
  rw [mem_segTwistFinset_iff, temperedSeg_initTwist_eq hs]
  constructor
  · rintro ⟨k, hk, heq⟩
    obtain ⟨j, hj⟩ := Nat.le.dest (Nat.succ_le_of_lt hk)
    have hj_q : ((k + 1 + j : ℕ) : ℚ) = (s.segLen : ℚ) := by exact_mod_cast hj
    have hkj : k = m₀ + j := Nat.cast_injective (R := ℚ) (by
      push_cast at hj_q ⊢
      linarith)
    refine ⟨j, ?_⟩
    rw [← hj, hkj]
    omega
  · rintro ⟨j, hlen⟩
    have hq : ((m₀ + j : ℕ) : ℚ) < (((m₀ + 1) + 2 * j : ℕ) : ℚ) := by
      push_cast
      linarith
    refine ⟨m₀ + j, hlen ▸ (by exact_mod_cast hq), ?_⟩
    rw [hlen]
    push_cast
    ring
private theorem add_two_pos_ne (a k : ℕ) (hk : 1 ≤ k) : a + k ≠ a := by
  intro h
  have hq : ((a + k : ℕ) : ℚ) = (a : ℚ) := by exact_mod_cast h
  have hk_q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  push_cast at hq
  linarith
private theorem pointwise_tempered_step {s : CuspidalSegment} (hs : IsTemperedSeg s)
    (line b : ℕ) (hb : 1 ≤ b) :
    (if s.cuspLine = line ∧ ((b : ℚ) - 1) / 2 ∈ segTwistFinset s then s.cuspRank else 0) =
      (if s.cuspLine = line ∧ s.segLen = b then s.cuspRank else 0) +
        (if s.cuspLine = line ∧ ((b : ℚ) + 1) / 2 ∈ segTwistFinset s then s.cuspRank else 0) := by
  classical
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  have hx₀ : (((m₀ + 1 : ℕ) : ℚ) - 1) / 2 = (m₀ : ℚ) / 2 := by
    push_cast
    ring
  have hx₁ : (((m₀ + 1 : ℕ) : ℚ) + 1) / 2 = ((m₀ + 2 : ℕ) : ℚ) / 2 := by
    push_cast
    ring
  rw [hx₀, hx₁]
  by_cases hl : s.cuspLine = line
  · by_cases hmem₀ : (m₀ : ℚ) / 2 ∈ segTwistFinset s
    · rw [ite_eq_left ⟨hl, hmem₀⟩]
      rcases (tempered_half_mem_iff hs m₀).mp hmem₀ with ⟨j, hj⟩
      cases j with
      | zero =>
        have hlen : s.segLen = m₀ + 1 := by simpa using hj
        have hnmem₁ : ((m₀ + 2 : ℕ) : ℚ) / 2 ∉ segTwistFinset s := by
          rw [tempered_half_mem_iff hs (m₀ + 2)]
          rintro ⟨j', hj'⟩
          have heq : (m₀ + 1) + (2 + 2 * j') = m₀ + 1 := by
            calc (m₀ + 1) + (2 + 2 * j') = (m₀ + 2 + 1) + 2 * j' := by ring
              _ = m₀ + 1 := hj'.symm.trans hlen
          exact add_two_pos_ne (m₀ + 1) (2 + 2 * j')
            (Nat.le_trans (by decide) (Nat.le_add_right 2 _)) heq
        rw [ite_eq_left ⟨hl, hlen⟩, ite_eq_right (fun h => hnmem₁ h.2), add_zero]
      | succ j' =>
        have hne_len : s.segLen ≠ m₀ + 1 := fun hlen =>
          add_two_pos_ne (m₀ + 1) (2 * (j' + 1))
            (Nat.le_trans (by decide) (Nat.mul_le_mul_left 2 (Nat.succ_pos j')))
            (hj.symm.trans hlen)
        have hmem₁ : ((m₀ + 2 : ℕ) : ℚ) / 2 ∈ segTwistFinset s := by
          refine (tempered_half_mem_iff hs (m₀ + 2)).mpr ⟨j', ?_⟩
          rw [hj]
          ring
        rw [ite_eq_right (fun h => hne_len h.2), ite_eq_left ⟨hl, hmem₁⟩, zero_add]
    · rw [ite_eq_right (fun h => hmem₀ h.2)]
      have hne_len : s.segLen ≠ m₀ + 1 := fun hlen =>
        hmem₀ ((tempered_half_mem_iff hs m₀).mpr ⟨0, by simpa using hlen⟩)
      have hnmem₁ : ((m₀ + 2 : ℕ) : ℚ) / 2 ∉ segTwistFinset s := by
        rw [tempered_half_mem_iff hs (m₀ + 2)]
        rintro ⟨j', hj'⟩
        refine hmem₀ ((tempered_half_mem_iff hs m₀).mpr ⟨j' + 1, ?_⟩)
        rw [hj']
        ring
      rw [ite_eq_right (fun h => hne_len h.2), ite_eq_right (fun h => hnmem₁ h.2)]
  · rw [ite_eq_right (fun h => hl h.1), ite_eq_right (fun h => hl h.1),
      ite_eq_right (fun h => hl h.1)]
private theorem list_sum_map_add {α : Type*} (f g h : α → ℕ) :
    ∀ {L : List α}, (∀ x ∈ L, f x = g x + h x) →
      (L.map f).sum = (L.map g).sum + (L.map h).sum
  | [], _ => rfl
  | a :: tl, hfg => by
    simp only [List.map_cons, List.sum_cons, hfg a List.mem_cons_self,
      list_sum_map_add f g h (fun t ht => hfg t (List.mem_cons_of_mem a ht))]
    ring
/-- Symmetric-Interval Multiplicity Recovery: for every tempered parabolic induction `I`, segment
length $b \ge 1$, and supercuspidal line `line`, the total supercuspidal rank of length-$b$
segments equals the step difference of root multiplicities of `indCharPoly I line` at $(b - 1)
/ 2$ and $(b + 1) / 2$. -/
theorem tempered_multiplicity_recovery {I : ParabolicSegmentInd} (hI : IsTemperedGenericInd I)
    (line b : ℕ) (hb : 1 ≤ b) :
    (lineLenRankSum I line b : ℚ) =
      (Polynomial.rootMultiplicity (((b : ℚ) - 1) / 2) (indCharPoly I line) : ℚ) -
        (Polynomial.rootMultiplicity (((b : ℚ) + 1) / 2) (indCharPoly I line) : ℚ) := by
  classical
  have hnat :
      Polynomial.rootMultiplicity (((b : ℚ) - 1) / 2) (indCharPoly I line) =
        lineLenRankSum I line b +
          Polynomial.rootMultiplicity (((b : ℚ) + 1) / 2) (indCharPoly I line) := by
    unfold indCharPoly lineLenRankSum
    rw [(list_segCharPoly_monic_rootMult line (((b : ℚ) - 1) / 2) I.segments).2,
      (list_segCharPoly_monic_rootMult line (((b : ℚ) + 1) / 2) I.segments).2]
    exact list_sum_map_add _ _ _ (fun s hs => pointwise_tempered_step (hI.2 s hs) line b hb)
  have hq : (Polynomial.rootMultiplicity (((b : ℚ) - 1) / 2) (indCharPoly I line) : ℚ) =
      (lineLenRankSum I line b : ℚ) +
        (Polynomial.rootMultiplicity (((b : ℚ) + 1) / 2) (indCharPoly I line) : ℚ) := by
    exact_mod_cast hnat
  linarith
private def segQuad (s : CuspidalSegment) : ℕ × ℕ × ℕ × ℚ :=
  (s.cuspLine, s.cuspRank, s.segLen, s.initTwist)
private theorem segQuad_injective : Function.Injective segQuad := by
  intro s₁ s₂ h
  simp only [segQuad, Prod.mk.injEq] at h
  exact cuspidalSegment_ext h.1 h.2.1 h.2.2.1 h.2.2.2
private theorem perm_of_map_segQuad :
    ∀ {L₁ L₂ : List CuspidalSegment},
      List.Perm (L₁.map segQuad) (L₂.map segQuad) → List.Perm L₁ L₂
  | [], [], _ => List.Perm.nil
  | [], _ :: _, h => by cases h.symm.eq_nil
  | a :: l₁, l₂, h => by
    rcases List.mem_map.mp (h.subset List.mem_cons_self) with ⟨a', ha', hfa⟩
    have haeq : a' = a := segQuad_injective hfa
    subst a'
    obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem ha'
    have hmid : List.Perm (p₁ ++ a :: p₂) (a :: (p₁ ++ p₂)) := List.perm_middle
    have htl : List.Perm (l₁.map segQuad) ((p₁ ++ p₂).map segQuad) :=
      (List.perm_cons (segQuad a)).mp (h.trans (hmid.map segQuad))
    exact ((perm_of_map_segQuad htl).cons a).trans hmid.symm
private theorem count_segQuad_mul_rank (L : List CuspidalSegment) (line d b : ℕ) (e : ℚ)
    (hchar : ∀ s ∈ L, segQuad s = (line, d, b, e) ↔ s.cuspLine = line ∧ s.segLen = b)
    (hrank : ∀ s ∈ L, s.cuspLine = line ∧ s.segLen = b → s.cuspRank = d) :
    List.count (line, d, b, e) (L.map segQuad) * d =
      (L.map fun s : CuspidalSegment =>
        if s.cuspLine = line ∧ s.segLen = b then s.cuspRank else 0).sum := by
  induction L with
  | nil => simp
  | cons s tl ih =>
    have ih_tl := ih (fun t ht => hchar t (List.mem_cons_of_mem s ht))
      (fun t ht => hrank t (List.mem_cons_of_mem s ht))
    have hcs := hchar s List.mem_cons_self
    by_cases hmatch : s.cuspLine = line ∧ s.segLen = b
    · rw [List.map_cons, hcs.mpr hmatch, List.count_cons_self, List.map_cons, List.sum_cons,
        ite_eq_left hmatch, hrank s List.mem_cons_self hmatch, add_mul, one_mul, ih_tl, add_comm]
    · rw [List.map_cons, List.count_cons_of_ne (fun heq => hmatch (hcs.mp heq)),
        List.map_cons, List.sum_cons, ite_eq_right hmatch, zero_add, ih_tl]
/-- Full Tempered Uniqueness Theorem: two tempered parabolic inductions whose segments share
consistent supercuspidal ranks along each supercuspidal line and have identical Grothendieck
twist polynomials `indCharPoly` on every line have permutation-equivalent segment lists. -/
theorem tempered_perm_of_indCharPoly_eq {I₁ I₂ : ParabolicSegmentInd}
    (h₁ : IsTemperedGenericInd I₁) (h₂ : IsTemperedGenericInd I₂)
    (hcons : ∀ s₁ ∈ I₁.segments ++ I₂.segments, ∀ s₂ ∈ I₁.segments ++ I₂.segments,
      s₁.cuspLine = s₂.cuspLine → s₁.cuspRank = s₂.cuspRank)
    (hpoly : ∀ line : ℕ, indCharPoly I₁ line = indCharPoly I₂ line) :
    List.Perm I₁.segments I₂.segments := by
  apply perm_of_map_segQuad
  rw [List.perm_iff_count]
  rintro ⟨line, d, b, e⟩
  by_cases hmem : (line, d, b, e) ∈ (I₁.segments ++ I₂.segments).map segQuad
  · rcases List.mem_map.mp hmem with ⟨s₀, hs₀, hs₀_eq⟩
    have htemp₀ : IsTemperedSeg s₀ :=
      (List.mem_append.mp hs₀).elim (fun h => h₁.2 s₀ h) (fun h => h₂.2 s₀ h)
    simp only [segQuad, Prod.mk.injEq] at hs₀_eq
    rcases hs₀_eq with ⟨hl₀, hd₀, hb₀, he₀⟩
    subst hl₀ hd₀ hb₀
    have he_eq : e = -(((s₀.segLen : ℚ) - 1) / 2) :=
      he₀.symm.trans (temperedSeg_initTwist_eq htemp₀)
    have hchar (L : List CuspidalSegment) (hsub : ∀ s ∈ L, s ∈ I₁.segments ++ I₂.segments)
        (htL : ∀ s ∈ L, IsTemperedSeg s) :
        ∀ s ∈ L, segQuad s = (s₀.cuspLine, s₀.cuspRank, s₀.segLen, e) ↔
          s.cuspLine = s₀.cuspLine ∧ s.segLen = s₀.segLen := by
      intro s hs
      simp only [segQuad, Prod.mk.injEq]
      refine ⟨fun h => ⟨h.1, h.2.2.1⟩, fun h => ⟨h.1, hcons s (hsub s hs) s₀ hs₀ h.1, h.2, ?_⟩⟩
      rw [temperedSeg_initTwist_eq (htL s hs), h.2, he_eq]
    have hsum₁ := count_segQuad_mul_rank I₁.segments s₀.cuspLine s₀.cuspRank s₀.segLen e
      (hchar I₁.segments (fun s hs => List.mem_append_left _ hs) h₁.2)
      (fun s hs h => hcons s (List.mem_append_left _ hs) s₀ hs₀ h.1)
    have hsum₂ := count_segQuad_mul_rank I₂.segments s₀.cuspLine s₀.cuspRank s₀.segLen e
      (hchar I₂.segments (fun s hs => List.mem_append_right _ hs) h₂.2)
      (fun s hs h => hcons s (List.mem_append_right _ hs) s₀ hs₀ h.1)
    have hrec₁ := tempered_multiplicity_recovery h₁ s₀.cuspLine s₀.segLen htemp₀.1.2
    have hrec₂ := tempered_multiplicity_recovery h₂ s₀.cuspLine s₀.segLen htemp₀.1.2
    rw [hpoly s₀.cuspLine] at hrec₁
    have hll : lineLenRankSum I₁ s₀.cuspLine s₀.segLen =
        lineLenRankSum I₂ s₀.cuspLine s₀.segLen := Nat.cast_injective (hrec₁.trans hrec₂.symm)
    unfold lineLenRankSum at hll
    exact Nat.eq_of_mul_eq_mul_right htemp₀.1.1 (hsum₁.trans (hll.trans hsum₂.symm))
  · rw [List.map_append, List.mem_append] at hmem
    push Not at hmem
    rw [List.count_eq_zero.mpr hmem.1, List.count_eq_zero.mpr hmem.2]

/-! ### Higher-rank ground segments, parabolic inductions, and sharpness counterexamples -/

/-- Tempered trivial-character segment $[0]$ of rank $1$ on $\mathrm{GL}_1(E_v)$. -/
def unitTemperedSegGL1 : CuspidalSegment where
  cuspLine := 0
  cuspRank := 1
  segLen := 1
  initTwist := 0
/-- Classical Steinberg segment $\mathrm{St}_2 = [-1/2, 1/2]$ of rank $2$ on $\mathrm{GL}_2$. -/
def steinbergSegGL2 : CuspidalSegment where
  cuspLine := 0
  cuspRank := 1
  segLen := 2
  initTwist := -1 / 2
/-- Tempered generalized Steinberg segment $\mathrm{St}_3 = [-1, 0, 1]$ of rank $3$. -/
def steinbergSegGL3 : CuspidalSegment where
  cuspLine := 0
  cuspRank := 1
  segLen := 3
  initTwist := -1
/-- Generalized Steinberg segment $\mathrm{St}_2(\sigma)$ of rank $4$ on a rank-$2$ line. -/
def cuspDepthTwoGL2 : CuspidalSegment where
  cuspLine := 1
  cuspRank := 2
  segLen := 2
  initTwist := -1 / 2
/-- Left constituent $[-1/2]$ of the reducible linked principal series on $\mathrm{GL}_2(E_v)$. -/
def linkedLeftSeg : CuspidalSegment where
  cuspLine := 0
  cuspRank := 1
  segLen := 1
  initTwist := -1 / 2
/-- Right constituent $[1/2]$ of the reducible linked principal series on $\mathrm{GL}_2(E_v)$. -/
def linkedRightSeg : CuspidalSegment where
  cuspLine := 0
  cuspRank := 1
  segLen := 1
  initTwist := 1 / 2
/-- Non-tempered shifted Steinberg segment $[5/2, 7/2]$ unlinked from `steinbergSegGL2`. -/
def shiftedSteinbergGL2 : CuspidalSegment where
  cuspLine := 0
  cuspRank := 1
  segLen := 2
  initTwist := 5 / 2
/-- Single-segment Steinberg induction $\mathrm{St}_2$ on $\mathrm{GL}_2$ at $q_v = 2$. -/
def steinbergGL2Ind : ParabolicSegmentInd where
  qCard := 2
  segments := [steinbergSegGL2]
/-- Tempered generic induction $\mathrm{St}_3 \times \mathrm{St}_1$ of rank $4$ at $q_v = 3$. -/
def temperedGL4Ind : ParabolicSegmentInd where
  qCard := 3
  segments := [steinbergSegGL3, unitTemperedSegGL1]
/-- Tempered generic induction $\mathrm{St}_2(\mathbf{1}) \times \mathrm{St}_2(\sigma)$ of rank $6$
at $q_v = 5$. -/
def temperedGL6Ind : ParabolicSegmentInd where
  qCard := 5
  segments := [steinbergSegGL2, cuspDepthTwoGL2]
/-- Reducible linked principal series $[-1/2] \times [1/2]$ of rank $2$ at $q_v = 2$. -/
def reducibleLinkedGL2Ind : ParabolicSegmentInd where
  qCard := 2
  segments := [linkedLeftSeg, linkedRightSeg]
/-- Non-tempered unlinked generic induction $[5/2, 7/2] \times [-1/2, 1/2]$ of rank $4$. -/
def nontemperedUnlinkedGL4Ind : ParabolicSegmentInd where
  qCard := 3
  segments := [shiftedSteinbergGL2, steinbergSegGL2]
/-- Degenerate boundary induction at $q_v = 1 < 2$, violating `2 ≤ qCard`. -/
def degenerateQOneGL2Ind : ParabolicSegmentInd where
  qCard := 1
  segments := [steinbergSegGL2]
private theorem forall_two_list {α : Type*} {P : α → Prop} {a b : α} (ha : P a) (hb : P b) :
    ∀ x ∈ [a, b], P x := fun _ hx =>
  (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (fun h => (List.mem_singleton.mp h) ▸ hb)
/-- Ground verification of all structural fields of `steinbergSegGL2`. -/
theorem steinbergSegGL2_fields :
    steinbergSegGL2.cuspLine = 0 ∧ steinbergSegGL2.cuspRank = 1 ∧
      steinbergSegGL2.segLen = 2 ∧ steinbergSegGL2.initTwist = -1 / 2 := ⟨rfl, rfl, rfl, rfl⟩
/-- Ground verification of validity, terminal twist, and rank on `unitTemperedSegGL1` and
`steinbergSegGL3`. -/
theorem steinbergSegGL3_term_and_rank :
    IsProperSeg unitTemperedSegGL1 ∧ IsProperSeg steinbergSegGL3 ∧
      termTwist steinbergSegGL3 = 1 ∧ segGLRank steinbergSegGL3 = 3 := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_, rfl⟩
  unfold termTwist steinbergSegGL3
  norm_num
/-- Ground verification of temperedness and rank on `steinbergSegGL2` and `cuspDepthTwoGL2`. -/
theorem steinberg_and_depthTwo_tempered :
    IsTemperedSeg steinbergSegGL2 ∧ IsTemperedSeg cuspDepthTwoGL2 ∧
      segGLRank cuspDepthTwoGL2 = 4 ∧ SameCuspCoset steinbergSegGL2 shiftedSteinbergGL2 := by
  refine ⟨⟨⟨by decide, by decide⟩, ?_⟩, ⟨⟨by decide, by decide⟩, ?_⟩, rfl, ⟨rfl, rfl, ⟨3, ?_⟩⟩⟩
  · unfold centerTwist steinbergSegGL2
    norm_num
  · unfold centerTwist cuspDepthTwoGL2
    norm_num
  · unfold steinbergSegGL2 shiftedSteinbergGL2
    norm_num
/-- Ground verification that `steinbergSegGL3` and `unitTemperedSegGL1` are tempered segments in
the same $\mathbb{Z}$-coset that nevertheless remain unlinked. -/
theorem steinbergGL3_unit_coset_unlinked :
    IsTemperedSeg steinbergSegGL3 ∧ IsTemperedSeg unitTemperedSegGL1 ∧
      SameCuspCoset steinbergSegGL3 unitTemperedSegGL1 ∧
      ¬ AreLinked steinbergSegGL3 unitTemperedSegGL1 := by
  have gv := steinbergSegGL3_term_and_rank
  have ht₃ : IsTemperedSeg steinbergSegGL3 := ⟨gv.2.1, by
    unfold centerTwist steinbergSegGL3
    norm_num⟩
  have ht₁ : IsTemperedSeg unitTemperedSegGL1 := ⟨gv.1, by
    unfold centerTwist unitTemperedSegGL1
    norm_num⟩
  refine ⟨ht₃, ht₁, ⟨rfl, rfl, ⟨1, ?_⟩⟩, not_areLinked_of_isTemperedSeg ht₃ ht₁⟩
  unfold steinbergSegGL3 unitTemperedSegGL1
  norm_num
/-- Ground verification that `linkedLeftSeg` precedes `linkedRightSeg` and merges to
`steinbergSegGL2`. -/
theorem linkedPair_merges_to_steinbergGL2 :
    PrecedesSeg linkedLeftSeg linkedRightSeg ∧ AreLinked linkedLeftSeg linkedRightSeg ∧
      mergedUnionSeg linkedLeftSeg linkedRightSeg = steinbergSegGL2 := by
  have hp : PrecedesSeg linkedLeftSeg linkedRightSeg := by
    unfold PrecedesSeg SameCuspCoset termTwist linkedLeftSeg linkedRightSeg
    exact ⟨⟨rfl, rfl, ⟨1, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
  refine ⟨hp, Or.inl hp, cuspidalSegment_ext rfl rfl ?_ rfl⟩
  change (termTwist linkedRightSeg - linkedLeftSeg.initTwist + 1).num.toNat = 2
  have hq : termTwist linkedRightSeg - linkedLeftSeg.initTwist + 1 = (2 : ℚ) := by
    unfold termTwist linkedLeftSeg linkedRightSeg
    norm_num
  rw [hq]
  rfl
/-- Second independent ground verification of `PrecedesSeg` and `AreLinked`. -/
theorem unitSeg_precedes_rightShift :
    PrecedesSeg linkedRightSeg { cuspLine := 0, cuspRank := 1, segLen := 2, initTwist := 3 / 2 } ∧
      AreLinked linkedRightSeg
        { cuspLine := 0, cuspRank := 1, segLen := 2, initTwist := 3 / 2 } := by
  have hp : PrecedesSeg linkedRightSeg
      { cuspLine := 0, cuspRank := 1, segLen := 2, initTwist := 3 / 2 } := by
    unfold PrecedesSeg SameCuspCoset termTwist linkedRightSeg
    exact ⟨⟨rfl, rfl, ⟨1, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
  exact ⟨hp, Or.inl hp⟩
/-- Ground verification of rank-$4$ tempered generic induction `temperedGL4Ind` ($q_v = 3$). -/
theorem temperedGL4Ind_properties :
    temperedGL4Ind.qCard = 3 ∧ indGLRank temperedGL4Ind = 4 ∧
      IsTemperedGenericInd temperedGL4Ind ∧ IsStandardOrdered temperedGL4Ind := by
  have hs := steinbergGL3_unit_coset_unlinked
  have ht4 : IsTemperedGenericInd temperedGL4Ind :=
    ⟨⟨by decide, by decide, forall_two_list hs.1.1 hs.2.1.1⟩, forall_two_list hs.1 hs.2.1⟩
  refine ⟨rfl, rfl, ht4, List.pairwise_cons.mpr ⟨fun s hmem => ?_, List.pairwise_singleton _ _⟩⟩
  rcases List.mem_singleton.mp hmem with rfl
  rw [hs.1.2, hs.2.1.2]
/-- Ground verification of rank-$6$ tempered generic induction `temperedGL6Ind` ($q_v = 5$). -/
theorem temperedGL6Ind_properties :
    temperedGL6Ind.qCard = 5 ∧ indGLRank temperedGL6Ind = 6 ∧
      IsTemperedGenericInd temperedGL6Ind ∧ IsGenericIrreducibleInd temperedGL6Ind := by
  have hs := steinberg_and_depthTwo_tempered
  have ht6 : IsTemperedGenericInd temperedGL6Ind :=
    ⟨⟨by decide, by decide, forall_two_list hs.1.1 hs.2.1.1⟩, forall_two_list hs.1 hs.2.1⟩
  exact ⟨rfl, rfl, ht6, isGenericIrreducible_of_tempered ht6⟩
/-- Ground verification of admissibility and ambient general linear ranks on
`reducibleLinkedGL2Ind`, `nontemperedUnlinkedGL4Ind`, and `degenerateQOneGL2Ind`. -/
theorem linked_and_shifted_ind_ranks :
    IsAdmissibleInd reducibleLinkedGL2Ind ∧ IsAdmissibleInd nontemperedUnlinkedGL4Ind ∧
      indGLRank nontemperedUnlinkedGL4Ind = 4 ∧ indGLRank degenerateQOneGL2Ind = 2 :=
  ⟨⟨by decide, by decide, forall_two_list ⟨by decide, by decide⟩ ⟨by decide, by decide⟩⟩,
    ⟨by decide, by decide, forall_two_list ⟨by decide, by decide⟩ ⟨by decide, by decide⟩⟩,
    rfl, rfl⟩
/-- Sharpness Counterexample (a): dropping `centerTwist = 0` allows `reducibleLinkedGL2Ind` to be
linked and reducible while sharing the same `indCharPoly` as `steinbergGL2Ind`. -/
theorem reducibleLinkedGL2Ind_sharpness :
    IsAdmissibleInd reducibleLinkedGL2Ind ∧ whittakerMult reducibleLinkedGL2Ind = 1 ∧
      ¬ IsGenericIrreducibleInd reducibleLinkedGL2Ind ∧
      ∀ line : ℕ, indCharPoly reducibleLinkedGL2Ind line = indCharPoly steinbergGL2Ind line := by
  have hadm : IsAdmissibleInd reducibleLinkedGL2Ind := linked_and_shifted_ind_ranks.1
  have hnlink : ¬ IsUnlinkedInd reducibleLinkedGL2Ind := fun h =>
    (List.pairwise_cons.mp h).1 linkedRightSeg (List.mem_singleton.mpr rfl)
      linkedPair_merges_to_steinbergGL2.2.1
  refine ⟨hadm, whittakerMult_eq_one_of_admissible hadm, fun hg => hnlink hg.2, fun line => ?_⟩
  have hm := linkedPair_merges_to_steinbergGL2
  have hpoly := segCharPoly_merged_eq_mul hm.1 line
  have hq : termTwist linkedLeftSeg - linkedRightSeg.initTwist + 1 = 0 := by
    unfold termTwist linkedLeftSeg linkedRightSeg
    norm_num
  have hz : (mergedInterSeg linkedLeftSeg linkedRightSeg).segLen = 0 := by
    change (termTwist linkedLeftSeg - linkedRightSeg.initTwist + 1).num.toNat = 0
    rw [hq]
    rfl
  have hi_one : segCharPoly (mergedInterSeg linkedLeftSeg linkedRightSeg) line = 1 := by
    unfold segCharPoly segTwistFinset
    rw [hz]
    simp
  rw [hm.2.2, hi_one, mul_one] at hpoly
  unfold indCharPoly reducibleLinkedGL2Ind steinbergGL2Ind
  simp [hpoly]
/-- Sharpness Counterexample (b): `nontemperedUnlinkedGL4Ind` is unlinked, generic, and
irreducible on $\mathrm{GL}_4$, yet fails `IsTemperedGenericInd` (`centralTwistSum = 6`). -/
theorem nontemperedUnlinkedGL4Ind_sharpness :
    IsGenericIrreducibleInd nontemperedUnlinkedGL4Ind ∧
      IsStandardOrdered nontemperedUnlinkedGL4Ind ∧
      centralTwistSum nontemperedUnlinkedGL4Ind = 6 ∧
      ¬ IsTemperedGenericInd nontemperedUnlinkedGL4Ind := by
  have hunl : IsUnlinkedInd nontemperedUnlinkedGL4Ind := by
    refine List.pairwise_cons.mpr ⟨fun s hs hlink => ?_, List.pairwise_singleton _ _⟩
    rcases List.mem_singleton.mp hs with rfl
    rcases hlink with hp | hp
    · unfold PrecedesSeg shiftedSteinbergGL2 steinbergSegGL2 at hp
      norm_num at hp
    · unfold PrecedesSeg termTwist shiftedSteinbergGL2 steinbergSegGL2 at hp
      norm_num at hp
  have hstd : IsStandardOrdered nontemperedUnlinkedGL4Ind := by
    refine List.pairwise_cons.mpr ⟨fun s hs => ?_, List.pairwise_singleton _ _⟩
    rcases List.mem_singleton.mp hs with rfl
    unfold centerTwist shiftedSteinbergGL2 steinbergSegGL2
    norm_num
  have hcsum : centralTwistSum nontemperedUnlinkedGL4Ind = 6 := by
    unfold centralTwistSum nontemperedUnlinkedGL4Ind segGLRank centerTwist shiftedSteinbergGL2
      steinbergSegGL2
    norm_num
  exact ⟨⟨linked_and_shifted_ind_ranks.2.1, hunl⟩, hstd, hcsum,
    fun htemp => by linarith [centralTwistSum_zero_of_tempered htemp]⟩
/-- Sharpness Counterexample (c): `degenerateQOneGL2Ind` has unlinked valid segments, yet violates
`2 ≤ qCard`, failing `IsAdmissibleInd` and yielding `whittakerMult = 0`. -/
theorem degenerateQOneGL2Ind_sharpness :
    degenerateQOneGL2Ind.segments = [steinbergSegGL2] ∧ IsUnlinkedInd degenerateQOneGL2Ind ∧
      ¬ IsAdmissibleInd degenerateQOneGL2Ind ∧ whittakerMult degenerateQOneGL2Ind = 0 := by
  have hunl : IsUnlinkedInd degenerateQOneGL2Ind := List.pairwise_singleton _ _
  have hnadm : ¬ IsAdmissibleInd degenerateQOneGL2Ind := fun h => absurd h.1 (by decide)
  exact ⟨rfl, hunl, hnadm, whittakerMult_zero_of_inadmissible hnadm⟩

end RepresentationTheory.PAdicGroups.ZelevinskySegmentInd

end

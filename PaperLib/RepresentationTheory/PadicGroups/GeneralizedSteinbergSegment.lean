module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Zelevinsky Supercuspidal Segments, Parabolic Ladders, and Generalized Steinberg Products

This module develops Zelevinsky supercuspidal segments $\Delta = [\rho\nu^a, \rho\nu^{a+k-1}]$ on
$\mathrm{GL}_{kd}(F_v)$ over a non-Archimedean local field $F_v$ ($q_v \ge 2$), the Boolean
cut-filtration of the parabolic ladder $\rho\nu^a \times \dots \times \rho\nu^{a+k-1}$ of length
$2^{k-1}$, Euler-Poincare alternating inversion isolating the generalized Steinberg quotient
$Q(\Delta) = \mathrm{St}_k(\rho)$, the reversed normalized Jacquet restriction formula, and the
$2 \times 2$ Bruhat-Mackey double-coset filtration characterizing reducibility of $Q(\Delta_1)
\times Q(\Delta_2)$.

## Main declarations

* `PadicGroups.GeneralizedSteinbergSegment.SupercuspidalSegment` and
  `PadicGroups.GeneralizedSteinbergSegment.segmentsLinked_iff_interval_geometry`.
* `PadicGroups.GeneralizedSteinbergSegment.alternatingLadderResolution_eq_steinbergStratumClass`
  and `PadicGroups.GeneralizedSteinbergSegment.steinbergJacquetSlice`.
* `PadicGroups.GeneralizedSteinbergSegment.MackeyTransferMatrix`,
  `PadicGroups.GeneralizedSteinbergSegment.isReducibleSteinbergProduct_iff_segmentsLinked`, and
  `PadicGroups.GeneralizedSteinbergSegment.steinbergProductClass_of_linked`.

## Source correspondence

* A. V. Zelevinsky, *Induced representations of reductive $p$-adic groups. II. On irreducible
  representations of $GL(n)$*, Ann. Sci. Ecole Norm. Sup. (4) 13 (1980), 165-210, Sections 1-4, 9.
* F. Rodier, *Representations de $GL(n, k)$ ou $k$ est un corps $p$-adique*, Seminaire Bourbaki,
  Vol. 1981/82, Exp. No. 587, Asterisque 92-93 (1982), 201-218, Sections 2-3.
-/

public section

namespace PadicGroups.GeneralizedSteinbergSegment

/-! ### Supercuspidal Segments, Unramified Twist Scales, and Interval Invariants -/

/-- Real valuation scaling factor $q_v^{-m}$ attached to the unramified determinant twist $\nu^m$
($m \in \mathbb{Z}$) over a non-Archimedean local field of residue cardinality $q_v$. -/
noncomputable def unramifiedTwistScale (q : ℕ) (m : ℤ) : ℝ := (q : ℝ) ^ (-m)
/-- At exponent $m = 0$, the unramified determinant twist scale evaluates to $1$. -/
@[scoped simp] theorem unramifiedTwistScale_zero (q : ℕ) : unramifiedTwistScale q 0 = 1 := by
  simp only [unramifiedTwistScale, neg_zero, zpow_zero]
/-- Strict positivity $q_v^{-m} > 0$ and non-vanishing of `unramifiedTwistScale` for $q_v > 1$. -/
theorem unramifiedTwistScale_pos {q : ℕ} (hq : 1 < q) (m : ℤ) :
    0 < unramifiedTwistScale q m ∧ unramifiedTwistScale q m ≠ 0 :=
  have hpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < unramifiedTwistScale q m := zpow_pos hpos (-m)
  ⟨hp, ne_of_gt hp⟩
/-- Multiplicativity $q_v^{-(m_1 + m_2)} = q_v^{-m_1} q_v^{-m_2}$ of twist scales for $q_v > 1$. -/
theorem unramifiedTwistScale_add {q : ℕ} (hq : 1 < q) (m₁ m₂ : ℤ) :
    unramifiedTwistScale q (m₁ + m₂) =
      unramifiedTwistScale q m₁ * unramifiedTwistScale q m₂ := by
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
  unfold unramifiedTwistScale
  rw [show -(m₁ + m₂) = -m₁ + -m₂ by ring, zpow_add₀ hq0]
/-- Inversion law $q_v^{m} = (q_v^{-m})^{-1}$ for opposite twist exponents when $q_v > 1$. -/
theorem unramifiedTwistScale_neg {q : ℕ} (hq : 1 < q) (m : ℤ) :
    unramifiedTwistScale q (-m) = (unramifiedTwistScale q m)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← unramifiedTwistScale_add hq (-m) m, neg_add_cancel, unramifiedTwistScale_zero])
/-- Strict antitone monotonicity and injectivity of $m \mapsto q_v^{-m}$ for $q_v > 1$. -/
theorem unramifiedTwistScale_strictAnti {q : ℕ} (hq : 1 < q) :
    StrictAnti (unramifiedTwistScale q) ∧ Function.Injective (unramifiedTwistScale q) :=
  have hsa : StrictAnti (unramifiedTwistScale q) :=
    fun _ _ hm ↦ zpow_lt_zpow_right₀ (Nat.one_lt_cast.mpr hq) (neg_lt_neg hm)
  ⟨hsa, hsa.injective⟩
/-- Combinatorial coordinate record of a Zelevinsky supercuspidal segment
$\Delta = [\rho\nu^a, \rho\nu^{a+k-1}]$ on $\mathrm{GL}_{kd}(F_v)$. -/
structure SupercuspidalSegment where
  /-- Discrete identifier labeling the untwisted supercuspidal inertial line of $\rho$. -/
  lineTag : ℕ
  /-- Matrix degree $d$ of the base irreducible supercuspidal representation $\rho$. -/
  cuspidalDeg : ℕ
  /-- Initial integer exponent $a \in \mathbb{Z}$ in $\Delta = [\rho\nu^a, \rho\nu^{a+k-1}]$. -/
  initExp : ℤ
  /-- Number $k$ of consecutive $\nu$-shifted supercuspidal factors in the segment. -/
  segLen : ℕ
  /-- Auxiliary integer parameter tracking an unramified central-character shift. -/
  centralTwist : ℤ
/-- Extensionality for `SupercuspidalSegment` across all five defining coordinates. -/
@[scoped ext] theorem supercuspidalSegment_ext {s₁ s₂ : SupercuspidalSegment}
    (hline : s₁.lineTag = s₂.lineTag) (hdeg : s₁.cuspidalDeg = s₂.cuspidalDeg)
    (hinit : s₁.initExp = s₂.initExp) (hlen : s₁.segLen = s₂.segLen)
    (htw : s₁.centralTwist = s₂.centralTwist) : s₁ = s₂ := by
  rcases s₁ with ⟨_, _, _, _, _⟩
  rcases s₂ with ⟨_, _, _, _, _⟩
  dsimp only at hline hdeg hinit hlen htw
  subst hline hdeg hinit hlen htw
  rfl
/-- Scoped constructive decidable equality on `SupercuspidalSegment`. -/
scoped instance instDecidableEqSupercuspidalSegment : DecidableEq SupercuspidalSegment :=
  fun s₁ s₂ ↦
    if h : s₁.lineTag = s₂.lineTag ∧ s₁.cuspidalDeg = s₂.cuspidalDeg ∧
        s₁.initExp = s₂.initExp ∧ s₁.segLen = s₂.segLen ∧
        s₁.centralTwist = s₂.centralTwist then
      isTrue (supercuspidalSegment_ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    else
      isFalse fun heq ↦ h ⟨congrArg _ heq, congrArg _ heq, congrArg _ heq,
        congrArg _ heq, congrArg _ heq⟩
/-- Non-emptiness condition $d \ge 1$ and $k \ge 1$ on a `SupercuspidalSegment`. -/
def IsNonemptySegment (s : SupercuspidalSegment) : Prop := 1 ≤ s.cuspidalDeg ∧ 1 ≤ s.segLen
/-- Composite general-rank predicate $d \ge 1$, $k \ge 1$, and $n = kd \ge 2$. -/
def IsCompositeRankSegment (s : SupercuspidalSegment) : Prop :=
  IsNonemptySegment s ∧ 2 ≤ s.cuspidalDeg * s.segLen
/-- Terminal exponent $b = a + k - 1 \in \mathbb{Z}$ of $\Delta = [\rho\nu^a, \rho\nu^b]$. -/
def endExp (s : SupercuspidalSegment) : ℤ := s.initExp + (s.segLen : ℤ) - 1
/-- Total matrix rank $n = kd$ of the ambient general linear group $\mathrm{GL}_{kd}(F_v)$. -/
def segmentDegree (s : SupercuspidalSegment) : ℕ := s.cuspidalDeg * s.segLen
/-- Finite integer interval $[a, b] \cap \mathbb{Z}$ of twist exponents occurring in $\Delta$. -/
def exponentInterval (s : SupercuspidalSegment) : Finset ℤ := Finset.Icc s.initExp (endExp s)
/-- Doubled midpoint exponent $a + b \in \mathbb{Z}$ of $\Delta$. -/
def twiceMidpointExp (s : SupercuspidalSegment) : ℤ := s.initExp + endExp s
/-- Sum $\sum_{x \in [a, b]} x$ of all integer twist exponents in $\Delta$. -/
def segmentExponentSum (s : SupercuspidalSegment) : ℤ := ∑ x ∈ exponentInterval s, x
/-- Contragredient segment $\widetilde{\Delta} = [\tilde{\rho}\nu^{-b}, \tilde{\rho}\nu^{-a}]$. -/
def contragredientSegment (dualLine : ℕ → ℕ) (s : SupercuspidalSegment) :
    SupercuspidalSegment :=
  ⟨dualLine s.lineTag, s.cuspidalDeg, -endExp s, s.segLen, -s.centralTwist⟩
/-- Exponent-and-length translation operator on the same supercuspidal inertial line. -/
def shiftSegment (deltaExp : ℤ) (newLen : ℕ) (newTwist : ℤ)
    (s : SupercuspidalSegment) : SupercuspidalSegment :=
  ⟨s.lineTag, s.cuspidalDeg, s.initExp + deltaExp, newLen, newTwist⟩
/-- Evaluation of `endExp` on a singleton segment of length $k = 1$. -/
theorem endExp_of_segLen_eq_one {s : SupercuspidalSegment} (hs : s.segLen = 1) :
    endExp s = s.initExp := by
  rw [endExp, hs, Nat.cast_one, add_sub_cancel_right]
/-- Ordering $a \le b$ between initial and terminal exponents for $k \ge 1$. -/
theorem initExp_le_endExp {s : SupercuspidalSegment} (hs : 1 ≤ s.segLen) :
    s.initExp ≤ endExp s := by
  unfold endExp
  omega
/-- Membership characterization $x \in \mathrm{exponentInterval}(s) \iff a \le x \le b$. -/
@[scoped simp] theorem mem_exponentInterval_iff {s : SupercuspidalSegment} {x : ℤ} :
    x ∈ exponentInterval s ↔ s.initExp ≤ x ∧ x ≤ endExp s := Finset.mem_Icc
/-- Endpoint membership $a \in [a, b]$ and $b \in [a, b]$ for non-empty segments ($k \ge 1$). -/
theorem endpoints_mem_exponentInterval {s : SupercuspidalSegment} (hs : 1 ≤ s.segLen) :
    s.initExp ∈ exponentInterval s ∧ endExp s ∈ exponentInterval s :=
  ⟨Finset.mem_Icc.mpr ⟨le_rfl, initExp_le_endExp hs⟩,
   Finset.mem_Icc.mpr ⟨initExp_le_endExp hs, le_rfl⟩⟩
/-- Exact cardinality $|[a, a + k - 1] \cap \mathbb{Z}| = k$ of the exponent interval. -/
@[scoped simp] theorem card_exponentInterval (s : SupercuspidalSegment) :
    (exponentInterval s).card = s.segLen := by
  unfold exponentInterval endExp
  rw [Int.card_Icc, show s.initExp + (s.segLen : ℤ) - 1 + 1 - s.initExp = s.segLen by ring,
    Int.toNat_natCast]
/-- Equivalence between non-emptiness of `exponentInterval s` and $1 \le k$. -/
theorem exponentInterval_nonempty_iff (s : SupercuspidalSegment) :
    (exponentInterval s).Nonempty ↔ 1 ≤ s.segLen := by
  rw [← Finset.card_pos, card_exponentInterval]
  omega
/-- Gauss's identity $2 \sum_{x \in \Delta} x = k (a + b)$ for the central-character exponent. -/
theorem two_mul_segmentExponentSum (s : SupercuspidalSegment) :
    2 * segmentExponentSum s = (s.segLen : ℤ) * twiceMidpointExp s := by
  unfold segmentExponentSum exponentInterval twiceMidpointExp endExp
  induction s.segLen with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    ring
  | succ k ih =>
    have hsplit : Finset.Icc s.initExp (s.initExp + ((k + 1 : ℕ) : ℤ) - 1) =
        insert (s.initExp + (k : ℤ)) (Finset.Icc s.initExp (s.initExp + (k : ℤ) - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : s.initExp + (k : ℤ) ∉ Finset.Icc s.initExp (s.initExp + (k : ℤ) - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot, mul_add, ih]
    push_cast
    ring
/-- Interval equality on non-empty segments uniquely determines `initExp` and `segLen`. -/
theorem exponentInterval_eq_iff {s₁ s₂ : SupercuspidalSegment}
    (h₁ : IsNonemptySegment s₁) (h₂ : IsNonemptySegment s₂) :
    exponentInterval s₁ = exponentInterval s₂ ↔
      s₁.initExp = s₂.initExp ∧ s₁.segLen = s₂.segLen := by
  refine ⟨fun heq ↦ ?_, fun ⟨hinit, hlen⟩ ↦ ?_⟩
  · have hlen : s₁.segLen = s₂.segLen := by
      rw [← card_exponentInterval s₁, heq, card_exponentInterval s₂]
    have hm1 := mem_exponentInterval_iff.mp (heq ▸ (endpoints_mem_exponentInterval h₁.2).1)
    have hm2 := mem_exponentInterval_iff.mp (heq.symm ▸ (endpoints_mem_exponentInterval h₂.2).1)
    exact ⟨le_antisymm hm2.1 hm1.1, hlen⟩
  · unfold exponentInterval endExp
    rw [hinit, hlen]
/-- Complete determination of a non-empty segment by `(lineTag, cuspidalDeg, exponentInterval,
centralTwist)`. -/
theorem nonemptySegment_eq_of_invariants {s₁ s₂ : SupercuspidalSegment}
    (h₁ : IsNonemptySegment s₁) (h₂ : IsNonemptySegment s₂)
    (hline : s₁.lineTag = s₂.lineTag) (hdeg : s₁.cuspidalDeg = s₂.cuspidalDeg)
    (hint : exponentInterval s₁ = exponentInterval s₂)
    (htw : s₁.centralTwist = s₂.centralTwist) : s₁ = s₂ :=
  let ⟨hinit, hlen⟩ := (exponentInterval_eq_iff h₁ h₂).mp hint
  supercuspidalSegment_ext hline hdeg hinit hlen htw
/-- Terminal exponent $\mathrm{endExp}(\widetilde{\Delta}) = -a$ of the contragredient segment. -/
@[scoped simp] theorem endExp_contragredientSegment (dualLine : ℕ → ℕ)
    (s : SupercuspidalSegment) : endExp (contragredientSegment dualLine s) = -s.initExp := by
  simp only [contragredientSegment, endExp]
  ring
/-- Negation $\mathrm{twiceMidpointExp}(\widetilde{\Delta}) = -\mathrm{twiceMidpointExp}(\Delta)$
under contragredient duality. -/
@[scoped simp] theorem twiceMidpointExp_contragredientSegment (dualLine : ℕ → ℕ)
    (s : SupercuspidalSegment) :
    twiceMidpointExp (contragredientSegment dualLine s) = -twiceMidpointExp s := by
  simp only [twiceMidpointExp, endExp_contragredientSegment]
  unfold contragredientSegment
  ring
/-- Involutivity $\widetilde{\widetilde{\Delta}} = \Delta$ whenever `dualLine` is involutive. -/
theorem contragredientSegment_involutive {dualLine : ℕ → ℕ} (hinv : Function.Involutive dualLine) :
    Function.Involutive (contragredientSegment dualLine) := fun s ↦
  supercuspidalSegment_ext (hinv s.lineTag) rfl
    (by
      change -endExp (contragredientSegment dualLine s) = s.initExp
      rw [endExp_contragredientSegment, neg_neg])
    rfl (neg_neg s.centralTwist)

/-! ### Zelevinsky Precedence, Linkedness, and Geometric Interval Equivalence -/

/-- Strict interval-shift inequalities $a_1 < a_2 \le b_1 + 1$ and $b_1 < b_2$ characterizing
Zelevinsky segment precedence along a common cuspidal line. -/
def PrecedesExponentOrder (s₁ s₂ : SupercuspidalSegment) : Prop :=
  s₁.initExp < s₂.initExp ∧ s₂.initExp ≤ endExp s₁ + 1 ∧ endExp s₁ < endExp s₂
/-- Zelevinsky precedence $\Delta_1 \prec \Delta_2$ between non-empty segments on the same
supercuspidal line: $a_1 < a_2 \le b_1 + 1$ and $b_1 < b_2$. -/
def SegmentPrecedes (s₁ s₂ : SupercuspidalSegment) : Prop :=
  s₁.lineTag = s₂.lineTag ∧ s₁.cuspidalDeg = s₂.cuspidalDeg ∧
    IsNonemptySegment s₁ ∧ IsNonemptySegment s₂ ∧ PrecedesExponentOrder s₁ s₂
/-- Projection from `SegmentPrecedes` onto `PrecedesExponentOrder`. -/
theorem segmentPrecedes_exponentOrder {s₁ s₂ : SupercuspidalSegment}
    (h : SegmentPrecedes s₁ s₂) : PrecedesExponentOrder s₁ s₂ := h.2.2.2.2
/-- Symmetric linkedness relation: $\Delta_1 \prec \Delta_2$ or $\Delta_2 \prec \Delta_1$. -/
def SegmentsLinked (s₁ s₂ : SupercuspidalSegment) : Prop :=
  SegmentPrecedes s₁ s₂ ∨ SegmentPrecedes s₂ s₁
/-- Irreflexivity of `SegmentPrecedes`. -/
theorem segmentPrecedes_irrefl (s : SupercuspidalSegment) : ¬ SegmentPrecedes s s :=
  fun h ↦ lt_irrefl s.initExp h.2.2.2.2.1
/-- Strict asymmetry of `SegmentPrecedes`. -/
theorem segmentPrecedes_asymm {s₁ s₂ : SupercuspidalSegment} (h : SegmentPrecedes s₁ s₂) :
    ¬ SegmentPrecedes s₂ s₁ := fun hrev ↦ lt_asymm h.2.2.2.2.1 hrev.2.2.2.2.1
/-- Strict increase $a_1 + b_1 < a_2 + b_2$ of doubled midpoint exponents under precedence. -/
theorem twiceMidpointExp_lt_of_segmentPrecedes {s₁ s₂ : SupercuspidalSegment}
    (h : SegmentPrecedes s₁ s₂) : twiceMidpointExp s₁ < twiceMidpointExp s₂ := by
  unfold twiceMidpointExp
  linarith [h.2.2.2.2.1, h.2.2.2.2.2.2]
/-- Symmetry of `SegmentsLinked`. -/
theorem segmentsLinked_comm {s₁ s₂ : SupercuspidalSegment} :
    SegmentsLinked s₁ s₂ ↔ SegmentsLinked s₂ s₁ := or_comm
/-- Irreflexivity of `SegmentsLinked`. -/
theorem segmentsLinked_irrefl (s : SupercuspidalSegment) : ¬ SegmentsLinked s s :=
  fun h ↦ h.elim (segmentPrecedes_irrefl s) (segmentPrecedes_irrefl s)
/-- Order-reversing duality $\Delta_1 \prec \Delta_2 \implies \widetilde{\Delta}_2 \prec
\widetilde{\Delta}_1$ under contragredient involution. -/
theorem segmentPrecedes_contragredient_swap (dualLine : ℕ → ℕ)
    {s₁ s₂ : SupercuspidalSegment} (h : SegmentPrecedes s₁ s₂) :
    SegmentPrecedes (contragredientSegment dualLine s₂)
      (contragredientSegment dualLine s₁) := by
  rcases h with ⟨hline, hdeg, hne1, hne2, ha, hgap, hb⟩
  refine ⟨congrArg dualLine hline.symm, hdeg.symm, hne2, hne1,
    neg_lt_neg hb, ?_, by simp only [endExp_contragredientSegment, neg_lt_neg_iff, ha]⟩
  rw [endExp_contragredientSegment]
  change -endExp s₁ ≤ -s₂.initExp + 1
  omega
/-- Contragredient preservation of `SegmentsLinked`. -/
theorem segmentsLinked_contragredient (dualLine : ℕ → ℕ)
    {s₁ s₂ : SupercuspidalSegment} (h : SegmentsLinked s₁ s₂) :
    SegmentsLinked (contragredientSegment dualLine s₁)
      (contragredientSegment dualLine s₂) :=
  h.elim (fun h12 ↦ Or.inr (segmentPrecedes_contragredient_swap dualLine h12))
    (fun h21 ↦ Or.inl (segmentPrecedes_contragredient_swap dualLine h21))
private lemma interval_geometry_of_segmentPrecedes {s₁ s₂ : SupercuspidalSegment}
    (h : SegmentPrecedes s₁ s₂) :
    ¬ (exponentInterval s₁ ⊆ exponentInterval s₂) ∧
      ¬ (exponentInterval s₂ ⊆ exponentInterval s₁) ∧
      exponentInterval s₁ ∪ exponentInterval s₂ =
        Finset.Icc (min s₁.initExp s₂.initExp) (max (endExp s₁) (endExp s₂)) := by
  rcases h with ⟨_, _, hne1, hne2, ha, hgap, hb⟩
  refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_, ?_⟩
  · linarith [(mem_exponentInterval_iff.mp (hsub (endpoints_mem_exponentInterval hne1.2).1)).1]
  · linarith [(mem_exponentInterval_iff.mp (hsub (endpoints_mem_exponentInterval hne2.2).2)).2]
  · rw [min_eq_left (le_of_lt ha), max_eq_right (le_of_lt hb)]
    ext x
    simp only [Finset.mem_union, mem_exponentInterval_iff, Finset.mem_Icc]
    omega
private lemma precedes_of_lt_and_union_icc {s₁ s₂ : SupercuspidalSegment}
    (h₁ : IsNonemptySegment s₁) (h₂ : IsNonemptySegment s₂)
    (hline : s₁.lineTag = s₂.lineTag) (hdeg : s₁.cuspidalDeg = s₂.cuspidalDeg)
    (ha : s₁.initExp < s₂.initExp) (hn21 : ¬ (exponentInterval s₂ ⊆ exponentInterval s₁))
    (hunion : exponentInterval s₁ ∪ exponentInterval s₂ =
      Finset.Icc (min s₁.initExp s₂.initExp) (max (endExp s₁) (endExp s₂))) :
    SegmentPrecedes s₁ s₂ := by
  have h1le := initExp_le_endExp h₁.2
  have hblt : endExp s₁ < endExp s₂ := by
    by_contra hnot
    exact hn21 fun x hx ↦ mem_exponentInterval_iff.mpr
      ⟨by linarith [(mem_exponentInterval_iff.mp hx).1],
       by linarith [(mem_exponentInterval_iff.mp hx).2]⟩
  have hmem : endExp s₁ + 1 ∈
      Finset.Icc (min s₁.initExp s₂.initExp) (max (endExp s₁) (endExp s₂)) := by
    rw [Finset.mem_Icc, min_eq_left (le_of_lt ha), max_eq_right (le_of_lt hblt)]
    omega
  rw [← hunion, Finset.mem_union, mem_exponentInterval_iff, mem_exponentInterval_iff] at hmem
  exact ⟨hline, hdeg, h₁, h₂, ha, by omega, hblt⟩
private lemma subset_of_init_eq_end_le {s₁ s₂ : SupercuspidalSegment}
    (heq : s₁.initExp = s₂.initExp) (hle : endExp s₁ ≤ endExp s₂) :
    exponentInterval s₁ ⊆ exponentInterval s₂ := fun x hx ↦
  mem_exponentInterval_iff.mpr ⟨by linarith [(mem_exponentInterval_iff.mp hx).1],
    by linarith [(mem_exponentInterval_iff.mp hx).2]⟩
/-- Zelevinsky's geometric interval criterion: on a shared supercuspidal line, non-empty segments
are linked iff neither interval contains the other and their union is a single interval. -/
theorem segmentsLinked_iff_interval_geometry {s₁ s₂ : SupercuspidalSegment}
    (h₁ : IsNonemptySegment s₁) (h₂ : IsNonemptySegment s₂)
    (hline : s₁.lineTag = s₂.lineTag) (hdeg : s₁.cuspidalDeg = s₂.cuspidalDeg) :
    SegmentsLinked s₁ s₂ ↔
      ¬ (exponentInterval s₁ ⊆ exponentInterval s₂) ∧
        ¬ (exponentInterval s₂ ⊆ exponentInterval s₁) ∧
        exponentInterval s₁ ∪ exponentInterval s₂ =
          Finset.Icc (min s₁.initExp s₂.initExp) (max (endExp s₁) (endExp s₂)) := by
  refine ⟨?_, fun ⟨hn12, hn21, hunion⟩ ↦ ?_⟩
  · rintro (h12 | h21)
    · exact interval_geometry_of_segmentPrecedes h12
    · rcases interval_geometry_of_segmentPrecedes h21 with ⟨hn21, hn12, hunion⟩
      rw [Finset.union_comm, min_comm, max_comm] at hunion
      exact ⟨hn12, hn21, hunion⟩
  · have hane : s₁.initExp ≠ s₂.initExp := fun heq ↦ (le_total (endExp s₁) (endExp s₂)).elim
      (fun hble ↦ hn12 (subset_of_init_eq_end_le heq hble))
      (fun hble ↦ hn21 (subset_of_init_eq_end_le heq.symm hble))
    rcases lt_or_gt_of_ne hane with ha | ha
    · exact Or.inl (precedes_of_lt_and_union_icc h₁ h₂ hline hdeg ha hn21 hunion)
    · rw [Finset.union_comm, min_comm, max_comm] at hunion
      exact Or.inr (precedes_of_lt_and_union_icc h₂ h₁ hline.symm hdeg.symm ha hn12 hunion)
/-- Union segment $\Delta_1 \cup \Delta_2$ attached to a linked pair on the same cuspidal line. -/
def unionSegment (s₁ s₂ : SupercuspidalSegment) : SupercuspidalSegment :=
  ⟨s₁.lineTag, s₁.cuspidalDeg, min s₁.initExp s₂.initExp,
    (exponentInterval s₁ ∪ exponentInterval s₂).card, s₁.centralTwist + s₂.centralTwist⟩
/-- Overlap length $|\Delta_1 \cap \Delta_2|$ of two supercuspidal segments. -/
def overlapLen (s₁ s₂ : SupercuspidalSegment) : ℕ :=
  (exponentInterval s₁ ∩ exponentInterval s₂).card
/-- Intersection segment $\Delta_1 \cap \Delta_2$ with normalized zero auxiliary twist. -/
def overlapSegment (s₁ s₂ : SupercuspidalSegment) : SupercuspidalSegment :=
  ⟨s₁.lineTag, s₁.cuspidalDeg, max s₁.initExp s₂.initExp, overlapLen s₁ s₂, 0⟩
/-- Symmetry of `overlapLen`. -/
@[scoped simp] theorem overlapLen_comm (s₁ s₂ : SupercuspidalSegment) :
    overlapLen s₁ s₂ = overlapLen s₂ s₁ := by
  simp only [overlapLen, Finset.inter_comm]
/-- Upper bounds `overlapLen s₁ s₂ ≤ s₁.segLen` and `overlapLen s₁ s₂ ≤ s₂.segLen`. -/
theorem overlapLen_le_segLen (s₁ s₂ : SupercuspidalSegment) :
    overlapLen s₁ s₂ ≤ s₁.segLen ∧ overlapLen s₁ s₂ ≤ s₂.segLen :=
  ⟨(Finset.card_le_card Finset.inter_subset_left).trans_eq (card_exponentInterval s₁),
   (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_exponentInterval s₂)⟩
/-- Commutativity of `unionSegment` and `overlapSegment` for segments on the same cuspidal line. -/
theorem union_and_overlapSegment_comm_of_same_line {s₁ s₂ : SupercuspidalSegment}
    (hline : s₁.lineTag = s₂.lineTag) (hdeg : s₁.cuspidalDeg = s₂.cuspidalDeg) :
    unionSegment s₁ s₂ = unionSegment s₂ s₁ ∧ overlapSegment s₁ s₂ = overlapSegment s₂ s₁ :=
  ⟨supercuspidalSegment_ext hline hdeg (min_comm _ _)
    (by simp only [unionSegment, Finset.union_comm]) (add_comm _ _),
   supercuspidalSegment_ext hline hdeg (max_comm _ _) (overlapLen_comm s₁ s₂) rfl⟩
/-- Inclusion-exclusion length conservation $|\Delta_1 \cup \Delta_2| + |\Delta_1 \cap \Delta_2|
= k_1 + k_2$. -/
theorem unionSegment_segLen_add_overlapLen (s₁ s₂ : SupercuspidalSegment) :
    (unionSegment s₁ s₂).segLen + overlapLen s₁ s₂ = s₁.segLen + s₂.segLen := by
  simp only [unionSegment, overlapLen]
  rw [Finset.card_union_add_card_inter, card_exponentInterval, card_exponentInterval]
/-- Exact ambient rank conservation $\deg(\Delta_1 \cup \Delta_2) + d \cdot |\Delta_1 \cap
\Delta_2| = \deg(\Delta_1) + \deg(\Delta_2)$ on a shared supercuspidal line. -/
theorem segmentDegree_unionSegment_add_overlap {s₁ s₂ : SupercuspidalSegment}
    (hdeg : s₁.cuspidalDeg = s₂.cuspidalDeg) :
    segmentDegree (unionSegment s₁ s₂) + s₁.cuspidalDeg * overlapLen s₁ s₂ =
      segmentDegree s₁ + segmentDegree s₂ := by
  unfold segmentDegree
  change s₁.cuspidalDeg * (unionSegment s₁ s₂).segLen + s₁.cuspidalDeg * overlapLen s₁ s₂ = _
  rw [← mul_add, unionSegment_segLen_add_overlapLen, mul_add, hdeg]
/-- For linked segments, `endExp (unionSegment s₁ s₂) = max (endExp s₁) (endExp s₂)` and
`exponentInterval (unionSegment s₁ s₂) = exponentInterval s₁ ∪ exponentInterval s₂`. -/
theorem exponentInterval_unionSegment_of_linked {s₁ s₂ : SupercuspidalSegment}
    (hlink : SegmentsLinked s₁ s₂) :
    endExp (unionSegment s₁ s₂) = max (endExp s₁) (endExp s₂) ∧
      exponentInterval (unionSegment s₁ s₂) =
        exponentInterval s₁ ∪ exponentInterval s₂ := by
  have hbase : s₁.lineTag = s₂.lineTag ∧ s₁.cuspidalDeg = s₂.cuspidalDeg ∧
      IsNonemptySegment s₁ ∧ IsNonemptySegment s₂ :=
    hlink.elim (fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      (fun h ↦ ⟨h.1.symm, h.2.1.symm, h.2.2.2.1, h.2.2.1⟩)
  have hgeom := (segmentsLinked_iff_interval_geometry hbase.2.2.1 hbase.2.2.2
    hbase.1 hbase.2.1).mp hlink
  have hmin_le : min s₁.initExp s₂.initExp ≤ max (endExp s₁) (endExp s₂) :=
    le_trans (min_le_left _ _) (le_trans (initExp_le_endExp hbase.2.2.1.2) (le_max_left _ _))
  have hcard : ((exponentInterval s₁ ∪ exponentInterval s₂).card : ℤ) =
      max (endExp s₁) (endExp s₂) + 1 - min s₁.initExp s₂.initExp := by
    rw [hgeom.2.2, Int.card_Icc, Int.toNat_of_nonneg (by linarith)]
  have hend : endExp (unionSegment s₁ s₂) = max (endExp s₁) (endExp s₂) := by
    change min s₁.initExp s₂.initExp +
      ((exponentInterval s₁ ∪ exponentInterval s₂).card : ℤ) - 1 = max (endExp s₁) (endExp s₂)
    linarith
  refine ⟨hend, ?_⟩
  change Finset.Icc (min s₁.initExp s₂.initExp) (endExp (unionSegment s₁ s₂)) = _
  rw [hend, ← hgeom.2.2]
/-- Strict elongation $|\Delta_1 \cup \Delta_2| > \max(k_1, k_2)$ and composite rank $n \ge 2$
whenever `SegmentsLinked s₁ s₂` holds. -/
theorem segLen_lt_unionSegment_of_linked {s₁ s₂ : SupercuspidalSegment}
    (hlink : SegmentsLinked s₁ s₂) :
    s₁.segLen < (unionSegment s₁ s₂).segLen ∧
      s₂.segLen < (unionSegment s₁ s₂).segLen ∧
      IsCompositeRankSegment (unionSegment s₁ s₂) := by
  have hbase : s₁.lineTag = s₂.lineTag ∧ s₁.cuspidalDeg = s₂.cuspidalDeg ∧
      IsNonemptySegment s₁ ∧ IsNonemptySegment s₂ :=
    hlink.elim (fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      (fun h ↦ ⟨h.1.symm, h.2.1.symm, h.2.2.2.1, h.2.2.1⟩)
  rcases (segmentsLinked_iff_interval_geometry hbase.2.2.1 hbase.2.2.2
    hbase.1 hbase.2.1).mp hlink with ⟨hn12, hn21, _⟩
  have hk1 : s₁.segLen < (unionSegment s₁ s₂).segLen := by
    rw [← card_exponentInterval s₁]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
      fun heq ↦ hn21 (Finset.subset_union_right.trans_eq heq.symm)⟩)
  have hk2 : s₂.segLen < (unionSegment s₁ s₂).segLen := by
    rw [← card_exponentInterval s₂]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right,
      fun heq ↦ hn12 (Finset.subset_union_left.trans_eq heq.symm)⟩)
  have h1pos : 1 ≤ s₁.segLen := hbase.2.2.1.2
  have h2 : 2 ≤ (unionSegment s₁ s₂).segLen := by omega
  refine ⟨hk1, hk2, ⟨⟨hbase.2.2.1.1, by omega⟩, ?_⟩⟩
  change 2 ≤ s₁.cuspidalDeg * (unionSegment s₁ s₂).segLen
  nlinarith [hbase.2.2.1.1, h2]
/-- Strict quadratic length increase $|\Delta_1 \cup \Delta_2|^2 + |\Delta_1 \cap \Delta_2|^2 \ge
k_1^2 + k_2^2 + 2$ for linked segments, guaranteeing termination of linked exchanges. -/
theorem quadratic_segLen_lt_union_overlap_of_linked {s₁ s₂ : SupercuspidalSegment}
    (hlink : SegmentsLinked s₁ s₂) :
    s₁.segLen ^ 2 + s₂.segLen ^ 2 + 2 ≤
      (unionSegment s₁ s₂).segLen ^ 2 + overlapLen s₁ s₂ ^ 2 := by
  rcases segLen_lt_unionSegment_of_linked hlink with ⟨hk1, hk2, _⟩
  have hsumZ : ((unionSegment s₁ s₂).segLen : ℤ) + (overlapLen s₁ s₂ : ℤ) =
      (s₁.segLen : ℤ) + (s₂.segLen : ℤ) := by
    exact_mod_cast unionSegment_segLen_add_overlapLen s₁ s₂
  have hk1Z : (s₁.segLen : ℤ) + 1 ≤ ((unionSegment s₁ s₂).segLen : ℤ) := by omega
  have hk2Z : (s₂.segLen : ℤ) + 1 ≤ ((unionSegment s₁ s₂).segLen : ℤ) := by omega
  have hquadZ : (s₁.segLen : ℤ) ^ 2 + (s₂.segLen : ℤ) ^ 2 + 2 ≤
      ((unionSegment s₁ s₂).segLen : ℤ) ^ 2 + (overlapLen s₁ s₂ : ℤ) ^ 2 := by nlinarith
  exact_mod_cast hquadZ
/-- Juxtaposed vs. overlapping dichotomy for $\Delta_1 \prec \Delta_2$: `overlapLen s₁ s₂ = 0` iff
$a_2 = b_1 + 1$. -/
theorem overlapLen_eq_zero_iff_juxtaposed {s₁ s₂ : SupercuspidalSegment}
    (hprec : SegmentPrecedes s₁ s₂) :
    overlapLen s₁ s₂ = 0 ↔ s₂.initExp = endExp s₁ + 1 := by
  rcases hprec with ⟨_, _, hne1, hne2, ha, hgap, hb⟩
  have h1le := initExp_le_endExp hne1.2
  have h2le := initExp_le_endExp hne2.2
  unfold overlapLen
  rw [Finset.card_eq_zero, Finset.ext_iff]
  refine ⟨fun hempty ↦ ?_, fun hjux x ↦ ?_⟩
  · by_contra hneq
    have hmem : s₂.initExp ∈ exponentInterval s₁ ∩ exponentInterval s₂ := by
      rw [Finset.mem_inter, mem_exponentInterval_iff, mem_exponentInterval_iff]
      omega
    exact Finset.notMem_empty _ ((hempty s₂.initExp).mp hmem)
  · simp only [Finset.mem_inter, mem_exponentInterval_iff, Finset.notMem_empty, iff_false]
    omega
/-- Exact integer formula `(overlapLen s₁ s₂ : ℤ) = endExp s₁ + 1 - s₂.initExp` when
`SegmentPrecedes s₁ s₂`. -/
theorem natCast_overlapLen_of_segmentPrecedes {s₁ s₂ : SupercuspidalSegment}
    (hprec : SegmentPrecedes s₁ s₂) :
    (overlapLen s₁ s₂ : ℤ) = endExp s₁ + 1 - s₂.initExp := by
  rcases hprec with ⟨_, _, _, _, ha, hgap, hb⟩
  have hinter : exponentInterval s₁ ∩ exponentInterval s₂ =
      Finset.Icc s₂.initExp (endExp s₁) := by
    ext x
    simp only [Finset.mem_inter, mem_exponentInterval_iff, Finset.mem_Icc]
    omega
  unfold overlapLen
  rw [hinter, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
/-- When `SegmentPrecedes s₁ s₂` has positive overlap $1 \le |\Delta_1 \cap \Delta_2|$,
`overlapSegment s₁ s₂` is non-empty with interval `exponentInterval s₁ ∩ exponentInterval s₂`. -/
theorem exponentInterval_overlapSegment_of_pos {s₁ s₂ : SupercuspidalSegment}
    (hprec : SegmentPrecedes s₁ s₂) (hov : 1 ≤ overlapLen s₁ s₂) :
    IsNonemptySegment (overlapSegment s₁ s₂) ∧
      exponentInterval (overlapSegment s₁ s₂) =
        exponentInterval s₁ ∩ exponentInterval s₂ := by
  have hovZ := natCast_overlapLen_of_segmentPrecedes hprec
  rcases hprec with ⟨_, _, hne1, _, ha, _, hb⟩
  refine ⟨⟨hne1.1, hov⟩, ?_⟩
  ext x
  rw [Finset.mem_inter, mem_exponentInterval_iff, mem_exponentInterval_iff,
    mem_exponentInterval_iff]
  have hinit : (overlapSegment s₁ s₂).initExp = s₂.initExp := max_eq_right (le_of_lt ha)
  have hend : endExp (overlapSegment s₁ s₂) = endExp s₁ := by
    change max s₁.initExp s₂.initExp + (overlapLen s₁ s₂ : ℤ) - 1 = endExp s₁
    rw [max_eq_right (le_of_lt ha), hovZ]
    ring
  rw [hinit, hend]
  omega

/-! ### Parabolic Ladder Cut-Filtration, Grothendieck Inversion, and Jacquet Restriction -/

/-- Universe of $2^r$ cut-sets $C \subseteq \mathrm{Fin}\, r$ indexing the Jordan-Holder
constituents of a parabolic segment ladder with $r$ internal twist interfaces. -/
def ladderCutSpace (r : ℕ) : Finset (Finset (Fin r)) := Finset.univ
/-- Empty cut-set $C = \emptyset$ indexing the unique generic generalized Steinberg quotient
$Q(\Delta) = \mathrm{St}_k(\rho)$. -/
def genericCutStratum (r : ℕ) : Finset (Fin r) := ∅
/-- Full cut-set $C = \mathrm{Fin}\, r$ indexing the Zelevinsky socle $Z(\Delta)$. -/
def socleCutStratum (r : ℕ) : Finset (Fin r) := Finset.univ
/-- Bernstein-Zelevinsky highest derivative step order $(r + 1) - |C|$ of stratum $C$. -/
def whittakerStepOrder (r : ℕ) (C : Finset (Fin r)) : ℕ := r + 1 - C.card
/-- For a segment of length $k \ge 1$, the parabolic ladder has $2^{k-1}$ strata, and adjoining
one twist step doubles the count to $2^k$. -/
theorem card_ladderCutSpace_segment {k : ℕ} (hk : 1 ≤ k) :
    (ladderCutSpace (k - 1)).card = 2 ^ (k - 1) ∧
      2 * (ladderCutSpace (k - 1)).card = 2 ^ k := by
  have hcard : (ladderCutSpace (k - 1)).card = 2 ^ (k - 1) := by
    simp only [ladderCutSpace, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  exact ⟨hcard, by rw [hcard, ← pow_succ', Nat.sub_add_cancel hk]⟩
private lemma card_cut_le_pred {k : ℕ} (C : Finset (Fin (k - 1))) : C.card ≤ k - 1 :=
  (Finset.card_le_univ C).trans_eq (Fintype.card_fin (k - 1))
/-- Bounds $1 \le \mathrm{whittakerStepOrder}(k - 1, C) \le k$ for every stratum ($k \ge 1$). -/
theorem whittakerStepOrder_bounds {k : ℕ} (hk : 1 ≤ k) (C : Finset (Fin (k - 1))) :
    1 ≤ whittakerStepOrder (k - 1) C ∧ whittakerStepOrder (k - 1) C ≤ k := by
  have hcard := card_cut_le_pred C
  unfold whittakerStepOrder
  rw [Nat.sub_add_cancel hk]
  omega
/-- Unique generic stratum characterization: $\mathrm{whittakerStepOrder}(k - 1, C) = k$ iff
$C = \emptyset$ ($Q(\Delta) = \mathrm{St}_k(\rho)$). -/
theorem whittakerStepOrder_eq_max_iff {k : ℕ} (hk : 1 ≤ k) (C : Finset (Fin (k - 1))) :
    whittakerStepOrder (k - 1) C = k ↔ C = genericCutStratum (k - 1) := by
  have hcard := card_cut_le_pred C
  unfold whittakerStepOrder genericCutStratum
  rw [Nat.sub_add_cancel hk, ← Finset.card_eq_zero]
  omega
/-- Unique minimal-derivative characterization: $\mathrm{whittakerStepOrder}(k - 1, C) = 1$ iff
$C = \mathrm{Fin}(k - 1)$ (the Zelevinsky socle $Z(\Delta)$). -/
theorem whittakerStepOrder_eq_one_iff {k : ℕ} (hk : 1 ≤ k) (C : Finset (Fin (k - 1))) :
    whittakerStepOrder (k - 1) C = 1 ↔ C = socleCutStratum (k - 1) := by
  have hcard := card_cut_le_pred C
  unfold whittakerStepOrder socleCutStratum
  rw [Nat.sub_add_cancel hk, ← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  omega
/-- Basis vector $[Q(\Delta)]$ of the generalized Steinberg representation in the Grothendieck
module over ladder composition strata. -/
noncomputable def steinbergStratumClass (r : ℕ) : Finset (Fin r) →₀ ℤ :=
  Finsupp.single (genericCutStratum r) 1
/-- Basis vector $[Z(\Delta)]$ of the Zelevinsky socle subrepresentation in the Grothendieck
module over ladder composition strata. -/
noncomputable def zelevinskySocleClass (r : ℕ) : Finset (Fin r) →₀ ℤ :=
  Finsupp.single (socleCutStratum r) 1
/-- Grothendieck class $[\Pi_C(\Delta)] = \sum_{S \supseteq C} [\pi_S]$ of the parabolic product
obtained by merging interfaces in $C \subseteq \mathrm{Fin}\, r$ into Zelevinsky blocks. -/
noncomputable def mergedParabolicClass (r : ℕ) (C : Finset (Fin r)) : Finset (Fin r) →₀ ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin r))).filter (fun S ↦ C ⊆ S), Finsupp.single S 1
/-- Grothendieck class $[I(\Delta)]$ of the full unmerged parabolic ladder ($C = \emptyset$). -/
noncomputable def fullParabolicLadderClass (r : ℕ) : Finset (Fin r) →₀ ℤ :=
  mergedParabolicClass r ∅
/-- Euler-Poincare alternating Grothendieck combination $\sum_{C \subseteq \mathrm{Fin}\, r}
(-1)^{|C|} [\Pi_C(\Delta)]$ over all subsets of internal ladder interfaces. -/
noncomputable def alternatingLadderResolution (r : ℕ) : Finset (Fin r) →₀ ℤ :=
  ∑ C : Finset (Fin r), (-1 : ℤ) ^ C.card • mergedParabolicClass r C
private lemma finsupp_finset_sum_apply {α β : Type*} (s : Finset β)
    (f : β → α →₀ ℤ) (a : α) : (∑ b ∈ s, f b) a = ∑ b ∈ s, f b a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert b t hb ih =>
    rw [Finset.sum_insert hb, Finsupp.add_apply, ih, Finset.sum_insert hb]
/-- Multiplicity evaluation of `mergedParabolicClass r C` at $S \subseteq \mathrm{Fin}\, r$. -/
@[scoped simp] theorem mergedParabolicClass_apply (r : ℕ) (C S : Finset (Fin r)) :
    mergedParabolicClass r C S = if C ⊆ S then 1 else 0 := by
  unfold mergedParabolicClass
  rw [finsupp_finset_sum_apply]
  by_cases hsub : C ⊆ S
  · have hmem : S ∈ (Finset.univ : Finset (Finset (Fin r))).filter (fun T ↦ C ⊆ T) := by
      simp only [Finset.mem_filter, Finset.mem_univ, hsub, and_self]
    simp only [hsub, ↓reduceIte]
    rw [Finset.sum_eq_single S (fun T _ hne ↦ by simp only [Finsupp.single_apply, hne, ↓reduceIte])
      (fun hnot ↦ False.elim (hnot hmem)), Finsupp.single_eq_same]
  · simp only [hsub, ↓reduceIte]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hne : T ≠ S := fun heq ↦ hsub (heq ▸ (Finset.mem_filter.mp hT).2)
    simp only [Finsupp.single_apply, hne, ↓reduceIte]
/-- Multiplicity-one decomposition of `fullParabolicLadderClass`. -/
@[scoped simp] theorem fullParabolicLadderClass_apply (r : ℕ) (S : Finset (Fin r)) :
    fullParabolicLadderClass r S = 1 := by
  simp only [fullParabolicLadderClass, mergedParabolicClass_apply, Finset.empty_subset, ↓reduceIte]
/-- At $C = \mathrm{Fin}\, r$, the fully merged class equals `zelevinskySocleClass r`. -/
theorem mergedParabolicClass_univ_eq_socle (r : ℕ) :
    mergedParabolicClass r (socleCutStratum r) = zelevinskySocleClass r := by
  ext S
  simp only [mergedParabolicClass_apply, zelevinskySocleClass, socleCutStratum,
    Finsupp.single_apply, Finset.univ_subset_iff]
  by_cases hS : S = Finset.univ
  · subst hS
    simp only [↓reduceIte]
  · have hneq : Finset.univ ≠ S := fun heq ↦ hS heq.symm
    simp only [hS, hneq, ↓reduceIte]
private lemma alternating_powerset_sum {α : Type*} [DecidableEq α] (S : Finset α) :
    (∑ C ∈ S.powerset, (-1 : ℤ) ^ C.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
      ↓reduceIte]
  | insert a T ha ih =>
    have hne : insert a T ≠ ∅ := Finset.insert_ne_empty a T
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert]
    have hdisj : Disjoint T.powerset (T.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun B hB hmem ↦ by
        rcases Finset.mem_image.mp hmem with ⟨D, _, hBD⟩
        exact ha (Finset.mem_powerset.mp hB (hBD ▸ Finset.mem_insert_self a D))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · have hneg_sum : (∑ x ∈ T.powerset, (-1 : ℤ) ^ (insert a x).card) =
          -(∑ x ∈ T.powerset, (-1 : ℤ) ^ x.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        rw [Finset.card_insert_of_notMem (fun hm ↦ ha (Finset.mem_powerset.mp hB hm)), pow_succ]
        ring
      rw [hneg_sum, add_neg_cancel]
    · intro B₁ hB₁ B₂ hB₂ hins
      have ha1 : a ∉ B₁ := fun hm ↦ ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hB₁) hm)
      have ha2 : a ∉ B₂ := fun hm ↦ ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hB₂) hm)
      simpa only [Finset.erase_insert ha1, Finset.erase_insert ha2] using
        congrArg (fun X ↦ Finset.erase X a) hins
/-- Boolean Mobius / Euler-Poincare alternating inversion: `alternatingLadderResolution r` cancels
every non-generic stratum and isolates `steinbergStratumClass r` ($[Q(\Delta)]$). -/
theorem alternatingLadderResolution_eq_steinbergStratumClass (r : ℕ) :
    alternatingLadderResolution r = steinbergStratumClass r := by
  ext S
  unfold alternatingLadderResolution steinbergStratumClass genericCutStratum
  rw [finsupp_finset_sum_apply, Finsupp.single_apply]
  have hrew : (∑ C : Finset (Fin r), ((-1 : ℤ) ^ C.card • mergedParabolicClass r C) S) =
      ∑ C : Finset (Fin r), (if C ⊆ S then (-1 : ℤ) ^ C.card else 0) :=
    Finset.sum_congr rfl fun C _ ↦ by
      simp only [Finsupp.smul_apply, mergedParabolicClass_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
  have hp : (Finset.univ : Finset (Finset (Fin r))).filter (fun C ↦ C ⊆ S) = S.powerset := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
  rw [hrew, ← Finset.sum_filter, hp, alternating_powerset_sum]
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte]
  · have hneq : (∅ : Finset (Fin r)) ≠ S := fun heq ↦ hS heq.symm
    simp only [hS, hneq, ↓reduceIte]
/-- Dichotomy for the total alternating coefficient sum $\sum_{C \subseteq \mathrm{Fin}(k-1)}
(-1)^{|C|}$ ($1 \le k$): equal to $1$ at $k = 1$ and $0$ for every $k \ge 2$. -/
theorem alternatingCoeffSum_dichotomy {k : ℕ} (hk : 1 ≤ k) :
    (∑ C : Finset (Fin (k - 1)), (-1 : ℤ) ^ C.card) = if k = 1 then 1 else 0 := by
  have hp : (Finset.univ : Finset (Finset (Fin (k - 1)))) =
      (Finset.univ : Finset (Fin (k - 1))).powerset := by
    ext C
    simp only [Finset.mem_univ, Finset.mem_powerset, Finset.subset_univ]
  change (∑ C ∈ (Finset.univ : Finset (Finset (Fin (k - 1)))), (-1 : ℤ) ^ C.card) = _
  rw [hp, alternating_powerset_sum]
  by_cases hk1 : k = 1
  · subst hk1
    have hempty : (Finset.univ : Finset (Fin 0)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x ↦ Fin.elim0 x
    simp only [hempty, ↓reduceIte]
  · have hne : (Finset.univ : Finset (Fin (k - 1))) ≠ ∅ := fun hempty ↦
      Finset.notMem_empty _ (hempty ▸ Finset.mem_univ (⟨0, by omega⟩ : Fin (k - 1)))
    simp only [hk1, hne, ↓reduceIte]
/-- Upper sub-segment $[\rho\nu^{a+k-m}, \rho\nu^{a+k-1}]$ of length $m$. -/
def upperSegment (s : SupercuspidalSegment) (m : ℕ) : SupercuspidalSegment :=
  ⟨s.lineTag, s.cuspidalDeg, s.initExp + (s.segLen : ℤ) - (m : ℤ), m, s.centralTwist⟩
/-- Lower sub-segment $[\rho\nu^a, \rho\nu^{a+k-m-1}]$ of length $k - m$. -/
def lowerSegment (s : SupercuspidalSegment) (m : ℕ) : SupercuspidalSegment :=
  ⟨s.lineTag, s.cuspidalDeg, s.initExp, s.segLen - m, s.centralTwist⟩
/-- Reversed normalized Jacquet restriction operator $r_{(md, (k-m)d)}(Q(\Delta)) \mapsto
(Q(\Delta_{\mathrm{up}}), Q(\Delta_{\mathrm{low}}))$ on generalized Steinberg segments. -/
def steinbergJacquetSlice (s : SupercuspidalSegment) (m : ℕ) :
    SupercuspidalSegment × SupercuspidalSegment := (upperSegment s m, lowerSegment s m)
/-- Terminal exponent invariance $\mathrm{endExp}(\mathrm{upperSegment}(s, m)) =
\mathrm{endExp}(s)$. -/
@[scoped simp] theorem endExp_upperSegment (s : SupercuspidalSegment) (m : ℕ) :
    endExp (upperSegment s m) = endExp s := by
  simp only [upperSegment, endExp]
  ring
/-- Terminal exponent $\mathrm{endExp}(\mathrm{lowerSegment}(s, m)) = a + k - m - 1$ for
$m \le k$. -/
theorem endExp_lowerSegment {s : SupercuspidalSegment} {m : ℕ} (hm : m ≤ s.segLen) :
    endExp (lowerSegment s m) = s.initExp + (s.segLen : ℤ) - (m : ℤ) - 1 := by
  simp only [lowerSegment, endExp, Nat.cast_sub hm]
  ring
/-- Full-length specialization: `upperSegment s s.segLen = s`. -/
@[scoped simp] theorem upperSegment_self (s : SupercuspidalSegment) :
    upperSegment s s.segLen = s :=
  supercuspidalSegment_ext rfl rfl (by simp only [upperSegment, add_sub_cancel_right]) rfl rfl
/-- Zero-cut specialization: `lowerSegment s 0 = s`. -/
@[scoped simp] theorem lowerSegment_zero (s : SupercuspidalSegment) : lowerSegment s 0 = s :=
  supercuspidalSegment_ext rfl rfl rfl (Nat.sub_zero s.segLen) rfl
/-- Levi rank conservation $\deg(\mathrm{upperSegment}(s,m)) + \deg(\mathrm{lowerSegment}(s,m)) =
\deg(s)$ for $m \le k$, with block degrees $md$ and $(k-m)d$. -/
theorem steinbergJacquetSlice_degree_partition {s : SupercuspidalSegment} {m : ℕ}
    (hm : m ≤ s.segLen) :
    segmentDegree (steinbergJacquetSlice s m).1 = s.cuspidalDeg * m ∧
      segmentDegree (steinbergJacquetSlice s m).2 = s.cuspidalDeg * (s.segLen - m) ∧
      segmentDegree (steinbergJacquetSlice s m).1 +
        segmentDegree (steinbergJacquetSlice s m).2 = segmentDegree s := by
  unfold steinbergJacquetSlice upperSegment lowerSegment segmentDegree
  refine ⟨rfl, rfl, ?_⟩
  change s.cuspidalDeg * m + s.cuspidalDeg * (s.segLen - m) = s.cuspidalDeg * s.segLen
  rw [← mul_add, Nat.add_sub_of_le hm]
/-- Disjoint contiguous exponent-interval decomposition and reversed juxtaposed precedence
$\Delta_{\mathrm{low}} \prec \Delta_{\mathrm{up}}$ for interior Jacquet cuts $1 \le m < k$. -/
theorem steinbergJacquetSlice_reversed_precedence {s : SupercuspidalSegment} {m : ℕ}
    (hd : 1 ≤ s.cuspidalDeg) (hm1 : 1 ≤ m) (hmk : m < s.segLen) :
    Disjoint (exponentInterval (upperSegment s m)) (exponentInterval (lowerSegment s m)) ∧
      exponentInterval (upperSegment s m) ∪ exponentInterval (lowerSegment s m) =
        exponentInterval s ∧
      SegmentPrecedes (lowerSegment s m) (upperSegment s m) ∧
      overlapLen (lowerSegment s m) (upperSegment s m) = 0 := by
  have hendL := endExp_lowerSegment (le_of_lt hmk)
  have hdisj : Disjoint (exponentInterval (upperSegment s m))
      (exponentInterval (lowerSegment s m)) :=
    Finset.disjoint_left.mpr fun x hxu hxl ↦ by
      rw [mem_exponentInterval_iff, endExp_upperSegment] at hxu
      rw [mem_exponentInterval_iff, hendL] at hxl
      simp only [upperSegment, lowerSegment] at hxu hxl
      omega
  have hunion : exponentInterval (upperSegment s m) ∪ exponentInterval (lowerSegment s m) =
      exponentInterval s := by
    ext x
    rw [Finset.mem_union, mem_exponentInterval_iff, mem_exponentInterval_iff,
      mem_exponentInterval_iff, endExp_upperSegment, hendL]
    simp only [upperSegment, lowerSegment, endExp]
    omega
  have hjux : (upperSegment s m).initExp = endExp (lowerSegment s m) + 1 := by
    rw [hendL]
    simp only [upperSegment]
    ring
  have hprec : SegmentPrecedes (lowerSegment s m) (upperSegment s m) := by
    refine ⟨rfl, rfl, ⟨hd, ?_⟩, ⟨hd, hm1⟩, ?_, le_of_eq hjux, ?_⟩
    · dsimp only [lowerSegment]
      omega
    · simp only [lowerSegment, upperSegment]
      omega
    · rw [hendL, endExp_upperSegment, endExp]
      omega
  exact ⟨hdisj, hunion, hprec, (overlapLen_eq_zero_iff_juxtaposed hprec).mpr hjux⟩
/-- Three-block Levi coassociativity of `upperSegment` and `lowerSegment` across refinements
$(m_1 d, m_2 d, (k - m_1 - m_2) d)$ for $m_1 + m_2 \le k$. -/
theorem steinbergJacquetSlice_coassociative {s : SupercuspidalSegment} {m₁ m₂ : ℕ}
    (hm : m₁ + m₂ ≤ s.segLen) :
    upperSegment (upperSegment s (m₁ + m₂)) m₁ = upperSegment s m₁ ∧
      lowerSegment (upperSegment s (m₁ + m₂)) m₁ = upperSegment (lowerSegment s m₁) m₂ ∧
      lowerSegment (lowerSegment s m₁) m₂ = lowerSegment s (m₁ + m₂) := by
  have hm1 : m₁ ≤ s.segLen := by omega
  refine ⟨supercuspidalSegment_ext rfl rfl ?_ rfl rfl,
    supercuspidalSegment_ext rfl rfl ?_ ?_ rfl,
    supercuspidalSegment_ext rfl rfl rfl ?_ rfl⟩
  · simp only [upperSegment]
    push_cast
    ring
  · simp only [lowerSegment, upperSegment, Nat.cast_sub hm1]
    push_cast
    ring
  · simp only [lowerSegment, upperSegment]
    omega
  · simp only [lowerSegment]
    omega

/-! ### Bruhat-Mackey Double-Coset Filtration and Zelevinsky's Irreducibility Criterion -/

/-- Non-negative $2 \times 2$ segment-length transfer matrix parameterizing Bruhat double cosets
$P_{(k_1 d, k_2 d)} \backslash \mathrm{GL}_{(k_1+k_2)d}(F_v) / P_{(c_1 d, c_2 d)}$ in the
Bernstein-Zelevinsky Geometric Lemma for $Q(\Delta_1) \times Q(\Delta_2)$. -/
structure MackeyTransferMatrix where
  /-- Length of upper Jacquet slice of $\Delta_1$ routed to the first target Levi block. -/
  a11 : ℕ
  /-- Length of lower Jacquet slice of $\Delta_1$ routed to the second target Levi block. -/
  a12 : ℕ
  /-- Length of upper Jacquet slice of $\Delta_2$ routed to the first target Levi block. -/
  a21 : ℕ
  /-- Length of lower Jacquet slice of $\Delta_2$ routed to the second target Levi block. -/
  a22 : ℕ
/-- Extensionality for `MackeyTransferMatrix`. -/
@[scoped ext] theorem mackeyTransferMatrix_ext {M₁ M₂ : MackeyTransferMatrix}
    (h11 : M₁.a11 = M₂.a11) (h12 : M₁.a12 = M₂.a12)
    (h21 : M₁.a21 = M₂.a21) (h22 : M₁.a22 = M₂.a22) : M₁ = M₂ := by
  rcases M₁ with ⟨_, _, _, _⟩
  rcases M₂ with ⟨_, _, _, _⟩
  dsimp only at h11 h12 h21 h22
  subst h11 h12 h21 h22
  rfl
/-- Scoped constructive decidable equality on `MackeyTransferMatrix`. -/
scoped instance instDecidableEqMackeyTransferMatrix : DecidableEq MackeyTransferMatrix :=
  fun M₁ M₂ ↦
    if h : M₁.a11 = M₂.a11 ∧ M₁.a12 = M₂.a12 ∧ M₁.a21 = M₂.a21 ∧ M₁.a22 = M₂.a22 then
      isTrue (mackeyTransferMatrix_ext h.1 h.2.1 h.2.2.1 h.2.2.2)
    else
      isFalse fun heq ↦ h ⟨congrArg _ heq, congrArg _ heq, congrArg _ heq, congrArg _ heq⟩
/-- Diagonal identity Bruhat-Mackey stratum with rows $(k_1, 0)$ and $(0, k_2)$. -/
def diagonalMackeyMatrix (s₁ s₂ : SupercuspidalSegment) : MackeyTransferMatrix :=
  ⟨s₁.segLen, 0, 0, s₂.segLen⟩
/-- Finite set of all $(k_1 + 1)(k_2 + 1)$ row-compatible $2 \times 2$ Bruhat-Mackey matrices. -/
def mackeyRowStrata (s₁ s₂ : SupercuspidalSegment) : Finset MackeyTransferMatrix :=
  ((Finset.range (s₁.segLen + 1)) ×ˢ (Finset.range (s₂.segLen + 1))).image
    fun p ↦ ⟨p.1, s₁.segLen - p.1, p.2, s₂.segLen - p.2⟩
/-- Exact membership characterization for `mackeyRowStrata s₁ s₂` by row-sum equations. -/
@[scoped simp] theorem mem_mackeyRowStrata_iff {s₁ s₂ : SupercuspidalSegment}
    {M : MackeyTransferMatrix} :
    M ∈ mackeyRowStrata s₁ s₂ ↔ M.a11 + M.a12 = s₁.segLen ∧ M.a21 + M.a22 = s₂.segLen := by
  rcases M with ⟨a11, a12, a21, a22⟩
  unfold mackeyRowStrata
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
  refine ⟨?_, fun ⟨hr1, hr2⟩ ↦ ⟨(a11, a21), ⟨by omega, by omega⟩, ?_⟩⟩
  · rintro ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, heq⟩
    injection heq with h1 h2 h3 h4
    omega
  · dsimp only at hr1 hr2 ⊢
    have hb1 : s₁.segLen - a11 = a12 := by omega
    have hb2 : s₂.segLen - a21 = a22 := by omega
    subst hb1 hb2
    rfl
/-- Exact count $(k_1 + 1)(k_2 + 1)$ of row-compatible Bruhat-Mackey transfer matrices, and
membership of `diagonalMackeyMatrix s₁ s₂`. -/
theorem card_and_mem_mackeyRowStrata (s₁ s₂ : SupercuspidalSegment) :
    (mackeyRowStrata s₁ s₂).card = (s₁.segLen + 1) * (s₂.segLen + 1) ∧
      diagonalMackeyMatrix s₁ s₂ ∈ mackeyRowStrata s₁ s₂ := by
  refine ⟨?_, mem_mackeyRowStrata_iff.mpr ⟨Nat.add_zero _, Nat.zero_add _⟩⟩
  unfold mackeyRowStrata
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  exact fun _ _ _ _ heq ↦ Prod.ext (congrArg MackeyTransferMatrix.a11 heq)
    (congrArg MackeyTransferMatrix.a21 heq)
/-- Juxtaposition predicate on two segments `u₁, u₂` on a common cuspidal line ($a' = b + 1$). -/
def IsJuxtaposedPair (u₁ u₂ : SupercuspidalSegment) : Prop :=
  u₁.lineTag = u₂.lineTag ∧ u₁.cuspidalDeg = u₂.cuspidalDeg ∧
    (u₂.initExp = endExp u₁ + 1 ∨ u₁.initExp = endExp u₂ + 1)
/-- Upper-slice fusion condition on a $2 \times 2$ Bruhat-Mackey transfer matrix `M`: the first
column strictly exceeds both source lengths, the second column has at most one active entry, and
the first-column upper slices are juxtaposed. -/
def IsMackeyUpperFusion (s₁ s₂ : SupercuspidalSegment) (M : MackeyTransferMatrix) : Prop :=
  s₁.segLen < M.a11 + M.a21 ∧ s₂.segLen < M.a11 + M.a21 ∧
    (M.a12 = 0 ∨ M.a22 = 0) ∧ IsJuxtaposedPair (upperSegment s₁ M.a11) (upperSegment s₂ M.a21)
/-- Bruhat-Mackey elongated merge predicate: a row-compatible transfer matrix `M` whose first
column fuses upper slices of `s₁` and `s₂` via juxtaposition into a segment strictly longer than
both $k_1$ and $k_2$, while its second column has at most one active slice. -/
def IsElongatedMackeyMerge (s₁ s₂ : SupercuspidalSegment) (M : MackeyTransferMatrix) : Prop :=
  IsNonemptySegment s₁ ∧ IsNonemptySegment s₂ ∧
    M.a11 + M.a12 = s₁.segLen ∧ M.a21 + M.a22 = s₂.segLen ∧ IsMackeyUpperFusion s₁ s₂ M
/-- Projection from `IsElongatedMackeyMerge` onto `IsMackeyUpperFusion`. -/
theorem isElongatedMackeyMerge_upperFusion {s₁ s₂ : SupercuspidalSegment}
    {M : MackeyTransferMatrix} (h : IsElongatedMackeyMerge s₁ s₂ M) :
    IsMackeyUpperFusion s₁ s₂ M := h.2.2.2.2
/-- Canonical full-union Bruhat-Mackey exchange stratum matching $\Delta_1 \cup \Delta_2$ in the
first Levi block and $\Delta_1 \cap \Delta_2$ in the second Levi block. -/
def IsCanonicalMackeyExchange (s₁ s₂ : SupercuspidalSegment) (M : MackeyTransferMatrix) : Prop :=
  IsElongatedMackeyMerge s₁ s₂ M ∧ M.a11 + M.a21 = (unionSegment s₁ s₂).segLen
/-- Canonical Bruhat-Mackey exchange matrix with rows $(k_1, 0)$ and
$(k_2 - |\Delta_1 \cap \Delta_2|, |\Delta_1 \cap \Delta_2|)$ for $\Delta_1 \prec \Delta_2$. -/
def precedingExchangeMatrix (s₁ s₂ : SupercuspidalSegment) : MackeyTransferMatrix :=
  ⟨s₁.segLen, 0, s₂.segLen - overlapLen s₁ s₂, overlapLen s₁ s₂⟩
/-- Canonical Bruhat-Mackey exchange matrix with rows $(k_1 - |\Delta_1 \cap \Delta_2|,
|\Delta_1 \cap \Delta_2|)$ and $(k_2, 0)$ for $\Delta_2 \prec \Delta_1$. -/
def succeedingExchangeMatrix (s₁ s₂ : SupercuspidalSegment) : MackeyTransferMatrix :=
  ⟨s₁.segLen - overlapLen s₁ s₂, overlapLen s₁ s₂, s₂.segLen, 0⟩
/-- Row-swap involution on $2 \times 2$ Bruhat-Mackey matrices exchanging the two source rows. -/
def swapMackeyRows (M : MackeyTransferMatrix) : MackeyTransferMatrix := ⟨M.a21, M.a22, M.a11, M.a12⟩
/-- Row-swap identity `succeedingExchangeMatrix s₁ s₂ = swapMackeyRows (precedingExchangeMatrix s₂
s₁)`. -/
@[scoped simp] theorem succeedingExchangeMatrix_eq_swap (s₁ s₂ : SupercuspidalSegment) :
    succeedingExchangeMatrix s₁ s₂ = swapMackeyRows (precedingExchangeMatrix s₂ s₁) :=
  mackeyTransferMatrix_ext
    (by simp only [succeedingExchangeMatrix, swapMackeyRows, precedingExchangeMatrix,
          overlapLen_comm])
    (by simp only [succeedingExchangeMatrix, swapMackeyRows, precedingExchangeMatrix,
          overlapLen_comm]) rfl rfl
private lemma segmentPrecedes_of_juxtaposed_upper {s₁ s₂ : SupercuspidalSegment}
    (hne1 : IsNonemptySegment s₁) (hne2 : IsNonemptySegment s₂)
    (hline : s₁.lineTag = s₂.lineTag) (hdeg : s₁.cuspidalDeg = s₂.cuspidalDeg)
    {u₁ u₂ : ℕ} (hu1 : u₁ ≤ s₁.segLen) (hu2 : u₂ ≤ s₂.segLen)
    (hlt1 : s₁.segLen < u₁ + u₂) (hlt2 : s₂.segLen < u₁ + u₂)
    (hjux : (upperSegment s₂ u₂).initExp = endExp (upperSegment s₁ u₁) + 1) :
    SegmentPrecedes s₁ s₂ := by
  rw [endExp_upperSegment] at hjux
  simp only [upperSegment] at hjux
  have hu2_eq : (u₂ : ℤ) = endExp s₂ - endExp s₁ := by
    unfold endExp at hjux ⊢
    linarith
  have h1Z : (u₁ : ℤ) ≤ (s₁.segLen : ℤ) := by exact_mod_cast hu1
  have h2Z : (u₂ : ℤ) ≤ (s₂.segLen : ℤ) := by exact_mod_cast hu2
  have hlt2Z : (s₂.segLen : ℤ) < (u₁ : ℤ) + (u₂ : ℤ) := by exact_mod_cast hlt2
  have hu2_pos : 1 ≤ u₂ := by omega
  refine ⟨hline, hdeg, hne1, hne2, ?_, ?_, by omega⟩
  · unfold endExp at hu2_eq
    linarith
  · unfold endExp at hu2_eq ⊢
    linarith
/-- Every elongated Bruhat-Mackey merge stratum involves juxtaposed upper slices and forces
`SegmentsLinked s₁ s₂`. -/
theorem segmentsLinked_of_isElongatedMackeyMerge {s₁ s₂ : SupercuspidalSegment}
    {M : MackeyTransferMatrix} (hM : IsElongatedMackeyMerge s₁ s₂ M) :
    IsJuxtaposedPair (upperSegment s₁ M.a11) (upperSegment s₂ M.a21) ∧
      SegmentsLinked s₁ s₂ := by
  rcases hM with ⟨hne1, hne2, hr1, hr2, hlt1, hlt2, _, ⟨hline, hdeg, hbranch⟩⟩
  simp only [upperSegment] at hline hdeg
  refine ⟨⟨hline, hdeg, hbranch⟩, hbranch.elim ?_ ?_⟩
  · exact fun hj12 ↦ Or.inl (segmentPrecedes_of_juxtaposed_upper hne1 hne2 hline hdeg
      (by omega) (by omega) hlt1 hlt2 hj12)
  · exact fun hj21 ↦ Or.inr (segmentPrecedes_of_juxtaposed_upper hne2 hne1 hline.symm hdeg.symm
      (by omega) (by omega) (by omega) (by omega) hj21)
/-- Vanishing of all elongated Bruhat-Mackey merge strata for unlinked segment pairs. -/
theorem not_isElongatedMackeyMerge_of_not_linked {s₁ s₂ : SupercuspidalSegment}
    (hunl : ¬ SegmentsLinked s₁ s₂) (M : MackeyTransferMatrix) :
    ¬ IsElongatedMackeyMerge s₁ s₂ M :=
  fun hM ↦ hunl (segmentsLinked_of_isElongatedMackeyMerge hM).2
/-- Verification of `precedingExchangeMatrix s₁ s₂` as a canonical Bruhat-Mackey exchange stratum
whenever `SegmentPrecedes s₁ s₂`. -/
theorem isCanonicalMackeyExchange_precedingExchangeMatrix {s₁ s₂ : SupercuspidalSegment}
    (hprec : SegmentPrecedes s₁ s₂) :
    IsCanonicalMackeyExchange s₁ s₂ (precedingExchangeMatrix s₁ s₂) := by
  have hov_le : overlapLen s₁ s₂ ≤ s₂.segLen := (overlapLen_le_segLen s₁ s₂).2
  have hsum := unionSegment_segLen_add_overlapLen s₁ s₂
  rcases segLen_lt_unionSegment_of_linked (Or.inl hprec) with ⟨hk1, hk2, _⟩
  have hcol1 : (precedingExchangeMatrix s₁ s₂).a11 +
      (precedingExchangeMatrix s₁ s₂).a21 = (unionSegment s₁ s₂).segLen := by
    simp only [precedingExchangeMatrix]
    omega
  have hovZ := natCast_overlapLen_of_segmentPrecedes hprec
  rcases hprec with ⟨hline, hdeg, hne1, hne2, _, _, _⟩
  refine ⟨⟨hne1, hne2, add_zero _, Nat.sub_add_cancel hov_le, hcol1.symm ▸ hk1, hcol1.symm ▸ hk2,
    Or.inl rfl, ⟨hline, hdeg, Or.inl ?_⟩⟩, hcol1⟩
  rw [endExp_upperSegment]
  simp only [precedingExchangeMatrix, upperSegment, Nat.cast_sub hov_le, hovZ, endExp]
  ring
/-- Uniqueness of `precedingExchangeMatrix s₁ s₂` among canonical Bruhat-Mackey exchange strata
when `SegmentPrecedes s₁ s₂`. -/
theorem eq_precedingExchangeMatrix_of_canonical {s₁ s₂ : SupercuspidalSegment}
    (hprec : SegmentPrecedes s₁ s₂) {M : MackeyTransferMatrix}
    (hM : IsCanonicalMackeyExchange s₁ s₂ M) : M = precedingExchangeMatrix s₁ s₂ := by
  rcases M with ⟨a11, a12, a21, a22⟩
  rcases hM with ⟨⟨_, _, hr1, hr2, _, _, _, ⟨_, _, hbranch⟩⟩, hcol1⟩
  dsimp only at hr1 hr2 hcol1 hbranch
  have hsum := unionSegment_segLen_add_overlapLen s₁ s₂
  have hovZ := natCast_overlapLen_of_segmentPrecedes hprec
  rcases hbranch with hj12 | hj21
  · rw [endExp_upperSegment] at hj12
    simp only [upperSegment] at hj12
    have ha21Z : (a21 : ℤ) = (s₂.segLen : ℤ) - (overlapLen s₁ s₂ : ℤ) := by
      rw [hovZ]
      unfold endExp at hj12 ⊢
      linarith
    have hcast : ((s₂.segLen - overlapLen s₁ s₂ : ℕ) : ℤ) =
        (s₂.segLen : ℤ) - (overlapLen s₁ s₂ : ℤ) := Nat.cast_sub (overlapLen_le_segLen s₁ s₂).2
    have ha21 : a21 = s₂.segLen - overlapLen s₁ s₂ := by
      exact_mod_cast ha21Z.trans hcast.symm
    have ha11 : a11 = s₁.segLen := by omega
    have ha12 : a12 = 0 := by omega
    have ha22 : a22 = overlapLen s₁ s₂ := by omega
    subst ha11 ha12 ha21 ha22
    rfl
  · rw [endExp_upperSegment] at hj21
    simp only [upperSegment] at hj21
    have hb := hprec.2.2.2.2.2.2
    have ha11_pos : (0 : ℤ) ≤ (a11 : ℤ) := Nat.cast_nonneg a11
    unfold endExp at hj21 hb
    linarith
private lemma isCanonicalMackeyExchange_swap (s₁ s₂ : SupercuspidalSegment)
    {M : MackeyTransferMatrix} (hM : IsCanonicalMackeyExchange s₁ s₂ M) :
    IsCanonicalMackeyExchange s₂ s₁ (swapMackeyRows M) := by
  rcases hM with ⟨⟨hne1, hne2, hr1, hr2, hlt1, hlt2, hcol2, ⟨hline, hdeg, hbranch⟩⟩, hcol1⟩
  have hunion_len : (unionSegment s₁ s₂).segLen = (unionSegment s₂ s₁).segLen := by
    simp only [unionSegment, Finset.union_comm]
  unfold swapMackeyRows
  exact ⟨⟨hne2, hne1, hr2, hr1, add_comm M.a11 M.a21 ▸ hlt2, add_comm M.a11 M.a21 ▸ hlt1,
    hcol2.symm, ⟨hline.symm, hdeg.symm, hbranch.symm⟩⟩,
    (add_comm M.a21 M.a11).trans (hcol1.trans hunion_len)⟩
/-- Existence and uniqueness of `succeedingExchangeMatrix s₁ s₂` in the reverse linked case
`SegmentPrecedes s₂ s₁`. -/
theorem canonicalMackeyExchange_iff_eq_succeeding {s₁ s₂ : SupercuspidalSegment}
    (hprec : SegmentPrecedes s₂ s₁) (M : MackeyTransferMatrix) :
    IsCanonicalMackeyExchange s₁ s₂ M ↔ M = succeedingExchangeMatrix s₁ s₂ := by
  refine ⟨fun hM ↦ ?_, ?_⟩
  · have heq := eq_precedingExchangeMatrix_of_canonical hprec
      (isCanonicalMackeyExchange_swap s₁ s₂ hM)
    have hinv : swapMackeyRows (swapMackeyRows M) = M := mackeyTransferMatrix_ext rfl rfl rfl rfl
    rw [succeedingExchangeMatrix_eq_swap, ← heq, hinv]
  · rintro rfl
    rw [succeedingExchangeMatrix_eq_swap]
    exact isCanonicalMackeyExchange_swap s₂ s₁
      (isCanonicalMackeyExchange_precedingExchangeMatrix hprec)
/-- Reducibility predicate for $Q(\Delta_1) \times Q(\Delta_2)$, defined by existence of an
elongated Bruhat-Mackey merge stratum. -/
def isReducibleSteinbergProduct (s₁ s₂ : SupercuspidalSegment) : Prop :=
  ∃ M : MackeyTransferMatrix, IsElongatedMackeyMerge s₁ s₂ M
/-- Zelevinsky's binary irreducibility criterion: $Q(\Delta_1) \times Q(\Delta_2)$ is reducible if
and only if $\Delta_1$ and $\Delta_2$ are linked (`SegmentsLinked s₁ s₂`). -/
theorem isReducibleSteinbergProduct_iff_segmentsLinked (s₁ s₂ : SupercuspidalSegment) :
    isReducibleSteinbergProduct s₁ s₂ ↔ SegmentsLinked s₁ s₂ :=
  ⟨fun ⟨_, hM⟩ ↦ (segmentsLinked_of_isElongatedMackeyMerge hM).2, fun h ↦ h.elim
    (fun h12 ↦ ⟨_, (isCanonicalMackeyExchange_precedingExchangeMatrix h12).1⟩)
    (fun h21 ↦ ⟨_, ((canonicalMackeyExchange_iff_eq_succeeding h21 _).mpr rfl).1⟩)⟩
/-- Filtered `Finset` of canonical Bruhat-Mackey exchange strata inside `mackeyRowStrata s₁ s₂`. -/
noncomputable def canonicalExchangeStrata (s₁ s₂ : SupercuspidalSegment) :
    Finset MackeyTransferMatrix := by
  classical
  exact (mackeyRowStrata s₁ s₂).filter (IsCanonicalMackeyExchange s₁ s₂)
/-- Jordan-Holder composition length $1 + |\mathrm{canonicalExchangeStrata}(s_1, s_2)|$ of
$Q(\Delta_1) \times Q(\Delta_2)$. -/
noncomputable def steinbergProductLength (s₁ s₂ : SupercuspidalSegment) : ℕ :=
  1 + (canonicalExchangeStrata s₁ s₂).card
/-- Explicit description of `canonicalExchangeStrata s₁ s₂`: empty when unlinked, singleton
`{precedingExchangeMatrix s₁ s₂}` when `SegmentPrecedes s₁ s₂`, and singleton
`{succeedingExchangeMatrix s₁ s₂}` when `SegmentPrecedes s₂ s₁`. -/
theorem canonicalExchangeStrata_characterization (s₁ s₂ : SupercuspidalSegment) :
    (¬ SegmentsLinked s₁ s₂ → canonicalExchangeStrata s₁ s₂ = ∅) ∧
      (SegmentPrecedes s₁ s₂ → canonicalExchangeStrata s₁ s₂ = {precedingExchangeMatrix s₁ s₂}) ∧
      (SegmentPrecedes s₂ s₁ → canonicalExchangeStrata s₁ s₂ = {succeedingExchangeMatrix s₁ s₂}) :=
  by
  classical
  refine ⟨fun hunl ↦ Finset.filter_eq_empty_iff.mpr fun M _ hM ↦
      not_isElongatedMackeyMerge_of_not_linked hunl M hM.1,
    fun hprec ↦ ?_, fun hprec ↦ ?_⟩
  · unfold canonicalExchangeStrata
    ext M
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun h ↦ eq_precedingExchangeMatrix_of_canonical hprec h.2, fun h ↦ ?_⟩
    rw [h]
    have hc := isCanonicalMackeyExchange_precedingExchangeMatrix hprec
    exact ⟨mem_mackeyRowStrata_iff.mpr ⟨hc.1.2.2.1, hc.1.2.2.2.1⟩, hc⟩
  · unfold canonicalExchangeStrata
    ext M
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun h ↦ (canonicalMackeyExchange_iff_eq_succeeding hprec M).mp h.2, fun h ↦ ?_⟩
    rw [h]
    have hc := (canonicalMackeyExchange_iff_eq_succeeding hprec _).mpr rfl
    exact ⟨mem_mackeyRowStrata_iff.mpr ⟨hc.1.2.2.1, hc.1.2.2.2.1⟩, hc⟩
/-- Exact length-1 vs. length-2 dichotomy and symmetry for `steinbergProductLength s₁ s₂`. -/
theorem steinbergProductLength_dichotomy (s₁ s₂ : SupercuspidalSegment) :
    (steinbergProductLength s₁ s₂ = 1 ↔ ¬ SegmentsLinked s₁ s₂) ∧
      (steinbergProductLength s₁ s₂ = 2 ↔ SegmentsLinked s₁ s₂) ∧
      steinbergProductLength s₁ s₂ = steinbergProductLength s₂ s₁ := by
  have hchar12 := canonicalExchangeStrata_characterization s₁ s₂
  have hchar21 := canonicalExchangeStrata_characterization s₂ s₁
  unfold steinbergProductLength
  by_cases hlink : SegmentsLinked s₁ s₂
  · have hcard1 : (canonicalExchangeStrata s₁ s₂).card = 1 :=
      hlink.elim (fun h ↦ by rw [hchar12.2.1 h, Finset.card_singleton])
        (fun h ↦ by rw [hchar12.2.2 h, Finset.card_singleton])
    have hcard2 : (canonicalExchangeStrata s₂ s₁).card = 1 :=
      (segmentsLinked_comm.mp hlink).elim (fun h ↦ by rw [hchar21.2.1 h, Finset.card_singleton])
        (fun h ↦ by rw [hchar21.2.2 h, Finset.card_singleton])
    rw [hcard1, hcard2]
    exact ⟨⟨fun h ↦ absurd h (by decide), fun hn ↦ False.elim (hn hlink)⟩,
      ⟨fun _ ↦ hlink, fun _ ↦ rfl⟩, rfl⟩
  · have hunl2 : ¬ SegmentsLinked s₂ s₁ := fun h ↦ hlink (segmentsLinked_comm.mp h)
    rw [hchar12.1 hlink, hchar21.1 hunl2, Finset.card_empty]
    exact ⟨⟨fun _ ↦ hlink, fun _ ↦ rfl⟩,
      ⟨fun h ↦ absurd h (by decide), fun hl ↦ False.elim (hlink hl)⟩, rfl⟩
/-- Primary Langlands constituent class $[L(\Delta_1, \Delta_2)]$ in the Grothendieck module over
`Sym2 (Option SupercuspidalSegment)`. -/
noncomputable def langlandsPairClass (s₁ s₂ : SupercuspidalSegment) :
    Sym2 (Option SupercuspidalSegment) →₀ ℤ := Finsupp.single s(some s₁, some s₂) 1
/-- Secondary linked union-intersection constituent $[Q(\Delta_1 \cup \Delta_2) \times
Q(\Delta_1 \cap \Delta_2)]$. -/
noncomputable def linkedMergeClass (s₁ s₂ : SupercuspidalSegment) :
    Sym2 (Option SupercuspidalSegment) →₀ ℤ :=
  Finsupp.single s(some (unionSegment s₁ s₂),
    if overlapLen s₁ s₂ = 0 then none else some (overlapSegment s₁ s₂)) 1
/-- Grothendieck contribution extracted from an exchange matrix `M` by fusing its first-column
upper slices into a single segment and collecting its second-column remainder segment. -/
noncomputable def mackeyExchangeContribution (s₁ s₂ : SupercuspidalSegment)
    (M : MackeyTransferMatrix) : Sym2 (Option SupercuspidalSegment) →₀ ℤ :=
  Finsupp.single
    s(some ⟨s₁.lineTag, s₁.cuspidalDeg,
        min (upperSegment s₁ M.a11).initExp (upperSegment s₂ M.a21).initExp,
        M.a11 + M.a21, s₁.centralTwist + s₂.centralTwist⟩,
      if M.a12 + M.a22 = 0 then none
      else some ⟨s₁.lineTag, s₁.cuspidalDeg, max s₁.initExp s₂.initExp, M.a12 + M.a22, 0⟩) 1
/-- Grothendieck class $[Q(\Delta_1) \times Q(\Delta_2)]$ assembled from `[L(s₁, s₂)]` plus the
sum of `mackeyExchangeContribution` over `canonicalExchangeStrata s₁ s₂`. -/
noncomputable def steinbergProductClass (s₁ s₂ : SupercuspidalSegment) :
    Sym2 (Option SupercuspidalSegment) →₀ ℤ :=
  langlandsPairClass s₁ s₂ +
    ∑ M ∈ canonicalExchangeStrata s₁ s₂, mackeyExchangeContribution s₁ s₂ M
private lemma mackeyExchangeContribution_preceding {s₁ s₂ : SupercuspidalSegment}
    (hprec : SegmentPrecedes s₁ s₂) :
    mackeyExchangeContribution s₁ s₂ (precedingExchangeMatrix s₁ s₂) =
      linkedMergeClass s₁ s₂ := by
  have hov_le : overlapLen s₁ s₂ ≤ s₂.segLen := (overlapLen_le_segLen s₁ s₂).2
  have hovZ := natCast_overlapLen_of_segmentPrecedes hprec
  have hsum := unionSegment_segLen_add_overlapLen s₁ s₂
  have ha := hprec.2.2.2.2.1
  have h1le := initExp_le_endExp hprec.2.2.1.2
  have hcol1 : (⟨s₁.lineTag, s₁.cuspidalDeg,
      min (upperSegment s₁ s₁.segLen).initExp
        (upperSegment s₂ (s₂.segLen - overlapLen s₁ s₂)).initExp,
      s₁.segLen + (s₂.segLen - overlapLen s₁ s₂),
      s₁.centralTwist + s₂.centralTwist⟩ : SupercuspidalSegment) = unionSegment s₁ s₂ := by
    refine supercuspidalSegment_ext rfl rfl ?_ ?_ rfl
    · simp only [upperSegment, unionSegment]
      rw [Nat.cast_sub hov_le, hovZ, min_eq_left (le_of_lt ha)]
      unfold endExp at h1le ⊢
      omega
    · change s₁.segLen + (s₂.segLen - overlapLen s₁ s₂) = (unionSegment s₁ s₂).segLen
      omega
  unfold mackeyExchangeContribution linkedMergeClass precedingExchangeMatrix
  dsimp only
  rw [hcol1, zero_add]
  rfl
private lemma mackeyExchangeContribution_succeeding {s₁ s₂ : SupercuspidalSegment}
    (hprec : SegmentPrecedes s₂ s₁) :
    mackeyExchangeContribution s₁ s₂ (succeedingExchangeMatrix s₁ s₂) =
      linkedMergeClass s₁ s₂ := by
  have hov_le : overlapLen s₁ s₂ ≤ s₁.segLen := (overlapLen_le_segLen s₁ s₂).1
  have hovZ : (overlapLen s₁ s₂ : ℤ) = endExp s₂ + 1 - s₁.initExp := by
    rw [overlapLen_comm, natCast_overlapLen_of_segmentPrecedes hprec]
  have hsum := unionSegment_segLen_add_overlapLen s₁ s₂
  have ha := hprec.2.2.2.2.1
  have h2le := initExp_le_endExp hprec.2.2.1.2
  have hcol1 : (⟨s₁.lineTag, s₁.cuspidalDeg,
      min (upperSegment s₁ (s₁.segLen - overlapLen s₁ s₂)).initExp
        (upperSegment s₂ s₂.segLen).initExp,
      s₁.segLen - overlapLen s₁ s₂ + s₂.segLen,
      s₁.centralTwist + s₂.centralTwist⟩ : SupercuspidalSegment) = unionSegment s₁ s₂ := by
    refine supercuspidalSegment_ext rfl rfl ?_ ?_ rfl
    · simp only [upperSegment, unionSegment]
      rw [Nat.cast_sub hov_le, hovZ, min_eq_right (le_of_lt ha)]
      unfold endExp at h2le ⊢
      omega
    · change s₁.segLen - overlapLen s₁ s₂ + s₂.segLen = (unionSegment s₁ s₂).segLen
      omega
  unfold mackeyExchangeContribution linkedMergeClass succeedingExchangeMatrix
  dsimp only
  rw [hcol1, add_zero]
  rfl
/-- Exact evaluation of `mackeyExchangeContribution` on `precedingExchangeMatrix` and
`succeedingExchangeMatrix`. -/
theorem mackeyExchangeContribution_eq_linkedMergeClass {s₁ s₂ : SupercuspidalSegment} :
    (SegmentPrecedes s₁ s₂ →
      mackeyExchangeContribution s₁ s₂ (precedingExchangeMatrix s₁ s₂) = linkedMergeClass s₁ s₂) ∧
    (SegmentPrecedes s₂ s₁ →
      mackeyExchangeContribution s₁ s₂ (succeedingExchangeMatrix s₁ s₂) = linkedMergeClass s₁ s₂) :=
  ⟨mackeyExchangeContribution_preceding, mackeyExchangeContribution_succeeding⟩
/-- Unlinked Grothendieck irreducibility: when `¬ SegmentsLinked s₁ s₂`, `steinbergProductClass
s₁ s₂ = langlandsPairClass s₁ s₂` with support of cardinality $1$. -/
theorem steinbergProductClass_of_not_linked {s₁ s₂ : SupercuspidalSegment}
    (hunl : ¬ SegmentsLinked s₁ s₂) :
    steinbergProductClass s₁ s₂ = langlandsPairClass s₁ s₂ ∧
      (steinbergProductClass s₁ s₂).support.card = 1 := by
  have heq : steinbergProductClass s₁ s₂ = langlandsPairClass s₁ s₂ := by
    unfold steinbergProductClass
    rw [(canonicalExchangeStrata_characterization s₁ s₂).1 hunl, Finset.sum_empty, add_zero]
  refine ⟨heq, ?_⟩
  rw [heq]
  unfold langlandsPairClass
  rw [Finsupp.support_single _ one_ne_zero, Finset.card_singleton]
/-- Linked length-2 Grothendieck decomposition: when `SegmentsLinked s₁ s₂`,
`[Q(s₁) × Q(s₂)] = [L(s₁, s₂)] + [Q(s₁ ∪ s₂) × Q(s₁ ∩ s₂)]` with two distinct constituents. -/
theorem steinbergProductClass_of_linked {s₁ s₂ : SupercuspidalSegment}
    (hlink : SegmentsLinked s₁ s₂) :
    steinbergProductClass s₁ s₂ = langlandsPairClass s₁ s₂ + linkedMergeClass s₁ s₂ ∧
      langlandsPairClass s₁ s₂ ≠ linkedMergeClass s₁ s₂ ∧
      (steinbergProductClass s₁ s₂).support.card = 2 := by
  have hchar := canonicalExchangeStrata_characterization s₁ s₂
  have hsum : steinbergProductClass s₁ s₂ =
      langlandsPairClass s₁ s₂ + linkedMergeClass s₁ s₂ := by
    unfold steinbergProductClass
    rcases hlink with h12 | h21
    · rw [hchar.2.1 h12, Finset.sum_singleton, mackeyExchangeContribution_preceding h12]
    · rw [hchar.2.2 h21, Finset.sum_singleton, mackeyExchangeContribution_succeeding h21]
  rcases segLen_lt_unionSegment_of_linked hlink with ⟨hk1, hk2, _⟩
  let idxL : Sym2 (Option SupercuspidalSegment) := s(some s₁, some s₂)
  let idxM : Sym2 (Option SupercuspidalSegment) :=
    s(some (unionSegment s₁ s₂),
      if overlapLen s₁ s₂ = 0 then none else some (overlapSegment s₁ s₂))
  have hidx_ne : idxL ≠ idxM := fun hidx ↦ by
    have hmem : some (unionSegment s₁ s₂) ∈ idxL := by
      rw [hidx]
      exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with heq1 | heq2
    · injection heq1 with hu1
      exact lt_irrefl _ (hu1 ▸ hk1)
    · injection heq2 with hu2
      exact lt_irrefl _ (hu2 ▸ hk2)
  have hcls_ne : langlandsPairClass s₁ s₂ ≠ linkedMergeClass s₁ s₂ := fun hce ↦ by
    have heval := Finsupp.ext_iff.mp hce idxL
    change (Finsupp.single idxL (1 : ℤ)) idxL = (Finsupp.single idxM (1 : ℤ)) idxL at heval
    have hne_symm : idxM ≠ idxL := hidx_ne.symm
    simp only [Finsupp.single_apply, hne_symm, ↓reduceIte] at heval
    exact one_ne_zero heval
  refine ⟨hsum, hcls_ne, ?_⟩
  rw [hsum]
  unfold langlandsPairClass linkedMergeClass
  rw [Finsupp.support_single_add_single hidx_ne one_ne_zero one_ne_zero,
    Finset.card_pair hidx_ne]
/-- Universal Bernstein-Zelevinsky Grothendieck commutativity `[Q(s₁) × Q(s₂)] = [Q(s₂) × Q(s₁)]`
for all supercuspidal segments `s₁, s₂`. -/
theorem steinbergProductClass_comm (s₁ s₂ : SupercuspidalSegment) :
    steinbergProductClass s₁ s₂ = steinbergProductClass s₂ s₁ := by
  have hlang : langlandsPairClass s₁ s₂ = langlandsPairClass s₂ s₁ := by
    unfold langlandsPairClass
    rw [Sym2.eq_swap]
  by_cases hlink : SegmentsLinked s₁ s₂
  · have hlink2 : SegmentsLinked s₂ s₁ := segmentsLinked_comm.mp hlink
    rw [(steinbergProductClass_of_linked hlink).1, (steinbergProductClass_of_linked hlink2).1,
      hlang]
    congr 1
    have hsame : s₁.lineTag = s₂.lineTag ∧ s₁.cuspidalDeg = s₂.cuspidalDeg :=
      hlink.elim (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1.symm, h.2.1.symm⟩)
    rcases union_and_overlapSegment_comm_of_same_line hsame.1 hsame.2 with ⟨hu, ho⟩
    unfold linkedMergeClass
    rw [hu, overlapLen_comm, ho]
  · rw [(steinbergProductClass_of_not_linked hlink).1,
      (steinbergProductClass_of_not_linked fun h ↦ hlink (segmentsLinked_comm.mp h)).1, hlang]

/-! ### Closed General-Rank Ground Producers and Sharpness Counterexamples -/

/-- Closed composite-rank ground segment on $\mathrm{GL}_6(F_v)$ ($d = 2, k = 3$, $[-1, 1]$). -/
def glSixBaseSegment : SupercuspidalSegment := ⟨5, 2, -1, 3, 4⟩
/-- Closed composite-rank ground segment on $\mathrm{GL}_{12}(F_v)$ ($d = 3, k = 4$, $[2, 5]$). -/
def glTwelveHigherSegment : SupercuspidalSegment := ⟨7, 3, 2, 4, -3⟩
/-- Closed Bruhat-Mackey exchange matrix with rows $(3, 0)$ and $(2, 1)$ on $\mathrm{GL}_{12}$. -/
def glTwelvePrecedingMatrix : MackeyTransferMatrix := ⟨3, 0, 2, 1⟩
/-- Closed Bruhat-Mackey exchange matrix with rows $(2, 3)$ and $(4, 0)$ on $\mathrm{GL}_{27}$. -/
def glTwentySevenSucceedingMatrix : MackeyTransferMatrix := ⟨2, 3, 4, 0⟩
/-- Ground specialization (i): `glSixBaseSegment` ($\mathrm{GL}_6$) and `glTwelveHigherSegment`
($\mathrm{GL}_{12}$) form an irreducible Steinberg product on $\mathrm{GL}_{18}(F_v)$. -/
theorem glSix_glTwelve_unlinked_irreducible :
    IsCompositeRankSegment glSixBaseSegment ∧
      IsCompositeRankSegment glTwelveHigherSegment ∧
      segmentDegree glSixBaseSegment + segmentDegree glTwelveHigherSegment = 18 ∧
      ¬ isReducibleSteinbergProduct glSixBaseSegment glTwelveHigherSegment ∧
      steinbergProductLength glSixBaseSegment glTwelveHigherSegment = 1 := by
  have hunl : ¬ SegmentsLinked glSixBaseSegment glTwelveHigherSegment :=
    fun h ↦ h.elim (fun h1 ↦ absurd h1.1 (by decide)) (fun h2 ↦ absurd h2.1 (by decide))
  exact ⟨⟨⟨by decide, by decide⟩, by decide⟩, ⟨⟨by decide, by decide⟩, by decide⟩, by decide,
    fun hr ↦ hunl ((isReducibleSteinbergProduct_iff_segmentsLinked _ _).mp hr),
    (steinbergProductLength_dichotomy _ _).1.mpr hunl⟩
/-- Ground specialization (ii): on $\mathrm{GL}_{12}(F_v)$, `glSixBaseSegment` precedes
`shiftSegment 2 3 (-5) glSixBaseSegment` with exchange matrix `glTwelvePrecedingMatrix`. -/
theorem glTwelvePrecedingMatrix_ground_specialization :
    SegmentPrecedes glSixBaseSegment (shiftSegment 2 3 (-5) glSixBaseSegment) ∧
      precedingExchangeMatrix glSixBaseSegment (shiftSegment 2 3 (-5) glSixBaseSegment) =
        glTwelvePrecedingMatrix ∧
      IsCanonicalMackeyExchange glSixBaseSegment (shiftSegment 2 3 (-5) glSixBaseSegment)
        glTwelvePrecedingMatrix ∧
      steinbergProductLength glSixBaseSegment (shiftSegment 2 3 (-5) glSixBaseSegment) = 2 := by
  let s₂ := shiftSegment 2 3 (-5) glSixBaseSegment
  have hprec : SegmentPrecedes glSixBaseSegment s₂ :=
    ⟨rfl, rfl, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide, by decide⟩
  have hov : overlapLen glSixBaseSegment s₂ = 1 := by
    have hovZ := (natCast_overlapLen_of_segmentPrecedes hprec).trans
      (show endExp glSixBaseSegment + 1 - s₂.initExp = 1 by decide)
    exact_mod_cast hovZ
  have hmat : precedingExchangeMatrix glSixBaseSegment s₂ = glTwelvePrecedingMatrix :=
    mackeyTransferMatrix_ext rfl rfl (congrArg (3 - ·) hov) hov
  exact ⟨hprec, hmat, hmat ▸ isCanonicalMackeyExchange_precedingExchangeMatrix hprec,
    (steinbergProductLength_dichotomy _ _).2.1.mpr (Or.inl hprec)⟩

/-- Ground specialization: `glSixBaseSegment` satisfies `IsNonemptySegment`. -/
theorem glSixBaseSegment_isNonempty : IsNonemptySegment glSixBaseSegment :=
  glSix_glTwelve_unlinked_irreducible.1.1

/-- Ground specialization: `glTwelvePrecedingMatrix` realizes `IsElongatedMackeyMerge` on
`glSixBaseSegment` and `shiftSegment 2 3 (-5) glSixBaseSegment`. -/
theorem glTwelvePrecedingMatrix_isElongated :
    IsElongatedMackeyMerge glSixBaseSegment (shiftSegment 2 3 (-5) glSixBaseSegment)
      glTwelvePrecedingMatrix :=
  glTwelvePrecedingMatrix_ground_specialization.2.2.1.1

/-- Ground specialization (iii): on $\mathrm{GL}_{27}(F_v)$, `glTwelveHigherSegment` precedes
`shiftSegment 1 5 2 glTwelveHigherSegment`, realizing `glTwentySevenSucceedingMatrix`. -/
theorem glTwentySevenSucceedingMatrix_ground_specialization :
    SegmentPrecedes glTwelveHigherSegment (shiftSegment 1 5 2 glTwelveHigherSegment) ∧
      succeedingExchangeMatrix (shiftSegment 1 5 2 glTwelveHigherSegment) glTwelveHigherSegment =
        glTwentySevenSucceedingMatrix ∧
      IsCanonicalMackeyExchange (shiftSegment 1 5 2 glTwelveHigherSegment) glTwelveHigherSegment
        glTwentySevenSucceedingMatrix ∧
      (steinbergProductClass (shiftSegment 1 5 2 glTwelveHigherSegment)
        glTwelveHigherSegment).support.card = 2 := by
  let s₁ := shiftSegment 1 5 2 glTwelveHigherSegment
  have hprec : SegmentPrecedes glTwelveHigherSegment s₁ :=
    ⟨rfl, rfl, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide, by decide⟩
  have hov : overlapLen s₁ glTwelveHigherSegment = 3 := by
    have hovZ := (natCast_overlapLen_of_segmentPrecedes hprec).trans
      (show endExp glTwelveHigherSegment + 1 - s₁.initExp = 3 by decide)
    rw [overlapLen_comm]
    exact_mod_cast hovZ
  have hmat : succeedingExchangeMatrix s₁ glTwelveHigherSegment = glTwentySevenSucceedingMatrix :=
    mackeyTransferMatrix_ext (congrArg (5 - ·) hov) hov rfl rfl
  exact ⟨hprec, hmat, (canonicalMackeyExchange_iff_eq_succeeding hprec _).mpr hmat.symm,
    (steinbergProductClass_of_linked (Or.inr hprec)).2.2⟩
/-- Sharpness counterexample (i): nested segments $[-1, 1] \subset [-2, 2]$ on $d = 2$ have
positive overlap $3$, yet are unlinked and yield an irreducible Steinberg product. -/
theorem sharpness_nested_overlap_irreducible :
    exponentInterval glSixBaseSegment ⊆
        exponentInterval (shiftSegment (-1) 5 0 glSixBaseSegment) ∧
      overlapLen glSixBaseSegment (shiftSegment (-1) 5 0 glSixBaseSegment) = 3 ∧
      ¬ SegmentsLinked glSixBaseSegment (shiftSegment (-1) 5 0 glSixBaseSegment) ∧
      ¬ isReducibleSteinbergProduct glSixBaseSegment
        (shiftSegment (-1) 5 0 glSixBaseSegment) := by
  let outer := shiftSegment (-1) 5 0 glSixBaseSegment
  have hsub : exponentInterval glSixBaseSegment ⊆ exponentInterval outer := fun x hx ↦ by
    rw [mem_exponentInterval_iff] at hx ⊢
    dsimp only [outer, shiftSegment, glSixBaseSegment, endExp] at hx ⊢
    omega
  have hov : overlapLen glSixBaseSegment outer = 3 := by
    rw [overlapLen, Finset.inter_eq_left.mpr hsub, card_exponentInterval]
    rfl
  have hunl : ¬ SegmentsLinked glSixBaseSegment outer := fun hlink ↦
    ((@segmentsLinked_iff_interval_geometry glSixBaseSegment outer ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ rfl rfl).mp hlink).1 hsub
  exact ⟨hsub, hov, hunl,
    fun hr ↦ hunl ((isReducibleSteinbergProduct_iff_segmentsLinked _ _).mp hr)⟩
/-- Sharpness counterexample (ii): non-nested segments $[2, 5]$ and $[7, 8]$ separated by a gap at
$6$ and non-transitivity $[-1, 1] \prec [2, 3] \prec [4, 5]$ yield irreducible products. -/
theorem sharpness_gap_and_nontransitivity :
    (6 : ℤ) ∉ exponentInterval glTwelveHigherSegment ∪
        exponentInterval (shiftSegment 5 2 0 glTwelveHigherSegment) ∧
      ¬ isReducibleSteinbergProduct glTwelveHigherSegment
        (shiftSegment 5 2 0 glTwelveHigherSegment) ∧
      SegmentPrecedes glSixBaseSegment (shiftSegment 3 2 0 glSixBaseSegment) ∧
      SegmentPrecedes (shiftSegment 3 2 0 glSixBaseSegment)
        (shiftSegment 5 2 1 glSixBaseSegment) ∧
      ¬ isReducibleSteinbergProduct glSixBaseSegment
        (shiftSegment 5 2 1 glSixBaseSegment) := by
  let far := shiftSegment 5 2 0 glTwelveHigherSegment
  have hgap6 : (6 : ℤ) ∉ exponentInterval glTwelveHigherSegment ∪ exponentInterval far := by
    simp only [Finset.mem_union, mem_exponentInterval_iff, glTwelveHigherSegment, far,
      shiftSegment, endExp]
    omega
  have hunl_far : ¬ SegmentsLinked glTwelveHigherSegment far :=
    fun h ↦ h.elim (fun h1 ↦ absurd h1.2.2.2.2.2.1 (by decide))
      (fun h2 ↦ absurd h2.2.2.2.2.1 (by decide))
  let sTop := shiftSegment 5 2 1 glSixBaseSegment
  have hunl13 : ¬ SegmentsLinked glSixBaseSegment sTop :=
    fun h ↦ h.elim (fun h1 ↦ absurd h1.2.2.2.2.2.1 (by decide))
      (fun h2 ↦ absurd h2.2.2.2.2.1 (by decide))
  exact ⟨hgap6, fun hr ↦ hunl_far ((isReducibleSteinbergProduct_iff_segmentsLinked _ _).mp hr),
    ⟨rfl, rfl, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide, by decide⟩,
    ⟨rfl, rfl, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide, by decide⟩,
    fun hr ↦ hunl13 ((isReducibleSteinbergProduct_iff_segmentsLinked _ _).mp hr)⟩

end PadicGroups.GeneralizedSteinbergSegment

end

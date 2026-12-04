module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Logic.Relation
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bernstein-Zelevinsky-Rodier Langlands Multiset Classification and Local Factors on $\mathrm{GL}_n$

Combinatorial and representation-theoretic foundations of the Bernstein-Zelevinsky-Rodier
classification of irreducible smooth representations of $\mathrm{GL}_n(F_v)$ ($n \ge 2$) over a
non-archimedean local field $F_v$, together with the multiplicative and additive decomposition of
local $L$-factors, $\varepsilon$-factors, central character shifts, and Artin-Steinberg conductors:

1. **Supercuspidal segment blocks and contragredient duality**: pure-data blocks
   $\Delta = [\rho \nu^a, \rho \nu^{a + k - 1}]$ of degree $d k$, involutive contragredient
   duality reversing $[a, b]$ to $[-b, -a]$, and admissible degree-$n$ unordered multisets.
2. **Precedent-free standard orderings**: canonical non-increasing doubled-center merge-sort
   realizing Rodier's precedent-free ordering, canonical uniqueness, and unlinked adjacent swaps.
3. **Zelevinsky linked merges, unitriangular Grothendieck transition, and Langlands bijection**:
   strict monotonicity of $\sum k_i^2 \le n^2$ under linked merges, well-foundedness and $n^2$
   chain bounds, finite Möbius-Neumann inversion on the Grothendieck group, and the bijection
   between degree-$n$ admissible segment multisets and irreducible Langlands quotient parameters.
4. **Local $L$- and $\varepsilon$-factors**: surviving top-shift Euler factors and exact
   Godement-Jacquet $\gamma$-factor cancellation yielding $(-\alpha)^{k-1}(q_v^{1/2}X)^{k-1}$.

## References
* A. V. Zelevinsky (1980), Ann. Sci. École Norm. Sup. (4) 13, 165-210.
* F. Rodier (1982), Séminaire Bourbaki, Exp. No. 587, Astérisque 92-93, 201-218.
* R. Godement and H. Jacquet (1972), Lecture Notes in Mathematics, Vol. 260, Springer-Verlag.
* H. Jacquet, I. I. Piatetski-Shapiro, and J. Shalika (1983), Amer. J. Math. 105, 367-464.
-/

public section

namespace PadicGroups.LanglandsMultisetBijection

/-! ### 1. Supercuspidal segment blocks, contragredient duality, and unordered multisets -/
/-- Pure-data descriptor of a supercuspidal segment block
$\Delta = [\rho \nu^a, \rho \nu^{a + k - 1}]$ over $\mathrm{GL}_d(F_v)$. -/
structure SegmentBlock where
  /-- Canonical index of the unitary supercuspidal equivalence class $\rho$. -/
  cuspClassId : ℕ
  /-- Ambient general linear rank $d$ of the base supercuspidal representation $\rho$. -/
  cuspDeg : ℕ
  /-- Initial unramified determinant twist exponent $a \in \mathbb{Z}$. -/
  startShift : ℤ
  /-- Number $k$ of consecutive $\nu$-shifts in the segment ladder. -/
  blockLen : ℕ
  /-- Local ramification conductor $f(\rho)$ of the base supercuspidal representation. -/
  ramificationCond : ℕ
  /-- Rational Frobenius parameter $\alpha$ attached to unramified rank-one lines. -/
  frobParam : ℚ
/-- Componentwise extensionality for `SegmentBlock`. -/
@[scoped ext] theorem SegmentBlock.ext {b₁ b₂ : SegmentBlock}
    (hId : b₁.cuspClassId = b₂.cuspClassId) (hDeg : b₁.cuspDeg = b₂.cuspDeg)
    (hStart : b₁.startShift = b₂.startShift) (hLen : b₁.blockLen = b₂.blockLen)
    (hCond : b₁.ramificationCond = b₂.ramificationCond)
    (hFrob : b₁.frobParam = b₂.frobParam) : b₁ = b₂ := by
  rcases b₁ with ⟨_, _, _, _, _, _⟩
  rcases b₂ with ⟨_, _, _, _, _, _⟩
  subst hId hDeg hStart hLen hCond hFrob
  rfl
/-- Decidable equality on `SegmentBlock` induced by its six arithmetic coordinates. -/
scoped instance instDecidableEqSegmentBlock : DecidableEq SegmentBlock := fun b₁ b₂ ↦
  if h : b₁.cuspClassId = b₂.cuspClassId ∧ b₁.cuspDeg = b₂.cuspDeg ∧
      b₁.startShift = b₂.startShift ∧ b₁.blockLen = b₂.blockLen ∧
      b₁.ramificationCond = b₂.ramificationCond ∧ b₁.frobParam = b₂.frobParam then
    isTrue (SegmentBlock.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
  else isFalse (fun hEq ↦ h (hEq ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
/-- Admissibility of a supercuspidal segment block: $d \ge 1$, $k \ge 1$, $f(\rho) \ge d$ whenever
$d > 1$, and non-zero Frobenius parameter. -/
def AdmissibleBlock (b : SegmentBlock) : Prop :=
  1 ≤ b.cuspDeg ∧ 1 ≤ b.blockLen ∧ (1 < b.cuspDeg → b.cuspDeg ≤ b.ramificationCond) ∧
    b.frobParam ≠ 0
/-- Ambient general linear degree $d k$ of the generalized Steinberg representation $Q(\Delta)$. -/
def blockDegree (b : SegmentBlock) : ℕ := b.cuspDeg * b.blockLen 
/-- Terminal determinant twist exponent $a + k - 1 \in \mathbb{Z}$ of a segment block. -/
def stopShift (b : SegmentBlock) : ℤ := b.startShift + (b.blockLen : ℤ) - 1 
/-- Every admissible segment block has positive degree $d k \ge 1$ and $a \le b$. -/
theorem blockDegree_pos_and_shift_le_of_admissible {b : SegmentBlock} (hb : AdmissibleBlock b) :
    1 ≤ blockDegree b ∧ b.startShift ≤ stopShift b := by
  have hLen : (1 : ℤ) ≤ (b.blockLen : ℤ) := Nat.one_le_cast.mpr hb.2.1
  unfold blockDegree stopShift
  exact ⟨Nat.mul_pos hb.1 hb.2.1, by omega⟩
/-- Doubled segment center $2 c(\Delta) = a + b = 2 a + k - 1 \in \mathbb{Z}$. -/
def doubleCenter (b : SegmentBlock) : ℤ := b.startShift + stopShift b 
/-- Explicit linear formula $2 a + k - 1$ for `doubleCenter`. -/
theorem doubleCenter_eq (b : SegmentBlock) :
    doubleCenter b = 2 * b.startShift + (b.blockLen : ℤ) - 1 := by
  unfold doubleCenter stopShift
  omega
/-- Involutive contragredient pairing on cuspidal class indices, fixing even self-dual indices and
exchanging odd pairs $4 m + 1 \leftrightarrow 4 m + 3$. -/
def cuspDualId (c : ℕ) : ℕ := if c % 2 = 0 then c else if c % 4 = 1 then c + 2 else c - 2 
/-- The cuspidal contragredient index map `cuspDualId` is strictly involutive on $\mathbb{N}$. -/
@[scoped simp] theorem cuspDualId_involutive (c : ℕ) : cuspDualId (cuspDualId c) = c := by
  unfold cuspDualId
  split_ifs
  all_goals omega
/-- Contragredient involution sending $[\rho \nu^a, \rho \nu^b]$ to
$[\rho^\vee \nu^{-b}, \rho^\vee \nu^{-a}]$ and inverting `frobParam`. -/
def dualBlock (b : SegmentBlock) : SegmentBlock :=
  { cuspClassId := cuspDualId b.cuspClassId, cuspDeg := b.cuspDeg, startShift := -stopShift b,
    blockLen := b.blockLen, ramificationCond := b.ramificationCond, frobParam := b.frobParam⁻¹ }
/-- Terminal shift of `dualBlock b` equals $-a$, reversing $[a, b]$ to $[-b, -a]$. -/
@[scoped simp]
theorem stopShift_dualBlock (b : SegmentBlock) : stopShift (dualBlock b) = -b.startShift := by
  unfold dualBlock stopShift
  dsimp only
  omega
/-- Applying `dualBlock` twice recovers the original segment block identically. -/
@[scoped simp] theorem dualBlock_dualBlock (b : SegmentBlock) : dualBlock (dualBlock b) = b := by
  refine SegmentBlock.ext (cuspDualId_involutive b.cuspClassId) rfl ?_ rfl rfl (inv_inv b.frobParam)
  change -stopShift (dualBlock b) = b.startShift
  rw [stopShift_dualBlock, neg_neg] 
/-- Contragredient duality negates `doubleCenter`. -/
@[scoped simp] theorem doubleCenter_dualBlock (b : SegmentBlock) :
    doubleCenter (dualBlock b) = -doubleCenter b := by
  change -stopShift b + stopShift (dualBlock b) = -(b.startShift + stopShift b)
  rw [stopShift_dualBlock]
  omega
/-- Contragredient duality preserves the ambient general linear degree $d k$ of a segment block. -/
@[scoped simp] theorem blockDegree_dualBlock (b : SegmentBlock) :
    blockDegree (dualBlock b) = blockDegree b := by rfl
/-- Contragredient duality preserves block admissibility. -/
@[scoped simp] theorem admissibleBlock_dualBlock_iff (b : SegmentBlock) :
    AdmissibleBlock (dualBlock b) ↔ AdmissibleBlock b := by simp [AdmissibleBlock, dualBlock]
/-- Total general linear degree $\sum_{\Delta \in M} d_\Delta k_\Delta$ of a segment multiset. -/
def multisetTotalDeg (M : Multiset SegmentBlock) : ℕ := (M.map blockDegree).sum 
/-- Additivity of `multisetTotalDeg` across multiset sum (parabolic induction). -/
@[scoped simp] theorem multisetTotalDeg_add (M₁ M₂ : Multiset SegmentBlock) :
    multisetTotalDeg (M₁ + M₂) = multisetTotalDeg M₁ + multisetTotalDeg M₂ := by
  simp [multisetTotalDeg]
/-- Admissibility of an unordered segment multiset parametrizing a standard module and Langlands
quotient on $\mathrm{GL}_n(F_v)$ of rank $n \ge 2$. -/
def AdmissibleMultisetOfDeg (n : ℕ) (M : Multiset SegmentBlock) : Prop :=
  2 ≤ n ∧ multisetTotalDeg M = n ∧ ∀ b ∈ M, AdmissibleBlock b
/-- Elementwise contragredient involution on unordered multisets of segment blocks. -/
def dualMultiset (M : Multiset SegmentBlock) : Multiset SegmentBlock := M.map dualBlock 
/-- Multiset contragredient is an exact involution. -/
@[scoped simp] theorem dualMultiset_dualMultiset (M : Multiset SegmentBlock) :
    dualMultiset (dualMultiset M) = M := by simp [dualMultiset]
/-- Multiset contragredient preserves total degree and `AdmissibleMultisetOfDeg n`. -/
@[scoped simp]
theorem admissibleMultisetOfDeg_dualMultiset_iff (n : ℕ) (M : Multiset SegmentBlock) :
    AdmissibleMultisetOfDeg n (dualMultiset M) ↔ AdmissibleMultisetOfDeg n M := by
  have hDegEq : multisetTotalDeg (dualMultiset M) = multisetTotalDeg M := by
    simp [multisetTotalDeg, dualMultiset]
  refine ⟨fun ⟨hn, hDeg, hAdm⟩ ↦ ⟨hn, hDegEq ▸ hDeg, fun b hb ↦ ?_⟩,
    fun ⟨hn, hDeg, hAdm⟩ ↦ ⟨hn, hDegEq.symm ▸ hDeg, fun b hb ↦ ?_⟩⟩
  · exact (admissibleBlock_dualBlock_iff b).mp (hAdm (dualBlock b) (Multiset.mem_map_of_mem _ hb))
  · rcases Multiset.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
    exact (admissibleBlock_dualBlock_iff b₀).mpr (hAdm b₀ hb₀)
/-- Every admissible segment multiset of rank $n \ge 2$ is non-empty. -/
theorem card_pos_of_admissibleMultisetOfDeg {n : ℕ} {M : Multiset SegmentBlock}
    (hM : AdmissibleMultisetOfDeg n M) : 1 ≤ M.card := by
  rcases hM with ⟨hn, hDeg, _⟩
  by_contra hEmpty
  have hZeroM : M = 0 := Multiset.card_eq_zero.mp (by omega)
  subst hZeroM
  simp [multisetTotalDeg] at hDeg
  omega

/-! ### 2. Precedent-free standard orderings and unlinked commutation -/
/-- Strict interval-shift order $a_1 < a_2 \le b(\Delta_1) + 1$ and $b(\Delta_1) < b(\Delta_2)$
for segment blocks. -/
def BlockShiftOrder (b₁ b₂ : SegmentBlock) : Prop :=
  b₁.startShift < b₂.startShift ∧ b₂.startShift ≤ stopShift b₁ + 1 ∧
    stopShift b₁ < stopShift b₂
/-- Zelevinsky-Rodier segment precedence $\Delta_1 \prec \Delta_2$ over a common supercuspidal
class: $k_1, k_2 \ge 1$, $a_1 < a_2 \le b_1 + 1$, and $b_1 < b_2$. -/
def BlockPrecedes (b₁ b₂ : SegmentBlock) : Prop :=
  b₁.cuspClassId = b₂.cuspClassId ∧ b₁.cuspDeg = b₂.cuspDeg ∧
    1 ≤ b₁.blockLen ∧ 1 ≤ b₂.blockLen ∧ BlockShiftOrder b₁ b₂
/-- Projection from `BlockPrecedes` onto `BlockShiftOrder`. -/
theorem blockPrecedes_shiftOrder {b₁ b₂ : SegmentBlock}
    (h : BlockPrecedes b₁ b₂) : BlockShiftOrder b₁ b₂ := h.2.2.2.2
/-- Segment precedence $\Delta_1 \prec \Delta_2$ forces $2 c(\Delta_1) < 2 c(\Delta_2)$. -/
theorem doubleCenter_lt_of_blockPrecedes {b₁ b₂ : SegmentBlock} (h : BlockPrecedes b₁ b₂) :
    doubleCenter b₁ < doubleCenter b₂ := by
  rcases h with ⟨_, _, _, _, hStart, _, hStop⟩
  unfold doubleCenter
  omega
/-- Segment precedence is irreflexive and asymmetric. -/
theorem blockPrecedes_irrefl_and_asymm (b₁ b₂ : SegmentBlock) :
    ¬ BlockPrecedes b₁ b₁ ∧ (BlockPrecedes b₁ b₂ → ¬ BlockPrecedes b₂ b₁) :=
  ⟨fun h ↦ by linarith [doubleCenter_lt_of_blockPrecedes h],
    fun h₁₂ h₂₁ ↦ by linarith [doubleCenter_lt_of_blockPrecedes h₁₂,
      doubleCenter_lt_of_blockPrecedes h₂₁]⟩
/-- Contragredient duality reverses segment precedence: $\Delta_1^\vee \prec \Delta_2^\vee \iff
\Delta_2 \prec \Delta_1$. -/
theorem blockPrecedes_dualBlock_iff {b₁ b₂ : SegmentBlock} :
    BlockPrecedes (dualBlock b₁) (dualBlock b₂) ↔ BlockPrecedes b₂ b₁ := by
  constructor
  · rintro ⟨hId, hDeg, hL₁, hL₂, hStart, hAdj, hStop⟩
    have hIdEq : b₂.cuspClassId = b₁.cuspClassId := by
      have hInv := congrArg cuspDualId hId
      simp [dualBlock] at hInv
      exact hInv.symm
    rw [stopShift_dualBlock] at hAdj
    rw [stopShift_dualBlock, stopShift_dualBlock] at hStop
    dsimp only [dualBlock] at hDeg hL₁ hL₂ hStart hAdj
    exact ⟨hIdEq, hDeg.symm, hL₂, hL₁, by omega, by omega, by omega⟩
  · rintro ⟨hId, hDeg, hL₂, hL₁, hStart, hAdj, hStop⟩
    refine ⟨by simp [dualBlock, hId], hDeg.symm, hL₁, hL₂, ?_, ?_, ?_⟩
    · dsimp only [dualBlock]
      omega
    · change -stopShift b₂ ≤ stopShift (dualBlock b₁) + 1
      rw [stopShift_dualBlock]
      omega
    · rw [stopShift_dualBlock, stopShift_dualBlock]
      omega
/-- Two segment blocks are linked in the sense of Zelevinsky when one precedes the other. -/
def BlocksLinked (b₁ b₂ : SegmentBlock) : Prop := BlockPrecedes b₁ b₂ ∨ BlockPrecedes b₂ b₁ 
/-- Lexicographic sorting key with primary coordinate `-doubleCenter b`. -/
def blockOrderKey (b : SegmentBlock) : ℤ ×ₗ ℕ ×ₗ ℕ ×ₗ ℤ ×ₗ ℕ ×ₗ ℕ ×ₗ ℚ :=
  toLex (-doubleCenter b, toLex (b.cuspClassId, toLex (b.cuspDeg,
    toLex (b.startShift, toLex (b.blockLen, toLex (b.ramificationCond, b.frobParam))))))
/-- Injectivity of `blockOrderKey` across all six segment coordinates. -/
theorem blockOrderKey_injective : Function.Injective blockOrderKey := fun b₁ b₂ hEq ↦ by
  have h₁ := congrArg (Prod.snd ∘ ofLex) hEq
  have h₂ := congrArg (Prod.snd ∘ ofLex) h₁
  have h₃ := congrArg (Prod.snd ∘ ofLex) h₂
  have h₄ := congrArg (Prod.snd ∘ ofLex) h₃
  have h₅ := congrArg (Prod.snd ∘ ofLex) h₄
  exact SegmentBlock.ext
    (congrArg (Prod.fst ∘ ofLex) h₁) (congrArg (Prod.fst ∘ ofLex) h₂)
    (congrArg (Prod.fst ∘ ofLex) h₃) (congrArg (Prod.fst ∘ ofLex) h₄)
    (congrArg (Prod.fst ∘ ofLex) h₅) (congrArg (Prod.snd ∘ ofLex) h₅)
/-- Canonical linear order on `SegmentBlock` sorting by non-increasing `doubleCenter`. -/
def blockCanonLe (b₁ b₂ : SegmentBlock) : Prop := blockOrderKey b₁ ≤ blockOrderKey b₂ 
/-- Decidability of `blockCanonLe`. -/
scoped instance instDecidableRelBlockCanonLe : DecidableRel blockCanonLe :=
  fun b₁ b₂ ↦ inferInstanceAs (Decidable (blockOrderKey b₁ ≤ blockOrderKey b₂))
/-- Transitivity of `blockCanonLe`. -/
scoped instance instIsTransBlockCanonLe : IsTrans SegmentBlock blockCanonLe where
  trans _ _ _ h₁₂ h₂₃ := le_trans h₁₂ h₂₃
/-- Antisymmetry of `blockCanonLe`. -/
scoped instance instAntisymmBlockCanonLe : Std.Antisymm blockCanonLe where
  antisymm _ _ h₁₂ h₂₁ := blockOrderKey_injective (le_antisymm h₁₂ h₂₁)
/-- Totality of `blockCanonLe`. -/
scoped instance instTotalBlockCanonLe : Std.Total blockCanonLe where
  total b₁ b₂ := le_total (blockOrderKey b₁) (blockOrderKey b₂)
/-- Ordering $b_1$ before $b_2$ under `blockCanonLe` enforces $2 c(b_2) \le 2 c(b_1)$ and rules out
$\Delta_1 \prec \Delta_2$. -/
theorem not_blockPrecedes_of_blockCanonLe {b₁ b₂ : SegmentBlock} (h : blockCanonLe b₁ b₂) :
    doubleCenter b₂ ≤ doubleCenter b₁ ∧ ¬ BlockPrecedes b₁ b₂ := by
  have hGe : doubleCenter b₂ ≤ doubleCenter b₁ := by
    rcases Prod.Lex.le_iff.mp h with hlt | ⟨heq, _⟩
    · dsimp only [blockOrderKey, ofLex_toLex] at hlt
      omega
    · dsimp only [blockOrderKey, ofLex_toLex] at heq
      omega
  exact ⟨hGe, fun hPrec ↦ by linarith [doubleCenter_lt_of_blockPrecedes hPrec]⟩
/-- Canonical ordered standard-module sequence from merge-sorting $M$ under `blockCanonLe`. -/
def langlandsOrderedList (M : Multiset SegmentBlock) : List SegmentBlock := M.sort blockCanonLe 
/-- Coercing `langlandsOrderedList M` to `Multiset SegmentBlock` recovers $M$ identically. -/
@[scoped simp] theorem coe_langlandsOrderedList (M : Multiset SegmentBlock) :
    (langlandsOrderedList M : Multiset SegmentBlock) = M := Multiset.sort_eq M blockCanonLe
/-- `langlandsOrderedList M` is pairwise sorted with respect to `blockCanonLe`. -/
theorem langlandsOrderedList_pairwise_canonLe (M : Multiset SegmentBlock) :
    (langlandsOrderedList M).Pairwise blockCanonLe := Multiset.pairwise_sort M blockCanonLe
/-- Precedent-free standard-module predicate: no earlier block precedes any later block. -/
def IsPrecedentFreeList (L : List SegmentBlock) : Prop :=
  L.Pairwise (fun b₁ b₂ ↦ ¬ BlockPrecedes b₁ b₂)

/-- Rodier precedent-free ordering theorem: `langlandsOrderedList M` represents $M$ and satisfies
`IsPrecedentFreeList`. -/
theorem langlandsOrderedList_precedentFree (M : Multiset SegmentBlock) :
    (langlandsOrderedList M : Multiset SegmentBlock) = M ∧
      IsPrecedentFreeList (langlandsOrderedList M) :=
  ⟨coe_langlandsOrderedList M,
    (langlandsOrderedList_pairwise_canonLe M).imp (fun h ↦ (not_blockPrecedes_of_blockCanonLe h).2)⟩

/-- Canonical uniqueness of `langlandsOrderedList M` among `blockCanonLe`-sorted lists for $M$. -/
theorem eq_langlandsOrderedList_iff {L : List SegmentBlock} {M : Multiset SegmentBlock} :
    L.Pairwise blockCanonLe ∧ (L : Multiset SegmentBlock) = M ↔ L = langlandsOrderedList M := by
  refine ⟨fun ⟨hSort, hCoe⟩ ↦ ?_, ?_⟩
  · have hPerm : L.Perm (langlandsOrderedList M) := by
      rw [← Multiset.coe_eq_coe, hCoe, coe_langlandsOrderedList]
    exact hPerm.eq_of_pairwise' hSort (langlandsOrderedList_pairwise_canonLe M)
  · rintro rfl
    exact ⟨langlandsOrderedList_pairwise_canonLe M, coe_langlandsOrderedList M⟩

/-- Swapping an adjacent unlinked pair $(b_1, b_2)$ preserves `IsPrecedentFreeList`. -/
theorem precedentFree_adjacent_unlinked_swap {pre suf : List SegmentBlock}
    {b₁ b₂ : SegmentBlock} (hUnlinked : ¬ BlocksLinked b₁ b₂)
    (hPF : IsPrecedentFreeList (pre ++ [b₁, b₂] ++ suf)) :
    IsPrecedentFreeList (pre ++ [b₂, b₁] ++ suf) := by
  unfold IsPrecedentFreeList at hPF ⊢
  rw [List.append_assoc, List.pairwise_append] at hPF ⊢
  rcases hPF with ⟨hPre, hMidSuf, hCross⟩
  refine ⟨hPre, ?_, fun x hx y hy ↦ hCross x hx y ?_⟩
  · simp only [List.cons_append, List.nil_append, List.pairwise_cons] at hMidSuf ⊢
    rcases hMidSuf with ⟨hb₁, hb₂, hSuf⟩
    refine ⟨fun x hx ↦ ?_, fun x hxSuf ↦ hb₁ x (List.mem_cons_of_mem b₂ hxSuf), hSuf⟩
    rcases List.mem_cons.mp hx with rfl | hxSuf
    · exact fun hPrec₂₁ ↦ hUnlinked (Or.inr hPrec₂₁)
    · exact hb₂ x hxSuf
  · simp only [List.cons_append, List.nil_append, List.mem_cons] at hy ⊢
    rcases hy with rfl | rfl | hySuf
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hySuf)

/-! ### 3. Zelevinsky linked merges, Grothendieck unitriangularity, and Langlands bijection -/

/-- Quadratic segment-length potential $\Phi(M) = \sum_{\Delta \in M} k_\Delta^2$. -/
def quadraticBlockPotential (M : Multiset SegmentBlock) : ℕ := (M.map (fun b ↦ b.blockLen ^ 2)).sum

/-- Additivity of `quadraticBlockPotential` across multiset sum. -/
@[scoped simp] theorem quadraticBlockPotential_add (M₁ M₂ : Multiset SegmentBlock) :
    quadraticBlockPotential (M₁ + M₂) =
      quadraticBlockPotential M₁ + quadraticBlockPotential M₂ := by simp [quadraticBlockPotential]
private lemma multiset_sum_sq_le_sq_sum (s : Multiset ℕ) :
    (s.map (fun x ↦ x ^ 2)).sum ≤ s.sum ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hNonneg : 0 ≤ a * t.sum := Nat.zero_le _
    nlinarith

/-- For every admissible segment multiset $M$ of degree $n \ge 2$, $1 \le \Phi(M) \le n^2$. -/
theorem quadraticBlockPotential_bounds {n : ℕ} {M : Multiset SegmentBlock}
    (hM : AdmissibleMultisetOfDeg n M) :
    1 ≤ quadraticBlockPotential M ∧ quadraticBlockPotential M ≤ n ^ 2 := by
  have hCardPos : 0 < M.card := card_pos_of_admissibleMultisetOfDeg hM
  rcases hM with ⟨_, hDeg, hAdm⟩
  rcases Multiset.card_pos_iff_exists_mem.mp hCardPos with ⟨b₀, hb₀⟩
  rcases Multiset.exists_cons_of_mem hb₀ with ⟨R, hEqM⟩
  have hPos : 1 ≤ quadraticBlockPotential M := by
    have hLen : 1 ≤ b₀.blockLen := (hAdm b₀ hb₀).2.1
    rw [hEqM]
    simp only [quadraticBlockPotential, Multiset.map_cons, Multiset.sum_cons]
    exact Nat.le_add_right_of_le (Nat.one_le_pow 2 _ hLen)
  have hPointwise :
      (M.map (fun b ↦ b.blockLen ^ 2)).sum ≤ (M.map (fun b ↦ blockDegree b ^ 2)).sum := by
    clear hEqM hPos hb₀ R b₀ hCardPos hDeg
    induction M using Multiset.induction_on with
    | empty => simp
    | cons b t ih =>
      have hb : AdmissibleBlock b := hAdm b (Multiset.mem_cons_self b t)
      have hSq : b.blockLen ^ 2 ≤ blockDegree b ^ 2 :=
        Nat.pow_le_pow_left (Nat.le_mul_of_pos_left b.blockLen hb.1) 2
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact Nat.add_le_add hSq (ih (fun x hx ↦ hAdm x (Multiset.mem_cons_of_mem hx)))
  have hSumSq : (M.map (fun b ↦ blockDegree b ^ 2)).sum ≤ (M.map blockDegree).sum ^ 2 := by
    simpa [Multiset.map_map] using multiset_sum_sq_le_sq_sum (M.map blockDegree)
  refine ⟨hPos, ?_⟩
  unfold quadraticBlockPotential
  unfold multisetTotalDeg at hDeg
  exact hDeg ▸ le_trans hPointwise hSumSq

/-- Overlap length $r = \max(0, b_1 + 1 - a_2)$ between an ordered pair of segment blocks. -/
def blockOverlapLen (b₁ b₂ : SegmentBlock) : ℕ := (stopShift b₁ + 1 - b₂.startShift).toNat 
private lemma blockOverlapLen_bounds_of_precedes {b₁ b₂ : SegmentBlock}
    (h : BlockPrecedes b₁ b₂) :
    (blockOverlapLen b₁ b₂ : ℤ) = stopShift b₁ + 1 - b₂.startShift ∧
      blockOverlapLen b₁ b₂ < b₁.blockLen ∧ blockOverlapLen b₁ b₂ < b₂.blockLen := by
  rcases h with ⟨_, _, _, _, hStart, hAdj, hStop⟩
  have hCast : (blockOverlapLen b₁ b₂ : ℤ) = stopShift b₁ + 1 - b₂.startShift :=
    Int.toNat_of_nonneg (by omega)
  unfold stopShift at hCast hStop
  exact ⟨hCast, by omega, by omega⟩

/-- Union segment block $\Delta_1 \cup \Delta_2 = [\rho \nu^{a_1}, \rho \nu^{b_2}]$. -/
def mergedBlock (b₁ b₂ : SegmentBlock) : SegmentBlock :=
  { cuspClassId := b₁.cuspClassId, cuspDeg := b₁.cuspDeg, startShift := b₁.startShift,
    blockLen := b₁.blockLen + b₂.blockLen - blockOverlapLen b₁ b₂,
    ramificationCond := b₁.ramificationCond, frobParam := b₁.frobParam }

/-- Intersection segment block $\Delta_1 \cap \Delta_2 = [\rho \nu^{a_2}, \rho \nu^{b_1}]$. -/
def interBlock (b₁ b₂ : SegmentBlock) : SegmentBlock :=
  { cuspClassId := b₁.cuspClassId, cuspDeg := b₁.cuspDeg, startShift := b₂.startShift,
    blockLen := blockOverlapLen b₁ b₂, ramificationCond := b₁.ramificationCond,
    frobParam := b₁.frobParam }

/-- Elementary Zelevinsky replacement multiset for $\Delta_1 \prec \Delta_2$. -/
def linkedReplacement (b₁ b₂ : SegmentBlock) : Multiset SegmentBlock :=
  if blockOverlapLen b₁ b₂ = 0 then {mergedBlock b₁ b₂}
  else mergedBlock b₁ b₂ ::ₘ {interBlock b₁ b₂}

/-- Terminal shifts of `mergedBlock` and `interBlock` match `stopShift b₂` and `stopShift b₁`. -/
theorem stopShift_merged_and_inter {b₁ b₂ : SegmentBlock} (h : BlockPrecedes b₁ b₂) :
    stopShift (mergedBlock b₁ b₂) = stopShift b₂ ∧
      stopShift (interBlock b₁ b₂) = stopShift b₁ := by
  rcases blockOverlapLen_bounds_of_precedes h with ⟨hCast, hLt₁, _⟩
  have hSubCast : ((b₁.blockLen + b₂.blockLen - blockOverlapLen b₁ b₂ : ℕ) : ℤ) =
        (b₁.blockLen : ℤ) + (b₂.blockLen : ℤ) - (blockOverlapLen b₁ b₂ : ℤ) := by omega
  unfold stopShift at hCast ⊢
  dsimp only [mergedBlock, interBlock]
  rw [hSubCast, hCast]
  exact ⟨by omega, by omega⟩

/-- Elementary linked replacement preserves ambient degree and admissibility while increasing
`quadraticBlockPotential` by at least $2$. -/
theorem linkedReplacement_invariants {b₁ b₂ : SegmentBlock} (hPrec : BlockPrecedes b₁ b₂)
    (hb₁ : AdmissibleBlock b₁) :
    multisetTotalDeg (linkedReplacement b₁ b₂) = blockDegree b₁ + blockDegree b₂ ∧
      (∀ b ∈ linkedReplacement b₁ b₂, AdmissibleBlock b) ∧
      quadraticBlockPotential (b₁ ::ₘ {b₂}) + 2 ≤
        quadraticBlockPotential (linkedReplacement b₁ b₂) := by
  rcases blockOverlapLen_bounds_of_precedes hPrec with ⟨_, hLt₁, hLt₂⟩
  have hDegEq : b₁.cuspDeg = b₂.cuspDeg := hPrec.2.1
  have hMergedAdm : AdmissibleBlock (mergedBlock b₁ b₂) := by
    refine ⟨hb₁.1, ?_, hb₁.2.2.1, hb₁.2.2.2⟩
    dsimp only [mergedBlock]
    omega
  have hSqGain : b₁.blockLen ^ 2 + b₂.blockLen ^ 2 + 2 ≤
        (b₁.blockLen + b₂.blockLen - blockOverlapLen b₁ b₂) ^ 2 +
          blockOverlapLen b₁ b₂ ^ 2 := by
    have hProd : 1 ≤ (b₁.blockLen - blockOverlapLen b₁ b₂) *
        (b₂.blockLen - blockOverlapLen b₁ b₂) := Nat.mul_pos (by omega) (by omega)
    have hIdZ : ((b₁.blockLen + b₂.blockLen - blockOverlapLen b₁ b₂) ^ 2 +
            blockOverlapLen b₁ b₂ ^ 2 : ℕ) =
          b₁.blockLen ^ 2 + b₂.blockLen ^ 2 +
            2 * ((b₁.blockLen - blockOverlapLen b₁ b₂) *
              (b₂.blockLen - blockOverlapLen b₁ b₂)) := by
      zify [show blockOverlapLen b₁ b₂ ≤ b₁.blockLen + b₂.blockLen by omega,
        show blockOverlapLen b₁ b₂ ≤ b₁.blockLen by omega,
        show blockOverlapLen b₁ b₂ ≤ b₂.blockLen by omega]
      ring
    rw [hIdZ]
    omega
  unfold linkedReplacement
  split_ifs with hr
  · refine ⟨?_, fun b hb ↦ (Multiset.mem_singleton.mp hb) ▸ hMergedAdm, ?_⟩
    · simp only [multisetTotalDeg, Multiset.map_singleton, Multiset.sum_singleton, blockDegree,
        mergedBlock, hr, Nat.sub_zero]
      rw [Nat.mul_add, hDegEq]
    · simp only [quadraticBlockPotential, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton, mergedBlock]
      rw [hr] at hSqGain ⊢
      simpa using hSqGain
  · have hInterAdm : AdmissibleBlock (interBlock b₁ b₂) := by
      refine ⟨hb₁.1, ?_, hb₁.2.2.1, hb₁.2.2.2⟩
      dsimp only [interBlock]
      omega
    refine ⟨?_, fun b hb ↦ ?_, ?_⟩
    · simp only [multisetTotalDeg, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton, blockDegree, mergedBlock, interBlock]
      have hAddSub : b₁.blockLen + b₂.blockLen - blockOverlapLen b₁ b₂ + blockOverlapLen b₁ b₂ =
            b₁.blockLen + b₂.blockLen := by omega
      rw [← Nat.mul_add, hAddSub, Nat.mul_add, hDegEq]
    · rcases Multiset.mem_cons.mp hb with rfl | hbSing
      · exact hMergedAdm
      · exact (Multiset.mem_singleton.mp hbSing) ▸ hInterAdm
    · simp only [quadraticBlockPotential, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton, mergedBlock, interBlock]
      exact hSqGain

/-- Elementary Zelevinsky linked merge step $M \to M'$ replacing $b_1 \prec b_2$ in $M$. -/
def ZelevinskyMergeStep (M M' : Multiset SegmentBlock) : Prop :=
  ∃ b₁ b₂ R, BlockPrecedes b₁ b₂ ∧ M = b₁ ::ₘ b₂ ::ₘ R ∧ M' = linkedReplacement b₁ b₂ + R

/-- Any unordered linked pair $\{x, y\}$ inside $x ::ₘ y ::ₘ R$ induces a `ZelevinskyMergeStep`. -/
theorem zelevinskyMergeStep_of_blocksLinked {x y : SegmentBlock} {R : Multiset SegmentBlock}
    (hLink : BlocksLinked x y) : ∃ M', ZelevinskyMergeStep (x ::ₘ y ::ₘ R) M' := by
  rcases hLink with hxy | hyx
  · exact ⟨linkedReplacement x y + R, x, y, R, hxy, rfl, rfl⟩
  · exact ⟨linkedReplacement y x + R, y, x, R, hyx, Multiset.cons_swap x y R, rfl⟩

/-- Every elementary Zelevinsky linked merge preserves `AdmissibleMultisetOfDeg n` and increases
`quadraticBlockPotential` by at least $2$. -/
theorem zelevinskyMergeStep_preserves_and_increases {n : ℕ} {M M' : Multiset SegmentBlock}
    (hStep : ZelevinskyMergeStep M M') (hM : AdmissibleMultisetOfDeg n M) :
    AdmissibleMultisetOfDeg n M' ∧
      quadraticBlockPotential M + 2 ≤ quadraticBlockPotential M' := by
  rcases hStep with ⟨b₁, b₂, R, hPrec, rfl, rfl⟩
  rcases hM with ⟨hn, hDeg, hAdm⟩
  rcases linkedReplacement_invariants hPrec (hAdm b₁ (Multiset.mem_cons_self b₁ _)) with
    ⟨hRepDeg, hRepAdm, hRepPot⟩
  refine ⟨⟨hn, ?_, fun b hb ↦ ?_⟩, ?_⟩
  · rw [multisetTotalDeg_add, hRepDeg]
    simpa [multisetTotalDeg, add_assoc] using hDeg
  · rcases Multiset.mem_add.mp hb with hbL | hbR
    · exact hRepAdm b hbL
    · exact hAdm b (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hbR))
  · rw [quadraticBlockPotential_add]
    simp only [quadraticBlockPotential, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton] at hRepPot ⊢
    omega

/-- Strict Zelevinsky dominance partial order $<_Z$ on admissible degree-$n$ multisets. -/
def ZelevinskyStrictOrder (n : ℕ)
    (x y : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}) : Prop :=
  Relation.TransGen
    (fun a b : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} ↦
      ZelevinskyMergeStep a.1 b.1) x y

/-- Strict Zelevinsky dominance strictly increases `quadraticBlockPotential`, hence is irreflexive
and asymmetric. -/
theorem zelevinskyStrictOrder_properties {n : ℕ}
    {x y : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}} :
    (ZelevinskyStrictOrder n x y → quadraticBlockPotential x.1 < quadraticBlockPotential y.1) ∧
      ¬ ZelevinskyStrictOrder n x x ∧
      (ZelevinskyStrictOrder n x y → ¬ ZelevinskyStrictOrder n y x) := by
  have hMono : ∀ {u v : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}},
      ZelevinskyStrictOrder n u v → quadraticBlockPotential u.1 < quadraticBlockPotential v.1 := by
    intro u v huv
    induction huv with
    | single hStep =>
      have hInc := (zelevinskyMergeStep_preserves_and_increases hStep u.2).2
      omega
    | tail _ hStep ih =>
      rename_i z w _
      have hInc := (zelevinskyMergeStep_preserves_and_increases hStep z.2).2
      omega
  exact ⟨hMono, fun hxx ↦ Nat.lt_irrefl _ (hMono hxx),
    fun hxy hyx ↦ Nat.lt_asymm (hMono hxy) (hMono hyx)⟩

/-- Well-foundedness of upward Zelevinsky dominance on degree-$n$ admissible multisets. -/
theorem zelevinskyStrictOrder_wellFounded_gt (n : ℕ) : WellFounded
      (fun y x : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} ↦
        ZelevinskyStrictOrder n x y) := by
  refine Subrelation.wf ?_ (measure
    (fun x : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} ↦
      n ^ 2 - quadraticBlockPotential x.1)).wf
  intro y x hxy
  have hlt := (zelevinskyStrictOrder_properties (x := x) (y := y)).1 hxy
  have hBound := (quadraticBlockPotential_bounds y.2).2
  change n ^ 2 - quadraticBlockPotential y.1 < n ^ 2 - quadraticBlockPotential x.1
  omega
private lemma chain_potential_step_bound {n : ℕ} :
    ∀ {chain : List {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}}
      {headElem : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}},
      (headElem :: chain).IsChain (fun a b ↦ ZelevinskyMergeStep a.1 b.1) →
        quadraticBlockPotential headElem.1 + 2 * chain.length ≤ n ^ 2
  | [], headElem, _ => by simpa using (quadraticBlockPotential_bounds headElem.2).2
  | _ :: _, headElem, hChain => by
    rw [List.isChain_cons_cons] at hChain
    have hInc := (zelevinskyMergeStep_preserves_and_increases hChain.1 headElem.2).2
    have hIH := chain_potential_step_bound hChain.2
    simp only [List.length_cons]
    omega

/-- Explicit $n^2$ upper bound on the length of any non-empty chain of elementary Zelevinsky linked
merges on degree-$n$ admissible multisets. -/
theorem zelevinskyMergeChain_length_le_sq {n : ℕ}
    {chain : List {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}}
    (hNe : chain ≠ [])
    (hChain : chain.IsChain (fun a b ↦ ZelevinskyMergeStep a.1 b.1)) :
    chain.length ≤ n ^ 2 := by
  cases chain with
  | nil => contradiction
  | cons headElem tailChain =>
    have hStepBound := chain_potential_step_bound hChain
    have hPos := (quadraticBlockPotential_bounds headElem.2).1
    have hFour : 4 ≤ n ^ 2 := by
      have hn : 2 ≤ n := headElem.2.1
      nlinarith
    simp only [List.length_cons]
    omega

/-- Central character shift exponent $\sum_{j=0}^{k-1} d (a + j) \in \mathbb{Z}$ of a block. -/
def blockCentralExp (b : SegmentBlock) : ℤ :=
  ∑ j ∈ Finset.range b.blockLen, (b.cuspDeg : ℤ) * (b.startShift + (j : ℤ))
private lemma sum_range_two_mul_int (k : ℕ) (a : ℤ) :
    2 * (∑ j ∈ Finset.range k, (a + (j : ℤ))) = (k : ℤ) * (2 * a + (k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Twice `blockCentralExp b` equals `(blockDegree b : ℤ) * doubleCenter b`. -/
theorem two_mul_blockCentralExp (b : SegmentBlock) :
    2 * blockCentralExp b = (blockDegree b : ℤ) * doubleCenter b := by
  unfold blockCentralExp blockDegree
  calc
    2 * ∑ j ∈ Finset.range b.blockLen, (b.cuspDeg : ℤ) * (b.startShift + (j : ℤ)) =
        (b.cuspDeg : ℤ) * (2 * ∑ j ∈ Finset.range b.blockLen, (b.startShift + (j : ℤ))) := by
      rw [← Finset.mul_sum]
      ring
    _ = (b.cuspDeg : ℤ) * ((b.blockLen : ℤ) * (2 * b.startShift + (b.blockLen : ℤ) - 1)) := by
      rw [sum_range_two_mul_int]
    _ = ((b.cuspDeg * b.blockLen : ℕ) : ℤ) * doubleCenter b := by
      rw [doubleCenter_eq]
      push_cast
      ring

/-- Contragredient duality negates `blockCentralExp`. -/
@[scoped simp] theorem blockCentralExp_dualBlock (b : SegmentBlock) :
    blockCentralExp (dualBlock b) = -blockCentralExp b := by
  have h₁ := two_mul_blockCentralExp (dualBlock b)
  rw [blockDegree_dualBlock, doubleCenter_dualBlock] at h₁
  linarith [two_mul_blockCentralExp b]

/-- Local Artin-Steinberg conductor exponent of $Q(\Delta)$: $k - 1$ for unramified
$\mathrm{GL}_1$ blocks, and $k f(\rho)$ when $L(s, \rho) = 1$. -/
def blockSteinbergConductor (b : SegmentBlock) : ℕ :=
  if b.cuspDeg = 1 ∧ b.ramificationCond = 0 then b.blockLen - 1 else b.blockLen * b.ramificationCond

/-- Total central character shift exponent across an unordered segment multiset $M$. -/
def langlandsCentralExp (M : Multiset SegmentBlock) : ℤ := (M.map blockCentralExp).sum 
/-- Additivity of `langlandsCentralExp` across multiset sum. -/
@[scoped simp] theorem langlandsCentralExp_add (M₁ M₂ : Multiset SegmentBlock) :
    langlandsCentralExp (M₁ + M₂) = langlandsCentralExp M₁ + langlandsCentralExp M₂ := by
  simp [langlandsCentralExp]

/-- Multiset contragredient negates `langlandsCentralExp`. -/
@[scoped simp] theorem langlandsCentralExp_dualMultiset (M : Multiset SegmentBlock) :
    langlandsCentralExp (dualMultiset M) = -langlandsCentralExp M := by
  induction M using Multiset.induction_on with
  | empty => simp [dualMultiset, langlandsCentralExp]
  | cons b t ih =>
    simp only [dualMultiset, Multiset.map_cons, langlandsCentralExp, Multiset.sum_cons,
      blockCentralExp_dualBlock] at ih ⊢
    omega

/-- Total local Artin-Steinberg conductor exponent across an unordered segment multiset $M$. -/
def langlandsConductorExp (M : Multiset SegmentBlock) : ℕ := (M.map blockSteinbergConductor).sum 
/-- Strict additivity of `langlandsConductorExp` across multiset sum. -/
@[scoped simp] theorem langlandsConductorExp_add (M₁ M₂ : Multiset SegmentBlock) :
    langlandsConductorExp (M₁ + M₂) = langlandsConductorExp M₁ + langlandsConductorExp M₂ := by
  simp [langlandsConductorExp]

/-- Multiset contragredient preserves `langlandsConductorExp`. -/
@[scoped simp] theorem langlandsConductorExp_dualMultiset (M : Multiset SegmentBlock) :
    langlandsConductorExp (dualMultiset M) = langlandsConductorExp M := by
  unfold langlandsConductorExp dualMultiset
  rw [Multiset.map_map]
  rfl

/-- Pure-data canonical parameter of an irreducible smooth Langlands quotient representation
$L(\Delta_1, \dots, \Delta_t)$ on $\mathrm{GL}_n(F_v)$. -/
structure IrrLanglandsParameter where
  /-- Ambient general linear rank $n$ of $\mathrm{GL}_n(F_v)$. -/
  ambientRank : ℕ
  /-- Canonical ordered precedent-free list of supercuspidal segment blocks. -/
  orderedSegments : List SegmentBlock
  /-- Total central character shift exponent of $L(\Delta_1, \dots, \Delta_t)$. -/
  centralShiftSum : ℤ
  /-- Total local Artin-Steinberg conductor of $L(\Delta_1, \dots, \Delta_t)$. -/
  totalConductor : ℕ

/-- Componentwise extensionality for `IrrLanglandsParameter`. -/
@[scoped ext] theorem IrrLanglandsParameter.ext {π₁ π₂ : IrrLanglandsParameter}
    (hRank : π₁.ambientRank = π₂.ambientRank) (hSegs : π₁.orderedSegments = π₂.orderedSegments)
    (hCent : π₁.centralShiftSum = π₂.centralShiftSum)
    (hCond : π₁.totalConductor = π₂.totalConductor) : π₁ = π₂ := by
  rcases π₁ with ⟨_, _, _, _⟩
  rcases π₂ with ⟨_, _, _, _⟩
  subst hRank hSegs hCent hCond
  rfl

/-- Decidable equality on `IrrLanglandsParameter`. -/
scoped instance instDecidableEqIrrLanglandsParameter : DecidableEq IrrLanglandsParameter :=
  fun π₁ π₂ ↦
    if h : π₁.ambientRank = π₂.ambientRank ∧ π₁.orderedSegments = π₂.orderedSegments ∧
        π₁.centralShiftSum = π₂.centralShiftSum ∧ π₁.totalConductor = π₂.totalConductor then
      isTrue (IrrLanglandsParameter.ext h.1 h.2.1 h.2.2.1 h.2.2.2)
    else isFalse (fun hEq ↦ h (hEq ▸ ⟨rfl, rfl, rfl, rfl⟩))

/-- Canonical sorting and additive central/conductor invariant coherence on an
`IrrLanglandsParameter`. -/
def HasConsistentIrrInvariants (π : IrrLanglandsParameter) : Prop :=
  π.orderedSegments.Pairwise blockCanonLe ∧
    π.centralShiftSum = (π.orderedSegments.map blockCentralExp).sum ∧
    π.totalConductor = (π.orderedSegments.map blockSteinbergConductor).sum
/-- Canonical irreducible Langlands quotient parameter predicate on $\mathrm{GL}_n(F_v)$. -/
def AdmissibleIrrGL (n : ℕ) (π : IrrLanglandsParameter) : Prop :=
  2 ≤ n ∧ π.ambientRank = n ∧ (π.orderedSegments.map blockDegree).sum = n ∧
    (∀ b ∈ π.orderedSegments, AdmissibleBlock b) ∧ HasConsistentIrrInvariants π
/-- Projection from `AdmissibleIrrGL` onto `HasConsistentIrrInvariants`. -/
theorem admissibleIrrGL_consistentInvariants {n : ℕ} {π : IrrLanglandsParameter}
    (h : AdmissibleIrrGL n π) : HasConsistentIrrInvariants π := h.2.2.2.2

/-- Every admissible `IrrLanglandsParameter` has a precedent-free segment list. -/
theorem admissibleIrrGL_precedentFree {n : ℕ} {π : IrrLanglandsParameter}
    (hπ : AdmissibleIrrGL n π) : IsPrecedentFreeList π.orderedSegments :=
  hπ.2.2.2.2.1.imp (fun h ↦ (not_blockPrecedes_of_blockCanonLe h).2)

/-- Canonical Langlands quotient constructor $M \mapsto L(M)$ from an unordered multiset. -/
def langlandsQuotientOfMultiset (M : Multiset SegmentBlock) : IrrLanglandsParameter :=
  { ambientRank := multisetTotalDeg M, orderedSegments := langlandsOrderedList M,
    centralShiftSum := langlandsCentralExp M, totalConductor := langlandsConductorExp M }
private lemma langlandsQuotientOfMultiset_admissible {n : ℕ} {M : Multiset SegmentBlock}
    (hM : AdmissibleMultisetOfDeg n M) : AdmissibleIrrGL n (langlandsQuotientOfMultiset M) := by
  rcases hM with ⟨hn, hDeg, hAdm⟩
  refine ⟨hn, hDeg, ?_, ?_, langlandsOrderedList_pairwise_canonLe M, ?_, ?_⟩
  · dsimp only [langlandsQuotientOfMultiset]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, coe_langlandsOrderedList]
    exact hDeg
  · intro b hb
    have hbM : b ∈ (langlandsOrderedList M : Multiset SegmentBlock) := hb
    rw [coe_langlandsOrderedList] at hbM
    exact hAdm b hbM
  · dsimp only [langlandsQuotientOfMultiset, langlandsCentralExp]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, coe_langlandsOrderedList]
  · dsimp only [langlandsQuotientOfMultiset, langlandsConductorExp]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, coe_langlandsOrderedList] 
/-- Bernstein-Zelevinsky-Rodier Langlands classification bijection (`Equiv`) between unordered
admissible segment multisets of degree $n \ge 2$ and canonical irreducible Langlands parameters. -/
def langlandsMultisetEquiv (n : ℕ) : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} ≃
      {π : IrrLanglandsParameter // AdmissibleIrrGL n π} where
  toFun M := ⟨langlandsQuotientOfMultiset M.1, langlandsQuotientOfMultiset_admissible M.2⟩
  invFun π :=
    ⟨(π.1.orderedSegments : Multiset SegmentBlock), by
      rcases π.2 with ⟨hn, _, hDeg, hAdm, _, _, _⟩
      refine ⟨hn, ?_, fun b hb ↦ hAdm b hb⟩
      unfold multisetTotalDeg
      rw [Multiset.map_coe, Multiset.sum_coe]
      exact hDeg⟩
  left_inv M := Subtype.ext (coe_langlandsOrderedList M.1)
  right_inv π := by
    apply Subtype.ext
    rcases π with ⟨π, _, hRank, hDeg, _, hSort, hCent, hCond⟩
    apply IrrLanglandsParameter.ext
    · dsimp only [langlandsQuotientOfMultiset, multisetTotalDeg]
      rw [Multiset.map_coe, Multiset.sum_coe, hDeg, hRank]
    · exact (eq_langlandsOrderedList_iff.mp ⟨hSort, rfl⟩).symm
    · dsimp only [langlandsQuotientOfMultiset, langlandsCentralExp]
      rw [Multiset.map_coe, Multiset.sum_coe, hCent]
    · dsimp only [langlandsQuotientOfMultiset, langlandsConductorExp]
      rw [Multiset.map_coe, Multiset.sum_coe, hCond] 
/-- Forward evaluation of `langlandsMultisetEquiv` yields `langlandsQuotientOfMultiset`. -/
@[scoped simp] theorem langlandsMultisetEquiv_apply_coe (n : ℕ)
    (M : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}) :
    (langlandsMultisetEquiv n M).1 = langlandsQuotientOfMultiset M.1 := by rfl

/-- Inverse evaluation of `langlandsMultisetEquiv` recovers the underlying multiset of segments. -/
@[scoped simp] theorem langlandsMultisetEquiv_symm_apply_coe (n : ℕ)
    (π : {π : IrrLanglandsParameter // AdmissibleIrrGL n π}) :
    ((langlandsMultisetEquiv n).symm π).1 = (π.1.orderedSegments : Multiset SegmentBlock) := by rfl

/-- Temperedness predicate on segment multisets: every segment block has zero doubled center. -/
def IsTemperedMultiset (M : Multiset SegmentBlock) : Prop := ∀ b ∈ M, doubleCenter b = 0 
/-- Temperedness predicate on `IrrLanglandsParameter`: every ordered segment block is centered. -/
def IsTemperedIrrGL (π : IrrLanglandsParameter) : Prop :=
  ∀ b ∈ π.orderedSegments, doubleCenter b = 0
private lemma langlandsCentralExp_eq_zero_of_tempered {M : Multiset SegmentBlock}
    (hTemp : IsTemperedMultiset M) : langlandsCentralExp M = 0 := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons b t ih =>
    have hbCent : blockCentralExp b = 0 := by
      have hTwo := two_mul_blockCentralExp b
      rw [hTemp b (Multiset.mem_cons_self b t), mul_zero] at hTwo
      omega
    simp only [langlandsCentralExp, Multiset.map_cons, Multiset.sum_cons, hbCent, zero_add]
    exact ih (fun x hx ↦ hTemp x (Multiset.mem_cons_of_mem hx))

/-- `langlandsMultisetEquiv` identifies tempered multisets with tempered Langlands parameters, and
every tempered multiset has vanishing total central shift exponent. -/
theorem langlandsMultisetEquiv_tempered_iff {n : ℕ}
    (M : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}) :
    (IsTemperedIrrGL (langlandsMultisetEquiv n M).1 ↔ IsTemperedMultiset M.1) ∧
      (IsTemperedMultiset M.1 → langlandsCentralExp M.1 = 0) := by
  refine ⟨⟨fun hTemp b hb ↦ ?_, fun hTemp b hbList ↦ ?_⟩, langlandsCentralExp_eq_zero_of_tempered⟩
  · have hbList : b ∈ langlandsOrderedList M.1 := by
      rw [← Multiset.mem_coe, coe_langlandsOrderedList]
      exact hb
    exact hTemp b hbList
  · have hb : b ∈ M.1 := by
      rw [← coe_langlandsOrderedList M.1]
      exact hbList
    exact hTemp b hb

/-- Predicate recognizing single generalized Steinberg parameters. -/
def IsSingleSteinbergIrrGL (π : IrrLanglandsParameter) : Prop := π.orderedSegments.length = 1 
/-- `L(M)` is a single generalized Steinberg parameter if and only if $M$ has cardinality $1$. -/
theorem langlandsMultisetEquiv_singleSteinberg_iff {n : ℕ}
    (M : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}) :
    IsSingleSteinbergIrrGL (langlandsMultisetEquiv n M).1 ↔ M.1.card = 1 := by
  simp [IsSingleSteinbergIrrGL, langlandsQuotientOfMultiset, langlandsOrderedList]

/-- Contragredient involution $L(M)^\vee = L(M^\vee)$ on `IrrLanglandsParameter`. -/
def dualIrrGL (π : IrrLanglandsParameter) : IrrLanglandsParameter :=
  langlandsQuotientOfMultiset (dualMultiset (π.orderedSegments : Multiset SegmentBlock))

/-- Contragredient `dualIrrGL` is involutive on admissible Langlands parameters and intertwines
`langlandsMultisetEquiv` with `dualMultiset`. -/
theorem dualIrrGL_involutive_and_intertwines {n : ℕ}
    (M : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}) :
    dualIrrGL (langlandsMultisetEquiv n M).1 =
        (langlandsMultisetEquiv n
          ⟨dualMultiset M.1, (admissibleMultisetOfDeg_dualMultiset_iff n M.1).mpr M.2⟩).1 ∧
      dualIrrGL (dualIrrGL (langlandsMultisetEquiv n M).1) =
        (langlandsMultisetEquiv n M).1 := by
  have hInter : dualIrrGL (langlandsQuotientOfMultiset M.1) =
        langlandsQuotientOfMultiset (dualMultiset M.1) := by
    unfold dualIrrGL langlandsQuotientOfMultiset
    dsimp only
    rw [coe_langlandsOrderedList]
  refine ⟨hInter, ?_⟩
  change dualIrrGL (dualIrrGL (langlandsQuotientOfMultiset M.1)) = langlandsQuotientOfMultiset M.1
  rw [hInter]
  unfold dualIrrGL
  dsimp only [langlandsQuotientOfMultiset]
  rw [coe_langlandsOrderedList, dualMultiset_dualMultiset] 
/-- Strict upper-triangularity under `quadraticBlockPotential` on the Grothendieck group. -/
def IsStrictPotentialUpper (n : ℕ)
    (upper : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →
      ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ)) : Prop :=
  ∀ M M', M' ∈ (upper M).support → quadraticBlockPotential M.1 < quadraticBlockPotential M'.1

/-- Elementary off-diagonal transition family supported at `x₀` with target `y₀`. -/
noncomputable def elementaryMergeUpper {n : ℕ}
    (x₀ y₀ : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}) :
    {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →
      ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ) := fun M ↦
  if M = x₀ then Finsupp.single y₀ 1 else 0

/-- Every Zelevinsky dominance step `x₀ <_Z y₀` induces a strictly potential-increasing
elementary off-diagonal transition family `elementaryMergeUpper x₀ y₀`. -/
theorem isStrictPotentialUpper_elementaryMergeUpper {n : ℕ}
    {x₀ y₀ : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}}
    (hOrd : ZelevinskyStrictOrder n x₀ y₀) :
    IsStrictPotentialUpper n (elementaryMergeUpper x₀ y₀) := fun M M' hMem ↦ by
  dsimp only [elementaryMergeUpper] at hMem
  split_ifs at hMem with hEq
  · subst hEq
    have hMy : M' = y₀ := Finset.mem_singleton.mp (Finsupp.support_single_subset hMem)
    subst hMy
    exact zelevinskyStrictOrder_properties.1 hOrd
  · simp at hMem

/-- Strictly upper-triangular $\mathbb{Z}$-linear off-diagonal operator $U$ on the Grothendieck
group of admissible degree-$n$ multisets. -/
noncomputable def strictUpperLinMap (n : ℕ)
    (upper : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →
      ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ)) :
    ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ) →ₗ[ℤ]
      ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ) :=
  Finsupp.lsum ℤ (fun M ↦ LinearMap.smulRight (LinearMap.id (R := ℤ) (M := ℤ)) (upper M))
private lemma support_strictUpperLinMap_pow {n : ℕ}
    {upper : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →
      ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ)}
    (hUpper : IsStrictPotentialUpper n upper) :
    ∀ (k : ℕ) (v : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ)
      (M' : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}),
      M' ∈ ((strictUpperLinMap n upper ^ k) v).support →
        ∃ M₀ ∈ v.support, quadraticBlockPotential M₀.1 + k ≤ quadraticBlockPotential M'.1
  | 0, v, M', hMem => ⟨M', hMem, by omega⟩
  | k + 1, v, M', hMem => by
    rw [pow_succ', mul_apply_eq_comp] at hMem
    set w := (strictUpperLinMap n upper ^ k) v
    have hUnfold : strictUpperLinMap n upper w = w.sum (fun M₁ c ↦ c • upper M₁) := rfl
    rw [hUnfold] at hMem
    rcases Finset.mem_biUnion.mp (Finsupp.support_sum hMem) with ⟨M₁, hM₁w, hM'c⟩
    have hStep := hUpper M₁ M' (Finsupp.support_smul hM'c)
    rcases support_strictUpperLinMap_pow hUpper k v M₁ hM₁w with ⟨M₀, hM₀v, hIH⟩
    exact ⟨M₀, hM₀v, by omega⟩

/-- Bounded nilpotency: every strictly potential-increasing operator $U$ satisfies
$U^{n^2 + 1} = 0$. -/
theorem strictUpperLinMap_pow_eq_zero {n : ℕ}
    {upper : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →
      ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ)}
    (hUpper : IsStrictPotentialUpper n upper) :
    strictUpperLinMap n upper ^ (n ^ 2 + 1) = 0 := by
  ext M₀ M'
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    Finsupp.coe_zero, Pi.zero_apply]
  by_contra hNe
  rcases support_strictUpperLinMap_pow hUpper (n ^ 2 + 1) (Finsupp.single M₀ 1) M'
      (Finsupp.mem_support_iff.mpr hNe) with ⟨_, _, hLow⟩
  have hHigh := (quadraticBlockPotential_bounds M'.2).2
  omega

/-- Upper-unitriangular standard-module basis expansion operator $T = 1 + U$. -/
noncomputable def standardModuleExpansion (n : ℕ)
    (upper : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →
      ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ)) :
    ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ) →ₗ[ℤ]
      ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ) :=
  1 + strictUpperLinMap n upper

/-- Explicit finite Möbius-Neumann inverse operator $\sum_{k=0}^{n^2} (-1)^k U^k$. -/
noncomputable def langlandsMobiusInverse (n : ℕ)
    (upper : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →
      ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ)) :
    ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ) →ₗ[ℤ]
      ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ) :=
  ∑ k ∈ Finset.range (n ^ 2 + 1), ((-1 : ℤ) ^ k) • (strictUpperLinMap n upper ^ k)
private lemma telescoping_unitriangular_comp {ι : Type} (U : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ)) :
    ∀ m : ℕ,
      (1 + U) * (∑ k ∈ Finset.range m, ((-1 : ℤ) ^ k) • (U ^ k)) = 1 - ((-1 : ℤ) ^ m) • (U ^ m) ∧
      (∑ k ∈ Finset.range m, ((-1 : ℤ) ^ k) • (U ^ k)) * (1 + U) = 1 - ((-1 : ℤ) ^ m) • (U ^ m)
  | 0 => by simp
  | m + 1 => by
    rcases telescoping_unitriangular_comp U m with ⟨ihL, ihR⟩
    constructor
    · rw [Finset.sum_range_succ, mul_add, ihL]
      ext i j
      simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
        LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self,
        LinearMap.smul_apply, map_smul, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ', pow_succ (-1 : ℤ)]
      ring
    · rw [Finset.sum_range_succ, add_mul, ihR]
      ext i j
      simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
        LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self,
        LinearMap.smul_apply, map_add, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
      ring

/-- Unitriangular Grothendieck transition isomorphism (`LinearEquiv ℤ`) between the irreducible
Langlands quotient basis and the standard module basis. -/
noncomputable def standardModuleBasisEquiv (n : ℕ)
    (upper : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →
      ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ))
    (hUpper : IsStrictPotentialUpper n upper) :
    ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ) ≃ₗ[ℤ]
      ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ) :=
  LinearEquiv.ofLinearMap (standardModuleExpansion n upper) (langlandsMobiusInverse n upper)
    (by
      change (standardModuleExpansion n upper) * (langlandsMobiusInverse n upper) = 1
      unfold standardModuleExpansion langlandsMobiusInverse
      rw [(telescoping_unitriangular_comp (strictUpperLinMap n upper) (n ^ 2 + 1)).1,
        strictUpperLinMap_pow_eq_zero hUpper, smul_zero, sub_zero])
    (by
      change (langlandsMobiusInverse n upper) * (standardModuleExpansion n upper) = 1
      unfold standardModuleExpansion langlandsMobiusInverse
      rw [(telescoping_unitriangular_comp (strictUpperLinMap n upper) (n ^ 2 + 1)).2,
        strictUpperLinMap_pow_eq_zero hUpper, smul_zero, sub_zero])

/-- Inverse action of `standardModuleBasisEquiv` agrees with `langlandsMobiusInverse`. -/
theorem standardModuleBasisEquiv_symm_apply {n : ℕ}
    {upper : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →
      ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ)}
    (hUpper : IsStrictPotentialUpper n upper)
    (v : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ) :
    (standardModuleBasisEquiv n upper hUpper).symm v = langlandsMobiusInverse n upper v := by
  rfl

/-- Recursive Möbius inversion identity in the Grothendieck group expressing $[L(M)]$ in terms of
standard modules $[\pi(M')]$. -/
theorem langlandsMobiusInverse_recursive_single {n : ℕ}
    {upper : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →
      ({M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M} →₀ ℤ)}
    (hUpper : IsStrictPotentialUpper n upper)
    (M : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}) :
    standardModuleExpansion n upper (langlandsMobiusInverse n upper (Finsupp.single M 1)) =
        Finsupp.single M 1 ∧
      langlandsMobiusInverse n upper (Finsupp.single M 1) =
        Finsupp.single M 1 -
          (upper M).sum (fun M' c ↦ c • langlandsMobiusInverse n upper (Finsupp.single M' 1)) := by
  have hRight := (standardModuleBasisEquiv n upper hUpper).apply_symm_apply (Finsupp.single M 1)
  have hLeft := (standardModuleBasisEquiv n upper hUpper).symm_apply_apply (Finsupp.single M 1)
  change standardModuleExpansion n upper (langlandsMobiusInverse n upper (Finsupp.single M 1)) =
    Finsupp.single M 1 at hRight
  change langlandsMobiusInverse n upper (standardModuleExpansion n upper (Finsupp.single M 1)) =
    Finsupp.single M 1 at hLeft
  have hExpand :
      standardModuleExpansion n upper (Finsupp.single M 1) = Finsupp.single M 1 + upper M := by
    simp [standardModuleExpansion, strictUpperLinMap]
  rw [hExpand, map_add] at hLeft
  have hSumMap : langlandsMobiusInverse n upper (upper M) =
        (upper M).sum (fun M' c ↦ c • langlandsMobiusInverse n upper (Finsupp.single M' 1)) := by
    conv_lhs => rw [← Finsupp.sum_single (upper M)]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr (fun M' _ ↦ ?_)
    rw [show Finsupp.single M' ((upper M) M') = ((upper M) M') • Finsupp.single M' 1 by simp,
      map_smul]
  rw [hSumMap] at hLeft
  exact ⟨hRight, eq_sub_of_add_eq hLeft⟩

/-! ### 4. Multiplicative local $L$-factors and Godement-Jacquet $\gamma$-factor cancellation -/

/-- Surviving top Frobenius-Satake eigenvalue $\alpha q_v^{-(a + k - 1)} \in \mathbb{C}$ of
$Q(\Delta)$ under $|\varpi_v|_v = q_v^{-1}$. -/
noncomputable def blockTopEigenvalue (q : ℂ) (b : SegmentBlock) : ℂ :=
  (b.frobParam : ℂ) * q ^ (-stopShift b)

/-- Inverse local Euler polynomial $L(s, Q(\Delta))^{-1} \in \mathbb{C}[X]$ in $X = q_v^{-s}$. -/
noncomputable def eulerInvPolyBlock (q : ℂ) (b : SegmentBlock) : Polynomial ℂ :=
  if b.cuspDeg = 1 ∧ b.ramificationCond = 0 then
    1 - Polynomial.C (blockTopEigenvalue q b) * Polynomial.X
  else 1

/-- Degree indicator of `eulerInvPolyBlock`: $1$ on unramified $\mathrm{GL}_1$ blocks and $0$
otherwise. -/
def blockEulerDeg (b : SegmentBlock) : ℕ := if b.cuspDeg = 1 ∧ b.ramificationCond = 0 then 1 else 0
private lemma coeff_zero_eulerInvPolyBlock (q : ℂ) (b : SegmentBlock) :
    (eulerInvPolyBlock q b).coeff 0 = 1 := by
  unfold eulerInvPolyBlock
  split_ifs
  all_goals simp

/-- Exact polynomial degree of `eulerInvPolyBlock q b` whenever $q \ne 0$ and `b.frobParam ≠ 0`. -/
theorem degree_eulerInvPolyBlock {q : ℂ} {b : SegmentBlock} (hq : q ≠ 0) (hf : b.frobParam ≠ 0) :
    (eulerInvPolyBlock q b).degree = (blockEulerDeg b : WithBot ℕ) := by
  unfold eulerInvPolyBlock blockEulerDeg
  split_ifs
  · have hNegNe : -blockTopEigenvalue q b ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (Rat.cast_ne_zero.mpr hf) (zpow_ne_zero _ hq))
    have hDegNeg : (Polynomial.C (-blockTopEigenvalue q b) * Polynomial.X).degree = 1 :=
      Polynomial.degree_C_mul_X hNegNe
    rw [sub_eq_add_neg, add_comm, ← neg_mul, ← Polynomial.C_neg,
      Polynomial.degree_add_eq_left_of_degree_lt]
    · exact hDegNeg
    · rw [Polynomial.degree_one, hDegNeg]
      decide
  · exact Polynomial.degree_one

/-- Constituent Godement-Jacquet rational $\gamma$-factor for the $j$-th shift in the unitarily
centered unramified $\mathrm{GL}_1$ Steinberg ladder ($q_h = q_v^{1/2}$, $X = q_v^{-s}$). -/
noncomputable def centeredLadderGammaFactor (k : ℕ) (α qh X : ℂ) (j : ℕ) : ℂ :=
  (1 - α * qh ^ ((k : ℤ) - 1 - 2 * (j : ℤ)) * X) /
    (1 - α⁻¹ * qh ^ (2 * (j : ℤ) - (k : ℤ) - 1) * X⁻¹)

/-- Surviving top Steinberg $L$-factor ratio $L(1 - s, Q(\Delta)^\vee) / L(s, Q(\Delta))$ for the
unitarily centered unramified $\mathrm{GL}_1$ segment of length $k \ge 1$. -/
noncomputable def centeredSteinbergTopLRatio (k : ℕ) (α qh X : ℂ) : ℂ :=
  (1 - α * qh ^ (-((k : ℤ) - 1)) * X) / (1 - α⁻¹ * qh ^ (-((k : ℤ) + 1)) * X⁻¹)
private lemma sum_centered_exponents (m : ℕ) :
    (∑ j ∈ Finset.range m, ((m : ℤ) - 2 * (j : ℤ))) = (m : ℤ) := by
  have hOdd : ∀ r : ℕ, (∑ j ∈ Finset.range r, (2 * (j : ℤ) + 1)) = (r : ℤ) ^ 2 := fun r ↦ by
    induction r with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hRewrite : (∑ j ∈ Finset.range m, ((m : ℤ) - 2 * (j : ℤ))) =
        (∑ j ∈ Finset.range m, ((m : ℤ) + 1 - (2 * (j : ℤ) + 1))) :=
    Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [hRewrite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, hOdd m]
  simp only [nsmul_eq_mul]
  ring
private lemma one_sub_div_one_sub_inv {u : ℂ} (hu : u ≠ 0) (hDen : 1 - u⁻¹ ≠ 0) :
    (1 - u) / (1 - u⁻¹) = -u := by
  rw [div_eq_iff hDen, mul_sub, mul_one, neg_mul, mul_inv_cancel₀ hu]
  ring

/-- Exact Godement-Jacquet rational $\gamma$-factor cancellation identity for an unramified
$\mathrm{GL}_1$ Steinberg segment ($k \ge 1$): dividing the ladder $\gamma$-product by
`centeredSteinbergTopLRatio` yields $(-\alpha)^{k-1} (q_h X)^{k-1}$. -/
theorem steinbergEpsilonCancellation {k : ℕ} (hk : 1 ≤ k) {α qh X : ℂ}
    (hα : α ≠ 0) (hqh : qh ≠ 0) (hX : X ≠ 0)
    (hDenom : ∀ j < k, 1 - α⁻¹ * qh ^ (2 * (j : ℤ) - (k : ℤ) - 1) * X⁻¹ ≠ 0)
    (hTopNum : 1 - α * qh ^ (-((k : ℤ) - 1)) * X ≠ 0) :
    (∏ j ∈ Finset.range k, centeredLadderGammaFactor k α qh X j) /
        centeredSteinbergTopLRatio k α qh X =
      (-α) ^ (k - 1) * (qh * X) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  simp only [Nat.add_sub_cancel]
  set D : ℕ → ℂ := fun j ↦ 1 - α * qh ^ ((m : ℤ) - 2 * (j : ℤ)) * X
  set N : ℕ → ℂ := fun j ↦ 1 - α⁻¹ * qh ^ (2 * (j : ℤ) - (m : ℤ) - 2) * X⁻¹
  have hGamEq : ∀ j, centeredLadderGammaFactor (m + 1) α qh X j = D j / N j := fun j ↦ by
    unfold centeredLadderGammaFactor D N
    have h₁ : ((m + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ) = (m : ℤ) - 2 * (j : ℤ) := by omega
    have h₂ : 2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ) - 1 = 2 * (j : ℤ) - (m : ℤ) - 2 := by omega
    rw [h₁, h₂]
  have hTopEq : centeredSteinbergTopLRatio (m + 1) α qh X = D m / N 0 := by
    unfold centeredSteinbergTopLRatio D N
    have h₁ : -(((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) - 2 * ((m : ℕ) : ℤ) := by omega
    have h₂ : -(((m + 1 : ℕ) : ℤ) + 1) = 2 * ((0 : ℕ) : ℤ) - (m : ℤ) - 2 := by omega
    rw [h₁, h₂]
  have hNne : ∀ j < m + 1, N j ≠ 0 := fun j hj ↦ by
    have h₂ : 2 * (j : ℤ) - (m : ℤ) - 2 = 2 * (j : ℤ) - ((m + 1 : ℕ) : ℤ) - 1 := by omega
    unfold N
    exact h₂ ▸ hDenom j hj
  have hDmNe : D m ≠ 0 := by
    have h₁ : (m : ℤ) - 2 * ((m : ℕ) : ℤ) = -(((m + 1 : ℕ) : ℤ) - 1) := by omega
    unfold D
    exact h₁ ▸ hTopNum
  rw [Finset.prod_congr rfl (fun j _ ↦ hGamEq j), Finset.prod_div_distrib, hTopEq,
    Finset.prod_range_succ D m, Finset.prod_range_succ' N m, div_div_div_comm,
    mul_div_cancel_right₀ _ hDmNe, mul_div_cancel_right₀ _ (hNne 0 (Nat.succ_pos m)),
    ← Finset.prod_div_distrib]
  have hPair :
      ∀ j ∈ Finset.range m, D j / N (j + 1) = (-α * X) * qh ^ ((m : ℤ) - 2 * (j : ℤ)) := by
    intro j hj
    set u := α * qh ^ ((m : ℤ) - 2 * (j : ℤ)) * X
    have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero hα (zpow_ne_zero _ hqh)) hX
    have hInvEq : N (j + 1) = 1 - u⁻¹ := by
      unfold N u
      rw [mul_inv, mul_inv, ← zpow_neg]
      have hExp : 2 * ((j + 1 : ℕ) : ℤ) - (m : ℤ) - 2 = -((m : ℤ) - 2 * (j : ℤ)) := by omega
      rw [hExp]
    have hDenU : 1 - u⁻¹ ≠ 0 := hInvEq ▸ hNne (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj))
    change (1 - u) / N (j + 1) = (-α * X) * qh ^ ((m : ℤ) - 2 * (j : ℤ))
    rw [hInvEq, one_sub_div_one_sub_inv hu hDenU]
    unfold u
    ring
  rw [Finset.prod_congr rfl hPair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hGen : ∀ (r : ℕ) (f : ℕ → ℤ),
      (∏ j ∈ Finset.range r, qh ^ f j) = qh ^ (∑ j ∈ Finset.range r, f j) := fun r f ↦ by
    induction r with
    | zero => simp
    | succ s ihs => rw [Finset.prod_range_succ, Finset.sum_range_succ, ihs, zpow_add₀ hqh]
  rw [hGen m _, sum_centered_exponents m, zpow_natCast]
  ring

/-- Unshifted ladder inverse-$L$ ratio for the $j$-th constituent $\chi \nu^j$ of
$[\chi, \chi \nu^{k-1}]$ in $X = q_v^{-s}$. -/
noncomputable def unshiftedLadderInvRatio (α q X : ℂ) (j : ℕ) : ℂ :=
  (1 - α⁻¹ * q⁻¹ * X⁻¹ * q ^ j) / (1 - α * X * q ^ (-(j : ℤ)))

/-- Surviving top Steinberg inverse-$L$ ratio for the unshifted segment $[\chi, \chi \nu^{k-1}]$. -/
noncomputable def unshiftedTopInvRatio (k : ℕ) (α q X : ℂ) : ℂ :=
  (1 - α⁻¹ * q⁻¹ * X⁻¹) / (1 - α * X * q ^ (-((k : ℤ) - 1)))

/-- Unshifted ladder cancellation identity on $[\chi, \chi \nu^{k-1}]$ ($k \ge 1$). -/
theorem steinbergUnshiftedLadderCancellation {k : ℕ} (hk : 1 ≤ k) {α q X : ℂ}
    (hα : α ≠ 0) (hq : q ≠ 0) (hX : X ≠ 0)
    (hDen : ∀ j < k, 1 - α * X * q ^ (-(j : ℤ)) ≠ 0)
    (hTopNum : 1 - α⁻¹ * q⁻¹ * X⁻¹ ≠ 0) :
    (∏ j ∈ Finset.range k, unshiftedLadderInvRatio α q X j) / unshiftedTopInvRatio k α q X =
      ∏ j ∈ Finset.range (k - 1), ((-α * X)⁻¹ * q ^ j) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  simp only [Nat.add_sub_cancel]
  set N : ℕ → ℂ := fun j ↦ 1 - α⁻¹ * q⁻¹ * X⁻¹ * q ^ j
  set D : ℕ → ℂ := fun j ↦ 1 - α * X * q ^ (-(j : ℤ))
  have hTop : unshiftedTopInvRatio (m + 1) α q X = N 0 / D m := by
    unfold unshiftedTopInvRatio N D
    simp
  have hN0 : N 0 ≠ 0 := by simpa [N] using hTopNum
  have hDm : D m ≠ 0 := hDen m (Nat.lt_succ_self m)
  change (∏ j ∈ Finset.range (m + 1), (N j / D j)) / unshiftedTopInvRatio (m + 1) α q X = _
  rw [Finset.prod_div_distrib, hTop, Finset.prod_range_succ' N m, Finset.prod_range_succ D m,
    div_div_div_comm, mul_div_cancel_right₀ _ hN0, mul_div_cancel_right₀ _ hDm,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun j hj ↦ ?_)
  rw [div_eq_iff (hDen j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))]
  unfold N
  rw [pow_succ']
  have hqCancel : α⁻¹ * q⁻¹ * X⁻¹ * (q * q ^ j) = α⁻¹ * X⁻¹ * q ^ j := by
    calc
      α⁻¹ * q⁻¹ * X⁻¹ * (q * q ^ j) = (q⁻¹ * q) * (α⁻¹ * X⁻¹ * q ^ j) := by ring
      _ = 1 * (α⁻¹ * X⁻¹ * q ^ j) := by rw [inv_mul_cancel₀ hq]
      _ = α⁻¹ * X⁻¹ * q ^ j := one_mul _
  have hNegMul : (-α * X)⁻¹ = -α⁻¹ * X⁻¹ := by
    rw [show -α * X = -(α * X) by ring, inv_neg, mul_inv]
    ring
  rw [hqCancel, hNegMul, zpow_neg, zpow_natCast]
  have hSub : (-α⁻¹ * X⁻¹ * q ^ j) * (1 - α * X * (q ^ j)⁻¹) =
        -α⁻¹ * X⁻¹ * q ^ j + (α⁻¹ * α) * (X⁻¹ * X) * (q ^ j * (q ^ j)⁻¹) := by ring
  rw [hSub, inv_mul_cancel₀ hα, inv_mul_cancel₀ hX, mul_inv_cancel₀ (pow_ne_zero j hq)]
  ring

/-- Inverse Euler polynomial $L(s, L(M))^{-1} = \prod_{\Delta \in M} L(s, Q(\Delta))^{-1}$. -/
noncomputable def langlandsInvLPoly (q : ℂ) (M : Multiset SegmentBlock) : Polynomial ℂ :=
  (M.map (eulerInvPolyBlock q)).prod

/-- Total Euler $L$-polynomial degree across an unordered segment multiset $M$. -/
def langlandsEulerDeg (M : Multiset SegmentBlock) : ℕ := (M.map blockEulerDeg).sum 
/-- Multiplicativity of `langlandsInvLPoly` across multiset sum. -/
@[scoped simp] theorem langlandsInvLPoly_add (q : ℂ) (M₁ M₂ : Multiset SegmentBlock) :
    langlandsInvLPoly q (M₁ + M₂) = langlandsInvLPoly q M₁ * langlandsInvLPoly q M₂ := by
  simp [langlandsInvLPoly]

/-- Additivity of `langlandsEulerDeg` across multiset sum. -/
@[scoped simp] theorem langlandsEulerDeg_add (M₁ M₂ : Multiset SegmentBlock) :
    langlandsEulerDeg (M₁ + M₂) = langlandsEulerDeg M₁ + langlandsEulerDeg M₂ := by
  simp [langlandsEulerDeg]

/-- Exact Euler degree decomposition and constant-term normalization of `langlandsInvLPoly q M`. -/
theorem degree_langlandsInvLPoly {q : ℂ} (hq : q ≠ 0) {M : Multiset SegmentBlock}
    (hFrob : ∀ b ∈ M, b.frobParam ≠ 0) :
    (langlandsInvLPoly q M).degree = (langlandsEulerDeg M : WithBot ℕ) ∧
      (langlandsInvLPoly q M).coeff 0 = 1 := by
  induction M using Multiset.induction_on with
  | empty => simp [langlandsInvLPoly, langlandsEulerDeg]
  | cons b t ih =>
    have hb : b.frobParam ≠ 0 := hFrob b (Multiset.mem_cons_self b t)
    rcases ih (fun x hx ↦ hFrob x (Multiset.mem_cons_of_mem hx)) with ⟨hDegT, hCoeffT⟩
    have hConsPoly :
        langlandsInvLPoly q (b ::ₘ t) = eulerInvPolyBlock q b * langlandsInvLPoly q t := by
      simp [langlandsInvLPoly]
    have hConsDeg : langlandsEulerDeg (b ::ₘ t) = blockEulerDeg b + langlandsEulerDeg t := by
      simp [langlandsEulerDeg]
    rw [hConsPoly, hConsDeg]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.degree_mul, degree_eulerInvPolyBlock hq hb, hDegT]
      rfl
    · rw [Polynomial.mul_coeff_zero, coeff_zero_eulerInvPolyBlock, hCoeffT, mul_one]

/-- Compatibility of `langlandsMultisetEquiv` with rank, inverse $L$-polynomial, Euler degree,
conductor, and central shift sum. -/
theorem langlandsMultisetEquiv_localFactors {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    (M : {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg n M}) :
    (langlandsMultisetEquiv n M).1.ambientRank = n ∧
      ((langlandsMultisetEquiv n M).1.orderedSegments.map (eulerInvPolyBlock q)).prod =
        langlandsInvLPoly q M.1 ∧
      (((langlandsMultisetEquiv n M).1.orderedSegments.map (eulerInvPolyBlock q)).prod).degree =
        (langlandsEulerDeg M.1 : WithBot ℕ) ∧
      (langlandsMultisetEquiv n M).1.totalConductor = langlandsConductorExp M.1 ∧
      (langlandsMultisetEquiv n M).1.centralShiftSum = langlandsCentralExp M.1 := by
  have hProd :
      ((langlandsOrderedList M.1).map (eulerInvPolyBlock q)).prod = langlandsInvLPoly q M.1 := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, coe_langlandsOrderedList]
    rfl
  have hFrob : ∀ b ∈ M.1, b.frobParam ≠ 0 := fun b hb ↦ (M.2.2.2 b hb).2.2.2
  refine ⟨M.2.2.1, hProd, ?_, rfl, rfl⟩
  change ((langlandsOrderedList M.1).map (eulerInvPolyBlock q)).prod.degree =
    (langlandsEulerDeg M.1 : WithBot ℕ)
  rw [hProd]
  exact (degree_langlandsInvLPoly hq hFrob).1

/-! ### 5. Ground producers and explicit higher-rank specializations -/

/-- Ground unramified generalized Steinberg segment block on $\mathrm{GL}_3(F_v)$ ($d = 1$,
$k = 3$, initial shift $-2$, conductor $0$, Frobenius parameter $5/2$). -/
def sampleUnramifiedSteinbergBlock : SegmentBlock :=
  { cuspClassId := 2, cuspDeg := 1, startShift := -2, blockLen := 3,
    ramificationCond := 0, frobParam := 5 / 2 }

/-- Ground ramified supercuspidal segment block on $\mathrm{GL}_8(F_v)$ ($d = 2$, $k = 4$, initial
shift $3$, base supercuspidal conductor $5$, Frobenius parameter $-7/3$). -/
def sampleSupercuspidalSegmentBlock : SegmentBlock :=
  { cuspClassId := 1, cuspDeg := 2, startShift := 3, blockLen := 4,
    ramificationCond := 5, frobParam := -7 / 3 }

/-- Ground unitarily centered supercuspidal generalized Steinberg block on $\mathrm{GL}_{15}(F_v)$
($d = 3$, $k = 5$, initial shift $-2$, terminal shift $2$, doubled center $0$). -/
def sampleTemperedSteinbergBlock : SegmentBlock :=
  { cuspClassId := 4, cuspDeg := 3, startShift := -2, blockLen := 5,
    ramificationCond := 7, frobParam := 11 / 4 }

/-- Ground irreducible Langlands parameter on $\mathrm{GL}_3(F_v)$ realized by
`sampleUnramifiedSteinbergBlock`. -/
def sampleSteinbergIrrParam : IrrLanglandsParameter :=
  { ambientRank := 3, orderedSegments := [sampleUnramifiedSteinbergBlock],
    centralShiftSum := -3, totalConductor := 2 }

/-- Ground composite irreducible Langlands parameter on $\mathrm{GL}_{11}(F_v)$ built from
`[sampleSupercuspidalSegmentBlock, sampleUnramifiedSteinbergBlock]`. -/
def sampleCompositeIrrParam : IrrLanglandsParameter :=
  { ambientRank := 11,
    orderedSegments := [sampleSupercuspidalSegmentBlock, sampleUnramifiedSteinbergBlock],
    centralShiftSum := 33, totalConductor := 22 }

/-- Explicit verification of admissibility, round-trip Langlands classification, Steinberg
characterization, and degree-$1$ Euler $L$-polynomial on `sampleSteinbergIrrParam`. -/
theorem sampleSteinbergIrrParam_classification_and_euler {q : ℂ} (hq : q ≠ 0) :
    AdmissibleBlock sampleUnramifiedSteinbergBlock ∧
      AdmissibleIrrGL 3 sampleSteinbergIrrParam ∧
      IsSingleSteinbergIrrGL sampleSteinbergIrrParam ∧
      (eulerInvPolyBlock q sampleUnramifiedSteinbergBlock).degree = 1 ∧
      langlandsQuotientOfMultiset {sampleUnramifiedSteinbergBlock} = sampleSteinbergIrrParam := by
  have hFrobNe : sampleUnramifiedSteinbergBlock.frobParam ≠ 0 := by
    dsimp only [sampleUnramifiedSteinbergBlock]
    norm_num
  have hAdmB : AdmissibleBlock sampleUnramifiedSteinbergBlock :=
    ⟨by decide, by decide, fun hFalse ↦ absurd hFalse (by decide), hFrobNe⟩
  have hCent : blockCentralExp sampleUnramifiedSteinbergBlock = -3 := by decide
  have hCond : blockSteinbergConductor sampleUnramifiedSteinbergBlock = 2 := by decide
  have hSort : ([sampleUnramifiedSteinbergBlock] : List SegmentBlock).Pairwise blockCanonLe :=
    List.pairwise_singleton blockCanonLe sampleUnramifiedSteinbergBlock
  have hAdmP : AdmissibleIrrGL 3 sampleSteinbergIrrParam := by
    refine ⟨by decide, rfl, by decide, fun b hb ↦ ?_, hSort, ?_, ?_⟩
    · simp only [sampleSteinbergIrrParam, List.mem_singleton] at hb
      exact hb ▸ hAdmB
    · simp [sampleSteinbergIrrParam, hCent]
    · simp [sampleSteinbergIrrParam, hCond]
  have hDeg : (eulerInvPolyBlock q sampleUnramifiedSteinbergBlock).degree = 1 := by
    simpa [blockEulerDeg, sampleUnramifiedSteinbergBlock] using degree_eulerInvPolyBlock hq hFrobNe
  have hQuot :
      langlandsQuotientOfMultiset {sampleUnramifiedSteinbergBlock} = sampleSteinbergIrrParam := by
    refine IrrLanglandsParameter.ext (by decide)
      (eq_langlandsOrderedList_iff.mp ⟨hSort, rfl⟩).symm ?_ ?_
    · simp [langlandsQuotientOfMultiset, langlandsCentralExp, hCent, sampleSteinbergIrrParam]
    · simp [langlandsQuotientOfMultiset, langlandsConductorExp, hCond, sampleSteinbergIrrParam]
  exact ⟨hAdmB, hAdmP, rfl, hDeg, hQuot⟩

/-- Explicit verification on $\mathrm{GL}_{11}(F_v)$ that `sampleCompositeIrrParam` is a canonical
two-segment precedent-free Langlands quotient with conductor $22$ and Euler degree $1$. -/
theorem sampleCompositeIrrParam_langlands_and_conductor {q : ℂ} (hq : q ≠ 0) :
    AdmissibleBlock sampleSupercuspidalSegmentBlock ∧
      AdmissibleIrrGL 11 sampleCompositeIrrParam ∧
      IsPrecedentFreeList sampleCompositeIrrParam.orderedSegments ∧
      langlandsConductorExp
          ({sampleSupercuspidalSegmentBlock} + {sampleUnramifiedSteinbergBlock}) = 22 ∧
      (langlandsInvLPoly q
          ({sampleSupercuspidalSegmentBlock} + {sampleUnramifiedSteinbergBlock})).degree = 1 := by
  have hFrobSup : sampleSupercuspidalSegmentBlock.frobParam ≠ 0 := by
    dsimp only [sampleSupercuspidalSegmentBlock]
    norm_num
  have hAdmSup : AdmissibleBlock sampleSupercuspidalSegmentBlock :=
    ⟨by decide, by decide, fun _ ↦ by decide, hFrobSup⟩
  have hAdmUnr : AdmissibleBlock sampleUnramifiedSteinbergBlock :=
    (sampleSteinbergIrrParam_classification_and_euler (q := 1) one_ne_zero).1
  have hCanonPair :
      blockCanonLe sampleSupercuspidalSegmentBlock sampleUnramifiedSteinbergBlock := by
    unfold blockCanonLe blockOrderKey
    apply Prod.Lex.left
    decide
  have hSort : sampleCompositeIrrParam.orderedSegments.Pairwise blockCanonLe := by
    simp [sampleCompositeIrrParam, hCanonPair]
  have hCentSup : blockCentralExp sampleSupercuspidalSegmentBlock = 36 := by decide
  have hCentUnr : blockCentralExp sampleUnramifiedSteinbergBlock = -3 := by decide
  have hCondSup : blockSteinbergConductor sampleSupercuspidalSegmentBlock = 20 := by decide
  have hCondUnr : blockSteinbergConductor sampleUnramifiedSteinbergBlock = 2 := by decide
  have hAdmComp : AdmissibleIrrGL 11 sampleCompositeIrrParam := by
    refine ⟨by decide, rfl, by decide, fun b hb ↦ ?_, hSort, ?_, ?_⟩
    · simp only [sampleCompositeIrrParam, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hAdmSup
      · exact hAdmUnr
    · simp [sampleCompositeIrrParam, hCentSup, hCentUnr]
    · simp [sampleCompositeIrrParam, hCondSup, hCondUnr]
  have hCondAdd : langlandsConductorExp
          ({sampleSupercuspidalSegmentBlock} + {sampleUnramifiedSteinbergBlock}) = 22 := by
    simp [langlandsConductorExp, hCondSup, hCondUnr]
  have hDegAdd : (langlandsInvLPoly q
          ({sampleSupercuspidalSegmentBlock} + {sampleUnramifiedSteinbergBlock})).degree = 1 := by
    have hFrob : ∀ b ∈ ({sampleSupercuspidalSegmentBlock} + {sampleUnramifiedSteinbergBlock} :
            Multiset SegmentBlock), b.frobParam ≠ 0 := by
      intro b hb
      rcases Multiset.mem_add.mp hb with hb₁ | hb₂
      · exact (Multiset.mem_singleton.mp hb₁) ▸ hAdmSup.2.2.2
      · exact (Multiset.mem_singleton.mp hb₂) ▸ hAdmUnr.2.2.2
    have hd := (degree_langlandsInvLPoly hq hFrob).1
    have hEulDeg : langlandsEulerDeg
            ({sampleSupercuspidalSegmentBlock} + {sampleUnramifiedSteinbergBlock}) = 1 := by decide
    rw [hd, hEulDeg]
    rfl
  exact ⟨hAdmSup, hAdmComp, admissibleIrrGL_precedentFree hAdmComp, hCondAdd, hDegAdd⟩

/-- Explicit temperedness, vanishing central character shift, and contragredient involutivity for
the rank-$15$ centered supercuspidal segment block `sampleTemperedSteinbergBlock`. -/
theorem sampleTemperedSteinbergBlock_tempered_and_dual :
    AdmissibleMultisetOfDeg 15 {sampleTemperedSteinbergBlock} ∧
      IsTemperedMultiset {sampleTemperedSteinbergBlock} ∧
      langlandsCentralExp {sampleTemperedSteinbergBlock} = 0 ∧
      dualBlock (dualBlock sampleTemperedSteinbergBlock) = sampleTemperedSteinbergBlock := by
  have hFrobNe : sampleTemperedSteinbergBlock.frobParam ≠ 0 := by
    dsimp only [sampleTemperedSteinbergBlock]
    norm_num
  have hAdm : AdmissibleBlock sampleTemperedSteinbergBlock :=
    ⟨by decide, by decide, fun _ ↦ by decide, hFrobNe⟩
  have hMult : AdmissibleMultisetOfDeg 15 {sampleTemperedSteinbergBlock} :=
    ⟨by decide, by decide, fun b hb ↦ (Multiset.mem_singleton.mp hb) ▸ hAdm⟩
  have hTemp : IsTemperedMultiset {sampleTemperedSteinbergBlock} := by
    intro b hb
    rw [Multiset.mem_singleton.mp hb]
    decide
  have hCent : langlandsCentralExp {sampleTemperedSteinbergBlock} = 0 :=
    (langlandsMultisetEquiv_tempered_iff ⟨{sampleTemperedSteinbergBlock}, hMult⟩).2 hTemp
  exact ⟨hMult, hTemp, hCent, dualBlock_dualBlock sampleTemperedSteinbergBlock⟩

/-- Unconditional specialization at residue cardinality $q = 3$ exercising the closed ground
blocks and Langlands parameters on $\mathrm{GL}_3(F_v)$ and $\mathrm{GL}_{11}(F_v)$. -/
theorem sampleIrrParams_specialization_at_three :
    AdmissibleBlock sampleUnramifiedSteinbergBlock ∧
      AdmissibleBlock sampleSupercuspidalSegmentBlock ∧
      AdmissibleIrrGL 3 sampleSteinbergIrrParam ∧
      AdmissibleIrrGL 11 sampleCompositeIrrParam ∧
      (langlandsInvLPoly (3 : ℂ)
          ({sampleSupercuspidalSegmentBlock} + {sampleUnramifiedSteinbergBlock})).degree = 1 := by
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have h1 := sampleSteinbergIrrParam_classification_and_euler h3
  have h2 := sampleCompositeIrrParam_langlands_and_conductor h3
  exact ⟨h1.1, h2.1, h1.2.1, h2.2.1, h2.2.2.2.2⟩

/-- Admissibility specialization for the closed $\mathrm{GL}_3(F_v)$ Steinberg block
`sampleUnramifiedSteinbergBlock`. -/
theorem sampleUnramifiedSteinbergBlock_admissible :
    AdmissibleBlock sampleUnramifiedSteinbergBlock :=
  sampleIrrParams_specialization_at_three.1

/-- Segment precedence $\Delta_{\mathrm{unr}} \prec \Delta_{\mathrm{unr}}^\vee$ from $[-2, 0]$ to
$[0, 2]$ on the unramified cuspidal line of $\mathrm{GL}_6(F_v)$. -/
theorem sampleUnramifiedSteinbergBlock_precedes_dual :
    BlockPrecedes sampleUnramifiedSteinbergBlock (dualBlock sampleUnramifiedSteinbergBlock) :=
  ⟨by decide, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- Linkedness of $\Delta_{\mathrm{unr}}$ and $\Delta_{\mathrm{unr}}^\vee$ on
$\mathrm{GL}_6(F_v)$. -/
theorem sampleUnramifiedSteinbergBlock_linked_dual :
    BlocksLinked sampleUnramifiedSteinbergBlock (dualBlock sampleUnramifiedSteinbergBlock) :=
  Or.inl sampleUnramifiedSteinbergBlock_precedes_dual

/-- Closed admissible rank-$6$ pair multiset $\{\Delta_{\mathrm{unr}}, \Delta_{\mathrm{unr}}^\vee\}$
on $\mathrm{GL}_6(F_v)$. -/
def sampleGLSixLinkedPair :
    {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg 6 M} :=
  ⟨sampleUnramifiedSteinbergBlock ::ₘ {dualBlock sampleUnramifiedSteinbergBlock}, by
    have h1 := sampleUnramifiedSteinbergBlock_admissible
    have h2 : AdmissibleBlock (dualBlock sampleUnramifiedSteinbergBlock) :=
      ⟨h1.1, h1.2.1, h1.2.2.1, inv_ne_zero h1.2.2.2⟩
    refine ⟨by decide, by decide, fun b hb ↦ ?_⟩
    rcases Multiset.mem_cons.mp hb with rfl | hbS
    · exact h1
    · exact (Multiset.mem_singleton.mp hbS) ▸ h2⟩

/-- Closed admissible rank-$6$ merged multiset obtained by replacing
$\{\Delta_{\mathrm{unr}}, \Delta_{\mathrm{unr}}^\vee\}$ with $[-2, 2] + [0, 0]$. -/
def sampleGLSixMergedPair :
    {M : Multiset SegmentBlock // AdmissibleMultisetOfDeg 6 M} :=
  ⟨linkedReplacement sampleUnramifiedSteinbergBlock (dualBlock sampleUnramifiedSteinbergBlock), by
    have hStep : ZelevinskyMergeStep sampleGLSixLinkedPair.1
        (linkedReplacement sampleUnramifiedSteinbergBlock
          (dualBlock sampleUnramifiedSteinbergBlock)) :=
      ⟨sampleUnramifiedSteinbergBlock, dualBlock sampleUnramifiedSteinbergBlock, 0,
        sampleUnramifiedSteinbergBlock_precedes_dual, rfl, by simp⟩
    exact (zelevinskyMergeStep_preserves_and_increases hStep sampleGLSixLinkedPair.2).1⟩

/-- Unconditional $\mathrm{GL}_6(F_v)$ specialization of `IsStrictPotentialUpper` for the non-zero
elementary transition from `sampleGLSixLinkedPair` to `sampleGLSixMergedPair`. -/
theorem sampleGLSixElementaryUpper_strict :
    IsStrictPotentialUpper 6
      (elementaryMergeUpper sampleGLSixLinkedPair sampleGLSixMergedPair) := by
  apply isStrictPotentialUpper_elementaryMergeUpper
  refine Relation.TransGen.single ⟨sampleUnramifiedSteinbergBlock,
    dualBlock sampleUnramifiedSteinbergBlock, 0,
    sampleUnramifiedSteinbergBlock_precedes_dual, rfl, ?_⟩
  simp [sampleGLSixMergedPair]

/-- Explicit overlap length, Steinberg conductor, and top Satake eigenvalue at $q = 3$ for
`sampleUnramifiedSteinbergBlock`. -/
theorem sampleUnramifiedSteinbergBlock_overlap_and_top :
    blockOverlapLen sampleUnramifiedSteinbergBlock
        (dualBlock sampleUnramifiedSteinbergBlock) = 1 ∧
      blockSteinbergConductor sampleUnramifiedSteinbergBlock = 2 ∧
      blockTopEigenvalue (3 : ℂ) sampleUnramifiedSteinbergBlock = 5 / 2 := by
  refine ⟨by decide, by decide, ?_⟩
  norm_num [blockTopEigenvalue, sampleUnramifiedSteinbergBlock, stopShift]

end PadicGroups.LanglandsMultisetBijection

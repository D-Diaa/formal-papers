module

public import PaperLib.Combinatorics.Enumerative.BallotPath.SlopeBallot
public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalan Trapezoids and Subdiagonal Ballot Paths

This module formalizes the Catalan trapezoid numbers `PaperLib.Nat.catalanTrapezoid n k m`,
their boundary identities, Pascal-style recurrence, and relationship with
`PaperLib.Nat.catalanTriangle`, together with monotonicity of `PaperLib.Nat.catalanTriangle` in
both parameters and the enumeration of East--North lattice paths staying below the shifted
diagonal $y = x + m - 1$.

## Main definitions

- `PaperLib.Nat.catalanTrapezoid`: entry $(n, k)$ of the order-$m$ Catalan trapezoid, defined
  piecewise as $0$ for $m = 0$, $\binom{n + k}{k}$ for $k < m$,
  $\binom{n + k}{k} - \binom{n + k}{k - m}$ for $m \le k \le n + m - 1$, and $0$ otherwise.
- `PaperLib.Combinatorics.IsTrapezoidSubdiagonal`,
  `PaperLib.Combinatorics.instDecidableIsTrapezoidSubdiagonal`: shifted-diagonal lattice-path
  predicate requiring every vertex $(x, y)$ to satisfy $y + 1 \le x + m$, with vertex
  characterization `PaperLib.Combinatorics.isTrapezoidSubdiagonal_iff_vertices`.
- `PaperLib.Combinatorics.trapezoidReverseEquivSlopeSubdiagonal`: path-reversal bijection
  between order-$(b - a + 1)$ trapezoid-subdiagonal paths from $(0, 0)$ to $(a, b)$ and
  slope-$1$ subdiagonal paths from $(0, 0)$ to $(b, a)$.

## Main results

- `PaperLib.Nat.catalanTrapezoid_def`, `PaperLib.Nat.catalanTrapezoid_zero_order`,
  `PaperLib.Nat.catalanTrapezoid_one`, `PaperLib.Nat.catalanTrapezoid_of_lt`,
  `PaperLib.Nat.catalanTrapezoid_of_le`, `PaperLib.Nat.catalanTrapezoid_eq_zero_of_lt`,
  `PaperLib.Nat.catalanTrapezoid_zero_right`, `PaperLib.Nat.catalanTrapezoid_zero_left`,
  `PaperLib.Nat.choose_sub_le_choose_of_trapezoid`, `PaperLib.Nat.catalanTrapezoid_recurrence`,
  `PaperLib.Nat.catalanTrapezoid_boundary_diag`,
  `PaperLib.Nat.catalanTrapezoid_eq_catalanTriangle_of_eq`: Catalan trapezoid numbers, binomial
  inequality, Pascal recurrence, and boundary specialization to the Catalan triangle.
- `PaperLib.Nat.catalanTriangle_mono_left`, `PaperLib.Nat.catalanTriangle_mono_right`:
  monotonicity of `PaperLib.Nat.catalanTriangle` in each parameter.
- `PaperLib.Combinatorics.isTrapezoidSubdiagonal_def`,
  `PaperLib.Combinatorics.isTrapezoidSubdiagonal_one_iff`,
  `PaperLib.Combinatorics.isEmpty_isTrapezoidSubdiagonal_zero_of_le`,
  `PaperLib.Combinatorics.isEmpty_isTrapezoidSubdiagonal_zero`,
  `PaperLib.Combinatorics.isEmpty_isTrapezoidSubdiagonal_of_lt`: shifted-diagonal
  characterization and vanishing criteria.
- `PaperLib.Combinatorics.card_isTrapezoidSubdiagonal`,
  `PaperLib.Combinatorics.trapezoidReverseEquivSlopeSubdiagonal_apply_steps`,
  `PaperLib.Combinatorics.trapezoidReverseEquivSlopeSubdiagonal_symm_apply_steps`,
  `PaperLib.Combinatorics.card_isTrapezoidSubdiagonal_eq_catalanTriangle`,
  `PaperLib.Combinatorics.catalanTrapezoid_three_four_three`,
  `PaperLib.Combinatorics.catalanTrapezoid_four_four_three`,
  `PaperLib.Combinatorics.catalanTrapezoid_two_four_three`,
  `PaperLib.Combinatorics.exists_isTrapezoidSubdiagonal_two_four_three`,
  `PaperLib.Combinatorics.exists_not_isTrapezoidSubdiagonal_one_two_two`: lattice-path
  enumeration theorem for Catalan trapezoids, path-reversal bijection with slope-$1$ ballot
  paths, and concrete evaluation and path witnesses.

## References

- S. Reuveni, *Catalan's trapezoids*,
  Probab. Engrg. Inform. Sci. **28** (2014), no. 3, 353–361,
  DOI `10.1017/s0269964814000047`.
- K. Humphreys, *A history and a survey of lattice path enumeration*,
  J. Statist. Plann. Inference **140** (2010), no. 8, 2237–2254,
  DOI `10.1016/j.jspi.2010.01.020`.
- R. P. Stanley, *Catalan Numbers*, Cambridge Univ. Press, 2015,
  ISBN `9781107075092`, DOI `10.1017/cbo9781139871495`.
- L. Comtet, *Advanced Combinatorics*, D. Reidel Publishing Company, 1974,
  ISBN `9789401021982`, DOI `10.1007/978-94-010-2196-8`.
-/

public section

namespace PaperLib.Nat

/-! ### Catalan Trapezoid Numbers and Catalan Triangle Monotonicity -/

/-- Entry $(n, k)$ of the order-$m$ Catalan trapezoid: $0$ if $m = 0$, $\binom{n + k}{k}$ if
$k < m$, $\binom{n + k}{k} - \binom{n + k}{k - m}$ if $m \le k \le n + m - 1$, and $0$
otherwise. -/
@[expose] def catalanTrapezoid (n k m : ℕ) : ℕ :=
  if m = 0 then 0
  else if k < m then (n + k).choose k
  else if k ≤ n + m - 1 then (n + k).choose k - (n + k).choose (k - m)
  else 0

/-- Definitional unfolding lemma for `PaperLib.Nat.catalanTrapezoid`. -/
theorem catalanTrapezoid_def (n k m : ℕ) :
    catalanTrapezoid n k m =
      if m = 0 then 0
      else if k < m then (n + k).choose k
      else if k ≤ n + m - 1 then (n + k).choose k - (n + k).choose (k - m)
      else 0 := by
  rfl

/-- At order `m = 0`, all entries of `PaperLib.Nat.catalanTrapezoid` vanish. -/
@[simp, grind =]
theorem catalanTrapezoid_zero_order (n k : ℕ) : catalanTrapezoid n k 0 = 0 := by
  rw [catalanTrapezoid_def]
  simp

/-- At order `m = 1`, `PaperLib.Nat.catalanTrapezoid` reduces to `PaperLib.Nat.catalanTriangle`. -/
@[simp, grind =]
theorem catalanTrapezoid_one (n k : ℕ) : catalanTrapezoid n k 1 = catalanTriangle n k := by
  rw [catalanTrapezoid_def, catalanTriangle_def]
  simp only [one_ne_zero, ↓reduceIte, _root_.Nat.lt_one_iff, _root_.Nat.add_sub_cancel]
  by_cases hk0 : k = 0
  · subst hk0
    simp [_root_.Nat.choose_succ_self]
  · simp only [hk0, ↓reduceIte]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]
      have hsym1 : (n + k).choose k = (n + k).choose n :=
        _root_.Nat.choose_symm_of_eq_add (_root_.Nat.add_comm n k)
      have hsym2 : (n + k).choose (k - 1) = (n + k).choose (n + 1) :=
        _root_.Nat.choose_symm_of_eq_add (by omega)
      rw [hsym1, hsym2]
    · simp [hkn]

/-- Explicit formula for `PaperLib.Nat.catalanTrapezoid n k m` in the lower region `k < m`
(`1 ≤ m`). -/
theorem catalanTrapezoid_of_lt {n k m : ℕ} (hm : 1 ≤ m) (hk : k < m) :
    catalanTrapezoid n k m = (n + k).choose k := by
  rw [catalanTrapezoid_def]
  have hm0 : m ≠ 0 := by omega
  simp [hm0, hk]

/-- Explicit subtraction formula for `PaperLib.Nat.catalanTrapezoid n k m` when
`m ≤ k ≤ n + m - 1` (`1 ≤ m`). -/
theorem catalanTrapezoid_of_le {n k m : ℕ} (hm : 1 ≤ m) (hlo : m ≤ k) (hhi : k ≤ n + m - 1) :
    catalanTrapezoid n k m = (n + k).choose k - (n + k).choose (k - m) := by
  rw [catalanTrapezoid_def]
  have hm0 : m ≠ 0 := by omega
  have hnot : ¬ k < m := by omega
  simp [hm0, hnot, hhi]

/-- Entries strictly beyond `k = n + m - 1` vanish when `1 ≤ m`. -/
theorem catalanTrapezoid_eq_zero_of_lt {n k m : ℕ} (hm : 1 ≤ m) (h : n + m - 1 < k) :
    catalanTrapezoid n k m = 0 := by
  rw [catalanTrapezoid_def]
  have hm0 : m ≠ 0 := by omega
  have hnot1 : ¬ k < m := by omega
  have hnot2 : ¬ k ≤ n + m - 1 := by omega
  simp [hm0, hnot1, hnot2]

/-- Every row of `PaperLib.Nat.catalanTrapezoid` of order `m ≥ 1` starts with `1`. -/
@[simp, grind =]
theorem catalanTrapezoid_zero_right (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    catalanTrapezoid n 0 m = 1 := by
  rw [catalanTrapezoid_of_lt hm hm, add_zero, _root_.Nat.choose_zero_right]

/-- The initial column `n = 0` equals `1` for all `k ≤ m - 1` when `1 ≤ m`. -/
theorem catalanTrapezoid_zero_left {k m : ℕ} (hm : 1 ≤ m) (hk : k ≤ m - 1) :
    catalanTrapezoid 0 k m = 1 := by
  rw [catalanTrapezoid_of_lt hm (by omega), zero_add, _root_.Nat.choose_self]

private lemma choose_mono_half {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N / 2) :
    N.choose a ≤ N.choose b := by
  induction b, hab using _root_.Nat.le_induction with
  | base => exact le_rfl
  | succ k _hk ih =>
    exact (ih (by omega)).trans (_root_.Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma choose_le_choose_of_add_le {N a b : ℕ} (hab : a ≤ b) (hadd : a + b ≤ N) :
    N.choose a ≤ N.choose b := by
  by_cases hb : b ≤ N / 2
  · exact choose_mono_half hab hb
  · rw [← _root_.Nat.choose_symm (by omega : b ≤ N)]
    exact choose_mono_half (by omega) (by omega)

/-- For `1 ≤ m ≤ k ≤ n + m - 1`, $\binom{n + k}{k - m} \le \binom{n + k}{k}$. -/
theorem choose_sub_le_choose_of_trapezoid {n k m : ℕ} (hm : 1 ≤ m) (hlo : m ≤ k)
    (hhi : k ≤ n + m - 1) : (n + k).choose (k - m) ≤ (n + k).choose k :=
  choose_le_choose_of_add_le (_root_.Nat.sub_le k m) (by omega)

/-- Pascal recurrence for `PaperLib.Nat.catalanTrapezoid`: for `1 ≤ m`, `1 ≤ n`, and
`1 ≤ k ≤ n + m - 1`, $C_m(n, k) = C_m(n - 1, k) + C_m(n, k - 1)$. -/
theorem catalanTrapezoid_recurrence {n k m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n + m - 1) :
    catalanTrapezoid n k m = catalanTrapezoid (n - 1) k m + catalanTrapezoid n (k - 1) m := by
  have hP1 : (n + k).choose k = (n - 1 + k).choose k + (n + (k - 1)).choose (k - 1) := by
    have h := _root_.Nat.choose_succ_succ' (n - 1 + k) (k - 1)
    rw [show n - 1 + k + 1 = n + k by omega, show k - 1 + 1 = k by omega] at h
    rw [show n + (k - 1) = n - 1 + k by omega]
    omega
  by_cases hkm : k < m
  · rw [catalanTrapezoid_of_lt hm hkm, catalanTrapezoid_of_lt hm hkm,
      catalanTrapezoid_of_lt hm (by omega), hP1]
  · have hlo : m ≤ k := _root_.Nat.le_of_not_lt hkm
    rw [catalanTrapezoid_of_le hm hlo hk2]
    have hleL := choose_sub_le_choose_of_trapezoid hm hlo hk2
    by_cases hbd : k = n + m - 1
    · rw [catalanTrapezoid_eq_zero_of_lt hm (by omega), zero_add]
      by_cases hkm_eq : k = m
      · subst hkm_eq
        have hn1 : n = 1 := by omega
        subst hn1
        rw [catalanTrapezoid_of_lt hm (by omega)]
        simp only [_root_.Nat.sub_self, _root_.Nat.choose_zero_right, zero_add] at hP1 ⊢
        rw [_root_.Nat.choose_self] at hP1
        omega
      · have hlo' : m ≤ k - 1 := by omega
        have hhi' : k - 1 ≤ n + m - 1 := by omega
        rw [catalanTrapezoid_of_le hm hlo' hhi']
        have hleR := choose_sub_le_choose_of_trapezoid hm hlo' hhi'
        have hP2 : (n + k).choose (k - m) =
            (n - 1 + k).choose (k - m) + (n + (k - 1)).choose (k - 1 - m) := by
          have h := _root_.Nat.choose_succ_succ' (n + (k - 1)) (k - 1 - m)
          rw [show n + (k - 1) + 1 = n + k by omega, show k - 1 - m + 1 = k - m by omega] at h
          rw [show n - 1 + k = n + (k - 1) by omega]
          omega
        have hsym : (n - 1 + k).choose k = (n - 1 + k).choose (k - m) :=
          _root_.Nat.choose_symm_of_eq_add (by omega)
        zify [hleL, hleR]
        zify at hP1 hP2 hsym
        linarith
    · have hhi1 : k ≤ n - 1 + m - 1 := by omega
      rw [catalanTrapezoid_of_le hm hlo hhi1]
      have hle1 := choose_sub_le_choose_of_trapezoid hm hlo hhi1
      by_cases hkm_eq : k = m
      · subst hkm_eq
        rw [catalanTrapezoid_of_lt hm (by omega)]
        simp only [_root_.Nat.sub_self, _root_.Nat.choose_zero_right] at hleL hle1 ⊢
        zify [hleL, hle1]
        zify at hP1
        linarith
      · have hlo' : m ≤ k - 1 := by omega
        have hhi' : k - 1 ≤ n + m - 1 := by omega
        rw [catalanTrapezoid_of_le hm hlo' hhi']
        have hle2 := choose_sub_le_choose_of_trapezoid hm hlo' hhi'
        have hP2 : (n + k).choose (k - m) =
            (n - 1 + k).choose (k - m) + (n + (k - 1)).choose (k - 1 - m) := by
          have h := _root_.Nat.choose_succ_succ' (n + (k - 1)) (k - 1 - m)
          rw [show n + (k - 1) + 1 = n + k by omega, show k - 1 - m + 1 = k - m by omega] at h
          rw [show n - 1 + k = n + (k - 1) by omega]
          omega
        zify [hleL, hle1, hle2]
        zify at hP1 hP2
        linarith

/-- Boundary step identity along the shifted diagonal $k = n + m - 1$:
$C_m(n + 1, n + m) = C_m(n + 1, n + m - 1)$ for $m \ge 1$. -/
theorem catalanTrapezoid_boundary_diag (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    catalanTrapezoid (n + 1) (n + m) m = catalanTrapezoid (n + 1) (n + m - 1) m := by
  have hrec := catalanTrapezoid_recurrence (n := n + 1) (k := n + m) (m := m) hm
    (_root_.Nat.le_add_left 1 n) (by omega) (by omega)
  have hzero : catalanTrapezoid n (n + m) m = 0 := catalanTrapezoid_eq_zero_of_lt hm (by omega)
  rw [_root_.Nat.add_sub_cancel] at hrec
  rw [hrec, hzero, zero_add]

/-- Along the boundary diagonal $k = n + m - 1$ ($m \ge 1$),
`PaperLib.Nat.catalanTrapezoid n k m` equals `PaperLib.Nat.catalanTriangle k n`. -/
theorem catalanTrapezoid_eq_catalanTriangle_of_eq {n k m : ℕ} (hm : 1 ≤ m)
    (h : k = n + m - 1) : catalanTrapezoid n k m = catalanTriangle k n := by
  rcases _root_.Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hk : k = m - 1 := by omega
    rw [hk, catalanTrapezoid_zero_left hm le_rfl, catalanTriangle_zero_right]
  · rw [catalanTrapezoid_of_le hm (by omega) (by omega), catalanTriangle_eq_sub (by omega),
      add_comm n k]
    have hsym : (k + n).choose (k - m) = (k + n).choose (k + 1) :=
      _root_.Nat.choose_symm_of_eq_add (by omega)
    rw [hsym]

/-- Monotonicity of `PaperLib.Nat.catalanTriangle` in its first argument. -/
theorem catalanTriangle_mono_left {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (k : ℕ) :
    catalanTriangle n₁ k ≤ catalanTriangle n₂ k := by
  induction n₂, h using _root_.Nat.le_induction with
  | base => exact le_rfl
  | succ m _hm ih =>
    refine ih.trans ?_
    by_cases hkm : k ≤ m
    · rcases _root_.Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · rw [catalanTriangle_succ_recurrence hk_pos hkm]
        exact _root_.Nat.le_add_left _ _
    · rw [catalanTriangle_eq_zero_of_lt (by omega)]
      exact _root_.Nat.zero_le _

private lemma catalanTriangle_le_succ_right {n k : ℕ} (hk : k + 1 ≤ n) :
    catalanTriangle n k ≤ catalanTriangle n (k + 1) := by
  have h1 := succ_mul_catalanTriangle (n := n) (k := k) (by omega)
  have h2 := succ_mul_catalanTriangle (n := n) (k := k + 1) hk
  have hbin : (k + 1) * (n + (k + 1)).choose n = (n + k + 1) * (n + k).choose n := by
    have ha := _root_.Nat.add_one_mul_choose_eq (n + k) k
    have hs1 : (n + k).choose k = (n + k).choose n :=
      _root_.Nat.choose_symm_of_eq_add (by omega)
    have hs2 : (n + k + 1).choose (k + 1) = (n + (k + 1)).choose n :=
      _root_.Nat.choose_symm_of_eq_add (by omega)
    rw [hs1, hs2] at ha
    linarith
  have hstep : (k + 1) * (n - k + 1) ≤ (n - (k + 1) + 1) * (n + k + 1) := by
    have hnn : k + 1 ≤ (n - k) * n := by nlinarith [show 1 ≤ n - k by omega]
    zify [show k ≤ n by omega, hk]
    zify at hnn
    nlinarith
  have hmul : (k + 1) * ((n + 1) * catalanTriangle n k) ≤
      (k + 1) * ((n + 1) * catalanTriangle n (k + 1)) := by
    rw [h1, h2]
    calc
      (k + 1) * ((n - k + 1) * (n + k).choose n)
        = ((k + 1) * (n - k + 1)) * (n + k).choose n := by ring
      _ ≤ ((n - (k + 1) + 1) * (n + k + 1)) * (n + k).choose n :=
          _root_.Nat.mul_le_mul_right _ hstep
      _ = (n - (k + 1) + 1) * ((n + k + 1) * (n + k).choose n) := by ring
      _ = (n - (k + 1) + 1) * ((k + 1) * (n + (k + 1)).choose n) := by rw [← hbin]
      _ = (k + 1) * ((n - (k + 1) + 1) * (n + (k + 1)).choose n) := by ring
  exact _root_.Nat.le_of_mul_le_mul_left
    (_root_.Nat.le_of_mul_le_mul_left hmul (_root_.Nat.succ_pos k)) (_root_.Nat.succ_pos n)

/-- Monotonicity of `PaperLib.Nat.catalanTriangle` in its second argument up to `k₂ ≤ n`. -/
theorem catalanTriangle_mono_right {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk2 : k₂ ≤ n) :
    catalanTriangle n k₁ ≤ catalanTriangle n k₂ := by
  induction k₂, hk using _root_.Nat.le_induction with
  | base => exact le_rfl
  | succ m _hm ih => exact (ih (by omega)).trans (catalanTriangle_le_succ_right hk2)

end PaperLib.Nat

namespace PaperLib.Combinatorics

open _root_.PaperLib.CylindricPartition

/-! ### Shifted-Diagonal Lattice Paths and Catalan Trapezoid Enumeration -/

/-- Predicate stating that every vertex `(x, y)` along an East--North lattice path `P` satisfies
`y + 1 ≤ x + m` (the path never crosses above the shifted diagonal `y = x + m - 1`). -/
def IsTrapezoidSubdiagonal (m : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) : Prop :=
  ∀ i ≤ P.steps.length, (P.vertex i).2 + 1 ≤ (P.vertex i).1 + (m : ℤ)

/-- Definitional characterization of `PaperLib.Combinatorics.IsTrapezoidSubdiagonal`. -/
theorem isTrapezoidSubdiagonal_def (m : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) :
    IsTrapezoidSubdiagonal m P ↔
      ∀ i ≤ P.steps.length, (P.vertex i).2 + 1 ≤ (P.vertex i).1 + (m : ℤ) :=
  Iff.rfl

/-- Decidability of `PaperLib.Combinatorics.IsTrapezoidSubdiagonal`. -/
instance instDecidableIsTrapezoidSubdiagonal (m : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) :
    Decidable (IsTrapezoidSubdiagonal m P) :=
  decidable_of_iff
    (∀ i ≤ P.steps.length, (P.vertex i).2 + 1 ≤ (P.vertex i).1 + (m : ℤ))
    (isTrapezoidSubdiagonal_def m P).symm

/-- Characterization of `IsTrapezoidSubdiagonal` in terms of membership in `P.vertices`. -/
theorem isTrapezoidSubdiagonal_iff_vertices (m : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) :
    IsTrapezoidSubdiagonal m P ↔ ∀ p ∈ P.vertices, p.2 + 1 ≤ p.1 + (m : ℤ) := by
  rw [isTrapezoidSubdiagonal_def]
  constructor
  · intro h p hp
    rcases P.mem_vertices.mp hp with ⟨k, hk, rfl⟩
    exact h k hk
  · intro h i hi
    exact h (P.vertex i) (P.mem_vertices.mpr ⟨i, hi, rfl⟩)

/-- At order `m = 1`, `IsTrapezoidSubdiagonal 1 P` coincides with `IsSlopeSubdiagonal 1 P`. -/
@[simp, grind =]
theorem isTrapezoidSubdiagonal_one_iff {A E : ℤ × ℤ} (P : LatticePath A E) :
    IsTrapezoidSubdiagonal 1 P ↔ IsSlopeSubdiagonal 1 P := by
  rw [isTrapezoidSubdiagonal_def, isSlopeSubdiagonal_def]
  simp only [_root_.Nat.cast_one, one_mul]
  exact forall₂_congr fun i _ ↦ by omega

/-- There are no order-`0` trapezoid-subdiagonal paths starting from a point `A` with
`A.1 ≤ A.2`. -/
theorem isEmpty_isTrapezoidSubdiagonal_zero_of_le {A E : ℤ × ℤ} (hA : A.1 ≤ A.2) :
    IsEmpty {P : LatticePath A E // IsTrapezoidSubdiagonal 0 P} := by
  refine ⟨fun P ↦ ?_⟩
  have h0 := P.2 0 (_root_.Nat.zero_le _)
  rw [P.1.vertex_zero] at h0
  omega

/-- There are no order-`0` trapezoid-subdiagonal paths starting from `(0, 0)`. -/
theorem isEmpty_isTrapezoidSubdiagonal_zero (E : ℤ × ℤ) :
    IsEmpty {P : LatticePath (0, 0) E // IsTrapezoidSubdiagonal 0 P} :=
  isEmpty_isTrapezoidSubdiagonal_zero_of_le le_rfl

/-- There are no order-`m` trapezoid-subdiagonal paths from `(0, 0)` to `(n, k)` when `1 ≤ m`
and `n + m - 1 < k`. -/
theorem isEmpty_isTrapezoidSubdiagonal_of_lt {n k m : ℕ} (hm : 1 ≤ m) (h : n + m - 1 < k) :
    IsEmpty {P : LatticePath (0, 0) ((n : ℤ), (k : ℤ)) // IsTrapezoidSubdiagonal m P} := by
  refine ⟨fun P ↦ ?_⟩
  have hend := P.2 P.1.steps.length le_rfl
  rw [P.1.vertex_length] at hend
  dsimp only at hend
  omega

private lemma isTrapezoidSubdiagonal_append_last (m : ℕ) {B E : ℤ × ℤ}
    (Q : LatticePath (0, 0) B) (S : LatticePath B E) (hS : S.steps.length = 1) :
    IsTrapezoidSubdiagonal m (Q.append S) ↔
      IsTrapezoidSubdiagonal m Q ∧ E.2 + 1 ≤ E.1 + (m : ℤ) := by
  rw [isTrapezoidSubdiagonal_def, isTrapezoidSubdiagonal_def]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi' : i ≤ (Q.append S).steps.length := by
        rw [Q.append_steps S, List.length_append]
        omega
      simpa [Q.vertex_append_left S hi] using h i hi'
    · have hend := h (Q.append S).steps.length le_rfl
      rwa [LatticePath.vertex_length] at hend
  · rintro ⟨hQ, hE⟩ i hi
    rw [Q.append_steps S, List.length_append, hS] at hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · have hlen : Q.steps.length + 1 = (Q.append S).steps.length := by
        rw [Q.append_steps S, List.length_append, hS]
      rw [hlen, LatticePath.vertex_length]
      exact hE
    · have hi' : i ≤ Q.steps.length := by omega
      rw [Q.vertex_append_left S hi']
      exact hQ i hi'

private def trapezoidSubdiagonalEastOnlyEquiv (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    {P : LatticePath (0, 0) ((n : ℤ), 0) // IsTrapezoidSubdiagonal m P} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨⟨List.replicate n false, by
    ext <;> simp [endPoint_def, List.count_replicate]⟩, fun i _hi ↦ by
      simp only [LatticePath.vertex_def, endPoint_def, List.take_replicate, List.count_replicate]
      norm_num
      omega⟩
  left_inv P := by
    apply Subtype.ext
    apply LatticePath.ext
    symm
    have hcf := P.1.count_false
    have hct := P.1.count_true
    have hlen := count_false_add_count_true P.1.steps
    dsimp only at hcf hct
    refine List.eq_replicate_iff.mpr ⟨by omega, fun b hb ↦ ?_⟩
    cases b
    · rfl
    · exfalso
      have hpos : 0 < P.1.steps.count true := List.count_pos_iff.mpr hb
      omega
  right_inv _ := rfl

private def trapezoidSubdiagonalNorthOnlyEquiv {k m : ℕ} (hm : 1 ≤ m) (hk : k ≤ m - 1) :
    {P : LatticePath (0, 0) (0, (k : ℤ)) // IsTrapezoidSubdiagonal m P} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨⟨List.replicate k true, by
    ext <;> simp [endPoint_def, List.count_replicate]⟩, fun i hi ↦ by
      simp only [LatticePath.vertex_def, endPoint_def, List.take_replicate, List.count_replicate,
        List.length_replicate] at hi ⊢
      have hmin : min i k = i := _root_.Nat.min_eq_left hi
      simp only [beq_true, ↓reduceIte]
      omega⟩
  left_inv P := by
    apply Subtype.ext
    apply LatticePath.ext
    symm
    have hcf := P.1.count_false
    have hct := P.1.count_true
    have hlen := count_false_add_count_true P.1.steps
    dsimp only at hcf hct
    refine List.eq_replicate_iff.mpr ⟨by omega, fun b hb ↦ ?_⟩
    cases b
    · exfalso
      have hpos : 0 < P.1.steps.count false := List.count_pos_iff.mpr hb
      omega
    · rfl
  right_inv _ := rfl

private lemma isTrapezoidSubdiagonal_split_card {n k m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hk2 : k ≤ n + m - 1) :
    Fintype.card {P : LatticePath (0, 0) ((n : ℤ), (k : ℤ)) // IsTrapezoidSubdiagonal m P} =
      Fintype.card {P : LatticePath (0, 0) (((n - 1 : ℕ) : ℤ), (k : ℤ)) //
        IsTrapezoidSubdiagonal m P} +
      Fintype.card {P : LatticePath (0, 0) ((n : ℤ), ((k - 1 : ℕ) : ℤ)) //
        IsTrapezoidSubdiagonal m P} := by
  let BE : ℤ × ℤ := (((n - 1 : ℕ) : ℤ), (k : ℤ))
  let BN : ℤ × ℤ := ((n : ℤ), ((k - 1 : ℕ) : ℤ))
  let E : ℤ × ℤ := ((n : ℤ), (k : ℤ))
  let sE : LatticePath BE E := ⟨[false], by
    have hcf : [false].count false = 1 := by decide
    have hct : [false].count true = 0 := by decide
    ext <;> simp only [BE, E, endPoint_def, hcf, hct] <;> omega⟩
  let sN : LatticePath BN E := ⟨[true], by
    have hcf : [true].count false = 0 := by decide
    have hct : [true].count true = 1 := by decide
    ext <;> simp only [BN, E, endPoint_def, hcf, hct] <;> omega⟩
  have hendE : E.2 + 1 ≤ E.1 + (m : ℤ) := by
    dsimp only [E]
    omega
  let e : {P : LatticePath (0, 0) E // IsTrapezoidSubdiagonal m P} ≃
      {Q : LatticePath (0, 0) BE // IsTrapezoidSubdiagonal m Q} ⊕
      {Q : LatticePath (0, 0) BN // IsTrapezoidSubdiagonal m Q} :=
    { toFun := fun P ↦
        have hlen_pos : 0 < P.1.steps.length := by
          have h1 := P.1.count_false
          have h2 := P.1.count_true
          have h3 := count_false_add_count_true P.1.steps
          dsimp only [E] at h1 h2
          omega
        let hne := List.ne_nil_of_length_pos hlen_pos
        let q := P.1.steps.dropLast
        let s := P.1.steps.getLast hne
        have hqs : q ++ [s] = P.1.steps := List.dropLast_append_getLast hne
        have hcf : P.1.steps.count false = q.count false + [s].count false := by
          rw [← hqs, List.count_append]
        have hct : P.1.steps.count true = q.count true + [s].count true := by
          rw [← hqs, List.count_append]
        have hPcf := P.1.count_false
        have hPct := P.1.count_true
        if hs : s = false then
          have hqend : endPoint (0, 0) q = BE := by
            rw [hs] at hcf hct
            have hcf0 : [false].count false = 1 := by decide
            have hct0 : [false].count true = 0 := by decide
            rw [hcf0] at hcf
            rw [hct0] at hct
            dsimp only [E] at hPcf hPct
            ext <;> simp only [BE, endPoint_def] <;> omega
          let Q : LatticePath (0, 0) BE := ⟨q, hqend⟩
          have hPeq : Q.append sE = P.1 := by
            apply LatticePath.ext
            simpa [Q, sE, hs] using hqs
          have hQsl : IsTrapezoidSubdiagonal m Q := by
            have hP' := P.2
            rw [← hPeq, isTrapezoidSubdiagonal_append_last m Q sE rfl] at hP'
            exact hP'.1
          Sum.inl ⟨Q, hQsl⟩
        else
          have hs_true : s = true := Bool.eq_true_of_not_eq_false hs
          have hqend : endPoint (0, 0) q = BN := by
            rw [hs_true] at hcf hct
            have hcf0 : [true].count false = 0 := by decide
            have hct0 : [true].count true = 1 := by decide
            rw [hcf0] at hcf
            rw [hct0] at hct
            dsimp only [E] at hPcf hPct
            ext <;> simp only [BN, endPoint_def] <;> omega
          let Q : LatticePath (0, 0) BN := ⟨q, hqend⟩
          have hPeq : Q.append sN = P.1 := by
            apply LatticePath.ext
            simpa [Q, sN, hs_true] using hqs
          have hQsl : IsTrapezoidSubdiagonal m Q := by
            have hP' := P.2
            rw [← hPeq, isTrapezoidSubdiagonal_append_last m Q sN rfl] at hP'
            exact hP'.1
          Sum.inr ⟨Q, hQsl⟩
      invFun := fun
        | Sum.inl Q => ⟨Q.1.append sE,
            (isTrapezoidSubdiagonal_append_last m Q.1 sE rfl).mpr ⟨Q.2, hendE⟩⟩
        | Sum.inr Q => ⟨Q.1.append sN,
            (isTrapezoidSubdiagonal_append_last m Q.1 sN rfl).mpr ⟨Q.2, hendE⟩⟩
      left_inv := fun P ↦ by
        dsimp only
        split_ifs with hs
        · apply Subtype.ext
          apply LatticePath.ext
          rw [LatticePath.append_steps]
          simpa [sE, ← hs] using List.dropLast_append_getLast _
        · have hs_true : P.1.steps.getLast _ = true :=
            Bool.eq_true_of_not_eq_false hs
          apply Subtype.ext
          apply LatticePath.ext
          rw [LatticePath.append_steps]
          simpa [sN, ← hs_true] using List.dropLast_append_getLast _
      right_inv := fun
        | Sum.inl Q => by
          dsimp only
          have hne : (Q.1.append sE).steps ≠ [] := by
            simp [LatticePath.append_steps, sE]
          have hlast : (Q.1.append sE).steps.getLast hne = false := by
            simp [LatticePath.append_steps, sE]
          split_ifs with hs
          · apply congrArg Sum.inl
            apply Subtype.ext
            apply LatticePath.ext
            simp [LatticePath.append_steps, sE]
          · exact absurd hlast hs
        | Sum.inr Q => by
          dsimp only
          have hne : (Q.1.append sN).steps ≠ [] := by
            simp [LatticePath.append_steps, sN]
          have hlast : (Q.1.append sN).steps.getLast hne = true := by
            simp [LatticePath.append_steps, sN]
          split_ifs with hs
          · exact absurd (hlast.symm.trans hs) (by decide)
          · apply congrArg Sum.inr
            apply Subtype.ext
            apply LatticePath.ext
            simp [LatticePath.append_steps, sN] }
  rw [Fintype.card_congr e, Fintype.card_sum]

private lemma card_isTrapezoidSubdiagonal_aux :
    ∀ s n k m : ℕ, n + k = s → 1 ≤ m →
      Fintype.card {P : LatticePath (0, 0) ((n : ℤ), (k : ℤ)) //
        IsTrapezoidSubdiagonal m P} = Nat.catalanTrapezoid n k m := by
  intro s
  induction s with
  | zero =>
    intro n k m hs hm
    obtain rfl : n = 0 := by omega
    obtain rfl : k = 0 := by omega
    change Fintype.card {P : LatticePath (0, 0) (((0 : ℕ) : ℤ), 0) //
      IsTrapezoidSubdiagonal m P} = Nat.catalanTrapezoid 0 0 m
    rw [Fintype.card_congr (trapezoidSubdiagonalEastOnlyEquiv 0 hm), Fintype.card_unit,
      Nat.catalanTrapezoid_zero_right 0 hm]
  | succ s ih =>
    intro n k m hs hm
    by_cases hlt : n + m - 1 < k
    · have hemp := isEmpty_isTrapezoidSubdiagonal_of_lt hm hlt
      rw [Fintype.card_eq_zero, Nat.catalanTrapezoid_eq_zero_of_lt hm hlt]
    · have hle : k ≤ n + m - 1 := _root_.Nat.le_of_not_lt hlt
      rcases _root_.Nat.eq_zero_or_pos k with rfl | hk_pos
      · change Fintype.card {P : LatticePath (0, 0) ((n : ℤ), 0) //
          IsTrapezoidSubdiagonal m P} = Nat.catalanTrapezoid n 0 m
        rw [Fintype.card_congr (trapezoidSubdiagonalEastOnlyEquiv n hm), Fintype.card_unit,
          Nat.catalanTrapezoid_zero_right n hm]
      · rcases _root_.Nat.eq_zero_or_pos n with rfl | hn_pos
        · have hk_le : k ≤ m - 1 := by omega
          change Fintype.card {P : LatticePath (0, 0) (0, (k : ℤ)) //
            IsTrapezoidSubdiagonal m P} = Nat.catalanTrapezoid 0 k m
          rw [Fintype.card_congr (trapezoidSubdiagonalNorthOnlyEquiv hm hk_le), Fintype.card_unit,
            Nat.catalanTrapezoid_zero_left hm hk_le]
        · rw [isTrapezoidSubdiagonal_split_card hm hn_pos hk_pos hle,
            ih (n - 1) k m (by omega) hm, ih n (k - 1) m (by omega) hm,
            ← Nat.catalanTrapezoid_recurrence hm hn_pos hk_pos hle]

/-- **Catalan Trapezoid Lattice-Path Theorem.** For all `n, k, m : ℕ`, the number of order-`m`
trapezoid-subdiagonal East--North lattice paths from `(0, 0)` to `(n, k)` equals
`PaperLib.Nat.catalanTrapezoid n k m`. -/
theorem card_isTrapezoidSubdiagonal (n k m : ℕ) :
    Fintype.card {P : LatticePath (0, 0) ((n : ℤ), (k : ℤ)) //
      IsTrapezoidSubdiagonal m P} = Nat.catalanTrapezoid n k m := by
  rcases _root_.Nat.eq_zero_or_pos m with rfl | hm
  · have := isEmpty_isTrapezoidSubdiagonal_zero ((n : ℤ), (k : ℤ))
    rw [Fintype.card_eq_zero, Nat.catalanTrapezoid_zero_order]
  · exact card_isTrapezoidSubdiagonal_aux (n + k) n k m rfl hm

private lemma count_map_not (s : List Bool) (b : Bool) :
    (s.map Bool.not).count b = s.count (!b) := by
  induction s with
  | nil => simp
  | cons x xs ih => cases x <;> cases b <;> simp [ih]

private lemma reverse_map_not_invol (s : List Bool) :
    (s.reverse.map Bool.not).reverse.map Bool.not = s := by
  simp [List.map_reverse, Function.comp_def]

private lemma endPoint_reverse_map_not {a b : ℕ}
    (P : LatticePath (0, 0) ((a : ℤ), (b : ℤ))) :
    endPoint (0, 0) (P.steps.reverse.map Bool.not) = ((b : ℤ), (a : ℤ)) := by
  have hcf := P.count_false
  have hct := P.count_true
  ext <;> simp only [endPoint_def, count_map_not, Bool.not_false, Bool.not_true,
    List.count_reverse] <;> omega

private lemma vertex_reverse_map_not {a b : ℕ}
    (P : LatticePath (0, 0) ((a : ℤ), (b : ℤ)))
    (Q : LatticePath (0, 0) ((b : ℤ), (a : ℤ)))
    (hPQ : Q.steps = P.steps.reverse.map Bool.not) (j : ℕ) :
    Q.vertex j =
      ((b : ℤ) - (P.vertex (P.steps.length - j)).2,
       (a : ℤ) - (P.vertex (P.steps.length - j)).1) := by
  set i := P.steps.length - j
  have htake : Q.steps.take j = (P.steps.drop i).reverse.map Bool.not := by
    rw [hPQ, ← List.map_take, List.take_reverse]
  have hcf := P.count_false
  have hct := P.count_true
  have hsplit := List.take_append_drop i P.steps
  have hcf_app : P.steps.count false =
      (P.steps.take i).count false + (P.steps.drop i).count false := by
    conv_lhs => rw [← hsplit]
    exact List.count_append
  have hct_app : P.steps.count true =
      (P.steps.take i).count true + (P.steps.drop i).count true := by
    conv_lhs => rw [← hsplit]
    exact List.count_append
  ext <;> simp only [LatticePath.vertex_def, htake, endPoint_def, count_map_not,
    Bool.not_false, Bool.not_true, List.count_reverse] <;> omega

private lemma isSlopeSubdiagonal_reverse_map_not_iff {a b : ℕ} (hab : a ≤ b)
    (P : LatticePath (0, 0) ((a : ℤ), (b : ℤ)))
    (Q : LatticePath (0, 0) ((b : ℤ), (a : ℤ)))
    (hPQ : Q.steps = P.steps.reverse.map Bool.not) :
    IsSlopeSubdiagonal 1 Q ↔ IsTrapezoidSubdiagonal (b - a + 1) P := by
  have hlen : Q.steps.length = P.steps.length := by
    rw [hPQ, List.length_map, List.length_reverse]
  rw [isSlopeSubdiagonal_def, isTrapezoidSubdiagonal_def]
  constructor
  · intro hQ i hi
    set j := P.steps.length - i
    have hQ_j := hQ j (by omega)
    have hv := vertex_reverse_map_not P Q hPQ j
    rw [show P.steps.length - j = i by omega] at hv
    rw [hv] at hQ_j
    dsimp only at hQ_j
    omega
  · intro hP j _hj
    have hv := vertex_reverse_map_not P Q hPQ j
    have hP_i := hP (P.steps.length - j) (_root_.Nat.sub_le _ _)
    rw [hv]
    dsimp only
    omega

/-- Path-reversal equivalence between order-`(b - a + 1)` trapezoid-subdiagonal lattice paths
from `(0, 0)` to `(a, b)` and slope-`1` subdiagonal lattice paths from `(0, 0)` to `(b, a)`
for `a ≤ b`, sending a step sequence `s` to `s.reverse.map Bool.not`. -/
def trapezoidReverseEquivSlopeSubdiagonal {a b : ℕ} (hab : a ≤ b) :
    {P : LatticePath (0, 0) ((a : ℤ), (b : ℤ)) // IsTrapezoidSubdiagonal (b - a + 1) P} ≃
      {Q : LatticePath (0, 0) ((b : ℤ), (a : ℤ)) // IsSlopeSubdiagonal 1 Q} where
  toFun P :=
    let Q : LatticePath (0, 0) ((b : ℤ), (a : ℤ)) :=
      ⟨P.1.steps.reverse.map Bool.not, endPoint_reverse_map_not P.1⟩
    ⟨Q, (isSlopeSubdiagonal_reverse_map_not_iff hab P.1 Q rfl).mpr P.2⟩
  invFun Q :=
    let P : LatticePath (0, 0) ((a : ℤ), (b : ℤ)) :=
      ⟨Q.1.steps.reverse.map Bool.not, endPoint_reverse_map_not Q.1⟩
    ⟨P, (isSlopeSubdiagonal_reverse_map_not_iff hab P Q.1
      (reverse_map_not_invol Q.1.steps).symm).mp Q.2⟩
  left_inv P := Subtype.ext (LatticePath.ext (reverse_map_not_invol P.1.steps))
  right_inv Q := Subtype.ext (LatticePath.ext (reverse_map_not_invol Q.1.steps))

/-- The forward map of `PaperLib.Combinatorics.trapezoidReverseEquivSlopeSubdiagonal` reverses
steps and swaps East and North. -/
@[simp, grind =]
theorem trapezoidReverseEquivSlopeSubdiagonal_apply_steps {a b : ℕ} (hab : a ≤ b)
    (P : {P : LatticePath (0, 0) ((a : ℤ), (b : ℤ)) //
      IsTrapezoidSubdiagonal (b - a + 1) P}) :
    (trapezoidReverseEquivSlopeSubdiagonal hab P).1.steps = P.1.steps.reverse.map Bool.not := by
  rfl

/-- The inverse map of `PaperLib.Combinatorics.trapezoidReverseEquivSlopeSubdiagonal` reverses
steps and swaps East and North. -/
@[simp, grind =]
theorem trapezoidReverseEquivSlopeSubdiagonal_symm_apply_steps {a b : ℕ} (hab : a ≤ b)
    (Q : {Q : LatticePath (0, 0) ((b : ℤ), (a : ℤ)) // IsSlopeSubdiagonal 1 Q}) :
    ((trapezoidReverseEquivSlopeSubdiagonal hab).symm Q).1.steps =
      Q.1.steps.reverse.map Bool.not := by
  rfl

/-- Combining path reversal with the slope-$1$ ballot theorem identifies the boundary-diagonal
path count with `PaperLib.Nat.catalanTriangle b a`. -/
theorem card_isTrapezoidSubdiagonal_eq_catalanTriangle {a b : ℕ} (hab : a ≤ b) :
    Fintype.card {P : LatticePath (0, 0) ((a : ℤ), (b : ℤ)) //
      IsTrapezoidSubdiagonal (b - a + 1) P} = Nat.catalanTriangle b a := by
  rw [Fintype.card_congr (trapezoidReverseEquivSlopeSubdiagonal hab),
    card_isSlopeSubdiagonal_one hab]

/-! ### Concrete Evaluation and Path Witnesses -/

/-- Concrete evaluation witness: `PaperLib.Nat.catalanTrapezoid 3 4 3 = 28`. -/
theorem catalanTrapezoid_three_four_three : Nat.catalanTrapezoid 3 4 3 = 28 := by
  rw [Nat.catalanTrapezoid_of_le (by decide) (by decide) (by decide)]
  decide

/-- Concrete evaluation witness: `PaperLib.Nat.catalanTrapezoid 4 4 3 = 62`. -/
theorem catalanTrapezoid_four_four_three : Nat.catalanTrapezoid 4 4 3 = 62 := by
  rw [Nat.catalanTrapezoid_of_le (by decide) (by decide) (by decide)]
  decide

/-- Concrete evaluation witness: `PaperLib.Nat.catalanTrapezoid 2 4 3 = 9`. -/
theorem catalanTrapezoid_two_four_three : Nat.catalanTrapezoid 2 4 3 = 9 := by
  rw [Nat.catalanTrapezoid_of_le (by decide) (by decide) (by decide)]
  decide

/-- Concrete positive path witness: `N, N, E, N, E, N` from `(0, 0)` to `(2, 4)` satisfies
`IsTrapezoidSubdiagonal 3`. -/
theorem exists_isTrapezoidSubdiagonal_two_four_three :
    ∃ P : LatticePath (0, 0) (((2 : ℕ) : ℤ), ((4 : ℕ) : ℤ)),
      IsTrapezoidSubdiagonal 3 P :=
  ⟨⟨[true, true, false, true, false, true], by decide⟩, by
    rw [isTrapezoidSubdiagonal_def]
    decide⟩

/-- Concrete negative path witness: `N, N, E` from `(0, 0)` to `(1, 2)` fails
`IsTrapezoidSubdiagonal 2` because its intermediate vertex `(0, 2)` lies above `y = x + 1`. -/
theorem exists_not_isTrapezoidSubdiagonal_one_two_two :
    ∃ P : LatticePath (0, 0) (((1 : ℕ) : ℤ), ((2 : ℕ) : ℤ)),
      ¬ IsTrapezoidSubdiagonal 2 P := by
  refine ⟨⟨[true, true, false], by decide⟩, ?_⟩
  rw [isTrapezoidSubdiagonal_def]
  decide

end PaperLib.Combinatorics

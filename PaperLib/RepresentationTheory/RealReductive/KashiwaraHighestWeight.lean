module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Highest-Weight Howe Duality and the Kashiwara-Vergne Lowest K-Type Bijection

For `p ≥ 1` and `r ≥ 2`, the metaplectic oscillator representation of `(U(p), U(r, r))` decomposes
without multiplicity into irreducible summands `σ_λ ⊗ L(τ_{p, r}(λ))` (Kashiwara-Vergne 1978,
Theorems 6.3 and 7.2, and Howe 1989, Theorem 2 and Section 4), pairing dominant `U(p)` weights of
Young depths `k⁺ ≤ r` and `k⁻ ≤ r` bijectively with unitary highest-weight modules of `U(r, r)` and
mapping `λ = 0` to the parallel weight-`p` Siegel-Weil point `s₀ = (p - r) / 2`.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.KashiwaraHighestWeight

/-! ### Dominant `U(p)` staircases, contragredient duality, and bipartite Young depths -/

/-- A highest-weight tuple `lam : Fin p → ℤ` of `U(p)` is dominant when it is weakly decreasing. -/
def IsDominantWeight {p : ℕ} (lam : Fin p → ℤ) : Prop := Antitone lam

/-- Decidability of dominance for integer highest-weight tuples on `Fin p`. -/
scoped instance instDominantDec {p : ℕ} (lam : Fin p → ℤ) : Decidable (IsDominantWeight lam) :=
  inferInstanceAs (Decidable (Antitone lam))

/-- Contragredient highest-weight involution `i ↦ -lam i.rev` on `Fin p → ℤ`. -/
def dualStaircase {p : ℕ} (lam : Fin p → ℤ) : Fin p → ℤ := fun i => -lam i.rev

/-- Unfolding equivalence for `IsDominantWeight`. -/
@[scoped simp] theorem isDominantWeight_iff {p : ℕ} (lam : Fin p → ℤ) :
    IsDominantWeight lam ↔ Antitone lam := Iff.rfl

/-- The trivial `U(p)` highest weight `0` is dominant for every rank `p`. -/
theorem isDominantWeight_zero (p : ℕ) : IsDominantWeight (0 : Fin p → ℤ) := fun _ _ _ => le_rfl

/-- Coordinate evaluation of `dualStaircase`. -/
@[scoped simp] theorem dualStaircase_apply {p : ℕ} (lam : Fin p → ℤ) (i : Fin p) :
    dualStaircase lam i = -lam i.rev := rfl

/-- The contragredient of the zero staircase is zero. -/
@[scoped simp] theorem dualStaircase_zero (p : ℕ) : dualStaircase (0 : Fin p → ℤ) = 0 :=
  funext fun _ => by simp [dualStaircase]

/-- The contragredient map `dualStaircase` is an involution. -/
theorem dualStaircase_involutive {p : ℕ} (lam : Fin p → ℤ) :
    dualStaircase (dualStaircase lam) = lam :=
  funext fun _ => by simp [dualStaircase, Fin.rev_rev]

/-- Contragredient duality preserves `U(p)` dominance. -/
theorem isDominantWeight_dual_iff {p : ℕ} (lam : Fin p → ℤ) :
    IsDominantWeight (dualStaircase lam) ↔ IsDominantWeight lam :=
  ⟨fun h _ _ hij => by simpa [dualStaircase_apply, Fin.rev_rev] using h (Fin.rev_le_rev.mpr hij),
    fun h _ _ hij => by simpa [dualStaircase_apply] using h (Fin.rev_le_rev.mpr hij)⟩

/-- Subset of indices where `lam : Fin p → ℤ` is strictly positive. -/
def posIndices {p : ℕ} (lam : Fin p → ℤ) : Finset (Fin p) := Finset.univ.filter (fun i => 0 < lam i)

/-- Subset of indices where `lam : Fin p → ℤ` is strictly negative. -/
def negIndices {p : ℕ} (lam : Fin p → ℤ) : Finset (Fin p) := Finset.univ.filter (fun i => lam i < 0)

/-- Positive Young depth `k⁺(lam)` of a `U(p)` weight `lam`. -/
def posDepthOf {p : ℕ} (lam : Fin p → ℤ) : ℕ := (posIndices lam).card

/-- Negative Young depth `k⁻(lam)` of a `U(p)` weight `lam`. -/
def negDepthOf {p : ℕ} (lam : Fin p → ℤ) : ℕ := (negIndices lam).card

/-- Membership characterization for `posIndices`. -/
@[scoped simp] theorem mem_posIndices_iff {p : ℕ} {lam : Fin p → ℤ} {i : Fin p} :
    i ∈ posIndices lam ↔ 0 < lam i := by simp [posIndices]

/-- Membership characterization for `negIndices`. -/
@[scoped simp] theorem mem_negIndices_iff {p : ℕ} {lam : Fin p → ℤ} {i : Fin p} :
    i ∈ negIndices lam ↔ lam i < 0 := by simp [negIndices]

/-- The zero staircase has positive Young depth `0`. -/
@[scoped simp] theorem posDepthOf_zero (p : ℕ) : posDepthOf (0 : Fin p → ℤ) = 0 := by
  simp [posDepthOf, posIndices]

/-- The zero staircase has negative Young depth `0`. -/
@[scoped simp] theorem negDepthOf_zero (p : ℕ) : negDepthOf (0 : Fin p → ℤ) = 0 := by
  simp [negDepthOf, negIndices]

/-- Positive and negative support index sets of any `lam : Fin p → ℤ` are disjoint. -/
theorem posIndices_disjoint_neg {p : ℕ} (lam : Fin p → ℤ) :
    Disjoint (posIndices lam) (negIndices lam) :=
  Finset.disjoint_left.mpr fun _ hip hin =>
    lt_irrefl (0 : ℤ) ((mem_posIndices_iff.mp hip).trans (mem_negIndices_iff.mp hin))

/-- Compact-rank capacity bound `k⁺(lam) + k⁻(lam) ≤ p` for any `lam : Fin p → ℤ`. -/
theorem posDepthOf_add_negDepthOf_le {p : ℕ} (lam : Fin p → ℤ) :
    posDepthOf lam + negDepthOf lam ≤ p := by
  unfold posDepthOf negDepthOf
  rw [← Finset.card_union_of_disjoint (posIndices_disjoint_neg lam)]
  simpa using Finset.card_le_univ (posIndices lam ∪ negIndices lam)

/-- Contragredient duality interchanges positive and negative Young depths. -/
theorem depths_dualStaircase {p : ℕ} (lam : Fin p → ℤ) :
    posDepthOf (dualStaircase lam) = negDepthOf lam ∧
      negDepthOf (dualStaircase lam) = posDepthOf lam := by
  have hbij : ∀ mu : Fin p → ℤ, posDepthOf (dualStaircase mu) = negDepthOf mu := fun mu =>
    Finset.card_bijective Fin.rev Fin.rev_involutive.bijective (fun _ => by simp [dualStaircase])
  exact ⟨hbij lam, by simpa [dualStaircase_involutive] using (hbij (dualStaircase lam)).symm⟩

/-- Extracted `r`-padded positive Young diagram row lengths of `lam : Fin p → ℤ`. -/
def posRow (r : ℕ) {p : ℕ} (lam : Fin p → ℤ) (j : Fin r) : ℕ :=
  if h : (j : ℕ) < p then if 0 < lam ⟨j, h⟩ then (lam ⟨j, h⟩).natAbs else 0 else 0

/-- Extracted `r`-padded negative Young diagram row lengths of `lam : Fin p → ℤ`. -/
def negRow (r : ℕ) {p : ℕ} (lam : Fin p → ℤ) (j : Fin r) : ℕ :=
  if h : (j : ℕ) < p then
    if lam (⟨j, h⟩ : Fin p).rev < 0 then (-lam (⟨j, h⟩ : Fin p).rev).natAbs else 0
  else 0

/-- Positive padded Young rows of `0` vanish identically. -/
@[scoped simp] theorem posRow_zero (p r : ℕ) : posRow r (0 : Fin p → ℤ) = 0 :=
  funext fun _ => by simp [posRow]

/-- Negative padded Young rows of `0` vanish identically. -/
@[scoped simp] theorem negRow_zero (p r : ℕ) : negRow r (0 : Fin p → ℤ) = 0 :=
  funext fun _ => by simp [negRow]

/-- Contragredient duality interchanges `posRow` and `negRow`. -/
theorem rows_dualStaircase (r : ℕ) {p : ℕ} (lam : Fin p → ℤ) :
    posRow r (dualStaircase lam) = negRow r lam ∧
      negRow r (dualStaircase lam) = posRow r lam := by
  have hswap : ∀ mu : Fin p → ℤ, posRow r (dualStaircase mu) = negRow r mu := fun mu => by
    ext j
    by_cases hj : (j : ℕ) < p
    · simp [posRow, negRow, hj, dualStaircase_apply]
    · simp [posRow, negRow, hj]
  exact ⟨hswap lam, by simpa [dualStaircase_involutive] using (hswap (dualStaircase lam)).symm⟩

/-- Helper characterizing positive entries of an antitone integer tuple via prefix cardinality. -/
private theorem antitone_pos_iff_lt_card {n : ℕ} {u : Fin n → ℤ} (hu : Antitone u) (i : Fin n) :
    0 < u i ↔ (i : ℕ) < (Finset.univ.filter (fun k : Fin n => 0 < u k)).card := by
  refine ⟨fun hpos => ?_, fun hlt => by_contra fun hnp => ?_⟩
  · have hc := Finset.card_le_card (s := Finset.Iic i) fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_lt_of_le hpos (hu (Finset.mem_Iic.mp hk))⟩
    rw [Fin.card_Iic] at hc
    omega
  · have hc := Finset.card_le_card (s := Finset.univ.filter (fun k : Fin n => 0 < u k))
      (t := Finset.Iio i) fun k hk => Finset.mem_Iio.mpr <| by_contra fun hki => by
        have hkpos := (Finset.mem_filter.mp hk).2
        have huk := le_trans (hu (not_lt.mp hki)) (not_lt.mp hnp)
        omega
    rw [Fin.card_Iio] at hc
    omega

/-- For dominant `lam`, `0 < lam i` holds iff `i < posDepthOf lam`. -/
theorem posDepth_lt_iff_of_dominant {p : ℕ} {lam : Fin p → ℤ}
    (hdom : IsDominantWeight lam) (i : Fin p) :
    0 < lam i ↔ (i : ℕ) < posDepthOf lam := antitone_pos_iff_lt_card hdom i

/-- For dominant `lam`, `lam i < 0` holds iff `i.rev < negDepthOf lam`. -/
theorem negDepth_lt_iff_of_dominant {p : ℕ} {lam : Fin p → ℤ}
    (hdom : IsDominantWeight lam) (i : Fin p) :
    lam i < 0 ↔ (i.rev : ℕ) < negDepthOf lam := by
  have hpos := posDepth_lt_iff_of_dominant ((isDominantWeight_dual_iff lam).mpr hdom) i.rev
  rw [(depths_dualStaircase lam).1] at hpos
  simpa [dualStaircase, Fin.rev_rev] using hpos

/-- For dominant `lam`, the extracted positive Young diagram `posRow r lam` is antitone. -/
theorem posRow_antitone (r : ℕ) {p : ℕ} {lam : Fin p → ℤ}
    (hdom : IsDominantWeight lam) : Antitone (posRow r lam) := by
  intro i j hij
  unfold posRow
  have hij_nat : (i : ℕ) ≤ (j : ℕ) := hij
  by_cases hj : (j : ℕ) < p
  · have hi : (i : ℕ) < p := lt_of_le_of_lt hij_nat hj
    simp only [hj, hi, ↓reduceDIte]
    have hle : lam ⟨j, hj⟩ ≤ lam ⟨i, hi⟩ := hdom hij_nat
    by_cases hpj : 0 < lam ⟨j, hj⟩
    · have hpi : 0 < lam ⟨i, hi⟩ := lt_of_lt_of_le hpj hle
      simp only [hpj, hpi, ↓reduceIte]
      omega
    · simp only [hpj, ↓reduceIte, Nat.zero_le]
  · simp only [hj, ↓reduceDIte, Nat.zero_le]

/-- For dominant `lam`, the extracted negative Young diagram `negRow r lam` is antitone. -/
theorem negRow_antitone (r : ℕ) {p : ℕ} {lam : Fin p → ℤ}
    (hdom : IsDominantWeight lam) : Antitone (negRow r lam) := by
  rw [← (rows_dualStaircase r lam).1]
  exact posRow_antitone r ((isDominantWeight_dual_iff lam).mpr hdom)

/-- Under `k ≤ r` and `posDepthOf lam ≤ k`, at least `r - k` entries of `posRow r lam` vanish. -/
theorem padded_zero_posRow_card {p r k : ℕ} {lam : Fin p → ℤ}
    (hk : k ≤ r) (hdom : IsDominantWeight lam) (hdepth : posDepthOf lam ≤ k) :
    r - k ≤ (Finset.univ.filter (fun j : Fin r => posRow r lam j = 0)).card := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hkr
  · simp
  · have hsub : Finset.Ici (⟨k, hkr⟩ : Fin r) ⊆
        Finset.univ.filter (fun j : Fin r => posRow r lam j = 0) := fun j hj => by
      have hkj : k ≤ (j : ℕ) := Fin.le_def.mp (Finset.mem_Ici.mp hj)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      unfold posRow
      split_ifs with hjp hpos
      · have hlt : (j : ℕ) < posDepthOf lam := (posDepth_lt_iff_of_dominant hdom ⟨j, hjp⟩).mp hpos
        omega
      · rfl
      · rfl
    have hc := Finset.card_le_card hsub
    rwa [Fin.card_Ici] at hc

/-- Under `k ≤ r` and `negDepthOf lam ≤ k`, at least `r - k` entries of `negRow r lam` vanish. -/
theorem padded_zero_negRow_card {p r k : ℕ} {lam : Fin p → ℤ}
    (hk : k ≤ r) (hdom : IsDominantWeight lam) (hdepth : negDepthOf lam ≤ k) :
    r - k ≤ (Finset.univ.filter (fun j : Fin r => negRow r lam j = 0)).card := by
  have hd : posDepthOf (dualStaircase lam) ≤ k := (depths_dualStaircase lam).1.trans_le hdepth
  have hpos := padded_zero_posRow_card hk ((isDominantWeight_dual_iff lam).mpr hdom) hd
  rwa [(rows_dualStaircase r lam).1] at hpos

/-- Coordinatewise reconstruction of any dominant `U(p)` staircase of depths `k⁺ ≤ r, k⁻ ≤ r`. -/
theorem staircase_reconstruct {p r : ℕ} {lam : Fin p → ℤ}
    (hdom : IsDominantWeight lam) (hpos : posDepthOf lam ≤ r) (hneg : negDepthOf lam ≤ r)
    (a : Fin p) :
    lam a =
      (if ha : (a : ℕ) < r then (posRow r lam ⟨a, ha⟩ : ℤ) else 0) -
        (if hb : (a.rev : ℕ) < r then (negRow r lam ⟨a.rev, hb⟩ : ℤ) else 0) := by
  have h_eq_a : (⟨(a.rev : ℕ), a.rev.isLt⟩ : Fin p).rev = a := by rw [Fin.eta, Fin.rev_rev]
  have hp0 : ¬ 0 < lam a → (if ha : (a : ℕ) < r then (posRow r lam ⟨a, ha⟩ : ℤ) else 0) = 0 := by
    intro hnp
    by_cases ha : (a : ℕ) < r
    · simp only [ha, ↓reduceDIte, posRow, a.isLt, Fin.eta, hnp, ↓reduceIte, Nat.cast_zero]
    · simp only [ha, ↓reduceDIte]
  have hn0 : ¬ lam a < 0 →
      (if hb : (a.rev : ℕ) < r then (negRow r lam ⟨a.rev, hb⟩ : ℤ) else 0) = 0 := by
    intro hnn
    by_cases hb : (a.rev : ℕ) < r
    · simp only [hb, ↓reduceDIte, negRow, a.rev.isLt, h_eq_a, hnn, ↓reduceIte, Nat.cast_zero]
    · simp only [hb, ↓reduceDIte]
  rcases lt_trichotomy (lam a) 0 with hlt | heq | hgt
  · have hbrev : (a.rev : ℕ) < r :=
      lt_of_lt_of_le ((negDepth_lt_iff_of_dominant hdom a).mp hlt) hneg
    have hneg_part : (negRow r lam ⟨a.rev, hbrev⟩ : ℤ) = -lam a := by
      simp only [negRow, a.rev.isLt, ↓reduceDIte, h_eq_a, hlt, ↓reduceIte]
      omega
    simp only [hp0 (by omega), hbrev, ↓reduceDIte, hneg_part]
    ring
  · rw [heq, hp0 (by omega), hn0 (by omega)]
    ring
  · have ha_lt : (a : ℕ) < r :=
      lt_of_lt_of_le ((posDepth_lt_iff_of_dominant hdom a).mp hgt) hpos
    have hpos_part : (posRow r lam ⟨a, ha_lt⟩ : ℤ) = lam a := by
      simp only [posRow, a.isLt, ↓reduceDIte, Fin.eta, hgt, ↓reduceIte]
      omega
    simp only [ha_lt, ↓reduceDIte, hpos_part, hn0 (by omega)]
    ring

/-! ### Weyl Vandermonde dimension formula, positivity, and monotonicity -/

/-- `ρ`-shifted coordinate `lam i + i.rev` of a `U(p)` highest weight `lam`. -/
def shiftedCoord {p : ℕ} (lam : Fin p → ℤ) (i : Fin p) : ℤ := lam i + (i.rev : ℤ)

/-- Set of positive root index pairs `(i, j)` with `i < j` in `Fin p`. -/
def posRootPairs (p : ℕ) : Finset (Fin p × Fin p) := Finset.univ.filter (fun ij => ij.1 < ij.2)

/-- Vandermonde Weyl numerator `∏_{i < j} (shiftedCoord lam i - shiftedCoord lam j)` in `ℤ`. -/
def weylNumer {p : ℕ} (lam : Fin p → ℤ) : ℤ :=
  ∏ ij ∈ posRootPairs p, (shiftedCoord lam ij.1 - shiftedCoord lam ij.2)

/-- Vandermonde Weyl denominator `∏_{i < j} (i.rev - j.rev)` in `ℤ`. -/
def weylDenom (p : ℕ) : ℤ := ∏ ij ∈ posRootPairs p, ((ij.1.rev : ℤ) - (ij.2.rev : ℤ))

/-- Regularity of `shiftedCoord lam` across all positive root pairs of `U(p)`. -/
def IsRegularWeight {p : ℕ} (lam : Fin p → ℤ) : Prop :=
  ∀ ij ∈ posRootPairs p, shiftedCoord lam ij.1 ≠ shiftedCoord lam ij.2

/-- Simp evaluation of `shiftedCoord`. -/
@[scoped simp] theorem shiftedCoord_apply {p : ℕ} (lam : Fin p → ℤ) (i : Fin p) :
    shiftedCoord lam i = lam i + (i.rev : ℤ) := rfl

/-- Helper lower bound on root differences of `shiftedCoord` for dominant weights. -/
private theorem root_diff_ge_denom {p : ℕ} {lam : Fin p → ℤ} (hdom : IsDominantWeight lam)
    {ij : Fin p × Fin p} (hij : ij ∈ posRootPairs p) :
    1 ≤ (ij.1.rev : ℤ) - (ij.2.rev : ℤ) ∧
      (ij.1.rev : ℤ) - (ij.2.rev : ℤ) ≤ shiftedCoord lam ij.1 - shiftedCoord lam ij.2 := by
  have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
  have hrev_nat : (ij.2.rev : ℕ) < (ij.1.rev : ℕ) := Fin.rev_lt_rev.mpr hlt
  have hlam_le : lam ij.2 ≤ lam ij.1 := hdom (le_of_lt hlt)
  simp only [shiftedCoord_apply]
  omega

/-- Every dominant `U(p)` weight is `ρ`-regular. -/
theorem isRegularWeight_of_dominant {p : ℕ} {lam : Fin p → ℤ}
    (hdom : IsDominantWeight lam) : IsRegularWeight lam := fun _ hij => by
  have h := root_diff_ge_denom hdom hij
  omega

/-- Nonvanishing of `weylNumer lam` is equivalent to `IsRegularWeight lam`. -/
theorem weylNumer_ne_zero_iff {p : ℕ} (lam : Fin p → ℤ) :
    weylNumer lam ≠ 0 ↔ IsRegularWeight lam := by
  unfold weylNumer IsRegularWeight
  rw [Finset.prod_ne_zero_iff]
  exact ⟨fun h ij hij heq => h ij hij (sub_eq_zero.mpr heq),
    fun h ij hij hsub => h ij hij (sub_eq_zero.mp hsub)⟩

/-- The Weyl denominator `weylDenom p` is strictly positive for every rank `p`. -/
theorem weylDenom_pos (p : ℕ) : 0 < weylDenom p :=
  Finset.prod_pos fun _ hij => by
    have h := (root_diff_ge_denom (isDominantWeight_zero p) hij).1
    omega

/-- At the trivial weight `0`, `weylNumer 0` equals `weylDenom p`. -/
@[scoped simp] theorem weylNumer_zero (p : ℕ) : weylNumer (0 : Fin p → ℤ) = weylDenom p :=
  Finset.prod_congr rfl (fun _ _ => by simp [shiftedCoord])

/-- For every dominant weight `lam`, `weylNumer lam` is strictly positive. -/
theorem weylNumer_pos_of_dominant {p : ℕ} {lam : Fin p → ℤ}
    (hdom : IsDominantWeight lam) : 0 < weylNumer lam :=
  Finset.prod_pos fun _ hij => by
    have h := root_diff_ge_denom hdom hij
    omega

/-- Helper product monotonicity for nonnegative integer factors on a `Finset`. -/
private theorem int_prod_le_prod {α : Type*} (s : Finset α) (f g : α → ℤ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
        (fun x hx => hg x (Finset.mem_insert_of_mem hx))
        (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
      (hg a (Finset.mem_insert_self a t))

/-- Every dominant `U(p)` weight satisfies `weylDenom p ≤ weylNumer lam`. -/
theorem weylDenom_le_weylNumer {p : ℕ} {lam : Fin p → ℤ}
    (hdom : IsDominantWeight lam) : weylDenom p ≤ weylNumer lam :=
  int_prod_le_prod (posRootPairs p) _ _
    (fun _ hij => by have h := (root_diff_ge_denom hdom hij).1
                     omega)
    (fun _ hij => by have h := root_diff_ge_denom hdom hij
                     omega)
    (fun _ hij => (root_diff_ge_denom hdom hij).2)

/-- Determinant character twists `lam i + c` leave `weylNumer` invariant. -/
theorem weylNumer_add_const {p : ℕ} (lam : Fin p → ℤ) (c : ℤ) :
    weylNumer (fun i => lam i + c) = weylNumer lam :=
  Finset.prod_congr rfl fun _ _ => by
    simp only [shiftedCoord_apply]
    ring

/-- Contragredient duality `dualStaircase` leaves `weylNumer` invariant. -/
theorem weylNumer_dualStaircase {p : ℕ} (lam : Fin p → ℤ) :
    weylNumer (dualStaircase lam) = weylNumer lam := by
  unfold weylNumer
  let sw : Fin p × Fin p → Fin p × Fin p := fun ij => (ij.2.rev, ij.1.rev)
  have hmaps : ∀ ij ∈ posRootPairs p, sw ij ∈ posRootPairs p := fun ij hij => by
    simp only [posRootPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
    exact Fin.rev_lt_rev.mpr hij
  refine Finset.prod_bij (fun ij _ => sw ij) hmaps
    (fun _ _ _ _ hxy => Prod.ext (Fin.rev_injective (congrArg Prod.snd hxy))
      (Fin.rev_injective (congrArg Prod.fst hxy)))
    (fun b hb => ⟨sw b, hmaps b hb, by simp [sw, Fin.rev_rev]⟩) (fun ij hij => ?_)
  have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
  simp only [sw, shiftedCoord_apply, dualStaircase_apply, Fin.rev_rev]
  have hrev1 := Fin.val_rev ij.1
  have hrev2 := Fin.val_rev ij.2
  have hi1 : (ij.1 : ℕ) < p := ij.1.isLt
  have hi2 : (ij.2 : ℕ) < p := ij.2.isLt
  omega

/-- Root-gap monotonicity of `weylNumer` on dominant `U(p)` weights. -/
theorem weylNumer_mono_of_diff_le {p : ℕ} {lam mu : Fin p → ℤ}
    (hlam : IsDominantWeight lam) (hmu : IsDominantWeight mu)
    (hdiff : ∀ i j : Fin p, i < j → lam i - lam j ≤ mu i - mu j) :
    weylNumer lam ≤ weylNumer mu :=
  int_prod_le_prod (posRootPairs p) _ _
    (fun _ hij => by have h := root_diff_ge_denom hlam hij
                     omega)
    (fun _ hij => by have h := root_diff_ge_denom hmu hij
                     omega)
    (fun ij hij => by
      have hd := hdiff ij.1 ij.2 (Finset.mem_filter.mp hij).2
      simp only [shiftedCoord_apply]
      linarith)

/-- Strict root-gap monotonicity of `weylNumer` on dominant `U(p)` weights. -/
theorem weylNumer_strict_mono {p : ℕ} {lam mu : Fin p → ℤ}
    (hlam : IsDominantWeight lam) (hmu : IsDominantWeight mu)
    (hdiff : ∀ i j : Fin p, i < j → lam i - lam j ≤ mu i - mu j)
    (hstrict : ∃ i j : Fin p, i < j ∧ lam i - lam j < mu i - mu j) :
    weylNumer lam < weylNumer mu := by
  classical
  obtain ⟨i₀, j₀, hij₀, hlt₀⟩ := hstrict
  have hmem₀ : (i₀, j₀) ∈ posRootPairs p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij₀⟩
  have hpos : ∀ {ν : Fin p → ℤ}, IsDominantWeight ν → ∀ x ∈ posRootPairs p,
      0 < shiftedCoord ν x.1 - shiftedCoord ν x.2 := fun hν x hx =>
    lt_of_lt_of_le zero_lt_one (le_trans (root_diff_ge_denom hν hx).1 (root_diff_ge_denom hν hx).2)
  unfold weylNumer
  rw [← Finset.mul_prod_erase (posRootPairs p) _ hmem₀,
    ← Finset.mul_prod_erase (posRootPairs p) _ hmem₀]
  have herase_le := int_prod_le_prod ((posRootPairs p).erase (i₀, j₀)) _ _
    (fun x hx => le_of_lt (hpos hlam x (Finset.mem_of_mem_erase hx)))
    (fun x hx => le_of_lt (hpos hmu x (Finset.mem_of_mem_erase hx)))
    (fun x hx => by
      have hd := hdiff x.1 x.2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
      linarith [shiftedCoord_apply lam x.1, shiftedCoord_apply lam x.2,
        shiftedCoord_apply mu x.1, shiftedCoord_apply mu x.2])
  have hpos_erase := Finset.prod_pos (s := (posRootPairs p).erase (i₀, j₀))
    fun x hx => hpos hlam x (Finset.mem_of_mem_erase hx)
  have h_i0_lt : shiftedCoord lam i₀ - shiftedCoord lam j₀ <
      shiftedCoord mu i₀ - shiftedCoord mu j₀ := by
    simp only [shiftedCoord_apply]
    linarith
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h_i0_lt hpos_erase)
    (mul_le_mul_of_nonneg_left herase_le (le_of_lt (hpos hmu _ hmem₀)))

/-- Unique rational Weyl dimension `d ≥ 1` solving `weylDenom p * d = weylNumer lam`. -/
theorem exists_unique_weyl_dim {p : ℕ} {lam : Fin p → ℤ}
    (hdom : IsDominantWeight lam) :
    ∃! d : ℚ, (weylDenom p : ℚ) * d = (weylNumer lam : ℚ) ∧ 1 ≤ d := by
  have hd_pos : (0 : ℚ) < (weylDenom p : ℚ) := by exact_mod_cast weylDenom_pos p
  have hd_ne : (weylDenom p : ℚ) ≠ 0 := ne_of_gt hd_pos
  have hle : (weylDenom p : ℚ) ≤ (weylNumer lam : ℚ) := by
    exact_mod_cast weylDenom_le_weylNumer hdom
  refine ⟨(weylNumer lam : ℚ) / (weylDenom p : ℚ),
    ⟨mul_div_cancel₀ _ hd_ne, (one_le_div hd_pos).mpr hle⟩, fun y hy => ?_⟩
  rw [← mul_div_cancel_left₀ y hd_ne, hy.1]

/-- Explicit cubic expansion of `weylNumer` on `Fin 3 → ℤ`. -/
private theorem weylNumer_fin3_eq (lam : Fin 3 → ℤ) :
    weylNumer lam = (lam 0 - lam 1 + 1) * (lam 0 - lam 2 + 2) * (lam 1 - lam 2 + 1) := by
  unfold weylNumer posRootPairs
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three, Fin.isValue, shiftedCoord_apply]
  change (1 * (lam 0 + 2 - (lam 1 + 1)) * (lam 0 + 2 - (lam 2 + 0))) *
      (1 * 1 * (lam 1 + 1 - (lam 2 + 0))) * (1 * 1 * 1) = _
  ring

/-- At rank `p = 3`, `weylNumer lam` is always even (`weylDenom 3 = 2` divides the product). -/
theorem rank3_weylNumer_even (lam : Fin 3 → ℤ) : Even (weylNumer lam) := by
  rw [weylNumer_fin3_eq]
  set a : ℤ := lam 0 - lam 1 + 1
  set b : ℤ := lam 1 - lam 2 + 1
  have hsum : lam 0 - lam 2 + 2 = a + b := by
    dsimp [a, b]
    ring
  rw [hsum]
  rcases Int.even_or_odd a with ha | ha
  · exact Even.mul_right (Even.mul_right ha (a + b)) b
  · rcases Int.even_or_odd b with hb | hb
    · exact Even.mul_left hb (a * (a + b))
    · exact Even.mul_right (Even.mul_left (ha.add_odd hb) a) b

/-! ### Bipartite staircases, doubled lowest `K`-weights, and admissible gluing -/

/-- Structured bipartite `U(p)` staircase paired with `r`-padded Young diagrams and depths. -/
@[scoped ext]
structure BipartiteStaircase (p r : ℕ) where
  /-- Underlying `U(p)` highest-weight staircase in `ℤ^p`. -/
  staircase : Fin p → ℤ
  /-- Padded positive Young partition in `ℕ^r`. -/
  posPart : Fin r → ℕ
  /-- Padded negative Young partition in `ℕ^r`. -/
  negPart : Fin r → ℕ
  /-- Number of strictly positive coordinates of `staircase`. -/
  posDepth : ℕ
  /-- Number of strictly negative coordinates of `staircase`. -/
  negDepth : ℕ

/-- Rank and depth bounds `1 ≤ p`, `2 ≤ r`, `k⁺ ≤ r`, and `k⁻ ≤ r` on `BipartiteStaircase p r`. -/
def IsDepthBounded {p r : ℕ} (D : BipartiteStaircase p r) : Prop :=
  1 ≤ p ∧ 2 ≤ r ∧ D.posDepth ≤ r ∧ D.negDepth ≤ r

/-- Consistency of `(posPart, negPart, posDepth, negDepth)` with `D.staircase`. -/
def IsDiagramAligned {p r : ℕ} (D : BipartiteStaircase p r) : Prop :=
  D.posPart = posRow r D.staircase ∧ D.negPart = negRow r D.staircase ∧
    D.posDepth = posDepthOf D.staircase ∧ D.negDepth = negDepthOf D.staircase

/-- Full Kashiwara-Vergne structural predicate for a dominant bipartite `U(p)` staircase. -/
def IsBipartiteStaircase {p r : ℕ} (D : BipartiteStaircase p r) : Prop :=
  IsDepthBounded D ∧ IsDominantWeight D.staircase ∧ IsDiagramAligned D

/-- Doubled lowest `(U(r) × U(r))`-weight `2τ = (2τ⁺, 2τ⁻)` of an oscillator module of `U(r, r)`. -/
@[scoped ext]
structure BipartiteWeight (r : ℕ) where
  /-- Doubled first-block lowest `U(r)` weight `2τ⁺ ∈ ℤ^r`. -/
  holoDoubled : Fin r → ℤ
  /-- Doubled second-block lowest `U(r)` weight `2τ⁻ ∈ ℤ^r`. -/
  antiDoubled : Fin r → ℤ
  /-- Compact unitary rank `p` determining the metaplectic shift `p / 2`. -/
  compactRank : ℕ
  /-- Doubled Kudla-Rallis Siegel-Weil parameter `2 s₀ = p - r`. -/
  doubledShift : ℤ

/-- Metaplectic parity and vacuum lower bound `p ≤ 2τ^±_j` with `2τ^±_j - p` even. -/
def IsMetaplecticWeight {r : ℕ} (W : BipartiteWeight r) : Prop :=
  ∀ j : Fin r,
    Even (W.holoDoubled j - (W.compactRank : ℤ)) ∧
      Even (W.antiDoubled j - (W.compactRank : ℤ)) ∧
      (W.compactRank : ℤ) ≤ W.holoDoubled j ∧ (W.compactRank : ℤ) ≤ W.antiDoubled j

/-- Dominance, rank-shift consistency, and metaplectic parity for `W : BipartiteWeight r`. -/
def IsUnitaryWeight {r : ℕ} (W : BipartiteWeight r) : Prop :=
  1 ≤ W.compactRank ∧ 2 ≤ r ∧ W.doubledShift = (W.compactRank : ℤ) - (r : ℤ) ∧
    Antitone (fun j => (W.holoDoubled j, W.antiDoubled j)) ∧ IsMetaplecticWeight W

/-- Support index set `{j : Fin r | 0 < mu j}` of a partition `mu : Fin r → ℕ`. -/
def suppIndices {r : ℕ} (mu : Fin r → ℕ) : Finset (Fin r) := Finset.univ.filter (fun j => 0 < mu j)

/-- Support depth `|{j : Fin r | 0 < mu j}|` of a partition `mu : Fin r → ℕ`. -/
def suppDepth {r : ℕ} (mu : Fin r → ℕ) : ℕ := (suppIndices mu).card

/-- Pair of antitone Young partitions in `ℕ^r` whose support depths sum to at most `p`. -/
def IsBoundedPair (p : ℕ) {r : ℕ} (muPos muNeg : Fin r → ℕ) : Prop :=
  Antitone muPos ∧ Antitone muNeg ∧ suppDepth muPos + suppDepth muNeg ≤ p

/-- Glues `muPos` at the top and `-muNeg` in reverse at the bottom into `Fin p → ℤ`. -/
def glueStaircase (p : ℕ) {r : ℕ} (muPos muNeg : Fin r → ℕ) (a : Fin p) : ℤ :=
  (if ha : (a : ℕ) < r then (muPos ⟨a, ha⟩ : ℤ) else 0) -
    (if hb : (a.rev : ℕ) < r then (muNeg ⟨a.rev, hb⟩ : ℤ) else 0)

/-- Helper interval characterization for antitone `ℕ`-valued partitions. -/
private theorem antitone_nat_pos_iff {r : ℕ} {mu : Fin r → ℕ} (hmu : Antitone mu) (j : Fin r) :
    0 < mu j ↔ (j : ℕ) < suppDepth mu := by
  have hz : Antitone (fun k : Fin r => (mu k : ℤ)) := fun a b hab => Int.ofNat_le.mpr (hmu hab)
  have h := antitone_pos_iff_lt_card hz j
  have hcard :
      (Finset.univ.filter (fun k : Fin r => (0 : ℤ) < (mu k : ℤ))).card = suppDepth mu := by
    unfold suppDepth suppIndices
    congr 1
    ext k
    simp
  rw [hcard] at h
  simpa using h

/-- Helper boundedness `suppDepth mu ≤ r`. -/
private theorem suppDepth_le_rank {r : ℕ} (mu : Fin r → ℕ) : suppDepth mu ≤ r := by
  simpa [suppDepth] using Finset.card_le_univ (suppIndices mu)

/-- Helper disjointness of positive and reversed negative supports in `glueStaircase`. -/
private theorem glue_disjoint_at {p r : ℕ} {muPos muNeg : Fin r → ℕ}
    (hbnd : IsBoundedPair p muPos muNeg) (a : Fin p) :
    ¬ ((∃ ha : (a : ℕ) < r, 0 < muPos ⟨a, ha⟩) ∧
      (∃ hb : (a.rev : ℕ) < r, 0 < muNeg ⟨a.rev, hb⟩)) := by
  rintro ⟨⟨ha, hpos⟩, ⟨hb, hneg⟩⟩
  have hlt1 : (a : ℕ) < suppDepth muPos := (antitone_nat_pos_iff hbnd.1 ⟨a, ha⟩).mp hpos
  have hlt2 : (a.rev : ℕ) < suppDepth muNeg := (antitone_nat_pos_iff hbnd.2.1 ⟨a.rev, hb⟩).mp hneg
  have hrev := Fin.val_rev a
  have hap : (a : ℕ) < p := a.isLt
  have hcap : suppDepth muPos + suppDepth muNeg ≤ p := hbnd.2.2
  omega

/-- The zero partition pair `(0, 0)` satisfies `IsBoundedPair` for every `p, r`. -/
theorem isBoundedPair_zero (p r : ℕ) : IsBoundedPair p (0 : Fin r → ℕ) (0 : Fin r → ℕ) := by
  refine ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, ?_⟩
  simp [suppDepth, suppIndices]

/-- Helper monotonicity of the positive half of `glueStaircase`. -/
private theorem pos_half_antitone {p r : ℕ} {muPos : Fin r → ℕ} (hmu : Antitone muPos) :
    Antitone (fun a : Fin p => if ha : (a : ℕ) < r then (muPos ⟨a, ha⟩ : ℤ) else 0) := by
  intro a b hab
  have hab_nat : (a : ℕ) ≤ (b : ℕ) := hab
  by_cases hb : (b : ℕ) < r
  · have ha : (a : ℕ) < r := lt_of_le_of_lt hab_nat hb
    simp only [hb, ha, ↓reduceDIte, Nat.cast_le]
    exact hmu hab_nat
  · by_cases ha : (a : ℕ) < r
    · simp only [hb, ha, ↓reduceDIte, Nat.cast_nonneg]
    · simp only [hb, ha, ↓reduceDIte, le_rfl]

/-- For any bounded partition pair, `glueStaircase p muPos muNeg` is a dominant `U(p)` weight. -/
theorem glueStaircase_dominant {p r : ℕ} {muPos muNeg : Fin r → ℕ}
    (hbnd : IsBoundedPair p muPos muNeg) :
    IsDominantWeight (glueStaircase p muPos muNeg) := by
  intro a b hab
  unfold glueStaircase
  have hp := pos_half_antitone hbnd.1 hab
  have hn := pos_half_antitone hbnd.2.1 (Fin.rev_le_rev.mpr hab)
  dsimp only at hp hn
  linarith

/-- Extracting `posRow` from `glueStaircase p muPos muNeg` recovers `muPos`. -/
theorem posRow_glueStaircase {p r : ℕ} {muPos muNeg : Fin r → ℕ}
    (hbnd : IsBoundedPair p muPos muNeg) :
    posRow r (glueStaircase p muPos muNeg) = muPos := by
  ext j
  unfold posRow
  by_cases hjp : (j : ℕ) < p
  · simp only [hjp, ↓reduceDIte]
    set a : Fin p := ⟨j, hjp⟩
    by_cases hpos : 0 < muPos j
    · have hneg_zero : (if hb : (a.rev : ℕ) < r then (muNeg ⟨a.rev, hb⟩ : ℤ) else 0) = 0 := by
        by_cases hb : (a.rev : ℕ) < r
        · have hz : muNeg ⟨a.rev, hb⟩ = 0 := by
            by_contra hnz
            exact glue_disjoint_at hbnd a ⟨⟨j.isLt, by simpa [a] using hpos⟩,
              ⟨hb, Nat.pos_of_ne_zero hnz⟩⟩
          simp only [hb, ↓reduceDIte, hz, Nat.cast_zero]
        · simp only [hb, ↓reduceDIte]
      have hglue_eq : glueStaircase p muPos muNeg a = (muPos j : ℤ) := by
        unfold glueStaircase
        rw [hneg_zero]
        have har : (a : ℕ) < r := j.isLt
        simp only [har, ↓reduceDIte, sub_zero]
        rfl
      rw [hglue_eq]
      have hpos_z : (0 : ℤ) < (muPos j : ℤ) := Nat.cast_pos.mpr hpos
      simp only [hpos_z, ↓reduceIte, Int.natAbs_natCast]
    · have hz : muPos j = 0 := by omega
      have hle_zero : glueStaircase p muPos muNeg a ≤ 0 := by
        unfold glueStaircase
        have har : (a : ℕ) < r := j.isLt
        have hma : muPos ⟨(a : ℕ), har⟩ = 0 := by simpa [a] using hz
        simp only [har, ↓reduceDIte, hma, Nat.cast_zero, zero_sub, Left.neg_nonpos_iff]
        by_cases hb : (a.rev : ℕ) < r
        · simp only [hb, ↓reduceDIte, Nat.cast_nonneg]
        · simp only [hb, ↓reduceDIte, le_rfl]
      simp only [not_lt.mpr hle_zero, ↓reduceIte, hz]
  · simp only [hjp, ↓reduceDIte]
    symm
    by_contra hnz
    have hlt := (antitone_nat_pos_iff hbnd.1 j).mp (Nat.pos_of_ne_zero hnz)
    have hcap := hbnd.2.2
    omega

/-- Helper showing `dualStaircase` swaps `(muPos, muNeg)` inside `glueStaircase`. -/
private theorem dual_glueStaircase {p r : ℕ} (muPos muNeg : Fin r → ℕ) :
    dualStaircase (glueStaircase p muPos muNeg) = glueStaircase p muNeg muPos := by
  ext a
  simp only [dualStaircase_apply, glueStaircase, Fin.rev_rev]
  ring

/-- Extracting `negRow` from `glueStaircase p muPos muNeg` recovers `muNeg`. -/
theorem negRow_glueStaircase {p r : ℕ} {muPos muNeg : Fin r → ℕ}
    (hbnd : IsBoundedPair p muPos muNeg) :
    negRow r (glueStaircase p muPos muNeg) = muNeg := by
  have hbnd_sw : IsBoundedPair p muNeg muPos := by
    refine ⟨hbnd.2.1, hbnd.1, ?_⟩
    have hcap := hbnd.2.2
    omega
  rw [← (rows_dualStaircase r (glueStaircase p muPos muNeg)).1, dual_glueStaircase]
  exact posRow_glueStaircase hbnd_sw

/-- Positive and negative depths of `glueStaircase p muPos muNeg` equal `suppDepth`s. -/
theorem depths_glueStaircase {p r : ℕ} {muPos muNeg : Fin r → ℕ}
    (hbnd : IsBoundedPair p muPos muNeg) :
    posDepthOf (glueStaircase p muPos muNeg) = suppDepth muPos ∧
      negDepthOf (glueStaircase p muPos muNeg) = suppDepth muNeg := by
  have hpos_eq : ∀ u v : Fin r → ℕ, IsBoundedPair p u v →
      posDepthOf (glueStaircase p u v) = suppDepth u := fun u v huv => by
    have hdom := glueStaircase_dominant huv
    have hrow := posRow_glueStaircase huv
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set d := posDepthOf (glueStaircase p u v)
      have hdr : d < r := lt_of_lt_of_le hlt (suppDepth_le_rank u)
      have hud : 0 < u ⟨d, hdr⟩ := (antitone_nat_pos_iff huv.1 ⟨d, hdr⟩).mpr hlt
      rw [← hrow] at hud
      by_cases hdp : d < p
      · have hd_pos : 0 < glueStaircase p u v ⟨d, hdp⟩ := by
          by_contra hnp
          simp only [posRow, hdp, ↓reduceDIte, hnp, ↓reduceIte, lt_irrefl] at hud
        exact lt_irrefl d ((posDepth_lt_iff_of_dominant hdom ⟨d, hdp⟩).mp hd_pos)
      · simp only [posRow, hdp, ↓reduceDIte, lt_irrefl] at hud
    · set s := suppDepth u
      have hsp : s < p :=
        lt_of_lt_of_le hgt (le_trans (Nat.le_add_right _ _) (posDepthOf_add_negDepthOf_le _))
      have hgp : 0 < glueStaircase p u v ⟨s, hsp⟩ :=
        (posDepth_lt_iff_of_dominant hdom ⟨s, hsp⟩).mpr hgt
      by_cases hsr : s < r
      · have hus : u ⟨s, hsr⟩ = 0 := by
          by_contra hnz
          exact lt_irrefl s ((antitone_nat_pos_iff huv.1 ⟨s, hsr⟩).mp (Nat.pos_of_ne_zero hnz))
        rw [← hrow] at hus
        simp only [posRow, hsp, ↓reduceDIte, hgp, ↓reduceIte, Int.natAbs_eq_zero] at hus
        omega
      · unfold glueStaircase at hgp
        have hnsr : ¬ ((⟨s, hsp⟩ : Fin p) : ℕ) < r := hsr
        set rev_s := (⟨s, hsp⟩ : Fin p).rev
        simp only [hnsr, ↓reduceDIte, zero_sub, Left.neg_pos_iff] at hgp
        by_cases hb : (rev_s : ℕ) < r
        · simp only [hb, ↓reduceDIte] at hgp
          have hnn : (0 : ℤ) ≤ (v ⟨rev_s, hb⟩ : ℤ) := Nat.cast_nonneg _
          omega
        · simp only [hb, ↓reduceDIte, lt_irrefl] at hgp
  refine ⟨hpos_eq muPos muNeg hbnd, ?_⟩
  have hbnd_sw : IsBoundedPair p muNeg muPos :=
    ⟨hbnd.2.1, hbnd.1, Nat.add_comm (suppDepth muNeg) (suppDepth muPos) ▸ hbnd.2.2⟩
  rw [← (depths_dualStaircase (glueStaircase p muPos muNeg)).1, dual_glueStaircase]
  exact hpos_eq muNeg muPos hbnd_sw

/-! ### Kashiwara-Vergne lowest `K`-type bijection and multiplicity-free Fock decomposition -/

/-- Kashiwara-Vergne admissible cone of dominant `U(p)` weights with `k⁺ ≤ r` and `k⁻ ≤ r`. -/
def IsKashiwaraCone (r : ℕ) {p : ℕ} (lam : Fin p → ℤ) : Prop :=
  IsDominantWeight lam ∧ posDepthOf lam ≤ r ∧ negDepthOf lam ≤ r

/-- Decidability of membership in the Kashiwara-Vergne cone. -/
scoped instance instConeDec (r : ℕ) {p : ℕ} (lam : Fin p → ℤ) :
    Decidable (IsKashiwaraCone r lam) :=
  inferInstanceAs (Decidable (IsDominantWeight lam ∧ posDepthOf lam ≤ r ∧ negDepthOf lam ≤ r))

/-- Harmonic fiber of bounded `(U(r) × U(r))` Young partition pairs gluing to `lam`. -/
def KashiwaraFiber (p r : ℕ) (lam : Fin p → ℤ) : Set ((Fin r → ℕ) × (Fin r → ℕ)) :=
  { pair | IsBoundedPair p pair.1 pair.2 ∧ glueStaircase p pair.1 pair.2 = lam }

/-- Every Kashiwara-Vergne harmonic fiber is finite (contained in `{(posRow, negRow)}`). -/
scoped instance instFiniteFiber (p r : ℕ) (lam : Fin p → ℤ) :
    Finite (KashiwaraFiber p r lam) := by
  refine Set.Finite.to_subtype
    (Set.Finite.subset (Set.finite_singleton (posRow r lam, negRow r lam)) ?_)
  rintro pair ⟨hbnd, hglue⟩
  rw [Set.mem_singleton_iff]
  ext j
  · rw [← hglue, posRow_glueStaircase hbnd]
  · rw [← hglue, negRow_glueStaircase hbnd]

/-- Oscillator Fock multiplicity of `σ_lam` defined as the cardinality of `KashiwaraFiber`. -/
noncomputable def fockMultiplicity (p r : ℕ) (lam : Fin p → ℤ) : ℕ :=
  Nat.card (KashiwaraFiber p r lam)

/-- Kashiwara-Vergne doubled lowest `(U(r) × U(r))`-type map `2τ_{p, r}(lam)`. -/
def kashiwaraMap (p r : ℕ) (lam : Fin p → ℤ) : BipartiteWeight r where
  holoDoubled := fun j => 2 * (posRow r lam j : ℤ) + (p : ℤ)
  antiDoubled := fun j => 2 * (negRow r lam j : ℤ) + (p : ℤ)
  compactRank := p
  doubledShift := (p : ℤ) - (r : ℤ)

/-- Rational lowest `(U(r) × U(r))`-type `(μ⁺ + p/2, μ⁻ + p/2)` in `ℚ^r × ℚ^r`. -/
def ratLowestWeight (p r : ℕ) (lam : Fin p → ℤ) : (Fin r → ℚ) × (Fin r → ℚ) :=
  (fun j => (posRow r lam j : ℚ) + (p : ℚ) / 2, fun j => (negRow r lam j : ℚ) + (p : ℚ) / 2)

/-- Contragredient `u(r, r)` highest weight `(-2μ⁺_{r-1-j} - p, 2μ⁻_j + p)` on `Fin r`. -/
def contragredientPair (p r : ℕ) (lam : Fin p → ℤ) : (Fin r → ℤ) × (Fin r → ℤ) :=
  (fun j => -(kashiwaraMap p r lam).holoDoubled j.rev, (kashiwaraMap p r lam).antiDoubled)

/-- Kashiwara-Vergne image cone of unitary doubled `(U(r) × U(r))`-weights at compact rank `p`. -/
def IsImageWeight {r : ℕ} (W : BipartiteWeight r) : Prop :=
  IsUnitaryWeight W ∧
    (Finset.univ.filter (fun j : Fin r => (W.compactRank : ℤ) < W.holoDoubled j)).card +
      (Finset.univ.filter (fun j : Fin r => (W.compactRank : ℤ) < W.antiDoubled j)).card ≤
      W.compactRank

/-- Inverse map reconstructing `lam : Fin W.compactRank → ℤ` from `W : BipartiteWeight r`. -/
def inverseStaircase {r : ℕ} (W : BipartiteWeight r) : Fin W.compactRank → ℤ :=
  glueStaircase W.compactRank
    (fun j =>
      if Even (W.holoDoubled j - (W.compactRank : ℤ)) ∧ (W.compactRank : ℤ) ≤ W.holoDoubled j then
        ((W.holoDoubled j - (W.compactRank : ℤ)) / 2).natAbs
      else 0)
    (fun j =>
      if Even (W.antiDoubled j - (W.compactRank : ℤ)) ∧ (W.compactRank : ℤ) ≤ W.antiDoubled j then
        ((W.antiDoubled j - (W.compactRank : ℤ)) / 2).natAbs
      else 0)

/-- The trivial staircase `0` lies in `IsKashiwaraCone r` for all `p, r`. -/
theorem isKashiwaraCone_zero (p r : ℕ) : IsKashiwaraCone r (0 : Fin p → ℤ) :=
  ⟨isDominantWeight_zero p, by simp, by simp⟩

/-- Every Kashiwara-Vergne harmonic fiber has at most one element. -/
theorem kashiwaraFiber_subsingleton (p r : ℕ) (lam : Fin p → ℤ) :
    (KashiwaraFiber p r lam).Subsingleton := by
  intro x hx y hy
  have hpair : ∀ z ∈ KashiwaraFiber p r lam, z = (posRow r lam, negRow r lam) := by
    rintro z ⟨hbnd, hglue⟩
    ext j
    · rw [← hglue, posRow_glueStaircase hbnd]
    · rw [← hglue, negRow_glueStaircase hbnd]
  exact (hpair x hx).trans (hpair y hy).symm

/-- Multiplicity-free upper bound `fockMultiplicity p r lam ≤ 1`. -/
theorem fockMultiplicity_le_one (p r : ℕ) (lam : Fin p → ℤ) :
    fockMultiplicity p r lam ≤ 1 := by
  unfold fockMultiplicity
  have hsub : Subsingleton (KashiwaraFiber p r lam) :=
    (kashiwaraFiber_subsingleton p r lam).coe_sort
  by_cases hne : Nonempty (KashiwaraFiber p r lam)
  · have h1 := Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩
    omega
  · have hz := Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hne))
    omega

/-- Every `U(p)` weight has oscillator Fock multiplicity `0` or `1`. -/
theorem fockMultiplicity_zero_or_one (p r : ℕ) (lam : Fin p → ℤ) :
    fockMultiplicity p r lam = 0 ∨ fockMultiplicity p r lam = 1 := by
  have h := fockMultiplicity_le_one p r lam
  omega

/-- Helper equating `suppDepth (posRow r lam)` to `posDepthOf lam` when `posDepthOf lam ≤ r`. -/
private theorem suppDepth_posRow_eq {p r : ℕ} {lam : Fin p → ℤ}
    (hdom : IsDominantWeight lam) (hpos : posDepthOf lam ≤ r) :
    suppDepth (posRow r lam) = posDepthOf lam := by
  have hant := posRow_antitone r hdom
  apply le_antisymm
  · rcases Nat.eq_or_lt_of_le hpos with heq | hlt
    · exact heq ▸ suppDepth_le_rank _
    · by_contra hgt
      have hrow_pos : 0 < posRow r lam ⟨posDepthOf lam, hlt⟩ :=
        (antitone_nat_pos_iff hant ⟨posDepthOf lam, hlt⟩).mpr (not_le.mp hgt)
      by_cases hdp : posDepthOf lam < p
      · have hlp : 0 < lam ⟨posDepthOf lam, hdp⟩ := by
          by_contra hnp
          simp only [posRow, hdp, ↓reduceDIte, hnp, ↓reduceIte, lt_irrefl] at hrow_pos
        have h_imp : posDepthOf lam < posDepthOf lam :=
          (posDepth_lt_iff_of_dominant hdom ⟨posDepthOf lam, hdp⟩).mp hlp
        exact lt_irrefl _ h_imp
      · simp only [posRow, hdp, ↓reduceDIte, lt_irrefl] at hrow_pos
  · rcases Nat.eq_zero_or_pos (posDepthOf lam) with hz | hgt0
    · omega
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hgt0)
      have hmr : m < r := by omega
      have hcap := posDepthOf_add_negDepthOf_le lam
      have hmp : m < p := by omega
      have hm_lt_d : ((⟨m, hmp⟩ : Fin p) : ℕ) < posDepthOf lam := by
        change m < posDepthOf lam
        omega
      have hlam_pos := (posDepth_lt_iff_of_dominant hdom ⟨m, hmp⟩).mpr hm_lt_d
      have hrow_pos : 0 < posRow r lam ⟨m, hmr⟩ := by
        simp only [posRow, hmp, ↓reduceDIte, hlam_pos, ↓reduceIte]
        omega
      have hm_lt : m < suppDepth (posRow r lam) :=
        (antitone_nat_pos_iff hant ⟨m, hmr⟩).mp hrow_pos
      omega

/-- Helper equating `suppDepth (negRow r lam)` to `negDepthOf lam` when `negDepthOf lam ≤ r`. -/
private theorem suppDepth_negRow_eq {p r : ℕ} {lam : Fin p → ℤ}
    (hdom : IsDominantWeight lam) (hneg : negDepthOf lam ≤ r) :
    suppDepth (negRow r lam) = negDepthOf lam := by
  have hdual : IsDominantWeight (dualStaircase lam) := (isDominantWeight_dual_iff lam).mpr hdom
  have hd : posDepthOf (dualStaircase lam) ≤ r := (depths_dualStaircase lam).1.trans_le hneg
  rw [← (rows_dualStaircase r lam).1, suppDepth_posRow_eq hdual hd, (depths_dualStaircase lam).1]

/-- Dominant `U(p)` weight has multiplicity `1` iff `posDepthOf ≤ r` and `negDepthOf ≤ r`. -/
theorem fockMultiplicity_eq_one_iff {p r : ℕ} {lam : Fin p → ℤ}
    (hdom : IsDominantWeight lam) :
    fockMultiplicity p r lam = 1 ↔ posDepthOf lam ≤ r ∧ negDepthOf lam ≤ r := by
  unfold fockMultiplicity
  rw [Nat.card_eq_one_iff_unique]
  have hsub : Subsingleton (KashiwaraFiber p r lam) :=
    (kashiwaraFiber_subsingleton p r lam).coe_sort
  constructor
  · rintro ⟨_, ⟨⟨⟨muPos, muNeg⟩, hbnd, hglue⟩⟩⟩
    have hd := depths_glueStaircase hbnd
    rw [hglue] at hd
    exact ⟨hd.1 ▸ suppDepth_le_rank muPos, hd.2 ▸ suppDepth_le_rank muNeg⟩
  · rintro ⟨hpos, hneg⟩
    refine ⟨hsub, ⟨⟨(posRow r lam, negRow r lam), ?_, ?_⟩⟩⟩
    · refine ⟨posRow_antitone r hdom, negRow_antitone r hdom, ?_⟩
      rw [suppDepth_posRow_eq hdom hpos, suppDepth_negRow_eq hdom hneg]
      exact posDepthOf_add_negDepthOf_le lam
    · exact funext (fun a => (staircase_reconstruct hdom hpos hneg a).symm)

/-- A dominant `U(p)` weight vanishes in the Fock space iff `r < k⁺` or `r < k⁻`. -/
theorem fockMultiplicity_eq_zero_iff {p r : ℕ} {lam : Fin p → ℤ}
    (hdom : IsDominantWeight lam) :
    fockMultiplicity p r lam = 0 ↔ r < posDepthOf lam ∨ r < negDepthOf lam := by
  have h01 := fockMultiplicity_zero_or_one p r lam
  have h1 := @fockMultiplicity_eq_one_iff p r lam hdom
  omega

/-- Whenever `r < p`, there exists a dominant `U(p)` weight of depth `p` that vanishes in Fock. -/
theorem exists_dominant_vanishing {p r : ℕ} (hrp : r < p) :
    ∃ lam : Fin p → ℤ,
      IsDominantWeight lam ∧ posDepthOf lam = p ∧ fockMultiplicity p r lam = 0 := by
  let lam : Fin p → ℤ := fun a => (a.rev : ℤ) + 1
  have hdom : IsDominantWeight lam := by
    intro a b hab
    have hrev_nat : (b.rev : ℕ) ≤ (a.rev : ℕ) := Fin.rev_le_rev.mpr hab
    dsimp [lam]
    omega
  have hdepth : posDepthOf lam = p := by
    unfold posDepthOf posIndices
    have huniv : Finset.univ.filter (fun i : Fin p => 0 < lam i) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, lam]
      omega
    simp [huniv]
  exact ⟨lam, hdom, hdepth, (fockMultiplicity_eq_zero_iff hdom).mpr (Or.inl (hdepth.symm ▸ hrp))⟩

/-- Doubling `ratLowestWeight p r lam` recovers the integer coordinates of `kashiwaraMap`. -/
theorem two_mul_ratLowestWeight (p r : ℕ) (lam : Fin p → ℤ) (j : Fin r) :
    2 * (ratLowestWeight p r lam).1 j = ((kashiwaraMap p r lam).holoDoubled j : ℚ) ∧
      2 * (ratLowestWeight p r lam).2 j = ((kashiwaraMap p r lam).antiDoubled j : ℚ) := by
  simp only [ratLowestWeight, kashiwaraMap]
  push_cast
  exact ⟨by ring, by ring⟩

/-- When `Even p`, `ratLowestWeight p r lam` takes exact integer values `Row + p / 2`. -/
theorem ratLowestWeight_of_even {p r : ℕ} (hp : Even p) (lam : Fin p → ℤ) (j : Fin r) :
    (ratLowestWeight p r lam).1 j = ((posRow r lam j + p / 2 : ℕ) : ℚ) ∧
      (ratLowestWeight p r lam).2 j = ((negRow r lam j + p / 2 : ℕ) : ℚ) := by
  obtain ⟨m, rfl⟩ := hp
  have hdiv : (m + m) / 2 = m := by omega
  simp only [ratLowestWeight, hdiv]
  push_cast
  exact ⟨by ring, by ring⟩

/-- For dominant `lam`, both components of `contragredientPair p r lam` are antitone. -/
theorem contragredientPair_antitone (p r : ℕ) {lam : Fin p → ℤ}
    (hdom : IsDominantWeight lam) :
    Antitone (contragredientPair p r lam).1 ∧ Antitone (contragredientPair p r lam).2 := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · have hle := Int.ofNat_le.mpr (posRow_antitone r hdom (Fin.rev_le_rev.mpr hij))
    simp only [contragredientPair, kashiwaraMap]
    linarith
  · have hle := Int.ofNat_le.mpr (negRow_antitone r hdom hij)
    simp only [contragredientPair, kashiwaraMap]
    linarith

/-- Every `lam` in `IsKashiwaraCone r lam` maps into `IsImageWeight` under `kashiwaraMap`. -/
theorem kashiwaraMap_mem_image {p r : ℕ} {lam : Fin p → ℤ}
    (hp : 1 ≤ p) (hr : 2 ≤ r) (hcone : IsKashiwaraCone r lam) :
    IsImageWeight (kashiwaraMap p r lam) := by
  rcases hcone with ⟨hdom, hpos, hneg⟩
  refine ⟨⟨hp, hr, rfl, fun i j hij => ?_, fun j => ?_⟩, ?_⟩
  · have hp_le := Int.ofNat_le.mpr (posRow_antitone r hdom hij)
    have hn_le := Int.ofNat_le.mpr (negRow_antitone r hdom hij)
    dsimp only [kashiwaraMap]
    exact ⟨by linarith, by linarith⟩
  · dsimp only [kashiwaraMap]
    exact ⟨⟨posRow r lam j, by ring⟩, ⟨negRow r lam j, by ring⟩, by omega, by omega⟩
  · have hc : ∀ (c : ℤ) (w : Fin r → ℤ) (row : Fin r → ℕ),
        (∀ j, w j = 2 * (row j : ℤ) + c) →
          (Finset.univ.filter (fun j : Fin r => c < w j)).card = suppDepth row :=
      fun c w row hw => by
        unfold suppDepth suppIndices
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw j]
        omega
    let km := kashiwaraMap p r lam
    rw [hc (km.compactRank : ℤ) km.holoDoubled (posRow r lam) (fun _ => rfl),
      hc (km.compactRank : ℤ) km.antiDoubled (negRow r lam) (fun _ => rfl),
      suppDepth_posRow_eq hdom hpos, suppDepth_negRow_eq hdom hneg]
    exact posDepthOf_add_negDepthOf_le lam

/-- Helper showing halved extraction recovers `(posRow, negRow)` on `kashiwaraMap`. -/
private theorem extract_row_kashiwara (p : ℕ) {r : ℕ} (row : Fin r → ℕ) :
    (fun j : Fin r =>
      if Even (2 * (row j : ℤ) + (p : ℤ) - (p : ℤ)) ∧
          (p : ℤ) ≤ 2 * (row j : ℤ) + (p : ℤ) then
        ((2 * (row j : ℤ) + (p : ℤ) - (p : ℤ)) / 2).natAbs
      else 0) = row := by
  ext j
  have hev : Even (2 * (row j : ℤ) + (p : ℤ) - (p : ℤ)) := ⟨row j, by ring⟩
  have hle : (p : ℤ) ≤ 2 * (row j : ℤ) + (p : ℤ) := by omega
  simp only [hev, hle, and_self, ↓reduceIte]
  omega

/-- Left-inverse property `inverseStaircase (kashiwaraMap p r lam) = lam` on `IsKashiwaraCone`. -/
theorem inverseStaircase_left_inv {p r : ℕ} {lam : Fin p → ℤ}
    (hcone : IsKashiwaraCone r lam) (a : Fin p) :
    inverseStaircase (kashiwaraMap p r lam) a = lam a := by
  unfold inverseStaircase kashiwaraMap
  dsimp only
  rw [extract_row_kashiwara p (posRow r lam), extract_row_kashiwara p (negRow r lam)]
  exact (staircase_reconstruct hcone.1 hcone.2.1 hcone.2.2 a).symm

/-- Injectivity of `kashiwaraMap p r` on the Kashiwara-Vergne cone `IsKashiwaraCone r`. -/
theorem kashiwaraMap_injective_cone {p r : ℕ} {lam₁ lam₂ : Fin p → ℤ}
    (hc₁ : IsKashiwaraCone r lam₁) (hc₂ : IsKashiwaraCone r lam₂)
    (heq : kashiwaraMap p r lam₁ = kashiwaraMap p r lam₂) : lam₁ = lam₂ := by
  have hp_eq : posRow r lam₁ = posRow r lam₂ := by
    ext j
    have h := congrFun (congrArg BipartiteWeight.holoDoubled heq) j
    dsimp only [kashiwaraMap] at h
    omega
  have hn_eq : negRow r lam₁ = negRow r lam₂ := by
    ext j
    have h := congrFun (congrArg BipartiteWeight.antiDoubled heq) j
    dsimp only [kashiwaraMap] at h
    omega
  ext a
  rw [staircase_reconstruct hc₁.1 hc₁.2.1 hc₁.2.2 a,
    staircase_reconstruct hc₂.1 hc₂.2.1 hc₂.2.2 a, hp_eq, hn_eq]

/-- Helper reconstructing `2 * halved + p = w` under `Even (w - p)` and `p ≤ w`. -/
private theorem two_mul_halved_add (p : ℕ) {w : ℤ} (hev : Even (w - (p : ℤ)))
    (hle : (p : ℤ) ≤ w) :
    2 * ((if Even (w - (p : ℤ)) ∧ (p : ℤ) ≤ w then
      ((w - (p : ℤ)) / 2).natAbs else 0 : ℕ) : ℤ) + (p : ℤ) = w := by
  simp only [hev, hle, and_self, ↓reduceIte]
  obtain ⟨m, hm⟩ := hev
  omega

/-- Right-inverse property of `inverseStaircase` establishing surjectivity onto `IsImageWeight`. -/
theorem kashiwaraMap_right_inv {r : ℕ} {W : BipartiteWeight r}
    (hW : IsImageWeight W) :
    IsKashiwaraCone r (inverseStaircase W) ∧
      kashiwaraMap W.compactRank r (inverseStaircase W) = W := by
  rcases hW with ⟨⟨-, -, hshift, hant, hmeta⟩, hcap⟩
  let mPos : Fin r → ℕ := fun j =>
    if Even (W.holoDoubled j - (W.compactRank : ℤ)) ∧ (W.compactRank : ℤ) ≤ W.holoDoubled j then
      ((W.holoDoubled j - (W.compactRank : ℤ)) / 2).natAbs else 0
  let mNeg : Fin r → ℕ := fun j =>
    if Even (W.antiDoubled j - (W.compactRank : ℤ)) ∧ (W.compactRank : ℤ) ≤ W.antiDoubled j then
      ((W.antiDoubled j - (W.compactRank : ℤ)) / 2).natAbs else 0
  have hholo_eq : ∀ j : Fin r, 2 * (mPos j : ℤ) + (W.compactRank : ℤ) = W.holoDoubled j :=
    fun j => two_mul_halved_add W.compactRank (hmeta j).1 (hmeta j).2.2.1
  have hanti_eq : ∀ j : Fin r, 2 * (mNeg j : ℤ) + (W.compactRank : ℤ) = W.antiDoubled j :=
    fun j => two_mul_halved_add W.compactRank (hmeta j).2.1 (hmeta j).2.2.2
  have hbnd : IsBoundedPair W.compactRank mPos mNeg := by
    refine ⟨fun i j hij => ?_, fun i j hij => ?_, ?_⟩
    · have h : W.holoDoubled j ≤ W.holoDoubled i := (hant hij).1
      rw [← hholo_eq j, ← hholo_eq i] at h
      omega
    · have h : W.antiDoubled j ≤ W.antiDoubled i := (hant hij).2
      rw [← hanti_eq j, ← hanti_eq i] at h
      omega
    · have hs : ∀ (m : Fin r → ℕ) (w : Fin r → ℤ),
          (∀ j, 2 * (m j : ℤ) + (W.compactRank : ℤ) = w j) →
          suppDepth m = (Finset.univ.filter (fun j : Fin r => (W.compactRank : ℤ) < w j)).card := by
        intro m w hw
        unfold suppDepth suppIndices
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hw j]
        omega
      rwa [hs mPos W.holoDoubled hholo_eq, hs mNeg W.antiDoubled hanti_eq]
  have hinv_eq : inverseStaircase W = glueStaircase W.compactRank mPos mNeg := rfl
  refine ⟨?_, ?_⟩
  · rw [hinv_eq]
    have hd := depths_glueStaircase hbnd
    exact ⟨glueStaircase_dominant hbnd, hd.1 ▸ suppDepth_le_rank mPos,
      hd.2 ▸ suppDepth_le_rank mNeg⟩
  · rw [hinv_eq]
    refine BipartiteWeight.ext (funext fun j => ?_) (funext fun j => ?_) rfl hshift.symm
    · dsimp only [kashiwaraMap]
      rw [posRow_glueStaircase hbnd, hholo_eq j]
    · dsimp only [kashiwaraMap]
      rw [negRow_glueStaircase hbnd, hanti_eq j]

/-! ### Trivial `U(p)`-character, Siegel-Weil point `s₀ = (p - r) / 2`, and Poincare series -/

/-- Doubled Kudla-Rallis Siegel-Weil evaluation parameter `2 s₀ = p - r ∈ ℤ`. -/
def doubledParameter (p r : ℕ) : ℤ := (p : ℤ) - (r : ℤ)

/-- Rational Kudla-Rallis Siegel-Weil evaluation point `s₀ = (p - r) / 2 ∈ ℚ`. -/
def siegelWeilPoint (p r : ℕ) : ℚ := ((p : ℚ) - (r : ℚ)) / 2

/-- Holomorphic oscillator mode geometric term `(z a) ^ n` on the `U(p)` torus. -/
def modeTerm {p : ℕ} (z : Fin p → ℂ) (a : Fin p) (n : ℕ) : ℂ := (z a) ^ n

/-- Rank-`r` Cauchy-Poincare denominator `∏_{a : Fin p} (1 - z a) ^ r` on `ℂ^p`. -/
def polydiskDenom (r : ℕ) {p : ℕ} (z : Fin p → ℂ) : ℂ := ∏ a : Fin p, (1 - z a) ^ r

/-- Doubling `siegelWeilPoint p r` recovers `p - r` in `ℚ`. -/
@[scoped simp]
theorem two_mul_siegelWeilPoint (p r : ℕ) : 2 * siegelWeilPoint p r = (p : ℚ) - (r : ℚ) := by
  unfold siegelWeilPoint
  ring

/-- The `doubledShift` field of `kashiwaraMap p r lam` equals `doubledParameter p r`. -/
theorem kashiwaraMap_doubledShift (p r : ℕ) (lam : Fin p → ℤ) :
    (kashiwaraMap p r lam).doubledShift = doubledParameter p r := rfl

/-- Guarded integer specialization `s₀ = (p - r) / 2` under `r ≤ p` and `Even (p - r)`. -/
theorem siegelWeilPoint_of_even_sub {p r : ℕ} (hrp : r ≤ p) (heven : Even (p - r)) :
    siegelWeilPoint p r = (((p - r) / 2 : ℕ) : ℚ) := by
  obtain ⟨m, hm⟩ := heven
  have hp_eq : p = r + (m + m) := by omega
  have hdiv : (p - r) / 2 = m := by omega
  rw [hdiv, hp_eq]
  unfold siegelWeilPoint
  push_cast
  ring

/-- Trivial `U(p)`-character `0` maps to parallel weight `(p/2, p/2)` at `s₀ = (p - r) / 2`. -/
theorem trivial_char_parallel_weight {p r : ℕ} (hp : 1 ≤ p) (hr : 2 ≤ r) :
    IsImageWeight (kashiwaraMap p r (0 : Fin p → ℤ)) ∧
      fockMultiplicity p r (0 : Fin p → ℤ) = 1 ∧
      ratLowestWeight p r (0 : Fin p → ℤ) = (fun _ => (p : ℚ) / 2, fun _ => (p : ℚ) / 2) ∧
      ∀ j : Fin r,
        (ratLowestWeight p r (0 : Fin p → ℤ)).1 j = siegelWeilPoint p r + (r : ℚ) / 2 :=
  ⟨kashiwaraMap_mem_image hp hr (isKashiwaraCone_zero p r),
    (fockMultiplicity_eq_one_iff (isDominantWeight_zero p)).mpr (by simp),
    Prod.ext (funext fun _ => by simp [ratLowestWeight])
      (funext fun _ => by simp [ratLowestWeight]),
    fun _ => by
      simp only [ratLowestWeight, posRow_zero, Pi.zero_apply, Nat.cast_zero, zero_add,
        siegelWeilPoint]
      ring⟩

/-- Diagonal Hermitian automorphy weight of `kashiwaraMap p r 0` has doubled difference `2p`. -/
theorem diagonal_automorphy_weight (p r : ℕ) (j : Fin r) :
    (kashiwaraMap p r (0 : Fin p → ℤ)).antiDoubled j -
      (contragredientPair p r (0 : Fin p → ℤ)).1 j = 2 * (p : ℤ) := by
  simp only [contragredientPair, kashiwaraMap, posRow_zero, negRow_zero, Pi.zero_apply,
    Nat.cast_zero]
  ring

/-- Trichotomy of `siegelWeilPoint p r` across holomorphic discrete, critical, and Wallach sets. -/
theorem siegelWeil_regime_trichotomy {p r : ℕ} (hp : 1 ≤ p) (hr : 2 ≤ r) :
    (2 * r ≤ p → (1 : ℚ) ≤ siegelWeilPoint p r) ∧
      (2 * r ≤ p ↔ (r : ℚ) / 2 ≤ siegelWeilPoint p r) ∧
      (p = r ↔ siegelWeilPoint p r = 0) ∧
      (p < r ↔ siegelWeilPoint p r ∈ Set.Ioo (-(r : ℚ) / 2) 0) := by
  have hp_q : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hr_q : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  unfold siegelWeilPoint
  refine ⟨fun h2 => by linarith [show 2 * (r : ℚ) ≤ (p : ℚ) by exact_mod_cast h2],
    ⟨fun h2 => by linarith [show 2 * (r : ℚ) ≤ (p : ℚ) by exact_mod_cast h2],
      fun hle => by exact_mod_cast (by linarith : 2 * (r : ℚ) ≤ (p : ℚ))⟩,
    ⟨fun heq => by simp [heq], fun hz => by exact_mod_cast (by linarith : (p : ℚ) = (r : ℚ))⟩,
    ⟨fun hlt => by
      have hlt_q : (p : ℚ) < (r : ℚ) := by exact_mod_cast hlt
      exact ⟨by linarith, by linarith⟩,
      fun ⟨_, hneg⟩ => by exact_mod_cast (by linarith : (p : ℚ) < (r : ℚ))⟩⟩

/-- Convergence and rationality of the holomorphic Fock Poincare series on the unit polydisk. -/
theorem polydisk_poincare_rational {p r : ℕ} {z : Fin p → ℂ} (hz : ∀ a : Fin p, ‖z a‖ < 1) :
    (∀ a : Fin p, Summable (modeTerm z a)) ∧ polydiskDenom r z ≠ 0 ∧
      polydiskDenom r z * (∏ a : Fin p, (∑' n : ℕ, modeTerm z a n) ^ r) = 1 := by
  have hsum : ∀ a : Fin p, Summable (modeTerm z a) := fun a =>
    summable_geometric_of_norm_lt_one (hz a)
  have hmul : ∀ a : Fin p, (1 - z a) * (∑' n : ℕ, modeTerm z a n) = 1 := fun a => by
    change (1 - z a) * (∑' n : ℕ, (z a) ^ n) = 1
    rw [(hasSum_geometric_of_norm_lt_one (hz a)).tsum_eq]
    refine mul_inv_cancel₀ fun h0 => ?_
    have hn1 : ‖z a‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    linarith [hz a]
  refine ⟨hsum, Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero r fun h0 => ?_, ?_⟩
  · have hm := hmul a
    rw [h0, zero_mul] at hm
    exact zero_ne_one hm
  · unfold polydiskDenom
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => by rw [← mul_pow, hmul a, one_pow]

/-- Helper lower bound `1 ≤ ∏ x ∈ s, f x` for real factors `1 ≤ f x`. -/
private theorem real_one_le_prod {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht1 : 1 ≤ ∏ x ∈ t, f x := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

/-- Real polydisk summability, linear growth lower bound `1 + 2 t₀`, and cleared denominator. -/
theorem polydisk_poincare_real_pos {p r : ℕ} (hp : 1 ≤ p) (hr : 2 ≤ r) {t : Fin p → ℝ}
    (ht0 : ∀ a : Fin p, 0 ≤ t a) (ht1 : ∀ a : Fin p, ‖t a‖ < 1) :
    (∀ a : Fin p, Summable (fun n : ℕ => (t a) ^ n)) ∧
      1 + 2 * t ⟨0, hp⟩ ≤ ∏ a : Fin p, (∑' n : ℕ, (t a) ^ n) ^ r ∧
      (∏ a : Fin p, (1 - t a) ^ r) * (∏ a : Fin p, (∑' n : ℕ, (t a) ^ n) ^ r) = 1 := by
  have hsum : ∀ a : Fin p, Summable (fun n : ℕ => (t a) ^ n) := fun a =>
    summable_geometric_of_norm_lt_one (ht1 a)
  have hmul : ∀ a : Fin p, (1 - t a) * (∑' n : ℕ, (t a) ^ n) = 1 := by
    intro a
    rw [(hasSum_geometric_of_norm_lt_one (ht1 a)).tsum_eq]
    have hlt1 : t a < 1 := lt_of_le_of_lt (le_abs_self _) (by simpa [Real.norm_eq_abs] using ht1 a)
    exact mul_inv_cancel₀ (by linarith)
  have hge_term : ∀ a : Fin p, 1 + t a ≤ ∑' n : ℕ, (t a) ^ n := fun a => by
    simpa using (hsum a).sum_le_tsum ({0, 1} : Finset ℕ) (fun n _ => pow_nonneg (ht0 a) n)
  refine ⟨hsum, ?_, ?_⟩
  · let a₀ : Fin p := ⟨0, hp⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
    have herase_ge : 1 ≤ ∏ a ∈ Finset.univ.erase a₀, (∑' n : ℕ, (t a) ^ n) ^ r :=
      real_one_le_prod _ _ (fun a _ => one_le_pow₀ (by linarith [hge_term a, ht0 a]))
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
    have hpow2 : 1 + 2 * t a₀ ≤ (1 + t a₀) ^ 2 := by nlinarith [sq_nonneg (t a₀)]
    have hpow_m : (1 + t a₀) ^ 2 ≤ (1 + t a₀) ^ (m + 2) :=
      pow_le_pow_right₀ (by linarith [ht0 a₀]) (by omega)
    have hpow_tsum : (1 + t a₀) ^ (m + 2) ≤ (∑' n : ℕ, (t a₀) ^ n) ^ (m + 2) :=
      pow_le_pow_left₀ (by linarith [ht0 a₀]) (hge_term a₀) (m + 2)
    have hbase : 1 + 2 * t a₀ ≤ (∑' n : ℕ, (t a₀) ^ n) ^ (m + 2) :=
      le_trans hpow2 (le_trans hpow_m hpow_tsum)
    nlinarith [ht0 a₀]
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun a _ => ?_)
    rw [← mul_pow, hmul a, one_pow]

/-! ### Concrete ground realizations across low-rank unitary dual pairs -/

/-- Closed ground `BipartiteStaircase 3 2` with `λ = (3, 1, -2)` and depths `(2, 1)`. -/
def staircase32 : BipartiteStaircase 3 2 := ⟨![3, 1, -2], ![3, 1], ![2, 0], 2, 1⟩

/-- Closed ground `BipartiteStaircase 5 3` with `λ = (4, 0, -1, -2, -5)` and depths `(1, 3)`. -/
def staircase53 : BipartiteStaircase 5 3 := ⟨![4, 0, -1, -2, -5], ![4, 0, 0], ![5, 2, 1], 1, 3⟩

/-- Closed ground `BipartiteStaircase 6 3` with `λ = (6, 4, 1, 0, -2, -5)` and depths `(3, 2)`. -/
def staircase63 : BipartiteStaircase 6 3 := ⟨![6, 4, 1, 0, -2, -5], ![6, 4, 1], ![5, 2, 0], 3, 2⟩

/-- Closed ground `BipartiteWeight 2` at `p = 3` with `2τ⁺ = (9, 5)` and `2τ⁻ = (7, 3)`. -/
def weight32 : BipartiteWeight 2 := ⟨![9, 5], ![7, 3], 3, 1⟩

/-- Closed ground `BipartiteWeight 3` at `p = 5` with `2τ⁺ = (13, 5, 5)` and `2τ⁻ = (15, 9, 7)`. -/
def weight53 : BipartiteWeight 3 := ⟨![13, 5, 5], ![15, 9, 7], 5, 2⟩

/-- Closed ground `BipartiteWeight 3` at `p = 6` with `2τ⁺ = (18,14,8)` and `2τ⁻ = (16,10,6)`. -/
def weight63 : BipartiteWeight 3 := ⟨![18, 14, 8], ![16, 10, 6], 6, 3⟩

/-- Admissible `U(4)` ground staircase `(4, 0, -1, -3)` of depths `(1, 2)` for `U(2, 2)`. -/
def admissible42 : Fin 4 → ℤ := ![4, 0, -1, -3]

/-- Depth-exceeded `U(4)` ground staircase `(4, 3, 1, -2)` of positive depth `3 > 2`. -/
def exceeded42 : Fin 4 → ℤ := ![4, 3, 1, -2]

/-- Base two-element universal eliminator on `Fin 2`. -/
private theorem fin2_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  rintro ⟨_ | _ | n, hn⟩
  · exact h0
  · exact h1
  · omega

/-- Inductive eliminator on `Fin (n + 1)` avoiding multi-branch case splits. -/
private theorem fin_all {n : ℕ} {P : Fin (n + 1) → Prop} (h0 : P 0)
    (hs : ∀ i : Fin n, P i.succ) : ∀ i : Fin (n + 1), P i := Fin.cases h0 hs

/-- Adjacent-step helper proving `IsDominantWeight` without quadratic case expansion. -/
private theorem dominant_of_succ_le {n : ℕ} {f : Fin (n + 1) → ℤ}
    (h : ∀ i : Fin n, f i.succ ≤ f i.castSucc) : IsDominantWeight f :=
  Fin.antitone_iff_succ_le.mpr h

/-- Two-coordinate extensionality helper on `Fin 2`. -/
private theorem fin2_eq {α : Type*} {f g : Fin 2 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
  funext (fin2_all h0 h1)

/-- Three-coordinate extensionality helper on `Fin 3`. -/
private theorem fin3_eq {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g :=
  funext (fin_all h0 (fin2_all h1 h2))

/-- Helper evaluating filtered cardinality via an explicit enumeration of `Finset.univ`. -/
private theorem card_filter_univ {α : Type*} [Fintype α] (q : α → Prop) [DecidablePred q]
    (s : Finset α) (hu : (Finset.univ : Finset α) = s) :
    (Finset.univ.filter q).card = (s.filter q).card := by rw [hu]

/-- Ground verification of `staircase32` and `weight32` correspondence at `(3, 2)`. -/
theorem staircase32_verified :
    IsDepthBounded staircase32 ∧ IsDiagramAligned staircase32 ∧ IsBipartiteStaircase staircase32 ∧
      kashiwaraMap 3 2 staircase32.staircase = weight32 := by
  have hbd : IsDepthBounded staircase32 := by simp [IsDepthBounded, staircase32]
  have hdom : IsDominantWeight staircase32.staircase := dominant_of_succ_le
    (fin2_all (by norm_num [staircase32]) (by norm_num [staircase32]))
  have hp_dep : posDepthOf staircase32.staircase = 2 :=
    card_filter_univ _ ({0, 1, 2} : Finset (Fin 3)) rfl
  have hn_dep : negDepthOf staircase32.staircase = 1 :=
    card_filter_univ _ ({0, 1, 2} : Finset (Fin 3)) rfl
  have hal : IsDiagramAligned staircase32 :=
    ⟨fin2_eq rfl rfl, fin2_eq rfl rfl, hp_dep.symm, hn_dep.symm⟩
  have hmap : kashiwaraMap 3 2 staircase32.staircase = weight32 :=
    BipartiteWeight.ext (fin2_eq rfl rfl) (fin2_eq rfl rfl) rfl rfl
  exact ⟨hbd, hal, ⟨hbd, hdom, hal⟩, hmap⟩

/-- Field projections, multiplicity `1`, and rank-`3` Weyl dimension `42` on `staircase32`. -/
theorem staircase32_fields_weyl :
    staircase32.posDepth ≠ staircase32.negDepth ∧
      staircase32.negPart 0 < staircase32.posPart 0 ∧
      fockMultiplicity 3 2 staircase32.staircase = 1 ∧
      weylNumer staircase32.staircase / 2 = 42 := by
  rcases staircase32_verified with ⟨hbd, hal, ⟨_, hdom, _⟩, _⟩
  have hfock : fockMultiplicity 3 2 staircase32.staircase = 1 := by
    refine (fockMultiplicity_eq_one_iff hdom).mpr ?_
    have h1 := hbd.2.2.1
    have h2 := hbd.2.2.2
    have h3 := hal.2.2.1
    have h4 := hal.2.2.2
    omega
  refine ⟨by norm_num [staircase32], by norm_num [staircase32], hfock, ?_⟩
  rw [weylNumer_fin3_eq]
  norm_num [staircase32]

/-- Direct doubled-coordinate affine shift verification linking `staircase32` and `weight32`. -/
theorem weight32_doubled_coords :
    weight32.holoDoubled 0 = 2 * (staircase32.posPart 0 : ℤ) + (weight32.compactRank : ℤ) ∧
      weight32.antiDoubled 0 = 2 * (staircase32.negPart 0 : ℤ) + (weight32.compactRank : ℤ) :=
  ⟨by norm_num [staircase32, weight32], by norm_num [staircase32, weight32]⟩

/-- Ground verification of `IsMetaplecticWeight`, `IsUnitaryWeight`, and `IsImageWeight` at 3,2. -/
theorem weight32_verified :
    IsMetaplecticWeight weight32 ∧ IsUnitaryWeight weight32 ∧ IsImageWeight weight32 ∧
      weight32.doubledShift = 1 := by
  rcases staircase32_verified with ⟨hbd, hal, ⟨_, hdom, _⟩, hmap⟩
  have hcone : IsKashiwaraCone 2 staircase32.staircase :=
    ⟨hdom, hal.2.2.1 ▸ hbd.2.2.1, hal.2.2.2 ▸ hbd.2.2.2⟩
  have himg : IsImageWeight weight32 := hmap ▸ kashiwaraMap_mem_image (by omega) (by omega) hcone
  exact ⟨himg.1.2.2.2.2, himg.1, himg, rfl⟩

/-- Ground verification of `staircase53` and `weight53` at `(5, 3)`. -/
theorem staircase53_verified :
    IsBipartiteStaircase staircase53 ∧ kashiwaraMap 5 3 staircase53.staircase = weight53 ∧
      IsImageWeight weight53 ∧ fockMultiplicity 5 3 staircase53.staircase = 1 := by
  have hbd : IsDepthBounded staircase53 := by simp [IsDepthBounded, staircase53]
  have hdom : IsDominantWeight staircase53.staircase := dominant_of_succ_le
    (fin_all (by norm_num [staircase53]) (fin_all (by norm_num [staircase53])
      (fin2_all (by norm_num [staircase53]) (by norm_num [staircase53]))))
  have hp_dep : posDepthOf staircase53.staircase = 1 :=
    card_filter_univ _ ({0, 1, 2, 3, 4} : Finset (Fin 5)) rfl
  have hn_dep : negDepthOf staircase53.staircase = 3 :=
    card_filter_univ _ ({0, 1, 2, 3, 4} : Finset (Fin 5)) rfl
  have hal : IsDiagramAligned staircase53 :=
    ⟨fin3_eq rfl rfl rfl, fin3_eq rfl rfl rfl, hp_dep.symm, hn_dep.symm⟩
  have hmap : kashiwaraMap 5 3 staircase53.staircase = weight53 :=
    BipartiteWeight.ext (fin3_eq rfl rfl rfl) (fin3_eq rfl rfl rfl) rfl rfl
  have hcone : IsKashiwaraCone 3 staircase53.staircase := ⟨hdom, by omega, by omega⟩
  exact ⟨⟨hbd, hdom, hal⟩, hmap, hmap ▸ kashiwaraMap_mem_image (by omega) (by omega) hcone,
    (fockMultiplicity_eq_one_iff hdom).mpr (by omega)⟩

/-- Ground verification of `staircase63` and `weight63` at `(6, 3)`. -/
theorem staircase63_verified :
    IsBipartiteStaircase staircase63 ∧ kashiwaraMap 6 3 staircase63.staircase = weight63 ∧
      IsImageWeight weight63 ∧ fockMultiplicity 6 3 staircase63.staircase = 1 := by
  have hbd : IsDepthBounded staircase63 := by simp [IsDepthBounded, staircase63]
  have hdom : IsDominantWeight staircase63.staircase := dominant_of_succ_le
    (fin_all (by norm_num [staircase63]) (fin_all (by norm_num [staircase63])
      (fin_all (by norm_num [staircase63])
        (fin2_all (by norm_num [staircase63]) (by norm_num [staircase63])))))
  have hp_dep : posDepthOf staircase63.staircase = 3 :=
    card_filter_univ _ ({0, 1, 2, 3, 4, 5} : Finset (Fin 6)) rfl
  have hn_dep : negDepthOf staircase63.staircase = 2 :=
    card_filter_univ _ ({0, 1, 2, 3, 4, 5} : Finset (Fin 6)) rfl
  have hal : IsDiagramAligned staircase63 :=
    ⟨fin3_eq rfl rfl rfl, fin3_eq rfl rfl rfl, hp_dep.symm, hn_dep.symm⟩
  have hmap : kashiwaraMap 6 3 staircase63.staircase = weight63 :=
    BipartiteWeight.ext (fin3_eq rfl rfl rfl) (fin3_eq rfl rfl rfl) rfl rfl
  have hcone : IsKashiwaraCone 3 staircase63.staircase := ⟨hdom, by omega, by omega⟩
  exact ⟨⟨hbd, hdom, hal⟩, hmap, hmap ▸ kashiwaraMap_mem_image (by omega) (by omega) hcone,
    (fockMultiplicity_eq_one_iff hdom).mpr (by omega)⟩

/-- Pairwise distinctness of depths, compact ranks, and shifts across ground realizations. -/
theorem ground_pairs_distinct :
    staircase32.posDepth ≠ staircase53.posDepth ∧
      staircase53.posDepth ≠ staircase63.posDepth ∧
      weight32.compactRank ≠ weight53.compactRank ∧
      weight53.compactRank ≠ weight63.compactRank :=
  ⟨by norm_num [staircase32, staircase53], by norm_num [staircase53, staircase63],
    by norm_num [weight32, weight53], by norm_num [weight53, weight63]⟩

/-- Pairwise distinctness of doubled Siegel-Weil shifts across ground weight realizations. -/
theorem ground_shifts_distinct :
    weight32.doubledShift ≠ weight53.doubledShift ∧
      weight53.doubledShift ≠ weight63.doubledShift :=
  ⟨by norm_num [weight32, weight53], by norm_num [weight53, weight63]⟩

/-- Arithmetic progression of Siegel-Weil points across `p ∈ {1, 2, 3, 4}` at `r = 2`. -/
theorem ground_siegel_weil_ladder :
    siegelWeilPoint 1 2 = -1 / 2 ∧ siegelWeilPoint 2 2 = 0 ∧
      siegelWeilPoint 3 2 = 1 / 2 ∧ siegelWeilPoint 4 2 = 1 := by
  unfold siegelWeilPoint
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Wallach singular unitary ground specialization for `(U(2), U(3, 3))` (`s₀ = -1 / 2`). -/
theorem ground_u23_wallach_unitary :
    siegelWeilPoint 2 3 = -1 / 2 ∧ fockMultiplicity 2 3 (0 : Fin 2 → ℤ) = 1 ∧
      ratLowestWeight 2 3 (0 : Fin 2 → ℤ) = (fun _ => 1, fun _ => 1) ∧
      ∀ lam : Fin 2 → ℤ, IsDominantWeight lam → fockMultiplicity 2 3 lam = 1 := by
  have hs : siegelWeilPoint 2 3 = -1 / 2 := by
    unfold siegelWeilPoint
    norm_num
  have htriv := trivial_char_parallel_weight (p := 2) (r := 3) (by omega) (by omega)
  refine ⟨hs, htriv.2.1, Prod.ext (funext fun j => ?_) (funext fun j => ?_), fun lam hdom => ?_⟩
  · have h := congrFun (congrArg Prod.fst htriv.2.2.1) j
    norm_num at h ⊢
    exact h
  · have h := congrFun (congrArg Prod.snd htriv.2.2.1) j
    norm_num at h ⊢
    exact h
  · have hcap := posDepthOf_add_negDepthOf_le lam
    exact (fockMultiplicity_eq_one_iff hdom).mpr (by omega)

/-- Critical central Siegel-Weil ground specialization for `(U(2), U(2, 2))` (`s₀ = 0`). -/
theorem ground_u22_critical_point :
    fockMultiplicity 2 2 (0 : Fin 2 → ℤ) = 1 ∧
      ratLowestWeight 2 2 (0 : Fin 2 → ℤ) = (fun _ => 1, fun _ => 1) ∧
      ∀ lam : Fin 2 → ℤ, IsDominantWeight lam → fockMultiplicity 2 2 lam = 1 := by
  have htriv := trivial_char_parallel_weight (p := 2) (r := 2) (by omega) (by omega)
  refine ⟨htriv.2.1, Prod.ext (funext fun j => ?_) (funext fun j => ?_), fun lam hdom => ?_⟩
  · have h := congrFun (congrArg Prod.fst htriv.2.2.1) j
    norm_num at h ⊢
    exact h
  · have h := congrFun (congrArg Prod.snd htriv.2.2.1) j
    norm_num at h ⊢
    exact h
  · have hcap := posDepthOf_add_negDepthOf_le lam
    exact (fockMultiplicity_eq_one_iff hdom).mpr (by omega)

/-- Holomorphic discrete series Weyl dimension `875` vs depth-exceeded vanishing at `(4, 2)`. -/
theorem ground_u42_sharpness_split :
    fockMultiplicity 4 2 admissible42 = 1 ∧ weylNumer admissible42 / 12 = 875 ∧
      IsDominantWeight exceeded42 ∧ fockMultiplicity 4 2 exceeded42 = 0 := by
  have hdom_adm : IsDominantWeight admissible42 := dominant_of_succ_le
    (fin_all (by norm_num [admissible42])
      (fin2_all (by norm_num [admissible42]) (by norm_num [admissible42])))
  have hp_adm : posDepthOf admissible42 = 1 :=
    card_filter_univ _ ({0, 1, 2, 3} : Finset (Fin 4)) rfl
  have hn_adm : negDepthOf admissible42 = 2 :=
    card_filter_univ _ ({0, 1, 2, 3} : Finset (Fin 4)) rfl
  have hdom_exc : IsDominantWeight exceeded42 := dominant_of_succ_le
    (fin_all (by norm_num [exceeded42])
      (fin2_all (by norm_num [exceeded42]) (by norm_num [exceeded42])))
  have hp_exc : posDepthOf exceeded42 = 3 :=
    card_filter_univ _ ({0, 1, 2, 3} : Finset (Fin 4)) rfl
  have hweyl : weylNumer admissible42 = 10500 := by
    unfold weylNumer posRootPairs
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    simp only [Fin.prod_univ_four, Fin.isValue, shiftedCoord_apply]
    rfl
  have hdiv12 : weylNumer admissible42 / 12 = 875 := by
    rw [hweyl]
    norm_num
  exact ⟨(fockMultiplicity_eq_one_iff hdom_adm).mpr (by omega), hdiv12,
    hdom_exc, (fockMultiplicity_eq_zero_iff hdom_exc).mpr (Or.inl (by omega))⟩

end RepresentationTheory.RealReductive.KashiwaraHighestWeight

end

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.PNat.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FinCases

/-!
# Discrete and Colored Down-Right Line Ensembles

This module formalizes discrete down-right line ensembles indexed by `ℕ+` on a subset `I ⊆ ℤ`,
multi-color families of line ensembles (`ColoredLineEnsemble`) whose consecutive color
differences remain line ensembles, their explicit bijection with tuples of difference layers,
simplicity (unit downward steps), box compatibility outside a finite rectangle
`⟦i, j⟧ × (⟦u, v⟧ ∩ I)`, and sharp finiteness theorems for sets of box-compatible ensembles.

All results are proved under standard Lean axioms.

## Main Definitions

* `ProbabilityTheory.DiscreteLineEnsemble`: A family of integer-valued curves `ℕ+ → I → ℤ`
  that is antitone in the curve index `k` and antitone along consecutive integer sites `x, x + 1`.
* `ProbabilityTheory.DiscreteLineEnsemble.IsSimple`: Unit-step condition requiring every
  consecutive site decrement `L_k(x) - L_k(x + 1)` to be at most `1` (hence in `{0, 1}`).
* `ProbabilityTheory.ColoredLineEnsemble`: An `n`-color family of discrete line ensembles
  `L^{(0)}, …, L^{(n-1)}` such that every consecutive color difference
  `Λ^{(c)} = L^{(c)} - L^{(c+1)}` (with `L^{(n)} = 0`) is also a discrete line ensemble.
* `ProbabilityTheory.ColoredLineEnsemble.diffLayerEquiv`: Explicit equivalence
  `ColoredLineEnsemble n I ≃ (Fin n → DiscreteLineEnsemble I)` between colored ensembles and
  their tuples of difference layers.
* `ProbabilityTheory.ColoredLineEnsemble.IsBoxCompatible`: Agreement of two colored line
  ensembles at all sites outside a finite rectangle `⟦i, j⟧ × ⟦u, v⟧`.

## Main Results

* `ProbabilityTheory.DiscreteLineEnsemble.sub_le_of_isSimple`: Lipschitz bound
  `L_k(x) - L_k(y) ≤ y - x` for simple line ensembles on an order-connected domain `I`.
* `ProbabilityTheory.ColoredLineEnsemble.layer_eq_sum_diffLayer`: Reconstruction of each color
  layer as the suffix sum of difference layers.
* `ProbabilityTheory.ColoredLineEnsemble.IsSimple.diffLayer_isSimple`: Every difference layer
  of a simple colored line ensemble is simple.
* `ProbabilityTheory.ColoredLineEnsemble.finite_boxCompatibleSet`: Finiteness of the set of
  box-compatible colored line ensembles whenever `1 < i` or `u - 1 ∈ I`.
* `ProbabilityTheory.ColoredLineEnsemble.finite_simple_boxCompatibleSet`: Finiteness of the set
  of simple box-compatible colored line ensembles whenever `1 < i`, `u - 1 ∈ I`, or `v + 1 ∈ I`.
* `ProbabilityTheory.ColoredLineEnsemble.infinite_boxCompatibleSet_zero_without_upper_boundary`:
  Sharpness witness showing that without `1 < i`, `u - 1 ∈ I`, or simplicity, the set of
  box-compatible ensembles can be infinite even when `v + 1 ∈ I`.
-/

namespace ProbabilityTheory

public section

/-! ### Discrete Down-Right Line Ensembles -/

/-- A discrete down-right line ensemble on a subset `I ⊆ ℤ` consists of curves
`curve k : I → ℤ` indexed by `k : ℕ+` that are antitone in the curve index `k` and
antitone along consecutive integer sites `x, x + 1 ∈ I`. -/
@[ext]
structure DiscreteLineEnsemble (I : Set ℤ) where
  /-- The value of the `k`-th curve at site `x ∈ I`. -/
  curve : ℕ+ → I → ℤ
  /-- The curves are weakly ordered downward in the curve index: `L_{k+1}(x) ≤ L_k(x)`. -/
  antitone_index : ∀ (k : ℕ+) (x : I), curve (k + 1) x ≤ curve k x
  /-- Each curve is weakly decreasing across adjacent integer sites: `L_k(x + 1) ≤ L_k(x)`. -/
  antitone_site : ∀ (k : ℕ+) (x : ℤ) (hx : x ∈ I) (hx1 : x + 1 ∈ I),
    curve k ⟨x + 1, hx1⟩ ≤ curve k ⟨x, hx⟩

namespace DiscreteLineEnsemble

/-- The identically zero discrete line ensemble on `I`. -/
def zero (I : Set ℤ) : DiscreteLineEnsemble I where
  curve _ _ := 0
  antitone_index _ _ := le_rfl
  antitone_site _ _ _ _ := le_rfl

/-- Evaluation of the zero discrete line ensemble. -/
@[simp, grind =]
theorem zero_curve (I : Set ℤ) (k : ℕ+) (x : I) :
    (DiscreteLineEnsemble.zero I).curve k x = 0 := by
  rfl

/-- Monotonicity of a discrete line ensemble in the curve index: if `k₁ ≤ k₂`, then
`L.curve k₂ x ≤ L.curve k₁ x`. -/
theorem curve_antitone_index_of_le {I : Set ℤ} (L : DiscreteLineEnsemble I)
    {k₁ k₂ : ℕ+} (hk : k₁ ≤ k₂) (x : I) :
    L.curve k₂ x ≤ L.curve k₁ x := by
  have hk1pos : 0 < (k₁ : ℕ) := k₁.2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (k₁ : ℕ) ≤ (k₂ : ℕ) from hk)
  clear hk
  induction d generalizing k₂ with
  | zero =>
    have hEq : k₂ = k₁ := PNat.eq (by omega)
    subst hEq
    exact le_rfl
  | succ d ih =>
    let k' : ℕ+ := ⟨(k₁ : ℕ) + d, by omega⟩
    have hk2 : k₂ = k' + 1 := PNat.eq (by
      change (k₂ : ℕ) = (k₁ : ℕ) + d + 1
      omega)
    rw [hk2]
    exact (L.antitone_index k' x).trans (ih rfl)

/-- Monotonicity of a discrete line ensemble along sites of an order-connected subset `I ⊆ ℤ`:
if `x ≤ y` in `I`, then `L.curve k ⟨y, hy⟩ ≤ L.curve k ⟨x, hx⟩`. -/
theorem curve_antitone_site_of_le {I : Set ℤ} (hI : I.OrdConnected)
    (L : DiscreteLineEnsemble I) (k : ℕ+) {x y : ℤ}
    (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) :
    L.curve k ⟨y, hy⟩ ≤ L.curve k ⟨x, hx⟩ := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxy)
  have hy_eq : y = x + n := by omega
  induction n generalizing y with
  | zero =>
    have hEq : y = x := by omega
    subst hEq
    exact le_rfl
  | succ n ih =>
    have hmid : x + (n : ℤ) ∈ I := hI.out hx hy ⟨by omega, by omega⟩
    have hy' : x + (n : ℤ) + 1 = y := by omega
    have hstep : L.curve k ⟨y, hy⟩ ≤ L.curve k ⟨x + (n : ℤ), hmid⟩ := by
      have h1 : x + (n : ℤ) + 1 ∈ I := hy'.symm ▸ hy
      have h2 := L.antitone_site k (x + (n : ℤ)) hmid h1
      have hsub : (⟨x + (n : ℤ) + 1, h1⟩ : I) = ⟨y, hy⟩ := Subtype.ext hy'
      rwa [hsub] at h2
    exact hstep.trans (ih hmid (by omega) (by omega) rfl)

/-- A discrete line ensemble is *simple* if every consecutive site step decreases by at most `1`. -/
def IsSimple {I : Set ℤ} (L : DiscreteLineEnsemble I) : Prop :=
  ∀ (k : ℕ+) (x : ℤ) (hx : x ∈ I) (hx1 : x + 1 ∈ I),
    L.curve k ⟨x, hx⟩ - L.curve k ⟨x + 1, hx1⟩ ≤ 1

/-- Definitional characterization of simplicity for a discrete line ensemble. -/
theorem isSimple_def {I : Set ℤ} (L : DiscreteLineEnsemble I) :
    L.IsSimple ↔
      ∀ (k : ℕ+) (x : ℤ) (hx : x ∈ I) (hx1 : x + 1 ∈ I),
        L.curve k ⟨x, hx⟩ - L.curve k ⟨x + 1, hx1⟩ ≤ 1 :=
  Iff.rfl

/-- A discrete line ensemble is simple if and only if every consecutive site decrement lies
in `{0, 1}`. -/
theorem isSimple_iff_mem_zero_one {I : Set ℤ} (L : DiscreteLineEnsemble I) :
    L.IsSimple ↔
      ∀ (k : ℕ+) (x : ℤ) (hx : x ∈ I) (hx1 : x + 1 ∈ I),
        L.curve k ⟨x, hx⟩ - L.curve k ⟨x + 1, hx1⟩ ∈ ({0, 1} : Set ℤ) := by
  rw [isSimple_def]
  constructor
  · intro hL k x hx hx1
    have hle1 := hL k x hx hx1
    have hge0 : 0 ≤ L.curve k ⟨x, hx⟩ - L.curve k ⟨x + 1, hx1⟩ :=
      sub_nonneg.mpr (L.antitone_site k x hx hx1)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · intro hL k x hx hx1
    have hmem := hL k x hx hx1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    omega

/-- The identically zero discrete line ensemble is simple. -/
@[simp]
theorem isSimple_zero (I : Set ℤ) : (DiscreteLineEnsemble.zero I).IsSimple := by
  intro k x hx hx1
  simp

/-- Lipschitz bound for a simple discrete line ensemble on an order-connected domain `I`:
if `x ≤ y` in `I`, then `L.curve k ⟨x, hx⟩ - L.curve k ⟨y, hy⟩ ≤ y - x`. -/
theorem sub_le_of_isSimple {I : Set ℤ} (hI : I.OrdConnected)
    {L : DiscreteLineEnsemble I} (hL : L.IsSimple) (k : ℕ+)
    {x y : ℤ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≤ y) :
    L.curve k ⟨x, hx⟩ - L.curve k ⟨y, hy⟩ ≤ y - x := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxy)
  have hy_eq : y = x + n := by omega
  induction n generalizing y with
  | zero =>
    have hEq : y = x := by omega
    subst hEq
    simp
  | succ n ih =>
    have hmid : x + (n : ℤ) ∈ I := hI.out hx hy ⟨by omega, by omega⟩
    have hy' : x + (n : ℤ) + 1 = y := by omega
    have h1 : x + (n : ℤ) + 1 ∈ I := hy'.symm ▸ hy
    have hstep : L.curve k ⟨x + (n : ℤ), hmid⟩ - L.curve k ⟨y, hy⟩ ≤ 1 := by
      have h2 := hL k (x + (n : ℤ)) hmid h1
      have hsub : (⟨x + (n : ℤ) + 1, h1⟩ : I) = ⟨y, hy⟩ := Subtype.ext hy'
      rwa [hsub] at h2
    have hprev := ih hmid (by omega) (by omega) rfl
    omega

end DiscreteLineEnsemble

/-! ### Colored Families of Line Ensembles -/

/-- An `n`-colored family of discrete line ensembles on `I ⊆ ℤ` consists of `n` discrete line
ensembles `layer 0, …, layer (n - 1)` such that every consecutive color difference
`layer c - layer (c + 1)` (with `layer n = 0`) is also a discrete line ensemble. -/
@[ext]
structure ColoredLineEnsemble (n : ℕ) (I : Set ℤ) where
  /-- The discrete line ensemble associated to each color `c : Fin n`. -/
  layer : Fin n → DiscreteLineEnsemble I
  /-- Each consecutive color difference is antitone in the curve index `k`. -/
  diff_antitone_index : ∀ (c : Fin n) (k : ℕ+) (x : I),
    (layer c).curve (k + 1) x -
        (if h : c.1 + 1 < n then (layer ⟨c.1 + 1, h⟩).curve (k + 1) x else 0) ≤
      (layer c).curve k x -
        (if h : c.1 + 1 < n then (layer ⟨c.1 + 1, h⟩).curve k x else 0)
  /-- Each consecutive color difference is antitone along adjacent integer sites. -/
  diff_antitone_site : ∀ (c : Fin n) (k : ℕ+) (x : ℤ) (hx : x ∈ I) (hx1 : x + 1 ∈ I),
    (layer c).curve k ⟨x + 1, hx1⟩ -
        (if h : c.1 + 1 < n then (layer ⟨c.1 + 1, h⟩).curve k ⟨x + 1, hx1⟩ else 0) ≤
      (layer c).curve k ⟨x, hx⟩ -
        (if h : c.1 + 1 < n then (layer ⟨c.1 + 1, h⟩).curve k ⟨x, hx⟩ else 0)

namespace ColoredLineEnsemble

/-- The curve value of color `c : ℕ`, extended by `0` for `c ≥ n`. -/
def layerOrZero {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I)
    (c : ℕ) (k : ℕ+) (x : I) : ℤ :=
  if h : c < n then (L.layer ⟨c, h⟩).curve k x else 0

/-- Definitional unfolding of `layerOrZero`. -/
theorem layerOrZero_def {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I)
    (c : ℕ) (k : ℕ+) (x : I) :
    L.layerOrZero c k x = if h : c < n then (L.layer ⟨c, h⟩).curve k x else 0 := by
  rfl

/-- Evaluation of `layerOrZero` at an in-range color `c < n`. -/
@[simp, grind =]
theorem layerOrZero_of_lt {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I)
    {c : ℕ} (hc : c < n) (k : ℕ+) (x : I) :
    L.layerOrZero c k x = (L.layer ⟨c, hc⟩).curve k x := by
  rw [layerOrZero_def]
  split_ifs
  rfl

/-- Evaluation of `layerOrZero` at an out-of-range color `n ≤ c`. -/
@[simp, grind =]
theorem layerOrZero_of_ge {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I)
    {c : ℕ} (hc : n ≤ c) (k : ℕ+) (x : I) :
    L.layerOrZero c k x = 0 := by
  rw [layerOrZero_def]
  split_ifs
  · omega
  · rfl

/-- The `c`-th difference layer `Λ^{(c)} = L^{(c)} - L^{(c + 1)}` (with `L^{(n)} = 0`) as a
discrete line ensemble. -/
def diffLayer {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I) (c : Fin n) :
    DiscreteLineEnsemble I where
  curve k x := L.layerOrZero c.1 k x - L.layerOrZero (c.1 + 1) k x
  antitone_index k x := by
    simpa [layerOrZero_def, c.2] using L.diff_antitone_index c k x
  antitone_site k x hx hx1 := by
    simpa [layerOrZero_def, c.2] using L.diff_antitone_site c k x hx hx1

/-- Curve values of the `c`-th difference layer. -/
@[simp, grind =]
theorem diffLayer_curve {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I)
    (c : Fin n) (k : ℕ+) (x : I) :
    (L.diffLayer c).curve k x = L.layerOrZero c.1 k x - L.layerOrZero (c.1 + 1) k x := by
  rfl

private theorem filter_ge_succ_split {n : ℕ} (c : Fin n) :
    Finset.univ.filter (fun c' : Fin n ↦ c.1 ≤ c'.1) =
      insert c (Finset.univ.filter (fun c' : Fin n ↦ c.1 + 1 ≤ c'.1)) := by
  ext c'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    by_cases hEq : c' = c
    · exact Or.inl hEq
    · right
      have hne : c'.1 ≠ c.1 := fun hval ↦ hEq (Fin.ext hval)
      omega
  · rintro (rfl | h)
    · exact le_rfl
    · omega

private theorem not_mem_filter_ge_succ {n : ℕ} (c : Fin n) :
    c ∉ Finset.univ.filter (fun c' : Fin n ↦ c.1 + 1 ≤ c'.1) := by
  simp

private theorem layerOrZero_eq_sum_diffLayer_aux {n : ℕ} {I : Set ℤ}
    (L : ColoredLineEnsemble n I) (k : ℕ+) (x : I) :
    ∀ (d m : ℕ), m + d = n →
      L.layerOrZero m k x =
        ∑ c' ∈ Finset.univ.filter (fun c' : Fin n ↦ m ≤ c'.1),
          (L.diffLayer c').curve k x := by
  intro d
  induction d with
  | zero =>
    intro m hm
    have hge : n ≤ m := by omega
    rw [layerOrZero_of_ge L hge]
    have hempty : Finset.univ.filter (fun c' : Fin n ↦ m ≤ c'.1) = ∅ := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := c'.2
      omega
    rw [hempty, Finset.sum_empty]
  | succ d ih =>
    intro m hm
    have hlt : m < n := by omega
    let c : Fin n := ⟨m, hlt⟩
    rw [filter_ge_succ_split c, Finset.sum_insert (not_mem_filter_ge_succ c)]
    have htail := ih (m + 1) (by omega)
    rw [← htail, diffLayer_curve]
    change L.layerOrZero m k x =
      (L.layerOrZero m k x - L.layerOrZero (m + 1) k x) + L.layerOrZero (m + 1) k x
    omega

/-- Reconstruction of each color layer as the suffix sum of difference layers:
`L^{(c)}_k(x) = ∑_{c' ≥ c} Λ^{(c')}_k(x)`. -/
theorem layer_eq_sum_diffLayer {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I)
    (c : Fin n) (k : ℕ+) (x : I) :
    (L.layer c).curve k x =
      ∑ c' ∈ Finset.univ.filter (fun c' : Fin n ↦ c ≤ c'), (L.diffLayer c').curve k x := by
  have h := layerOrZero_eq_sum_diffLayer_aux L k x (n - c.1) c.1 (by omega)
  rw [layerOrZero_of_lt L c.2] at h
  simpa only [Fin.le_def] using h

private theorem suffix_sum_sub_next {n : ℕ} (f : Fin n → ℤ) (c : Fin n) :
    (∑ c' ∈ Finset.univ.filter (fun c' : Fin n ↦ c ≤ c'), f c') -
      (if h : c.1 + 1 < n then
        ∑ c' ∈ Finset.univ.filter (fun c' : Fin n ↦ (⟨c.1 + 1, h⟩ : Fin n) ≤ c'), f c'
      else 0) = f c := by
  have hsplit : Finset.univ.filter (fun c' : Fin n ↦ c ≤ c') =
      insert c (Finset.univ.filter (fun c' : Fin n ↦ c.1 + 1 ≤ c'.1)) := by
    simpa only [Fin.le_def] using filter_ge_succ_split c
  rw [hsplit, Finset.sum_insert (not_mem_filter_ge_succ c)]
  split_ifs with h
  · have hEq : Finset.univ.filter (fun c' : Fin n ↦ c.1 + 1 ≤ c'.1) =
        Finset.univ.filter (fun c' : Fin n ↦ (⟨c.1 + 1, h⟩ : Fin n) ≤ c') := by
      ext c'
      simp [Fin.le_def]
    rw [hEq]
    omega
  · have hempty : Finset.univ.filter (fun c' : Fin n ↦ c.1 + 1 ≤ c'.1) = ∅ := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := c'.2
      omega
    rw [hempty, Finset.sum_empty]
    omega

/-- Reconstruct an `n`-colored line ensemble from an arbitrary tuple `Λ` of `n` discrete line
ensembles by taking suffix sums `L^{(c)} = ∑_{c' ≥ c} Λ^{(c')}`. -/
def ofDiffLayers {n : ℕ} {I : Set ℤ} (Λ : Fin n → DiscreteLineEnsemble I) :
    ColoredLineEnsemble n I where
  layer c :=
    { curve := fun k x ↦
        ∑ c' ∈ Finset.univ.filter (fun c' : Fin n ↦ c ≤ c'), (Λ c').curve k x
      antitone_index := fun k x ↦
        Finset.sum_le_sum fun c' _ ↦ (Λ c').antitone_index k x
      antitone_site := fun k x hx hx1 ↦
        Finset.sum_le_sum fun c' _ ↦ (Λ c').antitone_site k x hx hx1 }
  diff_antitone_index c k x := by
    have h1 := suffix_sum_sub_next (fun c' ↦ (Λ c').curve (k + 1) x) c
    have h2 := suffix_sum_sub_next (fun c' ↦ (Λ c').curve k x) c
    dsimp only at h1 h2 ⊢
    rw [h1, h2]
    exact (Λ c).antitone_index k x
  diff_antitone_site c k x hx hx1 := by
    have h1 := suffix_sum_sub_next (fun c' ↦ (Λ c').curve k ⟨x + 1, hx1⟩) c
    have h2 := suffix_sum_sub_next (fun c' ↦ (Λ c').curve k ⟨x, hx⟩) c
    dsimp only at h1 h2 ⊢
    rw [h1, h2]
    exact (Λ c).antitone_site k x hx hx1

/-- Curve values of the colored line ensemble constructed from difference layers `Λ`. -/
@[simp, grind =]
theorem ofDiffLayers_layer_curve {n : ℕ} {I : Set ℤ} (Λ : Fin n → DiscreteLineEnsemble I)
    (c : Fin n) (k : ℕ+) (x : I) :
    ((ofDiffLayers Λ).layer c).curve k x =
      ∑ c' ∈ Finset.univ.filter (fun c' : Fin n ↦ c ≤ c'), (Λ c').curve k x := by
  rfl

/-- Taking difference layers after `ofDiffLayers` recovers the original tuple `Λ`. -/
@[simp, grind =]
theorem diffLayer_ofDiffLayers {n : ℕ} {I : Set ℤ} (Λ : Fin n → DiscreteLineEnsemble I)
    (c : Fin n) :
    (ofDiffLayers Λ).diffLayer c = Λ c := by
  ext k x
  rw [diffLayer_curve, layerOrZero_of_lt _ c.2, layerOrZero_def]
  exact suffix_sum_sub_next (fun c' ↦ (Λ c').curve k x) c

/-- Reconstructing a colored line ensemble from its difference layers recovers `L`. -/
@[simp, grind =]
theorem ofDiffLayers_diffLayer {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I) :
    ofDiffLayers L.diffLayer = L := by
  ext c k x
  rw [ofDiffLayers_layer_curve, ← L.layer_eq_sum_diffLayer c k x]

/-- Explicit equivalence between `n`-colored line ensembles on `I` and `n`-tuples of discrete
line ensembles (their consecutive color differences). -/
def diffLayerEquiv (n : ℕ) (I : Set ℤ) :
    ColoredLineEnsemble n I ≃ (Fin n → DiscreteLineEnsemble I) where
  toFun := ColoredLineEnsemble.diffLayer
  invFun := ColoredLineEnsemble.ofDiffLayers
  left_inv := ColoredLineEnsemble.ofDiffLayers_diffLayer
  right_inv Λ := funext (ColoredLineEnsemble.diffLayer_ofDiffLayers Λ)

/-- Forward evaluation of `diffLayerEquiv`. -/
@[simp, grind =]
theorem diffLayerEquiv_apply {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I) :
    diffLayerEquiv n I L = L.diffLayer := by
  rfl

/-- Inverse evaluation of `diffLayerEquiv`. -/
@[simp, grind =]
theorem diffLayerEquiv_symm_apply {n : ℕ} {I : Set ℤ}
    (Λ : Fin n → DiscreteLineEnsemble I) :
    (diffLayerEquiv n I).symm Λ = ofDiffLayers Λ := by
  rfl

/-- The identically zero `n`-colored line ensemble on `I`. -/
def zero (n : ℕ) (I : Set ℤ) : ColoredLineEnsemble n I where
  layer _ := DiscreteLineEnsemble.zero I
  diff_antitone_index _ _ _ := by simp
  diff_antitone_site _ _ _ _ _ := by simp

/-- Each layer of the zero colored line ensemble is the zero discrete line ensemble. -/
@[simp, grind =]
theorem zero_layer (n : ℕ) (I : Set ℤ) (c : Fin n) :
    (ColoredLineEnsemble.zero n I).layer c = DiscreteLineEnsemble.zero I := by
  rfl

/-- Every extended layer value of the zero colored line ensemble is `0`. -/
@[simp]
theorem zero_layerOrZero (n : ℕ) (I : Set ℤ) (c : ℕ) (k : ℕ+) (x : I) :
    (ColoredLineEnsemble.zero n I).layerOrZero c k x = 0 := by
  rw [layerOrZero_def]
  split_ifs <;> simp

/-- Every difference layer of the zero colored line ensemble is the zero discrete line
ensemble. -/
@[simp]
theorem zero_diffLayer (n : ℕ) (I : Set ℤ) (c : Fin n) :
    (ColoredLineEnsemble.zero n I).diffLayer c = DiscreteLineEnsemble.zero I := by
  ext k x
  simp

/-- A colored line ensemble is *simple* if every color layer `L.layer c` is simple. -/
def IsSimple {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I) : Prop :=
  ∀ c : Fin n, (L.layer c).IsSimple

/-- Definitional characterization of simplicity for a colored line ensemble. -/
theorem isSimple_def {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I) :
    L.IsSimple ↔ ∀ c : Fin n, (L.layer c).IsSimple :=
  Iff.rfl

/-- Coordinate characterization of simplicity for a colored line ensemble. -/
theorem isSimple_iff {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I) :
    L.IsSimple ↔
      ∀ (c : Fin n) (k : ℕ+) (x : ℤ) (hx : x ∈ I) (hx1 : x + 1 ∈ I),
        (L.layer c).curve k ⟨x, hx⟩ - (L.layer c).curve k ⟨x + 1, hx1⟩ ≤ 1 :=
  Iff.rfl

/-- The identically zero colored line ensemble is simple. -/
@[simp]
theorem isSimple_zero (n : ℕ) (I : Set ℤ) : (ColoredLineEnsemble.zero n I).IsSimple :=
  fun _ ↦ DiscreteLineEnsemble.isSimple_zero I

/-- If a colored line ensemble is simple, then every consecutive difference layer
`L.diffLayer c` is also simple. -/
theorem IsSimple.diffLayer_isSimple {n : ℕ} {I : Set ℤ} {L : ColoredLineEnsemble n I}
    (hL : L.IsSimple) (c : Fin n) :
    (L.diffLayer c).IsSimple := by
  intro k x hx hx1
  rw [diffLayer_curve, diffLayer_curve, layerOrZero_of_lt L c.2, layerOrZero_of_lt L c.2]
  simp only [Fin.eta]
  have hc : (L.layer c).curve k ⟨x, hx⟩ - (L.layer c).curve k ⟨x + 1, hx1⟩ ≤ 1 :=
    hL c k x hx hx1
  have hnext : 0 ≤ L.layerOrZero (c.1 + 1) k ⟨x, hx⟩ -
      L.layerOrZero (c.1 + 1) k ⟨x + 1, hx1⟩ := by
    by_cases hlt : c.1 + 1 < n
    · rw [layerOrZero_of_lt L hlt, layerOrZero_of_lt L hlt]
      exact sub_nonneg.mpr ((L.layer ⟨c.1 + 1, hlt⟩).antitone_site k x hx hx1)
    · have hge : n ≤ c.1 + 1 := Nat.not_lt.mp hlt
      rw [layerOrZero_of_ge L hge, layerOrZero_of_ge L hge]
      simp
  omega

/-! ### Box Compatibility and Finiteness -/

/-- Two colored line ensembles `L` and `l` are *box-compatible* on the rectangle
`⟦i, j⟧ × ⟦u, v⟧` if all their color layers agree at every `(k, x)` outside
`⟦i, j⟧ × ⟦u, v⟧`. -/
def IsBoxCompatible {n : ℕ} {I : Set ℤ} (L l : ColoredLineEnsemble n I)
    (i j : ℕ+) (u v : ℤ) : Prop :=
  ∀ (c : Fin n) (k : ℕ+) (x : I),
    ¬ ((i ≤ k ∧ k ≤ j) ∧ (u ≤ x.1 ∧ x.1 ≤ v)) →
      (L.layer c).curve k x = (l.layer c).curve k x

/-- Definitional characterization of box compatibility. -/
theorem isBoxCompatible_def {n : ℕ} {I : Set ℤ} (L l : ColoredLineEnsemble n I)
    (i j : ℕ+) (u v : ℤ) :
    L.IsBoxCompatible l i j u v ↔
      ∀ (c : Fin n) (k : ℕ+) (x : I),
        ¬ ((i ≤ k ∧ k ≤ j) ∧ (u ≤ x.1 ∧ x.1 ≤ v)) →
          (L.layer c).curve k x = (l.layer c).curve k x :=
  Iff.rfl

/-- Disjunctive exterior characterization of box compatibility. -/
theorem isBoxCompatible_iff {n : ℕ} {I : Set ℤ} (L l : ColoredLineEnsemble n I)
    (i j : ℕ+) (u v : ℤ) :
    L.IsBoxCompatible l i j u v ↔
      ∀ (c : Fin n) (k : ℕ+) (x : I),
        (k < i ∨ j < k ∨ x.1 < u ∨ v < x.1) →
          (L.layer c).curve k x = (l.layer c).curve k x := by
  rw [isBoxCompatible_def]
  constructor
  · intro h c k x hOut
    apply h c k x
    rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rcases hOut with hlt | hgt | hlt | hgt
    · exact not_le_of_gt hlt h1
    · exact not_le_of_gt hgt h2
    · exact not_le_of_gt hlt h3
    · exact not_le_of_gt hgt h4
  · intro h c k x hNot
    apply h c k x
    by_contra hIn
    push Not at hIn
    exact hNot ⟨⟨hIn.1, hIn.2.1⟩, ⟨hIn.2.2.1, hIn.2.2.2⟩⟩

/-- Reflexivity of box compatibility. -/
theorem IsBoxCompatible.refl {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I)
    (i j : ℕ+) (u v : ℤ) :
    L.IsBoxCompatible L i j u v :=
  fun _ _ _ _ ↦ rfl

/-- Symmetry of box compatibility. -/
theorem IsBoxCompatible.symm {n : ℕ} {I : Set ℤ} {L l : ColoredLineEnsemble n I}
    {i j : ℕ+} {u v : ℤ} (h : L.IsBoxCompatible l i j u v) :
    l.IsBoxCompatible L i j u v :=
  fun c k x hx ↦ (h c k x hx).symm

/-- Transitivity of box compatibility. -/
theorem IsBoxCompatible.trans {n : ℕ} {I : Set ℤ} {L l₁ l₂ : ColoredLineEnsemble n I}
    {i j : ℕ+} {u v : ℤ}
    (h₁ : L.IsBoxCompatible l₁ i j u v) (h₂ : l₁.IsBoxCompatible l₂ i j u v) :
    L.IsBoxCompatible l₂ i j u v :=
  fun c k x hx ↦ (h₁ c k x hx).trans (h₂ c k x hx)

/-- The set of all `n`-colored line ensembles on `I` that are box-compatible with `L` on
`⟦i, j⟧ × ⟦u, v⟧`. -/
def boxCompatibleSet {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I)
    (i j : ℕ+) (u v : ℤ) : Set (ColoredLineEnsemble n I) :=
  {l | L.IsBoxCompatible l i j u v}

/-- Definitional characterization of `boxCompatibleSet`. -/
theorem boxCompatibleSet_def {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I)
    (i j : ℕ+) (u v : ℤ) :
    L.boxCompatibleSet i j u v = {l | L.IsBoxCompatible l i j u v} := by
  rfl

/-- Membership in `boxCompatibleSet`. -/
@[simp, grind =]
theorem mem_boxCompatibleSet {n : ℕ} {I : Set ℤ} {L l : ColoredLineEnsemble n I}
    {i j : ℕ+} {u v : ℤ} :
    l ∈ L.boxCompatibleSet i j u v ↔ L.IsBoxCompatible l i j u v :=
  Iff.rfl

/-- Every colored line ensemble belongs to its own `boxCompatibleSet`. -/
theorem self_mem_boxCompatibleSet {n : ℕ} {I : Set ℤ} (L : ColoredLineEnsemble n I)
    (i j : ℕ+) (u v : ℤ) :
    L ∈ L.boxCompatibleSet i j u v :=
  IsBoxCompatible.refl L i j u v

private theorem finite_of_boxCompatible_bounded {n : ℕ} {I : Set ℤ}
    (L : ColoredLineEnsemble n I) {i j : ℕ+} {u v : ℤ}
    {S : Set (ColoredLineEnsemble n I)} (hS : S ⊆ L.boxCompatibleSet i j u v)
    (low high : Fin n × Set.Icc i j × ↑(Set.Icc u v ∩ I) → ℤ)
    (hbound : ∀ l ∈ S, ∀ p : Fin n × Set.Icc i j × ↑(Set.Icc u v ∩ I),
      low p ≤ (l.layer p.1).curve p.2.1.1 ⟨p.2.2.1, p.2.2.2.2⟩ ∧
      (l.layer p.1).curve p.2.1.1 ⟨p.2.2.1, p.2.2.2.2⟩ ≤ high p) :
    S.Finite := by
  let D := Fin n × Set.Icc i j × ↑(Set.Icc u v ∩ I)
  have hIccPNat : (Set.Icc i j).Finite := Set.finite_Icc i j
  have hIccInt : (Set.Icc u v ∩ I).Finite := (Set.finite_Icc u v).subset Set.inter_subset_left
  have : Finite (Set.Icc i j) := hIccPNat.to_subtype
  have : Finite ↑(Set.Icc u v ∩ I) := hIccInt.to_subtype
  have : Finite D := inferInstanceAs (Finite (Fin n × Set.Icc i j × ↑(Set.Icc u v ∩ I)))
  let Φ : ColoredLineEnsemble n I → D → ℤ :=
    fun l p ↦ (l.layer p.1).curve p.2.1.1 ⟨p.2.2.1, p.2.2.2.2⟩
  have hInj : Set.InjOn Φ S := by
    intro l₁ hl₁ l₂ hl₂ hEq
    ext c k x
    by_cases hbox : (i ≤ k ∧ k ≤ j) ∧ (u ≤ x.1 ∧ x.1 ≤ v)
    · let p : D := (c, ⟨k, hbox.1⟩, ⟨x.1, ⟨hbox.2, x.2⟩⟩)
      exact congrFun hEq p
    · have h1 := (hS hl₁) c k x hbox
      have h2 := (hS hl₂) c k x hbox
      exact h1.symm.trans h2
  have hBoxFin : {f : D → ℤ | ∀ p : D, f p ∈ Set.Icc (low p) (high p)}.Finite :=
    Set.Finite.pi' fun p ↦ Set.finite_Icc (low p) (high p)
  have hSub : Φ '' S ⊆ {f : D → ℤ | ∀ p : D, f p ∈ Set.Icc (low p) (high p)} := by
    rintro _ ⟨l, hl, rfl⟩ p
    exact hbound l hl p
  exact Set.Finite.of_finite_image (hBoxFin.subset hSub) hInj

/-- Finiteness of the set of box-compatible colored line ensembles on an order-connected
domain `I` whenever the box has an exterior boundary either above (`1 < i`) or to the left
(`u - 1 ∈ I`). -/
theorem finite_boxCompatibleSet {n : ℕ} {I : Set ℤ} (hI : I.OrdConnected)
    (L : ColoredLineEnsemble n I) {i j : ℕ+} {u v : ℤ}
    (hbd : 1 < i ∨ u - 1 ∈ I) :
    (L.boxCompatibleSet i j u v).Finite := by
  let D := Fin n × Set.Icc i j × ↑(Set.Icc u v ∩ I)
  let low : D → ℤ := fun p ↦ (L.layer p.1).curve (j + 1) ⟨p.2.2.1, p.2.2.2.2⟩
  have hlow : ∀ l ∈ L.boxCompatibleSet i j u v, ∀ p : D,
      low p ≤ (l.layer p.1).curve p.2.1.1 ⟨p.2.2.1, p.2.2.2.2⟩ := by
    intro l hl p
    have hle : p.2.1.1 ≤ j + 1 :=
      le_trans p.2.1.2.2 (le_of_lt (PNat.lt_add_right j 1))
    have hOut : ¬ ((i ≤ j + 1 ∧ j + 1 ≤ j) ∧ (u ≤ p.2.2.1 ∧ p.2.2.1 ≤ v)) := by
      rintro ⟨⟨_, hle'⟩, _⟩
      exact not_le_of_gt (PNat.lt_add_right j 1) hle'
    have hEq := hl p.1 (j + 1) ⟨p.2.2.1, p.2.2.2.2⟩ hOut
    change (L.layer p.1).curve (j + 1) ⟨p.2.2.1, p.2.2.2.2⟩ ≤ _
    rw [hEq]
    exact (l.layer p.1).curve_antitone_index_of_le hle ⟨p.2.2.1, p.2.2.2.2⟩
  rcases hbd with hi | hu
  · let i' : ℕ+ := ⟨(i : ℕ) - 1, by
      have : 1 < (i : ℕ) := hi
      omega⟩
    have hi'_lt : i' < i := by
      change (i : ℕ) - 1 < (i : ℕ)
      have : 1 < (i : ℕ) := hi
      omega
    let high : D → ℤ := fun p ↦ (L.layer p.1).curve i' ⟨p.2.2.1, p.2.2.2.2⟩
    refine finite_of_boxCompatible_bounded L Set.Subset.rfl low high fun l hl p ↦
      ⟨hlow l hl p, ?_⟩
    have hle : i' ≤ p.2.1.1 := le_trans (le_of_lt hi'_lt) p.2.1.2.1
    have hOut : ¬ ((i ≤ i' ∧ i' ≤ j) ∧ (u ≤ p.2.2.1 ∧ p.2.2.1 ≤ v)) := by
      rintro ⟨⟨h1, _⟩, _⟩
      exact not_le_of_gt hi'_lt h1
    have hEq := hl p.1 i' ⟨p.2.2.1, p.2.2.2.2⟩ hOut
    change _ ≤ (L.layer p.1).curve i' ⟨p.2.2.1, p.2.2.2.2⟩
    rw [hEq]
    exact (l.layer p.1).curve_antitone_index_of_le hle ⟨p.2.2.1, p.2.2.2.2⟩
  · let high : D → ℤ := fun p ↦ (L.layer p.1).curve p.2.1.1 ⟨u - 1, hu⟩
    refine finite_of_boxCompatible_bounded L Set.Subset.rfl low high fun l hl p ↦
      ⟨hlow l hl p, ?_⟩
    have hle : u - 1 ≤ p.2.2.1 := by
      have := p.2.2.2.1.1
      omega
    have hOut : ¬ ((i ≤ p.2.1.1 ∧ p.2.1.1 ≤ j) ∧ (u ≤ u - 1 ∧ u - 1 ≤ v)) := by
      rintro ⟨_, ⟨h1, _⟩⟩
      omega
    have hEq := hl p.1 p.2.1.1 ⟨u - 1, hu⟩ hOut
    change _ ≤ (L.layer p.1).curve p.2.1.1 ⟨u - 1, hu⟩
    rw [hEq]
    exact (l.layer p.1).curve_antitone_site_of_le hI p.2.1.1 hu p.2.2.2.2 hle

/-- Finiteness of the set of *simple* box-compatible colored line ensembles on an
order-connected domain `I` whenever at least one of `1 < i`, `u - 1 ∈ I`, or `v + 1 ∈ I`
holds. -/
theorem finite_simple_boxCompatibleSet {n : ℕ} {I : Set ℤ} (hI : I.OrdConnected)
    (L : ColoredLineEnsemble n I) {i j : ℕ+} {u v : ℤ}
    (hbd : 1 < i ∨ u - 1 ∈ I ∨ v + 1 ∈ I) :
    {l : ColoredLineEnsemble n I | l.IsSimple ∧ L.IsBoxCompatible l i j u v}.Finite := by
  rcases hbd with hi | hu | hv
  · exact (finite_boxCompatibleSet hI L (Or.inl hi)).subset fun _ hl ↦ hl.2
  · exact (finite_boxCompatibleSet hI L (Or.inr hu)).subset fun _ hl ↦ hl.2
  · let D := Fin n × Set.Icc i j × ↑(Set.Icc u v ∩ I)
    let low : D → ℤ := fun p ↦ (L.layer p.1).curve (j + 1) ⟨p.2.2.1, p.2.2.2.2⟩
    let high : D → ℤ := fun p ↦
      (L.layer p.1).curve p.2.1.1 ⟨v + 1, hv⟩ + (v + 1 - p.2.2.1)
    refine finite_of_boxCompatible_bounded L (fun _ hl ↦ hl.2) low high fun l hl p ↦ ⟨?_, ?_⟩
    · have hle : p.2.1.1 ≤ j + 1 :=
        le_trans p.2.1.2.2 (le_of_lt (PNat.lt_add_right j 1))
      have hOut : ¬ ((i ≤ j + 1 ∧ j + 1 ≤ j) ∧ (u ≤ p.2.2.1 ∧ p.2.2.1 ≤ v)) := by
        rintro ⟨⟨_, hle'⟩, _⟩
        exact not_le_of_gt (PNat.lt_add_right j 1) hle'
      have hEq := hl.2 p.1 (j + 1) ⟨p.2.2.1, p.2.2.2.2⟩ hOut
      change (L.layer p.1).curve (j + 1) ⟨p.2.2.1, p.2.2.2.2⟩ ≤ _
      rw [hEq]
      exact (l.layer p.1).curve_antitone_index_of_le hle ⟨p.2.2.1, p.2.2.2.2⟩
    · have hle : p.2.2.1 ≤ v + 1 := by
        have := p.2.2.2.1.2
        omega
      have hOut : ¬ ((i ≤ p.2.1.1 ∧ p.2.1.1 ≤ j) ∧ (u ≤ v + 1 ∧ v + 1 ≤ v)) := by
        rintro ⟨_, ⟨_, h2⟩⟩
        omega
      have hEq := hl.2 p.1 p.2.1.1 ⟨v + 1, hv⟩ hOut
      have hLip :=
        DiscreteLineEnsemble.sub_le_of_isSimple hI (hl.1 p.1) p.2.1.1 p.2.2.2.2 hv hle
      change _ ≤ (L.layer p.1).curve p.2.1.1 ⟨v + 1, hv⟩ + (v + 1 - p.2.2.1)
      rw [hEq]
      omega

/-! ### Sharpness of Finiteness -/

private def shiftZeroSingleLayer (m : ℕ) : DiscreteLineEnsemble (Set.Icc (0 : ℤ) 2) where
  curve k x := if k = 1 ∧ x.1 = 0 then (m : ℤ) else 0
  antitone_index k x := by
    have hk : k + 1 ≠ 1 := by
      intro h
      have hval : (k : ℕ) + 1 = 1 := congrArg PNat.val h
      have hpos : 0 < (k : ℕ) := k.2
      omega
    simp only [hk, false_and, ↓reduceIte]
    split_ifs <;> omega
  antitone_site k x hx hx1 := by
    have hx0 : x + 1 ≠ 0 := by
      have := hx.1
      omega
    simp only [hx0, and_false, ↓reduceIte]
    split_ifs <;> omega

private def shiftZeroColored (m : ℕ) : ColoredLineEnsemble 1 (Set.Icc (0 : ℤ) 2) :=
  ofDiffLayers fun _ ↦ shiftZeroSingleLayer m

/-- Sharpness of the boundary and simplicity hypotheses in `finite_boxCompatibleSet` and
`finite_simple_boxCompatibleSet`: on `I = ⟦0, 2⟧` with box `⟦1, 1⟧ × ⟦0, 0⟧` (where
`1 < i` and `u - 1 ∈ I` both fail, even though `v + 1 = 1 ∈ I`), the set of box-compatible
colored line ensembles is infinite. -/
theorem infinite_boxCompatibleSet_zero_without_upper_boundary :
    {l : ColoredLineEnsemble 1 (Set.Icc (0 : ℤ) 2) |
      (ColoredLineEnsemble.zero 1 (Set.Icc (0 : ℤ) 2)).IsBoxCompatible l 1 1 0 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := shiftZeroColored) ?_ ?_
  · intro m₁ m₂ hEq
    have hval := congrArg
      (fun L : ColoredLineEnsemble 1 (Set.Icc (0 : ℤ) 2) ↦
        (L.layer 0).curve 1 ⟨0, ⟨le_rfl, by omega⟩⟩) hEq
    have h1 : ((shiftZeroColored m₁).layer 0).curve 1 ⟨0, ⟨le_rfl, by omega⟩⟩ = (m₁ : ℤ) := by
      simp [shiftZeroColored, shiftZeroSingleLayer]
    have h2 : ((shiftZeroColored m₂).layer 0).curve 1 ⟨0, ⟨le_rfl, by omega⟩⟩ = (m₂ : ℤ) := by
      simp [shiftZeroColored, shiftZeroSingleLayer]
    omega
  · intro m c k x hOut
    have hNot : ¬ (k = 1 ∧ x.1 = 0) := by
      rintro ⟨rfl, hx0⟩
      exact hOut ⟨⟨le_rfl, le_rfl⟩, ⟨by omega, by omega⟩⟩
    have hc : c = 0 := Fin.eq_zero c
    subst hc
    simp [shiftZeroColored, shiftZeroSingleLayer, hNot]

end ColoredLineEnsemble

/-! ### Non-Degenerate Concrete Witnesses -/

private theorem pnat_add_one_ne_one (k : ℕ+) : k + 1 ≠ 1 := by
  intro h
  have hval : (k : ℕ) + 1 = 1 := congrArg PNat.val h
  have hpos : 0 < (k : ℕ) := k.2
  omega

private theorem pnat_add_one_eq_two_iff (k : ℕ+) : k + 1 = 2 ↔ k = 1 := by
  constructor
  · intro h
    have hval : (k : ℕ) + 1 = 2 := congrArg PNat.val h
    exact PNat.eq (by change (k : ℕ) = 1; omega)
  · rintro rfl
    rfl

private def witnessDiffZero : DiscreteLineEnsemble (Set.Icc (0 : ℤ) 7) where
  curve k x :=
    if k = 1 then
      if x.1 ≤ 1 then 2 else if x.1 = 2 then 1 else 0
    else if k = 2 then
      if x.1 ≤ 2 then 1 else 0
    else 0
  antitone_index k x := by
    simp only [pnat_add_one_ne_one, ↓reduceIte, pnat_add_one_eq_two_iff]
    split_ifs <;> omega
  antitone_site k x _ _ := by
    dsimp only
    split_ifs <;> omega

private def witnessDiffOneSimple : DiscreteLineEnsemble (Set.Icc (0 : ℤ) 7) where
  curve k x :=
    if k = 1 then
      if x.1 ≤ 4 then 2 else if x.1 = 5 then 1 else 0
    else if k = 2 then
      if x.1 ≤ 5 then 1 else 0
    else 0
  antitone_index k x := by
    simp only [pnat_add_one_ne_one, ↓reduceIte, pnat_add_one_eq_two_iff]
    split_ifs <;> omega
  antitone_site k x _ _ := by
    dsimp only
    split_ifs <;> omega

private def witnessDiffOneNonSimple : DiscreteLineEnsemble (Set.Icc (0 : ℤ) 7) where
  curve k x :=
    if k = 1 then
      if x.1 ≤ 5 then 2 else 0
    else if k = 2 then
      if x.1 ≤ 5 then 1 else 0
    else 0
  antitone_index k x := by
    simp only [pnat_add_one_ne_one, ↓reduceIte, pnat_add_one_eq_two_iff]
    split_ifs <;> omega
  antitone_site k x _ _ := by
    dsimp only
    split_ifs <;> omega

/-- An explicit non-trivial simple `2`-colored line ensemble on `⟦0, 7⟧`, with two distinct
non-constant color layers whose consecutive difference is non-trivial. -/
def nontrivialSimpleColoredLineEnsemble : ColoredLineEnsemble 2 (Set.Icc (0 : ℤ) 7) :=
  ColoredLineEnsemble.ofDiffLayers
    (fun c ↦ if c = 0 then witnessDiffZero else witnessDiffOneSimple)

/-- Unfolding lemma for `nontrivialSimpleColoredLineEnsemble`. -/
@[simp]
theorem nontrivialSimpleColoredLineEnsemble_def :
    nontrivialSimpleColoredLineEnsemble =
      ColoredLineEnsemble.ofDiffLayers
        (fun c : Fin 2 ↦
          if c = 0 then
            { curve := fun k x ↦
                if k = 1 then
                  if x.1 ≤ 1 then 2 else if x.1 = 2 then 1 else 0
                else if k = 2 then
                  if x.1 ≤ 2 then 1 else 0
                else 0
              antitone_index := by
                intro k x
                have hk : k + 1 ≠ 1 := by
                  intro h
                  have hv : (k : ℕ) + 1 = 1 := congrArg PNat.val h
                  have hkpos : 0 < (k : ℕ) := k.pos
                  omega
                by_cases hk2 : k + 1 = 2
                · have hk1 : k = 1 := PNat.eq (by
                    have hv : (k : ℕ) + 1 = ((2 : ℕ+) : ℕ) := congrArg PNat.val hk2
                    change (k : ℕ) + 1 = 2 at hv
                    change (k : ℕ) = 1
                    omega)
                  subst hk1; simp [hk]; split_ifs <;> omega
                · simp [hk, hk2]; split_ifs <;> omega
              antitone_site := by
                intro k x _ _; dsimp only; split_ifs <;> omega }
          else
            { curve := fun k x ↦
                if k = 1 then
                  if x.1 ≤ 4 then 2 else if x.1 = 5 then 1 else 0
                else if k = 2 then
                  if x.1 ≤ 5 then 1 else 0
                else 0
              antitone_index := by
                intro k x
                have hk : k + 1 ≠ 1 := by
                  intro h
                  have hv : (k : ℕ) + 1 = 1 := congrArg PNat.val h
                  have hkpos : 0 < (k : ℕ) := k.pos
                  omega
                by_cases hk2 : k + 1 = 2
                · have hk1 : k = 1 := PNat.eq (by
                    have hv : (k : ℕ) + 1 = ((2 : ℕ+) : ℕ) := congrArg PNat.val hk2
                    change (k : ℕ) + 1 = 2 at hv
                    change (k : ℕ) = 1
                    omega)
                  subst hk1; simp [hk]; split_ifs <;> omega
                · simp [hk, hk2]; split_ifs <;> omega
              antitone_site := by
                intro k x _ _; dsimp only; split_ifs <;> omega }) := by
  rfl

/-- An explicit non-simple `2`-colored line ensemble on `⟦0, 7⟧` obtained from
`nontrivialSimpleColoredLineEnsemble` by perturbing `(k, x) = (1, 5)` inside the box
`⟦1, 2⟧ × ⟦5, 6⟧`. -/
def nontrivialNonSimpleColoredLineEnsemble : ColoredLineEnsemble 2 (Set.Icc (0 : ℤ) 7) :=
  ColoredLineEnsemble.ofDiffLayers
    (fun c ↦ if c = 0 then witnessDiffZero else witnessDiffOneNonSimple)

/-- Unfolding lemma for `nontrivialNonSimpleColoredLineEnsemble`. -/
@[simp]
theorem nontrivialNonSimpleColoredLineEnsemble_def :
    nontrivialNonSimpleColoredLineEnsemble =
      ColoredLineEnsemble.ofDiffLayers
        (fun c : Fin 2 ↦
          if c = 0 then
            { curve := fun k x ↦
                if k = 1 then
                  if x.1 ≤ 1 then 2 else if x.1 = 2 then 1 else 0
                else if k = 2 then
                  if x.1 ≤ 2 then 1 else 0
                else 0
              antitone_index := by
                intro k x
                have hk : k + 1 ≠ 1 := by
                  intro h
                  have hv : (k : ℕ) + 1 = 1 := congrArg PNat.val h
                  have hkpos : 0 < (k : ℕ) := k.pos
                  omega
                by_cases hk2 : k + 1 = 2
                · have hk1 : k = 1 := PNat.eq (by
                    have hv : (k : ℕ) + 1 = ((2 : ℕ+) : ℕ) := congrArg PNat.val hk2
                    change (k : ℕ) + 1 = 2 at hv
                    change (k : ℕ) = 1
                    omega)
                  subst hk1; simp [hk]; split_ifs <;> omega
                · simp [hk, hk2]; split_ifs <;> omega
              antitone_site := by
                intro k x _ _; dsimp only; split_ifs <;> omega }
          else
            { curve := fun k x ↦
                if k = 1 then
                  if x.1 ≤ 5 then 2 else 0
                else if k = 2 then
                  if x.1 ≤ 5 then 1 else 0
                else 0
              antitone_index := by
                intro k x
                have hk : k + 1 ≠ 1 := by
                  intro h
                  have hv : (k : ℕ) + 1 = 1 := congrArg PNat.val h
                  have hkpos : 0 < (k : ℕ) := k.pos
                  omega
                by_cases hk2 : k + 1 = 2
                · have hk1 : k = 1 := PNat.eq (by
                    have hv : (k : ℕ) + 1 = ((2 : ℕ+) : ℕ) := congrArg PNat.val hk2
                    change (k : ℕ) + 1 = 2 at hv
                    change (k : ℕ) = 1
                    omega)
                  subst hk1; simp [hk]; split_ifs <;> omega
                · simp [hk, hk2]; split_ifs <;> omega
              antitone_site := by
                intro k x _ _; dsimp only; split_ifs <;> omega }) := by
  rfl

private theorem filter_fin2_zero :
    Finset.univ.filter (fun c' : Fin 2 ↦ (0 : Fin 2) ≤ c') = {0, 1} := by
  decide

private theorem filter_fin2_one :
    Finset.univ.filter (fun c' : Fin 2 ↦ (1 : Fin 2) ≤ c') = {1} := by
  decide

/-- The witness `nontrivialSimpleColoredLineEnsemble` is simple. -/
theorem nontrivialSimpleColoredLineEnsemble_isSimple :
    nontrivialSimpleColoredLineEnsemble.IsSimple := by
  intro c k x hx hx1
  fin_cases c
  · simp only [nontrivialSimpleColoredLineEnsemble, ColoredLineEnsemble.ofDiffLayers_layer_curve,
      Fin.zero_eta, filter_fin2_zero, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
      ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, witnessDiffZero, witnessDiffOneSimple]
    split_ifs <;> omega
  · simp only [nontrivialSimpleColoredLineEnsemble, ColoredLineEnsemble.ofDiffLayers_layer_curve,
      Fin.mk_one, filter_fin2_one, Finset.sum_singleton, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, witnessDiffOneSimple]
    split_ifs <;> omega

/-- The perturbed witness `nontrivialNonSimpleColoredLineEnsemble` is not simple (it drops by
`2` from `x = 5` to `x = 6` on curve `k = 1`). -/
theorem nontrivialNonSimpleColoredLineEnsemble_not_isSimple :
    ¬ nontrivialNonSimpleColoredLineEnsemble.IsSimple := by
  intro hS
  have hstep := hS 1 1 5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  simp only [nontrivialNonSimpleColoredLineEnsemble, ColoredLineEnsemble.ofDiffLayers_layer_curve,
    filter_fin2_one, Finset.sum_singleton, show (1 : Fin 2) ≠ 0 by decide,
    ↓reduceIte, witnessDiffOneNonSimple] at hstep
  omega

/-- The simple and non-simple colored line ensemble witnesses are distinct. -/
theorem nontrivialSimpleColoredLineEnsemble_ne_nonSimple :
    nontrivialSimpleColoredLineEnsemble ≠ nontrivialNonSimpleColoredLineEnsemble := by
  intro hEq
  exact nontrivialNonSimpleColoredLineEnsemble_not_isSimple
    (hEq ▸ nontrivialSimpleColoredLineEnsemble_isSimple)

/-- The simple and non-simple witnesses are box-compatible on `⟦1, 2⟧ × ⟦5, 6⟧`. -/
theorem nontrivialSimpleColoredLineEnsemble_isBoxCompatible :
    nontrivialSimpleColoredLineEnsemble.IsBoxCompatible
      nontrivialNonSimpleColoredLineEnsemble 1 2 5 6 := by
  intro c k x hOut
  have hdiff : witnessDiffOneSimple.curve k x = witnessDiffOneNonSimple.curve k x := by
    dsimp only [witnessDiffOneSimple, witnessDiffOneNonSimple]
    by_cases hk : k = 1
    · subst hk
      by_cases hx5 : x.1 = 5
      · exfalso
        exact hOut ⟨⟨le_rfl, by decide⟩, ⟨by omega, by omega⟩⟩
      · simp only [↓reduceIte]
        split_ifs <;> omega
    · simp only [hk, ↓reduceIte]
  fin_cases c
  · simp only [nontrivialSimpleColoredLineEnsemble, nontrivialNonSimpleColoredLineEnsemble,
      ColoredLineEnsemble.ofDiffLayers_layer_curve, Fin.zero_eta, filter_fin2_zero,
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, hdiff]
  · simp only [nontrivialSimpleColoredLineEnsemble, nontrivialNonSimpleColoredLineEnsemble,
      ColoredLineEnsemble.ofDiffLayers_layer_curve, Fin.mk_one, filter_fin2_one,
      Finset.sum_singleton, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hdiff]

end

end ProbabilityTheory

module

public import PaperLib.Combinatorics.Additive.DigitSphereShell
public import PaperLib.Combinatorics.Additive.BoundedRelationFree
public import PaperLib.Combinatorics.Additive.ConvexShell.AnnulusConcentration
public import PaperLib.Combinatorics.Additive.ConvexShell.LatticeBallTorus
public import PaperLib.Combinatorics.Additive.ConvexShell.ElkinDimensionBalance
public import Mathlib.Data.Nat.Prime.Infinite

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elkin's Thin Spherical Annulus Construction of Progression-Free Sets

## Overview

In 1946, F. A. Behrend constructed subsets of `{1, ..., N}` containing no nontrivial three-term
arithmetic progressions (`a + c = 2 * b`) of cardinality at least
`c * N * (log N) ^ (-1 / 4) * 2 ^ (-2 * √(2 * log₂ N))` by intersecting the discrete box
`[0, m)^d` at dimension `d ≈ √(2 * log₂ N)` with a single exact Euclidean sphere `‖u‖₂² = R`.
For sixty-four years Behrend's sphere bound stood as the strongest known lower bound for the
extremal progression-free function `r₃(N)` (`threeAPFreeMaxCard N`).

In 2010/2011, M. Elkin broke Behrend's single-sphere barrier by an unbounded factor of `√(log N)`,
constructing three-term progression-free subsets of `{1, ..., N}` of size at least
`c * N * (log N) ^ (1 / 4) * 2 ^ (-2 * √(2 * log₂ N))` by thickening the Euclidean sphere to a
thin spherical annulus `r ≤ ‖u‖₂² < r + δ * H²` of normalized width `δ ≈ (d / 400) * N ^ (-2 / d)`
near the central concentration shell where `‖u‖₂²` has standard deviation `O(√d * H²)` rather than
`O(d * H²)`. Shortly thereafter, B. Green and J. Wolf (2010) streamlined the passage from the
Euclidean annulus to `{1, ..., N}` by pulling the discrete annulus back along random modular
Kronecker lines `n ↦ (n • θ + ψ) mod p` in `(ℤ / pℤ)^d` for a large auxiliary odd prime
`p = 2 * H + 1` and pruning the surviving short progressions via a first-moment alteration
argument controlled by integer lattice-ball metric entropy.

This headline module synthesizes `AnnulusConcentration`, `LatticeBallTorus`,
`ElkinDimensionBalance`, `DigitSphereShell`, and `BoundedRelationFree` into a complete,
self-contained formalization of the extremal function `threeAPFreeMaxCard` (`r₃(N)`), the
Elkin–Green–Wolf thin-annulus lower bound over both `ℕ` and `ℤ` (with explicit absolute constant
`elkinConst = 1 / 50000`), and the asymptotic separation of `threeAPFreeMaxCard N` above Behrend's
single-sphere bound.

## Main results

* **Progression-free bridges and extremal family (`threeAPFreePowerset`)**:
  `isBoundedRelationFreeNat_one_iff_midpoint`, `isThreeAPFree_iff_isBoundedRelationFreeInt_one`,
  `isBoundedRelationFreeNat_one_iff_isThreeAPFree_image`, `threeAPFreePowerset`,
  `mem_threeAPFreePowerset`, `mem_threeAPFreePowerset_iff_midpoint`,
  `mem_threeAPFreePowerset_iff_isThreeAPFree`.
* **Extremal function `threeAPFreeMaxCard` (`r₃(N)`), subadditivity, and small-`N` values**:
  `threeAPFreeMaxCard`, `exists_mem_threeAPFreePowerset_card_eq`, `card_le_threeAPFreeMaxCard`,
  `threeAPFreeMaxCard_le_self`, `threeAPFreeMaxCard_mono`, `threeAPFreeMaxCard_subadditive`,
  `threeAPFreeMaxCard_zero`, `threeAPFreeMaxCard_one`, `threeAPFreeMaxCard_two`,
  `threeAPFreeMaxCard_three`, `threeAPFreeMaxCard_four`, `threeAPFreeMaxCard_five`,
  `threeAPFreeMaxCard_three_mul_le`, `three_mul_threeAPFreeMaxCard_le`,
  `threeAPFreeMaxCard_lt_self_of_three_le`.
* **Auxiliary large odd prime selector and torus-shell synthesis (`elkinPrimeThreshold`)**:
  `elkinPrimeThreshold`, `elkinPrimeThreshold_half_properties`,
  `exists_prime_ge_elkinPrimeThreshold`, `elkin_metric_entropy_ball_eq`,
  `elkin_alteration_net_lower_bound`, `elkin_thin_annulus_four_le_folded_nat`.
* **Headline Elkin (2010/2011) and Green–Wolf (2010) theorems over `ℕ` and `ℤ`**:
  `elkin_thin_annulus_nat`, `elkin_thin_annulus_baseTwo_nat`, `elkin_thin_annulus_int`,
  `elkin_thin_annulus_baseTwo_int`, `exists_elkin_progressionFree_lower_bound`,
  `exists_elkin_progressionFree_baseTwo_lower_bound`,
  `exists_elkin_progressionFree_int_lower_bound`.
* **Extremal lower bounds on `r₃(N)` and asymptotic dominance over Behrend**:
  `elkin_lower_bound_threeAPFreeMaxCard`, `elkin_baseTwo_lower_bound_threeAPFreeMaxCard`,
  `threeAPFreeMaxCard_dominates_unprefactored_barrier`,
  `threeAPFreeMaxCard_dominates_behrend_bound`,
  `threeAPFreeMaxCard_dominates_behrend_baseTwo_bound`,
  `card_behrendRuzsaSetNat_one_le_threeAPFreeMaxCard`,
  `card_digitSphereImageNat_le_threeAPFreeMaxCard`,
  `exists_threshold_threeAPFreeMaxCard_ge_rpow`,
  `no_universal_rpow_upper_bound_threeAPFreeMaxCard`, `elkin_formula_pos_iff_two_le`.

## References

* M. Elkin (2011), *An improved construction of progression-free sets*, Israel J. Math. 184,
  93–128 (preliminary version in *Proc. 21st Annual ACM-SIAM Symposium on Discrete Algorithms
  (SODA)*, 2010, pp. 886–905).
* B. Green and J. Wolf (2010), *A note on Elkin's improvement of Behrend's construction*, in
  *Additive Number Theory: Festschrift in Honor of Melvyn B. Nathanson*, Springer, New York,
  pp. 141–144.
* F. A. Behrend (1946), *On sets of integers which contain no three terms in arithmetical
  progression*, Proc. Nat. Acad. Sci. USA 32, 331–332.
-/

@[expose] public section

open scoped BigOperators Finset
open Additive.DigitSphereShell Additive.BoundedRelationFree
open Additive.ConvexShell.AnnulusConcentration Additive.ConvexShell.LatticeBallTorus
open Additive.ConvexShell.ElkinDimensionBalance

namespace Additive.ElkinThinAnnulus

/-! ### 1. Progression-Free Equivalences, Shifts, and Extremal Family `threeAPFreePowerset` -/

section ProgressionFreeFamily

/-- Equivalence between `IsBoundedRelationFreeNat 1 S` and the midpoint three-term progression
avoidance condition `∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + c = 2 * b → a = b ∧ c = b`. -/
theorem isBoundedRelationFreeNat_one_iff_midpoint (S : Finset ℕ) :
    IsBoundedRelationFreeNat 1 S ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + c = 2 * b → a = b ∧ c = b := by
  rw [isBoundedRelationFreeNat_one_iff]
  exact ⟨fun h a ha b hb c hc hap ↦ h a ha c hc b hb hap,
    fun h s₁ hs₁ s₂ hs₂ s₃ hs₃ hap ↦ h s₁ hs₁ s₃ hs₃ s₂ hs₂ hap⟩

/-- Exact equivalence between `DigitSphereShell.IsThreeAPFree` and
`BoundedRelationFree.IsBoundedRelationFreeInt 1` on any finite integer set `T : Finset ℤ`. -/
theorem isThreeAPFree_iff_isBoundedRelationFreeInt_one (T : Finset ℤ) :
    IsThreeAPFree T ↔ IsBoundedRelationFreeInt 1 T := by
  rw [isThreeAPFree_def, isBoundedRelationFreeInt_one_iff]
  exact ⟨fun h s₁ hs₁ s₂ hs₂ s₃ hs₃ hap ↦ h s₁ s₂ s₃ hs₁ hs₂ hs₃ hap,
    fun h s₁ s₂ s₃ hs₁ hs₂ hs₃ hap ↦ h s₁ hs₁ s₂ hs₂ s₃ hs₃ hap⟩

/-- Cast equivalence identifying `IsBoundedRelationFreeNat 1 S` on `S : Finset ℕ` with
`IsThreeAPFree (S.image Nat.cast)` in `ℤ`. -/
theorem isBoundedRelationFreeNat_one_iff_isThreeAPFree_image (S : Finset ℕ) :
    IsBoundedRelationFreeNat 1 S ↔ IsThreeAPFree (S.image Nat.cast) := by
  rw [isBoundedRelationFreeNat_iff_image_int, isThreeAPFree_iff_isBoundedRelationFreeInt_one]

/-- Embedding a natural-number subset `S ⊆ Finset.Icc 1 N` into `ℤ` via `Nat.cast` lands inside
`Finset.Icc (1 : ℤ) (N : ℤ)` and preserves exact cardinality. -/
theorem natCastImage_subset_Icc_and_card {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    (S.image Nat.cast : Finset ℤ) ⊆ Finset.Icc (1 : ℤ) (N : ℤ) ∧
      #(S.image Nat.cast : Finset ℤ) = #S := by
  refine ⟨?_, Finset.card_image_of_injective S (Nat.cast_injective (R := ℤ))⟩
  intro z hz
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp (hS hn)
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hn1, by exact_mod_cast hnN⟩

/-- Truncating a progression-free integer subset `T ⊆ Finset.Icc (1 : ℤ) (N : ℤ)` via `Int.toNat`
produces a progression-free subset of `Finset.Icc 1 N` of equal cardinality. -/
theorem toNatImage_subset_Icc_and_threeAPFree {N : ℕ} {T : Finset ℤ}
    (hT : T ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (hfree : IsThreeAPFree T) :
    T.image Int.toNat ⊆ Finset.Icc 1 N ∧
      #(T.image Int.toNat) = #T ∧
      IsBoundedRelationFreeNat 1 (T.image Int.toNat) := by
  have hcast_back : (T.image Int.toNat).image Nat.cast = T := by
    ext z
    rw [Finset.mem_image]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hn
      have hw1 : (1 : ℤ) ≤ w := (Finset.mem_Icc.mp (hT hw)).1
      rwa [Int.toNat_of_nonneg (by omega : 0 ≤ w)]
    · intro hz
      have hz1 : (1 : ℤ) ≤ z := (Finset.mem_Icc.mp (hT hz)).1
      exact ⟨z.toNat, Finset.mem_image_of_mem Int.toNat hz,
        Int.toNat_of_nonneg (by omega : 0 ≤ z)⟩
  have hsub : T.image Int.toNat ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hz1, hzN⟩ := Finset.mem_Icc.mp (hT hz)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard : #(T.image Int.toNat) = #T := by
    rw [← Finset.card_image_of_injective (T.image Int.toNat) (Nat.cast_injective (R := ℤ)),
      hcast_back]
  have hnat_free : IsBoundedRelationFreeNat 1 (T.image Int.toNat) := by
    rw [isBoundedRelationFreeNat_one_iff_isThreeAPFree_image, hcast_back]
    exact hfree
  exact ⟨hsub, hcard, hnat_free⟩

/-- Translation invariance of `IsBoundedRelationFreeNat 1` under upward shifts `x ↦ x + M`. -/
theorem isBoundedRelationFreeNat_one_image_add_iff (S : Finset ℕ) (M : ℕ) :
    IsBoundedRelationFreeNat 1 (S.image fun x ↦ x + M) ↔ IsBoundedRelationFreeNat 1 S := by
  rw [isBoundedRelationFreeNat_one_iff_midpoint, isBoundedRelationFreeNat_one_iff_midpoint]
  constructor
  · intro h a ha b hb c hc hap
    obtain ⟨hab, hcb⟩ := h (a + M) (Finset.mem_image_of_mem _ ha)
      (b + M) (Finset.mem_image_of_mem _ hb) (c + M) (Finset.mem_image_of_mem _ hc) (by omega)
    exact ⟨by omega, by omega⟩
  · intro h a' ha' b' hb' c' hc' hap'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨rfl, rfl⟩ := h a ha b hb c hc (by omega)
    exact ⟨rfl, rfl⟩

/-- Downward shift preservation: if `M < x` for all `x ∈ S` and `S` is progression-free, then
`S.image (· - M)` is progression-free. -/
theorem isBoundedRelationFreeNat_one_image_sub_of_lt {M : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, M < x) (hfree : IsBoundedRelationFreeNat 1 S) :
    IsBoundedRelationFreeNat 1 (S.image fun x ↦ x - M) := by
  rw [isBoundedRelationFreeNat_one_iff_midpoint] at hfree ⊢
  intro a' ha' b' hb' c' hc' hap'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
  have haM : M < a := hS a ha
  have hbM : M < b := hS b hb
  have hcM : M < c := hS c hc
  obtain ⟨rfl, rfl⟩ := hfree a ha b hb c hc (by omega)
  exact ⟨rfl, rfl⟩

/-- Shifting a subset `S ⊆ Finset.Icc (M + 1) (M + N)` down by `M` lands inside `Finset.Icc 1 N`
and preserves `#S`. -/
theorem shiftDown_subset_Icc_and_card {M N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc (M + 1) (M + N)) :
    S.image (fun x ↦ x - M) ⊆ Finset.Icc 1 N ∧ #(S.image fun x ↦ x - M) = #S := by
  have hsub : S.image (fun x ↦ x - M) ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp (hS hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun x : ℕ ↦ x - M) ↑S := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h₁ : M + 1 ≤ x₁ := (Finset.mem_Icc.mp (hS hx₁)).1
    have h₂ : M + 1 ≤ x₂ := (Finset.mem_Icc.mp (hS hx₂)).1
    dsimp only at heq
    omega
  exact ⟨hsub, Finset.card_image_of_injOn hinj⟩

/-- Order-reversing reflection `x ↦ N + 1 - x` maps any progression-free subset of
`Finset.Icc 1 N` bijectively onto a progression-free subset of `Finset.Icc 1 N`. -/
theorem reflectIcc_subset_and_threeAPFree {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hfree : IsBoundedRelationFreeNat 1 S) :
    S.image (fun x ↦ N + 1 - x) ⊆ Finset.Icc 1 N ∧
      #(S.image fun x ↦ N + 1 - x) = #S ∧
      IsBoundedRelationFreeNat 1 (S.image fun x ↦ N + 1 - x) := by
  have hsub : S.image (fun x ↦ N + 1 - x) ⊆ Finset.Icc 1 N := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (hS hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun x : ℕ ↦ N + 1 - x) ↑S := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have h₁ := Finset.mem_Icc.mp (hS hx₁)
    have h₂ := Finset.mem_Icc.mp (hS hx₂)
    dsimp only at heq
    omega
  refine ⟨hsub, Finset.card_image_of_injOn hinj, ?_⟩
  rw [isBoundedRelationFreeNat_one_iff_midpoint] at hfree ⊢
  intro a' ha' b' hb' c' hc' hap'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
  have haI := Finset.mem_Icc.mp (hS ha)
  have hbI := Finset.mem_Icc.mp (hS hb)
  have hcI := Finset.mem_Icc.mp (hS hc)
  obtain ⟨rfl, rfl⟩ := hfree a ha b hb c hc (by omega)
  exact ⟨rfl, rfl⟩

/-- The finite family of all three-term progression-free subsets of `Finset.Icc 1 N`. -/
noncomputable def threeAPFreePowerset (N : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.Icc 1 N).powerset.filter fun S ↦
    Additive.BoundedRelationFree.IsBoundedRelationFreeNat 1 S

/-- Explicit filter characterization of `threeAPFreePowerset`. -/
theorem threeAPFreePowerset_def (N : ℕ) :
    threeAPFreePowerset N = @Finset.filter (Finset ℕ)
      (fun S ↦ Additive.BoundedRelationFree.IsBoundedRelationFreeNat 1 S)
      (Classical.decPred _) (Finset.Icc 1 N).powerset := by
  ext S
  classical
  simp [threeAPFreePowerset, @Finset.mem_filter]

/-- Membership characterization for `threeAPFreePowerset N` via `IsBoundedRelationFreeNat 1`. -/
@[scoped simp]
theorem mem_threeAPFreePowerset {N : ℕ} {S : Finset ℕ} :
    S ∈ threeAPFreePowerset N ↔ S ⊆ Finset.Icc 1 N ∧ IsBoundedRelationFreeNat 1 S := by
  classical
  simp [threeAPFreePowerset]

/-- Membership characterization for `threeAPFreePowerset N` via the raw midpoint progression
implication `a + c = 2 * b → a = b ∧ c = b`. -/
theorem mem_threeAPFreePowerset_iff_midpoint {N : ℕ} {S : Finset ℕ} :
    S ∈ threeAPFreePowerset N ↔
      S ⊆ Finset.Icc 1 N ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + c = 2 * b → a = b ∧ c = b := by
  rw [mem_threeAPFreePowerset, isBoundedRelationFreeNat_one_iff_midpoint]

/-- Membership characterization for `threeAPFreePowerset N` via `DigitSphereShell.IsThreeAPFree`
on `S.image Nat.cast`. -/
theorem mem_threeAPFreePowerset_iff_isThreeAPFree {N : ℕ} {S : Finset ℕ} :
    S ∈ threeAPFreePowerset N ↔ S ⊆ Finset.Icc 1 N ∧ IsThreeAPFree (S.image Nat.cast) := by
  rw [mem_threeAPFreePowerset, isBoundedRelationFreeNat_one_iff_isThreeAPFree_image]

/-- The empty finset belongs to `threeAPFreePowerset N` for every `N : ℕ`. -/
theorem empty_mem_threeAPFreePowerset (N : ℕ) : ∅ ∈ threeAPFreePowerset N :=
  mem_threeAPFreePowerset.mpr ⟨Finset.empty_subset _, isBoundedRelationFreeNat_empty 1⟩

/-- `threeAPFreePowerset N` is nonempty for every `N : ℕ`. -/
theorem threeAPFreePowerset_nonempty (N : ℕ) : (threeAPFreePowerset N).Nonempty :=
  ⟨∅, empty_mem_threeAPFreePowerset N⟩

/-- At `N = 0`, `threeAPFreePowerset 0` consists solely of `∅`. -/
@[scoped simp]
theorem threeAPFreePowerset_zero : threeAPFreePowerset 0 = {∅} := by
  ext S
  rw [mem_threeAPFreePowerset, Finset.mem_singleton]
  have hIcc : Finset.Icc 1 0 = ∅ := by decide
  rw [hIcc, Finset.subset_empty]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isBoundedRelationFreeNat_empty 1⟩⟩

/-- Every singleton `{x}` with `1 ≤ x ≤ N` belongs to `threeAPFreePowerset N`. -/
theorem singleton_mem_threeAPFreePowerset {N x : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    ({x} : Finset ℕ) ∈ threeAPFreePowerset N := by
  rw [mem_threeAPFreePowerset]
  refine ⟨?_, isBoundedRelationFreeNat_singleton 1 x⟩
  intro y hy
  rw [Finset.mem_singleton.mp hy]
  exact Finset.mem_Icc.mpr ⟨hx1, hxN⟩

/-- Every two-element subset `{x, y}` with `1 ≤ x, y ≤ N` belongs to `threeAPFreePowerset N`. -/
theorem pair_mem_threeAPFreePowerset {N x y : ℕ}
    (hx1 : 1 ≤ x) (hxN : x ≤ N) (hy1 : 1 ≤ y) (hyN : y ≤ N) :
    ({x, y} : Finset ℕ) ∈ threeAPFreePowerset N := by
  rw [mem_threeAPFreePowerset]
  refine ⟨?_, isBoundedRelationFreeNat_pair 1 x y⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact Finset.mem_Icc.mpr ⟨hx1, hxN⟩
  · rw [Finset.mem_singleton.mp hz']
    exact Finset.mem_Icc.mpr ⟨hy1, hyN⟩

/-- Monotonicity of `threeAPFreePowerset N` in the interval upper bound `N`. -/
theorem threeAPFreePowerset_mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    threeAPFreePowerset N₁ ⊆ threeAPFreePowerset N₂ := by
  intro S hS
  rw [mem_threeAPFreePowerset] at hS ⊢
  exact ⟨hS.1.trans (Finset.Icc_subset_Icc_right hN), hS.2⟩

/-- Downward subset closure (heredity) inside `threeAPFreePowerset N`. -/
theorem subset_mem_threeAPFreePowerset {N : ℕ} {S T : Finset ℕ}
    (hT : T ∈ threeAPFreePowerset N) (hST : S ⊆ T) :
    S ∈ threeAPFreePowerset N := by
  rw [mem_threeAPFreePowerset] at hT ⊢
  exact ⟨hST.trans hT.1, hT.2.subset hST⟩

/-- Reflection invariance of `threeAPFreePowerset N` under `x ↦ N + 1 - x`. -/
theorem reflect_mem_threeAPFreePowerset {N : ℕ} {S : Finset ℕ}
    (hS : S ∈ threeAPFreePowerset N) :
    S.image (fun x ↦ N + 1 - x) ∈ threeAPFreePowerset N := by
  rw [mem_threeAPFreePowerset] at hS ⊢
  obtain ⟨hsub, _, hfree⟩ := reflectIcc_subset_and_threeAPFree hS.1 hS.2
  exact ⟨hsub, hfree⟩

end ProgressionFreeFamily

/-! ### 2. Extremal Function `threeAPFreeMaxCard`, Subadditivity, and Small-`N` Values -/

section ExtremalFunction

/-- The classical extremal progression-free cardinality `r₃(N)`, defined as the maximum cardinality
of a three-term arithmetic-progression-free subset of `{1, ..., N}`. -/
noncomputable def threeAPFreeMaxCard (N : ℕ) : ℕ :=
  (threeAPFreePowerset N).sup Finset.card

/-- Definitional unfolding of `threeAPFreeMaxCard`. -/
theorem threeAPFreeMaxCard_def (N : ℕ) :
    threeAPFreeMaxCard N = (threeAPFreePowerset N).sup Finset.card :=
  rfl

/-- Every `S ∈ threeAPFreePowerset N` has cardinality at most `threeAPFreeMaxCard N`. -/
theorem card_le_threeAPFreeMaxCard_of_mem {N : ℕ} {S : Finset ℕ}
    (hS : S ∈ threeAPFreePowerset N) :
    #S ≤ threeAPFreeMaxCard N :=
  Finset.le_sup (f := Finset.card) hS

/-- Upper bound `#S ≤ threeAPFreeMaxCard N` for any progression-free subset `S ⊆ Finset.Icc 1 N`. -/
theorem card_le_threeAPFreeMaxCard {N : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 N) (hfree : IsBoundedRelationFreeNat 1 S) :
    #S ≤ threeAPFreeMaxCard N :=
  card_le_threeAPFreeMaxCard_of_mem (mem_threeAPFreePowerset.mpr ⟨hsub, hfree⟩)

/-- Midpoint-form upper bound `#S ≤ threeAPFreeMaxCard N` for any `S ⊆ Finset.Icc 1 N` avoiding
nontrivial solutions to `a + c = 2 * b`. -/
theorem card_le_threeAPFreeMaxCard_of_midpoint {N : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 N)
    (hmid : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + c = 2 * b → a = b ∧ c = b) :
    #S ≤ threeAPFreeMaxCard N :=
  card_le_threeAPFreeMaxCard_of_mem (mem_threeAPFreePowerset_iff_midpoint.mpr ⟨hsub, hmid⟩)

/-- Integer-form upper bound `#T ≤ threeAPFreeMaxCard N` for any progression-free integer subset
`T ⊆ Finset.Icc (1 : ℤ) (N : ℤ)`. -/
theorem card_le_threeAPFreeMaxCard_int {N : ℕ} {T : Finset ℤ}
    (hsub : T ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (hfree : IsThreeAPFree T) :
    #T ≤ threeAPFreeMaxCard N := by
  obtain ⟨hsubN, hcard, hfreeN⟩ := toNatImage_subset_Icc_and_threeAPFree hsub hfree
  rw [← hcard]
  exact card_le_threeAPFreeMaxCard hsubN hfreeN

/-- **Extremal Attainability**: for every `N : ℕ`, there exists a progression-free subset
`S ∈ threeAPFreePowerset N` achieving `#S = threeAPFreeMaxCard N`. -/
theorem exists_mem_threeAPFreePowerset_card_eq (N : ℕ) :
    ∃ S ∈ threeAPFreePowerset N, #S = threeAPFreeMaxCard N := by
  obtain ⟨S, hS_mem, hS_max⟩ :=
    Finset.exists_max_image (threeAPFreePowerset N) Finset.card (threeAPFreePowerset_nonempty N)
  refine ⟨S, hS_mem, le_antisymm (card_le_threeAPFreeMaxCard_of_mem hS_mem) ?_⟩
  exact Finset.sup_le fun T hT ↦ hS_max T hT

/-- Unpacked attainability of `threeAPFreeMaxCard N` inside `Finset.Icc 1 N`. -/
theorem exists_threeAPFree_subset_card_eq_maxCard (N : ℕ) :
    ∃ S : Finset ℕ,
      S ⊆ Finset.Icc 1 N ∧ IsBoundedRelationFreeNat 1 S ∧ #S = threeAPFreeMaxCard N := by
  obtain ⟨S, hS, hcard⟩ := exists_mem_threeAPFreePowerset_card_eq N
  rw [mem_threeAPFreePowerset] at hS
  exact ⟨S, hS.1, hS.2, hcard⟩

/-- Trivial ceiling `threeAPFreeMaxCard N ≤ N` valid for every `N : ℕ`. -/
theorem threeAPFreeMaxCard_le_self (N : ℕ) : threeAPFreeMaxCard N ≤ N := by
  refine Finset.sup_le fun S hS ↦ ?_
  have hle := Finset.card_le_card (mem_threeAPFreePowerset.mp hS).1
  rw [Nat.card_Icc] at hle
  omega

/-- Lower bound `1 ≤ threeAPFreeMaxCard N` whenever `1 ≤ N`. -/
theorem one_le_threeAPFreeMaxCard {N : ℕ} (hN : 1 ≤ N) : 1 ≤ threeAPFreeMaxCard N := by
  simpa using card_le_threeAPFreeMaxCard_of_mem (singleton_mem_threeAPFreePowerset le_rfl hN)

/-- Lower bound `2 ≤ threeAPFreeMaxCard N` whenever `2 ≤ N`. -/
theorem two_le_threeAPFreeMaxCard {N : ℕ} (hN : 2 ≤ N) : 2 ≤ threeAPFreeMaxCard N := by
  have hmem := pair_mem_threeAPFreePowerset (by decide : 1 ≤ 1) (by omega : 1 ≤ N)
    (by decide : 1 ≤ 2) hN
  have hcard : #({1, 2} : Finset ℕ) = 2 := by decide
  rw [← hcard]
  exact card_le_threeAPFreeMaxCard_of_mem hmem

/-- Monotonicity of `threeAPFreeMaxCard` on `ℕ`. -/
theorem threeAPFreeMaxCard_mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    threeAPFreeMaxCard N₁ ≤ threeAPFreeMaxCard N₂ :=
  Finset.sup_mono (threeAPFreePowerset_mono hN)

/-- **Subadditivity of `r₃(N)`**: for all `M, N : ℕ`,
`threeAPFreeMaxCard (M + N) ≤ threeAPFreeMaxCard M + threeAPFreeMaxCard N`, proved by splitting an
extremal subset of `{1, ..., M + N}` into `{1, ..., M}` and `{M + 1, ..., M + N}` shifted down by
`M`. -/
theorem threeAPFreeMaxCard_subadditive (M N : ℕ) :
    threeAPFreeMaxCard (M + N) ≤ threeAPFreeMaxCard M + threeAPFreeMaxCard N := by
  obtain ⟨S, hS_sub, hS_free, hS_card⟩ := exists_threeAPFree_subset_card_eq_maxCard (M + N)
  let S₁ : Finset ℕ := S.filter fun x ↦ x ≤ M
  let S₂ : Finset ℕ := S.filter fun x ↦ ¬ x ≤ M
  have hpart : #S₁ + #S₂ = #S := Finset.card_filter_add_card_filter_not (s := S) (fun x ↦ x ≤ M)
  have hS₁_sub : S₁ ⊆ Finset.Icc 1 M := fun x hx ↦
    Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (hS_sub (Finset.mem_filter.mp hx).1)).1, (Finset.mem_filter.mp hx).2⟩
  have hS₁_le : #S₁ ≤ threeAPFreeMaxCard M :=
    card_le_threeAPFreeMaxCard hS₁_sub (hS_free.subset (Finset.filter_subset _ S))
  have hS₂_sub : S₂ ⊆ Finset.Icc (M + 1) (M + N) := by
    intro x hx
    obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
    have hxI := Finset.mem_Icc.mp (hS_sub hxS)
    exact Finset.mem_Icc.mpr ⟨by omega, hxI.2⟩
  have hS₂_gt : ∀ x ∈ S₂, M < x := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (hS₂_sub hx)
    omega
  obtain ⟨hshift_sub, hshift_card⟩ := shiftDown_subset_Icc_and_card hS₂_sub
  have hS₂_le : #S₂ ≤ threeAPFreeMaxCard N := by
    rw [← hshift_card]
    exact card_le_threeAPFreeMaxCard hshift_sub
      (isBoundedRelationFreeNat_one_image_sub_of_lt hS₂_gt
        (hS_free.subset (Finset.filter_subset _ S)))
  omega

/-- Exact evaluation `threeAPFreeMaxCard 0 = 0`. -/
@[scoped simp]
theorem threeAPFreeMaxCard_zero : threeAPFreeMaxCard 0 = 0 :=
  Nat.eq_zero_of_le_zero (threeAPFreeMaxCard_le_self 0)

/-- Exact evaluation `threeAPFreeMaxCard 1 = 1`. -/
@[scoped simp]
theorem threeAPFreeMaxCard_one : threeAPFreeMaxCard 1 = 1 :=
  le_antisymm (threeAPFreeMaxCard_le_self 1) (one_le_threeAPFreeMaxCard le_rfl)

/-- Exact evaluation `threeAPFreeMaxCard 2 = 2`. -/
@[scoped simp]
theorem threeAPFreeMaxCard_two : threeAPFreeMaxCard 2 = 2 :=
  le_antisymm (threeAPFreeMaxCard_le_self 2) (two_le_threeAPFreeMaxCard le_rfl)

/-- One-step Lipschitz increment bound `threeAPFreeMaxCard (N + 1) ≤ threeAPFreeMaxCard N + 1`. -/
theorem threeAPFreeMaxCard_succ_le (N : ℕ) :
    threeAPFreeMaxCard (N + 1) ≤ threeAPFreeMaxCard N + 1 := by
  simpa using threeAPFreeMaxCard_subadditive N 1

/-- Multiplicative sublinearity `threeAPFreeMaxCard (k * N) ≤ k * threeAPFreeMaxCard N` for all
`k, N : ℕ`. -/
theorem threeAPFreeMaxCard_mul_le (k N : ℕ) :
    threeAPFreeMaxCard (k * N) ≤ k * threeAPFreeMaxCard N := by
  induction k with
  | zero => simp
  | succ m ih =>
      calc
        threeAPFreeMaxCard ((m + 1) * N) = threeAPFreeMaxCard (m * N + N) := by ring_nf
        _ ≤ threeAPFreeMaxCard (m * N) + threeAPFreeMaxCard N :=
          threeAPFreeMaxCard_subadditive (m * N) N
        _ ≤ m * threeAPFreeMaxCard N + threeAPFreeMaxCard N := Nat.add_le_add_right ih _
        _ = (m + 1) * threeAPFreeMaxCard N := by ring

/-- The full three-element interval `Finset.Icc 1 3 = {1, 2, 3}` is not progression-free since
`1 + 3 = 2 * 2`. -/
theorem not_isBoundedRelationFreeNat_Icc_one_three :
    ¬ IsBoundedRelationFreeNat 1 (Finset.Icc 1 3) := by
  rw [isBoundedRelationFreeNat_one_iff_midpoint]
  intro h
  have heq := (h 1 (by decide) 2 (by decide) 3 (by decide) (by decide)).1
  omega

/-- Exact evaluation `threeAPFreeMaxCard 3 = 2`: `{1, 2}` achieves size `2`, whereas `{1, 2, 3}`
contains the three-term progression `1 + 3 = 2 * 2`. -/
@[scoped simp]
theorem threeAPFreeMaxCard_three : threeAPFreeMaxCard 3 = 2 := by
  refine le_antisymm (Finset.sup_le fun S hS ↦ ?_) (two_le_threeAPFreeMaxCard (by decide))
  rw [mem_threeAPFreePowerset] at hS
  have hcard_Icc : #(Finset.Icc 1 3) = 3 := by decide
  have hle3 : #S ≤ 3 := (Finset.card_le_card hS.1).trans_eq hcard_Icc
  by_contra hgt
  have heq : S = Finset.Icc 1 3 := Finset.eq_of_subset_of_card_le hS.1 (by omega)
  exact not_isBoundedRelationFreeNat_Icc_one_three (heq ▸ hS.2)

/-- Concrete extremal witness `{1, 2, 4} ∈ threeAPFreePowerset 4`. -/
theorem witness_one_two_four_mem_threeAPFreePowerset :
    ({1, 2, 4} : Finset ℕ) ∈ threeAPFreePowerset 4 := by
  rw [mem_threeAPFreePowerset_iff_midpoint]
  refine ⟨by decide, fun a ha b hb c hc hap ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  omega

/-- Exact evaluation `threeAPFreeMaxCard 4 = 3`, achieved by `{1, 2, 4}` and bounded above by
`threeAPFreeMaxCard (3 + 1) ≤ 2 + 1 = 3`. -/
@[scoped simp]
theorem threeAPFreeMaxCard_four : threeAPFreeMaxCard 4 = 3 := by
  refine le_antisymm ?_ ?_
  · simpa using threeAPFreeMaxCard_succ_le 3
  · simpa using card_le_threeAPFreeMaxCard_of_mem witness_one_two_four_mem_threeAPFreePowerset

/-- Concrete extremal witness `{1, 2, 4, 5} ∈ threeAPFreePowerset 5`. -/
theorem witness_one_two_four_five_mem_threeAPFreePowerset :
    ({1, 2, 4, 5} : Finset ℕ) ∈ threeAPFreePowerset 5 := by
  rw [mem_threeAPFreePowerset_iff_midpoint]
  refine ⟨by decide, fun a ha b hb c hc hap ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  omega

/-- Exact evaluation `threeAPFreeMaxCard 5 = 4`, achieved by `{1, 2, 4, 5}` and bounded above by
`threeAPFreeMaxCard (4 + 1) ≤ 3 + 1 = 4`. -/
@[scoped simp]
theorem threeAPFreeMaxCard_five : threeAPFreeMaxCard 5 = 4 := by
  refine le_antisymm ?_ ?_
  · simpa using threeAPFreeMaxCard_succ_le 4
  · simpa using card_le_threeAPFreeMaxCard_of_mem witness_one_two_four_five_mem_threeAPFreePowerset

/-- **Elementary `(2 / 3)` Block Upper Bound**: partitioning `{1, ..., 3 * k}` into `k` consecutive
three-element blocks `{3 * i + 1, 3 * i + 2, 3 * i + 3}` gives
`threeAPFreeMaxCard (3 * k) ≤ 2 * k`. -/
theorem threeAPFreeMaxCard_three_mul_le (k : ℕ) : threeAPFreeMaxCard (3 * k) ≤ 2 * k := by
  have h := threeAPFreeMaxCard_mul_le k 3
  rw [Nat.mul_comm k 3, threeAPFreeMaxCard_three] at h
  omega

/-- Sharp global `(2 / 3)` linear ceiling `3 * threeAPFreeMaxCard N ≤ 2 * N + 2` valid for every
`N : ℕ` (attaining equality at `N = 2` and `N = 5`). -/
theorem three_mul_threeAPFreeMaxCard_le (N : ℕ) :
    3 * threeAPFreeMaxCard N ≤ 2 * N + 2 := by
  have hdiv : 3 * (N / 3) + N % 3 = N := Nat.div_add_mod N 3
  have hmod_lt : N % 3 < 3 := Nat.mod_lt N (by decide : 0 < 3)
  have hsub := threeAPFreeMaxCard_subadditive (3 * (N / 3)) (N % 3)
  rw [hdiv] at hsub
  have hblock := threeAPFreeMaxCard_three_mul_le (N / 3)
  have hrem := threeAPFreeMaxCard_le_self (N % 3)
  omega

/-- Strict upper bound `threeAPFreeMaxCard N < N` for every `N ≥ 3`. -/
theorem threeAPFreeMaxCard_lt_self_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    threeAPFreeMaxCard N < N := by
  have hsplit : 3 + (N - 3) = N := Nat.add_sub_of_le hN
  have hsub := threeAPFreeMaxCard_subadditive 3 (N - 3)
  rw [hsplit, threeAPFreeMaxCard_three] at hsub
  have hrem := threeAPFreeMaxCard_le_self (N - 3)
  omega

end ExtremalFunction

/-! ### 3. Auxiliary Large Odd Prime Selector `elkinPrimeThreshold` and Torus-Shell Bridges -/

section PrimeSelectorAndTorusBridge

/-- Explicit prime threshold for the Green–Wolf modular torus pullback at scale `N`: any prime
`p ≥ elkinPrimeThreshold N` is at least `5` (hence odd, `p = 2 * H + 1` with `H = p / 2`), strictly
exceeds `N`, and satisfies both `elkinDim N ≤ H` and `(elkinDim N : ℝ) ≤ elkinWidthRatio N * H²`
whenever `1 ≤ N`. -/
noncomputable def elkinPrimeThreshold (N : ℕ) : ℕ :=
  max (max 5 (N + 1))
    (2 * max (elkinDim N)
      (Nat.ceil (Real.sqrt ((elkinDim N : ℝ) / elkinWidthRatio N))) + 1)

/-- Definitional unfolding of `elkinPrimeThreshold`. -/
theorem elkinPrimeThreshold_def (N : ℕ) :
    elkinPrimeThreshold N =
      max (max 5 (N + 1))
        (2 * max (elkinDim N)
          (Nat.ceil (Real.sqrt ((elkinDim N : ℝ) / elkinWidthRatio N))) + 1) :=
  rfl

/-- Uniform lower bound `5 ≤ elkinPrimeThreshold N` for every `N : ℕ`. -/
theorem five_le_elkinPrimeThreshold (N : ℕ) : 5 ≤ elkinPrimeThreshold N := by
  rw [elkinPrimeThreshold_def]
  exact le_trans (le_max_left 5 (N + 1)) (le_max_left _ _)

/-- Strict dominance `N < elkinPrimeThreshold N` for every `N : ℕ`. -/
theorem lt_elkinPrimeThreshold (N : ℕ) : N < elkinPrimeThreshold N := by
  have hle : N + 1 ≤ elkinPrimeThreshold N :=
    le_trans (le_max_right 5 (N + 1)) (le_max_left _ _)
  omega

/-- Dimension-headroom bound `2 * elkinDim N + 1 ≤ elkinPrimeThreshold N` for every `N : ℕ`. -/
theorem two_mul_elkinDim_lt_elkinPrimeThreshold (N : ℕ) :
    2 * elkinDim N + 1 ≤ elkinPrimeThreshold N := by
  rw [elkinPrimeThreshold_def]
  have hmax : elkinDim N ≤ max (elkinDim N)
      (Nat.ceil (Real.sqrt ((elkinDim N : ℝ) / elkinWidthRatio N))) :=
    le_max_left _ _
  exact le_trans (by omega) (le_max_right _ _)

/-- Concrete evaluation `elkinPrimeThreshold 0 = 5`. -/
@[scoped simp]
theorem elkinPrimeThreshold_zero : elkinPrimeThreshold 0 = 5 := by
  rw [elkinPrimeThreshold_def, elkinDim_zero, elkinWidthRatio_zero]
  simp

/-- Concrete evaluation `elkinPrimeThreshold 1 = 41` (`√(2 / (1 / 200)) = 20`). -/
theorem elkinPrimeThreshold_one : elkinPrimeThreshold 1 = 41 := by
  rw [elkinPrimeThreshold_def, elkinDim_one, elkinWidthRatio_one]
  have hdiv : ((2 : ℕ) : ℝ) / (1 / 200 : ℝ) = (20 : ℝ) ^ 2 := by norm_num
  rw [hdiv, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20), show Nat.ceil (20 : ℝ) = 20 by norm_num]
  norm_num

/-- Concrete evaluation `elkinPrimeThreshold 4 = 81` (`√(2 / (1 / 800)) = 40`). -/
theorem elkinPrimeThreshold_four : elkinPrimeThreshold 4 = 81 := by
  rw [elkinPrimeThreshold_def, elkinDim_four, elkinWidthRatio_four]
  have hdiv : ((2 : ℕ) : ℝ) / (1 / 800 : ℝ) = (40 : ℝ) ^ 2 := by norm_num
  rw [hdiv, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40), show Nat.ceil (40 : ℝ) = 40 by norm_num]
  norm_num

/-- Every prime `p ≥ 5` is odd and decomposes as `p = 2 * (p / 2) + 1`. -/
theorem odd_split_of_prime_ge_five {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    2 * (p / 2) + 1 = p := by
  have hmod_lt : p % 2 < 2 := Nat.mod_lt p (by decide : 0 < 2)
  have hmod_ne_zero : p % 2 ≠ 0 := by
    intro hzero
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hzero) with h1 | h2
    · omega
    · omega
  have hdiv := Nat.div_add_mod p 2
  omega

/-- **Master Prime-Modulus Admissibility Lemma**: for `1 ≤ N` and any prime
`p ≥ elkinPrimeThreshold N`, setting `H := p / 2` yields `2 * H + 1 = p`, `N < p`, `1 ≤ H`,
`elkinDim N ≤ H`, and `(elkinDim N : ℝ) ≤ elkinWidthRatio N * (H : ℝ) ^ 2`. -/
theorem elkinPrimeThreshold_half_properties {N p : ℕ} (hN : 1 ≤ N)
    (hp : Nat.Prime p) (hp_ge : elkinPrimeThreshold N ≤ p) :
    2 * (p / 2) + 1 = p ∧ N < p ∧ 1 ≤ p / 2 ∧ elkinDim N ≤ p / 2 ∧
      (elkinDim N : ℝ) ≤ elkinWidthRatio N * ((p / 2 : ℕ) : ℝ) ^ 2 := by
  have hodd : 2 * (p / 2) + 1 = p :=
    odd_split_of_prime_ge_five hp (le_trans (five_le_elkinPrimeThreshold N) hp_ge)
  have hNp : N < p := lt_of_lt_of_le (lt_elkinPrimeThreshold N) hp_ge
  set B : ℕ := max (elkinDim N)
    (Nat.ceil (Real.sqrt ((elkinDim N : ℝ) / elkinWidthRatio N)))
  have h2B : 2 * B + 1 ≤ p := le_trans (le_max_right _ _) hp_ge
  have hBH : B ≤ p / 2 := by omega
  have hdH : elkinDim N ≤ p / 2 := le_trans (le_max_left _ _) hBH
  have hH1 : 1 ≤ p / 2 := le_trans (one_le_elkinDim N) hdH
  have hceilH : Nat.ceil (Real.sqrt ((elkinDim N : ℝ) / elkinWidthRatio N)) ≤ p / 2 :=
    le_trans (le_max_right _ _) hBH
  have hδ_pos : 0 < elkinWidthRatio N := elkinWidthRatio_pos hN
  have hquot_nonneg : 0 ≤ (elkinDim N : ℝ) / elkinWidthRatio N :=
    div_nonneg (Nat.cast_nonneg _) hδ_pos.le
  have hsqrt_le : Real.sqrt ((elkinDim N : ℝ) / elkinWidthRatio N) ≤ ((p / 2 : ℕ) : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hceilH)
  have hsq_le : (elkinDim N : ℝ) / elkinWidthRatio N ≤ ((p / 2 : ℕ) : ℝ) ^ 2 := by
    calc
      (elkinDim N : ℝ) / elkinWidthRatio N =
          (Real.sqrt ((elkinDim N : ℝ) / elkinWidthRatio N)) ^ 2 :=
            (Real.sq_sqrt hquot_nonneg).symm
      _ ≤ ((p / 2 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hW_ge : (elkinDim N : ℝ) ≤ elkinWidthRatio N * ((p / 2 : ℕ) : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq_le hδ_pos.le
    rwa [mul_div_cancel₀ _ hδ_pos.ne'] at hmul
  exact ⟨hodd, hNp, hH1, hdH, hW_ge⟩

/-- Euclid's theorem furnishes a prime `p ≥ elkinPrimeThreshold N` for every `N : ℕ`. -/
theorem exists_prime_ge_elkinPrimeThreshold (N : ℕ) :
    ∃ p : ℕ, elkinPrimeThreshold N ≤ p ∧ Nat.Prime p :=
  Nat.exists_infinite_primes (elkinPrimeThreshold N)

/-- Exact identification of `AnnulusConcentration.annulusBox d H` with
`LatticeBallTorus.torusGrid H d`. -/
theorem annulusBox_eq_torusGrid (d H : ℕ) : annulusBox d H = torusGrid H d := by
  ext u
  rw [mem_annulusBox, mem_torusGrid]

/-- Whenever `H ≤ p`, every thin spherical annulus `thinAnnulus d H r W` embeds inside
`torusGrid p d`. -/
theorem thinAnnulus_subset_torusGrid {d H p : ℕ} (hHp : H ≤ p) (r W : ℝ) :
    thinAnnulus d H r W ⊆ torusGrid p d := by
  intro u hu
  have hu_box : u ∈ annulusBox d H := thinAnnulus_subset_annulusBox d H r W hu
  rw [annulusBox_eq_torusGrid] at hu_box
  exact torusGrid_mono hHp hu_box

/-- Every vector `u ∈ thinAnnulus d H r W` has all coordinates strictly below `H`. -/
theorem thinAnnulus_coord_lt_half {d H : ℕ} {r W : ℝ} {u : Fin d → ℕ}
    (hu : u ∈ thinAnnulus d H r W) (j : Fin d) : u j < H :=
  (mem_annulusBox.mp (thinAnnulus_subset_annulusBox d H r W hu)) j

/-- Weakened midpoint chord bound `∑ j, ((u₁ j : ℝ) - (u₂ j : ℝ)) ^ 2 ≤ W` matching the hypothesis
signature of `LatticeBallTorus.exists_threeAPFree_subset_of_midpoint_close`. -/
theorem thinAnnulus_midpoint_chord_le {d H : ℕ} {r W : ℝ} {u₁ u₂ u₃ : Fin d → ℕ}
    (hu₁ : u₁ ∈ thinAnnulus d H r W) (hu₂ : u₂ ∈ thinAnnulus d H r W)
    (hu₃ : u₃ ∈ thinAnnulus d H r W) (hmid : ∀ j : Fin d, u₁ j + u₃ j = 2 * u₂ j) :
    ∑ j : Fin d, ((u₁ j : ℝ) - (u₂ j : ℝ)) ^ 2 ≤ W :=
  le_of_lt (thinAnnulus_midpoint_chord_lt hu₁ hu₂ hu₃ hmid)

end PrimeSelectorAndTorusBridge

/-! ### 4. Metric-Entropy Cancellation and Torus-Annulus Synthesis -/

section MetricEntropySynthesis

/-- Exact square-root identity
`√(elkinWidthRatio N) / √(elkinDim N) = (1 / 20) * N ^ (-1 / elkinDim N)` for `N ≥ 1`. -/
theorem sqrt_elkinWidthRatio_div_sqrt_dim_eq {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (elkinWidthRatio N) / Real.sqrt (elkinDim N : ℝ) =
      ((1 : ℝ) / 20) * (N : ℝ) ^ (-(1 : ℝ) / (elkinDim N : ℝ)) := by
  set d := elkinDim N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hd_ne : (d : ℝ) ≠ 0 := (cast_elkinDim_pos N).ne'
  rw [← Real.sqrt_div (elkinWidthRatio_nonneg N) (d : ℝ)]
  have hquot_eq :
      elkinWidthRatio N / (d : ℝ) =
        (((1 : ℝ) / 20) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) ^ 2 := by
    rw [elkinWidthRatio_def, mul_pow]
    have hrpow_sq :
        ((N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) ^ (2 : ℕ) =
          (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      congr 1
      push_cast
      ring
    rw [hrpow_sq]
    field_simp [hd_ne]
    ring
  rw [hquot_eq]
  exact Real.sqrt_sq (by positivity)

/-- Scaled metric-entropy base identity: for `N ≥ 1` and `W = elkinWidthRatio N * H ^ 2`,
`10 * √W / √(elkinDim N) = (H / 2) * N ^ (-1 / elkinDim N)`. -/
theorem ten_mul_sqrt_width_div_sqrt_dim_eq {N : ℕ} (hN : 1 ≤ N) (H : ℕ) :
    10 * Real.sqrt (elkinWidthRatio N * (H : ℝ) ^ 2) / Real.sqrt (elkinDim N : ℝ) =
      ((H : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / (elkinDim N : ℝ)) := by
  rw [Real.sqrt_mul (elkinWidthRatio_nonneg N) ((H : ℝ) ^ 2), Real.sqrt_sq (Nat.cast_nonneg H)]
  calc
    10 * (Real.sqrt (elkinWidthRatio N) * (H : ℝ)) / Real.sqrt (elkinDim N : ℝ) =
        10 * (H : ℝ) * (Real.sqrt (elkinWidthRatio N) / Real.sqrt (elkinDim N : ℝ)) := by ring
    _ = 10 * (H : ℝ) * (((1 : ℝ) / 20) * (N : ℝ) ^ (-(1 : ℝ) / (elkinDim N : ℝ))) := by
        rw [sqrt_elkinWidthRatio_div_sqrt_dim_eq hN]
    _ = ((H : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / (elkinDim N : ℝ)) := by ring

/-- **Exact Metric-Entropy Cancellation Identity**: for `N ≥ 1` and every `H : ℕ`, raising the
normalized ball radius `10 * √(δ * H²) / √d` to the `d`-th power (`d = elkinDim N`) cancels
`N ^ (-1 / d) ^ d = N⁻¹` to yield `((H : ℝ) / 2) ^ d / N`. -/
theorem elkin_metric_entropy_ball_eq {N : ℕ} (hN : 1 ≤ N) (H : ℕ) :
    (10 * Real.sqrt (elkinWidthRatio N * (H : ℝ) ^ 2) /
        Real.sqrt (elkinDim N : ℝ)) ^ (elkinDim N) =
      ((H : ℝ) / 2) ^ (elkinDim N) / (N : ℝ) := by
  set d := elkinDim N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hd_ne : (d : ℝ) ≠ 0 := (cast_elkinDim_pos N).ne'
  rw [ten_mul_sqrt_width_div_sqrt_dim_eq hN H, mul_pow]
  have hrpow_d : ((N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) ^ d = (N : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    have hexp : -(1 : ℝ) / (d : ℝ) * (d : ℝ) = -1 := by field_simp [hd_ne]
    rw [hexp, Real.rpow_neg_one]
  rw [hrpow_d, ← div_eq_mul_inv]

/-- Exact factoring of the Green–Wolf second-moment collision term once the metric-entropy ball
factor equals `(H / 2) ^ d / N`. -/
theorem elkin_collision_term_eq {N p d H : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p) (m : ℕ) :
    ((N : ℝ) ^ 2 * (m : ℝ)) / ((p : ℝ) ^ d * (p : ℝ) ^ d) *
        (((H : ℝ) / 2) ^ d / (N : ℝ)) =
      (((N : ℝ) * (m : ℝ)) / (p : ℝ) ^ d) * (((H : ℝ) / (2 * (p : ℝ))) ^ d) := by
  have hN_ne : (N : ℝ) ≠ 0 := (show (0 : ℝ) < (N : ℝ) by exact_mod_cast hN).ne'
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hpd_ne : (p : ℝ) ^ d ≠ 0 := (pow_pos hp_pos d).ne'
  rw [div_pow, div_pow, mul_pow]
  field_simp [hN_ne, hp_ne, hpd_ne]

/-- Whenever `2 * H ≤ p`, `1 ≤ p`, and `1 ≤ d`, the collision ratio `(H / (2 * p)) ^ d` is at most
`1 / 2`. -/
theorem half_div_two_mul_prime_pow_le_half {p d H : ℕ}
    (hp : 1 ≤ p) (hd : 1 ≤ d) (h2H : 2 * H ≤ p) :
    ((H : ℝ) / (2 * (p : ℝ))) ^ d ≤ (1 : ℝ) / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h2p_pos : (0 : ℝ) < 2 * (p : ℝ) := by linarith
  have h2H_real : 2 * (H : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2H
  have hbase_le : (H : ℝ) / (2 * (p : ℝ)) ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ h2p_pos zero_lt_two]
    linarith
  calc
    ((H : ℝ) / (2 * (p : ℝ))) ^ d ≤ ((1 : ℝ) / 2) ^ d :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg H) h2p_pos.le) hbase_le d
    _ ≤ ((1 : ℝ) / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    _ = (1 : ℝ) / 2 := pow_one _

/-- Net half-preservation after alteration: subtracting the collision term leaves at least half of
the expected torus pullback `(1 / 2) * ((N * m) / p ^ d)`. -/
theorem elkin_alteration_net_lower_bound {N p H : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p)
    (h2H : 2 * H ≤ p) (m : ℕ) :
    ((1 : ℝ) / 2) * (((N : ℝ) * (m : ℝ)) / (p : ℝ) ^ (elkinDim N)) ≤
      ((N : ℝ) * (m : ℝ)) / (p : ℝ) ^ (elkinDim N) -
        ((N : ℝ) ^ 2 * (m : ℝ)) / ((p : ℝ) ^ (elkinDim N) * (p : ℝ) ^ (elkinDim N)) *
          (10 * Real.sqrt (elkinWidthRatio N * (H : ℝ) ^ 2) /
            Real.sqrt (elkinDim N : ℝ)) ^ (elkinDim N) := by
  set d := elkinDim N
  rw [elkin_metric_entropy_ball_eq hN H, elkin_collision_term_eq hN hp m]
  set M₁ : ℝ := ((N : ℝ) * (m : ℝ)) / (p : ℝ) ^ d
  have hM₁_nonneg : 0 ≤ M₁ := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg m)) (pow_pos hp_pos d).le
  have hpow_le : ((H : ℝ) / (2 * (p : ℝ))) ^ d ≤ (1 : ℝ) / 2 :=
    half_div_two_mul_prime_pow_le_half hp (one_le_elkinDim N) h2H
  have hmul_le : M₁ * (((H : ℝ) / (2 * (p : ℝ))) ^ d) ≤ M₁ * ((1 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left hpow_le hM₁_nonneg
  linarith

/-- Combining `(3 / 16) * (δ / √d) * H ^ d ≤ m` with `p = 2 * H + 1` yields the master shell
first-moment expression `(3 / 32) * N * (δ / √d) * (H / (2 * H + 1)) ^ d`. -/
theorem elkin_shell_first_moment_lower_bound {N p H m : ℕ} (hodd : 2 * H + 1 = p)
    (hm_ge : ((3 : ℝ) / 16) * (elkinWidthRatio N / Real.sqrt (elkinDim N : ℝ)) *
        (H : ℝ) ^ (elkinDim N) ≤ (m : ℝ)) :
    ((3 : ℝ) / 32) * (N : ℝ) * (elkinWidthRatio N / Real.sqrt (elkinDim N : ℝ)) *
        ((H : ℝ) / (2 * H + 1 : ℝ)) ^ (elkinDim N) ≤
      ((1 : ℝ) / 2) * (((N : ℝ) * (m : ℝ)) / (p : ℝ) ^ (elkinDim N)) := by
  set d := elkinDim N
  have hp_cast : (p : ℝ) = 2 * (H : ℝ) + 1 := by
    rw [← hodd]
    push_cast
    rfl
  rw [hp_cast]
  have hden_pos : (0 : ℝ) < (2 * (H : ℝ) + 1) ^ d := by positivity
  have hmul :
      ((1 : ℝ) / 2) *
          (((N : ℝ) * (((3 : ℝ) / 16) * (elkinWidthRatio N / Real.sqrt (d : ℝ)) * (H : ℝ) ^ d)) /
            (2 * (H : ℝ) + 1) ^ d) ≤
        ((1 : ℝ) / 2) * (((N : ℝ) * (m : ℝ)) / (2 * (H : ℝ) + 1) ^ d) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_ge (Nat.cast_nonneg N))
        hden_pos.le)
      (by norm_num)
  have hlhs_eq :
      ((1 : ℝ) / 2) *
          (((N : ℝ) * (((3 : ℝ) / 16) * (elkinWidthRatio N / Real.sqrt (d : ℝ)) * (H : ℝ) ^ d)) /
            (2 * (H : ℝ) + 1) ^ d) =
        ((3 : ℝ) / 32) * (N : ℝ) * (elkinWidthRatio N / Real.sqrt (d : ℝ)) *
          ((H : ℝ) / (2 * H + 1 : ℝ)) ^ d := by
    rw [div_pow]
    ring
  linarith

/-- **Elkin–Green–Wolf Torus-Annulus Synthesis (`4 ≤ N`, folded form)**: for every `N ≥ 4`, there
exists a progression-free subset `S ⊆ Finset.Icc 1 N` satisfying
`elkinConst * N * elkinPolyFactor N * elkinExpFactor N ≤ #S`. -/
theorem elkin_thin_annulus_four_le_folded_nat {N : ℕ} (hN : 4 ≤ N) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ IsBoundedRelationFreeNat 1 S ∧
      elkinConst * (N : ℝ) * elkinPolyFactor N * elkinExpFactor N ≤ (#S : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  set d := elkinDim N
  set δ := elkinWidthRatio N
  have hd1 : 1 ≤ d := one_le_elkinDim N
  obtain ⟨p, hp_ge, hp_prime⟩ := exists_prime_ge_elkinPrimeThreshold N
  obtain ⟨hodd, hNp, hH1, hdH, hW_ge⟩ := elkinPrimeThreshold_half_properties hN1 hp_prime hp_ge
  set H := p / 2
  set W : ℝ := δ * (H : ℝ) ^ 2
  obtain ⟨r, _, hA_card⟩ :=
    exists_thinAnnulus_card_ge hd1 hH1 (elkinWidthRatio_pos hN1)
      (elkinWidthRatio_le_two_mul_sqrt hN1)
  set A := thinAnnulus d H r W
  have h2H : 2 * H ≤ p := by omega
  obtain ⟨S, hS_sub, hS_mid, hS_card⟩ :=
    exists_threeAPFree_subset_of_midpoint_close hd1 hW_ge hp_prime hNp h2H
      (thinAnnulus_subset_torusGrid (by omega) r W)
      (fun _ hu j ↦ thinAnnulus_coord_lt_half hu j)
      (fun _ hu₁ _ hu₂ _ hu₃ hmid ↦ thinAnnulus_midpoint_chord_le hu₁ hu₂ hu₃ hmid)
  have hS_free : IsBoundedRelationFreeNat 1 S :=
    (isBoundedRelationFreeNat_one_iff_midpoint S).mpr hS_mid
  have hnet := elkin_alteration_net_lower_bound hN1 (by omega : 1 ≤ p) h2H #A
  have hshell := elkin_shell_first_moment_lower_bound hodd hA_card
  have hmaster := elkin_master_first_moment_ge hN hdH
  exact ⟨S, hS_sub, hS_free, le_trans hmaster (le_trans hshell (le_trans hnet hS_card))⟩

/-- **Small-`N` Singleton Synthesis (`2 ≤ N ≤ 3`, folded form)**: for `N ∈ {2, 3}`, the singleton
`{1} ⊆ Finset.Icc 1 N` satisfies `elkinConst * N * elkinPolyFactor N * elkinExpFactor N ≤ #{1}`. -/
theorem elkin_thin_annulus_small_folded_nat {N : ℕ} (hN2 : 2 ≤ N) (hN3 : N ≤ 3) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ IsBoundedRelationFreeNat 1 S ∧
      elkinConst * (N : ℝ) * elkinPolyFactor N * elkinExpFactor N ≤ (#S : ℝ) := by
  have hmem := singleton_mem_threeAPFreePowerset (by decide : 1 ≤ 1) (by omega : 1 ≤ N)
  rw [mem_threeAPFreePowerset] at hmem
  refine ⟨{1}, hmem.1, hmem.2, ?_⟩
  rw [Finset.card_singleton, Nat.cast_one]
  exact elkin_bound_le_one_of_le_three hN2 hN3

/-- Unified folded Elkin lower bound over `ℕ` valid for every `N ≥ 2`. -/
theorem elkin_thin_annulus_folded_nat {N : ℕ} (hN : 2 ≤ N) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ IsBoundedRelationFreeNat 1 S ∧
      elkinConst * (N : ℝ) * elkinPolyFactor N * elkinExpFactor N ≤ (#S : ℝ) := by
  by_cases hN4 : 4 ≤ N
  · exact elkin_thin_annulus_four_le_folded_nat hN4
  · exact elkin_thin_annulus_small_folded_nat hN (by omega : N ≤ 3)

end MetricEntropySynthesis

/-! ### 5. Headline Elkin (2010/2011) & Green–Wolf (2010) Theorems Over `ℕ` and `ℤ` -/

section HeadlineTheorems

/-- **Elkin's Thin Spherical Annulus Theorem over `ℕ` (Natural-Exponential Form)**: for every
`N ≥ 2`, there exists a three-term progression-free subset `S ⊆ Finset.Icc 1 N` of cardinality at
least `(1 / 50000) * N * (log N) ^ (1 / 4) * exp (-2 * √(2 * log 2) * √(log N))`. -/
theorem elkin_thin_annulus_nat {N : ℕ} (hN : 2 ≤ N) :
    ∃ S : Finset ℕ,
      S ⊆ Finset.Icc 1 N ∧
      Additive.BoundedRelationFree.IsBoundedRelationFreeNat 1 S ∧
      Additive.ConvexShell.ElkinDimensionBalance.elkinConst * (N : ℝ) *
        (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) *
        Real.exp (-2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ))) ≤
          (#S : ℝ) := by
  obtain ⟨S, hsub, hfree, hcard⟩ := elkin_thin_annulus_folded_nat hN
  rw [elkinPolyFactor_def, elkinExpFactor_def] at hcard
  exact ⟨S, hsub, hfree, hcard⟩

/-- **Elkin's Thin Spherical Annulus Theorem over `ℕ` (Canonical Base-`2` Form)**: for every
`N ≥ 2`, there exists a three-term progression-free subset `S ⊆ Finset.Icc 1 N` of cardinality at
least `(1 / 50000) * N * (log N) ^ (1 / 4) * 2 ^ (-2 * √(2 * log₂ N))`. -/
theorem elkin_thin_annulus_baseTwo_nat {N : ℕ} (hN : 2 ≤ N) :
    ∃ S : Finset ℕ,
      S ⊆ Finset.Icc 1 N ∧
      Additive.BoundedRelationFree.IsBoundedRelationFreeNat 1 S ∧
      Additive.ConvexShell.ElkinDimensionBalance.elkinConst * (N : ℝ) *
        (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) *
        (2 : ℝ) ^ (-2 * Real.sqrt (2 * Real.logb 2 (N : ℝ))) ≤ (#S : ℝ) := by
  obtain ⟨S, hsub, hfree, hcard⟩ := elkin_thin_annulus_folded_nat hN
  rw [elkinExpFactor_eq_elkinBaseTwoFactor, elkinPolyFactor_def, elkinBaseTwoFactor_def] at hcard
  exact ⟨S, hsub, hfree, hcard⟩

/-- **Elkin's Thin Spherical Annulus Theorem over `ℤ` (Natural-Exponential Form)**: for every
`N ≥ 2`, there exists an integer subset `S ⊆ Finset.Icc (1 : ℤ) (N : ℤ)` satisfying both
`DigitSphereShell.IsThreeAPFree S` and `BoundedRelationFree.IsBoundedRelationFreeInt 1 S` of
cardinality at least `elkinConst * N * (log N) ^ (1 / 4) * exp (-2 * √(2 * log 2) * √(log N))`. -/
theorem elkin_thin_annulus_int {N : ℕ} (hN : 2 ≤ N) :
    ∃ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) (N : ℤ) ∧
      Additive.DigitSphereShell.IsThreeAPFree S ∧
      Additive.BoundedRelationFree.IsBoundedRelationFreeInt 1 S ∧
      Additive.ConvexShell.ElkinDimensionBalance.elkinConst * (N : ℝ) *
        (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) *
        Real.exp (-2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ))) ≤
          (#S : ℝ) := by
  obtain ⟨S₀, hsub₀, hfree₀, hcard₀⟩ := elkin_thin_annulus_nat hN
  obtain ⟨hsubZ, hcardZ⟩ := natCastImage_subset_Icc_and_card hsub₀
  have hfree_int : IsBoundedRelationFreeInt 1 (S₀.image Nat.cast) :=
    (isBoundedRelationFreeNat_iff_image_int 1 S₀).mp hfree₀
  have hfree_ap3 : IsThreeAPFree (S₀.image Nat.cast) :=
    (isThreeAPFree_iff_isBoundedRelationFreeInt_one _).mpr hfree_int
  refine ⟨S₀.image Nat.cast, hsubZ, hfree_ap3, hfree_int, ?_⟩
  rwa [hcardZ]

/-- **Elkin's Thin Spherical Annulus Theorem over `ℤ` (Canonical Base-`2` Form)**: for every
`N ≥ 2`, there exists an integer subset `S ⊆ Finset.Icc (1 : ℤ) (N : ℤ)` satisfying both
`DigitSphereShell.IsThreeAPFree S` and `BoundedRelationFree.IsBoundedRelationFreeInt 1 S` of
cardinality at least `elkinConst * N * (log N) ^ (1 / 4) * 2 ^ (-2 * √(2 * log₂ N))`. -/
theorem elkin_thin_annulus_baseTwo_int {N : ℕ} (hN : 2 ≤ N) :
    ∃ S : Finset ℤ,
      S ⊆ Finset.Icc (1 : ℤ) (N : ℤ) ∧
      Additive.DigitSphereShell.IsThreeAPFree S ∧
      Additive.BoundedRelationFree.IsBoundedRelationFreeInt 1 S ∧
      Additive.ConvexShell.ElkinDimensionBalance.elkinConst * (N : ℝ) *
        (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) *
        (2 : ℝ) ^ (-2 * Real.sqrt (2 * Real.logb 2 (N : ℝ))) ≤ (#S : ℝ) := by
  obtain ⟨S₀, hsub₀, hfree₀, hcard₀⟩ := elkin_thin_annulus_baseTwo_nat hN
  obtain ⟨hsubZ, hcardZ⟩ := natCastImage_subset_Icc_and_card hsub₀
  have hfree_int : IsBoundedRelationFreeInt 1 (S₀.image Nat.cast) :=
    (isBoundedRelationFreeNat_iff_image_int 1 S₀).mp hfree₀
  have hfree_ap3 : IsThreeAPFree (S₀.image Nat.cast) :=
    (isThreeAPFree_iff_isBoundedRelationFreeInt_one _).mpr hfree_int
  refine ⟨S₀.image Nat.cast, hsubZ, hfree_ap3, hfree_int, ?_⟩
  rwa [hcardZ]

/-- **Existential Constant Formulation of Elkin's Theorem over `ℕ`**: there exists an absolute
constant `c > 0` such that for every `N ≥ 2`, `{1, ..., N}` contains a progression-free subset of
size at least `c * N * (log N) ^ (1 / 4) * exp (-2 * √(2 * log 2) * √(log N))`. -/
theorem exists_elkin_progressionFree_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ S : Finset ℕ,
          S ⊆ Finset.Icc 1 N ∧
          Additive.BoundedRelationFree.IsBoundedRelationFreeNat 1 S ∧
          c * (N : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) *
            Real.exp (-2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ))) ≤
              (#S : ℝ) :=
  ⟨elkinConst, elkinConst_pos, fun _ hN ↦ elkin_thin_annulus_nat hN⟩

/-- **Existential Constant Formulation of Elkin's Theorem (Base-`2` Form)**: there exists an
absolute constant `c > 0` such that for every `N ≥ 2`, `{1, ..., N}` contains a progression-free
subset of size at least `c * N * (log N) ^ (1 / 4) * 2 ^ (-2 * √(2 * log₂ N))`. -/
theorem exists_elkin_progressionFree_baseTwo_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ S : Finset ℕ,
          S ⊆ Finset.Icc 1 N ∧
          Additive.BoundedRelationFree.IsBoundedRelationFreeNat 1 S ∧
          c * (N : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) *
            (2 : ℝ) ^ (-2 * Real.sqrt (2 * Real.logb 2 (N : ℝ))) ≤ (#S : ℝ) :=
  ⟨elkinConst, elkinConst_pos, fun _ hN ↦ elkin_thin_annulus_baseTwo_nat hN⟩

/-- **Existential Constant Formulation of Elkin's Theorem over `ℤ`**: there exists an absolute
constant `c > 0` such that for every `N ≥ 2`, `Finset.Icc (1 : ℤ) (N : ℤ)` contains a subset `S`
satisfying `IsThreeAPFree S` and `IsBoundedRelationFreeInt 1 S` of size at least
`c * N * (log N) ^ (1 / 4) * exp (-2 * √(2 * log 2) * √(log N))`. -/
theorem exists_elkin_progressionFree_int_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ S : Finset ℤ,
          S ⊆ Finset.Icc (1 : ℤ) (N : ℤ) ∧
          Additive.DigitSphereShell.IsThreeAPFree S ∧
          Additive.BoundedRelationFree.IsBoundedRelationFreeInt 1 S ∧
          c * (N : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) *
            Real.exp (-2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ))) ≤
              (#S : ℝ) :=
  ⟨elkinConst, elkinConst_pos, fun _ hN ↦ elkin_thin_annulus_int hN⟩

end HeadlineTheorems

/-! ### 6. Extremal Bounds on `r₃(N)`, Dominance Over Behrend, Power-Saving, and Sharpness -/

section ExtremalDominanceAndSharpness

/-- Folded Elkin lower bound on `(threeAPFreeMaxCard N : ℝ)` for every `N ≥ 2`. -/
theorem elkin_folded_lower_bound_threeAPFreeMaxCard {N : ℕ} (hN : 2 ≤ N) :
    elkinConst * (N : ℝ) * elkinPolyFactor N * elkinExpFactor N ≤
      (threeAPFreeMaxCard N : ℝ) := by
  obtain ⟨S, hsub, hfree, hcard⟩ := elkin_thin_annulus_folded_nat hN
  exact le_trans hcard (by exact_mod_cast card_le_threeAPFreeMaxCard hsub hfree)

/-- **Elkin Extremal Lower Bound on `r₃(N)` (Natural-Exponential Form)**: for every `N ≥ 2`,
`elkinConst * N * (log N) ^ (1 / 4) * exp (-2 * √(2 * log 2) * √(log N)) ≤ threeAPFreeMaxCard N`. -/
theorem elkin_lower_bound_threeAPFreeMaxCard {N : ℕ} (hN : 2 ≤ N) :
    Additive.ConvexShell.ElkinDimensionBalance.elkinConst * (N : ℝ) *
      (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) *
      Real.exp (-2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ))) ≤
        (threeAPFreeMaxCard N : ℝ) := by
  have h := elkin_folded_lower_bound_threeAPFreeMaxCard hN
  rwa [elkinPolyFactor_def, elkinExpFactor_def] at h

/-- **Elkin Extremal Lower Bound on `r₃(N)` (Canonical Base-`2` Form)**: for every `N ≥ 2`,
`elkinConst * N * (log N) ^ (1 / 4) * 2 ^ (-2 * √(2 * log₂ N)) ≤ threeAPFreeMaxCard N`. -/
theorem elkin_baseTwo_lower_bound_threeAPFreeMaxCard {N : ℕ} (hN : 2 ≤ N) :
    Additive.ConvexShell.ElkinDimensionBalance.elkinConst * (N : ℝ) *
      (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) *
      (2 : ℝ) ^ (-2 * Real.sqrt (2 * Real.logb 2 (N : ℝ))) ≤
        (threeAPFreeMaxCard N : ℝ) := by
  have h := elkin_folded_lower_bound_threeAPFreeMaxCard hN
  rwa [elkinExpFactor_eq_elkinBaseTwoFactor, elkinPolyFactor_def, elkinBaseTwoFactor_def] at h

/-- Totalized extension of `elkin_lower_bound_threeAPFreeMaxCard` to all `N ≥ 1` (since at `N = 1`
the left-hand side vanishes while `threeAPFreeMaxCard 1 = 1`). -/
theorem elkin_lower_bound_threeAPFreeMaxCard_one_le {N : ℕ} (hN : 1 ≤ N) :
    elkinConst * (N : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) *
      Real.exp (-2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ))) ≤
        (threeAPFreeMaxCard N : ℝ) := by
  by_cases hN2 : 2 ≤ N
  · exact elkin_lower_bound_threeAPFreeMaxCard hN2
  · have hN_eq : N = 1 := by omega
    rw [hN_eq, threeAPFreeMaxCard_one]
    simp only [Nat.cast_one, Real.log_one]
    rw [Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0)]
    norm_num

/-- Closed-form dyadic quadratic lower bound along `N = 2 ^ (2 * k ^ 2)` (`k ≥ 1`):
`elkinConst * 2 ^ (2 * k ^ 2) * (log (2 ^ (2 * k ^ 2))) ^ (1 / 4) * (1 / 16) ^ k` never exceeds
`threeAPFreeMaxCard (2 ^ (2 * k ^ 2))`. -/
theorem elkin_dyadic_quadratic_lower_bound_threeAPFreeMaxCard {k : ℕ} (hk : 1 ≤ k) :
    elkinConst * ((2 ^ (2 * k ^ 2) : ℕ) : ℝ) *
      (Real.log ((2 ^ (2 * k ^ 2) : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) * ((1 : ℝ) / 16) ^ k ≤
        (threeAPFreeMaxCard (2 ^ (2 * k ^ 2)) : ℝ) := by
  have hge2 : 2 ≤ 2 ^ (2 * k ^ 2) :=
    (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith))
  have h := elkin_folded_lower_bound_threeAPFreeMaxCard hge2
  rwa [elkinExpFactor_two_pow_two_mul_sq, elkinPolyFactor_def] at h

/-- **Asymptotic Dominance Over the Unprefactored `N * 2 ^ (-2 * √(2 * log₂ N))` Barrier**: for
every real constant `K`, there exists `N₀ ≥ 2` such that for all `N ≥ N₀`,
`K * N * 2 ^ (-2 * √(2 * log₂ N)) ≤ threeAPFreeMaxCard N`. -/
theorem threeAPFreeMaxCard_dominates_unprefactored_barrier (K : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      K * (N : ℝ) * (2 : ℝ) ^ (-2 * Real.sqrt (2 * Real.logb 2 (N : ℝ))) ≤
        (threeAPFreeMaxCard N : ℝ) := by
  obtain ⟨N₀, hN₀, hdom⟩ := exists_threshold_elkin_gt_mul_barrier K
  refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
  have h1 := hdom N hN
  rw [elkinBaseTwoFactor_def] at h1
  have h2 := elkin_folded_lower_bound_threeAPFreeMaxCard (le_trans hN₀ hN)
  rw [elkinExpFactor_eq_elkinBaseTwoFactor, elkinBaseTwoFactor_def] at h2
  exact le_trans h1 h2

/-- **Asymptotic Dominance Over Behrend's `(log N) ^ (-1 / 4)` Bound (Natural-Exponential Form)**:
for every real constant `K`, there exists `N₀ ≥ 3` such that for all `N ≥ N₀`,
`K * N * (log N) ^ (-1 / 4) * exp (-2 * √(2 * log 2) * √(log N)) ≤ threeAPFreeMaxCard N`, proving
that Elkin's thin spherical annulus strictly dominates Behrend's single-sphere bound by an
arbitrarily large multiplicative factor. -/
theorem threeAPFreeMaxCard_dominates_behrend_bound (K : ℝ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      K * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 4) *
        Real.exp (-2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ))) ≤
          (threeAPFreeMaxCard N : ℝ) := by
  obtain ⟨N₀, hN₀, hdom⟩ := exists_threshold_elkin_gt_mul_behrend K
  refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
  have h1 := hdom N hN
  rw [behrendPolyFactor_def, elkinExpFactor_def] at h1
  have h2 := elkin_folded_lower_bound_threeAPFreeMaxCard
    (le_trans (by decide : 2 ≤ 3) (le_trans hN₀ hN))
  rw [elkinExpFactor_def] at h2
  exact le_trans h1 h2

/-- **Asymptotic Dominance Over Behrend's `(log N) ^ (-1 / 4)` Bound (Base-`2` Form)**: for every
real constant `K`, there exists `N₀ ≥ 3` such that for all `N ≥ N₀`,
`K * N * (log N) ^ (-1 / 4) * 2 ^ (-2 * √(2 * log₂ N)) ≤ threeAPFreeMaxCard N`. -/
theorem threeAPFreeMaxCard_dominates_behrend_baseTwo_bound (K : ℝ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      K * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 4) *
        (2 : ℝ) ^ (-2 * Real.sqrt (2 * Real.logb 2 (N : ℝ))) ≤
          (threeAPFreeMaxCard N : ℝ) := by
  obtain ⟨N₀, hN₀, hdom⟩ := threeAPFreeMaxCard_dominates_behrend_bound K
  refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
  have hbridge := elkinExpFactor_eq_elkinBaseTwoFactor N
  rw [elkinExpFactor_def, elkinBaseTwoFactor_def] at hbridge
  rw [← hbridge]
  exact hdom N hN

/-- Direct cross-chapter comparison: the canonical single-sphere `behrendRuzsaSetNat N 1` is always
bounded in cardinality by `threeAPFreeMaxCard N`. -/
theorem card_behrendRuzsaSetNat_one_le_threeAPFreeMaxCard (N : ℕ) :
    #(behrendRuzsaSetNat N 1) ≤ threeAPFreeMaxCard N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact card_le_threeAPFreeMaxCard (behrendRuzsaSetNat_subset_Icc hN 1)
      (isBoundedRelationFreeNat_behrendRuzsaSetNat N 1)

/-- Direct cross-chapter comparison: every Behrend digit sphere shell `digitSphereImageNat d m R B`
with `1 ≤ m` and `2 * m - 1 ≤ B` has cardinality at most `threeAPFreeMaxCard (B ^ d)`. -/
theorem card_digitSphereImageNat_le_threeAPFreeMaxCard {d m R B : ℕ}
    (hm : 1 ≤ m) (hB : 2 * m - 1 ≤ B) :
    #(digitSphereImageNat d m R B) ≤ threeAPFreeMaxCard (B ^ d) := by
  have hmB : m ≤ B := by omega
  have hfree : IsBoundedRelationFreeNat 1 (digitSphereImageNat d m R B) := by
    rw [isBoundedRelationFreeNat_one_iff_isThreeAPFree_image, image_cast_digitSphereImageNat]
    exact isThreeAPFree_digitSphereImage hm hB
  exact card_le_threeAPFreeMaxCard (digitSphereImageNat_subset_Icc hmB) hfree

/-- Optimal Behrend digit sphere shells `optimalDigitSphereImage d m B` (`1 ≤ m`, `2 * m - 1 ≤ B`)
have cardinality at most `threeAPFreeMaxCard (B ^ d)`. -/
theorem card_optimalDigitSphereImage_le_threeAPFreeMaxCard {d m B : ℕ}
    (hm : 1 ≤ m) (hB : 2 * m - 1 ≤ B) :
    #(optimalDigitSphereImage d m B) ≤ threeAPFreeMaxCard (B ^ d) := by
  have hmB : m ≤ B := by omega
  have hsub : optimalDigitSphereImage d m B ⊆ Finset.Icc (1 : ℤ) ((B ^ d : ℕ) : ℤ) := by
    simpa using optimalDigitSphereImage_subset_Icc (d := d) hmB
  exact card_le_threeAPFreeMaxCard_int hsub (isThreeAPFree_optimalDigitSphereImage hm hB)

/-- **Subpolynomial Power-Saving Dominance for `r₃(N)`**: for every `ε > 0`, there exists an
explicit threshold `N₀ ≥ 3` such that `(N : ℝ) ^ (1 - ε) ≤ (threeAPFreeMaxCard N : ℝ)` for all
`N ≥ N₀`. -/
theorem exists_threshold_threeAPFreeMaxCard_ge_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) ^ (1 - ε) ≤ (threeAPFreeMaxCard N : ℝ) := by
  set A : ℝ := -Real.log elkinConst
  set B : ℝ := 2 * Real.sqrt (2 * Real.log 2)
  have hA_pos : 0 < A := by
    have hlt : Real.log elkinConst < Real.log 1 := Real.log_lt_log elkinConst_pos elkinConst_lt_one
    rw [Real.log_one] at hlt
    dsimp only [A]
    linarith
  set M : ℝ := max 1 ((A + B) / ε)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one hM1
  have hM_div : (A + B) / ε ≤ M := le_max_right 1 _
  refine ⟨max 3 (Nat.ceil (Real.exp (M ^ 2))), le_max_left 3 _, fun N hN ↦ ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_left 3 _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge_exp : Real.exp (M ^ 2) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right 3 _) hN)
  have hlog_ge : M ^ 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp (M ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hN_ge_exp
  have hlog_gt_one : 1 < Real.log (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num) h3]
  have hpoly_ge_one : 1 ≤ elkinPolyFactor N := by
    rw [elkinPolyFactor_def]
    exact Real.one_le_rpow hlog_gt_one.le (by norm_num)
  set x : ℝ := Real.sqrt (Real.log (N : ℝ))
  have hx_ge_M : M ≤ x := by
    rw [← Real.sqrt_sq hM_nonneg]
    exact Real.sqrt_le_sqrt hlog_ge
  have hx_ge_one : 1 ≤ x := le_trans hM1 hx_ge_M
  have hx_sq : x ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt (le_trans zero_le_one hlog_gt_one.le)
  have hAB_le : A + B ≤ ε * x := by
    have hmul := mul_le_mul_of_nonneg_right hM_div hε.le
    rw [div_mul_cancel₀ _ hε.ne'] at hmul
    linarith [mul_le_mul_of_nonneg_left hx_ge_M hε.le]
  have hexp_ineq : A + B * x ≤ ε * Real.log (N : ℝ) := by
    have hmul : (A + B) * x ≤ (ε * x) * x :=
      mul_le_mul_of_nonneg_right hAB_le (le_trans zero_le_one hx_ge_one)
    rw [← hx_sq]
    nlinarith
  have hrpow_le : (N : ℝ) ^ (1 - ε) ≤ elkinConst * (N : ℝ) * elkinExpFactor N := by
    rw [Real.rpow_def_of_pos hN_pos, elkinExpFactor_def]
    have hc_eq : elkinConst = Real.exp (-A) := by
      dsimp only [A]
      rw [neg_neg, Real.exp_log elkinConst_pos]
    nth_rw 2 [(Real.exp_log hN_pos).symm]
    rw [hc_eq, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [B, x] at hexp_ineq
    linarith
  have helk_le :
      elkinConst * (N : ℝ) * elkinExpFactor N ≤
        elkinConst * (N : ℝ) * elkinPolyFactor N * elkinExpFactor N := by
    have hpos : 0 ≤ elkinConst * (N : ℝ) * elkinExpFactor N :=
      mul_nonneg (mul_nonneg elkinConst_nonneg hN_pos.le) (elkinExpFactor_pos N).le
    linarith [mul_le_mul_of_nonneg_left hpoly_ge_one hpos]
  exact le_trans hrpow_le
    (le_trans helk_le (elkin_folded_lower_bound_threeAPFreeMaxCard (by omega : 2 ≤ N)))

/-- **Refutation of Polynomial Upper Ceilings on `r₃(N)`**: there is no exponent `ε > 0` such that
`(threeAPFreeMaxCard N : ℝ) ≤ (N : ℝ) ^ (1 - ε)` holds for all `N ≥ 2`. -/
theorem no_universal_rpow_upper_bound_threeAPFreeMaxCard {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ N : ℕ, 2 ≤ N → (threeAPFreeMaxCard N : ℝ) ≤ (N : ℝ) ^ (1 - ε) := by
  intro hall
  obtain ⟨N₀, hN₀, hlow⟩ := exists_threshold_threeAPFreeMaxCard_ge_rpow (half_pos hε)
  have hlo := hlow N₀ le_rfl
  have hhi := hall N₀ (by omega : 2 ≤ N₀)
  have hN₀_gt1 : (1 : ℝ) < (N₀ : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
    linarith
  linarith [Real.rpow_lt_rpow_of_exponent_lt hN₀_gt1 (show 1 - ε < 1 - ε / 2 by linarith)]

/-- At `N = 0`, the analytic Elkin lower-bound expression evaluates to `0`. -/
theorem elkin_formula_zero_at_zero :
    elkinConst * ((0 : ℕ) : ℝ) * (Real.log ((0 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) *
      Real.exp (-2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log ((0 : ℕ) : ℝ))) = 0 := by
  simp

/-- At `N = 1`, `Real.log 1 = 0` causes the analytic Elkin expression to vanish, whereas
`threeAPFreeMaxCard 1 = 1`. -/
theorem elkin_formula_zero_at_one :
    elkinConst * ((1 : ℕ) : ℝ) * (Real.log ((1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) *
      Real.exp (-2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log ((1 : ℕ) : ℝ))) = 0 := by
  simp only [Nat.cast_one, Real.log_one]
  rw [Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0)]
  ring

/-- **Exact Positivity Domain of the Analytic Elkin Bound**: the Elkin lower-bound expression is
strictly positive if and only if `2 ≤ N`. -/
theorem elkin_formula_pos_iff_two_le {N : ℕ} :
    0 < elkinConst * (N : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) *
      Real.exp (-2 * Real.sqrt (2 * Real.log 2) * Real.sqrt (Real.log (N : ℝ))) ↔
        2 ≤ N := by
  constructor
  · intro hpos
    by_contra hlt
    have hcases : N = 0 ∨ N = 1 := by omega
    rcases hcases with rfl | rfl
    · rw [elkin_formula_zero_at_zero] at hpos
      exact lt_irrefl 0 hpos
    · rw [elkin_formula_zero_at_one] at hpos
      exact lt_irrefl 0 hpos
  · intro hN
    have h := elkin_bound_pos hN
    rwa [elkinPolyFactor_def, elkinExpFactor_def] at h

end ExtremalDominanceAndSharpness

end Additive.ElkinThinAnnulus

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Mul

/-!
# Schur Convexity, Separable Karamata Sums, and the Marshall–Olkin Schur–Ostrowski Theorem

Building on `PaperLib.Analysis.Convex.Majorization` (`TauCeti.MajorizedBy`,
`TauCeti.decSort`, `TauCeti.incSort`, `TauCeti.robinHood`, `TauCeti.mem_of_prefixSum_le_of_sum_eq`,
and `TauCeti.MajorizedBy.sum_comp_le_of_convexOn`), this module develops the multivariable theory
of Schur-convex and Schur-concave functions on domains `Ω ⊆ Fin n → ℝ`:

1. **Permutation-invariant sets and functions**: `PaperLib.SchurConvex.IsPermInvariantSet` and
   `PaperLib.SchurConvex.IsPermInvariantOn`, rearrangement invariance (`decSort`, `incSort`),
   preservation of permutation invariance under topological `interior`, downward closure of convex
   permutation-invariant sets under `MajorizedBy`, and `Fin 2` swap characterizations.
2. **Convexity of lower majorization sets and interior barycentric approximation**: convexity and
   permutation invariance of `{w | MajorizedBy w y}`, elementary Robin Hood majorization
   `MajorizedBy (robinHood x i j δ) x` on arbitrary unsorted tuples, constant-vector translation,
   and barycentric interior approximation `(1 - ε) • x + ε • zBar`.
3. **Schur convexity and concavity**: `PaperLib.SchurConvex.SchurConvexOn`,
   `PaperLib.SchurConvex.SchurConcaveOn`, negation duality, automatic permutation invariance on
   permutation-invariant domains, algebraic and monotone composition closure, Karamata separable
   sums `fun x ↦ ∑ i, g (x i)`, and symmetric convex/concave functions.
4. **Marshall–Olkin Schur–Ostrowski differential criterion**: coordinate-update partial derivative
   bridge `PaperLib.SchurConvex.hasDerivAt_comp_update`, full equivalence
   `PaperLib.SchurConvex.schurConvexOn_iff_deriv_update` and
   `PaperLib.SchurConvex.schurConcaveOn_iff_deriv_update` (together with `fderiv` forms and
   `Fin 2` planar specializations) for continuous functions on `Ω` that are Fréchet differentiable
   on `interior Ω`, and strict/boundary sharpness witnesses on `Fin 2 → ℝ`.

## Main declarations

* `PaperLib.SchurConvex.IsPermInvariantSet`, `PaperLib.SchurConvex.IsPermInvariantSet.interior`,
  `PaperLib.SchurConvex.IsPermInvariantOn`,
  `PaperLib.SchurConvex.MajorizedBy.mem_of_convex_of_isPermInvariantSet`
* `PaperLib.SchurConvex.convex_setOf_majorizedBy_right`,
  `PaperLib.SchurConvex.majorizedBy_robinHood`, `PaperLib.SchurConvex.MajorizedBy.add_const`,
  `PaperLib.SchurConvex.majorizedBy_const_average`
* `PaperLib.SchurConvex.SchurConvexOn`, `PaperLib.SchurConvex.SchurConcaveOn`,
  `PaperLib.SchurConvex.schurConcaveOn_iff_neg_schurConvexOn`,
  `PaperLib.SchurConvex.SchurConvexOn.isPermInvariantOn`,
  `PaperLib.SchurConvex.SchurConcaveOn.isPermInvariantOn`,
  `PaperLib.SchurConvex.schurConvexOn_sum_comp_of_convexOn`,
  `PaperLib.SchurConvex.schurConcaveOn_sum_comp_of_concaveOn`,
  `PaperLib.SchurConvex.schurConvexOn_of_convexOn_of_isPermInvariantOn`,
  `PaperLib.SchurConvex.schurConcaveOn_of_concaveOn_of_isPermInvariantOn`
* `PaperLib.SchurConvex.hasDerivAt_comp_update`, `PaperLib.SchurConvex.deriv_comp_update`,
  `PaperLib.SchurConvex.schurConvexOn_iff_fderiv`,
  `PaperLib.SchurConvex.schurConcaveOn_iff_fderiv`,
  `PaperLib.SchurConvex.schurConvexOn_iff_deriv_update`,
  `PaperLib.SchurConvex.schurConcaveOn_iff_deriv_update`,
  `PaperLib.SchurConvex.schurConvexOn_fin2_iff_deriv_update`,
  `PaperLib.SchurConvex.schurConcaveOn_fin2_iff_deriv_update`
* `PaperLib.SchurConvex.exists_schurConvexOn_not_schurConcaveOn_fin2`,
  `PaperLib.SchurConvex.exists_schurConvexOn_deriv_sub_eq_zero_fin2`

## References

* A. W. Marshall, I. Olkin, and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2010, doi:10.1007/978-0-387-68276-1.
* A. W. Marshall, D. W. Walkup, and R. J.-B. Wets, *Order-preserving functions: Applications to
  majorization and order statistics*, Pacific J. Math. **23** (1967), 569–584,
  doi:10.2140/pjm.1967.23.569.
* T. Ando, *Majorization, doubly stochastic matrices, and comparison of eigenvalues*, Linear
  Algebra Appl. **118** (1989), 163–248, doi:10.1016/0024-3795(89)90580-6.
-/

public section

open Filter Finset Function Topology

namespace PaperLib.SchurConvex

open TauCeti

/-! ### 1. Permutation-invariant sets and functions on `Fin n → ℝ` -/

section PermInvariance

variable {n : ℕ} {Ω Ω₁ Ω₂ : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}

/-- A subset `Ω ⊆ Fin n → ℝ` is *permutation-invariant* if permuting the coordinates of any member
of `Ω` yields a member of `Ω`. -/
def IsPermInvariantSet (Ω : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃x⦄, x ∈ Ω → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ Ω

theorem isPermInvariantSet_def :
    IsPermInvariantSet Ω ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ Ω := Iff.rfl

@[grind =]
theorem isPermInvariantSet_iff :
    IsPermInvariantSet Ω ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ σ : Equiv.Perm (Fin n), x ∘ σ ∈ Ω := Iff.rfl

/-- Applying `IsPermInvariantSet` to a tuple `x ∈ Ω` and permutation `σ`. -/
theorem IsPermInvariantSet.comp_perm_mem (hΩ : IsPermInvariantSet Ω) {x : Fin n → ℝ} (hx : x ∈ Ω)
    (σ : Equiv.Perm (Fin n)) : x ∘ σ ∈ Ω :=
  hΩ hx σ

/-- Membership in a permutation-invariant set is invariant under coordinate permutations. -/
theorem IsPermInvariantSet.comp_perm_mem_iff (hΩ : IsPermInvariantSet Ω) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : x ∘ σ ∈ Ω ↔ x ∈ Ω :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using hΩ h σ.symm, fun h ↦ hΩ h σ⟩

/-- A permutation-invariant set contains `decSort x` for every `x ∈ Ω`. -/
theorem IsPermInvariantSet.decSort_mem (hΩ : IsPermInvariantSet Ω) {x : Fin n → ℝ} (hx : x ∈ Ω) :
    decSort x ∈ Ω := by
  obtain ⟨σ, hσ⟩ := exists_perm_decSort x
  exact hσ ▸ hΩ hx σ

/-- A permutation-invariant set contains `incSort x` for every `x ∈ Ω`. -/
theorem IsPermInvariantSet.incSort_mem (hΩ : IsPermInvariantSet Ω) {x : Fin n → ℝ} (hx : x ∈ Ω) :
    incSort x ∈ Ω := by
  obtain ⟨σ, hσ⟩ := exists_perm_incSort x
  exact hσ ▸ hΩ hx σ

/-- The ambient space `Set.univ : Set (Fin n → ℝ)` is permutation-invariant. -/
theorem IsPermInvariantSet.univ : IsPermInvariantSet (Set.univ : Set (Fin n → ℝ)) :=
  fun _ _ _ ↦ Set.mem_univ _

/-- The topological interior of a permutation-invariant set in `Fin n → ℝ` is
permutation-invariant. -/
theorem IsPermInvariantSet.interior (hΩ : IsPermInvariantSet Ω) :
    IsPermInvariantSet (_root_.interior Ω) := by
  intro x hx σ
  let U : Set (Fin n → ℝ) := (fun z : Fin n → ℝ ↦ z ∘ σ.symm) ⁻¹' _root_.interior Ω
  have hUopen : IsOpen U :=
    isOpen_interior.preimage (continuous_pi fun i ↦ continuous_apply (σ.symm i))
  have hxU : x ∘ σ ∈ U := by
    change (x ∘ σ) ∘ σ.symm ∈ _root_.interior Ω
    simpa [Function.comp_assoc] using hx
  have hUsub : U ⊆ Ω := fun z hz ↦ by
    have hz' : z ∘ σ.symm ∈ Ω := interior_subset hz
    simpa [Function.comp_assoc] using hΩ hz' σ
  exact interior_maximal hUsub hUopen hxU

/-- A function `φ : (Fin n → ℝ) → ℝ` is *permutation-invariant on `Ω`* if `φ (x ∘ σ) = φ x` for
every `x ∈ Ω` and every coordinate permutation `σ`. -/
def IsPermInvariantOn (φ : (Fin n → ℝ) → ℝ) (Ω : Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃x⦄, x ∈ Ω → ∀ σ : Equiv.Perm (Fin n), φ (x ∘ σ) = φ x

theorem isPermInvariantOn_def :
    IsPermInvariantOn φ Ω ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ σ : Equiv.Perm (Fin n), φ (x ∘ σ) = φ x := Iff.rfl

@[grind =]
theorem isPermInvariantOn_iff :
    IsPermInvariantOn φ Ω ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ σ : Equiv.Perm (Fin n), φ (x ∘ σ) = φ x := Iff.rfl

/-- Applying `IsPermInvariantOn` to `x ∈ Ω` and a permutation `σ`. -/
theorem IsPermInvariantOn.comp_perm_eq (hφ : IsPermInvariantOn φ Ω) {x : Fin n → ℝ} (hx : x ∈ Ω)
    (σ : Equiv.Perm (Fin n)) : φ (x ∘ σ) = φ x :=
  hφ hx σ

/-- Restriction of `IsPermInvariantOn` to a subset. -/
theorem IsPermInvariantOn.mono (hφ : IsPermInvariantOn φ Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsPermInvariantOn φ Ω₁ :=
  fun _ hx σ ↦ hφ (hsub hx) σ

/-- A permutation-invariant function on `Ω` takes the same value at `decSort x` and `x`. -/
theorem IsPermInvariantOn.decSort_eq (hφ : IsPermInvariantOn φ Ω) {x : Fin n → ℝ} (hx : x ∈ Ω) :
    φ (decSort x) = φ x := by
  obtain ⟨σ, hσ⟩ := exists_perm_decSort x
  exact hσ ▸ hφ hx σ

/-- A permutation-invariant function on `Ω` takes the same value at `incSort x` and `x`. -/
theorem IsPermInvariantOn.incSort_eq (hφ : IsPermInvariantOn φ Ω) {x : Fin n → ℝ} (hx : x ∈ Ω) :
    φ (incSort x) = φ x := by
  obtain ⟨σ, hσ⟩ := exists_perm_incSort x
  exact hσ ▸ hφ hx σ

/-- Negating a function preserves `IsPermInvariantOn`. -/
theorem IsPermInvariantOn.neg (hφ : IsPermInvariantOn φ Ω) : IsPermInvariantOn (-φ) Ω :=
  fun _ hx σ ↦ neg_inj.mpr (hφ hx σ)

private lemma perm_fin2_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
  rcases h0 with h0 | h0
  · left
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · exact h0
    · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0] at hne
      exact Fin.ext (by change (σ 1 : ℕ) = 1; omega)
  · right
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · simpa using h0
    · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0] at hne
      simpa using Fin.ext (show (σ 1 : ℕ) = (0 : Fin 2).val by change (σ 1 : ℕ) = 0; omega)

private lemma comp_swap_fin2 (x : Fin 2 → ℝ) : x ∘ Equiv.swap 0 1 = ![x 1, x 0] := by
  ext i; fin_cases i <;> rfl

/-- On `Fin 2 → ℝ`, a set `Ω` is permutation-invariant iff swapping the two coordinates preserves
membership in `Ω`. -/
theorem isPermInvariantSet_fin2_iff {Ω : Set (Fin 2 → ℝ)} :
    IsPermInvariantSet Ω ↔ ∀ x ∈ Ω, ![x 1, x 0] ∈ Ω := by
  refine ⟨fun h x hx ↦ comp_swap_fin2 x ▸ h hx (Equiv.swap 0 1), fun h x hx σ ↦ ?_⟩
  rcases perm_fin2_eq_one_or_swap σ with rfl | rfl
  · exact hx
  · exact comp_swap_fin2 x ▸ h x hx

/-- On `Fin 2 → ℝ`, a function `φ` is permutation-invariant on `Ω` iff `φ ![x 1, x 0] = φ x` for
all `x ∈ Ω`. -/
theorem isPermInvariantOn_fin2_iff {φ : (Fin 2 → ℝ) → ℝ} {Ω : Set (Fin 2 → ℝ)} :
    IsPermInvariantOn φ Ω ↔ ∀ x ∈ Ω, φ ![x 1, x 0] = φ x := by
  refine ⟨fun h x hx ↦ comp_swap_fin2 x ▸ h hx (Equiv.swap 0 1), fun h x hx σ ↦ ?_⟩
  rcases perm_fin2_eq_one_or_swap σ with rfl | rfl
  · rfl
  · exact comp_swap_fin2 x ▸ h x hx

/-- A convex permutation-invariant subset of `Fin n → ℝ` is downward-closed under `MajorizedBy`. -/
theorem MajorizedBy.mem_of_convex_of_isPermInvariantSet {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) (hconv : Convex ℝ Ω) (hperm : IsPermInvariantSet Ω) (hy : y ∈ Ω) :
    x ∈ Ω := by
  have hx_dec : decSort x ∈ Ω :=
    mem_of_prefixSum_le_of_sum_eq
      (fun u hu i j δ hδ hδ' ↦ hconv.robinHood_mem hu (hperm hu (Equiv.swap i j)) hδ hδ')
      (hperm.decSort_mem hy) (decSort_antitone x)
      (weaklySubmajorizedBy_def.mp hxy.weaklySubmajorizedBy) (by simp [hxy.sum_eq])
  obtain ⟨σ, hσ⟩ := exists_perm_decSort x
  have hx_eq : x = decSort x ∘ σ.symm := by ext i; simp [hσ]
  exact hx_eq ▸ hperm hx_dec σ.symm

end PermInvariance

/-! ### 2. Convexity of majorized lower sets and interior barycentric approximation -/

section MajorizationGeometry

variable {n : ℕ}

private lemma card_filter_lt_fin {m : ℕ} (hm : m ≤ n) :
    #(univ.filter fun i : Fin n ↦ i.val < m) = m := by
  have hbij : (univ.filter fun i : Fin n ↦ i.val < m) = univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, card_map, card_fin]

private lemma exists_finset_sum_eq_prefixSum_decSort {m : ℕ} (hm : m ≤ n) (w : Fin n → ℝ) :
    ∃ S : Finset (Fin n), S.card = m ∧ prefixSum m (decSort w) = ∑ i ∈ S, w i := by
  obtain ⟨σ, hσ⟩ := exists_perm_decSort w
  refine ⟨(univ.filter fun i : Fin n ↦ i.val < m).map σ.toEmbedding,
    by rw [card_map, card_filter_lt_fin hm], ?_⟩
  rw [prefixSum_def, sum_map]
  exact sum_congr rfl fun i _ ↦ by simp [hσ]

/-- For every `y : Fin n → ℝ`, the lower majorization set `{x | MajorizedBy x y}` is
permutation-invariant. -/
theorem isPermInvariantSet_setOf_majorizedBy_right (y : Fin n → ℝ) :
    IsPermInvariantSet {x : Fin n → ℝ | MajorizedBy x y} :=
  fun _ hx σ ↦ hx.comp_perm_left σ

/-- For every `y : Fin n → ℝ`, the lower majorization set `{x | MajorizedBy x y}` is convex. -/
theorem convex_setOf_majorizedBy_right (y : Fin n → ℝ) :
    Convex ℝ {x : Fin n → ℝ | MajorizedBy x y} := by
  intro u hu v hv a b ha hb hab
  change MajorizedBy (a • u + b • v) y
  rw [majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [← prefixSum_min k, ← prefixSum_min k (decSort y)]
    obtain ⟨S, hScard, hSsum⟩ := exists_finset_sum_eq_prefixSum_decSort (min_le_right k n)
      (a • u + b • v)
    have hSu : ∑ i ∈ S, u i ≤ prefixSum (min k n) (decSort u) := by
      simpa only [hScard] using sum_le_prefixSum_decSort u S
    have hSv : ∑ i ∈ S, v i ≤ prefixSum (min k n) (decSort v) := by
      simpa only [hScard] using sum_le_prefixSum_decSort v S
    rw [hSsum]
    calc
      ∑ i ∈ S, (a • u + b • v) i
          = a * (∑ i ∈ S, u i) + b * (∑ i ∈ S, v i) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      _ ≤ a * prefixSum (min k n) (decSort u) + b * prefixSum (min k n) (decSort v) :=
            add_le_add (mul_le_mul_of_nonneg_left hSu ha) (mul_le_mul_of_nonneg_left hSv hb)
      _ ≤ a * prefixSum (min k n) (decSort y) + b * prefixSum (min k n) (decSort y) :=
            add_le_add
              (mul_le_mul_of_nonneg_left
                (weaklySubmajorizedBy_def.mp hu.weaklySubmajorizedBy (min k n)) ha)
              (mul_le_mul_of_nonneg_left
                (weaklySubmajorizedBy_def.mp hv.weaklySubmajorizedBy (min k n)) hb)
      _ = prefixSum (min k n) (decSort y) := by rw [← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hu.sum_eq, hv.sum_eq, ← add_mul, hab, one_mul]

/-- An elementary Robin Hood transfer `robinHood x i j δ` with `0 ≤ δ ≤ x i - x j` is majorized by
`x` for every (not necessarily sorted) tuple `x : Fin n → ℝ`. -/
theorem majorizedBy_robinHood (x : Fin n → ℝ) (i j : Fin n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ ≤ x i - x j) : MajorizedBy (robinHood x i j δ) x :=
  (convex_setOf_majorizedBy_right x).robinHood_mem (MajorizedBy.refl x)
    ((MajorizedBy.refl x).comp_perm_left (Equiv.swap i j)) hδ hδ'

/-- Adding the same constant vector `fun _ ↦ c` to both sides preserves `MajorizedBy`. -/
theorem MajorizedBy.add_const {x y : Fin n → ℝ} (hxy : MajorizedBy x y) (c : ℝ) :
    MajorizedBy (fun i ↦ x i + c) (fun i ↦ y i + c) := by
  have hmono : Monotone (fun t : ℝ ↦ t + c) := fun _ _ h ↦ add_le_add_left h c
  have hinc (w : Fin n → ℝ) : incSort (fun i ↦ w i + c) = fun i ↦ incSort w i + c :=
    incSort_comp_monotone hmono w
  rw [majorizedBy_def, weaklySupermajorizedBy_def]
  refine ⟨fun k ↦ ?_, by simp [sum_add_distrib, hxy.sum_eq]⟩
  rw [hinc, hinc, show (fun i ↦ incSort y i + c) = incSort y + fun _ ↦ c from rfl,
    show (fun i ↦ incSort x i + c) = incSort x + fun _ ↦ c from rfl,
    prefixSum_add, prefixSum_add]
  exact add_le_add_left (weaklySupermajorizedBy_def.mp hxy.weaklySupermajorizedBy k) _

/-- For `0 < n`, the constant-coordinate average `fun _ ↦ (∑ r, z r) / n` is majorized by `z`. -/
theorem majorizedBy_const_average {z : Fin n → ℝ} (hn : 0 < n) :
    MajorizedBy (fun _ : Fin n ↦ (∑ r, z r) / (n : ℝ)) z := by
  set μ : ℝ := (∑ r, z r) / (n : ℝ)
  set zBar : Fin n → ℝ := fun _ ↦ μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_bar : ∑ i : Fin n, zBar i = ∑ r, z r := by
    simp only [zBar, μ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn_pos.ne'
  have hinc_bar : incSort zBar = zBar := incSort_eq_self_of_monotone antitone_const.dual_right
  rw [majorizedBy_def, weaklySupermajorizedBy_def]
  refine ⟨fun k ↦ ?_, hsum_bar⟩
  rw [← prefixSum_min k, ← prefixSum_min k (incSort zBar), hinc_bar]
  set m := min k n
  have hm_le : m ≤ n := min_le_right k n
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · simp [hm0]
  · rcases hm_le.eq_or_lt with hmn | hmlt
    · rw [hmn, prefixSum_of_le le_rfl, prefixSum_of_le le_rfl, sum_incSort, hsum_bar]
    · set idx : Fin n := ⟨m - 1, by omega⟩
      set A : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.val < m
      set B : Finset (Fin n) := univ.filter fun i : Fin n ↦ ¬ i.val < m
      have hAcard : A.card = m := card_filter_lt_fin hm_le
      have hAB : A.card + B.card = n := by
        simpa only [A, B, card_univ, Fintype.card_fin] using
          Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
            (fun i : Fin n ↦ i.val < m)
      have hBcard : B.card = n - m := by omega
      have hA_le : ∑ i ∈ A, incSort z i ≤ (m : ℝ) * incSort z idx := by
        simpa [hAcard, nsmul_eq_mul] using
          sum_le_card_nsmul A (incSort z) (incSort z idx) fun i hi ↦
            incSort_monotone z (Fin.le_def.mpr (by have := (mem_filter.mp hi).2; simp [idx]; omega))
      have hB_ge : ((n - m : ℕ) : ℝ) * incSort z idx ≤ ∑ i ∈ B, incSort z i := by
        simpa [hBcard, nsmul_eq_mul] using
          card_nsmul_le_sum B (incSort z) (incSort z idx) fun i hi ↦
            incSort_monotone z (Fin.le_def.mpr (by have := (mem_filter.mp hi).2; simp [idx]; omega))
      have hsplit : ∑ i ∈ A, incSort z i + ∑ i ∈ B, incSort z i = ∑ r, z r := by
        rw [sum_filter_add_sum_filter_not, sum_incSort]
      have hps_bar : prefixSum m zBar = (m : ℝ) * μ := by
        rw [prefixSum_def, sum_const, hAcard, nsmul_eq_mul]
      rw [prefixSum_def, hps_bar]
      have h1 := mul_le_mul_of_nonneg_left hA_le (Nat.cast_nonneg (n - m))
      have h2 := mul_le_mul_of_nonneg_left hB_ge (Nat.cast_nonneg m)
      have hmid : ((n - m : ℕ) : ℝ) * ((m : ℝ) * incSort z idx) =
          (m : ℝ) * (((n - m : ℕ) : ℝ) * incSort z idx) := by ring
      have hcast : ((n - m : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hm_le
      have hsum_nm : ((n - m : ℕ) : ℝ) * ∑ i ∈ A, incSort z i +
          (m : ℝ) * ∑ i ∈ A, incSort z i = (n : ℝ) * ∑ i ∈ A, incSort z i := by
        rw [← add_mul, hcast]
      have hsum_rhs : (m : ℝ) * ∑ i ∈ B, incSort z i + (m : ℝ) * ∑ i ∈ A, incSort z i =
          (m : ℝ) * ∑ r, z r := by rw [← mul_add, add_comm, hsplit]
      have hmul_le : (n : ℝ) * ∑ i ∈ A, incSort z i ≤ (m : ℝ) * ∑ r, z r := by
        linarith [h1, h2, hmid, hsum_nm, hsum_rhs]
      change ∑ i ∈ A, incSort z i ≤ (m : ℝ) * ((∑ r, z r) / (n : ℝ))
      rw [← mul_div_assoc, le_div_iff₀ hn_pos]
      linarith [hmul_le]

end MajorizationGeometry

/-! ### 3. Schur convexity, Schur concavity, closure laws, and Karamata sums -/

section SchurBasic

variable {n : ℕ} {Ω Ω₁ Ω₂ : Set (Fin n → ℝ)} {φ ψ : (Fin n → ℝ) → ℝ}

/-- A function `φ : (Fin n → ℝ) → ℝ` is *Schur-convex on `Ω`* if `φ x ≤ φ y` whenever `x, y ∈ Ω`
and `x` is majorized by `y` (`MajorizedBy x y`). -/
def SchurConvexOn (Ω : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → MajorizedBy x y → φ x ≤ φ y

theorem schurConvexOn_def :
    SchurConvexOn Ω φ ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → MajorizedBy x y → φ x ≤ φ y := Iff.rfl

@[grind =]
theorem schurConvexOn_iff :
    SchurConvexOn Ω φ ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → MajorizedBy x y → φ x ≤ φ y := Iff.rfl

/-- Applying `SchurConvexOn` to `x, y ∈ Ω` with `MajorizedBy x y`. -/
theorem SchurConvexOn.le (hφ : SchurConvexOn Ω φ) {x y : Fin n → ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hxy : MajorizedBy x y) : φ x ≤ φ y :=
  hφ hx hy hxy

/-- A function `φ : (Fin n → ℝ) → ℝ` is *Schur-concave on `Ω`* if `φ y ≤ φ x` whenever `x, y ∈ Ω`
and `x` is majorized by `y` (`MajorizedBy x y`). -/
def SchurConcaveOn (Ω : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → MajorizedBy x y → φ y ≤ φ x

theorem schurConcaveOn_def :
    SchurConcaveOn Ω φ ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → MajorizedBy x y → φ y ≤ φ x := Iff.rfl

@[grind =]
theorem schurConcaveOn_iff :
    SchurConcaveOn Ω φ ↔ ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω → MajorizedBy x y → φ y ≤ φ x := Iff.rfl

/-- Applying `SchurConcaveOn` to `x, y ∈ Ω` with `MajorizedBy x y`. -/
theorem SchurConcaveOn.le (hφ : SchurConcaveOn Ω φ) {x y : Fin n → ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hxy : MajorizedBy x y) : φ y ≤ φ x :=
  hφ hx hy hxy

/-- Duality between `SchurConcaveOn` and `SchurConvexOn` under negation. -/
theorem schurConcaveOn_iff_neg_schurConvexOn :
    SchurConcaveOn Ω φ ↔ SchurConvexOn Ω (-φ) := by
  simp only [schurConcaveOn_iff, schurConvexOn_iff, Pi.neg_apply, neg_le_neg_iff]

/-- Duality between `SchurConvexOn` and `SchurConcaveOn` under negation. -/
theorem schurConvexOn_iff_neg_schurConcaveOn :
    SchurConvexOn Ω φ ↔ SchurConcaveOn Ω (-φ) := by
  rw [schurConcaveOn_iff_neg_schurConvexOn, neg_neg]

/-- The negation of a Schur-convex function on `Ω` is Schur-concave on `Ω`. -/
theorem SchurConvexOn.neg (hφ : SchurConvexOn Ω φ) : SchurConcaveOn Ω (-φ) :=
  schurConvexOn_iff_neg_schurConcaveOn.mp hφ

/-- The negation of a Schur-concave function on `Ω` is Schur-convex on `Ω`. -/
theorem SchurConcaveOn.neg (hφ : SchurConcaveOn Ω φ) : SchurConvexOn Ω (-φ) :=
  schurConcaveOn_iff_neg_schurConvexOn.mp hφ

/-- Restriction of `SchurConvexOn` to a subset. -/
theorem SchurConvexOn.mono (hφ : SchurConvexOn Ω₂ φ) (hsub : Ω₁ ⊆ Ω₂) : SchurConvexOn Ω₁ φ :=
  fun _ hx _ hy hxy ↦ hφ (hsub hx) (hsub hy) hxy

/-- Restriction of `SchurConcaveOn` to a subset. -/
theorem SchurConcaveOn.mono (hφ : SchurConcaveOn Ω₂ φ) (hsub : Ω₁ ⊆ Ω₂) : SchurConcaveOn Ω₁ φ :=
  fun _ hx _ hy hxy ↦ hφ (hsub hx) (hsub hy) hxy

/-- Every function that is Schur-convex on a permutation-invariant set `Ω` is permutation-invariant
on `Ω`. -/
theorem SchurConvexOn.isPermInvariantOn (hφ : SchurConvexOn Ω φ) (hΩ : IsPermInvariantSet Ω) :
    IsPermInvariantOn φ Ω := fun x hx σ ↦
  le_antisymm
    (hφ (hΩ hx σ) hx ((MajorizedBy.refl x).comp_perm_left σ))
    (hφ hx (hΩ hx σ) ((MajorizedBy.refl x).comp_perm_right σ))

/-- Every function that is Schur-concave on a permutation-invariant set `Ω` is permutation-invariant
on `Ω`. -/
theorem SchurConcaveOn.isPermInvariantOn (hφ : SchurConcaveOn Ω φ) (hΩ : IsPermInvariantSet Ω) :
    IsPermInvariantOn φ Ω :=
  fun _ hx σ ↦ neg_inj.mp (hφ.neg.isPermInvariantOn hΩ hx σ)

/-- Every constant function is Schur-convex on `Ω`. -/
theorem schurConvexOn_const (c : ℝ) : SchurConvexOn Ω (fun _ ↦ c) :=
  fun _ _ _ _ _ ↦ le_rfl

/-- Every constant function is Schur-concave on `Ω`. -/
theorem schurConcaveOn_const (c : ℝ) : SchurConcaveOn Ω (fun _ ↦ c) :=
  fun _ _ _ _ _ ↦ le_rfl

/-- The sum of two Schur-convex functions on `Ω` is Schur-convex on `Ω`. -/
theorem SchurConvexOn.add (hφ : SchurConvexOn Ω φ) (hψ : SchurConvexOn Ω ψ) :
    SchurConvexOn Ω (φ + ψ) :=
  fun _ hx _ hy hxy ↦ add_le_add (hφ hx hy hxy) (hψ hx hy hxy)

/-- The sum of two Schur-concave functions on `Ω` is Schur-concave on `Ω`. -/
theorem SchurConcaveOn.add (hφ : SchurConcaveOn Ω φ) (hψ : SchurConcaveOn Ω ψ) :
    SchurConcaveOn Ω (φ + ψ) :=
  fun _ hx _ hy hxy ↦ add_le_add (hφ hx hy hxy) (hψ hx hy hxy)

/-- Nonnegative scalar multiples of Schur-convex functions on `Ω` are Schur-convex on `Ω`. -/
theorem SchurConvexOn.smul (hφ : SchurConvexOn Ω φ) {c : ℝ} (hc : 0 ≤ c) :
    SchurConvexOn Ω (c • φ) :=
  fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hφ hx hy hxy) hc

/-- Nonnegative scalar multiples of Schur-concave functions on `Ω` are Schur-concave on `Ω`. -/
theorem SchurConcaveOn.smul (hφ : SchurConcaveOn Ω φ) {c : ℝ} (hc : 0 ≤ c) :
    SchurConcaveOn Ω (c • φ) :=
  fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hφ hx hy hxy) hc

/-- Post-composing a Schur-convex function with a monotone real function preserves Schur convexity.
-/
theorem SchurConvexOn.comp_monotone (hφ : SchurConvexOn Ω φ) {g : ℝ → ℝ} (hg : Monotone g) :
    SchurConvexOn Ω (g ∘ φ) :=
  fun _ hx _ hy hxy ↦ hg (hφ hx hy hxy)

/-- Post-composing a Schur-concave function with a monotone real function preserves Schur concavity.
-/
theorem SchurConcaveOn.comp_monotone (hφ : SchurConcaveOn Ω φ) {g : ℝ → ℝ} (hg : Monotone g) :
    SchurConcaveOn Ω (g ∘ φ) :=
  fun _ hx _ hy hxy ↦ hg (hφ hx hy hxy)

/-- Post-composing a Schur-convex function with an antitone real function yields a Schur-concave
function. -/
theorem SchurConvexOn.comp_antitone (hφ : SchurConvexOn Ω φ) {g : ℝ → ℝ} (hg : Antitone g) :
    SchurConcaveOn Ω (g ∘ φ) :=
  fun _ hx _ hy hxy ↦ hg (hφ hx hy hxy)

/-- Post-composing a Schur-concave function with an antitone real function yields a Schur-convex
function. -/
theorem SchurConcaveOn.comp_antitone (hφ : SchurConcaveOn Ω φ) {g : ℝ → ℝ} (hg : Antitone g) :
    SchurConvexOn Ω (g ∘ φ) :=
  fun _ hx _ hy hxy ↦ hg (hφ hx hy hxy)

/-- **Karamata's separable Schur-convexity criterion:** if `g` is convex on `I ⊆ ℝ` containing all
coordinates of every tuple in `Ω`, then `x ↦ ∑ i, g (x i)` is Schur-convex on `Ω`. -/
theorem schurConvexOn_sum_comp_of_convexOn {I : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ I g)
    (hΩ : ∀ x ∈ Ω, ∀ i, x i ∈ I) :
    SchurConvexOn Ω (fun x ↦ ∑ i, g (x i)) :=
  fun _ _ _ hy hxy ↦ hxy.sum_comp_le_of_convexOn hg (hΩ _ hy)

/-- **Karamata's separable Schur-concavity criterion:** if `g` is concave on `I ⊆ ℝ` containing all
coordinates of every tuple in `Ω`, then `x ↦ ∑ i, g (x i)` is Schur-concave on `Ω`. -/
theorem schurConcaveOn_sum_comp_of_concaveOn {I : Set ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ I g)
    (hΩ : ∀ x ∈ Ω, ∀ i, x i ∈ I) :
    SchurConcaveOn Ω (fun x ↦ ∑ i, g (x i)) :=
  fun _ _ _ hy hxy ↦ hxy.sum_comp_ge_of_concaveOn hg (hΩ _ hy)

/-- Every permutation-invariant convex function on a permutation-invariant convex domain `Ω` is
Schur-convex on `Ω`. -/
theorem schurConvexOn_of_convexOn_of_isPermInvariantOn (hconv : ConvexOn ℝ Ω φ)
    (hΩperm : IsPermInvariantSet Ω) (hφperm : IsPermInvariantOn φ Ω) :
    SchurConvexOn Ω φ := by
  intro x hx y hy hxy
  set K : Set (Fin n → ℝ) := {w | w ∈ Ω ∧ φ w ≤ φ y}
  have hyK : decSort y ∈ K := ⟨hΩperm.decSort_mem hy, (hφperm.decSort_eq hy).le⟩
  have hKstep : ∀ u ∈ K, ∀ (i j : Fin n) (δ : ℝ),
      0 ≤ δ → δ ≤ u i - u j → robinHood u i j δ ∈ K := by
    intro u hu i j δ hδ hδ'
    refine ⟨hconv.1.robinHood_mem hu.1 (hΩperm hu.1 (Equiv.swap i j)) hδ hδ', ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · simpa using hu.2
    rcases (sub_nonneg.mp (hδ.trans hδ')).eq_or_lt with heq | hlt
    · have hδ0 : δ = 0 := le_antisymm (by linarith) hδ
      have hrh0 : robinHood u i j 0 = u := by
        ext k
        rcases eq_or_ne k i with rfl | hki
        · simp [robinHood_apply_left u hij]
        rcases eq_or_ne k j with rfl | hkj
        · simp [robinHood_apply_right u hij]
        · simp [robinHood_apply_of_ne u hki hkj]
      simpa [hδ0, hrh0] using hu.2
    · have hpos : 0 < u i - u j := sub_pos.mpr hlt
      set a : ℝ := 1 - δ / (u i - u j)
      set b : ℝ := δ / (u i - u j)
      have ha : 0 ≤ a := sub_nonneg.mpr (div_le_one_of_le₀ hδ' hpos.le)
      have hb : 0 ≤ b := div_nonneg hδ hpos.le
      have hab : a + b = 1 := sub_add_cancel 1 _
      have hcomb : robinHood u i j δ = a • u + b • (u ∘ Equiv.swap i j) := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, comp_apply, a, b]
        rcases eq_or_ne k i with rfl | hki
        · rw [robinHood_apply_left u hij, Equiv.swap_apply_left]; field_simp; ring
        rcases eq_or_ne k j with rfl | hkj
        · rw [robinHood_apply_right u hij, Equiv.swap_apply_right]; field_simp; ring
        · rw [robinHood_apply_of_ne u hki hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]; ring
      rw [hcomb]
      calc
        φ (a • u + b • (u ∘ Equiv.swap i j))
            ≤ a * φ u + b * φ (u ∘ Equiv.swap i j) :=
              hconv.2 hu.1 (hΩperm hu.1 (Equiv.swap i j)) ha hb hab
        _ = φ u := by rw [hφperm hu.1 (Equiv.swap i j), ← add_mul, hab, one_mul]
        _ ≤ φ y := hu.2
  have hxK : decSort x ∈ K :=
    mem_of_prefixSum_le_of_sum_eq hKstep hyK (decSort_antitone x)
      (weaklySubmajorizedBy_def.mp hxy.weaklySubmajorizedBy) (by simp [hxy.sum_eq])
  exact (hφperm.decSort_eq hx).symm.trans_le hxK.2

/-- Every permutation-invariant concave function on a permutation-invariant convex domain `Ω` is
Schur-concave on `Ω`. -/
theorem schurConcaveOn_of_concaveOn_of_isPermInvariantOn (hconc : ConcaveOn ℝ Ω φ)
    (hΩperm : IsPermInvariantSet Ω) (hφperm : IsPermInvariantOn φ Ω) :
    SchurConcaveOn Ω φ :=
  schurConcaveOn_iff_neg_schurConvexOn.mpr
    (schurConvexOn_of_convexOn_of_isPermInvariantOn hconc.neg hΩperm hφperm.neg)

end SchurBasic

/-! ### 4. The Marshall–Olkin Schur–Ostrowski differential criterion -/

section SchurOstrowski

variable {n : ℕ}

private lemma update_eq_add_smul_single (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    Function.update x i t = x + (t - x i) • Pi.single i (1 : ℝ) := by
  ext k
  rcases eq_or_ne k i with rfl | hki <;> simp [*]

/-- If `φ : (Fin n → ℝ) → ℝ` is Fréchet differentiable at `x`, then updating the `i`-th coordinate
has one-dimensional derivative `fderiv ℝ φ x (Pi.single i 1)` at `x i`. -/
theorem hasDerivAt_comp_update {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    HasDerivAt (fun t ↦ φ (Function.update x i t)) (fderiv ℝ φ x (Pi.single i 1)) (x i) := by
  have hline : HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + (t - x i) • Pi.single i (1 : ℝ))
        (Pi.single i (1 : ℝ)) (x i) := by
      simpa [one_smul] using
        (((hasDerivAt_id (x i)).sub_const (x i)).smul_const (Pi.single i (1 : ℝ))).const_add x
    simpa only [← update_eq_add_smul_single] using h1
  have hφ' : HasFDerivAt φ (fderiv ℝ φ x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hφ.hasFDerivAt
  exact hφ'.comp_hasDerivAt (x i) hline

/-- Evaluation of the `i`-th partial derivative `deriv (fun t ↦ φ (Function.update x i t)) (x i)`
via `fderiv` when `φ` is Fréchet differentiable at `x`. -/
theorem deriv_comp_update {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (i : Fin n) :
    deriv (fun t ↦ φ (Function.update x i t)) (x i) = fderiv ℝ φ x (Pi.single i 1) :=
  (hasDerivAt_comp_update hφ i).deriv

private lemma robinHood_eq_add_smul (u : Fin n → ℝ) (i j : Fin n) (δ : ℝ) :
    robinHood u i j δ = u + δ • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) := by
  ext k
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rcases eq_or_ne k i with rfl | hki
    · rw [robinHood_apply_left u hij]
      simp [hij.symm, sub_eq_add_neg]
    · rcases eq_or_ne k j with rfl | hkj
      · rw [robinHood_apply_right u hij]
        simp [hij]
      · rw [robinHood_apply_of_ne u hki hkj]
        simp [hki, hkj]

private lemma hasDerivAt_comp_robinHood {φ : (Fin n → ℝ) → ℝ} {u : Fin n → ℝ} {i j : Fin n}
    {t : ℝ} (hφ : DifferentiableAt ℝ φ (robinHood u i j t)) :
    HasDerivAt (fun s ↦ φ (robinHood u i j s))
      (fderiv ℝ φ (robinHood u i j t) (Pi.single j 1) -
        fderiv ℝ φ (robinHood u i j t) (Pi.single i 1)) t := by
  set v : Fin n → ℝ := Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)
  have hline : HasDerivAt (fun s : ℝ ↦ robinHood u i j s) v t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ u + s • v) v t := by
      simpa [one_smul] using ((hasDerivAt_id t).smul_const v).const_add u
    simpa only [v, ← robinHood_eq_add_smul] using h1
  simpa only [Function.comp_def, v, map_sub] using hφ.hasFDerivAt.comp_hasDerivAt t hline

private lemma robinHood_mirror_swap (u : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (δ : ℝ) :
    robinHood u i j δ = robinHood u i j (u i - u j - δ) ∘ Equiv.swap i j := by
  ext k
  rcases eq_or_ne k i with rfl | hki
  · simp only [comp_apply, Equiv.swap_apply_left, robinHood_apply_left u hij,
      robinHood_apply_right u hij]; ring
  · rcases eq_or_ne k j with rfl | hkj
    · simp only [comp_apply, Equiv.swap_apply_right, robinHood_apply_right u hij,
        robinHood_apply_left u hij]; ring
    · simp [comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj, robinHood_apply_of_ne u hki hkj]

private lemma nonpos_of_hasDerivAt_zero_of_eventually_le {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt f d 0) (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0) : d ≤ 0 := by
  have hslope : Tendsto (slope f 0) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope f 0 t ≤ 0 := by
    filter_upwards [hle, self_mem_nhdsWithin] with t hft (ht : 0 < t)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hft) (by linarith)
  exact le_of_tendsto hslope hev

private lemma schurOstrowski_robinHood_step_le {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : IsPermInvariantSet Ω) {φ : (Fin n → ℝ) → ℝ}
    (hdiff : DifferentiableOn ℝ φ (interior Ω)) (hφperm : IsPermInvariantOn φ Ω)
    (hcond : ∀ x ∈ interior Ω, ∀ i j : Fin n, i ≠ j →
      0 ≤ (x i - x j) * (fderiv ℝ φ x (Pi.single i 1) - fderiv ℝ φ x (Pi.single j 1)))
    {u : Fin n → ℝ} (hu : u ∈ interior Ω) {i j : Fin n} (hij : i ≠ j) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ u i - u j) :
    φ (robinHood u i j δ) ≤ φ u := by
  set δ' : ℝ := min δ (u i - u j - δ)
  have hδ'0 : 0 ≤ δ' := le_min hδ0 (sub_nonneg.mpr hδ1)
  have hδ'half : 2 * δ' ≤ u i - u j := by
    linarith [min_le_left δ (u i - u j - δ), min_le_right δ (u i - u j - δ)]
  have hδ'le : δ' ≤ u i - u j := by linarith
  have hmem_rh : ∀ t, 0 ≤ t → t ≤ u i - u j → robinHood u i j t ∈ interior Ω := fun t ht0 ht1 ↦
    hconv.interior.robinHood_mem hu (hperm.interior hu (Equiv.swap i j)) ht0 ht1
  have hφ_eq : φ (robinHood u i j δ) = φ (robinHood u i j δ') := by
    rcases min_cases δ (u i - u j - δ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [show δ' = δ from hmin]
    · rw [show δ' = u i - u j - δ from hmin, robinHood_mirror_swap u hij δ]
      exact hφperm (interior_subset (hmem_rh (u i - u j - δ) (sub_nonneg.mpr hδ1) (by linarith)))
        (Equiv.swap i j)
  rw [hφ_eq]
  rcases hδ'0.eq_or_lt with h0 | hpos
  · have hrh0 : robinHood u i j 0 = u := by simp [robinHood_eq_add_smul]
    rw [← h0, hrh0]
  · set γ : ℝ → Fin n → ℝ := fun t ↦ robinHood u i j t
    have hγ_cont : Continuous γ := by
      simp only [γ, robinHood_eq_add_smul]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hcomp_cont : ContinuousOn (φ ∘ γ) (Set.Icc 0 δ') :=
      hdiff.continuousOn.comp hγ_cont.continuousOn fun t ht ↦ hmem_rh t ht.1 (ht.2.trans hδ'le)
    have hcomp_deriv : ∀ t ∈ interior (Set.Icc 0 δ'),
        HasDerivAt (φ ∘ γ)
          (fderiv ℝ φ (γ t) (Pi.single j 1) - fderiv ℝ φ (γ t) (Pi.single i 1)) t := by
      rw [interior_Icc]
      intro t ht
      have hmem : γ t ∈ interior Ω := hmem_rh t ht.1.le (ht.2.le.trans hδ'le)
      exact hasDerivAt_comp_robinHood
        ((hdiff _ hmem).differentiableAt (isOpen_interior.mem_nhds hmem))
    have hcomp_diff : DifferentiableOn ℝ (φ ∘ γ) (interior (Set.Icc 0 δ')) :=
      fun t ht ↦ (hcomp_deriv t ht).differentiableAt.differentiableWithinAt
    have hcomp_nonpos : ∀ t ∈ interior (Set.Icc 0 δ'), deriv (φ ∘ γ) t ≤ 0 := by
      intro t ht
      rw [(hcomp_deriv t ht).deriv]
      rw [interior_Icc] at ht
      have ht_lt : t < δ' := ht.2
      have hmem : γ t ∈ interior Ω := hmem_rh t ht.1.le (ht_lt.le.trans hδ'le)
      have hgap_pos : 0 < γ t i - γ t j := by
        simp only [γ, robinHood_apply_left u hij, robinHood_apply_right u hij]
        linarith
      have hc := hcond (γ t) hmem i j hij
      have hge : 0 ≤ fderiv ℝ φ (γ t) (Pi.single i 1) - fderiv ℝ φ (γ t) (Pi.single j 1) :=
        nonneg_of_mul_nonneg_right hc hgap_pos
      linarith
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 δ') hcomp_cont hcomp_diff hcomp_nonpos
    have hle := hanti (Set.left_mem_Icc.mpr hpos.le) (Set.right_mem_Icc.mpr hpos.le) hpos.le
    have hrh0 : γ 0 = u := by simp [γ, robinHood_eq_add_smul]
    simpa only [Function.comp_apply, hrh0] using hle

/-- **Marshall–Olkin Schur–Ostrowski theorem (`fderiv` form):** on a convex, permutation-invariant
domain `Ω ⊆ Fin n → ℝ` with nonempty interior, a function `φ` that is continuous on `Ω` and Fréchet
differentiable on `interior Ω` is Schur-convex on `Ω` iff `φ` is permutation-invariant on `Ω` and
`(x i - x j) * (fderiv ℝ φ x (Pi.single i 1) - fderiv ℝ φ x (Pi.single j 1)) ≥ 0` on `interior Ω`.
-/
theorem schurConvexOn_iff_fderiv {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : IsPermInvariantSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    SchurConvexOn Ω φ ↔
      IsPermInvariantOn φ Ω ∧
        ∀ x ∈ interior Ω, ∀ i j : Fin n, i ≠ j →
          0 ≤ (x i - x j) * (fderiv ℝ φ x (Pi.single i 1) - fderiv ℝ φ x (Pi.single j 1)) := by
  constructor
  · intro hφ
    refine ⟨hφ.isPermInvariantOn hperm, fun x hx i j hij ↦ ?_⟩
    have hdiff_x : DifferentiableAt ℝ φ x :=
      (hdiff x hx).differentiableAt (isOpen_interior.mem_nhds hx)
    have hbranch : ∀ a b : Fin n, a ≠ b → x b < x a →
        0 ≤ (x a - x b) * (fderiv ℝ φ x (Pi.single a 1) - fderiv ℝ φ x (Pi.single b 1)) := by
      intro a b _ hlt
      set γ : ℝ → Fin n → ℝ := fun t ↦ robinHood x a b t
      have hγ_cont : Continuous γ := by
        simp only [γ, robinHood_eq_add_smul]
        exact continuous_const.add (continuous_id.smul continuous_const)
      have hrh0 : robinHood x a b 0 = x := by simp [robinHood_eq_add_smul]
      have hdiff0 : DifferentiableAt ℝ φ (robinHood x a b 0) := hrh0.symm ▸ hdiff_x
      have hderiv0 : HasDerivAt (φ ∘ γ)
          (fderiv ℝ φ x (Pi.single b 1) - fderiv ℝ φ x (Pi.single a 1)) 0 := by
        have hd := hasDerivAt_comp_robinHood hdiff0
        rwa [hrh0] at hd
      have hnhds_int : {t : ℝ | γ t ∈ interior Ω} ∈ 𝓝 (0 : ℝ) :=
        hγ_cont.continuousAt.preimage_mem_nhds
          (by simpa [γ, hrh0] using isOpen_interior.mem_nhds hx)
      have hnhds_lt : Set.Iio (x a - x b) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (sub_pos.mpr hlt)
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (φ ∘ γ) t ≤ (φ ∘ γ) 0 := by
        filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem hnhds_int hnhds_lt),
          self_mem_nhdsWithin] with t ⟨ht_int, ht_lt⟩ (ht_pos : 0 < t)
        simp only [Function.comp_apply, γ, hrh0]
        exact hφ (interior_subset ht_int) (interior_subset hx)
          (majorizedBy_robinHood x a b ht_pos.le (le_of_lt ht_lt))
      have hle0 := nonpos_of_hasDerivAt_zero_of_eventually_le hderiv0 hev
      exact mul_nonneg (sub_nonneg.mpr hlt.le) (by linarith)
    rcases lt_trichotomy (x j) (x i) with hlt | heq | hgt
    · exact hbranch i j hij hlt
    · simp [heq]
    · linarith [hbranch j i hij.symm hgt]
  · rintro ⟨hφperm, hcond⟩
    have hint_schur : SchurConvexOn (interior Ω) φ := by
      intro x hx y hy hxy
      set K : Set (Fin n → ℝ) := {w | w ∈ interior Ω ∧ φ w ≤ φ y}
      have hyK : decSort y ∈ K :=
        ⟨hperm.interior.decSort_mem hy, (hφperm.decSort_eq (interior_subset hy)).le⟩
      have hKstep : ∀ u ∈ K, ∀ (i j : Fin n) (δ : ℝ),
          0 ≤ δ → δ ≤ u i - u j → robinHood u i j δ ∈ K := by
        intro u hu i j δ hδ0 hδ1
        refine ⟨hconv.interior.robinHood_mem hu.1 (hperm.interior hu.1 (Equiv.swap i j)) hδ0 hδ1,
          ?_⟩
        rcases eq_or_ne i j with rfl | hij
        · simpa using hu.2
        · exact (schurOstrowski_robinHood_step_le hconv hperm hdiff hφperm hcond
            hu.1 hij hδ0 hδ1).trans hu.2
      have hxK : decSort x ∈ K :=
        mem_of_prefixSum_le_of_sum_eq hKstep hyK (decSort_antitone x)
          (weaklySubmajorizedBy_def.mp hxy.weaklySubmajorizedBy) (by simp [hxy.sum_eq])
      exact (hφperm.decSort_eq (interior_subset hx)).symm.trans_le hxK.2
    intro x hx y hy hxy
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rw [Subsingleton.elim x y]
    · obtain ⟨z₀, hz₀⟩ := hne
      set μ : ℝ := (∑ r, z₀ r) / (n : ℝ)
      set zBar : Fin n → ℝ := fun _ ↦ μ
      have hzBar_int : zBar ∈ interior Ω :=
        MajorizedBy.mem_of_convex_of_isPermInvariantSet (majorizedBy_const_average hnpos)
          hconv.interior hperm.interior hz₀
      set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
      have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
      have hε_lt1 : ∀ k, ε k < 1 := fun k ↦
        (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hε_tendsto : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simp only [ε, one_div]
        exact tendsto_inv_atTop_zero.comp h1
      set xSeq : ℕ → Fin n → ℝ := fun k ↦ (1 - ε k) • x + ε k • zBar
      set ySeq : ℕ → Fin n → ℝ := fun k ↦ (1 - ε k) • y + ε k • zBar
      have hx_int : ∀ k, xSeq k ∈ interior Ω := fun k ↦
        hconv.combo_self_interior_mem_interior hx hzBar_int
          (sub_nonneg.mpr (hε_lt1 k).le) (hε_pos k) (sub_add_cancel 1 _)
      have hy_int : ∀ k, ySeq k ∈ interior Ω := fun k ↦
        hconv.combo_self_interior_mem_interior hy hzBar_int
          (sub_nonneg.mpr (hε_lt1 k).le) (hε_pos k) (sub_add_cancel 1 _)
      have hmaj_seq : ∀ k, MajorizedBy (xSeq k) (ySeq k) := fun k ↦
        MajorizedBy.add_const (hxy.smul (1 - ε k)) (ε k * μ)
      have hφ_le_seq : ∀ k, φ (xSeq k) ≤ φ (ySeq k) := fun k ↦
        hint_schur (hx_int k) (hy_int k) (hmaj_seq k)
      have htendsto_pt (w : Fin n → ℝ) :
          Tendsto (fun k ↦ (1 - ε k) • w + ε k • zBar) atTop (𝓝 w) := by
        have h1 : Tendsto (fun k ↦ (1 - ε k) • w) atTop (𝓝 ((1 - (0 : ℝ)) • w)) :=
          (tendsto_const_nhds.sub hε_tendsto).smul tendsto_const_nhds
        have h2 : Tendsto (fun k ↦ ε k • zBar) atTop (𝓝 ((0 : ℝ) • zBar)) :=
          hε_tendsto.smul tendsto_const_nhds
        simpa using h1.add h2
      have hφx : Tendsto (fun k ↦ φ (xSeq k)) atTop (𝓝 (φ x)) :=
        (hcont x hx).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨htendsto_pt x,
            Eventually.of_forall fun k ↦ interior_subset (hx_int k)⟩)
      have hφy : Tendsto (fun k ↦ φ (ySeq k)) atTop (𝓝 (φ y)) :=
        (hcont y hy).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨htendsto_pt y,
            Eventually.of_forall fun k ↦ interior_subset (hy_int k)⟩)
      exact le_of_tendsto_of_tendsto hφx hφy (Eventually.of_forall hφ_le_seq)

/-- **Marshall–Olkin Schur–Ostrowski theorem (`fderiv` form for Schur concavity):** dual criterion
with `(x i - x j) * (fderiv ℝ φ x (Pi.single i 1) - fderiv ℝ φ x (Pi.single j 1)) ≤ 0`. -/
theorem schurConcaveOn_iff_fderiv {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : IsPermInvariantSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    SchurConcaveOn Ω φ ↔
      IsPermInvariantOn φ Ω ∧
        ∀ x ∈ interior Ω, ∀ i j : Fin n, i ≠ j →
          (x i - x j) * (fderiv ℝ φ x (Pi.single i 1) - fderiv ℝ φ x (Pi.single j 1)) ≤ 0 := by
  rw [schurConcaveOn_iff_neg_schurConvexOn,
    schurConvexOn_iff_fderiv hconv hperm hne hcont.neg hdiff.neg]
  refine and_congr ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
    (forall₂_congr fun x _ ↦ forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_)
  rw [fderiv_neg, neg_apply, neg_apply]
  constructor <;> intro h <;> linarith

/-- **Marshall–Olkin Schur–Ostrowski theorem:** on a convex, permutation-invariant domain
`Ω ⊆ Fin n → ℝ` with nonempty interior, a function `φ` that is continuous on `Ω` and Fréchet
differentiable on `interior Ω` is Schur-convex on `Ω` iff `φ` is permutation-invariant on `Ω` and
`(x i - x j) * (∂_i φ x - ∂_j φ x) ≥ 0` on `interior Ω`. -/
theorem schurConvexOn_iff_deriv_update {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : IsPermInvariantSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    SchurConvexOn Ω φ ↔
      IsPermInvariantOn φ Ω ∧
        ∀ x ∈ interior Ω, ∀ i j : Fin n, i ≠ j →
          0 ≤ (x i - x j) *
            (deriv (fun t ↦ φ (Function.update x i t)) (x i) -
              deriv (fun t ↦ φ (Function.update x j t)) (x j)) := by
  rw [schurConvexOn_iff_fderiv hconv hperm hne hcont hdiff]
  refine and_congr Iff.rfl
    (forall₂_congr fun x hx ↦ forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_)
  have hdx : DifferentiableAt ℝ φ x := (hdiff x hx).differentiableAt (isOpen_interior.mem_nhds hx)
  rw [deriv_comp_update hdx i, deriv_comp_update hdx j]

/-- **Marshall–Olkin Schur–Ostrowski theorem for Schur concavity:** on a convex,
permutation-invariant domain `Ω ⊆ Fin n → ℝ` with nonempty interior, a function `φ` that is
continuous on `Ω` and Fréchet differentiable on `interior Ω` is Schur-concave on `Ω` iff `φ` is
permutation-invariant on `Ω` and `(x i - x j) * (∂_i φ x - ∂_j φ x) ≤ 0` on `interior Ω`. -/
theorem schurConcaveOn_iff_deriv_update {Ω : Set (Fin n → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : IsPermInvariantSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    SchurConcaveOn Ω φ ↔
      IsPermInvariantOn φ Ω ∧
        ∀ x ∈ interior Ω, ∀ i j : Fin n, i ≠ j →
          (x i - x j) *
            (deriv (fun t ↦ φ (Function.update x i t)) (x i) -
              deriv (fun t ↦ φ (Function.update x j t)) (x j)) ≤ 0 := by
  rw [schurConcaveOn_iff_fderiv hconv hperm hne hcont hdiff]
  refine and_congr Iff.rfl
    (forall₂_congr fun x hx ↦ forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_)
  have hdx : DifferentiableAt ℝ φ x := (hdiff x hx).differentiableAt (isOpen_interior.mem_nhds hx)
  rw [deriv_comp_update hdx i, deriv_comp_update hdx j]

private lemma update_fin2_zero (x : Fin 2 → ℝ) (t : ℝ) : Function.update x 0 t = ![t, x 1] := by
  ext k; fin_cases k <;> rfl

private lemma update_fin2_one (x : Fin 2 → ℝ) (t : ℝ) : Function.update x 1 t = ![x 0, t] := by
  ext k; fin_cases k <;> rfl

/-- **Planar Schur–Ostrowski criterion (`Fin 2`):** on a convex, permutation-invariant domain
`Ω ⊆ Fin 2 → ℝ` with nonempty interior, Schur convexity reduces to permutation invariance on `Ω`
and `0 ≤ (x 1 - x 0) * (∂_1 φ x - ∂_0 φ x)` at off-diagonal interior points `x 0 ≠ x 1`. -/
theorem schurConvexOn_fin2_iff_deriv_update {Ω : Set (Fin 2 → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : IsPermInvariantSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin 2 → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    SchurConvexOn Ω φ ↔
      IsPermInvariantOn φ Ω ∧
        ∀ x ∈ interior Ω, x 0 ≠ x 1 →
          0 ≤ (x 1 - x 0) *
            (deriv (fun t ↦ φ ![x 0, t]) (x 1) - deriv (fun t ↦ φ ![t, x 1]) (x 0)) := by
  rw [schurConvexOn_iff_deriv_update hconv hperm hne hcont hdiff]
  refine and_congr Iff.rfl (forall₂_congr fun x _ ↦ ?_)
  constructor
  · intro h _
    simpa only [update_fin2_zero, update_fin2_one] using h 1 0 (by decide)
  · intro h i j hij
    rcases eq_or_ne (x 0) (x 1) with heq | hne_coord
    · fin_cases i <;> fin_cases j <;> simp_all
    · have h10 := h hne_coord
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.zero_eta, Fin.mk_one, update_fin2_zero, update_fin2_one]
        linarith
      · simpa only [Fin.mk_one, Fin.zero_eta, update_fin2_zero, update_fin2_one] using h10
      · exact absurd rfl hij

/-- **Planar Schur–Ostrowski criterion for Schur concavity (`Fin 2`):** on a convex,
permutation-invariant domain `Ω ⊆ Fin 2 → ℝ` with nonempty interior, Schur concavity reduces to
permutation invariance on `Ω` and `(x 1 - x 0) * (∂_1 φ x - ∂_0 φ x) ≤ 0` at off-diagonal interior
points `x 0 ≠ x 1`. -/
theorem schurConcaveOn_fin2_iff_deriv_update {Ω : Set (Fin 2 → ℝ)} (hconv : Convex ℝ Ω)
    (hperm : IsPermInvariantSet Ω) (hne : (interior Ω).Nonempty) {φ : (Fin 2 → ℝ) → ℝ}
    (hcont : ContinuousOn φ Ω) (hdiff : DifferentiableOn ℝ φ (interior Ω)) :
    SchurConcaveOn Ω φ ↔
      IsPermInvariantOn φ Ω ∧
        ∀ x ∈ interior Ω, x 0 ≠ x 1 →
          (x 1 - x 0) *
            (deriv (fun t ↦ φ ![x 0, t]) (x 1) - deriv (fun t ↦ φ ![t, x 1]) (x 0)) ≤ 0 := by
  rw [schurConcaveOn_iff_deriv_update hconv hperm hne hcont hdiff]
  refine and_congr Iff.rfl (forall₂_congr fun x _ ↦ ?_)
  constructor
  · intro h _
    simpa only [update_fin2_zero, update_fin2_one] using h 1 0 (by decide)
  · intro h i j hij
    rcases eq_or_ne (x 0) (x 1) with heq | hne_coord
    · fin_cases i <;> fin_cases j <;> simp_all
    · have h10 := h hne_coord
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.zero_eta, Fin.mk_one, update_fin2_zero, update_fin2_one]
        linarith
      · simpa only [Fin.mk_one, Fin.zero_eta, update_fin2_zero, update_fin2_one] using h10
      · exact absurd rfl hij

end SchurOstrowski

/-! ### 5. Concrete witnesses and boundary sharpness of the differential inequality -/

section Witnesses

/-- The quadratic sum `x ↦ x 0 ^ 2 + x 1 ^ 2` is Schur-convex on `Set.univ : Set (Fin 2 → ℝ)`. -/
theorem schurConvexOn_sq_sum_fin2 :
    SchurConvexOn Set.univ (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) := by
  have heven : Even (2 : ℕ) := ⟨1, rfl⟩
  have h := schurConvexOn_sum_comp_of_convexOn (Ω := (Set.univ : Set (Fin 2 → ℝ)))
    (heven.convexOn_pow (𝕜 := ℝ)) (fun _ _ _ ↦ Set.mem_univ _)
  simpa only [Fin.sum_univ_two] using h

/-- The quadratic sum `x ↦ x 0 ^ 2 + x 1 ^ 2` is not Schur-concave on `Set.univ : Set (Fin 2 → ℝ)`.
-/
theorem not_schurConcaveOn_sq_sum_fin2 :
    ¬ SchurConcaveOn Set.univ (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2) := by
  intro hconc
  have hmaj : MajorizedBy ![1, 1] ![0, 2] := by rw [majorizedBy_fin2_iff]; norm_num
  have hle := hconc (Set.mem_univ ![1, 1]) (Set.mem_univ ![0, 2]) hmaj
  norm_num at hle

/-- Non-vacuity and separation witness: there exists a smooth function on `Fin 2 → ℝ` that is
Schur-convex on `Set.univ` and not Schur-concave on `Set.univ`. -/
theorem exists_schurConvexOn_not_schurConcaveOn_fin2 :
    ∃ φ : (Fin 2 → ℝ) → ℝ, SchurConvexOn Set.univ φ ∧ ¬ SchurConcaveOn Set.univ φ :=
  ⟨fun x ↦ x 0 ^ 2 + x 1 ^ 2, schurConvexOn_sq_sum_fin2, not_schurConcaveOn_sq_sum_fin2⟩

/-- The coordinate sum `x ↦ x 0 + x 1` is Schur-convex on any domain `Ω ⊆ Fin 2 → ℝ`. -/
theorem schurConvexOn_add_fin2 (Ω : Set (Fin 2 → ℝ)) :
    SchurConvexOn Ω (fun x : Fin 2 → ℝ ↦ x 0 + x 1) := by
  intro x _ y _ hxy
  have hsum := hxy.sum_eq
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
  exact hsum.le

/-- The coordinate sum `x ↦ x 0 + x 1` is Schur-concave on any domain `Ω ⊆ Fin 2 → ℝ`. -/
theorem schurConcaveOn_add_fin2 (Ω : Set (Fin 2 → ℝ)) :
    SchurConcaveOn Ω (fun x : Fin 2 → ℝ ↦ x 0 + x 1) := by
  intro x _ y _ hxy
  have hsum := hxy.sum_eq
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
  exact hsum.ge

/-- **Strict-inequality sharpness of Schur–Ostrowski:** the coordinate sum `x ↦ x 0 + x 1` on the
open positive quadrant `{x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}` is both Schur-convex and Schur-concave
while its partial-derivative difference vanishes identically at every point (including off-diagonal
points `x 0 ≠ x 1`), demonstrating that `0 ≤ (x i - x j) * (∂_i φ - ∂_j φ)` cannot be strengthened
to strict positivity. -/
theorem exists_schurConvexOn_deriv_sub_eq_zero_fin2 :
    ∃ (Ω : Set (Fin 2 → ℝ)) (φ : (Fin 2 → ℝ) → ℝ),
      Convex ℝ Ω ∧ IsPermInvariantSet Ω ∧ IsOpen Ω ∧ Ω.Nonempty ∧
        ContinuousOn φ Ω ∧ DifferentiableOn ℝ φ Ω ∧
        SchurConvexOn Ω φ ∧ SchurConcaveOn Ω φ ∧
        (∃ x ∈ Ω, x 0 ≠ x 1) ∧
        ∀ x ∈ Ω,
          deriv (fun t ↦ φ ![x 0, t]) (x 1) - deriv (fun t ↦ φ ![t, x 1]) (x 0) = 0 := by
  set Ω : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1}
  set φ : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
  have hconv : Convex ℝ Ω := fun _ hx _ hy _ _ ha hb hab ↦
    ⟨convex_Ioi (0 : ℝ) hx.1 hy.1 ha hb hab, convex_Ioi (0 : ℝ) hx.2 hy.2 ha hb hab⟩
  have hperm : IsPermInvariantSet Ω := isPermInvariantSet_fin2_iff.mpr fun _ hx ↦ ⟨hx.2, hx.1⟩
  have hopen : IsOpen Ω :=
    (isOpen_Ioi.preimage (continuous_apply 0)).inter (isOpen_Ioi.preimage (continuous_apply 1))
  have hdiff : Differentiable ℝ φ := (differentiable_apply 0).add (differentiable_apply 1)
  refine ⟨Ω, φ, hconv, hperm, hopen, ⟨![1, 2], by simp [Ω]⟩, hdiff.continuous.continuousOn,
    hdiff.differentiableOn, schurConvexOn_add_fin2 Ω, schurConcaveOn_add_fin2 Ω,
    ⟨![1, 2], by simp [Ω], by norm_num⟩, fun x _ ↦ ?_⟩
  have hd1 : HasDerivAt (fun t : ℝ ↦ φ ![x 0, t]) 1 (x 1) := by
    simpa [φ] using (hasDerivAt_id (x 1)).const_add (x 0)
  have hd0 : HasDerivAt (fun t : ℝ ↦ φ ![t, x 1]) 1 (x 0) := by
    simpa [φ] using (hasDerivAt_id (x 0)).add_const (x 1)
  rw [hd1.deriv, hd0.deriv, sub_self]

end Witnesses

end PaperLib.SchurConvex

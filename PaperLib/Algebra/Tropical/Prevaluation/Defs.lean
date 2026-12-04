module

public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Tropical Module Prevaluations, Filtrations, Associated Graded Spaces, and Adapted Bases

This module defines tropical prevaluations on left modules over a division ring `k` with values in
an absorptive idempotent commutative semiring `O`, together with their descending filtrations,
associated graded `k`-modules, adapted bases, pushforward uniqueness, and strict-monotonicity
linear independence:

1. **Module Prevaluations, Pullbacks, Filtrations, and Adapted Bases**:
   `TropicalPrevaluation k E O` bundles `O`-valued module prevaluations over a division ring `k`,
   with pullback `TropicalPrevaluation.comap`, submodule restriction
   `TropicalPrevaluation.restrict`, filtration submodules
   `TropicalPrevaluation.filtrationSubmodule`, finite tropical subadditivity
   `TropicalPrevaluation.tsum_le_map_sum`, bending cancellation
   `TropicalPrevaluation.tsum_eq_tsum_erase_of_sum_eq_zero`, the three-way adapted-basis TFAE
   theorem `TropicalPrevaluation.isAdaptedBasis_tfae`, and pushforward uniqueness
   `TropicalPrevaluation.IsPushforward.unique`.
2. **Strict Filtrations and Associated Graded Spaces**:
   Over `MinTropical (WithTop Γ)`, `TropicalPrevaluation.strictFiltrationSubmodule`,
   `TropicalPrevaluation.gradedPiece`, `TropicalPrevaluation.gradedPieceMk`, and
   `TropicalPrevaluation.associatedGraded` construct the degree-`r` graded pieces and associated
   graded `k`-module `⨁ r : Γ, G_r(v) / G_{> r}(v)`.
3. **Linearly Ordered Targets and Strict-Monotonicity Linear Independence**:
   Over a linearly ordered idempotent semiring `O`, `TropicalPrevaluation.map_add_eq_left_of_lt`,
   `TropicalPrevaluation.map_sum_eq_of_lt`, and
   `TropicalPrevaluation.linearIndependent_of_strictMono` establish strict dominance and linear
   independence of strictly `v`-increasing families.

## Main declarations

* `TropicalPrevaluation`, `TropicalPrevaluation.comap`, `TropicalPrevaluation.restrict`,
  `TropicalPrevaluation.filtrationSubmodule`, `TropicalPrevaluation.IsAdaptedBasis`,
  `TropicalPrevaluation.IsPushforward`
* `TropicalPrevaluation.tsum_le_map_sum`,
  `TropicalPrevaluation.tsum_eq_tsum_erase_of_sum_eq_zero`,
  `TropicalPrevaluation.isAdaptedBasis_iff_filtrationSubmodule_eq_span`,
  `TropicalPrevaluation.isAdaptedBasis_iff_eq_tsum`,
  `TropicalPrevaluation.isAdaptedBasis_tfae`, `TropicalPrevaluation.IsPushforward.unique`
* `TropicalPrevaluation.strictFiltrationSubmodule`, `TropicalPrevaluation.gradedPiece`,
  `TropicalPrevaluation.gradedPieceMk`, `TropicalPrevaluation.associatedGraded`
* `TropicalPrevaluation.map_add_eq_left_of_lt`, `TropicalPrevaluation.map_add_eq_right_of_lt`,
  `TropicalPrevaluation.map_sum_eq_of_lt`, `TropicalPrevaluation.linearIndependent_of_strictMono`
-/

@[expose] public section

/-! ### Module Prevaluations, Filtrations, Associated Graded Spaces, and Adapted Bases -/

/-- A *tropical prevaluation* on a left `k`-module `E` into an `IdempotentSemiring O` satisfies
`v 0 = 0`, `v f + v g ≤ v (f + g)`, and `v (c • f) = v f` for `c ≠ 0`. -/
structure TropicalPrevaluation (k E O : Type*) [DivisionRing k] [AddCommGroup E] [Module k E]
    [IdempotentSemiring O] where
  /-- Underlying function `E → O`. -/
  toFun : E → O
  /-- Normalization at zero: `v 0 = 0` (`∞` in the `min`-convention). -/
  map_zero' : toFun 0 = 0
  /-- Tropical subadditivity: `v f + v g ≤ v (f + g)`. -/
  add_le_map_add' : ∀ f g : E, toFun f + toFun g ≤ toFun (f + g)
  /-- Nonzero scalar invariance: `c ≠ 0 → v (c • f) = v f`. -/
  map_smul_ne_zero' : ∀ {c : k}, c ≠ 0 → ∀ f : E, toFun (c • f) = toFun f

namespace TropicalPrevaluation

section Module

variable {k E O : Type*} [DivisionRing k] [AddCommGroup E] [Module k E] [IdempotentSemiring O]

/-- `FunLike` instance coercing a `TropicalPrevaluation k E O` to a function `E → O`. -/
instance instFunLike : FunLike (TropicalPrevaluation k E O) E O where
  coe v := v.toFun
  coe_injective v₁ v₂ h := by cases v₁; cases v₂; congr

/-- The underlying function `v.toFun` agrees with the `FunLike` coercion `v`. -/
@[simp] theorem toFun_eq_coe (v : TropicalPrevaluation k E O) : v.toFun = v := rfl

/-- Two module prevaluations are equal if they agree pointwise. -/
@[ext]
theorem ext {v₁ v₂ : TropicalPrevaluation k E O} (h : ∀ x : E, v₁ x = v₂ x) : v₁ = v₂ :=
  DFunLike.ext v₁ v₂ h

/-- A module prevaluation maps `0` to `0` (`∞` in the `min`-convention). -/
@[simp, grind =] theorem map_zero (v : TropicalPrevaluation k E O) : v 0 = 0 := v.map_zero'

/-- Tropical subadditivity `v f + v g ≤ v (f + g)`. -/
theorem add_le_map_add (v : TropicalPrevaluation k E O) (f g : E) : v f + v g ≤ v (f + g) :=
  v.add_le_map_add' f g

/-- Nonzero scalar invariance `c ≠ 0 → v (c • f) = v f`. -/
@[simp, grind =]
theorem map_smul_of_ne_zero (v : TropicalPrevaluation k E O) {c : k} (hc : c ≠ 0) (f : E) :
    v (c • f) = v f := v.map_smul_ne_zero' hc f

/-- Negation invariance `v (-f) = v f` (valid in every characteristic since `(-1 : k) ≠ 0`). -/
@[simp, grind =]
theorem map_neg (v : TropicalPrevaluation k E O) (f : E) : v (-f) = v f := by
  rw [← neg_one_smul k f, v.map_smul_of_ne_zero (neg_ne_zero.mpr one_ne_zero)]

/-- Lower bounds propagate through module addition. -/
theorem le_map_add (v : TropicalPrevaluation k E O) {r : O} {f g : E}
    (hf : r ≤ v f) (hg : r ≤ v g) : r ≤ v (f + g) :=
  (IdempotentSemiring.le_add hf hg).trans (v.add_le_map_add f g)

/-- Lower bounds propagate through arbitrary scalar multiplication (including `c = 0`). -/
theorem le_map_smul (v : TropicalPrevaluation k E O) {r : O} (c : k) {f : E} (hf : r ≤ v f) :
    r ≤ v (c • f) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul, v.map_zero]; exact IdempotentSemiring.le_zero r
  · rwa [v.map_smul_of_ne_zero hc]

/-- Pullback `v ∘ φ` of a module prevaluation along a `k`-linear map `φ : F →ₗ[k] E`. -/
def comap {F : Type*} [AddCommGroup F] [Module k F] (v : TropicalPrevaluation k E O)
    (φ : F →ₗ[k] E) : TropicalPrevaluation k F O where
  toFun x := v (φ x)
  map_zero' := by rw [φ.map_zero, v.map_zero]
  add_le_map_add' x y := by rw [φ.map_add]; exact v.add_le_map_add (φ x) (φ y)
  map_smul_ne_zero' hc x := by rw [φ.map_smul, v.map_smul_of_ne_zero hc]

/-- Evaluation formula for `TropicalPrevaluation.comap`. -/
@[simp, grind =]
theorem comap_apply {F : Type*} [AddCommGroup F] [Module k F] (v : TropicalPrevaluation k E O)
    (φ : F →ₗ[k] E) (x : F) : v.comap φ x = v (φ x) := rfl

/-- Restriction of a module prevaluation `v` to a `k`-submodule `S ≤ E`. -/
def restrict (v : TropicalPrevaluation k E O) (S : Submodule k E) : TropicalPrevaluation k S O :=
  v.comap S.subtype

/-- Evaluation formula for `TropicalPrevaluation.restrict`. -/
@[simp, grind =]
theorem restrict_apply (v : TropicalPrevaluation k E O) (S : Submodule k E) (x : S) :
    v.restrict S x = v (x : E) := rfl

/-- The *filtration submodule* `G_r(v) = {x ∈ E | r ≤ v x}` at level `r : O`. -/
def filtrationSubmodule (v : TropicalPrevaluation k E O) (r : O) : Submodule k E where
  carrier := {x : E | r ≤ v x}
  add_mem' hx hy := v.le_map_add hx hy
  zero_mem' := by change r ≤ v 0; rw [v.map_zero]; exact IdempotentSemiring.le_zero r
  smul_mem' c _ hx := v.le_map_smul c hx

/-- Explicit carrier formula for `TropicalPrevaluation.filtrationSubmodule`. -/
theorem filtrationSubmodule_def (v : TropicalPrevaluation k E O) (r : O) :
    (v.filtrationSubmodule r : Set E) = {x : E | r ≤ v x} := rfl

/-- Membership characterization for `TropicalPrevaluation.filtrationSubmodule`. -/
@[simp, grind =]
theorem mem_filtrationSubmodule_iff (v : TropicalPrevaluation k E O) {r : O} {x : E} :
    x ∈ v.filtrationSubmodule r ↔ r ≤ v x := Iff.rfl

/-- The filtration `r ↦ v.filtrationSubmodule r` is antitone (descending in `r`). -/
theorem filtrationSubmodule_antitone (v : TropicalPrevaluation k E O) :
    Antitone v.filtrationSubmodule := fun _ _ hr _ hx ↦ hr.trans hx

/-- A `k`-basis `b` of `E` is an *adapted basis* for `v` if `r ≤ v f` holds if and only if
`r ≤ v (b i)` for every `i` in `(b.repr f).support`. -/
def IsAdaptedBasis (v : TropicalPrevaluation k E O) {ι : Type*} (b : Module.Basis ι k E) : Prop :=
  ∀ (r : O) (f : E), r ≤ v f ↔ ∀ i ∈ (b.repr f).support, r ≤ v (b i)

/-- Explicit defining formula for `TropicalPrevaluation.IsAdaptedBasis`. -/
theorem isAdaptedBasis_def (v : TropicalPrevaluation k E O) {ι : Type*}
    (b : Module.Basis ι k E) :
    v.IsAdaptedBasis b = (∀ (r : O) (f : E), r ≤ v f ↔ ∀ i ∈ (b.repr f).support, r ≤ v (b i)) :=
  rfl

/-- Explicit characterization of `TropicalPrevaluation.IsAdaptedBasis`. -/
@[grind =]
theorem isAdaptedBasis_iff (v : TropicalPrevaluation k E O) {ι : Type*}
    (b : Module.Basis ι k E) :
    v.IsAdaptedBasis b ↔ ∀ (r : O) (f : E), r ≤ v f ↔ ∀ i ∈ (b.repr f).support, r ≤ v (b i) :=
  Iff.rfl

/-- Along `π : E →ₗ[k] D`, `w : TropicalPrevaluation k D O` is the *pushforward* of `v` if
`r ≤ w g ↔ ∃ f : E, π f = g ∧ r ≤ v f` for all `r : O` and `g : D`. -/
def IsPushforward {D : Type*} [AddCommGroup D] [Module k D]
    (v : TropicalPrevaluation k E O) (π : E →ₗ[k] D) (w : TropicalPrevaluation k D O) : Prop :=
  ∀ (r : O) (g : D), r ≤ w g ↔ ∃ f : E, π f = g ∧ r ≤ v f

/-- Explicit defining formula for `TropicalPrevaluation.IsPushforward`. -/
theorem isPushforward_def {D : Type*} [AddCommGroup D] [Module k D]
    (v : TropicalPrevaluation k E O) (π : E →ₗ[k] D) (w : TropicalPrevaluation k D O) :
    v.IsPushforward π w = (∀ (r : O) (g : D), r ≤ w g ↔ ∃ f : E, π f = g ∧ r ≤ v f) := rfl

/-- Explicit characterization of `TropicalPrevaluation.IsPushforward`. -/
@[grind =]
theorem isPushforward_iff {D : Type*} [AddCommGroup D] [Module k D]
    (v : TropicalPrevaluation k E O) (π : E →ₗ[k] D) (w : TropicalPrevaluation k D O) :
    v.IsPushforward π w ↔ ∀ (r : O) (g : D), r ≤ w g ↔ ∃ f : E, π f = g ∧ r ≤ v f := Iff.rfl

/-- **Finite tropical subadditivity**: `tsum s (fun j ↦ v (f j)) ≤ v (∑ j ∈ s, f j)`. -/
theorem tsum_le_map_sum {ι : Type*} (v : TropicalPrevaluation k E O) (s : Finset ι)
    (f : ι → E) : IdempotentSemiring.tsum s (fun j ↦ v (f j)) ≤ v (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [IdempotentSemiring.tsum_empty, Finset.sum_empty, v.map_zero]
  | insert a s ha ih =>
    rw [IdempotentSemiring.tsum_insert, Finset.sum_insert ha]
    exact (IdempotentSemiring.add_mono le_rfl ih).trans (v.add_le_map_add (f a) _)

/-- **Bending cancellation for vanishing sums**: if `∑ j ∈ s, f j = 0`, then erasing any index
`i ∈ s` leaves `tsum s (fun j ↦ v (f j))` unchanged. -/
theorem tsum_eq_tsum_erase_of_sum_eq_zero {ι : Type*} [DecidableEq ι]
    (v : TropicalPrevaluation k E O) {s : Finset ι} {f : ι → E} (hsum : ∑ j ∈ s, f j = 0)
    {i : ι} (hi : i ∈ s) :
    IdempotentSemiring.tsum s (fun j ↦ v (f j)) =
      IdempotentSemiring.tsum (s.erase i) (fun j ↦ v (f j)) := by
  have hfi : f i = - ∑ j ∈ s.erase i, f j :=
    eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase s f hi).trans hsum)
  have hle : IdempotentSemiring.tsum (s.erase i) (fun j ↦ v (f j)) ≤ v (f i) := by
    rw [hfi, v.map_neg]; exact v.tsum_le_map_sum (s.erase i) f
  conv_lhs => rw [← Finset.insert_erase hi, IdempotentSemiring.tsum_insert]
  exact IdempotentSemiring.add_eq_right hle

private theorem mem_span_basis_le_iff {ι : Type*} (v : TropicalPrevaluation k E O)
    (b : Module.Basis ι k E) (r : O) (f : E) :
    f ∈ Submodule.span k (b '' {i : ι | r ≤ v (b i)}) ↔
      ∀ i ∈ (b.repr f).support, r ≤ v (b i) := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      intro i hi
      rw [Module.Basis.repr_self, Finsupp.support_single j one_ne_zero,
        Finset.mem_singleton] at hi
      exact hi ▸ hj
    | zero => simp
    | add x y _ _ ihx ihy =>
      intro i hi; classical
      rw [map_add] at hi
      exact (Finset.mem_union.mp (Finsupp.support_add hi)).elim (ihx i) (ihy i)
    | smul c x _ ihx =>
      intro i hi; rw [map_smul] at hi; exact ihx i (Finsupp.support_smul hi)
  · intro hsupp
    have hrepr : ∑ i ∈ (b.repr f).support, (b.repr f i) • b i = f := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr f
    rw [← hrepr]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hsupp i hi, rfl⟩)

/-- `b` is adapted to `v` iff every `G_r(v)` is spanned by `{b i | r ≤ v (b i)}`. -/
theorem isAdaptedBasis_iff_filtrationSubmodule_eq_span {ι : Type*}
    (v : TropicalPrevaluation k E O) (b : Module.Basis ι k E) :
    v.IsAdaptedBasis b ↔
      ∀ r : O, v.filtrationSubmodule r = Submodule.span k (b '' {i : ι | r ≤ v (b i)}) := by
  rw [isAdaptedBasis_iff]
  refine ⟨fun h r ↦ ?_, fun h r f ↦ ?_⟩
  · ext f; rw [mem_filtrationSubmodule_iff, v.mem_span_basis_le_iff b r f]; exact h r f
  · rw [← mem_filtrationSubmodule_iff, h r, v.mem_span_basis_le_iff b r f]

/-- `b` is adapted to `v` iff `v f = tsum (b.repr f).support (fun i ↦ v (b i))` for all `f`. -/
theorem isAdaptedBasis_iff_eq_tsum {ι : Type*} (v : TropicalPrevaluation k E O)
    (b : Module.Basis ι k E) :
    v.IsAdaptedBasis b ↔
      ∀ f : E, v f = IdempotentSemiring.tsum (b.repr f).support (fun i ↦ v (b i)) := by
  rw [isAdaptedBasis_iff]
  constructor
  · intro h f
    refine le_antisymm (IdempotentSemiring.le_tsum_iff.mpr ((h (v f) f).mp le_rfl)) ?_
    have hrepr : ∑ i ∈ (b.repr f).support, (b.repr f i) • b i = f := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr f
    calc
      IdempotentSemiring.tsum (b.repr f).support (fun i ↦ v (b i))
        = IdempotentSemiring.tsum (b.repr f).support (fun i ↦ v ((b.repr f i) • b i)) :=
          IdempotentSemiring.tsum_congr fun i hi ↦
            (v.map_smul_of_ne_zero (Finsupp.mem_support_iff.mp hi) (b i)).symm
      _ ≤ v (∑ i ∈ (b.repr f).support, (b.repr f i) • b i) :=
          v.tsum_le_map_sum (b.repr f).support _
      _ = v f := by rw [hrepr]
  · intro h r f; rw [h f, IdempotentSemiring.le_tsum_iff]

/-- **Three-way TFAE characterization of adapted bases**. -/
theorem isAdaptedBasis_tfae {ι : Type*} (v : TropicalPrevaluation k E O)
    (b : Module.Basis ι k E) :
    List.TFAE
      [v.IsAdaptedBasis b,
       ∀ r : O, v.filtrationSubmodule r = Submodule.span k (b '' {i : ι | r ≤ v (b i)}),
       ∀ f : E, v f = IdempotentSemiring.tsum (b.repr f).support (fun i ↦ v (b i))] := by
  tfae_have 1 ↔ 2 := v.isAdaptedBasis_iff_filtrationSubmodule_eq_span b
  tfae_have 1 ↔ 3 := v.isAdaptedBasis_iff_eq_tsum b
  tfae_finish

/-- **Uniqueness of pushforward prevaluations** along any `k`-linear map `π : E →ₗ[k] D`. -/
theorem IsPushforward.unique {D : Type*} [AddCommGroup D] [Module k D]
    {v : TropicalPrevaluation k E O} {π : E →ₗ[k] D}
    {w₁ w₂ : TropicalPrevaluation k D O}
    (h₁ : v.IsPushforward π w₁) (h₂ : v.IsPushforward π w₂) : w₁ = w₂ := by
  ext g
  exact le_antisymm ((h₂ (w₁ g) g).mpr ((h₁ (w₁ g) g).mp le_rfl))
    ((h₁ (w₂ g) g).mpr ((h₂ (w₂ g) g).mp le_rfl))

end Module

/-! ### Strict Filtrations and Associated Graded Spaces Over `MinTropical (WithTop Γ)` -/

section AssociatedGraded

variable {k E Γ : Type*} [DivisionRing k] [AddCommGroup E] [Module k E]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Over `MinTropical (WithTop Γ)`, the *strict filtration submodule* at degree `r : Γ` is
`G_{> r}(v) = {x ∈ E | trop r < v x}`. -/
def strictFiltrationSubmodule (v : TropicalPrevaluation k E (MinTropical (WithTop Γ))) (r : Γ) :
    Submodule k E where
  carrier := {x : E | MinTropical.trop (r : WithTop Γ) < v x}
  add_mem' {x y} hx hy := (lt_min hx hy).trans_le (v.add_le_map_add x y)
  zero_mem' := by
    change MinTropical.trop (r : WithTop Γ) < v 0
    rw [v.map_zero]; exact WithTop.coe_lt_top r
  smul_mem' c {x} hx := by
    change MinTropical.trop (r : WithTop Γ) < v (c • x)
    by_cases hc : c = 0
    · rw [hc, zero_smul, v.map_zero]; exact WithTop.coe_lt_top r
    · rwa [v.map_smul_of_ne_zero hc]

/-- Explicit carrier formula for `TropicalPrevaluation.strictFiltrationSubmodule`. -/
theorem strictFiltrationSubmodule_def (v : TropicalPrevaluation k E (MinTropical (WithTop Γ)))
    (r : Γ) :
    (v.strictFiltrationSubmodule r : Set E) = {x : E | MinTropical.trop (r : WithTop Γ) < v x} :=
  rfl

/-- Membership characterization for `TropicalPrevaluation.strictFiltrationSubmodule`. -/
@[simp, grind =]
theorem mem_strictFiltrationSubmodule_iff (v : TropicalPrevaluation k E (MinTropical (WithTop Γ)))
    {r : Γ} {x : E} :
    x ∈ v.strictFiltrationSubmodule r ↔ MinTropical.trop (r : WithTop Γ) < v x := Iff.rfl

/-- Inclusion `G_{> r}(v) ≤ G_r(v)` at degree `r : Γ`. -/
theorem strictFiltrationSubmodule_le_filtrationSubmodule
    (v : TropicalPrevaluation k E (MinTropical (WithTop Γ))) (r : Γ) :
    v.strictFiltrationSubmodule r ≤ v.filtrationSubmodule (MinTropical.trop (r : WithTop Γ)) :=
  fun _ (hx : MinTropical.trop (r : WithTop Γ) < v _) ↦ hx.le

/-- The *degree-`r` graded piece* `G_r(v) / G_{> r}(v)` of `v`. -/
abbrev gradedPiece (v : TropicalPrevaluation k E (MinTropical (WithTop Γ))) (r : Γ) : Type _ :=
  (v.filtrationSubmodule (MinTropical.trop (r : WithTop Γ))) ⧸
    (v.strictFiltrationSubmodule r).comap
      (v.filtrationSubmodule (MinTropical.trop (r : WithTop Γ))).subtype

/-- Canonical `k`-linear quotient projection `G_r(v) →ₗ[k] G_r(v) / G_{> r}(v)`. -/
def gradedPieceMk (v : TropicalPrevaluation k E (MinTropical (WithTop Γ))) (r : Γ) :
    v.filtrationSubmodule (MinTropical.trop (r : WithTop Γ)) →ₗ[k] v.gradedPiece r :=
  Submodule.mkQ
    ((v.strictFiltrationSubmodule r).comap
      (v.filtrationSubmodule (MinTropical.trop (r : WithTop Γ))).subtype)

/-- An element of `G_r(v)` vanishes in `v.gradedPiece r` iff its prevaluation strictly exceeds
`MinTropical.trop r`. -/
@[simp, grind =]
theorem gradedPieceMk_eq_zero_iff (v : TropicalPrevaluation k E (MinTropical (WithTop Γ)))
    {r : Γ} {x : v.filtrationSubmodule (MinTropical.trop (r : WithTop Γ))} :
    v.gradedPieceMk r x = 0 ↔ MinTropical.trop (r : WithTop Γ) < v (x : E) :=
  Submodule.Quotient.mk_eq_zero _

/-- The *associated graded `k`-module* `⨁ r : Γ, G_r(v) / G_{> r}(v)` of `v`. -/
abbrev associatedGraded (v : TropicalPrevaluation k E (MinTropical (WithTop Γ))) : Type _ :=
  DirectSum Γ (fun r ↦ v.gradedPiece r)

end AssociatedGraded

/-! ### Linearly Ordered Idempotent Targets and Strict-Monotonicity Linear Independence -/

section LinearOrder

variable {k E O : Type*} [DivisionRing k] [AddCommGroup E] [Module k E]
  [IdempotentSemiring O] [Std.IsLinearOrder O]

/-- **Strict left dominance**: over a linearly ordered `O`, `v x < v y` implies
`v (x + y) = v x`. -/
theorem map_add_eq_left_of_lt (v : TropicalPrevaluation k E O) {x y : E} (hlt : v x < v y) :
    v (x + y) = v x := by
  have hle₁ : v x ≤ v (x + y) :=
    (IdempotentSemiring.add_eq_left hlt.le).symm ▸ v.add_le_map_add x y
  have hsub : v (x + y) + v y ≤ v x := by
    calc
      v (x + y) + v y = v (x + y) + v (-y) := by rw [v.map_neg]
      _ ≤ v (x + y + -y) := v.add_le_map_add (x + y) (-y)
      _ = v x := by rw [add_neg_cancel_right]
  rcases Std.IsLinearOrder.le_total (v (x + y)) (v y) with hxy | hyx
  · rw [IdempotentSemiring.add_eq_left hxy] at hsub; exact le_antisymm hsub hle₁
  · rw [IdempotentSemiring.add_eq_right hyx] at hsub; exact absurd hsub (not_le_of_gt hlt)

/-- Strict right dominance: `v y < v x → v (x + y) = v y`. -/
theorem map_add_eq_right_of_lt (v : TropicalPrevaluation k E O) {x y : E} (hlt : v y < v x) :
    v (x + y) = v y := add_comm x y ▸ v.map_add_eq_left_of_lt hlt

/-- Finite-sum unique strict minimizer over a linearly ordered idempotent semiring `O`. -/
theorem map_sum_eq_of_lt {ι : Type*} (v : TropicalPrevaluation k E O) {s : Finset ι}
    {f : ι → E} {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hmin : ∀ i ∈ s, i ≠ i₀ → v (f i₀) < v (f i)) :
    v (∑ i ∈ s, f i) = v (f i₀) := by
  classical
  have haux : ∀ (t : Finset ι), i₀ ∉ t → (∀ i ∈ t, v (f i₀) < v (f i)) →
      v (f i₀) < v (∑ i ∈ t, f i) ∨ t = ∅ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intros; exact Or.inr rfl
    | insert a t hat ih =>
      intro hi₀t hall; left
      have ha_lt : v (f i₀) < v (f a) := hall a (Finset.mem_insert_self a t)
      rcases ih (fun h ↦ hi₀t (Finset.mem_insert_of_mem h))
          (fun i hi ↦ hall i (Finset.mem_insert_of_mem hi)) with hlt_t | rfl
      · rw [Finset.sum_insert hat]
        rcases Std.IsLinearOrder.le_total (v (f a)) (v (∑ i ∈ t, f i)) with hle | hle
        · exact ha_lt.trans_le ((IdempotentSemiring.add_eq_left hle).symm ▸ v.add_le_map_add _ _)
        · exact hlt_t.trans_le ((IdempotentSemiring.add_eq_right hle).symm ▸ v.add_le_map_add _ _)
      · simpa using ha_lt
  rw [← Finset.add_sum_erase s f hi₀]
  rcases haux (s.erase i₀) (Finset.notMem_erase i₀ s)
      (fun i hi ↦ hmin i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)) with hlt | hemp
  · exact v.map_add_eq_left_of_lt hlt
  · rw [hemp, Finset.sum_empty, add_zero]

/-- **Linear independence of strictly `v`-increasing families**: if `O` is linearly ordered and
`StrictMono (fun i ↦ v (x i))` with `v (x i) < 0` for all `i`, then `LinearIndependent k x`. -/
theorem linearIndependent_of_strictMono {ι : Type*} [LinearOrder ι]
    (v : TropicalPrevaluation k E O) {x : ι → E}
    (hmono : StrictMono (fun i ↦ v (x i))) (hlt : ∀ i : ι, v (x i) < 0) :
    LinearIndependent k x := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hl_ne
  have hne : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl_ne
  let i₀ : ι := l.support.min' hne
  have hi₀_mem : i₀ ∈ l.support := Finset.min'_mem l.support hne
  have hi₀_ne : l i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀_mem
  have hsum_zero : ∑ i ∈ l.support, l i • x i = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hl
  have hval : v (∑ i ∈ l.support, l i • x i) = v (l i₀ • x i₀) := by
    refine v.map_sum_eq_of_lt hi₀_mem fun i hi hne_i ↦ ?_
    rw [v.map_smul_of_ne_zero hi₀_ne, v.map_smul_of_ne_zero (Finsupp.mem_support_iff.mp hi)]
    exact hmono (lt_of_le_of_ne (Finset.min'_le l.support i hi) hne_i.symm)
  rw [hsum_zero, v.map_zero, v.map_smul_of_ne_zero hi₀_ne] at hval
  exact (hlt i₀).ne hval.symm

end LinearOrder

end TropicalPrevaluation

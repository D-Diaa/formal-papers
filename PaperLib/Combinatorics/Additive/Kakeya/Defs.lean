module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parametrized Affine Lines, Kakeya Sets, and Rich-Line Kakeya Sets

This module develops the foundational set-theoretic and module-theoretic theory of parametrized
affine lines, Kakeya (Besicovitch) sets, and quantitative `$(\delta, \gamma)$`-rich Kakeya sets
over arbitrary semirings, division rings, and finite fields, proved entirely under standard Lean
axioms:

1. **Parametrized affine lines** (`PaperLib.Set.paramLine`): for a module `M` over a semiring `R`
   and vectors `y, x ∈ M`, the affine line `L_{y, x} = {y + a • x | a ∈ R}`, together with
   linear-map image functoriality, cardinality bounds, and exact cardinality `Fintype.card D` when
   `x ≠ 0` over a finite division ring `D`.
2. **Kakeya sets** (`PaperLib.Set.IsKakeya`): subsets `K ⊆ M` containing a parametrized affine line
   in every direction `x ∈ M`, closed under supersets, surjective linear images, linear
   equivalences, binary and arbitrary products, and coordinate tensor powers `K^r ⊆ R^{n · r}`
   (`PaperLib.Set.tensorPowerKakeya` via `PaperLib.LinearEquiv.tensorPowerVec`).
3. **Quantitative `$(\delta, \gamma)$`-rich Kakeya sets** (`PaperLib.Set.IsRichKakeya`): subsets
   `K ⊆ M` of a finite `R`-module meeting affine lines in at least a `δ`-fraction of directions in
   at least `γ · |R|` points, together with parameter monotonicity, linear-equivalence invariance,
   and the canonical inclusion of Kakeya sets at parameters `(1 - |V|⁻¹, 1)`.
4. **Benchmark positive and negative constructions**: coordinate hyperplanes
   (`PaperLib.Set.coordHyperplane`, failing `PaperLib.Set.IsKakeya` over nontrivial semirings) and
   the symmetric-sum Vieta Kakeya construction (`PaperLib.Set.vietaKakeya ⊆ F²`, satisfying
   `PaperLib.Set.IsKakeya` over every field `F` while remaining a strictly proper subset of `F²`
   whenever `3 ≤ Fintype.card F`).

## Main declarations

- `PaperLib.LinearEquiv.tensorPowerVec`, `PaperLib.LinearEquiv.tensorPowerVec_apply`,
  `PaperLib.LinearEquiv.tensorPowerVec_symm_apply`.
- `PaperLib.Set.paramLine`, `PaperLib.Set.paramLine_def`, `PaperLib.Set.mem_paramLine_iff`,
  `PaperLib.Set.left_mem_paramLine`, `PaperLib.Set.add_mem_paramLine`,
  `PaperLib.Set.add_smul_mem_paramLine`, `PaperLib.Set.paramLine_zero_right`,
  `PaperLib.Set.paramLine_nonempty`, `PaperLib.Set.image_linearMap_paramLine`,
  `PaperLib.Set.image_linearEquiv_paramLine`, `PaperLib.Set.ncard_paramLine_le`,
  `PaperLib.Set.add_smul_injective_of_ne_zero`, `PaperLib.Set.nontrivial_paramLine_of_ne_zero`,
  `PaperLib.Set.ncard_paramLine_of_ne_zero`.
- `PaperLib.Set.IsKakeya`, `PaperLib.Set.isKakeya_def`, `PaperLib.Set.isKakeya_univ`,
  `PaperLib.Set.not_isKakeya_empty`, `PaperLib.Set.IsKakeya.nonempty`,
  `PaperLib.Set.IsKakeya.mono`, `PaperLib.Set.IsKakeya.image_of_surjective`,
  `PaperLib.Set.isKakeya_image_linearEquiv_iff`, `PaperLib.Set.isKakeya_preimage_linearEquiv_iff`,
  `PaperLib.Set.IsKakeya.prod`, `PaperLib.Set.IsKakeya.pi`.
- `PaperLib.Set.tensorPowerKakeya`, `PaperLib.Set.tensorPowerKakeya_def`,
  `PaperLib.Set.mem_tensorPowerKakeya_iff`, `PaperLib.Set.IsKakeya.tensorPowerKakeya`,
  `PaperLib.Set.ncard_tensorPowerKakeya`.
- `PaperLib.Set.IsRichKakeya`, `PaperLib.Set.isRichKakeya_def`,
  `PaperLib.Set.isRichKakeya_fin_iff`, `PaperLib.Set.IsRichKakeya.mono`,
  `PaperLib.Set.IsRichKakeya.anti_left`, `PaperLib.Set.IsRichKakeya.anti_right`,
  `PaperLib.Set.isRichKakeya_image_linearEquiv_iff`, `PaperLib.Set.IsKakeya.isRichKakeya`.
- `PaperLib.Set.coordHyperplane`, `PaperLib.Set.coordHyperplane_def`,
  `PaperLib.Set.mem_coordHyperplane_iff`, `PaperLib.Set.not_isKakeya_coordHyperplane`,
  `PaperLib.Set.ncard_coordHyperplane`, `PaperLib.Set.vietaKakeya`,
  `PaperLib.Set.vietaKakeya_def`, `PaperLib.Set.mem_vietaKakeya_iff`,
  `PaperLib.Set.isKakeya_vietaKakeya`, `PaperLib.Set.ncard_vietaKakeya_le`,
  `PaperLib.Set.ncard_vietaKakeya_lt_sq`, `PaperLib.Set.vietaKakeya_ne_univ`,
  `PaperLib.Set.ncard_vietaKakeya_zmod_three`.

## References

- Z. Dvir, S. Kopparty, S. Saraf, and M. Sudan, *Extensions to the Method of Multiplicities, with
  Applications to Kakeya Sets and Mergers*, SIAM Journal on Computing, 2013
  (`doi:10.1137/100783704`).
- J. S. Ellenberg, R. Oberlin, and T. Tao, *The Kakeya set and maximal conjectures for algebraic
  varieties over finite fields*, Mathematika, 2009 (`doi:10.1112/s0025579309000400`).
- N. Alon, M. B. Nathanson, and I. Ruzsa, *The Polynomial Method and Restricted Sums of Congruence
  Classes*, Journal of Number Theory, 1996 (`doi:10.1006/jnth.1996.0029`).
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006
  (`doi:10.1017/cbo9780511755149`).
- S. Jukna, *Extremal Combinatorics*, Springer, 2011 (`doi:10.1007/978-3-642-17364-6`).
-/

public section

/-! ### 1. Flattening equivalence for coordinate tensor powers -/

namespace PaperLib.LinearEquiv

section Semiring

variable (R : Type*) [Semiring R]

/-- The canonical `R`-linear flattening equivalence `(Fin r → Fin n → R) ≃ₗ[R] (Fin (n * r) → R)`
identifying an `r`-tuple of vectors in `R^n` with a single vector in `R^{n · r}` along
`finProdFinEquiv : Fin n × Fin r ≃ Fin (n * r)`. -/
def tensorPowerVec (r n : ℕ) : (Fin r → Fin n → R) ≃ₗ[R] (Fin (n * r) → R) where
  toFun f k := f (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  invFun g j i := g (finProdFinEquiv (i, j))
  left_inv f := by
    ext j i
    simp
  right_inv g := by
    ext k
    have hk : finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2) = k := by
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    exact congrArg g hk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem tensorPowerVec_apply (r n : ℕ) (f : Fin r → Fin n → R) (k : Fin (n * r)) :
    tensorPowerVec R r n f k = f (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := by
  rfl

@[simp]
theorem tensorPowerVec_symm_apply (r n : ℕ) (g : Fin (n * r) → R) (j : Fin r) (i : Fin n) :
    (tensorPowerVec R r n).symm g j i = g (finProdFinEquiv (i, j)) := by
  rfl

end Semiring

end PaperLib.LinearEquiv

namespace PaperLib.Set

open _root_.Set

/-! ### 2. Parametrized affine lines in modules -/

section ParamLineSemiring

section Defs

variable (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The parametrized affine line `{y + a • x | a : R}` in an `R`-module `M` with basepoint `y` and
direction vector `x`. -/
def paramLine (y x : M) : Set M :=
  Set.range fun a : R ↦ y + a • x

/-- Explicit unfolding of `PaperLib.Set.paramLine` as the range of `a ↦ y + a • x`. -/
theorem paramLine_def (y x : M) : paramLine R y x = Set.range fun a : R ↦ y + a • x := by
  rfl

end Defs

theorem mem_paramLine_iff {R : Type*} {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {z y x : M} : z ∈ paramLine R y x ↔ ∃ a : R, y + a • x = z := by
  rfl

section Basic

variable (R : Type*) {M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

@[simp]
theorem left_mem_paramLine (y x : M) : y ∈ paramLine R y x :=
  ⟨0, by simp⟩

@[simp]
theorem add_mem_paramLine (y x : M) : y + x ∈ paramLine R y x :=
  ⟨1, by simp⟩

@[simp]
theorem add_smul_mem_paramLine (y x : M) (a : R) : y + a • x ∈ paramLine R y x :=
  ⟨a, rfl⟩

@[simp]
theorem paramLine_zero_right (y : M) : paramLine R y (0 : M) = {y} := by
  ext z
  simp [mem_paramLine_iff, eq_comm]

/-- Every parametrized affine line in an `R`-module contains its basepoint and is nonempty. -/
theorem paramLine_nonempty (y x : M) : (paramLine R y x).Nonempty :=
  ⟨y, left_mem_paramLine R y x⟩

@[simp]
theorem image_linearMap_paramLine (f : M →ₗ[R] N) (y x : M) :
    f '' paramLine R y x = paramLine R (f y) (f x) := by
  ext w
  simp only [Set.mem_image, mem_paramLine_iff]
  constructor
  · rintro ⟨z, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, by simp⟩
  · rintro ⟨a, rfl⟩
    exact ⟨y + a • x, ⟨a, rfl⟩, by simp⟩

@[simp]
theorem image_linearEquiv_paramLine (e : M ≃ₗ[R] N) (y x : M) :
    e '' paramLine R y x = paramLine R (e y) (e x) :=
  image_linearMap_paramLine R e.toLinearMap y x

/-- Over a finite semiring `R`, any parametrized affine line has size at most `Nat.card R`. -/
theorem ncard_paramLine_le [Finite R] (y x : M) :
    (paramLine R y x).ncard ≤ Nat.card R := by
  rw [paramLine_def, ← Set.image_univ, ← Set.ncard_univ R]
  exact Set.ncard_image_le

end Basic

end ParamLineSemiring

section ParamLineDivisionRing

variable (D : Type*) {V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

/-- For a nonzero direction `x ≠ 0` in a vector space over a division ring `D`, the affine line
parametrization `a ↦ y + a • x` is injective. -/
theorem add_smul_injective_of_ne_zero (y : V) {x : V} (hx : x ≠ 0) :
    Function.Injective fun a : D ↦ y + a • x := by
  intro a₁ a₂ h
  have hsmul : a₁ • x = a₂ • x := add_left_cancel h
  have hsub : (a₁ - a₂) • x = 0 := by rw [sub_smul, hsmul, sub_self]
  by_contra ha
  have hne : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr ha
  have hx0 : x = 0 := by
    calc
      x = (1 : D) • x := (one_smul D x).symm
      _ = ((a₁ - a₂)⁻¹ * (a₁ - a₂)) • x := by rw [inv_mul_cancel₀ hne]
      _ = (a₁ - a₂)⁻¹ • ((a₁ - a₂) • x) := mul_smul _ _ _
      _ = 0 := by rw [hsub, smul_zero]
  exact hx hx0

/-- Over a division ring `D`, a parametrized affine line in a nonzero direction `x ≠ 0` has at
least two distinct points (`y` and `y + x`). -/
theorem nontrivial_paramLine_of_ne_zero (y : V) {x : V} (hx : x ≠ 0) :
    Nontrivial (paramLine D y x) :=
  ⟨⟨y, left_mem_paramLine D y x⟩, ⟨y + x, add_mem_paramLine D y x⟩, fun h ↦ by
    have heq : y + (0 : D) • x = y + (1 : D) • x := by simpa using congrArg Subtype.val h
    exact zero_ne_one (add_smul_injective_of_ne_zero D y hx heq)⟩

/-- Over a finite division ring `D`, every parametrized affine line in a nonzero direction `x ≠ 0`
has exact cardinality `Fintype.card D`. -/
theorem ncard_paramLine_of_ne_zero [Fintype D] (y : V) {x : V} (hx : x ≠ 0) :
    (paramLine D y x).ncard = Fintype.card D := by
  rw [paramLine_def, ← Set.image_univ,
    Set.ncard_image_of_injective Set.univ (add_smul_injective_of_ne_zero D y hx), Set.ncard_univ,
    Nat.card_eq_fintype_card]

end ParamLineDivisionRing

/-! ### 3. Kakeya sets and closure operations -/

section IsKakeya

section Basic

variable (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A subset `K` of an `R`-module `M` is a *Kakeya set* (or *Besicovitch set*) over `R` if for
every direction `x ∈ M` there exists a basepoint `y ∈ M` whose parametrized affine line `L_{y, x}`
is contained in `K`. -/
def IsKakeya (K : Set M) : Prop :=
  ∀ x : M, ∃ y : M, paramLine R y x ⊆ K

/-- Explicit unfolding of `PaperLib.Set.IsKakeya`. -/
theorem isKakeya_def {K : Set M} :
    IsKakeya R K ↔ ∀ x : M, ∃ y : M, paramLine R y x ⊆ K := by
  rfl

@[simp]
theorem isKakeya_univ : IsKakeya R (Set.univ : Set M) :=
  fun _ ↦ ⟨0, Set.subset_univ _⟩

@[simp]
theorem not_isKakeya_empty : ¬IsKakeya R (∅ : Set M) := by
  intro h
  obtain ⟨y, hy⟩ := h 0
  exact hy (left_mem_paramLine R y 0)

end Basic

/-- Every Kakeya set in an `R`-module is nonempty. -/
theorem IsKakeya.nonempty {R : Type*} {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {K : Set M} (hK : IsKakeya R K) : K.Nonempty := by
  obtain ⟨y, hy⟩ := hK 0
  exact ⟨y, hy (left_mem_paramLine R y 0)⟩

/-- Any superset of a Kakeya set in an `R`-module is a Kakeya set. -/
theorem IsKakeya.mono {R : Type*} {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {K₁ K₂ : Set M} (hK : IsKakeya R K₁) (hsub : K₁ ⊆ K₂) : IsKakeya R K₂ :=
  fun x ↦ let ⟨y, hy⟩ := hK x; ⟨y, hy.trans hsub⟩

/-- The image of a Kakeya set under a surjective `R`-linear map is a Kakeya set. -/
theorem IsKakeya.image_of_surjective {R : Type*} {M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Surjective f) {K : Set M} (hK : IsKakeya R K) :
    IsKakeya R (f '' K) := by
  intro x'
  obtain ⟨x, rfl⟩ := hf x'
  obtain ⟨y, hy⟩ := hK x
  refine ⟨f y, ?_⟩
  rw [← image_linearMap_paramLine]
  exact Set.image_mono hy

section LinearEquiv

variable (R : Type*) {M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

@[simp]
theorem isKakeya_image_linearEquiv_iff (e : M ≃ₗ[R] N) (K : Set M) :
    IsKakeya R (e '' K) ↔ IsKakeya R K := by
  constructor
  · intro h
    have himg : (e.symm : N →ₗ[R] M) '' (e '' K) = K := by
      ext z
      simp
    rw [← himg]
    exact h.image_of_surjective e.symm.surjective
  · exact fun h ↦ h.image_of_surjective e.surjective

@[simp]
theorem isKakeya_preimage_linearEquiv_iff (e : M ≃ₗ[R] N) (K' : Set N) :
    IsKakeya R (e ⁻¹' K') ↔ IsKakeya R K' := by
  have heq : e ⁻¹' K' = e.symm '' K' := by
    ext z
    simp [e.symm_apply_eq]
  rw [heq, isKakeya_image_linearEquiv_iff]

end LinearEquiv

/-- The binary Cartesian product of two Kakeya sets is a Kakeya set in `M × N`. -/
theorem IsKakeya.prod {R : Type*} {M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {K₁ : Set M} {K₂ : Set N} (h₁ : IsKakeya R K₁) (h₂ : IsKakeya R K₂) :
    IsKakeya R (K₁ ×ˢ K₂) := by
  rintro ⟨x₁, x₂⟩
  obtain ⟨y₁, hy₁⟩ := h₁ x₁
  obtain ⟨y₂, hy₂⟩ := h₂ x₂
  refine ⟨(y₁, y₂), ?_⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨hy₁ (add_smul_mem_paramLine R y₁ x₁ a), hy₂ (add_smul_mem_paramLine R y₂ x₂ a)⟩

/-- An arbitrary indexed product of Kakeya sets is a Kakeya set in the product module `∀ i, M i`. -/
theorem IsKakeya.pi {R ι : Type*} [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {K : ∀ i, Set (M i)} (hK : ∀ i, IsKakeya R (K i)) :
    IsKakeya R (Set.univ.pi K) := by
  intro x
  choose y hy using fun i ↦ hK i (x i)
  refine ⟨y, ?_⟩
  rintro _ ⟨a, rfl⟩ i -
  exact hy i (add_smul_mem_paramLine R (y i) (x i) a)

/-- The `r`-fold Cartesian power `K^r ⊆ R^{n · r}` of a subset `K ⊆ R^n`, transported along
`PaperLib.LinearEquiv.tensorPowerVec R r n`. -/
def tensorPowerKakeya {R : Type*} [Semiring R] (r n : ℕ) (K : Set (Fin n → R)) :
    Set (Fin (n * r) → R) :=
  (PaperLib.LinearEquiv.tensorPowerVec R r n).symm ⁻¹' (Set.univ.pi fun _ : Fin r ↦ K)

/-- Explicit unfolding of `PaperLib.Set.tensorPowerKakeya`. -/
theorem tensorPowerKakeya_def {R : Type*} [Semiring R] (r n : ℕ) (K : Set (Fin n → R)) :
    tensorPowerKakeya r n K =
      (PaperLib.LinearEquiv.tensorPowerVec R r n).symm ⁻¹' (Set.univ.pi fun _ : Fin r ↦ K) := by
  rfl

theorem mem_tensorPowerKakeya_iff {R : Type*} [Semiring R] {r n : ℕ} {K : Set (Fin n → R)}
    {v : Fin (n * r) → R} :
    v ∈ tensorPowerKakeya r n K ↔
      ∀ j : Fin r, (fun i : Fin n ↦ v (finProdFinEquiv (i, j))) ∈ K := by
  simp only [tensorPowerKakeya_def, Set.mem_preimage, Set.mem_univ_pi]
  rfl

/-- For every `r : ℕ`, the `r`-fold Cartesian power `K^r ⊆ R^{n · r}` of a Kakeya set `K ⊆ R^n`
is a Kakeya set in `R^{n · r}`. -/
theorem IsKakeya.tensorPowerKakeya {R : Type*} [Semiring R] (r : ℕ) {n : ℕ}
    {K : Set (Fin n → R)} (hK : IsKakeya R K) :
    IsKakeya R (tensorPowerKakeya r n K) := by
  rw [tensorPowerKakeya_def, isKakeya_preimage_linearEquiv_iff]
  exact IsKakeya.pi fun _ ↦ hK

@[simp]
theorem ncard_tensorPowerKakeya {R : Type*} [Semiring R] (r n : ℕ)
    (K : Set (Fin n → R)) :
    (tensorPowerKakeya r n K).ncard = K.ncard ^ r := by
  rw [← _root_.Nat.card_coe_set_eq, ← _root_.Nat.card_coe_set_eq, tensorPowerKakeya_def]
  let eSub : ↥((PaperLib.LinearEquiv.tensorPowerVec R r n).symm ⁻¹'
      (Set.univ.pi fun _ : Fin r ↦ K)) ≃ (Fin r → ↥K) :=
    { toFun := fun v j ↦
        ⟨(PaperLib.LinearEquiv.tensorPowerVec R r n).symm v.1 j, v.2 j (Set.mem_univ j)⟩
      invFun := fun f ↦ ⟨PaperLib.LinearEquiv.tensorPowerVec R r n (fun j ↦ (f j).1), by
        intro j _
        simp⟩
      left_inv := fun v ↦
        Subtype.ext ((PaperLib.LinearEquiv.tensorPowerVec R r n).apply_symm_apply v.1)
      right_inv := fun f ↦ funext fun j ↦ Subtype.ext <| by
        have h :=
          (PaperLib.LinearEquiv.tensorPowerVec R r n).symm_apply_apply (fun j' ↦ (f j').1)
        exact congrFun h j }
  rw [Nat.card_congr eSub, Nat.card_pi]
  simp

end IsKakeya

/-! ### 4. Quantitative `$(\delta, \gamma)$`-rich Kakeya sets -/

section IsRichKakeya

/-- A subset `K` of a finite `R`-module `M` over a finite semiring `R` is a
`$(\delta, \gamma)$`-rich Kakeya set (`$(\delta, \gamma)$-Kakeya set`) if there exists a direction
set `L ⊆ M` of cardinality at least `δ · |M|` such that for every direction `x ∈ L` some
parametrized affine line `L_{y, x}` intersects `K` in at least `γ · |R|` points. -/
def IsRichKakeya (R : Type*) {M : Type*} [Semiring R] [Fintype R] [AddCommMonoid M] [Fintype M]
    [Module R M] (δ γ : ℝ) (K : Set M) : Prop :=
  ∃ L : Set M, δ * (Fintype.card M : ℝ) ≤ (L.ncard : ℝ) ∧
    ∀ x ∈ L, ∃ y : M, γ * (Fintype.card R : ℝ) ≤ ((paramLine R y x ∩ K).ncard : ℝ)

/-- Explicit unfolding of `PaperLib.Set.IsRichKakeya`. -/
theorem isRichKakeya_def (R : Type*) {M : Type*} [Semiring R] [Fintype R] [AddCommMonoid M]
    [Fintype M] [Module R M] (δ γ : ℝ) (K : Set M) :
    IsRichKakeya R δ γ K ↔
      ∃ L : Set M, δ * (Fintype.card M : ℝ) ≤ (L.ncard : ℝ) ∧
        ∀ x ∈ L, ∃ y : M, γ * (Fintype.card R : ℝ) ≤ ((paramLine R y x ∩ K).ncard : ℝ) := by
  rfl

/-- Characterization of `PaperLib.Set.IsRichKakeya` on `Fin n → R` directly in terms of
`(Fintype.card R : ℝ) ^ n` and `(Fintype.card R : ℝ)`. -/
theorem isRichKakeya_fin_iff (R : Type*) [Semiring R] [Fintype R] {n : ℕ} {δ γ : ℝ}
    {K : Set (Fin n → R)} :
    IsRichKakeya R δ γ K ↔
      ∃ L : Set (Fin n → R), δ * (Fintype.card R : ℝ) ^ n ≤ (L.ncard : ℝ) ∧
        ∀ x ∈ L, ∃ y : Fin n → R,
          γ * (Fintype.card R : ℝ) ≤ ((paramLine R y x ∩ K).ncard : ℝ) := by
  have hM : (Fintype.card (Fin n → R) : ℝ) = (Fintype.card R : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  simp only [isRichKakeya_def, hM]

/-- Enlarging the ambient point set `K₁ ⊆ K₂` preserves `PaperLib.Set.IsRichKakeya`. -/
theorem IsRichKakeya.mono {R M : Type*} [Semiring R] [Fintype R] [AddCommMonoid M] [Fintype M]
    [Module R M] {δ γ : ℝ} {K₁ K₂ : Set M} (h : IsRichKakeya R δ γ K₁) (hsub : K₁ ⊆ K₂) :
    IsRichKakeya R δ γ K₂ := by
  obtain ⟨L, hLcard, hL⟩ := h
  refine ⟨L, hLcard, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hL x hx
  refine ⟨y, hy.trans ?_⟩
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right _ hsub) (Set.toFinite _)

/-- Decreasing the direction-density parameter `δ' ≤ δ` preserves `PaperLib.Set.IsRichKakeya`. -/
theorem IsRichKakeya.anti_left {R M : Type*} [Semiring R] [Fintype R] [AddCommMonoid M] [Fintype M]
    [Module R M] {δ' δ γ : ℝ} (hδ : δ' ≤ δ) {K : Set M} (h : IsRichKakeya R δ γ K) :
    IsRichKakeya R δ' γ K := by
  obtain ⟨L, hLcard, hL⟩ := h
  exact ⟨L, (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans hLcard, hL⟩

/-- Decreasing the line-richness parameter `γ' ≤ γ` preserves `PaperLib.Set.IsRichKakeya`. -/
theorem IsRichKakeya.anti_right {R M : Type*} [Semiring R] [Fintype R] [AddCommMonoid M]
    [Fintype M] [Module R M] {δ γ' γ : ℝ} (hγ : γ' ≤ γ) {K : Set M} (h : IsRichKakeya R δ γ K) :
    IsRichKakeya R δ γ' K := by
  obtain ⟨L, hLcard, hL⟩ := h
  refine ⟨L, hLcard, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hL x hx
  exact ⟨y, (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)).trans hy⟩

@[simp]
theorem isRichKakeya_image_linearEquiv_iff {R M N : Type*} [Semiring R] [Fintype R]
    [AddCommMonoid M] [Fintype M] [Module R M] [AddCommMonoid N] [Fintype N] [Module R N]
    (e : M ≃ₗ[R] N) (δ γ : ℝ) (K : Set M) :
    IsRichKakeya R δ γ (e '' K) ↔ IsRichKakeya R δ γ K := by
  have hMN : Fintype.card M = Fintype.card N := Fintype.card_congr e.toEquiv
  constructor
  · rintro ⟨L', hL'card, hL'⟩
    refine ⟨e ⁻¹' L', ?_, fun x hx ↦ ?_⟩
    · have hpre : e ⁻¹' L' = e.symm '' L' := by ext z; simp [e.symm_apply_eq]
      rw [hMN, hpre, Set.ncard_image_of_injective L' e.symm.injective]
      exact hL'card
    · obtain ⟨y', hy'⟩ := hL' (e x) hx
      refine ⟨e.symm y', ?_⟩
      have hinter : e '' (paramLine R (e.symm y') x ∩ K) = paramLine R y' (e x) ∩ (e '' K) := by
        rw [Set.image_inter e.injective, image_linearEquiv_paramLine]
        simp
      have hcardI : (paramLine R (e.symm y') x ∩ K).ncard =
          (paramLine R y' (e x) ∩ (e '' K)).ncard := by
        rw [← hinter, Set.ncard_image_of_injective _ e.injective]
      rwa [hcardI]
  · rintro ⟨L, hLcard, hL⟩
    refine ⟨e '' L, ?_, ?_⟩
    · rw [← hMN, Set.ncard_image_of_injective L e.injective]
      exact hLcard
    · rintro x' ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := hL x hx
      refine ⟨e y, ?_⟩
      have hinter : e '' (paramLine R y x ∩ K) = paramLine R (e y) (e x) ∩ (e '' K) := by
        rw [Set.image_inter e.injective, image_linearEquiv_paramLine]
      have hcardI : (paramLine R (e y) (e x) ∩ (e '' K)).ncard = (paramLine R y x ∩ K).ncard := by
        rw [← hinter, Set.ncard_image_of_injective _ e.injective]
      rwa [hcardI]

/-- Every Kakeya set `K` in a finite vector space `V` over a finite division ring `D` is a
`((1 - (Fintype.card V)⁻¹), 1)`-rich Kakeya set, witnessed by `Set.univ \ {0}` (all nonzero
directions). -/
theorem IsKakeya.isRichKakeya {D V : Type*} [DivisionRing D] [Fintype D] [AddCommGroup V]
    [Fintype V] [Module D V] {K : Set V} (hK : IsKakeya D K) :
    IsRichKakeya D (1 - (Fintype.card V : ℝ)⁻¹) 1 K := by
  refine ⟨Set.univ \ {0}, ?_, fun x hx ↦ ?_⟩
  · have hVpos : 0 < Fintype.card V := Fintype.card_pos
    have hVne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hVpos.ne'
    have hsdiff : (Set.univ \ {(0 : V)}).ncard + 1 = (Set.univ : Set V).ncard :=
      Set.ncard_sdiff_singleton_add_one (Set.mem_univ (0 : V))
    have h1 : (Set.univ \ {(0 : V)}).ncard = Fintype.card V - 1 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hsdiff
      omega
    have hcast : ((Set.univ \ {(0 : V)}).ncard : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [h1, Nat.cast_sub hVpos]
      simp
    rw [hcast, sub_mul, one_mul, inv_mul_cancel₀ hVne]
  · obtain ⟨y, hy⟩ := hK x
    refine ⟨y, ?_⟩
    have hx0 : x ≠ 0 := by simpa using hx.2
    rw [Set.inter_eq_self_of_subset_left hy, ncard_paramLine_of_ne_zero D y hx0, one_mul]

end IsRichKakeya

/-! ### 5. Benchmark negative and positive constructions: hyperplanes and Vieta Kakeya sets -/

section Benchmarks

/-- The `i`-th coordinate hyperplane `{x : σ → R | x i = 0}` in `σ → R`. -/
def coordHyperplane (R : Type*) [Zero R] {σ : Type*} (i : σ) : Set (σ → R) :=
  {x : σ → R | x i = 0}

/-- Explicit unfolding of `PaperLib.Set.coordHyperplane`. -/
theorem coordHyperplane_def (R : Type*) [Zero R] {σ : Type*} (i : σ) :
    coordHyperplane R i = {x : σ → R | x i = 0} := by
  rfl

@[simp]
theorem mem_coordHyperplane_iff {R : Type*} [Zero R] {σ : Type*} {i : σ} {x : σ → R} :
    x ∈ coordHyperplane R i ↔ x i = 0 := by
  rfl

/-- Over any nontrivial semiring `R`, no coordinate hyperplane `{x | x i = 0}` in `σ → R` is a
Kakeya set. -/
theorem not_isKakeya_coordHyperplane (R : Type*) [Semiring R] [Nontrivial R] {σ : Type*} (i : σ) :
    ¬IsKakeya R (coordHyperplane R i) := by
  classical
  intro hK
  let e : σ → R := fun j ↦ if j = i then 1 else 0
  obtain ⟨y, hy⟩ := hK e
  have hy0 : y i = 0 := hy (left_mem_paramLine R y e)
  have hy1 : (y + e) i = 0 := hy (add_mem_paramLine R y e)
  simp only [Pi.add_apply, e, hy0, zero_add, ↓reduceIte] at hy1
  exact one_ne_zero hy1

/-- Over a finite type `R` with `0` and finite index type `σ`, any coordinate hyperplane in `σ → R`
has exact cardinality `Fintype.card R ^ (Fintype.card σ - 1)`. -/
theorem ncard_coordHyperplane (R : Type*) [Zero R] [Fintype R] {σ : Type*} [Fintype σ] (i : σ) :
    (coordHyperplane R i).ncard = Fintype.card R ^ (Fintype.card σ - 1) := by
  classical
  rw [← _root_.Nat.card_coe_set_eq]
  let e : ↥(coordHyperplane R i) ≃ ({j : σ // j ≠ i} → R) :=
    { toFun := fun x j ↦ x.1 j.1
      invFun := fun f ↦ ⟨fun j ↦ if h : j = i then 0 else f ⟨j, h⟩, by simp [coordHyperplane_def]⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa using x.2.symm
        · simp [hj]
      right_inv := fun f ↦ funext fun j ↦ by simp [j.2] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_unique (α := {x : σ // x = i})]

/-- The planar symmetric-sum *Vieta Kakeya set* in `F²`: the image of `(a, b) ↦ (a + b, a · b)`
together with the vertical coordinate axis `{x | x 0 = 0}`. -/
def vietaKakeya (R : Type*) [Semiring R] : Set (Fin 2 → R) :=
  {x : Fin 2 → R | (∃ a b : R, x 0 = a + b ∧ x 1 = a * b) ∨ x 0 = 0}

/-- Explicit unfolding of `PaperLib.Set.vietaKakeya`. -/
theorem vietaKakeya_def (R : Type*) [Semiring R] :
    vietaKakeya R = {x : Fin 2 → R | (∃ a b : R, x 0 = a + b ∧ x 1 = a * b) ∨ x 0 = 0} := by
  rfl

theorem mem_vietaKakeya_iff {R : Type*} [Semiring R] {x : Fin 2 → R} :
    x ∈ vietaKakeya R ↔ (∃ a b : R, x 0 = a + b ∧ x 1 = a * b) ∨ x 0 = 0 := by
  rfl

/-- Over every field `F`, the planar Vieta set `PaperLib.Set.vietaKakeya F` is a Kakeya set in
`F²`: directions `(0, x₁)` use the vertical axis `y = 0`, and directions `(x₀, x₁)` with `x₀ ≠ 0`
of slope `m = x₁ / x₀` use the line `(m, 0) + t • (x₀, x₁) = (t x₀ + m, (t x₀) m)`. -/
theorem isKakeya_vietaKakeya (F : Type*) [Field F] : IsKakeya F (vietaKakeya F) := by
  intro x
  by_cases hx0 : x 0 = 0
  · refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact Or.inr (by simp [hx0])
  · let m : F := x 1 / x 0
    refine ⟨![m, 0], ?_⟩
    rintro _ ⟨t, rfl⟩
    refine Or.inl ⟨t * x 0, m, ?_, ?_⟩
    · simp [add_comm]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, zero_add]
      dsimp [m]
      rw [mul_assoc, mul_div_cancel₀ _ hx0]

/-- Over any finite commutative semiring `R`, the planar Vieta set `PaperLib.Set.vietaKakeya R`
has cardinality at most `(Fintype.card R + 1).choose 2 + (Fintype.card R - 1)`. -/
theorem ncard_vietaKakeya_le (R : Type*) [CommSemiring R] [Fintype R] :
    (vietaKakeya R).ncard ≤ (Fintype.card R + 1).choose 2 + (Fintype.card R - 1) := by
  classical
  let φ : Sym2 R → (Fin 2 → R) :=
    Sym2.lift ⟨fun a b ↦ ![a + b, a * b], fun a b ↦ by
      ext i; fin_cases i <;> simp [add_comm, mul_comm]⟩
  let axis : Set (Fin 2 → R) := {x : Fin 2 → R | x 0 = 0 ∧ x 1 ≠ 0}
  have hsub : vietaKakeya R ⊆ Set.range φ ∪ axis := by
    intro x hx
    rcases hx with ⟨a, b, hx0, hx1⟩ | hx0
    · refine Or.inl ⟨s(a, b), ?_⟩
      ext i
      fin_cases i
      · simpa [φ] using hx0.symm
      · simpa [φ] using hx1.symm
    · by_cases hx1 : x 1 = 0
      · refine Or.inl ⟨s(0, 0), ?_⟩
        ext i
        fin_cases i
        · simpa [φ] using hx0.symm
        · simpa [φ] using hx1.symm
      · exact Or.inr ⟨hx0, hx1⟩
  have hrange : (Set.range φ).ncard ≤ (Fintype.card R + 1).choose 2 := by
    have hle : (Set.range φ).ncard ≤ Nat.card (Sym2 R) := by
      rw [← Set.image_univ, ← Set.ncard_univ (Sym2 R)]
      exact Set.ncard_image_le
    rwa [Nat.card_eq_fintype_card, Sym2.card] at hle
  have haxis : axis.ncard ≤ Fintype.card R - 1 := by
    have hsub_axis : axis ⊆ coordHyperplane R (0 : Fin 2) \ {0} := by
      rintro x ⟨hx0, hx1⟩
      refine ⟨hx0, fun h0 ↦ hx1 ?_⟩
      have hx_zero : x = 0 := h0
      simp [hx_zero]
    have hle := Set.ncard_le_ncard hsub_axis (Set.toFinite _)
    have h0mem : (0 : Fin 2 → R) ∈ coordHyperplane R (0 : Fin 2) := rfl
    have hsdiff := Set.ncard_sdiff_singleton_add_one h0mem
    rw [ncard_coordHyperplane, Fintype.card_fin] at hsdiff
    simp only [Nat.reduceSub, pow_one] at hsdiff
    omega
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add hrange haxis))

/-- Over any finite commutative semiring `R` with `3 ≤ Fintype.card R`, the planar Vieta set
`PaperLib.Set.vietaKakeya R` has cardinality strictly smaller than `Fintype.card R ^ 2`. -/
theorem ncard_vietaKakeya_lt_sq (R : Type*) [CommSemiring R] [Fintype R]
    (hq : 3 ≤ Fintype.card R) :
    (vietaKakeya R).ncard < Fintype.card R ^ 2 := by
  have htot := ncard_vietaKakeya_le R
  have hdvd : 2 ∣ (Fintype.card R + 1) * Fintype.card R := by
    rcases Nat.mod_two_eq_zero_or_one (Fintype.card R) with hmod | hmod
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hmod) _
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (by omega)) _
  have hchoose : (Fintype.card R + 1).choose 2 * 2 = (Fintype.card R + 1) * Fintype.card R := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_mul_cancel hdvd
  have hqsub : (Fintype.card R - 1) + 1 = Fintype.card R := by omega
  have hmul : (vietaKakeya R).ncard * 2 < Fintype.card R ^ 2 * 2 := by
    have h1 : (vietaKakeya R).ncard * 2 ≤
        (Fintype.card R + 1).choose 2 * 2 + (Fintype.card R - 1) * 2 := by omega
    nlinarith [h1]
  omega

/-- Over every finite field `F` with `3 ≤ Fintype.card F`, the Vieta Kakeya set is a strictly
proper subset of `F²`. -/
theorem vietaKakeya_ne_univ (F : Type*) [Field F] [Fintype F] (hq : 3 ≤ Fintype.card F) :
    vietaKakeya F ≠ Set.univ := by
  intro heq
  have hlt := ncard_vietaKakeya_lt_sq F hq
  rw [heq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at hlt
  exact lt_irrefl _ hlt

/-- Over `ZMod 3`, the planar Vieta Kakeya set has exact cardinality `7` (out of `9` points in
`(ZMod 3)²`). -/
theorem ncard_vietaKakeya_zmod_three : (vietaKakeya (ZMod 3)).ncard = 7 := by
  classical
  let s : Finset (Fin 2 → ZMod 3) :=
    Finset.univ.filter fun x : Fin 2 → ZMod 3 ↦
      (∃ a b : ZMod 3, x 0 = a + b ∧ x 1 = a * b) ∨ x 0 = 0
  have hs : (s : Set (Fin 2 → ZMod 3)) = vietaKakeya (ZMod 3) := by
    ext x
    simp [s, vietaKakeya_def]
  rw [← hs, Set.ncard_coe_finset]
  decide

end Benchmarks

end PaperLib.Set

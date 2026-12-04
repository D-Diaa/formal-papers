module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# `q`-Polymatroids: Rank Axioms, Denominators, Uniform Objects, and Equivalences

Foundational theory of `q`-polymatroids over a field `F` on an ambient `F`-vector space `E`,
generalizing `q`-matroids by allowing rational-valued normalized, monotone, submodular rank
functions bounded above by subspace dimension.

## Main definitions

- `PaperLib.QPolymatroid`, `PaperLib.QPolymatroid.rank`, `PaperLib.QPolymatroid.zero`,
  `PaperLib.QPolymatroid.IsTrivial`, `PaperLib.QPolymatroid.IsDenominator`,
  `PaperLib.QPolymatroid.IsQMatroid`, `PaperLib.QPolymatroid.natRk`: core structure, total rank,
  trivial and integral `q`-polymatroids, and rational denominators.
- `PaperLib.QPolymatroid.submoduleFintype`, `PaperLib.QPolymatroid.lcmDen`,
  `PaperLib.QPolymatroid.gcdNum`, `PaperLib.QPolymatroid.principalDenominator`: finite-field
  subspace enumeration and principal denominator.
- `PaperLib.QPolymatroid.uniform`: uniform `q`-matroids.
- `PaperLib.QPolymatroid.Equiv`, `PaperLib.QPolymatroid.IsEquiv`,
  `PaperLib.QPolymatroid.ScalingEquiv`, `PaperLib.QPolymatroid.IsScalingEquiv`,
  `PaperLib.QPolymatroid.IsExact`: linear equivalence, scaling equivalence, and exactness.

## Main results

- `PaperLib.QPolymatroid.ext`, `PaperLib.QPolymatroid.rk_le_finrank`,
  `PaperLib.QPolymatroid.rk_mono`, `PaperLib.QPolymatroid.rk_submod`,
  `PaperLib.QPolymatroid.rk_bot`, `PaperLib.QPolymatroid.rk_le_top`, `PaperLib.QPolymatroid.rk_top`,
  `PaperLib.QPolymatroid.isTrivial_iff_rk_top_eq_zero`,
  `PaperLib.QPolymatroid.isTrivial_iff_forall_finrank_eq_one`,
  `PaperLib.QPolymatroid.isTrivial_zero`: extensionality, lattice properties, and triviality
  characterizations.
- `PaperLib.QPolymatroid.IsDenominator.nsmul`,
  `PaperLib.QPolymatroid.isQMatroid_iff_isDenominator_one`,
  `PaperLib.QPolymatroid.IsQMatroid.natCast_natRk`,
  `PaperLib.QPolymatroid.IsQMatroid.natRk_le_finrank`,
  `PaperLib.QPolymatroid.IsQMatroid.natRk_mono`,
  `PaperLib.QPolymatroid.IsQMatroid.natRk_submod`,
  `PaperLib.QPolymatroid.one_le_of_isDenominator_of_not_isTrivial`,
  `PaperLib.QPolymatroid.zero_isDenominator_half`,
  `PaperLib.QPolymatroid.isDenominator_principalDenominator`,
  `PaperLib.QPolymatroid.principalDenominator_le_of_isDenominator`,
  `PaperLib.QPolymatroid.isDenominator_iff_exists_nat_mul`,
  `PaperLib.QPolymatroid.isQMatroid_iff_principalDenominator_eq_one`: denominator lower bounds
  and principal denominator characterizations over finite fields.
- `PaperLib.QPolymatroid.uniform_rk`, `PaperLib.QPolymatroid.uniform_isQMatroid`,
  `PaperLib.QPolymatroid.uniform_rank`, `PaperLib.QPolymatroid.rk_sup_sup_eq`,
  `PaperLib.QPolymatroid.rk_sup_eq_of_forall_mem`: uniform `q`-matroids and span invariance.
- `PaperLib.QPolymatroid.IsQMatroid.isExact_of_not_isTrivial`,
  `PaperLib.QPolymatroid.isExact_iff_exists_finrank_eq_one`,
  `PaperLib.QPolymatroid.IsExact.nat_of_isDenominator`,
  `PaperLib.QPolymatroid.exists_isExact_isScalingEquiv`: exactness and scaling to an exact
  representative.

## References

- P. Delsarte, *Bilinear forms over a finite field, with applications to coding theory* (1978),
  Journal of Combinatorial Theory, Series A 25(3), 226–241, doi:10.1016/0097-3165(78)90015-8.
- J. Edmonds, *Submodular functions, matroids, and certain polyhedra* (2003), Combinatorial
  Optimization — Eureka, You Shrink!, Springer, pp. 11–26, doi:10.1007/3-540-36478-1_2.
- R. Jurrius and R. Pellikaan, *Defining the $q$-analogue of a matroid* (2018), The Electronic
  Journal of Combinatorics 25(3), P3.2, doi:10.37236/6569.
- R. Lidl and H. Niederreiter, *Finite Fields* (1996), Cambridge University Press,
  doi:10.1017/cbo9780511525926.
- J. Oxley, *Matroid Theory* (2011), 2nd ed., Oxford University Press,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
- A. Ravagnani, *Rank-metric codes and their duality theory* (2015), Designs, Codes and
  Cryptography 80(1), 197–216, doi:10.1007/s10623-015-0077-3.
- K. Shiromoto, *Codes with the rank metric and matroids* (2018), Designs, Codes and
  Cryptography 87(8), 1765–1776, doi:10.1007/s10623-018-0576-0.
-/

public section

namespace PaperLib

/-- A `q`-polymatroid on an `F`-vector space `E`: a rational-valued rank function on subspaces
of `E` that is nonnegative, bounded above by `Module.finrank F V` on finite-dimensional subspaces
`V`, monotone, and submodular. -/
structure QPolymatroid (F : Type*) (E : Type*) [Field F] [AddCommGroup E] [Module F E] where
  /-- Rational-valued rank function on subspaces of `E`. -/
  rk : Submodule F E → ℚ
  /-- Nonnegativity of the rank function. -/
  rk_nonneg : ∀ V : Submodule F E, 0 ≤ rk V
  /-- Dimension upper bound: the rank of a finite-dimensional subspace is at most its
  vector-space dimension. -/
  rk_le_finrank' : ∀ V : Submodule F E, Module.Finite F V → rk V ≤ Module.finrank F V
  /-- Monotonicity of the rank function under subspace inclusion. -/
  rk_mono' : ∀ ⦃V W : Submodule F E⦄, V ≤ W → rk V ≤ rk W
  /-- Submodularity of the rank function with respect to join and meet of subspaces. -/
  rk_submod' : ∀ V W : Submodule F E, rk (V ⊔ W) + rk (V ⊓ W) ≤ rk V + rk W

namespace QPolymatroid

/-! ### 1. Core Rank API, Triviality, Denominators, and `q`-Matroids -/

section Zero

/-- The trivial `q`-polymatroid on `E`, assigning rank `0` to every subspace. -/
@[expose]
def zero (F E : Type*) [Field F] [AddCommGroup E] [Module F E] : QPolymatroid F E where
  rk _ := 0
  rk_nonneg _ := le_rfl
  rk_le_finrank' _ _ := Nat.cast_nonneg _
  rk_mono' _ _ _ := le_rfl
  rk_submod' _ _ := by simp

/-- Every subspace has rank `0` in `PaperLib.QPolymatroid.zero F E`. -/
@[simp] lemma zero_rk {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    (V : Submodule F E) : (zero F E).rk V = 0 := rfl

end Zero

section Core
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Extensionality for `q`-polymatroids: equality of rank on all subspaces of `E`. -/
@[ext] theorem ext {M₁ M₂ : QPolymatroid F E} (h : ∀ V, M₁.rk V = M₂.rk V) : M₁ = M₂ := by
  cases M₁; cases M₂; congr; exact funext h

/-- Dimension upper bound: for any finite-dimensional subspace `V`,
`M.rk V ≤ Module.finrank F V`. -/
lemma rk_le_finrank (M : QPolymatroid F E) (V : Submodule F E) [hV : Module.Finite F V] :
    M.rk V ≤ Module.finrank F V :=
  M.rk_le_finrank' V hV

/-- Monotonicity of the rank function `M.rk` with respect to subspace inclusion. -/
lemma rk_mono (M : QPolymatroid F E) : Monotone M.rk := fun _ _ hVW ↦ M.rk_mono' hVW

/-- Submodularity of the rank function `M.rk` on the lattice of subspaces of `E`. -/
theorem rk_submod (M : QPolymatroid F E) (V W : Submodule F E) :
    M.rk (V ⊔ W) + M.rk (V ⊓ W) ≤ M.rk V + M.rk W :=
  M.rk_submod' V W

/-- The trivial subspace `⊥` has rank `0` in any `q`-polymatroid. -/
@[simp] lemma rk_bot (M : QPolymatroid F E) : M.rk ⊥ = 0 := by
  have hle : M.rk ⊥ ≤ 0 := by simpa using M.rk_le_finrank ⊥
  exact le_antisymm hle (M.rk_nonneg ⊥)

/-- Every subspace has rank at most the rank of the ambient space `⊤`. -/
lemma rk_le_top (M : QPolymatroid F E) (V : Submodule F E) : M.rk V ≤ M.rk ⊤ :=
  M.rk_mono le_top

/-- Total rank `M.rk ⊤` of a `q`-polymatroid `M`. -/
@[expose]
def rank (M : QPolymatroid F E) : ℚ := M.rk ⊤

/-- Unfolded definition of `PaperLib.QPolymatroid.rank`. -/
lemma rank_def (M : QPolymatroid F E) : M.rank = M.rk ⊤ := rfl

/-- The rank of the whole ambient space `⊤` equals `M.rank`. -/
@[simp] lemma rk_top (M : QPolymatroid F E) : M.rk ⊤ = M.rank := rfl

private lemma exists_line_compl_of_finrank_pos {V : Submodule F E}
    (hV : 0 < Module.finrank F V) :
    ∃ L U : Submodule F E, Module.finrank F L = 1 ∧
      Module.finrank F L + Module.finrank F U = Module.finrank F V ∧
      L ⊔ U = V ∧ L ⊓ U = ⊥ := by
  have hFinV : FiniteDimensional F V := FiniteDimensional.of_finrank_pos hV
  have hNontrivV : Nontrivial V := Module.nontrivial_of_finrank_pos hV
  obtain ⟨⟨x, hxV⟩, hx0⟩ := exists_ne (0 : V)
  have hxne : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  let L : Submodule F E := Submodule.span F {x}
  have hL_le : L ≤ V := (Submodule.span_singleton_le_iff_mem x V).mpr hxV
  have hL1 : Module.finrank F L = 1 := finrank_span_singleton hxne
  obtain ⟨U', hCompl⟩ := Submodule.exists_isCompl (L.comap V.subtype)
  let U : Submodule F E := U'.map V.subtype
  have hmapL : (L.comap V.subtype).map V.subtype = L :=
    Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hL_le)
  have hsup : L ⊔ U = V := by
    rw [← hmapL, ← Submodule.map_sup, hCompl.sup_eq_top, Submodule.map_subtype_top]
  have hinf : L ⊓ U = ⊥ := by
    rw [← hmapL, ← Submodule.map_inf _ (Submodule.injective_subtype V),
      hCompl.inf_eq_bot, Submodule.map_bot]
  have hFinL : FiniteDimensional F L :=
    FiniteDimensional.of_injective (Submodule.inclusion hL_le) (Submodule.inclusion_injective hL_le)
  have hU_le : U ≤ V := by
    rw [← hsup]
    exact le_sup_right
  have hFinU : FiniteDimensional F U :=
    FiniteDimensional.of_injective (Submodule.inclusion hU_le) (Submodule.inclusion_injective hU_le)
  have hdim : Module.finrank F L + Module.finrank F U = Module.finrank F V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L U
    rw [hsup, hinf, finrank_bot, add_zero] at h
    exact h.symm
  exact ⟨L, U, hL1, hdim, hsup, hinf⟩

/-- A `q`-polymatroid `M` is trivial if every subspace has rank `0`. -/
@[expose]
def IsTrivial (M : QPolymatroid F E) : Prop := ∀ V : Submodule F E, M.rk V = 0

/-- Definitional unfolding of `PaperLib.QPolymatroid.IsTrivial`. -/
lemma isTrivial_def (M : QPolymatroid F E) :
    M.IsTrivial = (∀ V : Submodule F E, M.rk V = 0) := rfl

/-- Characterization of `PaperLib.QPolymatroid.IsTrivial`. -/
@[grind =] lemma isTrivial_iff (M : QPolymatroid F E) :
    M.IsTrivial ↔ ∀ V : Submodule F E, M.rk V = 0 := Iff.rfl

/-- A `q`-polymatroid is trivial if and only if its top subspace has rank `0`. -/
theorem isTrivial_iff_rk_top_eq_zero (M : QPolymatroid F E) : M.IsTrivial ↔ M.rk ⊤ = 0 :=
  ⟨fun h ↦ h ⊤, fun h V ↦ le_antisymm ((M.rk_le_top V).trans_eq h) (M.rk_nonneg V)⟩

/-- In a finite-dimensional ambient space `E`, a `q`-polymatroid is trivial if and only if
every `1`-dimensional subspace has rank `0`. -/
theorem isTrivial_iff_forall_finrank_eq_one [FiniteDimensional F E] (M : QPolymatroid F E) :
    M.IsTrivial ↔ ∀ V : Submodule F E, Module.finrank F V = 1 → M.rk V = 0 := by
  refine ⟨fun h V _ ↦ h V, fun h ↦ ?_⟩
  suffices ∀ n : ℕ, ∀ V : Submodule F E, Module.finrank F V = n → M.rk V = 0 from
    fun V ↦ this _ V rfl
  intro n
  induction n with
  | zero =>
    intro V hV
    rw [Submodule.finrank_eq_zero.mp hV, rk_bot]
  | succ n ih =>
    intro V hV
    have hVpos : 0 < Module.finrank F V := by omega
    obtain ⟨L, U, hL1, hdim, hsup, hinf⟩ := exists_line_compl_of_finrank_pos hVpos
    have hU : Module.finrank F U = n := by omega
    have hsub := M.rk_submod L U
    rw [hsup, hinf, rk_bot, add_zero, h L hL1, ih U hU, add_zero] at hsub
    exact le_antisymm hsub (M.rk_nonneg V)

/-- A positive rational `μ > 0` is a denominator of `M` if `μ * M.rk V ∈ ℕ` for every subspace
`V ≤ E`. -/
@[expose]
def IsDenominator (M : QPolymatroid F E) (μ : ℚ) : Prop :=
  0 < μ ∧ ∀ V : Submodule F E, ∃ k : ℕ, μ * M.rk V = k

/-- Definitional unfolding of `PaperLib.QPolymatroid.IsDenominator`. -/
lemma isDenominator_def (M : QPolymatroid F E) (μ : ℚ) :
    M.IsDenominator μ = (0 < μ ∧ ∀ V : Submodule F E, ∃ k : ℕ, μ * M.rk V = k) := rfl

/-- Characterization of `PaperLib.QPolymatroid.IsDenominator`. -/
@[grind =] lemma isDenominator_iff (M : QPolymatroid F E) (μ : ℚ) :
    M.IsDenominator μ ↔ 0 < μ ∧ ∀ V : Submodule F E, ∃ k : ℕ, μ * M.rk V = k := Iff.rfl

/-- Any denominator of a `q`-polymatroid is strictly positive. -/
lemma IsDenominator.pos {M : QPolymatroid F E} {μ : ℚ} (hμ : M.IsDenominator μ) : 0 < μ := hμ.1

/-- Positive integer multiples of a denominator are again denominators. -/
lemma IsDenominator.nsmul {M : QPolymatroid F E} {μ : ℚ} {k : ℕ} (hk : 0 < k)
    (hμ : M.IsDenominator μ) : M.IsDenominator (k * μ) := by
  refine ⟨mul_pos (Nat.cast_pos.mpr hk) hμ.1, fun V ↦ ?_⟩
  obtain ⟨m, hm⟩ := hμ.2 V
  exact ⟨k * m, by rw [mul_assoc, hm, Nat.cast_mul]⟩

/-- A `q`-polymatroid `M` is a `q`-matroid if the rank of every subspace is a natural number. -/
@[expose]
def IsQMatroid (M : QPolymatroid F E) : Prop := ∀ V : Submodule F E, ∃ k : ℕ, M.rk V = k

/-- Definitional unfolding of `PaperLib.QPolymatroid.IsQMatroid`. -/
lemma isQMatroid_def (M : QPolymatroid F E) :
    M.IsQMatroid = (∀ V : Submodule F E, ∃ k : ℕ, M.rk V = k) := rfl

/-- Characterization of `PaperLib.QPolymatroid.IsQMatroid`. -/
@[grind =] lemma isQMatroid_iff (M : QPolymatroid F E) :
    M.IsQMatroid ↔ ∀ V : Submodule F E, ∃ k : ℕ, M.rk V = k := Iff.rfl

/-- A `q`-polymatroid is a `q`-matroid if and only if `1` is a denominator for it. -/
theorem isQMatroid_iff_isDenominator_one (M : QPolymatroid F E) :
    M.IsQMatroid ↔ M.IsDenominator 1 := by
  simp [isQMatroid_iff, isDenominator_iff]

/-- Natural-number rank `(M.rk V).num.natAbs` of a subspace `V` in `M`. -/
@[expose] def natRk (M : QPolymatroid F E) (V : Submodule F E) : ℕ := (M.rk V).num.natAbs

/-- Definitional unfolding of `PaperLib.QPolymatroid.natRk`. -/
lemma natRk_def (M : QPolymatroid F E) (V : Submodule F E) :
    M.natRk V = (M.rk V).num.natAbs := rfl

/-- In a `q`-matroid, `M.natRk V` casts back to `M.rk V`. -/
lemma IsQMatroid.natCast_natRk {M : QPolymatroid F E} (hM : M.IsQMatroid) (V : Submodule F E) :
    (M.natRk V : ℚ) = M.rk V := by
  obtain ⟨k, hk⟩ := hM V
  have hnat : M.natRk V = k := by
    rw [natRk_def, hk, Rat.num_natCast, Int.natAbs_natCast]
  rw [hnat, hk]

/-- In a `q`-matroid, the natural-number rank of a finite-dimensional subspace `V` is at most
`Module.finrank F V`. -/
lemma IsQMatroid.natRk_le_finrank {M : QPolymatroid F E} (hM : M.IsQMatroid)
    (V : Submodule F E) [Module.Finite F V] : M.natRk V ≤ Module.finrank F V := by
  rw [← Nat.cast_le (α := ℚ), hM.natCast_natRk]
  exact M.rk_le_finrank V

/-- In a `q`-matroid, `M.natRk` is monotone with respect to subspace inclusion. -/
lemma IsQMatroid.natRk_mono {M : QPolymatroid F E} (hM : M.IsQMatroid) : Monotone M.natRk := by
  intro V W hVW
  rw [← Nat.cast_le (α := ℚ), hM.natCast_natRk, hM.natCast_natRk]
  exact M.rk_mono hVW

/-- In a `q`-matroid, `M.natRk` satisfies submodularity in `ℕ`. -/
lemma IsQMatroid.natRk_submod {M : QPolymatroid F E} (hM : M.IsQMatroid)
    (V W : Submodule F E) : M.natRk (V ⊔ W) + M.natRk (V ⊓ W) ≤ M.natRk V + M.natRk W := by
  rw [← Nat.cast_le (α := ℚ), Nat.cast_add, Nat.cast_add,
    hM.natCast_natRk, hM.natCast_natRk, hM.natCast_natRk, hM.natCast_natRk]
  exact M.rk_submod V W

end Core

/-- `PaperLib.QPolymatroid.zero F E` is trivial. -/
lemma isTrivial_zero (F E : Type*) [Field F] [AddCommGroup E] [Module F E] :
    (zero F E).IsTrivial := fun _ ↦ rfl

/-! ### 2. Denominator Bounds and Principal Denominators -/

section Denominators
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Any denominator of a nontrivial `q`-polymatroid on a finite-dimensional space satisfies
`1 ≤ μ`. -/
theorem one_le_of_isDenominator_of_not_isTrivial [FiniteDimensional F E] (M : QPolymatroid F E)
    (hM : ¬ M.IsTrivial) {μ : ℚ} (hμ : M.IsDenominator μ) : 1 ≤ μ := by
  have hex : ∃ V : Submodule F E, Module.finrank F V = 1 ∧ M.rk V ≠ 0 := by
    by_contra! hAll
    exact hM ((M.isTrivial_iff_forall_finrank_eq_one).mpr hAll)
  obtain ⟨V, hV1, hVrk⟩ := hex
  have hpos : 0 < M.rk V := lt_of_le_of_ne (M.rk_nonneg V) hVrk.symm
  obtain ⟨k, hk⟩ := hμ.2 V
  have hk_pos : 0 < k := Nat.cast_pos.mp (hk ▸ mul_pos hμ.1 hpos)
  have hk_ge_one : (1 : ℚ) ≤ k := by exact_mod_cast hk_pos
  have hle1 : M.rk V ≤ 1 := by simpa [hV1] using M.rk_le_finrank V
  calc
    (1 : ℚ) ≤ k := hk_ge_one
    _ = μ * M.rk V := hk.symm
    _ ≤ μ * 1 := mul_le_mul_of_nonneg_left hle1 hμ.1.le
    _ = μ := mul_one μ

section
omit [Field F] [AddCommGroup E] [Module F E]

/-- Counterexample showing that `1 ≤ μ` fails for trivial `q`-polymatroids: `1 / 2` is a
denominator of `PaperLib.QPolymatroid.zero F E` for any field `F` and vector space `E`. -/
theorem zero_isDenominator_half (F E : Type*) [Field F] [AddCommGroup E] [Module F E] :
    (zero F E).IsDenominator (1 / 2) := by
  refine ⟨by norm_num, fun V ↦ ⟨0, ?_⟩⟩
  simp

end

section FiniteField
variable [Finite F] [FiniteDimensional F E]

/-- Finiteness of the subspace lattice `Submodule F E` when `F` is finite and `E` is
finite-dimensional over `F`. -/
@[expose, instance_reducible] noncomputable def submoduleFintype : Fintype (Submodule F E) :=
  have _ : Finite E := Module.finite_of_finite (R := F)
  have _ : Finite (Submodule F E) :=
    Finite.of_injective (fun V : Submodule F E ↦ (V : Set E)) SetLike.coe_injective
  Fintype.ofFinite (Submodule F E)

/-- Least common multiple of the reduced denominators `(M.rk V).den` across all subspaces
`V ≤ E`. -/
@[expose] noncomputable def lcmDen (M : QPolymatroid F E) : ℕ :=
  let _ := submoduleFintype (F := F) (E := E)
  Finset.univ.lcm fun V : Submodule F E ↦ (M.rk V).den

/-- Greatest common divisor of the reduced numerators `(M.rk V).num.natAbs` across all subspaces
`V ≤ E`. -/
@[expose] noncomputable def gcdNum (M : QPolymatroid F E) : ℕ :=
  let _ := submoduleFintype (F := F) (E := E)
  Finset.univ.gcd fun V : Submodule F E ↦ (M.rk V).num.natAbs

/-- The least common multiple `M.lcmDen` of rank denominators is strictly positive. -/
lemma lcmDen_pos (M : QPolymatroid F E) : 0 < M.lcmDen := by
  let _ := submoduleFintype (F := F) (E := E)
  have hne : M.lcmDen ≠ 0 := by
    rw [lcmDen, Finset.lcm_ne_zero_iff]
    intro V _
    exact (M.rk V).den_ne_zero
  exact Nat.pos_of_ne_zero hne

/-- For a nontrivial `q`-polymatroid, `M.gcdNum` is strictly positive. -/
lemma gcdNum_pos (M : QPolymatroid F E) (hM : ¬ M.IsTrivial) : 0 < M.gcdNum := by
  let _ := submoduleFintype (F := F) (E := E)
  have hex : ∃ V : Submodule F E, M.rk V ≠ 0 := by
    by_contra! hAll
    exact hM hAll
  obtain ⟨V, hV⟩ := hex
  have hnum_ne : (M.rk V).num.natAbs ≠ 0 := by
    intro h0
    apply hV
    exact Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp h0)
  have hne : M.gcdNum ≠ 0 := by
    rw [gcdNum, Finset.gcd_ne_zero_iff]
    exact ⟨V, Finset.mem_univ V, hnum_ne⟩
  exact Nat.pos_of_ne_zero hne

/-- The principal denominator of `M`, defined as `1` if `M` is trivial and
`M.lcmDen / M.gcdNum` otherwise. -/
@[expose] noncomputable def principalDenominator (M : QPolymatroid F E) : ℚ := by
  classical
  exact if M.IsTrivial then 1 else (M.lcmDen : ℚ) / (M.gcdNum : ℚ)

/-- On a trivial `q`-polymatroid, the principal denominator equals `1`. -/
lemma principalDenominator_of_isTrivial (M : QPolymatroid F E) (hM : M.IsTrivial) :
    M.principalDenominator = 1 := by
  rw [principalDenominator]
  split_ifs
  rfl

/-- On a nontrivial `q`-polymatroid, the principal denominator equals `M.lcmDen / M.gcdNum`. -/
lemma principalDenominator_of_not_isTrivial (M : QPolymatroid F E) (hM : ¬ M.IsTrivial) :
    M.principalDenominator = (M.lcmDen : ℚ) / (M.gcdNum : ℚ) := by
  rw [principalDenominator]
  split_ifs
  rfl

/-- The principal denominator of any `q`-polymatroid is strictly positive. -/
lemma principalDenominator_pos (M : QPolymatroid F E) : 0 < M.principalDenominator := by
  by_cases hM : M.IsTrivial
  · rw [M.principalDenominator_of_isTrivial hM]
    exact zero_lt_one
  · rw [M.principalDenominator_of_not_isTrivial hM]
    exact div_pos (Nat.cast_pos.mpr M.lcmDen_pos) (Nat.cast_pos.mpr (M.gcdNum_pos hM))

private lemma rat_eq_natAbs_div_den {q : ℚ} (hq : 0 ≤ q) :
    q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
  have hcast : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  rw [hcast, q.num_div_den]

/-- The principal denominator of `M` is indeed a denominator of `M`. -/
theorem isDenominator_principalDenominator (M : QPolymatroid F E) :
    M.IsDenominator M.principalDenominator := by
  by_cases hM : M.IsTrivial
  · rw [M.principalDenominator_of_isTrivial hM]
    refine ⟨zero_lt_one, fun V ↦ ⟨0, ?_⟩⟩
    rw [hM V, mul_zero, Nat.cast_zero]
  · let _ := submoduleFintype (F := F) (E := E)
    rw [M.principalDenominator_of_not_isTrivial hM]
    refine ⟨div_pos (Nat.cast_pos.mpr M.lcmDen_pos) (Nat.cast_pos.mpr (M.gcdNum_pos hM)), ?_⟩
    intro V
    have hd_dvd : (M.rk V).den ∣ M.lcmDen :=
      Finset.dvd_lcm (f := fun W : Submodule F E ↦ (M.rk W).den) (Finset.mem_univ V)
    have hg_dvd : M.gcdNum ∣ (M.rk V).num.natAbs :=
      Finset.gcd_dvd (f := fun W : Submodule F E ↦ (M.rk W).num.natAbs) (Finset.mem_univ V)
    let q := M.lcmDen / (M.rk V).den
    let p := (M.rk V).num.natAbs / M.gcdNum
    have hL : M.lcmDen = (M.rk V).den * q := (Nat.mul_div_cancel' hd_dvd).symm
    have hN : (M.rk V).num.natAbs = M.gcdNum * p := (Nat.mul_div_cancel' hg_dvd).symm
    have hG_ne : (M.gcdNum : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (M.gcdNum_pos hM).ne'
    have hD_ne : ((M.rk V).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (M.rk V).den_ne_zero
    refine ⟨q * p, ?_⟩
    rw [rat_eq_natAbs_div_den (M.rk_nonneg V), hL, hN]
    push_cast
    field_simp [hG_ne, hD_ne]

/-- Every denominator of a nontrivial `q`-polymatroid is a positive integer multiple of its
principal denominator. -/
theorem isDenominator_iff_exists_nat_mul (M : QPolymatroid F E) (hM : ¬ M.IsTrivial) (μ : ℚ) :
    M.IsDenominator μ ↔ ∃ k : ℕ, 0 < k ∧ μ = k * M.principalDenominator := by
  refine ⟨fun hμ ↦ ?_, ?_⟩
  · let _ := submoduleFintype (F := F) (E := E)
    let a := μ.num.natAbs
    let b := μ.den
    have ha_pos : 0 < a := Int.natAbs_pos.mpr (Rat.num_pos.mpr hμ.1).ne'
    have hb_pos : 0 < b := μ.den_pos
    have hμ_eq : μ = (a : ℚ) / (b : ℚ) := rat_eq_natAbs_div_den hμ.1.le
    have hab_cop : a.Coprime b := μ.reduced
    have hdiv : ∀ V : Submodule F E, (M.rk V).den ∣ a ∧ b ∣ (M.rk V).num.natAbs := by
      intro V
      obtain ⟨k, hk⟩ := hμ.2 V
      rw [hμ_eq, rat_eq_natAbs_div_den (M.rk_nonneg V)] at hk
      have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
      have hd_ne : ((M.rk V).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (M.rk V).den_ne_zero
      have hmul : (a : ℚ) * ((M.rk V).num.natAbs : ℚ) =
          (k : ℚ) * ((b : ℚ) * ((M.rk V).den : ℚ)) := by
        field_simp [hb_ne, hd_ne] at hk
        linarith
      have hnat : a * (M.rk V).num.natAbs = k * (b * (M.rk V).den) := by
        exact_mod_cast hmul
      refine ⟨?_, ?_⟩
      · have hd_dvd : (M.rk V).den ∣ a * (M.rk V).num.natAbs := ⟨k * b, by linarith⟩
        exact (M.rk V).reduced.symm.dvd_of_dvd_mul_right hd_dvd
      · have hb_dvd : b ∣ a * (M.rk V).num.natAbs := ⟨k * (M.rk V).den, by linarith⟩
        exact hab_cop.symm.dvd_of_dvd_mul_left hb_dvd
    have hL_dvd : M.lcmDen ∣ a :=
      Finset.lcm_dvd fun V _ ↦ (hdiv V).1
    have hb_dvd_G : b ∣ M.gcdNum :=
      Finset.dvd_gcd fun V _ ↦ (hdiv V).2
    let u := a / M.lcmDen
    let v := M.gcdNum / b
    have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd ha_pos hL_dvd) M.lcmDen_pos
    have hv_pos : 0 < v := Nat.div_pos (Nat.le_of_dvd (M.gcdNum_pos hM) hb_dvd_G) hb_pos
    have ha_eq : a = M.lcmDen * u := (Nat.mul_div_cancel' hL_dvd).symm
    have hG_eq : M.gcdNum = b * v := (Nat.mul_div_cancel' hb_dvd_G).symm
    refine ⟨u * v, Nat.mul_pos hu_pos hv_pos, ?_⟩
    rw [M.principalDenominator_of_not_isTrivial hM, hμ_eq, ha_eq, hG_eq]
    have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
    push_cast
    field_simp [hb_ne, hv_ne]
  · rintro ⟨k, hk, rfl⟩
    exact M.isDenominator_principalDenominator.nsmul hk

/-- The principal denominator is the minimum among all denominators of a nontrivial
`q`-polymatroid. -/
theorem principalDenominator_le_of_isDenominator (M : QPolymatroid F E) (hM : ¬ M.IsTrivial)
    {μ : ℚ} (hμ : M.IsDenominator μ) : M.principalDenominator ≤ μ := by
  obtain ⟨k, hk, rfl⟩ := (M.isDenominator_iff_exists_nat_mul hM μ).mp hμ
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
  calc
    M.principalDenominator = 1 * M.principalDenominator := (one_mul _).symm
    _ ≤ k * M.principalDenominator :=
      mul_le_mul_of_nonneg_right hk1 M.principalDenominator_pos.le

/-- A `q`-polymatroid over a finite field on a finite-dimensional space is a `q`-matroid if and
only if its principal denominator equals `1`. -/
theorem isQMatroid_iff_principalDenominator_eq_one (M : QPolymatroid F E) :
    M.IsQMatroid ↔ M.principalDenominator = 1 := by
  by_cases hM : M.IsTrivial
  · rw [M.principalDenominator_of_isTrivial hM]
    exact iff_of_true (fun V ↦ ⟨0, by simp [hM V]⟩) rfl
  · refine ⟨fun hQ ↦ ?_, fun h1 ↦ ?_⟩
    · have h1 : M.IsDenominator 1 := (M.isQMatroid_iff_isDenominator_one).mp hQ
      exact le_antisymm (M.principalDenominator_le_of_isDenominator hM h1)
        (M.one_le_of_isDenominator_of_not_isTrivial hM M.isDenominator_principalDenominator)
    · rw [M.isQMatroid_iff_isDenominator_one, ← h1]
      exact M.isDenominator_principalDenominator

end FiniteField

end Denominators

/-! ### 3. Uniform `q`-Matroids -/

section UniformExplicit

/-- The uniform `q`-matroid of rank `k` on `E`, with `rk V = min k (Module.finrank F V)`. -/
@[expose] noncomputable def uniform (F E : Type*) [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (k : ℕ) : QPolymatroid F E where
  rk V := (min k (Module.finrank F V) : ℚ)
  rk_nonneg _ := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rk_le_finrank' _ _ := min_le_right _ _
  rk_mono' _ _ hVW :=
    min_le_min_left (k : ℚ) ((Nat.cast_le (α := ℚ)).mpr (Submodule.finrank_mono hVW))
  rk_submod' V W := by
    rw [← Nat.cast_min, ← Nat.cast_min, ← Nat.cast_min, ← Nat.cast_min]
    norm_cast
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq V W
    have hinfV := Submodule.finrank_mono (s := V ⊓ W) (t := V) inf_le_left
    have hinfW := Submodule.finrank_mono (s := V ⊓ W) (t := W) inf_le_right
    simp only [Nat.min_def]
    split_ifs <;> omega

/-- Every uniform `q`-polymatroid is a `q`-matroid. -/
lemma uniform_isQMatroid (F E : Type*) [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (k : ℕ) : (uniform F E k).IsQMatroid :=
  fun V ↦ ⟨min k (Module.finrank F V), (Nat.cast_min k (Module.finrank F V)).symm⟩

end UniformExplicit

section Uniform
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Evaluation of the rank function of the uniform `q`-matroid `uniform F E k`. -/
@[simp] lemma uniform_rk (k : ℕ) (V : Submodule F E) :
    (uniform F E k).rk V = (min k (Module.finrank F V) : ℚ) := rfl

/-- When `k ≤ Module.finrank F E`, the total rank of `uniform F E k` equals `k`. -/
lemma uniform_rank {k : ℕ} (hk : k ≤ Module.finrank F E) :
    (uniform F E k).rank = k := by
  rw [rank_def, uniform_rk, finrank_top, min_eq_left ((Nat.cast_le (α := ℚ)).mpr hk)]

end Uniform

/-! ### 4. Span Invariance of Zero-Marginal-Rank Extensions -/

section SpanInvariance
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- If adjoining `X` and `Y` separately to `V` leaves the rank unchanged, then adjoining `X ⊔ Y`
also leaves the rank unchanged. -/
theorem rk_sup_sup_eq (M : QPolymatroid F E) {V X Y : Submodule F E}
    (hX : M.rk (V ⊔ X) = M.rk V) (hY : M.rk (V ⊔ Y) = M.rk V) :
    M.rk (V ⊔ X ⊔ Y) = M.rk V := by
  have hsup : (V ⊔ X) ⊔ (V ⊔ Y) = V ⊔ X ⊔ Y := by
    calc
      (V ⊔ X) ⊔ (V ⊔ Y) = (V ⊔ V) ⊔ X ⊔ Y := by ac_rfl
      _ = V ⊔ X ⊔ Y := by rw [sup_idem]
  have hinf : V ≤ (V ⊔ X) ⊓ (V ⊔ Y) := le_inf le_sup_left le_sup_left
  have h1 := M.rk_submod (V ⊔ X) (V ⊔ Y)
  rw [hsup, hX, hY] at h1
  have h2 : M.rk V ≤ M.rk ((V ⊔ X) ⊓ (V ⊔ Y)) := M.rk_mono hinf
  have h3 : M.rk V ≤ M.rk (V ⊔ X ⊔ Y) := M.rk_mono (le_sup_left.trans le_sup_left)
  linarith

private lemma rk_sup_span_finset_eq (M : QPolymatroid F E) (V : Submodule F E) (s : Finset E)
    (h : ∀ x ∈ s, M.rk (V ⊔ Submodule.span F {x}) = M.rk V) :
    M.rk (V ⊔ Submodule.span F (s : Set E)) = M.rk V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    have hspan : Submodule.span F ((insert a s : Finset E) : Set E) =
        Submodule.span F s ⊔ Submodule.span F {a} := by
      rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, Submodule.span_union]
    rw [hspan, ← sup_assoc]
    exact M.rk_sup_sup_eq (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))
      (h a (Finset.mem_insert_self a s))

/-- In a finite-dimensional ambient space `E`, if adjoining the `1`-dimensional span of every
vector `x ∈ W` to `V` leaves the rank unchanged, then `M.rk (V ⊔ W) = M.rk V`. -/
theorem rk_sup_eq_of_forall_mem [FiniteDimensional F E] (M : QPolymatroid F E)
    {V W : Submodule F E} (h : ∀ x ∈ W, M.rk (V ⊔ Submodule.span F {x}) = M.rk V) :
    M.rk (V ⊔ W) = M.rk V := by
  have hFinW : FiniteDimensional F W := FiniteDimensional.finiteDimensional_submodule W
  have hW_fg : W.FG := by
    have htop := (Module.Finite.fg_top (R := F) (M := W)).map W.subtype
    rwa [Submodule.map_subtype_top] at htop
  obtain ⟨s, hs⟩ := hW_fg
  rw [← hs]
  refine rk_sup_span_finset_eq M V s fun x hx ↦ h x ?_
  rw [← hs]
  exact Submodule.subset_span (Finset.mem_coe.mpr hx)

end SpanInvariance

/-! ### 5. Equivalences, Scaling Equivalences, and Exact `q`-Polymatroids -/

section EquivAndExact
variable {F : Type*} [Field F]

/-- Linear rank-preserving equivalence between two `q`-polymatroids over the same field `F`. -/
structure Equiv {E₁ E₂ : Type*} [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
    (M₁ : QPolymatroid F E₁) (M₂ : QPolymatroid F E₂) where
  /-- Underlying `F`-linear isomorphism between the ambient vector spaces. -/
  toLinearEquiv : E₁ ≃ₗ[F] E₂
  /-- Rank invariance under pushing subspaces forward along `toLinearEquiv`. -/
  rk_map' : ∀ V : Submodule F E₁, M₂.rk (V.map toLinearEquiv.toLinearMap) = M₁.rk V

/-- Linear equivalence up to a positive rational scaling factor between two `q`-polymatroids. -/
structure ScalingEquiv {E₁ E₂ : Type*} [AddCommGroup E₁] [Module F E₁]
    [AddCommGroup E₂] [Module F E₂] (M₁ : QPolymatroid F E₁) (M₂ : QPolymatroid F E₂) where
  /-- Underlying `F`-linear isomorphism between the ambient vector spaces. -/
  toLinearEquiv : E₁ ≃ₗ[F] E₂
  /-- Positive rational scaling factor relating the two rank functions. -/
  factor : ℚ
  /-- Positivity of the scaling factor. -/
  factor_pos : 0 < factor
  /-- Scaled rank preservation under pushing subspaces forward along `toLinearEquiv`. -/
  rk_map' : ∀ V : Submodule F E₁, M₂.rk (V.map toLinearEquiv.toLinearMap) = factor * M₁.rk V

section EquivAPI
variable {E E₁ E₂ E₃ : Type*} [AddCommGroup E] [Module F E]
  [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂] [AddCommGroup E₃] [Module F E₃]
  {M : QPolymatroid F E} {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂} {M₃ : QPolymatroid F E₃}

/-- Extensionality for `PaperLib.QPolymatroid.Equiv`: equality on underlying linear maps. -/
@[ext] theorem Equiv.ext {e₁ e₂ : Equiv M₁ M₂}
    (h : ∀ x, e₁.toLinearEquiv x = e₂.toLinearEquiv x) : e₁ = e₂ := by
  cases e₁; cases e₂; congr; exact LinearEquiv.ext h

/-- Identity equivalence on a `q`-polymatroid. -/
@[expose]
def Equiv.refl (M : QPolymatroid F E) : Equiv M M where
  toLinearEquiv := LinearEquiv.refl F E
  rk_map' V := by simp

private lemma map_symm_map_linearEquiv (e : E₁ ≃ₗ[F] E₂) (W : Submodule F E₂) :
    (W.map e.symm.toLinearMap).map e.toLinearMap = W := by
  rw [← Submodule.map_comp]
  have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    ext x
    simp
  rw [hcomp, Submodule.map_id]

private lemma map_trans_linearEquiv (e₁ : E₁ ≃ₗ[F] E₂) (e₂ : E₂ ≃ₗ[F] E₃) (V : Submodule F E₁) :
    V.map (e₁.trans e₂).toLinearMap = (V.map e₁.toLinearMap).map e₂.toLinearMap := by
  rw [← Submodule.map_comp]
  rfl

/-- Inverse of a `q`-polymatroid equivalence. -/
@[expose]
def Equiv.symm (e : Equiv M₁ M₂) : Equiv M₂ M₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  rk_map' W := by
    rw [← e.rk_map' (W.map e.toLinearEquiv.symm.toLinearMap),
      map_symm_map_linearEquiv e.toLinearEquiv W]

/-- Composition of two `q`-polymatroid equivalences. -/
@[expose]
def Equiv.trans (e₁ : Equiv M₁ M₂) (e₂ : Equiv M₂ M₃) : Equiv M₁ M₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  rk_map' V := by
    rw [map_trans_linearEquiv e₁.toLinearEquiv e₂.toLinearEquiv V, e₂.rk_map', e₁.rk_map']

/-- Forward rank preservation along a `q`-polymatroid equivalence. -/
@[simp] lemma Equiv.rk_map (e : Equiv M₁ M₂) (V : Submodule F E₁) :
    M₂.rk (V.map e.toLinearEquiv.toLinearMap) = M₁.rk V :=
  e.rk_map' V

/-- Inverse rank preservation along a `q`-polymatroid equivalence. -/
@[simp] lemma Equiv.rk_symm_map (e : Equiv M₁ M₂) (W : Submodule F E₂) :
    M₁.rk (W.map e.toLinearEquiv.symm.toLinearMap) = M₂.rk W :=
  e.symm.rk_map W

/-- Equivalent `q`-polymatroids agree on being `q`-matroids. -/
theorem Equiv.isQMatroid_iff (e : Equiv M₁ M₂) : M₁.IsQMatroid ↔ M₂.IsQMatroid := by
  refine ⟨fun h₁ W ↦ ?_, fun h₂ V ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h₁ (W.map e.toLinearEquiv.symm.toLinearMap)
    exact ⟨k, by rw [← e.rk_symm_map W, hk]⟩
  · obtain ⟨k, hk⟩ := h₂ (V.map e.toLinearEquiv.toLinearMap)
    exact ⟨k, by rw [← e.rk_map V, hk]⟩

/-- Equivalent `q`-polymatroids share the exact same denominators. -/
theorem Equiv.isDenominator_iff (e : Equiv M₁ M₂) (μ : ℚ) :
    M₁.IsDenominator μ ↔ M₂.IsDenominator μ := by
  refine ⟨fun h₁ ↦ ⟨h₁.1, fun W ↦ ?_⟩, fun h₂ ↦ ⟨h₂.1, fun V ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := h₁.2 (W.map e.toLinearEquiv.symm.toLinearMap)
    exact ⟨k, by rw [← e.rk_symm_map W, hk]⟩
  · obtain ⟨k, hk⟩ := h₂.2 (V.map e.toLinearEquiv.toLinearMap)
    exact ⟨k, by rw [← e.rk_map V, hk]⟩

/-- Propositional equivalence of two `q`-polymatroids over `F`. -/
@[expose]
def IsEquiv (M₁ : QPolymatroid F E₁) (M₂ : QPolymatroid F E₂) : Prop :=
  Nonempty (Equiv M₁ M₂)

/-- Definitional unfolding of `PaperLib.QPolymatroid.IsEquiv`. -/
lemma isEquiv_def (M₁ : QPolymatroid F E₁) (M₂ : QPolymatroid F E₂) :
    IsEquiv M₁ M₂ ↔ Nonempty (Equiv M₁ M₂) := Iff.rfl

/-- Reflexivity of `PaperLib.QPolymatroid.IsEquiv`. -/
@[refl] lemma isEquiv_refl (M : QPolymatroid F E) : IsEquiv M M := ⟨Equiv.refl M⟩

/-- Symmetry of `PaperLib.QPolymatroid.IsEquiv`. -/
@[symm] lemma IsEquiv.symm (h : IsEquiv M₁ M₂) : IsEquiv M₂ M₁ := h.map Equiv.symm

/-- Transitivity of `PaperLib.QPolymatroid.IsEquiv`. -/
@[trans] lemma IsEquiv.trans (h₁ : IsEquiv M₁ M₂) (h₂ : IsEquiv M₂ M₃) : IsEquiv M₁ M₃ :=
  Nonempty.map2 Equiv.trans h₁ h₂

/-- Equivalent `q`-polymatroids agree on being `q`-matroids. -/
theorem IsEquiv.isQMatroid_iff (h : IsEquiv M₁ M₂) : M₁.IsQMatroid ↔ M₂.IsQMatroid :=
  let ⟨e⟩ := h; e.isQMatroid_iff

/-- Extensionality for `PaperLib.QPolymatroid.ScalingEquiv`: equality of linear map and scaling
factor. -/
@[ext] theorem ScalingEquiv.ext {e₁ e₂ : ScalingEquiv M₁ M₂}
    (hlin : ∀ x, e₁.toLinearEquiv x = e₂.toLinearEquiv x) (hfac : e₁.factor = e₂.factor) :
    e₁ = e₂ := by
  cases e₁; cases e₂; congr; exact LinearEquiv.ext hlin

/-- Identity scaling equivalence on a `q`-polymatroid (with factor `1`). -/
@[expose]
def ScalingEquiv.refl (M : QPolymatroid F E) : ScalingEquiv M M where
  toLinearEquiv := LinearEquiv.refl F E
  factor := 1
  factor_pos := zero_lt_one
  rk_map' V := by simp

/-- Inverse of a scaling equivalence, inverting both the linear equivalence and the factor. -/
@[expose]
def ScalingEquiv.symm (e : ScalingEquiv M₁ M₂) : ScalingEquiv M₂ M₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  factor := e.factor⁻¹
  factor_pos := inv_pos.mpr e.factor_pos
  rk_map' W := by
    have h := e.rk_map' (W.map e.toLinearEquiv.symm.toLinearMap)
    rw [map_symm_map_linearEquiv e.toLinearEquiv W] at h
    have hne : e.factor ≠ 0 := e.factor_pos.ne'
    calc
      M₁.rk (W.map e.toLinearEquiv.symm.toLinearMap)
          = e.factor⁻¹ * (e.factor * M₁.rk (W.map e.toLinearEquiv.symm.toLinearMap)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = e.factor⁻¹ * M₂.rk W := by rw [h]

/-- Composition of two scaling equivalences, multiplying their scaling factors. -/
@[expose]
def ScalingEquiv.trans (e₁ : ScalingEquiv M₁ M₂) (e₂ : ScalingEquiv M₂ M₃) :
    ScalingEquiv M₁ M₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  factor := e₂.factor * e₁.factor
  factor_pos := mul_pos e₂.factor_pos e₁.factor_pos
  rk_map' V := by
    rw [map_trans_linearEquiv e₁.toLinearEquiv e₂.toLinearEquiv V,
      e₂.rk_map', e₁.rk_map', mul_assoc]

/-- Forward rank scaling along a `PaperLib.QPolymatroid.ScalingEquiv`. -/
@[simp] lemma ScalingEquiv.rk_map (e : ScalingEquiv M₁ M₂) (V : Submodule F E₁) :
    M₂.rk (V.map e.toLinearEquiv.toLinearMap) = e.factor * M₁.rk V :=
  e.rk_map' V

/-- Inverse rank scaling along a `PaperLib.QPolymatroid.ScalingEquiv`. -/
@[simp] lemma ScalingEquiv.rk_symm_map (e : ScalingEquiv M₁ M₂) (W : Submodule F E₂) :
    M₁.rk (W.map e.toLinearEquiv.symm.toLinearMap) = e.factor⁻¹ * M₂.rk W :=
  e.symm.rk_map W

/-- Propositional scaling equivalence of two `q`-polymatroids over `F`. -/
@[expose]
def IsScalingEquiv (M₁ : QPolymatroid F E₁) (M₂ : QPolymatroid F E₂) : Prop :=
  Nonempty (ScalingEquiv M₁ M₂)

/-- Definitional unfolding of `PaperLib.QPolymatroid.IsScalingEquiv`. -/
lemma isScalingEquiv_def (M₁ : QPolymatroid F E₁) (M₂ : QPolymatroid F E₂) :
    IsScalingEquiv M₁ M₂ ↔ Nonempty (ScalingEquiv M₁ M₂) := Iff.rfl

/-- Reflexivity of `PaperLib.QPolymatroid.IsScalingEquiv`. -/
@[refl] lemma IsScalingEquiv.refl (M : QPolymatroid F E) : IsScalingEquiv M M :=
  ⟨ScalingEquiv.refl M⟩

/-- Symmetry of `PaperLib.QPolymatroid.IsScalingEquiv`. -/
@[symm] lemma IsScalingEquiv.symm (h : IsScalingEquiv M₁ M₂) : IsScalingEquiv M₂ M₁ :=
  h.map ScalingEquiv.symm

/-- Transitivity of `PaperLib.QPolymatroid.IsScalingEquiv`. -/
@[trans] lemma IsScalingEquiv.trans (h₁ : IsScalingEquiv M₁ M₂) (h₂ : IsScalingEquiv M₂ M₃) :
    IsScalingEquiv M₁ M₃ :=
  Nonempty.map2 ScalingEquiv.trans h₁ h₂

end EquivAPI

section Exact
variable {E : Type*} [AddCommGroup E] [Module F E]

/-- A `q`-polymatroid `M` is exact if there exists a finite-dimensional nonzero subspace `V ≤ E`
achieving the dimension upper bound `M.rk V = Module.finrank F V`. -/
@[expose]
def IsExact (M : QPolymatroid F E) : Prop :=
  ∃ V : Submodule F E, Module.Finite F V ∧ V ≠ ⊥ ∧ M.rk V = Module.finrank F V

/-- Definitional unfolding of `PaperLib.QPolymatroid.IsExact`. -/
lemma isExact_def (M : QPolymatroid F E) :
    M.IsExact =
      (∃ V : Submodule F E, Module.Finite F V ∧ V ≠ ⊥ ∧ M.rk V = Module.finrank F V) := rfl

/-- Characterization of `PaperLib.QPolymatroid.IsExact`. -/
@[grind =] lemma isExact_iff (M : QPolymatroid F E) :
    M.IsExact ↔ ∃ V : Submodule F E, Module.Finite F V ∧ V ≠ ⊥ ∧ M.rk V = Module.finrank F V :=
  Iff.rfl

/-- Every nontrivial `q`-matroid on a finite-dimensional space is exact. -/
theorem IsQMatroid.isExact_of_not_isTrivial [FiniteDimensional F E] {M : QPolymatroid F E}
    (hQ : M.IsQMatroid) (hM : ¬ M.IsTrivial) : M.IsExact := by
  classical
  have hEx : ∃ n : ℕ, ∃ V : Submodule F E, Module.finrank F V = n ∧ M.rk V ≠ 0 := by
    by_contra! hAll
    exact hM fun V ↦ hAll (Module.finrank F V) V rfl
  obtain ⟨V₀, hV₀_dim, hV₀_rk⟩ := Nat.find_spec hEx
  have hV₀_pos : 0 < M.rk V₀ := lt_of_le_of_ne (M.rk_nonneg V₀) hV₀_rk.symm
  have hn₀_pos : 0 < Nat.find hEx := by
    have hle : M.rk V₀ ≤ (Nat.find hEx : ℚ) := by
      rw [← hV₀_dim]
      exact M.rk_le_finrank V₀
    exact Nat.cast_pos.mp (hV₀_pos.trans_le hle)
  have hn₀_eq_one : Nat.find hEx = 1 := by
    by_contra! hne
    have hgt : 1 < Nat.find hEx := lt_of_le_of_ne hn₀_pos (Ne.symm hne)
    have hV₀_dim_pos : 0 < Module.finrank F V₀ := by omega
    obtain ⟨L, U, hL1, hdim, hsup, hinf⟩ := exists_line_compl_of_finrank_pos hV₀_dim_pos
    have hL_rk : M.rk L = 0 := by
      by_contra hL0
      exact Nat.find_min hEx (hL1.symm ▸ hgt) ⟨L, rfl, hL0⟩
    have hU_lt : Module.finrank F U < Nat.find hEx := by omega
    have hU_rk : M.rk U = 0 := by
      by_contra hU0
      exact Nat.find_min hEx hU_lt ⟨U, rfl, hU0⟩
    have hsub := M.rk_submod L U
    rw [hsup, hinf, rk_bot, add_zero, hL_rk, hU_rk, add_zero] at hsub
    exact hV₀_pos.not_ge hsub
  obtain ⟨k, hk⟩ := hQ V₀
  have hk_pos : 0 < k := Nat.cast_pos.mp (hk ▸ hV₀_pos)
  have hk_le : k ≤ 1 := by
    have hle : (k : ℚ) ≤ (1 : ℕ) := by
      calc
        (k : ℚ) = M.rk V₀ := hk.symm
        _ ≤ Module.finrank F V₀ := M.rk_le_finrank V₀
        _ = (1 : ℕ) := by rw [hV₀_dim, hn₀_eq_one]
    exact Nat.cast_le.mp hle
  have hk1 : k = 1 := by omega
  have hV₀_ne : V₀ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hV₀_dim
    omega
  exact ⟨V₀, inferInstance, hV₀_ne, by rw [hk, hk1, hV₀_dim, hn₀_eq_one]⟩

/-- In a finite-dimensional ambient space `E`, a `q`-polymatroid is exact if and only if some
`1`-dimensional subspace has rank `1`. -/
theorem isExact_iff_exists_finrank_eq_one [FiniteDimensional F E] (M : QPolymatroid F E) :
    M.IsExact ↔ ∃ V : Submodule F E, Module.finrank F V = 1 ∧ M.rk V = 1 := by
  refine ⟨fun ⟨V, _, hVne, hVrk⟩ ↦ ?_, fun ⟨V, hV1, hVrk⟩ ↦ ?_⟩
  · have hFinV : FiniteDimensional F V := FiniteDimensional.finiteDimensional_submodule V
    have hVpos : 0 < Module.finrank F V := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      exact hVne (Submodule.finrank_eq_zero.mp h0)
    obtain ⟨L, U, hL1, hdim, hsup, hinf⟩ := exists_line_compl_of_finrank_pos hVpos
    have hsub := M.rk_submod L U
    rw [hsup, hinf, rk_bot, add_zero, hVrk] at hsub
    have hL_le : M.rk L ≤ Module.finrank F L := M.rk_le_finrank L
    have hU_le : M.rk U ≤ Module.finrank F U := M.rk_le_finrank U
    have hdim_rat : (Module.finrank F L : ℚ) + (Module.finrank F U : ℚ) =
        (Module.finrank F V : ℚ) := by exact_mod_cast hdim
    have hL_eq : M.rk L = Module.finrank F L := by linarith
    refine ⟨L, hL1, ?_⟩
    rw [hL_eq, hL1, Nat.cast_one]
  · have hVne : V ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hV1
      omega
    exact ⟨V, inferInstance, hVne, by rw [hVrk, hV1, Nat.cast_one]⟩

/-- Any denominator of an exact `q`-polymatroid on a finite-dimensional space is a natural
number. -/
theorem IsExact.nat_of_isDenominator [FiniteDimensional F E] {M : QPolymatroid F E}
    (hEx : M.IsExact) {μ : ℚ} (hμ : M.IsDenominator μ) : ∃ k : ℕ, μ = k := by
  obtain ⟨V, _, hVrk⟩ := (M.isExact_iff_exists_finrank_eq_one).mp hEx
  obtain ⟨k, hk⟩ := hμ.2 V
  exact ⟨k, by simpa [hVrk] using hk⟩

private def scale (M : QPolymatroid F E) (c : ℚ) (hc0 : 0 ≤ c)
    (hcle : ∀ V : Submodule F E, Module.Finite F V → c * M.rk V ≤ Module.finrank F V) :
    QPolymatroid F E where
  rk V := c * M.rk V
  rk_nonneg V := mul_nonneg hc0 (M.rk_nonneg V)
  rk_le_finrank' := hcle
  rk_mono' _ _ hVW := mul_le_mul_of_nonneg_left (M.rk_mono hVW) hc0
  rk_submod' V W := by
    calc
      c * M.rk (V ⊔ W) + c * M.rk (V ⊓ W)
          = c * (M.rk (V ⊔ W) + M.rk (V ⊓ W)) := (mul_add _ _ _).symm
      _ ≤ c * (M.rk V + M.rk W) := mul_le_mul_of_nonneg_left (M.rk_submod V W) hc0
      _ = c * M.rk V + c * M.rk W := mul_add _ _ _

/-- Every nontrivial `q`-polymatroid over a finite field on a finite-dimensional space is
scaling-equivalent to an exact `q`-polymatroid. -/
theorem exists_isExact_isScalingEquiv [Finite F] [FiniteDimensional F E] (M : QPolymatroid F E)
    (hM : ¬ M.IsTrivial) : ∃ M' : QPolymatroid F E, M'.IsExact ∧ M.IsScalingEquiv M' := by
  classical
  let _ := submoduleFintype (F := F) (E := E)
  let S : Finset (Submodule F E) := Finset.univ.filter fun V ↦ M.rk V ≠ 0
  have hS : S.Nonempty := by
    have hex : ∃ V : Submodule F E, M.rk V ≠ 0 := by
      by_contra! hAll
      exact hM hAll
    obtain ⟨V, hV⟩ := hex
    exact ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_univ V, hV⟩⟩
  let f : Submodule F E → ℚ := fun V ↦ (Module.finrank F V : ℚ) / M.rk V
  let T : Finset ℚ := S.image f
  have hT : T.Nonempty := hS.image f
  let c : ℚ := T.min' hT
  have hc_mem : c ∈ T := Finset.min'_mem T hT
  obtain ⟨V₀, hV₀S, hV₀c⟩ := Finset.mem_image.mp hc_mem
  have hV₀_rk_ne : M.rk V₀ ≠ 0 := (Finset.mem_filter.mp hV₀S).2
  have hV₀_rk_pos : 0 < M.rk V₀ := lt_of_le_of_ne (M.rk_nonneg V₀) hV₀_rk_ne.symm
  have hV₀_dim_pos : 0 < Module.finrank F V₀ := by
    exact_mod_cast hV₀_rk_pos.trans_le (M.rk_le_finrank V₀)
  have hV₀_ne : V₀ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hV₀_dim_pos
    omega
  have hc_pos : 0 < c := by
    rw [← hV₀c]
    exact div_pos (Nat.cast_pos.mpr hV₀_dim_pos) hV₀_rk_pos
  have hcle : ∀ V : Submodule F E, Module.Finite F V → c * M.rk V ≤ Module.finrank F V := by
    intro V _
    by_cases hV : M.rk V = 0
    · simp [hV]
    · have hVS : V ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ V, hV⟩
      have hle : c ≤ f V := Finset.min'_le T (f V) (Finset.mem_image_of_mem f hVS)
      have hV_pos : 0 < M.rk V := lt_of_le_of_ne (M.rk_nonneg V) (Ne.symm hV)
      exact (le_div_iff₀ hV_pos).mp hle
  let M' : QPolymatroid F E := scale M c hc_pos.le hcle
  have hV₀_eq : M'.rk V₀ = Module.finrank F V₀ := by
    change c * M.rk V₀ = Module.finrank F V₀
    rw [← hV₀c]
    exact div_mul_cancel₀ _ hV₀_rk_ne
  refine ⟨M', ⟨V₀, inferInstance, hV₀_ne, hV₀_eq⟩, ⟨?_⟩⟩
  refine
    { toLinearEquiv := LinearEquiv.refl F E
      factor := c
      factor_pos := hc_pos
      rk_map' := fun V ↦ by simp [M', scale] }

/-- Non-vacuity and sharpness witness on `Fin 1 → ZMod 2`: there exists a nontrivial
`q`-polymatroid with denominator `2` that is neither a `q`-matroid nor exact. -/
theorem exists_nonintegral_nonexact :
    ∃ M : QPolymatroid (ZMod 2) (Fin 1 → ZMod 2),
      ¬ M.IsTrivial ∧ ¬ M.IsQMatroid ∧ M.IsDenominator 2 ∧ ¬ M.IsExact := by
  let U := uniform (ZMod 2) (Fin 1 → ZMod 2) 1
  have hdim : Module.finrank (ZMod 2) (Fin 1 → ZMod 2) = 1 := by simp
  have hcle : ∀ V : Submodule (ZMod 2) (Fin 1 → ZMod 2), Module.Finite (ZMod 2) V →
      (1 / 2 : ℚ) * U.rk V ≤ Module.finrank (ZMod 2) V := by
    intro V _
    have hle : U.rk V ≤ Module.finrank (ZMod 2) V := U.rk_le_finrank V
    linarith [U.rk_nonneg V]
  let M : QPolymatroid (ZMod 2) (Fin 1 → ZMod 2) := scale U (1 / 2) (by norm_num) hcle
  have htop : M.rk ⊤ = 1 / 2 := by
    change (1 / 2 : ℚ) * U.rk ⊤ = 1 / 2
    rw [uniform_rk, finrank_top, hdim]
    norm_num
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro htriv
    have h0 := htriv ⊤
    rw [htop] at h0
    norm_num at h0
  · intro hQ
    obtain ⟨k, hk⟩ := hQ ⊤
    rw [htop] at hk
    have h2 : (1 : ℚ) = (2 * k : ℕ) := by
      push_cast
      linarith
    have hnat : 1 = 2 * k := Nat.cast_injective h2
    omega
  · refine ⟨by norm_num, fun V ↦ ⟨min 1 (Module.finrank (ZMod 2) V), ?_⟩⟩
    change (2 : ℚ) * ((1 / 2 : ℚ) * (min 1 (Module.finrank (ZMod 2) V) : ℚ)) = _
    rw [Nat.cast_min]
    push_cast
    ring
  · rintro ⟨V, _, hVne, hVrk⟩
    have hVpos : 0 < Module.finrank (ZMod 2) V := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      exact hVne (Submodule.finrank_eq_zero.mp h0)
    have hle_top : M.rk V ≤ M.rk ⊤ := M.rk_le_top V
    rw [hVrk, htop] at hle_top
    have h1 : (1 : ℚ) ≤ Module.finrank (ZMod 2) V := by exact_mod_cast hVpos
    linarith

end Exact

end EquivAndExact

end QPolymatroid

end PaperLib

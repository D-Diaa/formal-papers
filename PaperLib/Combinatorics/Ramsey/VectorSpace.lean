module

public import PaperLib.Combinatorics.Ramsey.EchelonSkeleton
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Subspace

import PaperLib.Combinatorics.Ramsey.FiniteFieldRado
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# Vector-Space Ramsey Numbers and Projective Chromatic Numbers

This module develops vector-space and projective-subspace Ramsey theory over fields, together with
the dual theory of projective subspace-avoiding colorings and projective chromatic numbers:

1. **Monochromatic subspaces and projective subspace Ramsey predicates**:
   `Projectivization.IsMonoSubspace` and `Projectivization.IsSubspaceRamsey`, along with
   functoriality along injective linear maps
   (`Projectivization.IsSubspaceRamsey.of_linearMap_injective`),
   monotonicity in target dimension (`Projectivization.IsSubspaceRamsey.mono_finrank`), and
   color-palette invariance (`Equiv.isSubspaceRamsey_iff`).
2. **Vector-space Ramsey numbers and projective colorability**:
   `Combinatorics.IsVectorSpaceRamsey`, `Combinatorics.vectorSpaceRamsey`,
   `Combinatorics.IsProperProjectiveColoring`, `Combinatorics.IsProjectiveColorable`, and
   `Combinatorics.projectiveChromatic`, together with dimension and color monotonicity and the exact
   negation duality between projective colorability and Ramsey arrowing.
3. **Echelon-skeleton bridge and finiteness over finite fields**:
   The projective echelon-skeleton lemma
   (`Combinatorics.exists_unit_smul_mem_echelonSkeleton_of_mem_span`) showing every nonzero vector
   in the span of a linearly independent tuple is a unit scalar multiple of an element of its
   echelon skeleton, yielding finiteness (`Combinatorics.exists_isVectorSpaceRamsey`,
   `Combinatorics.exists_isVectorSpaceRamsey_fin`) and the exact threshold characterization
   `Combinatorics.vectorSpaceRamsey_le_iff` over every finite field `F`.
4. **Chromatic–Ramsey duality and exact boundary evaluations**:
   Existence of proper colorings (`Combinatorics.exists_isProjectiveColorable`) for `2 ≤ t`,
   chromatic threshold equivalence (`Combinatorics.projectiveChromatic_le_iff`), the duality
   `Combinatorics.lt_projectiveChromatic_iff_vectorSpaceRamsey_le`, exact boundary formulas at
   `k = 0`, `t = 0`, `t = 1`, `k = 1`, and concrete separation witnesses over `ZMod 2` and `ZMod 3`.

## Main declarations

- `Projectivization.IsMonoSubspace`, `Projectivization.IsSubspaceRamsey`,
  `Projectivization.IsSubspaceRamsey.of_linearMap_injective`,
  `Projectivization.IsSubspaceRamsey.mono_finrank`, `Equiv.isSubspaceRamsey_iff`:
  coordinate-free monochromatic subspaces, projective Ramsey predicates, and functoriality.
- `Combinatorics.IsVectorSpaceRamsey`, `Combinatorics.vectorSpaceRamsey`,
  `Combinatorics.IsVectorSpaceRamsey.mono`, `Combinatorics.IsVectorSpaceRamsey.mono_colors`:
  vector-space Ramsey predicates, numbers, and monotonicity.
- `Combinatorics.IsProperProjectiveColoring`, `Combinatorics.IsProjectiveColorable`,
  `Combinatorics.projectiveChromatic`: projective subspace-avoiding colorings and chromatic numbers.
- `Combinatorics.exists_unit_smul_mem_echelonSkeleton_of_mem_span`,
  `Combinatorics.exists_isVectorSpaceRamsey`, `Combinatorics.vectorSpaceRamsey_le_iff`:
  echelon-skeleton projective bridge, finiteness over finite fields, and threshold equivalence.
- `Combinatorics.exists_isProjectiveColorable`, `Combinatorics.projectiveChromatic_le_iff`,
  `Combinatorics.lt_projectiveChromatic_iff_vectorSpaceRamsey_le`:
  projective colorability and chromatic–Ramsey duality for `2 ≤ t`.
- `Combinatorics.vectorSpaceRamsey_zero_right`, `Combinatorics.vectorSpaceRamsey_zero_left`,
  `Combinatorics.vectorSpaceRamsey_one_left`, `Combinatorics.vectorSpaceRamsey_one_right`,
  `Combinatorics.t_le_vectorSpaceRamsey`: exact boundary evaluations and lower bounds.
- `Combinatorics.projectiveChromatic_zmod2_fin_two`,
  `Combinatorics.two_lt_vectorSpaceRamsey_zmod2`, `Combinatorics.vectorSpaceRamsey_zmod2_two_two`,
  `Combinatorics.projectiveChromatic_zmod2_fin_three`,
  `Combinatorics.projectiveChromatic_zmod3_fin_three`,
  `Combinatorics.three_lt_vectorSpaceRamsey_zmod3`:
  concrete `ZMod 2` and `ZMod 3` evaluations and separation witnesses.
-/

public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

/-! ### 1. Monochromatic Subspaces and Projective Subspace Ramsey Predicates -/

section SubspaceRamseyDefs

variable {F V κ : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A submodule `W : Submodule F V` is monochromatic of color `i : κ` under a coloring
`c : ℙ F V → κ` if `c p = i` for every projective point `p ∈ W.projectivization`. -/
def IsMonoSubspace (c : ℙ F V → κ) (i : κ) (W : Submodule F V) : Prop :=
  ∀ p ∈ W.projectivization, c p = i

/-- Definitional equality for `Projectivization.IsMonoSubspace`. -/
lemma isMonoSubspace_def (c : ℙ F V → κ) (i : κ) (W : Submodule F V) :
    IsMonoSubspace c i W = (∀ p ∈ W.projectivization, c p = i) := by rfl

/-- Characterization of `Projectivization.IsMonoSubspace`. -/
@[simp, grind =]
lemma isMonoSubspace_iff {c : ℙ F V → κ} {i : κ} {W : Submodule F V} :
    IsMonoSubspace c i W ↔ ∀ p ∈ W.projectivization, c p = i := by rfl

/-- Monochromaticity of submodules is downward closed under inclusion. -/
theorem IsMonoSubspace.mono {c : ℙ F V → κ} {i : κ} {W₁ W₂ : Submodule F V} (h : W₁ ≤ W₂)
    (hW₂ : IsMonoSubspace c i W₂) : IsMonoSubspace c i W₁ :=
  fun p hp ↦ hW₂ p (Submodule.projectivization.monotone h hp)

/-- The zero submodule `⊥` is vacuously monochromatic in every color. -/
theorem IsMonoSubspace.bot (c : ℙ F V → κ) (i : κ) :
    IsMonoSubspace c i (⊥ : Submodule F V) := by
  intro p hp
  rw [Submodule.projectivization.map_bot, ← SetLike.mem_coe, Subspace.bot_coe] at hp
  exact False.elim hp

/-- Pointwise vector characterization of `Projectivization.IsMonoSubspace`. -/
theorem isMonoSubspace_mk_iff {c : ℙ F V → κ} {i : κ} {W : Submodule F V} :
    IsMonoSubspace c i W ↔ ∀ (v : V) (hv : v ≠ 0), v ∈ W → c (mk F v hv) = i := by
  refine ⟨fun h v hv hvW ↦ h (mk F v hv) ((Submodule.mk_mem_projectivization_iff W hv).mpr hvW),
    fun h p hp ↦ ?_⟩
  induction p using ind with | h v hv =>
  exact h v hv ((Submodule.mk_mem_projectivization_iff W hv).mp hp)

end SubspaceRamseyDefs

section IsSubspaceRamseyDefs

/-- `Projectivization.IsSubspaceRamsey F V κ t` asserts that every `κ`-coloring of `ℙ F V` admits
a monochromatic `F`-submodule `W ≤ V` with `Module.finrank F W = t`. -/
def IsSubspaceRamsey (F V κ : Type*) [Field F] [AddCommGroup V] [Module F V] (t : ℕ) : Prop :=
  ∀ c : ℙ F V → κ,
    ∃ (i : κ) (W : Submodule F V), Module.finrank F W = t ∧ IsMonoSubspace c i W

/-- Definitional equality for `Projectivization.IsSubspaceRamsey`. -/
lemma isSubspaceRamsey_def (F V κ : Type*) [Field F] [AddCommGroup V] [Module F V] (t : ℕ) :
    IsSubspaceRamsey F V κ t =
      (∀ c : ℙ F V → κ,
        ∃ (i : κ) (W : Submodule F V), Module.finrank F W = t ∧ IsMonoSubspace c i W) := by
  rfl

/-- Characterization of `Projectivization.IsSubspaceRamsey`. -/
@[simp, grind =]
lemma isSubspaceRamsey_iff {F V κ : Type*} [Field F] [AddCommGroup V] [Module F V] {t : ℕ} :
    IsSubspaceRamsey F V κ t ↔
      ∀ c : ℙ F V → κ,
        ∃ (i : κ) (W : Submodule F V), Module.finrank F W = t ∧ IsMonoSubspace c i W := by
  rfl

end IsSubspaceRamseyDefs

section SubspaceRamseyFunctoriality

private lemma isMonoSubspace_map_of_comp {F V V' κ : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    (f : V →ₗ[F] V') (hf : Function.Injective f)
    {c : ℙ F V' → κ} {i : κ} {W : Submodule F V}
    (hW : IsMonoSubspace (c ∘ map f hf) i W) :
    IsMonoSubspace c i (W.map f) := by
  rw [isMonoSubspace_mk_iff]
  rintro w hw hwm
  obtain ⟨v, hvW, rfl⟩ := Submodule.mem_map.mp hwm
  have hv : v ≠ 0 := by rintro rfl; exact hw (map_zero f)
  have hmk : mk F (f v) hw = map f hf (mk F v hv) := rfl
  rw [hmk]
  exact hW (mk F v hv) ((Submodule.mk_mem_projectivization_iff W hv).mpr hvW)

/-- Covariance of `Projectivization.IsSubspaceRamsey` along injective `F`-linear maps
`f : V →ₗ[F] V'`. -/
theorem IsSubspaceRamsey.of_linearMap_injective {F V V' κ : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V'] {t : ℕ}
    (f : V →ₗ[F] V') (hf : Function.Injective f)
    (h : IsSubspaceRamsey F V κ t) : IsSubspaceRamsey F V' κ t := by
  intro c
  obtain ⟨i, W, hWdim, hWmono⟩ := h (c ∘ map f hf)
  refine ⟨i, W.map f, ?_, isMonoSubspace_map_of_comp f hf hWmono⟩
  exact (Submodule.equivMapOfInjective f hf W).symm.finrank_eq.trans hWdim

private lemma exists_submodule_le_finrank_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {W : Submodule F V} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (hW : Module.finrank F W = t₂) :
    ∃ W' : Submodule F V, W' ≤ W ∧ Module.finrank F W' = t₁ := by
  rcases Nat.eq_zero_or_pos t₁ with rfl | ht₁_pos
  · exact ⟨⊥, bot_le, finrank_bot F V⟩
  · have hfin : FiniteDimensional F W := Module.finite_of_finrank_pos (by omega)
    let b := Module.finBasisOfFinrankEq F W hW
    let x : Fin t₁ → V := fun i ↦ (b (Fin.castLE ht i) : V)
    have hx_mem : ∀ i : Fin t₁, x i ∈ W := fun i ↦ (b (Fin.castLE ht i)).2
    have hx_li : LinearIndependent F x := by
      have hsub : LinearIndependent F (fun i : Fin t₁ ↦ b (Fin.castLE ht i)) :=
        b.linearIndependent.comp (Fin.castLE ht) (Fin.castLE_injective ht)
      exact hsub.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
    refine ⟨Submodule.span F (Set.range x), Submodule.span_le.mpr ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact hx_mem i
    · simpa using finrank_span_eq_card hx_li

/-- Downward monotonicity of `Projectivization.IsSubspaceRamsey` in the target dimension `t`. -/
theorem IsSubspaceRamsey.mono_finrank {F V κ : Type*} [Field F] [AddCommGroup V] [Module F V]
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (h : IsSubspaceRamsey F V κ t₂) :
    IsSubspaceRamsey F V κ t₁ := by
  intro c
  obtain ⟨i, W, hWdim, hWmono⟩ := h c
  obtain ⟨W', hW'le, hW'dim⟩ := exists_submodule_le_finrank_eq ht hWdim
  exact ⟨i, W', hW'dim, hWmono.mono hW'le⟩

/-- Pullback of `Projectivization.IsSubspaceRamsey` along an injection of color palettes
`f : κ₁ → κ₂` for any positive target dimension `1 ≤ t` (without assuming `Nonempty κ₁`). -/
theorem IsSubspaceRamsey.of_injective_of_pos {F V κ₁ κ₂ : Type*} [Field F]
    [AddCommGroup V] [Module F V] {t : ℕ} (ht : 1 ≤ t) {f : κ₁ → κ₂}
    (hf : Function.Injective f) (h : IsSubspaceRamsey F V κ₂ t) :
    IsSubspaceRamsey F V κ₁ t := by
  intro c
  obtain ⟨j, W, hWdim, hWmono⟩ := h (f ∘ c)
  have hfin : FiniteDimensional F W := Module.finite_of_finrank_pos (by omega)
  have hWne : W ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hWdim
    omega
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  let p₀ : ℙ F V := mk F v hv0
  have hp₀ : p₀ ∈ W.projectivization := (Submodule.mk_mem_projectivization_iff W hv0).mpr hvW
  refine ⟨c p₀, W, hWdim, fun p hp ↦ hf ?_⟩
  exact (hWmono p hp).trans (hWmono p₀ hp₀).symm

/-- Pullback of `Projectivization.IsSubspaceRamsey` along an injection of color palettes
`f : κ₁ → κ₂` when `κ₁` is nonempty. -/
theorem IsSubspaceRamsey.of_injective {F V κ₁ κ₂ : Type*} [Field F] [AddCommGroup V] [Module F V]
    {t : ℕ} [Nonempty κ₁] {f : κ₁ → κ₂} (hf : Function.Injective f)
    (h : IsSubspaceRamsey F V κ₂ t) : IsSubspaceRamsey F V κ₁ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exact fun c ↦ ⟨Classical.arbitrary κ₁, ⊥, finrank_bot F V, IsMonoSubspace.bot c _⟩
  · exact h.of_injective_of_pos ht_pos hf

/-- Any submodule `W` of `F`-dimension at least `2` contains at least two distinct projective
points in `W.projectivization`. -/
theorem exists_ne_mem_projectivization_of_two_le_finrank {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {W : Submodule F V} (hW : 2 ≤ Module.finrank F W) :
    ∃ p q : ℙ F V, p ∈ W.projectivization ∧ q ∈ W.projectivization ∧ p ≠ q := by
  have hfin : FiniteDimensional F W := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq F W rfl
  let i₀ : Fin (Module.finrank F W) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank F W) := ⟨1, by omega⟩
  have hv₀ : (b i₀ : V) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero i₀)
  have hv₁ : (b i₁ : V) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero i₁)
  refine ⟨mk F (b i₀ : V) hv₀, mk F (b i₁ : V) hv₁,
    (Submodule.mk_mem_projectivization_iff W hv₀).mpr (b i₀).2,
    (Submodule.mk_mem_projectivization_iff W hv₁).mpr (b i₁).2, fun hEq ↦ ?_⟩
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ hv₀ hv₁).mp hEq
  have haW : a • b i₁ = b i₀ := Subtype.ext ha
  have hcoord := congrArg (fun w : W ↦ b.repr w i₀) haW
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr_self,
    Finsupp.single_eq_same] at hcoord
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  rw [Finsupp.single_eq_of_ne h01, mul_zero] at hcoord
  exact zero_ne_one hcoord

end SubspaceRamseyFunctoriality

end Projectivization

/-- Invariance of `Projectivization.IsSubspaceRamsey` under color-palette bijections
`e : κ ≃ κ'`. -/
theorem Equiv.isSubspaceRamsey_iff {F V κ κ' : Type*} [Field F] [AddCommGroup V] [Module F V]
    {t : ℕ} (e : κ ≃ κ') :
    Projectivization.IsSubspaceRamsey F V κ t ↔ Projectivization.IsSubspaceRamsey F V κ' t := by
  refine ⟨fun h c' ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨i, W, hWdim, hWmono⟩ := h (e.symm ∘ c')
    exact ⟨e i, W, hWdim, fun p hp ↦ e.symm.injective (by simpa using hWmono p hp)⟩
  · obtain ⟨i', W, hWdim, hWmono⟩ := h (e ∘ c)
    exact ⟨e.symm i', W, hWdim, fun p hp ↦ e.injective (by simpa using hWmono p hp)⟩

namespace Combinatorics

open scoped LinearAlgebra.Projectivization

/-! ### 2. Vector-Space Ramsey Numbers and Projective Colorability -/

section Defs

/-- `Combinatorics.IsVectorSpaceRamsey F t κ n` asserts that every `κ`-coloring of the projective
space `ℙ F (Fin n → F)` admits a monochromatic `t`-dimensional `F`-subspace. -/
def IsVectorSpaceRamsey (F : Type*) [Field F] (t : ℕ) (κ : Type*) (n : ℕ) : Prop :=
  Projectivization.IsSubspaceRamsey F (Fin n → F) κ t

/-- Definitional equality for `Combinatorics.IsVectorSpaceRamsey`. -/
lemma isVectorSpaceRamsey_def (F : Type*) [Field F] (t : ℕ) (κ : Type*) (n : ℕ) :
    IsVectorSpaceRamsey F t κ n = Projectivization.IsSubspaceRamsey F (Fin n → F) κ t := by rfl

/-- Characterization of `Combinatorics.IsVectorSpaceRamsey`. -/
@[simp, grind =]
lemma isVectorSpaceRamsey_iff {F : Type*} [Field F] {t : ℕ} {κ : Type*} {n : ℕ} :
    IsVectorSpaceRamsey F t κ n ↔ Projectivization.IsSubspaceRamsey F (Fin n → F) κ t := by rfl

/-- The vector-space / projective Ramsey number over a field `F`: the least ambient dimension `n`
such that every `k`-coloring of `ℙ F (Fin n → F)` admits a monochromatic `t`-dimensional subspace
(defaulting to `0` if no such `n` exists over an infinite field). -/
noncomputable def vectorSpaceRamsey (F : Type*) [Field F] (t k : ℕ) : ℕ :=
  sInf {n : ℕ | IsVectorSpaceRamsey F t (Fin k) n}

/-- Definitional equality for `Combinatorics.vectorSpaceRamsey`. -/
lemma vectorSpaceRamsey_def (F : Type*) [Field F] (t k : ℕ) :
    vectorSpaceRamsey F t k = sInf {n : ℕ | IsVectorSpaceRamsey F t (Fin k) n} := by rfl

/-- A coloring `c : ℙ F V → κ` is `(F, t)`-proper if no `t`-dimensional `F`-submodule
`W ≤ V` is monochromatic under `c`. -/
def IsProperProjectiveColoring (F : Type*) [Field F] (t : ℕ) (V : Type*) {κ : Type*}
    [AddCommGroup V] [Module F V] (c : ℙ F V → κ) : Prop :=
  ∀ W : Submodule F V, Module.finrank F W = t → ¬ ∃ i : κ, Projectivization.IsMonoSubspace c i W

/-- Definitional equality for `Combinatorics.IsProperProjectiveColoring`. -/
lemma isProperProjectiveColoring_def (F : Type*) [Field F] (t : ℕ) (V : Type*) {κ : Type*}
    [AddCommGroup V] [Module F V] (c : ℙ F V → κ) :
    IsProperProjectiveColoring F t V c =
      (∀ W : Submodule F V, Module.finrank F W = t →
        ¬ ∃ i : κ, Projectivization.IsMonoSubspace c i W) := by rfl

/-- Characterization of `Combinatorics.IsProperProjectiveColoring`. -/
@[simp, grind =]
lemma isProperProjectiveColoring_iff {F : Type*} [Field F] {t : ℕ} {V κ : Type*}
    [AddCommGroup V] [Module F V] {c : ℙ F V → κ} :
    IsProperProjectiveColoring F t V c ↔
      ∀ W : Submodule F V, Module.finrank F W = t →
        ¬ ∃ i : κ, Projectivization.IsMonoSubspace c i W := by rfl

/-- `ℙ F V` is `(t, k)`-projectively colorable if there exists a proper `k`-coloring
`c : ℙ F V → Fin k` avoiding monochromatic `t`-dimensional `F`-subspaces. -/
def IsProjectiveColorable (F : Type*) [Field F] (t : ℕ) (V : Type*)
    [AddCommGroup V] [Module F V] (k : ℕ) : Prop :=
  ∃ c : ℙ F V → Fin k, IsProperProjectiveColoring F t V c

/-- Definitional equality for `Combinatorics.IsProjectiveColorable`. -/
lemma isProjectiveColorable_def (F : Type*) [Field F] (t : ℕ) (V : Type*)
    [AddCommGroup V] [Module F V] (k : ℕ) :
    IsProjectiveColorable F t V k =
      (∃ c : ℙ F V → Fin k, IsProperProjectiveColoring F t V c) := by rfl

/-- Characterization of `Combinatorics.IsProjectiveColorable`. -/
@[simp, grind =]
lemma isProjectiveColorable_iff {F : Type*} [Field F] {t : ℕ} {V : Type*}
    [AddCommGroup V] [Module F V] {k : ℕ} :
    IsProjectiveColorable F t V k ↔
      ∃ c : ℙ F V → Fin k, IsProperProjectiveColoring F t V c := by rfl

/-- The projective subspace-avoiding chromatic number of `V` over `F` for target dimension `t`:
the least `k : ℕ` for which `ℙ F V` admits a proper `k`-coloring avoiding monochromatic
`t`-dimensional subspaces. -/
noncomputable def projectiveChromatic (F : Type*) [Field F] (t : ℕ) (V : Type*)
    [AddCommGroup V] [Module F V] : ℕ :=
  sInf {k : ℕ | IsProjectiveColorable F t V k}

/-- Definitional equality for `Combinatorics.projectiveChromatic`. -/
lemma projectiveChromatic_def (F : Type*) [Field F] (t : ℕ) (V : Type*)
    [AddCommGroup V] [Module F V] :
    projectiveChromatic F t V = sInf {k : ℕ | IsProjectiveColorable F t V k} := by rfl

end Defs

section BasicProperties

private def zeroExtendLinearMap (F : Type*) [Field F] (m n : ℕ) :
    (Fin m → F) →ₗ[F] (Fin n → F) where
  toFun u p := if hp : p.1 < m then u ⟨p.1, hp⟩ else 0
  map_add' u v := by ext p; by_cases hp : p.1 < m <;> simp [hp]
  map_smul' r u := by ext p; by_cases hp : p.1 < m <;> simp [hp]

private lemma zeroExtendLinearMap_injective (F : Type*) [Field F] {m n : ℕ} (h : m ≤ n) :
    Function.Injective (zeroExtendLinearMap F m n) := by
  intro u v huv
  ext i
  have hpi := congrFun huv (Fin.castLE h i)
  simpa [zeroExtendLinearMap, i.isLt] using hpi

/-- Upward monotonicity of `Combinatorics.IsVectorSpaceRamsey` in the ambient dimension `n`. -/
theorem IsVectorSpaceRamsey.mono {F : Type*} [Field F] {t : ℕ} {κ : Type*} {m n : ℕ}
    (hmn : m ≤ n) (h : IsVectorSpaceRamsey F t κ m) : IsVectorSpaceRamsey F t κ n :=
  h.of_linearMap_injective (zeroExtendLinearMap F m n) (zeroExtendLinearMap_injective F hmn)

/-- Downward monotonicity of `Combinatorics.IsVectorSpaceRamsey` in the target dimension `t`. -/
theorem IsVectorSpaceRamsey.mono_finrank {F : Type*} [Field F] {t₁ t₂ : ℕ} {κ : Type*} {n : ℕ}
    (ht : t₁ ≤ t₂) (h : IsVectorSpaceRamsey F t₂ κ n) : IsVectorSpaceRamsey F t₁ κ n :=
  Projectivization.IsSubspaceRamsey.mono_finrank ht h

/-- Monotonicity of `Combinatorics.IsVectorSpaceRamsey` in the color count `k` when `1 ≤ k₁`. -/
theorem IsVectorSpaceRamsey.mono_colors {F : Type*} [Field F] {t k₁ k₂ n : ℕ}
    (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (h : IsVectorSpaceRamsey F t (Fin k₂) n) :
    IsVectorSpaceRamsey F t (Fin k₁) n := by
  have : Nonempty (Fin k₁) := ⟨⟨0, hk₁⟩⟩
  exact Projectivization.IsSubspaceRamsey.of_injective (Fin.castLE_injective hk) h

/-- Empty-palette vector-space Ramsey criterion: `IsVectorSpaceRamsey F t (Fin 0) n` holds
if and only if `1 ≤ n` (equivalently, `ℙ F (Fin n → F)` is nonempty). -/
theorem isVectorSpaceRamsey_fin_zero_iff (F : Type*) [Field F] (t n : ℕ) :
    IsVectorSpaceRamsey F t (Fin 0) n ↔ 1 ≤ n := by
  refine ⟨fun h ↦ ?_, fun hn c ↦ ?_⟩
  · by_contra hlt
    have hn0 : n = 0 := by omega
    subst hn0
    have : IsEmpty (ℙ F (Fin 0 → F)) := Projectivization.isEmpty_of_subsingleton F (Fin 0 → F)
    obtain ⟨i, -⟩ := h (fun p ↦ (IsEmpty.false p).elim)
    exact Fin.elim0 i
  · have hnt : Nontrivial (Fin n → F) := by
      refine ⟨⟨Pi.single (⟨0, hn⟩ : Fin n) (1 : F), 0, fun h0 ↦ ?_⟩⟩
      have h10 : (1 : F) = 0 := by simpa using congrFun h0 ⟨0, hn⟩
      exact one_ne_zero h10
    obtain ⟨p⟩ : Nonempty (ℙ F (Fin n → F)) := inferInstance
    exact Fin.elim0 (c p)

/-- Equivalence between `IsProjectiveColorable F t V k` and the negation of
`Projectivization.IsSubspaceRamsey F V (Fin k) t`. -/
theorem isProjectiveColorable_iff_not_isSubspaceRamsey (F : Type*) [Field F] (t : ℕ)
    (V : Type*) [AddCommGroup V] [Module F V] (k : ℕ) :
    IsProjectiveColorable F t V k ↔ ¬ Projectivization.IsSubspaceRamsey F V (Fin k) t := by
  rw [isProjectiveColorable_iff, Projectivization.isSubspaceRamsey_iff]
  push Not
  refine exists_congr fun c ↦ ?_
  rw [isProperProjectiveColoring_iff]
  refine ⟨fun h i W hW hmono ↦ h W hW ⟨i, hmono⟩, fun h W hW ⟨i, hmono⟩ ↦ h i W hW hmono⟩

/-- Equivalence between `IsProjectiveColorable F t (Fin n → F) k` and the negation of
`IsVectorSpaceRamsey F t (Fin k) n`. -/
theorem isProjectiveColorable_fin_iff_not_isVectorSpaceRamsey (F : Type*) [Field F]
    (t k n : ℕ) :
    IsProjectiveColorable F t (Fin n → F) k ↔ ¬ IsVectorSpaceRamsey F t (Fin k) n :=
  isProjectiveColorable_iff_not_isSubspaceRamsey F t (Fin n → F) k

/-- For `2 ≤ t`, any injective coloring `c : ℙ F V → κ` is `(F, t)`-proper. -/
theorem isProperProjectiveColoring_of_injective {F : Type*} [Field F] {t : ℕ} (ht : 2 ≤ t)
    {V κ : Type*} [AddCommGroup V] [Module F V] {c : ℙ F V → κ} (hc : Function.Injective c) :
    IsProperProjectiveColoring F t V c := by
  intro W hW ⟨i, hi⟩
  obtain ⟨p, q, hp, hq, hpq⟩ :=
    Projectivization.exists_ne_mem_projectivization_of_two_le_finrank (hW.symm ▸ ht)
  exact hpq (hc ((hi p hp).trans (hi q hq).symm))

/-- Upward monotonicity of `Combinatorics.IsProjectiveColorable` in the number of colors `k` when
`1 ≤ t`. -/
theorem IsProjectiveColorable.mono {F : Type*} [Field F] {t : ℕ} (ht : 1 ≤ t)
    {V : Type*} [AddCommGroup V] [Module F V] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : IsProjectiveColorable F t V k₁) : IsProjectiveColorable F t V k₂ := by
  rw [isProjectiveColorable_iff_not_isSubspaceRamsey] at h ⊢
  intro hram
  exact h (Projectivization.IsSubspaceRamsey.of_injective_of_pos ht
    (Fin.castLE_injective hk) hram)

/-- Contravariant functoriality of `Combinatorics.IsProjectiveColorable` along injective
`F`-linear maps `f : V →ₗ[F] V'`. -/
theorem IsProjectiveColorable.of_linearMap_injective {F V V' : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V'] {t k : ℕ}
    (f : V →ₗ[F] V') (hf : Function.Injective f)
    (h : IsProjectiveColorable F t V' k) : IsProjectiveColorable F t V k := by
  rw [isProjectiveColorable_iff_not_isSubspaceRamsey] at h ⊢
  exact fun hV ↦ h (hV.of_linearMap_injective f hf)

end BasicProperties

end Combinatorics

/-- Invariance of `Combinatorics.IsVectorSpaceRamsey` under color-palette bijections
`e : κ ≃ κ'`. -/
theorem Equiv.isVectorSpaceRamsey_iff {F : Type*} [Field F] {t : ℕ} {κ κ' : Type*} {n : ℕ}
    (e : κ ≃ κ') :
    Combinatorics.IsVectorSpaceRamsey F t κ n ↔ Combinatorics.IsVectorSpaceRamsey F t κ' n :=
  e.isSubspaceRamsey_iff

namespace Combinatorics

open scoped LinearAlgebra.Projectivization

/-! ### 3. Echelon-Skeleton Bridge, Finiteness, and Threshold Characterization -/

section FinitenessAndThreshold

/-- **Projective echelon-skeleton lemma**: if `x : Fin t → V` is `F`-linearly independent and
`v ∈ Submodule.span F (Set.range x)` is nonzero, then there exist `a : Fˣ` and
`y ∈ Combinatorics.echelonSkeleton (R := F) x` such that `(a : F) • y = v` (so
`Projectivization.mk F v hv = Projectivization.mk F y hy`). -/
theorem exists_unit_smul_mem_echelonSkeleton_of_mem_span {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {t : ℕ} {x : Fin t → V} (hx : LinearIndependent F x)
    {v : V} (hv_mem : v ∈ Submodule.span F (Set.range x)) (hv_ne : v ≠ 0) :
    ∃ (a : Fˣ) (y : V), y ∈ echelonSkeleton (R := F) x ∧ (a : F) • y = v := by
  classical
  let b := Module.Basis.span hx
  let g : Fin t → F := fun j ↦ b.repr ⟨v, hv_mem⟩ j
  have hg_ne : ∃ j : Fin t, g j ≠ 0 := by
    by_contra h0
    push Not at h0
    have hrepr : b.repr ⟨v, hv_mem⟩ = 0 := Finsupp.ext fun j ↦ h0 j
    have hv0 : (⟨v, hv_mem⟩ : Submodule.span F (Set.range x)) = 0 :=
      b.repr.injective (hrepr.trans (map_zero b.repr).symm)
    exact hv_ne (congrArg Subtype.val hv0)
  let S : Finset (Fin t) := Finset.univ.filter (fun j : Fin t ↦ g j ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hg_ne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let i : Fin t := S.min' hS
  have hi_ne : g i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hlt_zero : ∀ j : Fin t, j < i → g j = 0 := by
    intro j hj
    by_contra hj0
    have hle := Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)
    exact not_lt_of_ge hle hj
  have hv_sum : ∑ j : Fin t, g j • x j = v := by
    have hval := congrArg Subtype.val (b.sum_repr ⟨v, hv_mem⟩)
    rw [Submodule.coe_sum] at hval
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hval
    simp [g, b]
  let a : Fˣ := Units.mk0 (g i) hi_ne
  let d : Fin t → F := fun j ↦ (g i)⁻¹ * g j
  let y : V := x i + ∑ j : Fin t, if i < j then d j • x j else 0
  refine ⟨a, y, mem_echelonSkeleton_iff.mpr ⟨i, d, rfl⟩, ?_⟩
  rw [← hv_sum]
  simp only [a, Units.val_mk0, y, smul_add, Finset.smul_sum]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ g j • x j) (Finset.mem_univ i)]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ g i • (if i < j then d j • x j else 0)) (Finset.mem_univ i)]
  simp only [lt_irrefl, ↓reduceIte, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · have hij : ¬ i < j := not_lt_of_gt hlt
    simp [hij, hlt_zero j hlt]
  · simp only [hgt, ↓reduceIte, smul_smul, d, mul_inv_cancel_left₀ hi_ne]

/-- **Vector-space Ramsey theorem over arbitrary finite fields**: for every finite field `F`,
target dimension `t`, and nonempty finite color type `κ`, there exists `n : ℕ` such that
`IsVectorSpaceRamsey F t κ n`. -/
theorem exists_isVectorSpaceRamsey (F : Type*) [Field F] [Finite F] (t : ℕ)
    (κ : Type*) [Finite κ] [Nonempty κ] :
    ∃ n : ℕ, IsVectorSpaceRamsey F t κ n := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_mono_echelonSkeleton F κ t
  refine ⟨N₀, fun c ↦ ?_⟩
  let c' : (Fin N₀ → F) → κ := fun v ↦
    if hv : v ≠ 0 then c (Projectivization.mk F v hv) else Classical.arbitrary κ
  obtain ⟨col, x, hx_li, hx_mono⟩ := hN₀ N₀ le_rfl c'
  refine ⟨col, Submodule.span F (Set.range x), ?_, ?_⟩
  · simpa using finrank_span_eq_card hx_li
  · rw [Projectivization.isMonoSubspace_mk_iff]
    intro v hv_ne hv_mem
    obtain ⟨a, y, hy_mem, hay⟩ :=
      exists_unit_smul_mem_echelonSkeleton_of_mem_span hx_li hv_mem hv_ne
    have hy_ne : y ≠ 0 := by rintro rfl; exact hv_ne (by simpa using hay.symm)
    have hmk : Projectivization.mk F v hv_ne = Projectivization.mk F y hy_ne :=
      (Projectivization.mk_eq_mk_iff F v y hv_ne hy_ne).mpr ⟨a, hay⟩
    rw [hmk]
    simpa [c', hy_ne] using hx_mono y hy_mem

/-- Finiteness of `Fin k`-colored vector-space Ramsey numbers over any finite field `F` for all
`t, k : ℕ` (including `k = 0`, witnessed at `n = 1`). -/
theorem exists_isVectorSpaceRamsey_fin (F : Type*) [Field F] [Finite F] (t k : ℕ) :
    ∃ n : ℕ, IsVectorSpaceRamsey F t (Fin k) n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, (isVectorSpaceRamsey_fin_zero_iff F t 1).mpr le_rfl⟩
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact exists_isVectorSpaceRamsey F t (Fin k)

/-- Attainment of `Combinatorics.vectorSpaceRamsey`: over any finite field `F`, the threshold
dimension `vectorSpaceRamsey F t k` satisfies `IsVectorSpaceRamsey F t (Fin k)`. -/
theorem isVectorSpaceRamsey_vectorSpaceRamsey (F : Type*) [Field F] [Finite F] (t k : ℕ) :
    IsVectorSpaceRamsey F t (Fin k) (vectorSpaceRamsey F t k) := by
  rw [vectorSpaceRamsey_def]
  exact Nat.sInf_mem (s := {n : ℕ | IsVectorSpaceRamsey F t (Fin k) n})
    (exists_isVectorSpaceRamsey_fin F t k)

/-- Exact threshold characterization of `Combinatorics.vectorSpaceRamsey`: over any finite field
`F` and for all `t, k, n : ℕ`, `vectorSpaceRamsey F t k ≤ n` holds iff
`IsVectorSpaceRamsey F t (Fin k) n`. -/
@[simp, grind =]
theorem vectorSpaceRamsey_le_iff {F : Type*} [Field F] [Finite F] {t k n : ℕ} :
    vectorSpaceRamsey F t k ≤ n ↔ IsVectorSpaceRamsey F t (Fin k) n :=
  ⟨fun hle ↦ (isVectorSpaceRamsey_vectorSpaceRamsey F t k).mono hle, fun h ↦ Nat.sInf_le h⟩

/-- Monotonicity of `Combinatorics.vectorSpaceRamsey` in the target subspace dimension `t`. -/
theorem vectorSpaceRamsey_mono_finrank {F : Type*} [Field F] [Finite F] {t₁ t₂ k : ℕ}
    (ht : t₁ ≤ t₂) :
    vectorSpaceRamsey F t₁ k ≤ vectorSpaceRamsey F t₂ k :=
  vectorSpaceRamsey_le_iff.mpr ((isVectorSpaceRamsey_vectorSpaceRamsey F t₂ k).mono_finrank ht)

/-- Monotonicity of `Combinatorics.vectorSpaceRamsey` in the number of colors `k` when `1 ≤ k₁`. -/
theorem vectorSpaceRamsey_mono_colors {F : Type*} [Field F] [Finite F] {t k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    vectorSpaceRamsey F t k₁ ≤ vectorSpaceRamsey F t k₂ :=
  vectorSpaceRamsey_le_iff.mpr ((isVectorSpaceRamsey_vectorSpaceRamsey F t k₂).mono_colors hk₁ hk)

end FinitenessAndThreshold

/-! ### 4. Projective Colorability and Chromatic–Ramsey Duality -/

section ProjectiveChromatic

/-- Every finite-dimensional vector space `V` over a finite field `F` is projectively colorable
for every target dimension `t ≥ 2`, using at most `Nat.card (ℙ F V)` colors. -/
theorem isProjectiveColorable_natCard (F : Type*) [Field F] [Finite F] {t : ℕ} (ht : 2 ≤ t)
    (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    IsProjectiveColorable F t V (Nat.card (ℙ F V)) := by
  classical
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Projectivization.finite_of_finite F V
  let : Fintype (ℙ F V) := Fintype.ofFinite (ℙ F V)
  let e : ℙ F V ≃ Fin (Nat.card (ℙ F V)) :=
    (Fintype.equivFin (ℙ F V)).trans (finCongr Fintype.card_eq_nat_card)
  exact ⟨e, isProperProjectiveColoring_of_injective ht e.injective⟩

/-- Existence of a finite proper projective coloring for `t ≥ 2` over any finite field `F` and
finite-dimensional vector space `V`. -/
theorem exists_isProjectiveColorable (F : Type*) [Field F] [Finite F] {t : ℕ} (ht : 2 ≤ t)
    (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    ∃ k : ℕ, IsProjectiveColorable F t V k :=
  ⟨Nat.card (ℙ F V), isProjectiveColorable_natCard F ht V⟩

/-- Upper bound `projectiveChromatic F t V ≤ Nat.card (ℙ F V)` for `2 ≤ t`. -/
theorem projectiveChromatic_le_natCard (F : Type*) [Field F] [Finite F] {t : ℕ} (ht : 2 ≤ t)
    (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    projectiveChromatic F t V ≤ Nat.card (ℙ F V) :=
  Nat.sInf_le (isProjectiveColorable_natCard F ht V)

/-- Attainment of `Combinatorics.projectiveChromatic`: for `2 ≤ t` over any finite field `F` and
finite-dimensional space `V`, `IsProjectiveColorable F t V (projectiveChromatic F t V)` holds. -/
theorem isProjectiveColorable_projectiveChromatic (F : Type*) [Field F] [Finite F]
    {t : ℕ} (ht : 2 ≤ t) (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    IsProjectiveColorable F t V (projectiveChromatic F t V) := by
  rw [projectiveChromatic_def]
  exact Nat.sInf_mem (s := {k : ℕ | IsProjectiveColorable F t V k})
    (exists_isProjectiveColorable F ht V)

/-- Exact threshold characterization of `Combinatorics.projectiveChromatic` for `2 ≤ t`. -/
theorem projectiveChromatic_le_iff {F : Type*} [Field F] [Finite F] {t : ℕ} (ht : 2 ≤ t)
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ} :
    projectiveChromatic F t V ≤ k ↔ IsProjectiveColorable F t V k :=
  ⟨fun hle ↦ (isProjectiveColorable_projectiveChromatic F ht V).mono (by omega) hle,
    fun h ↦ Nat.sInf_le h⟩

/-- **Chromatic–Ramsey equivalence** for `2 ≤ t`: over any finite field `F` and for all `k, n : ℕ`,
`k < projectiveChromatic F t (Fin n → F)` if and only if `vectorSpaceRamsey F t k ≤ n`. -/
theorem lt_projectiveChromatic_iff_vectorSpaceRamsey_le {F : Type*} [Field F] [Finite F]
    {t : ℕ} (ht : 2 ≤ t) {k n : ℕ} :
    k < projectiveChromatic F t (Fin n → F) ↔ vectorSpaceRamsey F t k ≤ n := by
  rw [← not_le, projectiveChromatic_le_iff ht,
    isProjectiveColorable_fin_iff_not_isVectorSpaceRamsey, not_not, vectorSpaceRamsey_le_iff]

end ProjectiveChromatic

/-! ### 5. Exact Boundary Evaluations -/

section Boundaries

/-- Dimension lower bound: if `1 ≤ k` and `IsVectorSpaceRamsey F t (Fin k) n`, then `t ≤ n`. -/
theorem le_of_isVectorSpaceRamsey {F : Type*} [Field F] {t k n : ℕ} (hk : 1 ≤ k)
    (h : IsVectorSpaceRamsey F t (Fin k) n) : t ≤ n := by
  obtain ⟨_, W, hW, _⟩ := h (fun _ ↦ ⟨0, hk⟩)
  have hle := Submodule.finrank_le W
  simpa [hW] using hle

/-- Exact `0`-color boundary evaluation: `vectorSpaceRamsey F t 0 = 1` over every field `F` and
every `t : ℕ`, since `ℙ F (Fin 0 → F)` is empty while `ℙ F (Fin 1 → F)` is nonempty. -/
@[simp, grind =]
theorem vectorSpaceRamsey_zero_right (F : Type*) [Field F] (t : ℕ) :
    vectorSpaceRamsey F t 0 = 1 := by
  have h1 : IsVectorSpaceRamsey F t (Fin 0) 1 :=
    (isVectorSpaceRamsey_fin_zero_iff F t 1).mpr le_rfl
  apply le_antisymm (Nat.sInf_le h1)
  exact le_csInf ⟨1, h1⟩ fun n hn ↦ (isVectorSpaceRamsey_fin_zero_iff F t n).mp hn

/-- Exact `0`-dimension boundary evaluation: for `1 ≤ k`, `vectorSpaceRamsey F 0 k = 0` over any
field `F`. -/
theorem vectorSpaceRamsey_zero_left (F : Type*) [Field F] {k : ℕ} (hk : 1 ≤ k) :
    vectorSpaceRamsey F 0 k = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine Nat.sInf_le fun _ ↦ ?_
  exact ⟨⟨0, hk⟩, ⊥, finrank_bot F _, Projectivization.IsMonoSubspace.bot _ _⟩

/-- Exact `1`-dimension boundary evaluation: for `1 ≤ k`, `vectorSpaceRamsey F 1 k = 1` over any
field `F`. -/
theorem vectorSpaceRamsey_one_left (F : Type*) [Field F] {k : ℕ} (hk : 1 ≤ k) :
    vectorSpaceRamsey F 1 k = 1 := by
  have h1 : IsVectorSpaceRamsey F 1 (Fin k) 1 := by
    intro c
    have hnt : Nontrivial (Fin 1 → F) := by
      refine ⟨⟨fun _ ↦ (1 : F), 0, fun h0 ↦ ?_⟩⟩
      have h10 : (1 : F) = 0 := by simpa using congrFun h0 (0 : Fin 1)
      exact one_ne_zero h10
    obtain ⟨p₀⟩ : Nonempty (ℙ F (Fin 1 → F)) := inferInstance
    have hsub : Subsingleton (ℙ F (Fin 1 → F)) :=
      Projectivization.subsingleton_of_rank_le_one (by simp)
    refine ⟨c p₀, ⊤, by simp, fun p _ ↦ congrArg c (Subsingleton.elim p p₀)⟩
  apply le_antisymm (Nat.sInf_le h1)
  exact le_csInf ⟨1, h1⟩ fun n hn ↦ le_of_isVectorSpaceRamsey hk hn

/-- Exact `1`-color evaluation: `vectorSpaceRamsey F t 1 = t` over every field `F` and `t : ℕ`. -/
@[simp, grind =]
theorem vectorSpaceRamsey_one_right (F : Type*) [Field F] (t : ℕ) :
    vectorSpaceRamsey F t 1 = t := by
  have ht : IsVectorSpaceRamsey F t (Fin 1) t := fun c ↦
    ⟨0, ⊤, by simp, fun p _ ↦ Subsingleton.elim (c p) 0⟩
  apply le_antisymm (Nat.sInf_le ht)
  exact le_csInf ⟨t, ht⟩ fun n hn ↦ le_of_isVectorSpaceRamsey le_rfl hn

/-- General dimension lower bound over finite fields: `t ≤ vectorSpaceRamsey F t k` for `1 ≤ k`. -/
theorem t_le_vectorSpaceRamsey (F : Type*) [Field F] [Finite F] (t : ℕ) {k : ℕ}
    (hk : 1 ≤ k) : t ≤ vectorSpaceRamsey F t k :=
  le_of_isVectorSpaceRamsey hk (isVectorSpaceRamsey_vectorSpaceRamsey F t k)

end Boundaries

/-! ### 6. Concrete Field Witnesses and Separation Bounds (`ZMod 2` and `ZMod 3`) -/

section Witnesses

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The projective line `ℙ F (Fin 2 → F)` is properly `2`-colorable avoiding `2`-dimensional
subspaces over any field `F`. -/
theorem isProjectiveColorable_fin_two_two (F : Type*) [Field F] :
    IsProjectiveColorable F 2 (Fin 2 → F) 2 := by
  classical
  let v₀ : Fin 2 → F := Pi.single (0 : Fin 2) (1 : F)
  let v₁ : Fin 2 → F := Pi.single (1 : Fin 2) (1 : F)
  have hv₀ : v₀ ≠ 0 := fun h ↦ by
    have h10 : (1 : F) = 0 := by simpa [v₀] using congrFun h (0 : Fin 2)
    exact one_ne_zero h10
  have hv₁ : v₁ ≠ 0 := fun h ↦ by
    have h10 : (1 : F) = 0 := by simpa [v₁] using congrFun h (1 : Fin 2)
    exact one_ne_zero h10
  let p₀ : ℙ F (Fin 2 → F) := Projectivization.mk F v₀ hv₀
  let p₁ : ℙ F (Fin 2 → F) := Projectivization.mk F v₁ hv₁
  have hp01 : p₀ ≠ p₁ := by
    intro hEq
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F v₀ v₁ hv₀ hv₁).mp hEq
    have h0 := congrFun ha (0 : Fin 2)
    simp [v₀, v₁] at h0
  let c : ℙ F (Fin 2 → F) → Fin 2 := fun p ↦ if p = p₀ then 0 else 1
  refine ⟨c, fun W hW ⟨i, hi⟩ ↦ ?_⟩
  have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using hW)
  have hp₀W : p₀ ∈ W.projectivization :=
    (Submodule.mk_mem_projectivization_iff W hv₀).mpr (htop ▸ Submodule.mem_top)
  have hp₁W : p₁ ∈ W.projectivization :=
    (Submodule.mk_mem_projectivization_iff W hv₁).mpr (htop ▸ Submodule.mem_top)
  have hi0 : (0 : Fin 2) = i := by simpa [c] using hi p₀ hp₀W
  have hi1 : (1 : Fin 2) = i := by simpa [c, hp01.symm] using hi p₁ hp₁W
  exact absurd (hi0.trans hi1.symm) (by decide)

/-- Over any finite field `F`, `projectiveChromatic F 2 (Fin 2 → F) = 2`. -/
theorem projectiveChromatic_fin_two_two (F : Type*) [Field F] [Finite F] :
    projectiveChromatic F 2 (Fin 2 → F) = 2 := by
  have hle : projectiveChromatic F 2 (Fin 2 → F) ≤ 2 :=
    (projectiveChromatic_le_iff (by omega)).mpr (isProjectiveColorable_fin_two_two F)
  have hgt : 1 < projectiveChromatic F 2 (Fin 2 → F) :=
    (lt_projectiveChromatic_iff_vectorSpaceRamsey_le (by omega)).mpr
      (by rw [vectorSpaceRamsey_one_right])
  omega

/-- Over `ZMod 2`, the projective line `ℙ (ZMod 2) (Fin 2 → ZMod 2)` has chromatic number `2`. -/
theorem projectiveChromatic_zmod2_fin_two :
    projectiveChromatic (ZMod 2) 2 (Fin 2 → ZMod 2) = 2 :=
  projectiveChromatic_fin_two_two (ZMod 2)

/-- Strict lower bound `2 < vectorSpaceRamsey (ZMod 2) 2 2`. -/
theorem two_lt_vectorSpaceRamsey_zmod2 :
    2 < vectorSpaceRamsey (ZMod 2) 2 2 := by
  by_contra hle
  push Not at hle
  have hlt := (lt_projectiveChromatic_iff_vectorSpaceRamsey_le (by omega)).mpr hle
  rw [projectiveChromatic_zmod2_fin_two] at hlt
  omega

private lemma zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

private lemma zmod2_vec_add_self (u : Fin 3 → ZMod 2) : u + u = 0 := by
  ext j; exact zmod2_add_self (u j)

private lemma zmod2_vec_add_eq_zero_iff (u v : Fin 3 → ZMod 2) : u + v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zmod2_vec_add_self v⟩
  calc u = u + (v + v) := by rw [zmod2_vec_add_self, add_zero]
    _ = (u + v) + v := (add_assoc u v v).symm
    _ = v := by rw [h, zero_add]

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private lemma fin2_eq_zero_or_one : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

private lemma span_pair_zmod2_mono (c : ℙ (ZMod 2) (Fin 3 → ZMod 2) → Fin 2) (i : Fin 2)
    {u v : Fin 3 → ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (hcu : c (Projectivization.mk (ZMod 2) u hu) = i)
    (hcv : c (Projectivization.mk (ZMod 2) v hv) = i)
    (hcuv : c (Projectivization.mk (ZMod 2) (u + v)
      (mt (zmod2_vec_add_eq_zero_iff u v).mp huv)) = i) :
    ∃ W : Submodule (ZMod 2) (Fin 3 → ZMod 2),
      Module.finrank (ZMod 2) W = 2 ∧ Projectivization.IsMonoSubspace c i W := by
  have huv0 : u + v ≠ 0 := mt (zmod2_vec_add_eq_zero_iff u v).mp huv
  let x : Fin 2 → Fin 3 → ZMod 2 := ![u, v]
  have hx_li : LinearIndependent (ZMod 2) x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • u + g 1 • v = 0 := by
      simpa [x, Fin.sum_univ_two] using hg
    rcases zmod2_eq_zero_or_one (g 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (g 1) with h1 | h1
    · intro k; fin_cases k <;> assumption
    · exact absurd (by simpa [h0, h1] using hg') hv
    · exact absurd (by simpa [h0, h1] using hg') hu
    · exact absurd (by simpa [h0, h1] using hg') huv0
  refine ⟨Submodule.span (ZMod 2) (Set.range x), by simpa using finrank_span_eq_card hx_li, ?_⟩
  rw [Projectivization.isMonoSubspace_mk_iff]
  intro w hw hmem
  have hmem' : w ∈ Submodule.span (ZMod 2) ({u, v} : Set (Fin 3 → ZMod 2)) := by
    have hrange : Set.range x = {u, v} := by
      ext z
      simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff, x,
        Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
    rwa [← hrange]
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hmem'
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · exact absurd (by simp) hw
  · simpa using hcv
  · simpa using hcu
  · simpa using hcuv

private lemma exists_mono_two_subspace_of_card_ge_four
    (c : ℙ (ZMod 2) (Fin 3 → ZMod 2) → Fin 2) (i : Fin 2)
    (hcard : 4 ≤ (Finset.univ.filter (fun v : Fin 3 → ZMod 2 ↦
      ∃ hv : v ≠ 0, c (Projectivization.mk (ZMod 2) v hv) = i)).card) :
    ∃ (j : Fin 2) (W : Submodule (ZMod 2) (Fin 3 → ZMod 2)),
      Module.finrank (ZMod 2) W = 2 ∧ Projectivization.IsMonoSubspace c j W := by
  classical
  set S : Finset (Fin 3 → ZMod 2) := Finset.univ.filter (fun v : Fin 3 → ZMod 2 ↦
    ∃ hv : v ≠ 0, c (Projectivization.mk (ZMod 2) v hv) = i)
  have hS_card : 4 ≤ S.card := hcard
  by_cases hsum : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ u + v ∈ S
  · obtain ⟨u, huS, v, hvS, huv, huvS⟩ := hsum
    obtain ⟨hu, hcu⟩ := (Finset.mem_filter.mp huS).2
    obtain ⟨hv, hcv⟩ := (Finset.mem_filter.mp hvS).2
    obtain ⟨huv0, hcuv⟩ := (Finset.mem_filter.mp huvS).2
    obtain ⟨W, hWdim, hWmono⟩ := span_pair_zmod2_mono c i hu hv huv hcu hcv hcuv
    exact ⟨i, W, hWdim, hWmono⟩
  · push Not at hsum
    obtain ⟨u₀, hu₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hcard₁ : 3 ≤ (S.erase u₀).card := by
      rw [Finset.card_erase_of_mem hu₀S]; omega
    obtain ⟨v₁, hv₁E⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase u₀).card)
    have hcard₂ : 2 ≤ ((S.erase u₀).erase v₁).card := by
      rw [Finset.card_erase_of_mem hv₁E]; omega
    obtain ⟨v₂, hv₂E⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase u₀).erase v₁).card)
    have hv₁S : v₁ ∈ S := (Finset.mem_erase.mp hv₁E).2
    have hu₀v₁ : u₀ ≠ v₁ := (Finset.mem_erase.mp hv₁E).1.symm
    have hv₂S : v₂ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₂E).2).2
    have hv₁v₂ : v₁ ≠ v₂ := (Finset.mem_erase.mp hv₂E).1.symm
    have hu₀v₂ : u₀ ≠ v₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₂E).2).1.symm
    let w₁ := u₀ + v₁
    let w₂ := u₀ + v₂
    have hw₁ : w₁ ≠ 0 := mt (zmod2_vec_add_eq_zero_iff u₀ v₁).mp hu₀v₁
    have hw₂ : w₂ ≠ 0 := mt (zmod2_vec_add_eq_zero_iff u₀ v₂).mp hu₀v₂
    have hw₁₂ : w₁ ≠ w₂ := fun h ↦ hv₁v₂ (add_left_cancel h)
    have hw₁₂_eq : w₁ + w₂ = v₁ + v₂ := by
      calc (u₀ + v₁) + (u₀ + v₂) = (u₀ + u₀) + (v₁ + v₂) := by abel
        _ = v₁ + v₂ := by rw [zmod2_vec_add_self, zero_add]
    let j : Fin 2 := if i = 0 then 1 else 0
    have hcol_notS : ∀ {w : Fin 3 → ZMod 2} (hw : w ≠ 0), w ∉ S →
        c (Projectivization.mk (ZMod 2) w hw) = j := by
      intro w hw hwS
      have hne : c (Projectivization.mk (ZMod 2) w hw) ≠ i := fun h ↦
        hwS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, h⟩)
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one (c (Projectivization.mk (ZMod 2) w hw)) with hc | hc
      · exact absurd hc hne
      · simpa [j] using hc
      · simpa [j] using hc
      · exact absurd hc hne
    have hcw₁ : c (Projectivization.mk (ZMod 2) w₁ hw₁) = j :=
      hcol_notS hw₁ (hsum u₀ hu₀S v₁ hv₁S hu₀v₁)
    have hcw₂ : c (Projectivization.mk (ZMod 2) w₂ hw₂) = j :=
      hcol_notS hw₂ (hsum u₀ hu₀S v₂ hv₂S hu₀v₂)
    have hcw₁₂ : c (Projectivization.mk (ZMod 2) (w₁ + w₂)
        (mt (zmod2_vec_add_eq_zero_iff w₁ w₂).mp hw₁₂)) = j := by
      refine hcol_notS _ ?_
      rw [hw₁₂_eq]
      exact hsum v₁ hv₁S v₂ hv₂S hv₁v₂
    obtain ⟨W, hWdim, hWmono⟩ := span_pair_zmod2_mono c j hw₁ hw₂ hw₁₂ hcw₁ hcw₂ hcw₁₂
    exact ⟨j, W, hWdim, hWmono⟩

/-- The Fano plane `ℙ (ZMod 2) (Fin 3 → ZMod 2)` satisfies
`IsVectorSpaceRamsey (ZMod 2) 2 (Fin 2) 3`. -/
theorem isVectorSpaceRamsey_zmod2_two_three :
    IsVectorSpaceRamsey (ZMod 2) 2 (Fin 2) 3 := by
  classical
  intro c
  set S0 : Finset (Fin 3 → ZMod 2) := Finset.univ.filter (fun v ↦
    ∃ hv : v ≠ 0, c (Projectivization.mk (ZMod 2) v hv) = 0)
  set S1 : Finset (Fin 3 → ZMod 2) := Finset.univ.filter (fun v ↦
    ∃ hv : v ≠ 0, c (Projectivization.mk (ZMod 2) v hv) = 1)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    obtain ⟨h0, hc0⟩ := (Finset.mem_filter.mp hv0).2
    obtain ⟨h1, hc1⟩ := (Finset.mem_filter.mp hv1).2
    exact absurd (hc0.symm.trans hc1) (by decide)
  have hunion : S0 ∪ S1 = Finset.univ.erase (0 : Fin 3 → ZMod 2) := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with hv0 | hv1
      · obtain ⟨hv_ne, _⟩ := (Finset.mem_filter.mp hv0).2
        exact Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_univ v⟩
      · obtain ⟨hv_ne, _⟩ := (Finset.mem_filter.mp hv1).2
        exact Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_univ v⟩
    · intro hv
      have hv_ne : v ≠ 0 := (Finset.mem_erase.mp hv).1
      rcases fin2_eq_zero_or_one (c (Projectivization.mk (ZMod 2) v hv_ne)) with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ne, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ne, h1⟩)
  have hsum7 : S0.card + S1.card = 7 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    decide
  rcases le_or_gt 4 S0.card with h4 | hlt4
  · exact exists_mono_two_subspace_of_card_ge_four c 0 h4
  · have h4' : 4 ≤ S1.card := by omega
    exact exists_mono_two_subspace_of_card_ge_four c 1 h4'

/-- Exact Fano-plane Ramsey value: `vectorSpaceRamsey (ZMod 2) 2 2 = 3`. -/
theorem vectorSpaceRamsey_zmod2_two_two :
    vectorSpaceRamsey (ZMod 2) 2 2 = 3 := by
  have hle : vectorSpaceRamsey (ZMod 2) 2 2 ≤ 3 :=
    vectorSpaceRamsey_le_iff.mpr isVectorSpaceRamsey_zmod2_two_three
  have hgt : 2 < vectorSpaceRamsey (ZMod 2) 2 2 := two_lt_vectorSpaceRamsey_zmod2
  omega

private lemma zmod2_three_coloring_proper :
    ∀ u v : Fin 3 → ZMod 2, u ≠ 0 → v ≠ 0 → u ≠ v →
      let f : (Fin 3 → ZMod 2) → Fin 3 := fun w ↦
        if w = ![1, 1, 0] then 1 else if w = ![1, 0, 1] ∨ w = ![0, 1, 1] then 2 else 0
      ¬ (f u = f v ∧ f u = f (u + v)) := by
  decide

/-- Over `ZMod 2`, the Fano plane `ℙ (ZMod 2) (Fin 3 → ZMod 2)` has projective chromatic number
`3`. -/
theorem projectiveChromatic_zmod2_fin_three :
    projectiveChromatic (ZMod 2) 2 (Fin 3 → ZMod 2) = 3 := by
  have hgt : 2 < projectiveChromatic (ZMod 2) 2 (Fin 3 → ZMod 2) :=
    (lt_projectiveChromatic_iff_vectorSpaceRamsey_le (by omega)).mpr
      (by rw [vectorSpaceRamsey_zmod2_two_two])
  have hle : projectiveChromatic (ZMod 2) 2 (Fin 3 → ZMod 2) ≤ 3 := by
    rw [projectiveChromatic_le_iff (by omega)]
    let f : (Fin 3 → ZMod 2) → Fin 3 := fun w ↦
      if w = ![1, 1, 0] then 1 else if w = ![1, 0, 1] ∨ w = ![0, 1, 1] then 2 else 0
    have hf_scale : ∀ (a b : {v : Fin 3 → ZMod 2 // v ≠ 0}) (t : ZMod 2),
        a.1 = t • b.1 → f a.1 = f b.1 := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ t hab
      rcases zmod2_eq_zero_or_one t with rfl | rfl
      · rw [zero_smul] at hab; exact absurd hab ha
      · rw [one_smul] at hab; exact congrArg f hab
    let c : ℙ (ZMod 2) (Fin 3 → ZMod 2) → Fin 3 := Projectivization.lift (fun v ↦ f v.1) hf_scale
    refine ⟨c, fun W hW ⟨i, hi⟩ ↦ ?_⟩
    have hfin : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
    let b := Module.finBasisOfFinrankEq (ZMod 2) W hW
    let u : Fin 3 → ZMod 2 := (b 0 : Fin 3 → ZMod 2)
    let v : Fin 3 → ZMod 2 := (b 1 : Fin 3 → ZMod 2)
    have hu : u ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
    have hv : v ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
    have huv : u ≠ v := by
      intro heq
      have h01 : (0 : Fin 2) = 1 := b.injective (Subtype.ext heq)
      exact absurd h01 (by decide)
    have huv0 : u + v ≠ 0 := mt (zmod2_vec_add_eq_zero_iff u v).mp huv
    have huW : Projectivization.mk (ZMod 2) u hu ∈ W.projectivization :=
      (Submodule.mk_mem_projectivization_iff W hu).mpr (b 0).2
    have hvW : Projectivization.mk (ZMod 2) v hv ∈ W.projectivization :=
      (Submodule.mk_mem_projectivization_iff W hv).mpr (b 1).2
    have huvW : Projectivization.mk (ZMod 2) (u + v) huv0 ∈ W.projectivization :=
      (Submodule.mk_mem_projectivization_iff W huv0).mpr (W.add_mem (b 0).2 (b 1).2)
    have h1 := hi _ huW
    have h2 := hi _ hvW
    have h3 := hi _ huvW
    simp only [c, Projectivization.lift_mk] at h1 h2 h3
    exact zmod2_three_coloring_proper u v hu hv huv ⟨h1.trans h2.symm, h1.trans h3.symm⟩
  omega

private def isGoodZMod3 (v : Fin 3 → ZMod 3) : Bool :=
  decide ((∀ j, v j = 0 ∨ v j = 1) ∨ (∀ j, v j = 0 ∨ v j = 2))

private lemma zmod3_eq_one_or_two : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = 2 := by decide

private lemma isGoodZMod3_smul (a : ZMod 3) (ha : a ≠ 0) (v : Fin 3 → ZMod 3) :
    isGoodZMod3 (a • v) = isGoodZMod3 v := by
  rcases zmod3_eq_one_or_two a ha with rfl | rfl
  · simp
  · have h2 : ∀ x : ZMod 3, ((2 : ZMod 3) * x = 0 ∨ (2 : ZMod 3) * x = 1) ↔
        (x = 0 ∨ x = 2) := by decide
    have h2' : ∀ x : ZMod 3, ((2 : ZMod 3) * x = 0 ∨ (2 : ZMod 3) * x = 2) ↔
        (x = 0 ∨ x = 1) := by decide
    simp only [isGoodZMod3, Pi.smul_apply, smul_eq_mul, h2, h2', or_comm]

private lemma zmod3_hyperplane_witnesses :
    ∀ a : Fin 3 → ZMod 3, a ≠ 0 →
      (∃ v : Fin 3 → ZMod 3, v ≠ 0 ∧ isGoodZMod3 v = true ∧ ∑ j, a j * v j = 0) ∧
      (∃ w : Fin 3 → ZMod 3, w ≠ 0 ∧ isGoodZMod3 w = false ∧ ∑ j, a j * w j = 0) := by
  decide

/-- The projective plane `ℙ (ZMod 3) (Fin 3 → ZMod 3)` is properly `2`-colorable avoiding
`2`-dimensional subspaces (equivalently, lines of `4` points). -/
theorem isProjectiveColorable_zmod3_fin_three_two :
    IsProjectiveColorable (ZMod 3) 2 (Fin 3 → ZMod 3) 2 := by
  let f : {v : Fin 3 → ZMod 3 // v ≠ 0} → Fin 2 := fun v ↦
    if isGoodZMod3 v.1 then 0 else 1
  have hf : ∀ (a b : {v : Fin 3 → ZMod 3 // v ≠ 0}) (t : ZMod 3),
      a.1 = t • b.1 → f a = f b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t hab
    have ht : t ≠ 0 := by rintro rfl; rw [zero_smul] at hab; exact ha hab
    have hgood : isGoodZMod3 a = isGoodZMod3 b := by
      calc isGoodZMod3 a = isGoodZMod3 (t • b) := congrArg isGoodZMod3 hab
        _ = isGoodZMod3 b := isGoodZMod3_smul t ht b
    exact congrArg (fun g : Bool ↦ if g then (0 : Fin 2) else 1) hgood
  let c : ℙ (ZMod 3) (Fin 3 → ZMod 3) → Fin 2 := Projectivization.lift f hf
  refine ⟨c, fun W hW ⟨i, hi⟩ ↦ ?_⟩
  have hdual : Module.finrank (ZMod 3) W.dualAnnihilator = 1 := by
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    have hV : Module.finrank (ZMod 3) (Fin 3 → ZMod 3) = 3 := by simp
    omega
  have hne_bot : W.dualAnnihilator ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hdual
    omega
  obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hW_le_ker : W ≤ LinearMap.ker φ :=
    fun v hv ↦ (Submodule.mem_dualAnnihilator φ).mp hφ_mem v hv
  have hker_dim : Module.finrank (ZMod 3) (LinearMap.ker φ) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hV : Module.finrank (ZMod 3) (Fin 3 → ZMod 3) = 3 := by simp
    have hrange_ne : LinearMap.range φ ≠ ⊥ := by
      intro hb
      obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hφ_ne
      have hmem : φ v ∈ (⊥ : Submodule (ZMod 3) (ZMod 3)) := hb ▸ LinearMap.mem_range_self φ v
      exact hv ((Submodule.mem_bot (ZMod 3)).mp hmem)
    have hrange_pos : 1 ≤ Module.finrank (ZMod 3) (LinearMap.range φ) :=
      Submodule.one_le_finrank_iff.mpr hrange_ne
    have hrange_le : Module.finrank (ZMod 3) (LinearMap.range φ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range φ)
    omega
  have hW_eq_ker : W = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hW_le_ker (hW.trans hker_dim.symm)
  let a : Fin 3 → ZMod 3 := fun j ↦ φ (Pi.single j 1)
  have hφ_eval : ∀ v : Fin 3 → ZMod 3, φ v = ∑ j : Fin 3, a j * v j := by
    intro v
    have hv_sum : v = ∑ j : Fin 3, v j • Pi.single j (1 : ZMod 3) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hφ_ne
    refine LinearMap.ext fun v ↦ ?_
    rw [hφ_eval v, ha0]
    simp
  obtain ⟨⟨v, hv_ne, hv_good, hv_dot⟩, ⟨w, hw_ne, hw_bad, hw_dot⟩⟩ :=
    zmod3_hyperplane_witnesses a ha_ne
  have hvW : v ∈ W := by rw [hW_eq_ker, LinearMap.mem_ker, hφ_eval]; exact hv_dot
  have hwW : w ∈ W := by rw [hW_eq_ker, LinearMap.mem_ker, hφ_eval]; exact hw_dot
  have hcv : c (Projectivization.mk (ZMod 3) v hv_ne) = i :=
    hi _ ((Submodule.mk_mem_projectivization_iff W hv_ne).mpr hvW)
  have hcw : c (Projectivization.mk (ZMod 3) w hw_ne) = i :=
    hi _ ((Submodule.mk_mem_projectivization_iff W hw_ne).mpr hwW)
  simp only [c, Projectivization.lift_mk, f, hv_good, hw_bad] at hcv hcw
  exact absurd (hcv.trans hcw.symm) (by decide)

/-- Over `ZMod 3`, `ℙ (ZMod 3) (Fin 3 → ZMod 3)` has projective chromatic number `2`. -/
theorem projectiveChromatic_zmod3_fin_three :
    projectiveChromatic (ZMod 3) 2 (Fin 3 → ZMod 3) = 2 := by
  have hle : projectiveChromatic (ZMod 3) 2 (Fin 3 → ZMod 3) ≤ 2 :=
    (projectiveChromatic_le_iff (by omega)).mpr isProjectiveColorable_zmod3_fin_three_two
  have hgt : 1 < projectiveChromatic (ZMod 3) 2 (Fin 3 → ZMod 3) := by
    rw [lt_projectiveChromatic_iff_vectorSpaceRamsey_le (by omega), vectorSpaceRamsey_one_right]
    omega
  omega

/-- Over `ZMod 3`, `3 < vectorSpaceRamsey (ZMod 3) 2 2` (contrasting with
`vectorSpaceRamsey (ZMod 2) 2 2 = 3`). -/
theorem three_lt_vectorSpaceRamsey_zmod3 :
    3 < vectorSpaceRamsey (ZMod 3) 2 2 := by
  by_contra hle
  push Not at hle
  have hlt := (lt_projectiveChromatic_iff_vectorSpaceRamsey_le (by omega)).mpr hle
  rw [projectiveChromatic_zmod3_fin_three] at hlt
  omega

/-- Separation witness for `Combinatorics.IsVectorSpaceRamsey` on nontrivial finite fields
`ZMod 2` and `ZMod 3`: `IsVectorSpaceRamsey (ZMod 2) 2 (Fin 2) 3` holds whereas
`IsVectorSpaceRamsey (ZMod 3) 2 (Fin 2) 3` fails. -/
theorem exists_nontrivial_vectorSpaceRamsey_separation :
    Nontrivial (ZMod 2) ∧ Nontrivial (ZMod 3) ∧
      IsVectorSpaceRamsey (ZMod 2) 2 (Fin 2) 3 ∧
      ¬ IsVectorSpaceRamsey (ZMod 3) 2 (Fin 2) 3 := by
  refine ⟨inferInstance, inferInstance, isVectorSpaceRamsey_zmod2_two_three, ?_⟩
  rw [← isProjectiveColorable_fin_iff_not_isVectorSpaceRamsey]
  exact isProjectiveColorable_zmod3_fin_three_two

end Witnesses

end Combinatorics

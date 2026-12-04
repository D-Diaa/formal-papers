module

public import PaperLib.Combinatorics.PolynomialMethod.MultilinearRank
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Vanishing-Subspace Trilinear Slice Rank

This module develops the Tao–Sawin vanishing-subspace formulation of slice rank for trilinear
forms over a field, proves its equivalence with coordinate slice decompositions, and establishes
pullback, tensor-pushforward, and scalar-extension monotonicity under standard Lean axioms.

1. **Pullbacks and Vanishing Subspaces (`LinearMap.compl₁₂₃`, `LinearMap.IsVanishingTriple`,
   `LinearMap.HasTrilinearSliceRankLe`, `LinearMap.trilinearSliceRank`)**:
   - A triple of subspaces `(V₁, V₂, V₃)` is a vanishing triple for
     `T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K` if `T` vanishes on `V₁ × V₂ × V₃`.
   - `T.HasTrilinearSliceRankLe r` requires a vanishing triple `(V₁, V₂, V₃)` whose quotients
     `Uᵢ ⧸ Vᵢ` are all `Module.Finite K` with codimension sum at most `r`, guarding Mathlib's
     totalized `Module.finrank` on infinite-dimensional spaces.
   - Pullback monotonicity along arbitrary linear maps
     (`LinearMap.HasTrilinearSliceRankLe.compl₁₂₃`, `LinearMap.trilinearSliceRank_comp_le`) and
     invariance under linear equivalences (`LinearMap.trilinearSliceRank_equiv_eq`).
2. **Slice-Sum Equivalence and Scalar Extension**:
   - Equivalence between vanishing triples and explicit slice decompositions
     (`LinearMap.hasTrilinearSliceRankLe_iff_exists_sliceSum`), and equality with coordinate
     `sliceRank` in any equal-cardinality finite bases
     (`LinearMap.sliceRank_basis_eq_trilinearSliceRank`).
   - Scalar-extension construction `LinearMap.trilinearBaseChange` and monotonicity
     `LinearMap.trilinearSliceRank_baseChange_le`.
3. **Tensor-Product Trilinear Forms (`TensorProduct.trilinearForm`,
   `TensorProduct.trilinearSliceRank_map_le`)**:
   - Canonical trilinear form on `Module.Dual K U × Module.Dual K V × Module.Dual K W` associated
     to a tensor in `U ⊗[K] (V ⊗[K] W)` and pushforward monotonicity along linear maps.
4. **Non-Vacuity and Sharpness Witnesses**:
   - Vanishing slice rank of the zero trilinear form (`LinearMap.trilinearSliceRank_zero`,
     `LinearMap.trilinearSliceRank_zero_finTwo_rat`) and full slice rank `2` of the diagonal
     coordinatewise product form on `Fin 2 → ℚ` (`LinearMap.diagTrilinearForm`,
     `LinearMap.trilinearSliceRank_diagTrilinearForm_finTwo_rat`).

## Main declarations

* `LinearMap.compl₁₂₃`, `LinearMap.compl₁₂₃_def`, `LinearMap.IsVanishingTriple`,
  `LinearMap.HasTrilinearSliceRankLe`, `LinearMap.trilinearSliceRank`
* `LinearMap.trilinearSliceRank_comp_le`, `LinearMap.trilinearSliceRank_equiv_eq`,
  `LinearMap.hasTrilinearSliceRankLe_iff_exists_sliceSum`,
  `LinearMap.sliceRank_basis_eq_trilinearSliceRank`
* `LinearMap.trilinearBaseChange`, `LinearMap.trilinearSliceRank_baseChange_le`
* `TensorProduct.trilinearForm`, `TensorProduct.trilinearForm_map`,
  `TensorProduct.trilinearSliceRank_map_le`
* `LinearMap.trilinearSliceRank_zero_finTwo_rat`,
  `LinearMap.trilinearSliceRank_diagTrilinearForm_finTwo_rat`

## Source correspondence

* Tao and Sawin (2016), *Notes on the "slice rank" of tensors* (vanishing-subspace
  characterization of slice rank; see `\ref{thm:trilinear-slice-rank-slice-sum}` and
  `\ref{cor:trilinear-slice-rank-basis}`).
* Blasiak, Church, Cohn, Grochow, Naslund, Sawin, and Umans (2017), *On cap sets and the
  group-theoretic approach to matrix multiplication*, Discrete Anal. 2017:3, Section 4
  (`\ref{prop:trilinear-slice-rank-monotonicity}`, `\ref{prop:tensor-trilinear-pushforward}`).
-/

public section

open scoped TensorProduct

/-! ### 1. Pullbacks and Vanishing-Subspace Trilinear Slice Rank -/

namespace LinearMap

section Pullback

variable {R M₁ M₂ M₃ N₁ N₂ N₃ P : Type*} [CommSemiring R]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
  [AddCommMonoid N₁] [AddCommMonoid N₂] [AddCommMonoid N₃] [AddCommMonoid P]
  [Module R M₁] [Module R M₂] [Module R M₃]
  [Module R N₁] [Module R N₂] [Module R N₃] [Module R P]

/-- Pullback of a trilinear map `T` along three linear maps `f₁`, `f₂`, `f₃`. -/
def compl₁₂₃ (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P)
    (f₁ : N₁ →ₗ[R] M₁) (f₂ : N₂ →ₗ[R] M₂) (f₃ : N₃ →ₗ[R] M₃) :
    N₁ →ₗ[R] N₂ →ₗ[R] N₃ →ₗ[R] P where
  toFun x := (T (f₁ x)).compl₁₂ f₂ f₃
  map_add' x₁ x₂ := by ext y z; simp
  map_smul' c x := by ext y z; simp

/-- Definitional expansion of `LinearMap.compl₁₂₃`. -/
theorem compl₁₂₃_def (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P)
    (f₁ : N₁ →ₗ[R] M₁) (f₂ : N₂ →ₗ[R] M₂) (f₃ : N₃ →ₗ[R] M₃) :
    T.compl₁₂₃ f₁ f₂ f₃ =
      { toFun := fun x ↦ (T (f₁ x)).compl₁₂ f₂ f₃
        map_add' := fun x₁ x₂ ↦ by ext y z; simp
        map_smul' := fun c x ↦ by ext y z; simp } := by
  rfl

@[simp, grind =]
theorem compl₁₂₃_apply (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P)
    (f₁ : N₁ →ₗ[R] M₁) (f₂ : N₂ →ₗ[R] M₂) (f₃ : N₃ →ₗ[R] M₃)
    (x : N₁) (y : N₂) (z : N₃) :
    T.compl₁₂₃ f₁ f₂ f₃ x y z = T (f₁ x) (f₂ y) (f₃ z) := by
  rfl

@[simp]
theorem compl₁₂₃_id (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] P) :
    T.compl₁₂₃ LinearMap.id LinearMap.id LinearMap.id = T := by
  ext x y z
  simp

end Pullback

section TrilinearSliceRank

variable {K U₁ U₂ U₃ : Type*} [Field K]
  [AddCommGroup U₁] [AddCommGroup U₂] [AddCommGroup U₃]
  [Module K U₁] [Module K U₂] [Module K U₃]

/-- A triple of subspaces `(V₁, V₂, V₃)` is a *vanishing triple* for a trilinear form
`T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K` if `T x y z = 0` for all `x ∈ V₁`, `y ∈ V₂`, `z ∈ V₃`. -/
def IsVanishingTriple (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K)
    (V₁ : Submodule K U₁) (V₂ : Submodule K U₂) (V₃ : Submodule K U₃) : Prop :=
  ∀ x ∈ V₁, ∀ y ∈ V₂, ∀ z ∈ V₃, T x y z = 0

/-- Definitional expansion of `LinearMap.IsVanishingTriple`. -/
theorem isVanishingTriple_def (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K)
    (V₁ : Submodule K U₁) (V₂ : Submodule K U₂) (V₃ : Submodule K U₃) :
    T.IsVanishingTriple V₁ V₂ V₃ = (∀ x ∈ V₁, ∀ y ∈ V₂, ∀ z ∈ V₃, T x y z = 0) := by
  rfl

@[simp, grind =]
theorem isVanishingTriple_iff (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K)
    (V₁ : Submodule K U₁) (V₂ : Submodule K U₂) (V₃ : Submodule K U₃) :
    T.IsVanishingTriple V₁ V₂ V₃ ↔ ∀ x ∈ V₁, ∀ y ∈ V₂, ∀ z ∈ V₃, T x y z = 0 :=
  Iff.rfl

/-- Shrinking any subspace in a vanishing triple preserves the vanishing property. -/
theorem IsVanishingTriple.mono {T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K}
    {V₁ W₁ : Submodule K U₁} {V₂ W₂ : Submodule K U₂} {V₃ W₃ : Submodule K U₃}
    (h : T.IsVanishingTriple V₁ V₂ V₃)
    (h₁ : W₁ ≤ V₁) (h₂ : W₂ ≤ V₂) (h₃ : W₃ ≤ V₃) :
    T.IsVanishingTriple W₁ W₂ W₃ :=
  fun x hx y hy z hz ↦ h x (h₁ hx) y (h₂ hy) z (h₃ hz)

/-- Vanishing triples pull back under linear maps via `Submodule.comap`. -/
theorem IsVanishingTriple.compl₁₂₃ {U₁' U₂' U₃' : Type*}
    [AddCommGroup U₁'] [AddCommGroup U₂'] [AddCommGroup U₃']
    [Module K U₁'] [Module K U₂'] [Module K U₃']
    {T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K}
    {V₁ : Submodule K U₁} {V₂ : Submodule K U₂} {V₃ : Submodule K U₃}
    (h : T.IsVanishingTriple V₁ V₂ V₃)
    (f₁ : U₁' →ₗ[K] U₁) (f₂ : U₂' →ₗ[K] U₂) (f₃ : U₃' →ₗ[K] U₃) :
    (T.compl₁₂₃ f₁ f₂ f₃).IsVanishingTriple
      (V₁.comap f₁) (V₂.comap f₂) (V₃.comap f₃) :=
  fun x hx y hy z hz ↦ h (f₁ x) hx (f₂ y) hy (f₃ z) hz

/-- A trilinear form `T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K` has *trilinear slice rank at most `r`*
if it admits a vanishing triple `(V₁, V₂, V₃)` whose quotients `Uᵢ ⧸ Vᵢ` are finite-dimensional
with codimensions summing to at most `r`. -/
def HasTrilinearSliceRankLe (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) (r : ℕ) : Prop :=
  ∃ (V₁ : Submodule K U₁) (V₂ : Submodule K U₂) (V₃ : Submodule K U₃),
    T.IsVanishingTriple V₁ V₂ V₃ ∧
    Module.Finite K (U₁ ⧸ V₁) ∧ Module.Finite K (U₂ ⧸ V₂) ∧ Module.Finite K (U₃ ⧸ V₃) ∧
    Module.finrank K (U₁ ⧸ V₁) + Module.finrank K (U₂ ⧸ V₂) +
      Module.finrank K (U₃ ⧸ V₃) ≤ r

/-- Definitional expansion of `LinearMap.HasTrilinearSliceRankLe`. -/
theorem hasTrilinearSliceRankLe_def (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) (r : ℕ) :
    T.HasTrilinearSliceRankLe r ↔
      ∃ (V₁ : Submodule K U₁) (V₂ : Submodule K U₂) (V₃ : Submodule K U₃),
        T.IsVanishingTriple V₁ V₂ V₃ ∧
        Module.Finite K (U₁ ⧸ V₁) ∧ Module.Finite K (U₂ ⧸ V₂) ∧ Module.Finite K (U₃ ⧸ V₃) ∧
        Module.finrank K (U₁ ⧸ V₁) + Module.finrank K (U₂ ⧸ V₂) +
          Module.finrank K (U₃ ⧸ V₃) ≤ r :=
  Iff.rfl

/-- `HasTrilinearSliceRankLe` is monotone in the upper bound `r`. -/
theorem HasTrilinearSliceRankLe.mono {T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K} {r s : ℕ}
    (h : T.HasTrilinearSliceRankLe r) (hrs : r ≤ s) :
    T.HasTrilinearSliceRankLe s := by
  rcases (hasTrilinearSliceRankLe_def T r).mp h with
    ⟨V₁, V₂, V₃, hvan, hfin₁, hfin₂, hfin₃, hsum⟩
  exact (hasTrilinearSliceRankLe_def T s).mpr
    ⟨V₁, V₂, V₃, hvan, hfin₁, hfin₂, hfin₃, hsum.trans hrs⟩

private lemma finite_and_finrank_quotient_comap_le {U U' : Type*}
    [AddCommGroup U] [AddCommGroup U'] [Module K U] [Module K U']
    (f : U' →ₗ[K] U) (V : Submodule K U) [Module.Finite K (U ⧸ V)] :
    Module.Finite K (U' ⧸ V.comap f) ∧
      Module.finrank K (U' ⧸ V.comap f) ≤ Module.finrank K (U ⧸ V) := by
  let q : U' →ₗ[K] U ⧸ V := V.mkQ.comp f
  have hker : LinearMap.ker q = V.comap f := by
    ext x
    simp [q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let e : (U' ⧸ V.comap f) ≃ₗ[K] LinearMap.range q :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans q.quotKerEquivRange
  have : Module.Finite K (LinearMap.range q) := inferInstance
  exact ⟨Module.Finite.equiv e.symm,
    (LinearEquiv.finrank_eq e).trans_le (Submodule.finrank_le _)⟩

/-- `HasTrilinearSliceRankLe` is preserved under pullback along arbitrary linear maps, even when
the spaces are infinite-dimensional. -/
theorem HasTrilinearSliceRankLe.compl₁₂₃ {U₁' U₂' U₃' : Type*}
    [AddCommGroup U₁'] [AddCommGroup U₂'] [AddCommGroup U₃']
    [Module K U₁'] [Module K U₂'] [Module K U₃']
    {T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K} {r : ℕ}
    (h : T.HasTrilinearSliceRankLe r)
    (f₁ : U₁' →ₗ[K] U₁) (f₂ : U₂' →ₗ[K] U₂) (f₃ : U₃' →ₗ[K] U₃) :
    (T.compl₁₂₃ f₁ f₂ f₃).HasTrilinearSliceRankLe r := by
  rcases (hasTrilinearSliceRankLe_def T r).mp h with
    ⟨V₁, V₂, V₃, hvan, hfin₁, hfin₂, hfin₃, hsum⟩
  obtain ⟨hf₁, hd₁⟩ := finite_and_finrank_quotient_comap_le f₁ V₁
  obtain ⟨hf₂, hd₂⟩ := finite_and_finrank_quotient_comap_le f₂ V₂
  obtain ⟨hf₃, hd₃⟩ := finite_and_finrank_quotient_comap_le f₃ V₃
  refine (hasTrilinearSliceRankLe_def _ r).mpr
    ⟨V₁.comap f₁, V₂.comap f₂, V₃.comap f₃, hvan.compl₁₂₃ f₁ f₂ f₃, hf₁, hf₂, hf₃, ?_⟩
  omega

/-- **Tao–Sawin Vanishing-Subspace Slice Rank**: minimum `r : ℕ` for which `T` admits a
finite-codimension vanishing triple `(V₁, V₂, V₃)` with codimension sum at most `r`. -/
noncomputable def trilinearSliceRank (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) : ℕ :=
  sInf {r : ℕ | T.HasTrilinearSliceRankLe r}

/-- Definitional expansion of `LinearMap.trilinearSliceRank`. -/
theorem trilinearSliceRank_def (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) :
    T.trilinearSliceRank =
      sInf {r : ℕ | ∃ (V₁ : Submodule K U₁) (V₂ : Submodule K U₂) (V₃ : Submodule K U₃),
        T.IsVanishingTriple V₁ V₂ V₃ ∧
        Module.Finite K (U₁ ⧸ V₁) ∧ Module.Finite K (U₂ ⧸ V₂) ∧ Module.Finite K (U₃ ⧸ V₃) ∧
        Module.finrank K (U₁ ⧸ V₁) + Module.finrank K (U₂ ⧸ V₂) +
          Module.finrank K (U₃ ⧸ V₃) ≤ r} := by
  rfl

private lemma finrank_quotient_top (U : Type*) [AddCommGroup U] [Module K U] :
    Module.finrank K (U ⧸ (⊤ : Submodule K U)) = 0 := by
  have : Subsingleton (U ⧸ (⊤ : Submodule K U)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

/-- The zero trilinear form has `HasTrilinearSliceRankLe 0`. -/
theorem hasTrilinearSliceRankLe_zero :
    (0 : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K).HasTrilinearSliceRankLe 0 := by
  refine (hasTrilinearSliceRankLe_def 0 0).mpr
    ⟨⊤, ⊤, ⊤, fun _ _ _ _ _ _ ↦ rfl, inferInstance, inferInstance, inferInstance, ?_⟩
  simp [finrank_quotient_top]

@[simp]
theorem trilinearSliceRank_zero :
    (0 : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K).trilinearSliceRank = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le hasTrilinearSliceRankLe_zero)

/-- Any trilinear form whose first factor is finite-dimensional has a finite slice rank. -/
theorem exists_hasTrilinearSliceRankLe_of_finite_left
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) [Module.Finite K U₁] :
    T.HasTrilinearSliceRankLe (Module.finrank K U₁) := by
  refine (hasTrilinearSliceRankLe_def T _).mpr ⟨⊥, ⊤, ⊤, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y _ z _
    rw [(Submodule.mem_bot K).mp hx, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  · exact Module.Finite.equiv (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  · infer_instance
  · infer_instance
  · rw [LinearEquiv.finrank_eq (Submodule.quotEquivOfEqBot ⊥ rfl),
      finrank_quotient_top, finrank_quotient_top]
    omega

/-- Any trilinear form whose second factor is finite-dimensional has a finite slice rank. -/
theorem exists_hasTrilinearSliceRankLe_of_finite_mid
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) [Module.Finite K U₂] :
    T.HasTrilinearSliceRankLe (Module.finrank K U₂) := by
  refine (hasTrilinearSliceRankLe_def T _).mpr ⟨⊤, ⊥, ⊤, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ y hy z _
    rw [(Submodule.mem_bot K).mp hy, map_zero, LinearMap.zero_apply]
  · infer_instance
  · exact Module.Finite.equiv (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  · infer_instance
  · rw [LinearEquiv.finrank_eq (Submodule.quotEquivOfEqBot ⊥ rfl),
      finrank_quotient_top, finrank_quotient_top]
    omega

/-- Any trilinear form whose third factor is finite-dimensional has a finite slice rank. -/
theorem exists_hasTrilinearSliceRankLe_of_finite_right
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) [Module.Finite K U₃] :
    T.HasTrilinearSliceRankLe (Module.finrank K U₃) := by
  refine (hasTrilinearSliceRankLe_def T _).mpr ⟨⊤, ⊤, ⊥, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ y _ z hz
    rw [(Submodule.mem_bot K).mp hz, map_zero]
  · infer_instance
  · infer_instance
  · exact Module.Finite.equiv (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  · rw [LinearEquiv.finrank_eq (Submodule.quotEquivOfEqBot ⊥ rfl),
      finrank_quotient_top, finrank_quotient_top]
    omega

/-- Whenever `T` admits at least one finite-codimension vanishing triple, `T.trilinearSliceRank`
itself witnesses `T.HasTrilinearSliceRankLe`. -/
theorem hasTrilinearSliceRankLe_trilinearSliceRank_of_exists
    {T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K} (h : ∃ r, T.HasTrilinearSliceRankLe r) :
    T.HasTrilinearSliceRankLe T.trilinearSliceRank :=
  Nat.sInf_mem (s := {r : ℕ | T.HasTrilinearSliceRankLe r}) h

/-- Characterization of `T.trilinearSliceRank ≤ r` assuming `T` has finite slice rank. -/
theorem trilinearSliceRank_le_iff_of_exists
    {T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K} (h : ∃ s, T.HasTrilinearSliceRankLe s) (r : ℕ) :
    T.trilinearSliceRank ≤ r ↔ T.HasTrilinearSliceRankLe r :=
  ⟨fun hle ↦ (hasTrilinearSliceRankLe_trilinearSliceRank_of_exists h).mono hle,
    fun hr ↦ Nat.sInf_le hr⟩

/-- Characterization of `T.trilinearSliceRank ≤ r` for finite-dimensional spaces. -/
theorem trilinearSliceRank_le_iff [Module.Finite K U₁]
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) (r : ℕ) :
    T.trilinearSliceRank ≤ r ↔ T.HasTrilinearSliceRankLe r :=
  trilinearSliceRank_le_iff_of_exists ⟨_, exists_hasTrilinearSliceRankLe_of_finite_left T⟩ r

/-- Lower bound characterization of `T.trilinearSliceRank`. -/
theorem le_trilinearSliceRank_iff_of_exists
    {T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K} (h : ∃ s, T.HasTrilinearSliceRankLe s) (r : ℕ) :
    r ≤ T.trilinearSliceRank ↔ ∀ s < r, ¬ T.HasTrilinearSliceRankLe s := by
  constructor
  · intro hr s hs hbad
    have hle := (trilinearSliceRank_le_iff_of_exists h s).mpr hbad
    omega
  · intro hall
    by_contra hlt
    push Not at hlt
    exact hall T.trilinearSliceRank hlt (hasTrilinearSliceRankLe_trilinearSliceRank_of_exists h)

/-- Lower bound characterization of `T.trilinearSliceRank` when `U₁` is finite-dimensional. -/
theorem le_trilinearSliceRank_iff [Module.Finite K U₁]
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) (r : ℕ) :
    r ≤ T.trilinearSliceRank ↔ ∀ s < r, ¬ T.HasTrilinearSliceRankLe s :=
  le_trilinearSliceRank_iff_of_exists ⟨_, exists_hasTrilinearSliceRankLe_of_finite_left T⟩ r

/-- `T.trilinearSliceRank` is at most `Module.finrank K U₁`. -/
theorem trilinearSliceRank_le_finrank_left [Module.Finite K U₁]
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) :
    T.trilinearSliceRank ≤ Module.finrank K U₁ :=
  (trilinearSliceRank_le_iff T _).mpr (exists_hasTrilinearSliceRankLe_of_finite_left T)

/-- `T.trilinearSliceRank` is at most `Module.finrank K U₂`. -/
theorem trilinearSliceRank_le_finrank_mid [Module.Finite K U₂]
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) :
    T.trilinearSliceRank ≤ Module.finrank K U₂ :=
  (trilinearSliceRank_le_iff_of_exists
    ⟨_, exists_hasTrilinearSliceRankLe_of_finite_mid T⟩ _).mpr
    (exists_hasTrilinearSliceRankLe_of_finite_mid T)

/-- `T.trilinearSliceRank` is at most `Module.finrank K U₃`. -/
theorem trilinearSliceRank_le_finrank_right [Module.Finite K U₃]
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) :
    T.trilinearSliceRank ≤ Module.finrank K U₃ :=
  (trilinearSliceRank_le_iff_of_exists
    ⟨_, exists_hasTrilinearSliceRankLe_of_finite_right T⟩ _).mpr
    (exists_hasTrilinearSliceRankLe_of_finite_right T)

/-- Pullback monotonicity for `trilinearSliceRank` whenever `T` has finite slice rank
(in particular, even when `Uᵢ` and `U'ᵢ` are infinite-dimensional). -/
theorem trilinearSliceRank_comp_le {U₁' U₂' U₃' : Type*}
    [AddCommGroup U₁'] [AddCommGroup U₂'] [AddCommGroup U₃']
    [Module K U₁'] [Module K U₂'] [Module K U₃']
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) (hfin : ∃ r, T.HasTrilinearSliceRankLe r)
    (f₁ : U₁' →ₗ[K] U₁) (f₂ : U₂' →ₗ[K] U₂) (f₃ : U₃' →ₗ[K] U₃) :
    (T.compl₁₂₃ f₁ f₂ f₃).trilinearSliceRank ≤ T.trilinearSliceRank :=
  Nat.sInf_le ((hasTrilinearSliceRankLe_trilinearSliceRank_of_exists hfin).compl₁₂₃ f₁ f₂ f₃)

/-- Pullback monotonicity when `U₁` is finite-dimensional. -/
theorem trilinearSliceRank_comp_le_of_finite_left {U₁' U₂' U₃' : Type*}
    [AddCommGroup U₁'] [AddCommGroup U₂'] [AddCommGroup U₃']
    [Module K U₁'] [Module K U₂'] [Module K U₃']
    [Module.Finite K U₁]
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K)
    (f₁ : U₁' →ₗ[K] U₁) (f₂ : U₂' →ₗ[K] U₂) (f₃ : U₃' →ₗ[K] U₃) :
    (T.compl₁₂₃ f₁ f₂ f₃).trilinearSliceRank ≤ T.trilinearSliceRank :=
  trilinearSliceRank_comp_le T ⟨_, exists_hasTrilinearSliceRankLe_of_finite_left T⟩ f₁ f₂ f₃

/-- Trilinear slice rank is invariant under linear equivalences in all three arguments,
unconditionally. -/
theorem trilinearSliceRank_equiv_eq {U₁' U₂' U₃' : Type*}
    [AddCommGroup U₁'] [AddCommGroup U₂'] [AddCommGroup U₃']
    [Module K U₁'] [Module K U₂'] [Module K U₃']
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K)
    (e₁ : U₁' ≃ₗ[K] U₁) (e₂ : U₂' ≃ₗ[K] U₂) (e₃ : U₃' ≃ₗ[K] U₃) :
    (T.compl₁₂₃ e₁.toLinearMap e₂.toLinearMap e₃.toLinearMap).trilinearSliceRank =
      T.trilinearSliceRank := by
  have hset : {r : ℕ | (T.compl₁₂₃ e₁.toLinearMap e₂.toLinearMap
      e₃.toLinearMap).HasTrilinearSliceRankLe r} =
      {r : ℕ | T.HasTrilinearSliceRankLe r} := by
    ext r
    constructor
    · intro hr
      have hback := hr.compl₁₂₃ e₁.symm.toLinearMap e₂.symm.toLinearMap e₃.symm.toLinearMap
      have heq : (T.compl₁₂₃ e₁.toLinearMap e₂.toLinearMap e₃.toLinearMap).compl₁₂₃
          e₁.symm.toLinearMap e₂.symm.toLinearMap e₃.symm.toLinearMap = T := by
        ext x y z
        simp
      rwa [heq] at hback
    · exact fun hr ↦ hr.compl₁₂₃ e₁.toLinearMap e₂.toLinearMap e₃.toLinearMap
  change sInf {r : ℕ | (T.compl₁₂₃ e₁.toLinearMap e₂.toLinearMap
      e₃.toLinearMap).HasTrilinearSliceRankLe r} =
    sInf {r : ℕ | T.HasTrilinearSliceRankLe r}
  rw [hset]

/-! ### 2. Slice-Sum Equivalence, Coordinate Bases, and Scalar Extension -/

private noncomputable def bilinOfCoord {ι : Type*} {V W : Type*}
    [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (b₁ : Module.Basis ι K V) (b₂ : Module.Basis ι K W) (g : ι → ι → K) :
    V →ₗ[K] W →ₗ[K] K :=
  b₁.constr K fun j ↦ b₂.constr K fun l ↦ g j l

private lemma bilinOfCoord_basis {ι : Type*} {V W : Type*}
    [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (b₁ : Module.Basis ι K V) (b₂ : Module.Basis ι K W) (g : ι → ι → K)
    (j l : ι) :
    bilinOfCoord b₁ b₂ g (b₁ j) (b₂ l) = g j l := by
  simp only [bilinOfCoord, Module.Basis.constr_basis]

/-- Explicit slice-sum characterization of `HasTrilinearSliceRankLe`, valid for arbitrary
(possibly infinite-dimensional) vector spaces. -/
theorem hasTrilinearSliceRankLe_iff_exists_sliceSum
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) (r : ℕ) :
    T.HasTrilinearSliceRankLe r ↔
      ∃ (r₁ r₂ r₃ : ℕ), r₁ + r₂ + r₃ ≤ r ∧
        ∃ (φ₁ : Fin r₁ → Module.Dual K U₁) (G₁ : Fin r₁ → U₂ →ₗ[K] U₃ →ₗ[K] K)
          (φ₂ : Fin r₂ → Module.Dual K U₂) (G₂ : Fin r₂ → U₁ →ₗ[K] U₃ →ₗ[K] K)
          (φ₃ : Fin r₃ → Module.Dual K U₃) (G₃ : Fin r₃ → U₁ →ₗ[K] U₂ →ₗ[K] K),
          ∀ x y z, T x y z =
            (∑ a : Fin r₁, φ₁ a x * G₁ a y z) +
            (∑ b : Fin r₂, φ₂ b y * G₂ b x z) +
            (∑ c : Fin r₃, φ₃ c z * G₃ c x y) := by
  classical
  constructor
  · intro hr
    rcases (hasTrilinearSliceRankLe_def T r).mp hr with
      ⟨V₁, V₂, V₃, hvan, hfin₁, hfin₂, hfin₃, hsum⟩
    let r₁ := Module.finrank K (U₁ ⧸ V₁)
    let r₂ := Module.finrank K (U₂ ⧸ V₂)
    let r₃ := Module.finrank K (U₃ ⧸ V₃)
    let c₁ : Module.Basis (Fin r₁) K (U₁ ⧸ V₁) := Module.finBasis K (U₁ ⧸ V₁)
    let c₂ : Module.Basis (Fin r₂) K (U₂ ⧸ V₂) := Module.finBasis K (U₂ ⧸ V₂)
    let c₃ : Module.Basis (Fin r₃) K (U₃ ⧸ V₃) := Module.finBasis K (U₃ ⧸ V₃)
    choose u₁ hu₁ using fun a : Fin r₁ ↦ Submodule.Quotient.mk_surjective V₁ (c₁ a)
    choose u₂ hu₂ using fun b : Fin r₂ ↦ Submodule.Quotient.mk_surjective V₂ (c₂ b)
    choose u₃ hu₃ using fun c : Fin r₃ ↦ Submodule.Quotient.mk_surjective V₃ (c₃ c)
    let p₁ : U₁ →ₗ[K] U₁ := (c₁.constr K u₁).comp V₁.mkQ
    let p₂ : U₂ →ₗ[K] U₂ := (c₂.constr K u₂).comp V₂.mkQ
    let p₃ : U₃ →ₗ[K] U₃ := (c₃.constr K u₃).comp V₃.mkQ
    have hsec₁ : ∀ w : U₁ ⧸ V₁, V₁.mkQ (c₁.constr K u₁ w) = w := by
      have hcomp : V₁.mkQ.comp (c₁.constr K u₁) = LinearMap.id :=
        c₁.ext fun a ↦ by simp [Submodule.mkQ_apply, hu₁ a]
      exact fun w ↦ LinearMap.congr_fun hcomp w
    have hsec₂ : ∀ w : U₂ ⧸ V₂, V₂.mkQ (c₂.constr K u₂ w) = w := by
      have hcomp : V₂.mkQ.comp (c₂.constr K u₂) = LinearMap.id :=
        c₂.ext fun b ↦ by simp [Submodule.mkQ_apply, hu₂ b]
      exact fun w ↦ LinearMap.congr_fun hcomp w
    have hsec₃ : ∀ w : U₃ ⧸ V₃, V₃.mkQ (c₃.constr K u₃ w) = w := by
      have hcomp : V₃.mkQ.comp (c₃.constr K u₃) = LinearMap.id :=
        c₃.ext fun c ↦ by simp [Submodule.mkQ_apply, hu₃ c]
      exact fun w ↦ LinearMap.congr_fun hcomp w
    have hmem₁ : ∀ x : U₁, x - p₁ x ∈ V₁ := fun x ↦ by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
      dsimp only [p₁]
      rw [LinearMap.comp_apply, hsec₁, sub_self]
    have hmem₂ : ∀ y : U₂, y - p₂ y ∈ V₂ := fun y ↦ by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
      dsimp only [p₂]
      rw [LinearMap.comp_apply, hsec₂, sub_self]
    have hmem₃ : ∀ z : U₃, z - p₃ z ∈ V₃ := fun z ↦ by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
      dsimp only [p₃]
      rw [LinearMap.comp_apply, hsec₃, sub_self]
    let φ₁ : Fin r₁ → Module.Dual K U₁ := fun a ↦ (c₁.coord a).comp V₁.mkQ
    let φ₂ : Fin r₂ → Module.Dual K U₂ := fun b ↦ (c₂.coord b).comp V₂.mkQ
    let φ₃ : Fin r₃ → Module.Dual K U₃ := fun c ↦ (c₃.coord c).comp V₃.mkQ
    let G₁ : Fin r₁ → U₂ →ₗ[K] U₃ →ₗ[K] K := fun a ↦ T (u₁ a)
    let G₂ : Fin r₂ → U₁ →ₗ[K] U₃ →ₗ[K] K := fun b ↦
      (T.compl₁₂₃ (LinearMap.id - p₁) LinearMap.id LinearMap.id).flip (u₂ b)
    let G₃ : Fin r₃ → U₁ →ₗ[K] U₂ →ₗ[K] K := fun c ↦
      { toFun := fun x ↦
          { toFun := fun y ↦ T (x - p₁ x) (y - p₂ y) (u₃ c)
            map_add' := fun y₁ y₂ ↦ by simp [sub_add_sub_comm]
            map_smul' := fun k y ↦ by simp [← smul_sub] }
        map_add' := fun x₁ x₂ ↦ by ext y; simp [sub_add_sub_comm]
        map_smul' := fun k x ↦ by ext y; simp [← smul_sub] }
    refine ⟨r₁, r₂, r₃, hsum, φ₁, G₁, φ₂, G₂, φ₃, G₃, fun x y z ↦ ?_⟩
    have hvan0 : T (x - p₁ x) (y - p₂ y) (z - p₃ z) = 0 :=
      hvan (x - p₁ x) (hmem₁ x) (y - p₂ y) (hmem₂ y) (z - p₃ z) (hmem₃ z)
    have hsplit : T x y z =
        T (p₁ x) y z + T (x - p₁ x) (p₂ y) z + T (x - p₁ x) (y - p₂ y) (p₃ z) := by
      have h3 : T (x - p₁ x) (y - p₂ y) (p₃ z) = T (x - p₁ x) (y - p₂ y) z := by
        have hsub : T (x - p₁ x) (y - p₂ y) z - T (x - p₁ x) (y - p₂ y) (p₃ z) = 0 := by
          simpa [map_sub] using hvan0
        exact (sub_eq_zero.mp hsub).symm
      have h2 : T (x - p₁ x) (p₂ y) z + T (x - p₁ x) (y - p₂ y) z = T (x - p₁ x) y z := by
        rw [← LinearMap.add_apply, ← map_add, add_sub_cancel]
      have h1 : T (p₁ x) y z + T (x - p₁ x) y z = T x y z := by
        have h := LinearMap.add_apply (T (p₁ x)) (T (x - p₁ x)) y
        rw [← map_add, add_sub_cancel] at h
        simp only [← LinearMap.add_apply, h]
      rw [add_assoc, h3, h2, h1]
    have hp₁ : p₁ x = ∑ a : Fin r₁, φ₁ a x • u₁ a := by
      have hrep := c₁.sum_repr (V₁.mkQ x)
      calc p₁ x = (c₁.constr K u₁) (V₁.mkQ x) := rfl
        _ = (c₁.constr K u₁) (∑ a : Fin r₁, c₁.repr (V₁.mkQ x) a • c₁ a) := by rw [hrep]
        _ = ∑ a : Fin r₁, c₁.repr (V₁.mkQ x) a • (c₁.constr K u₁) (c₁ a) := by simp
        _ = ∑ a : Fin r₁, φ₁ a x • u₁ a := by simp [φ₁]
    have hp₂ : p₂ y = ∑ b : Fin r₂, φ₂ b y • u₂ b := by
      have hrep := c₂.sum_repr (V₂.mkQ y)
      calc p₂ y = (c₂.constr K u₂) (V₂.mkQ y) := rfl
        _ = (c₂.constr K u₂) (∑ b : Fin r₂, c₂.repr (V₂.mkQ y) b • c₂ b) := by rw [hrep]
        _ = ∑ b : Fin r₂, c₂.repr (V₂.mkQ y) b • (c₂.constr K u₂) (c₂ b) := by simp
        _ = ∑ b : Fin r₂, φ₂ b y • u₂ b := by simp [φ₂]
    have hp₃ : p₃ z = ∑ c : Fin r₃, φ₃ c z • u₃ c := by
      have hrep := c₃.sum_repr (V₃.mkQ z)
      calc p₃ z = (c₃.constr K u₃) (V₃.mkQ z) := rfl
        _ = (c₃.constr K u₃) (∑ c : Fin r₃, c₃.repr (V₃.mkQ z) c • c₃ c) := by rw [hrep]
        _ = ∑ c : Fin r₃, c₃.repr (V₃.mkQ z) c • (c₃.constr K u₃) (c₃ c) := by simp
        _ = ∑ c : Fin r₃, φ₃ c z • u₃ c := by simp [φ₃]
    rw [hsplit]
    congr 1
    · congr 1
      · conv_lhs => rw [hp₁]
        simp [G₁, map_sum, map_smul, smul_eq_mul]
      · conv_lhs => rw [hp₂]
        simp [G₂, map_sum, map_smul, smul_eq_mul]
    · conv_lhs => rw [hp₃]
      simp [G₃, map_sum, map_smul, smul_eq_mul]
  · rintro ⟨r₁, r₂, r₃, hsum, φ₁, G₁, φ₂, G₂, φ₃, G₃, hT⟩
    let Φ₁ : U₁ →ₗ[K] (Fin r₁ → K) := LinearMap.pi φ₁
    let Φ₂ : U₂ →ₗ[K] (Fin r₂ → K) := LinearMap.pi φ₂
    let Φ₃ : U₃ →ₗ[K] (Fin r₃ → K) := LinearMap.pi φ₃
    let V₁ : Submodule K U₁ := LinearMap.ker Φ₁
    let V₂ : Submodule K U₂ := LinearMap.ker Φ₂
    let V₃ : Submodule K U₃ := LinearMap.ker Φ₃
    have hvan : T.IsVanishingTriple V₁ V₂ V₃ := by
      intro x hx y hy z hz
      rw [hT x y z]
      have hx' : ∀ a, φ₁ a x = 0 := fun a ↦ congrFun hx a
      have hy' : ∀ b, φ₂ b y = 0 := fun b ↦ congrFun hy b
      have hz' : ∀ c, φ₃ c z = 0 := fun c ↦ congrFun hz c
      simp [hx', hy', hz']
    have he₁ : (U₁ ⧸ V₁) ≃ₗ[K] LinearMap.range Φ₁ := Φ₁.quotKerEquivRange
    have he₂ : (U₂ ⧸ V₂) ≃ₗ[K] LinearMap.range Φ₂ := Φ₂.quotKerEquivRange
    have he₃ : (U₃ ⧸ V₃) ≃ₗ[K] LinearMap.range Φ₃ := Φ₃.quotKerEquivRange
    have hd₁ : Module.finrank K (U₁ ⧸ V₁) ≤ r₁ :=
      (LinearEquiv.finrank_eq he₁).trans_le
        ((Submodule.finrank_le _).trans_eq (by simp))
    have hd₂ : Module.finrank K (U₂ ⧸ V₂) ≤ r₂ :=
      (LinearEquiv.finrank_eq he₂).trans_le
        ((Submodule.finrank_le _).trans_eq (by simp))
    have hd₃ : Module.finrank K (U₃ ⧸ V₃) ≤ r₃ :=
      (LinearEquiv.finrank_eq he₃).trans_le
        ((Submodule.finrank_le _).trans_eq (by simp))
    exact (hasTrilinearSliceRankLe_def T r).mpr
      ⟨V₁, V₂, V₃, hvan, Module.Finite.equiv he₁.symm, Module.Finite.equiv he₂.symm,
        Module.Finite.equiv he₃.symm, by omega⟩

private noncomputable def sliceSumTrilinear {r₁ r₂ r₃ : ℕ}
    (φ₁ : Fin r₁ → Module.Dual K U₁) (G₁ : Fin r₁ → U₂ →ₗ[K] U₃ →ₗ[K] K)
    (φ₂ : Fin r₂ → Module.Dual K U₂) (G₂ : Fin r₂ → U₁ →ₗ[K] U₃ →ₗ[K] K)
    (φ₃ : Fin r₃ → Module.Dual K U₃) (G₃ : Fin r₃ → U₁ →ₗ[K] U₂ →ₗ[K] K) :
    U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦
            (∑ a : Fin r₁, φ₁ a x * G₁ a y z) +
            (∑ b : Fin r₂, φ₂ b y * G₂ b x z) +
            (∑ c : Fin r₃, φ₃ c z * G₃ c x y)
          map_add' := fun z₁ z₂ ↦ by simp [mul_add, add_mul, Finset.sum_add_distrib]; ring
          map_smul' := fun k z ↦ by
            simp [mul_left_comm, mul_assoc, ← Finset.mul_sum]; ring }
      map_add' := fun y₁ y₂ ↦ by ext z; simp [mul_add, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun k y ↦ by
        ext z
        simp [mul_left_comm, mul_assoc, ← Finset.mul_sum]; ring }
  map_add' x₁ x₂ := by ext y z; simp [mul_add, add_mul, Finset.sum_add_distrib]; ring
  map_smul' k x := by
    ext y z
    simp [mul_left_comm, mul_assoc, ← Finset.mul_sum]; ring

/-- Equivalence between `HasSliceRankLe` in equal-indexed bases and `HasTrilinearSliceRankLe`. -/
theorem hasSliceRankLe_basis_iff_hasTrilinearSliceRankLe {ι : Type*}
    (b₁ : Module.Basis ι K U₁) (b₂ : Module.Basis ι K U₂) (b₃ : Module.Basis ι K U₃)
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) (r : ℕ) :
    HasSliceRankLe (fun i j l ↦ T (b₁ i) (b₂ j) (b₃ l)) r ↔ T.HasTrilinearSliceRankLe r := by
  classical
  rw [hasSliceRankLe_def, hasTrilinearSliceRankLe_iff_exists_sliceSum]
  constructor
  · rintro ⟨r₁, r₂, r₃, hsum, f₁, g₁, f₂, g₂, f₃, g₃, hT⟩
    let φ₁ : Fin r₁ → Module.Dual K U₁ := fun a ↦ b₁.constr K (f₁ a)
    let G₁ : Fin r₁ → U₂ →ₗ[K] U₃ →ₗ[K] K := fun a ↦ bilinOfCoord b₂ b₃ (g₁ a)
    let φ₂ : Fin r₂ → Module.Dual K U₂ := fun b ↦ b₂.constr K (f₂ b)
    let G₂ : Fin r₂ → U₁ →ₗ[K] U₃ →ₗ[K] K := fun b ↦ bilinOfCoord b₁ b₃ (g₂ b)
    let φ₃ : Fin r₃ → Module.Dual K U₃ := fun c ↦ b₃.constr K (f₃ c)
    let G₃ : Fin r₃ → U₁ →ₗ[K] U₂ →ₗ[K] K := fun c ↦ bilinOfCoord b₁ b₂ (g₃ c)
    let S := sliceSumTrilinear φ₁ G₁ φ₂ G₂ φ₃ G₃
    have hTS : T = S := by
      refine b₁.ext fun i ↦ b₂.ext fun j ↦ b₃.ext fun l ↦ ?_
      simpa only [S, sliceSumTrilinear, LinearMap.coe_mk, AddHom.coe_mk,
        φ₁, G₁, φ₂, G₂, φ₃, G₃, Module.Basis.constr_basis, bilinOfCoord_basis] using hT i j l
    refine ⟨r₁, r₂, r₃, hsum, φ₁, G₁, φ₂, G₂, φ₃, G₃, fun x y z ↦ ?_⟩
    exact congrArg (fun M ↦ M x y z) hTS
  · rintro ⟨r₁, r₂, r₃, hsum, φ₁, G₁, φ₂, G₂, φ₃, G₃, hT⟩
    refine ⟨r₁, r₂, r₃, hsum,
      (fun a i ↦ φ₁ a (b₁ i)), (fun a j l ↦ G₁ a (b₂ j) (b₃ l)),
      (fun b j ↦ φ₂ b (b₂ j)), (fun b i l ↦ G₂ b (b₁ i) (b₃ l)),
      (fun c l ↦ φ₃ c (b₃ l)), (fun c i j ↦ G₃ c (b₁ i) (b₂ j)),
      fun i j l ↦ hT (b₁ i) (b₂ j) (b₃ l)⟩

/-- In any equal-size finite bases `b₁`, `b₂`, `b₃`, Tao's coordinate `sliceRank` equals
`trilinearSliceRank`. -/
theorem sliceRank_basis_eq_trilinearSliceRank {ι : Type*} [Fintype ι]
    (b₁ : Module.Basis ι K U₁) (b₂ : Module.Basis ι K U₂) (b₃ : Module.Basis ι K U₃)
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) :
    sliceRank (fun i j l ↦ T (b₁ i) (b₂ j) (b₃ l)) = T.trilinearSliceRank := by
  have : Module.Finite K U₁ := Module.Finite.of_basis b₁
  refine le_antisymm ?_ ?_
  · rw [sliceRank_le_iff, hasSliceRankLe_basis_iff_hasTrilinearSliceRankLe]
    exact hasTrilinearSliceRankLe_trilinearSliceRank_of_exists
      ⟨_, exists_hasTrilinearSliceRankLe_of_finite_left T⟩
  · rw [trilinearSliceRank_le_iff, ← hasSliceRankLe_basis_iff_hasTrilinearSliceRankLe b₁ b₂ b₃]
    exact hasSliceRankLe_sliceRank _

private noncomputable def bilinBaseChange (L : Type*) [Field L] [Algebra K L]
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (B : V →ₗ[K] W →ₗ[K] K) :
    (L ⊗[K] V) →ₗ[L] (L ⊗[K] W) →ₗ[L] L :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun l ↦
        { toFun := fun v ↦ l • Module.Dual.baseChange L (B v)
          map_add' := fun v₁ v₂ ↦ by simp [smul_add]
          map_smul' := fun k v ↦ by
            simp only [map_smul, RingHom.id_apply]
            rw [smul_algebra_smul_comm] }
      map_add' := fun l₁ l₂ ↦ by ext v w; simp [add_smul]
      map_smul' := fun l₁ l₂ ↦ by ext v w; simp [smul_smul] }

private lemma bilinBaseChange_tmul (L : Type*) [Field L] [Algebra K L]
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (B : V →ₗ[K] W →ₗ[K] K) (l₁ l₂ : L) (v : V) (w : W) :
    bilinBaseChange L B (l₁ ⊗ₜ[K] v) (l₂ ⊗ₜ[K] w) = (l₁ * l₂) * algebraMap K L (B v w) := by
  simp [bilinBaseChange, Algebra.algebraMap_eq_smul_one]

/-- Scalar extension of a `K`-trilinear form `T` to an `L`-trilinear form on
`(L ⊗[K] U₁) × (L ⊗[K] U₂) × (L ⊗[K] U₃)`. -/
noncomputable def trilinearBaseChange (L : Type*) [Field L] [Algebra K L]
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) :
    (L ⊗[K] U₁) →ₗ[L] (L ⊗[K] U₂) →ₗ[L] (L ⊗[K] U₃) →ₗ[L] L :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun l ↦
        ({ toFun := fun x ↦ l • bilinBaseChange L (T x)
           map_add' := fun x₁ x₂ ↦ by
             ext y z
             simp [bilinBaseChange_tmul, mul_add]
           map_smul' := fun k x ↦ by
             ext y z
             simp [bilinBaseChange_tmul, Algebra.smul_def, mul_left_comm] } :
          U₁ →ₗ[K] (L ⊗[K] U₂) →ₗ[L] (L ⊗[K] U₃) →ₗ[L] L)
      map_add' := fun l₁ l₂ ↦ by ext x y z; simp [add_smul]
      map_smul' := fun l₁ l₂ ↦ by ext x y z; simp [smul_smul] }

@[simp, grind =]
theorem trilinearBaseChange_tmul (L : Type*) [Field L] [Algebra K L]
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K)
    (l₁ l₂ l₃ : L) (x : U₁) (y : U₂) (z : U₃) :
    T.trilinearBaseChange L (l₁ ⊗ₜ[K] x) (l₂ ⊗ₜ[K] y) (l₃ ⊗ₜ[K] z) =
      (l₁ * l₂ * l₃) * algebraMap K L (T x y z) := by
  simp only [trilinearBaseChange, TensorProduct.AlgebraTensorModule.lift_tmul,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, bilinBaseChange_tmul]
  ring

/-- `HasTrilinearSliceRankLe` is preserved under scalar extension. -/
theorem HasTrilinearSliceRankLe.baseChange (L : Type*) [Field L] [Algebra K L]
    {T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K} {r : ℕ}
    (h : T.HasTrilinearSliceRankLe r) :
    (T.trilinearBaseChange L).HasTrilinearSliceRankLe r := by
  rw [hasTrilinearSliceRankLe_iff_exists_sliceSum] at h ⊢
  rcases h with ⟨r₁, r₂, r₃, hsum, φ₁, G₁, φ₂, G₂, φ₃, G₃, hT⟩
  refine ⟨r₁, r₂, r₃, hsum,
    (fun a ↦ (φ₁ a).baseChange L), (fun a ↦ bilinBaseChange L (G₁ a)),
    (fun b ↦ (φ₂ b).baseChange L), (fun b ↦ bilinBaseChange L (G₂ b)),
    (fun c ↦ (φ₃ c).baseChange L), (fun c ↦ bilinBaseChange L (G₃ c)), ?_⟩
  intro x y z
  refine TensorProduct.inductionOn x (fun l₁ u₁ ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
  · refine TensorProduct.inductionOn y (fun l₂ u₂ ↦ ?_) (fun y₁ y₂ hy₁ hy₂ ↦ ?_)
    · refine TensorProduct.inductionOn z (fun l₃ u₃ ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ ?_)
      · simp only [trilinearBaseChange_tmul, Module.Dual.baseChange_apply_tmul,
          bilinBaseChange_tmul, hT u₁ u₂ u₃, map_add, map_sum, map_mul, Algebra.smul_def]
        simp only [Finset.mul_sum, mul_add]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            ring
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          ring
      · simp only [map_add] at hz₁ hz₂ ⊢
        rw [hz₁, hz₂]
        simp only [mul_add, add_mul, Finset.sum_add_distrib]
        ring
    · simp only [map_add, LinearMap.add_apply] at hy₁ hy₂ ⊢
      rw [hy₁, hy₂]
      simp only [mul_add, add_mul, Finset.sum_add_distrib]
      ring
  · simp only [map_add, LinearMap.add_apply] at hx₁ hx₂ ⊢
    rw [hx₁, hx₂]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring

/-- Field-extension monotonicity for `trilinearSliceRank` whenever `T` has finite slice rank. -/
theorem trilinearSliceRank_baseChange_le_of_exists (L : Type*) [Field L] [Algebra K L]
    (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) (hfin : ∃ r, T.HasTrilinearSliceRankLe r) :
    (T.trilinearBaseChange L).trilinearSliceRank ≤ T.trilinearSliceRank :=
  Nat.sInf_le ((hasTrilinearSliceRankLe_trilinearSliceRank_of_exists hfin).baseChange L)

/-- Field-extension monotonicity for `trilinearSliceRank` on finite-dimensional spaces. -/
theorem trilinearSliceRank_baseChange_le (L : Type*) [Field L] [Algebra K L]
    [Module.Finite K U₁] (T : U₁ →ₗ[K] U₂ →ₗ[K] U₃ →ₗ[K] K) :
    (T.trilinearBaseChange L).trilinearSliceRank ≤ T.trilinearSliceRank :=
  trilinearSliceRank_baseChange_le_of_exists L T
    ⟨_, exists_hasTrilinearSliceRankLe_of_finite_left T⟩

end TrilinearSliceRank

end LinearMap

/-! ### 3. Tensor-Product Form and Pushforward Monotonicity -/

namespace TensorProduct

section TrilinearForm

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module K U] [Module K V] [Module K W]

private def pureTrilinearForm (u : U) (v : V) (w : W) :
    Module.Dual K U →ₗ[K] Module.Dual K V →ₗ[K] Module.Dual K W →ₗ[K] K where
  toFun φ :=
    { toFun := fun ψ ↦
        { toFun := fun χ ↦ φ u * ψ v * χ w
          map_add' := fun χ₁ χ₂ ↦ by simp [mul_add]
          map_smul' := fun k χ ↦ by simp; ring }
      map_add' := fun ψ₁ ψ₂ ↦ by ext χ; simp [add_mul, mul_add]
      map_smul' := fun k ψ ↦ by ext χ; simp; ring }
  map_add' φ₁ φ₂ := by ext ψ χ; simp [add_mul]
  map_smul' k φ := by ext ψ χ; simp; ring

private def trilinearFormBilin :
    U →ₗ[K] (V ⊗[K] W) →ₗ[K]
      (Module.Dual K U →ₗ[K] Module.Dual K V →ₗ[K] Module.Dual K W →ₗ[K] K) where
  toFun u := TensorProduct.lift
    { toFun := fun v ↦
        { toFun := fun w ↦ pureTrilinearForm u v w
          map_add' := fun w₁ w₂ ↦ by ext φ ψ χ; simp [pureTrilinearForm, mul_add]
          map_smul' := fun k w ↦ by ext φ ψ χ; simp [pureTrilinearForm]; ring }
      map_add' := fun v₁ v₂ ↦ by ext w φ ψ χ; simp [pureTrilinearForm, mul_add, add_mul]
      map_smul' := fun k v ↦ by ext w φ ψ χ; simp [pureTrilinearForm]; ring }
  map_add' u₁ u₂ := by
    ext v w φ ψ χ
    simp [pureTrilinearForm, add_mul]
  map_smul' k u := by
    ext v w φ ψ χ
    simp [pureTrilinearForm]
    ring

/-- The canonical trilinear form on `Module.Dual K U × Module.Dual K V × Module.Dual K W`
associated to a tensor `t : U ⊗[K] (V ⊗[K] W)`. -/
def trilinearForm :
    (U ⊗[K] (V ⊗[K] W)) →ₗ[K]
      (Module.Dual K U →ₗ[K] Module.Dual K V →ₗ[K] Module.Dual K W →ₗ[K] K) :=
  TensorProduct.lift (trilinearFormBilin (K := K) (U := U) (V := V) (W := W))

@[simp, grind =]
theorem trilinearForm_tmul (u : U) (v : V) (w : W)
    (φ : Module.Dual K U) (ψ : Module.Dual K V) (χ : Module.Dual K W) :
    trilinearForm (u ⊗ₜ[K] (v ⊗ₜ[K] w)) φ ψ χ = φ u * ψ v * χ w := by
  simp [trilinearForm, trilinearFormBilin, pureTrilinearForm]

/-- Naturality of `TensorProduct.trilinearForm` under `TensorProduct.map`, Dualizing to
`LinearMap.compl₁₂₃` along `LinearMap.dualMap`. -/
theorem trilinearForm_map (t : U ⊗[K] (V ⊗[K] W)) {U' V' W' : Type*}
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
    [Module K U'] [Module K V'] [Module K W']
    (A : U →ₗ[K] U') (B : V →ₗ[K] V') (C : W →ₗ[K] W') :
    trilinearForm (TensorProduct.map A (TensorProduct.map B C) t) =
      (trilinearForm t).compl₁₂₃ A.dualMap B.dualMap C.dualMap := by
  refine TensorProduct.inductionOn t (fun u vw ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ ?_)
  · refine TensorProduct.inductionOn vw (fun v w ↦ ?_) (fun vw₁ vw₂ h₁ h₂ ↦ ?_)
    · ext φ ψ χ
      simp
    · simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
      ext φ ψ χ
      simp
  · ext φ ψ χ
    simp only [map_add, LinearMap.add_apply, LinearMap.compl₁₂₃_apply] at h₁ h₂ ⊢
    have e₁ := congrArg (fun M ↦ M φ ψ χ) h₁
    have e₂ := congrArg (fun M ↦ M φ ψ χ) h₂
    simp only [LinearMap.compl₁₂₃_apply] at e₁ e₂
    rw [e₁, e₂]

private lemma exists_hasTrilinearSliceRankLe_trilinearForm (t : U ⊗[K] (V ⊗[K] W)) :
    ∃ r, (trilinearForm t).HasTrilinearSliceRankLe r := by
  classical
  refine TensorProduct.inductionOn t (fun u vw ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ ?_)
  · refine TensorProduct.inductionOn vw (fun v w ↦ ?_) (fun vw₁ vw₂ h₁ h₂ ↦ ?_)
    · refine ⟨1, ?_⟩
      rw [LinearMap.hasTrilinearSliceRankLe_iff_exists_sliceSum]
      let G : Module.Dual K V →ₗ[K] Module.Dual K W →ₗ[K] K :=
        { toFun := fun ψ ↦
            { toFun := fun χ ↦ ψ v * χ w
              map_add' := fun χ₁ χ₂ ↦ by simp [mul_add]
              map_smul' := fun k χ ↦ by simp; ring }
          map_add' := fun ψ₁ ψ₂ ↦ by ext χ; simp [add_mul]
          map_smul' := fun k ψ ↦ by ext χ; simp; ring }
      refine ⟨1, 0, 0, le_rfl,
        (fun _ ↦ Module.Dual.eval K U u), (fun _ ↦ G),
        Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun φ ψ χ ↦ ?_⟩
      simp [G, mul_assoc]
    · simp only [TensorProduct.tmul_add] at h₁ h₂ ⊢
      rcases h₁ with ⟨r₁, hr₁⟩
      rcases h₂ with ⟨r₂, hr₂⟩
      rw [LinearMap.hasTrilinearSliceRankLe_iff_exists_sliceSum] at hr₁ hr₂
      rcases hr₁ with ⟨a₁, b₁, c₁, ha₁, φ₁, G₁, ψ₁, H₁, χ₁, K₁, ht₁⟩
      rcases hr₂ with ⟨a₂, b₂, c₂, ha₂, φ₂, G₂, ψ₂, H₂, χ₂, K₂, ht₂⟩
      refine ⟨r₁ + r₂, ?_⟩
      rw [map_add, LinearMap.hasTrilinearSliceRankLe_iff_exists_sliceSum]
      refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by omega,
        Fin.append φ₁ φ₂, Fin.append G₁ G₂,
        Fin.append ψ₁ ψ₂, Fin.append H₁ H₂,
        Fin.append χ₁ χ₂, Fin.append K₁ K₂, fun φ ψ χ ↦ ?_⟩
      simp only [LinearMap.add_apply, ht₁ φ ψ χ, ht₂ φ ψ χ, Fin.sum_univ_add,
        Fin.append_left, Fin.append_right]
      ring
  · rcases h₁ with ⟨r₁, hr₁⟩
    rcases h₂ with ⟨r₂, hr₂⟩
    rw [LinearMap.hasTrilinearSliceRankLe_iff_exists_sliceSum] at hr₁ hr₂
    rcases hr₁ with ⟨a₁, b₁, c₁, ha₁, φ₁, G₁, ψ₁, H₁, χ₁, K₁, ht₁⟩
    rcases hr₂ with ⟨a₂, b₂, c₂, ha₂, φ₂, G₂, ψ₂, H₂, χ₂, K₂, ht₂⟩
    refine ⟨r₁ + r₂, ?_⟩
    rw [map_add, LinearMap.hasTrilinearSliceRankLe_iff_exists_sliceSum]
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by omega,
      Fin.append φ₁ φ₂, Fin.append G₁ G₂,
      Fin.append ψ₁ ψ₂, Fin.append H₁ H₂,
      Fin.append χ₁ χ₂, Fin.append K₁ K₂, fun φ ψ χ ↦ ?_⟩
    simp only [LinearMap.add_apply, ht₁ φ ψ χ, ht₂ φ ψ χ, Fin.sum_univ_add,
      Fin.append_left, Fin.append_right]
    ring

/-- Pushforward monotonicity for the trilinear slice rank of `t : U ⊗[K] (V ⊗[K] W)` under
arbitrary linear maps `A : U →ₗ[K] U'`, `B : V →ₗ[K] V'`, `C : W →ₗ[K] W'`. -/
theorem trilinearSliceRank_map_le (t : U ⊗[K] (V ⊗[K] W)) {U' V' W' : Type*}
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
    [Module K U'] [Module K V'] [Module K W']
    (A : U →ₗ[K] U') (B : V →ₗ[K] V') (C : W →ₗ[K] W') :
    (trilinearForm (TensorProduct.map A (TensorProduct.map B C) t)).trilinearSliceRank ≤
      (trilinearForm t).trilinearSliceRank := by
  rw [trilinearForm_map]
  exact (trilinearForm t).trilinearSliceRank_comp_le
    (exists_hasTrilinearSliceRankLe_trilinearForm t) A.dualMap B.dualMap C.dualMap

end TrilinearForm

end TensorProduct

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

namespace LinearMap

section Witnesses

/-- Concrete zero-tensor witness: the zero trilinear form on `Fin 2 → ℚ` has
`trilinearSliceRank = 0`. -/
theorem trilinearSliceRank_zero_finTwo_rat :
    trilinearSliceRank
      (0 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ) = 0 :=
  trilinearSliceRank_zero

/-- The diagonal coordinatewise-product trilinear form `(x, y, z) ↦ ∑ i, x i * y i * z i` on a
finite function space `ι → K`. -/
def diagTrilinearForm (K ι : Type*) [CommSemiring K] [Fintype ι] :
    (ι → K) →ₗ[K] (ι → K) →ₗ[K] (ι → K) →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦ ∑ i : ι, x i * y i * z i
          map_add' := fun z₁ z₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun k z ↦ by
            simp [mul_left_comm, mul_assoc, ← Finset.mul_sum] }
      map_add' := fun y₁ y₂ ↦ by ext z; simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun k y ↦ by
        ext z
        simp [mul_left_comm, mul_assoc, ← Finset.mul_sum] }
  map_add' x₁ x₂ := by ext y z; simp [add_mul, Finset.sum_add_distrib]
  map_smul' k x := by
    ext y z
    simp [mul_assoc, ← Finset.mul_sum]

@[simp, grind =]
theorem diagTrilinearForm_apply {K ι : Type*} [CommSemiring K] [Fintype ι]
    (x y z : ι → K) :
    diagTrilinearForm K ι x y z = ∑ i : ι, x i * y i * z i := by
  rfl

/-- Over any field `K` and finite index type `ι`, `diagTrilinearForm K ι` has full trilinear
slice rank `Fintype.card ι`. -/
theorem trilinearSliceRank_diagTrilinearForm (K ι : Type*) [Field K] [Fintype ι] :
    (diagTrilinearForm K ι).trilinearSliceRank = Fintype.card ι := by
  classical
  let b := Pi.basisFun K ι
  rw [← sliceRank_basis_eq_trilinearSliceRank b b b]
  refine sliceRank_diag_eq_card (fun i ↦ ?_) (fun i j l hne ↦ ?_)
  · simp only [diagTrilinearForm_apply, b, Pi.basisFun_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi
      simp [Pi.single_eq_of_ne hmi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [diagTrilinearForm_apply, b, Pi.basisFun_apply] at hne
    by_contra hbad
    apply hne
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmi : m = i
    · rw [hmi]
      by_cases hij : i = j
      · rw [← hij]
        have hjl : i ≠ l := fun h ↦ hbad ⟨hij, hij.symm.trans h⟩
        simp [Pi.single_eq_of_ne hjl]
      · simp [Pi.single_eq_of_ne hij]
    · simp [Pi.single_eq_of_ne hmi]

/-- Concrete positive sharpness witness: `diagTrilinearForm ℚ (Fin 2)` has
`trilinearSliceRank = 2`. -/
theorem trilinearSliceRank_diagTrilinearForm_finTwo_rat :
    (diagTrilinearForm ℚ (Fin 2)).trilinearSliceRank = 2 := by
  simpa using trilinearSliceRank_diagTrilinearForm ℚ (Fin 2)

end Witnesses

end LinearMap

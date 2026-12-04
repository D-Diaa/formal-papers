module

public import PaperLib.Algebra.Homology.Perturbation
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational-Parity Graded Complexes, Truncations, and Filtered Perturbation Transfer

Foundational theory of $(\mathbb{Q} \times \mathbb{Z}/2)$-graded chain complexes over a field $K$:
1. Signed Euler characteristic of $\mathbb{Z}/2$-graded vector spaces and odd-differential
   invariance (`signedEulerChar`, `signedEulerChar_homology_eq`).
2. Bundled $(\mathbb{Q} \times \mathbb{Z}/2)$-graded complexes (`RatParityComplex`), homology,
   rational support, and graded homology equivalences.
3. Upper and lower truncations (`truncLe`, `truncGe`), homology stability, and finite-support
   signed Euler characteristic invariance (`sum_signedEulerChar_homology_eq_of_finite_support`).
4. Filtered homological perturbation transfer on $\mathbb{N}_{+}$-graded direct sums via
   `TauCeti.LinearSpecialContraction.perturbHomologyEquivOfLocallyNilpotent`.
5. Categorical and elementary universe-polymorphic cofinal alternating transfer-map isomorphism
   and equivalence lemmas (`isIso_of_cofinal_alternating`, `bijective_of_cofinal_alternating`,
   `nonempty_linearEquiv_of_cofinal_alternating`, `nonempty_addEquiv_of_cofinal_alternating`).

## Main declarations

- `RatParityComplex.zmod2_add_one_add_one`, `RatParityComplex.signedEulerChar`,
  `RatParityComplex.signedEulerChar_congr`, `RatParityComplex.signedEulerChar_pi_eq_sum`,
  `RatParityComplex.signedEulerChar_homology_eq`.
- `RatParityComplex`, `RatParityComplex.homology`, `RatParityComplex.support`,
  `RatParityComplex.IsGradedEquiv`, `RatParityComplex.support_eq_of_gradedEquiv`,
  `RatParityComplex.finite_iff_of_gradedEquiv`, `RatParityComplex.finrank_eq_of_gradedEquiv`,
  `RatParityComplex.finrank_homology_le_space`.
- `RatParityComplex.truncLe`, `RatParityComplex.truncLeHomologyEquiv`,
  `RatParityComplex.truncGe`, `RatParityComplex.truncGeHomologyEquiv`,
  `RatParityComplex.sum_signedEulerChar_homology_eq_of_finite_support`.
- `RatParityComplex.locallyNilpotent_comp_homotopy_of_strictlyLowering`,
  `RatParityComplex.filteredPerturbHomologyEquiv`,
  `RatParityComplex.perturbedDifferential_strictlyLowering`.
- `RatParityComplex.isIso_of_cofinal_alternating`,
  `RatParityComplex.exists_iso_of_cofinal_alternating`,
  `RatParityComplex.bijective_of_cofinal_alternating`,
  `RatParityComplex.nonempty_linearEquiv_of_cofinal_alternating`,
  `RatParityComplex.nonempty_addEquiv_of_cofinal_alternating`.
-/

@[expose] public section

open scoped DirectSum

universe uK uV uW uU

/-- A $(\mathbb{Q} \times \mathbb{Z}/2)$-graded chain complex of vector spaces over a field `K`.
The differential `d k ε` lowers the rational degree `k` by `1` and reverses the parity `ε`. -/
structure RatParityComplex (K : Type uK) [Field K] where
  /-- The graded vector space at rational degree `k` and parity `ε`. -/
  space : ℚ → ZMod 2 → Type uV
  /-- Additive abelian group structure on each graded component. -/
  addCommGroup : ∀ k ε, AddCommGroup (space k ε)
  /-- `K`-vector space structure on each graded component. -/
  module : ∀ k ε, Module K (space k ε)
  /-- The differential lowering rational degree by `1` and flipping parity. -/
  d : ∀ k ε, space k ε →ₗ[K] space (k - 1) (ε + 1)
  /-- The composition of two consecutive differentials vanishes. -/
  d_comp_d : ∀ k ε (x : space k ε), d (k - 1) (ε + 1) (d k ε x) = 0

attribute [instance] RatParityComplex.addCommGroup RatParityComplex.module

namespace RatParityComplex

/-- Adding `1` twice in `ZMod 2` is the identity. -/
theorem zmod2_add_one_add_one (ε : ZMod 2) : ε + 1 + 1 = ε := by
  rw [add_assoc]; exact add_eq_left.mpr (by decide : (1 : ZMod 2) + 1 = 0)

private lemma finrank_comap_subtype_eq {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] {A B : Submodule K V} (hle : A ≤ B) :
    Module.finrank K (A.comap B.subtype) = Module.finrank K A :=
  LinearEquiv.finrank_eq
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-! ### 1. Signed Euler characteristic of `ZMod 2`-graded vector spaces -/

section SignedEuler

/-- The signed Euler characteristic `dim_K V₀ - dim_K V₁ ∈ ℤ` of a `ZMod 2`-graded `K`-vector
space `(V₀, V₁)`. -/
noncomputable def signedEulerChar (K : Type*) [Field K] (V₀ V₁ : Type*)
    [AddCommGroup V₀] [Module K V₀] [AddCommGroup V₁] [Module K V₁] : ℤ :=
  (Module.finrank K V₀ : ℤ) - (Module.finrank K V₁ : ℤ)

/-- Definitional expansion of `signedEulerChar`. -/
theorem signedEulerChar_def (K : Type*) [Field K] (V₀ V₁ : Type*)
    [AddCommGroup V₀] [Module K V₀] [AddCommGroup V₁] [Module K V₁] :
    signedEulerChar K V₀ V₁ = (Module.finrank K V₀ : ℤ) - (Module.finrank K V₁ : ℤ) := rfl

/-- The signed Euler characteristic is invariant under linear equivalences of the even and odd
pieces. -/
theorem signedEulerChar_congr {K : Type*} [Field K] {V₀ V₁ W₀ W₁ : Type*}
    [AddCommGroup V₀] [Module K V₀] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup W₀] [Module K W₀] [AddCommGroup W₁] [Module K W₁]
    (e₀ : V₀ ≃ₗ[K] W₀) (e₁ : V₁ ≃ₗ[K] W₁) :
    signedEulerChar K V₀ V₁ = signedEulerChar K W₀ W₁ := by
  rw [signedEulerChar_def, signedEulerChar_def, e₀.finrank_eq, e₁.finrank_eq]

/-- The signed Euler characteristic of `PUnit` in both parities is `0`. -/
@[simp]
theorem signedEulerChar_punit (K : Type*) [Field K] :
    signedEulerChar K PUnit PUnit = 0 := by
  simp [signedEulerChar_def, Module.finrank_zero_of_subsingleton]

/-- The signed Euler characteristic vanishes when both graded pieces are subsingletons. -/
theorem signedEulerChar_of_subsingleton (K : Type*) [Field K] (V₀ V₁ : Type*)
    [AddCommGroup V₀] [Module K V₀] [Subsingleton V₀]
    [AddCommGroup V₁] [Module K V₁] [Subsingleton V₁] :
    signedEulerChar K V₀ V₁ = 0 := by
  simp [signedEulerChar_def, Module.finrank_zero_of_subsingleton]

/-- The signed Euler characteristic is additive over finite products indexed by a `Finset`. -/
theorem signedEulerChar_pi_eq_sum {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (V₀ V₁ : ι → Type*)
    [∀ i, AddCommGroup (V₀ i)] [∀ i, Module K (V₀ i)] [∀ i, Module.Finite K (V₀ i)]
    [∀ i, AddCommGroup (V₁ i)] [∀ i, Module K (V₁ i)] [∀ i, Module.Finite K (V₁ i)] :
    signedEulerChar K (∀ i : s, V₀ i.1) (∀ i : s, V₁ i.1) =
      ∑ i ∈ s, signedEulerChar K (V₀ i) (V₁ i) := by
  rw [signedEulerChar_def, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    Finset.sum_coe_sort s (fun i ↦ Module.finrank K (V₀ i)),
    Finset.sum_coe_sort s (fun i ↦ Module.finrank K (V₁ i))]
  simp only [signedEulerChar_def, Nat.cast_sum, Finset.sum_sub_distrib]

/-- **Odd-differential invariance of signed Euler characteristic**: for finite-dimensional
`K`-vector spaces `V₀, V₁` and linear maps `d₀ : V₀ →ₗ[K] V₁`, `d₁ : V₁ →ₗ[K] V₀` with
`d₁ ∘ₗ d₀ = 0` and `d₀ ∘ₗ d₁ = 0`, the homology spaces satisfy
`signedEulerChar K H₀ H₁ = signedEulerChar K V₀ V₁`. -/
theorem signedEulerChar_homology_eq {K : Type*} [Field K] {V₀ V₁ : Type*}
    [AddCommGroup V₀] [Module K V₀] [Module.Finite K V₀]
    [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
    (d₀ : V₀ →ₗ[K] V₁) (d₁ : V₁ →ₗ[K] V₀) (h₁₀ : d₁ ∘ₗ d₀ = 0) (h₀₁ : d₀ ∘ₗ d₁ = 0) :
    signedEulerChar K
        (LinearMap.ker d₀ ⧸ (LinearMap.range d₁).comap (LinearMap.ker d₀).subtype)
        (LinearMap.ker d₁ ⧸ (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype) =
      signedEulerChar K V₀ V₁ := by
  have hle₀ : LinearMap.range d₁ ≤ LinearMap.ker d₀ := by
    rintro _ ⟨y, rfl⟩; exact LinearMap.mem_ker.mpr (LinearMap.congr_fun h₀₁ y)
  have hle₁ : LinearMap.range d₀ ≤ LinearMap.ker d₁ := by
    rintro _ ⟨x, rfl⟩; exact LinearMap.mem_ker.mpr (LinearMap.congr_fun h₁₀ x)
  have hq₀ := ((LinearMap.range d₁).comap (LinearMap.ker d₀).subtype).finrank_quotient_add_finrank
  have hq₁ := ((LinearMap.range d₀).comap (LinearMap.ker d₁).subtype).finrank_quotient_add_finrank
  rw [finrank_comap_subtype_eq hle₀] at hq₀
  rw [finrank_comap_subtype_eq hle₁] at hq₁
  have hrn₀ := d₀.finrank_range_add_finrank_ker
  have hrn₁ := d₁.finrank_range_add_finrank_ker
  rw [signedEulerChar_def, signedEulerChar_def]
  omega

end SignedEuler

/-! ### 2. Homology, support, and graded equivalences of `RatParityComplex` -/

section BasicComplex

variable {K : Type uK} [Field K]

/-- Linear equivalence transporting `C.space k₁ ε₁` to `C.space k₂ ε₂` along equalities of
degrees. -/
def spaceCast (C : RatParityComplex.{uK, uV} K) {k₁ k₂ : ℚ} {ε₁ ε₂ : ZMod 2}
    (hk : k₁ = k₂) (hε : ε₁ = ε₂) : C.space k₁ ε₁ ≃ₗ[K] C.space k₂ ε₂ :=
  hk ▸ hε ▸ LinearEquiv.refl K (C.space k₁ ε₁)

@[simp]
theorem spaceCast_rfl (C : RatParityComplex.{uK, uV} K) (k : ℚ) (ε : ZMod 2) (x : C.space k ε) :
    C.spaceCast (rfl : k = k) (rfl : ε = ε) x = x := rfl

/-- The incoming differential landing in `(k, ε)`, transported along `(k + 1) - 1 = k` and
`(ε + 1) + 1 = ε`. -/
def dIn (C : RatParityComplex.{uK, uV} K) (k : ℚ) (ε : ZMod 2) :
    C.space (k + 1) (ε + 1) →ₗ[K] C.space k ε :=
  (C.spaceCast (by ring : k + 1 - 1 = k) (zmod2_add_one_add_one ε)).toLinearMap ∘ₗ
    C.d (k + 1) (ε + 1)

/-- Definitional expansion of `dIn`. -/
theorem dIn_def (C : RatParityComplex.{uK, uV} K) (k : ℚ) (ε : ZMod 2) :
    C.dIn k ε =
      (C.spaceCast (by ring : k + 1 - 1 = k) (zmod2_add_one_add_one ε)).toLinearMap ∘ₗ
        C.d (k + 1) (ε + 1) := rfl

private lemma d_spaceCast (C : RatParityComplex.{uK, uV} K) {k₁ k₂ : ℚ} {ε₁ ε₂ : ZMod 2}
    (hk : k₁ = k₂) (hε : ε₁ = ε₂) (x : C.space k₁ ε₁) :
    C.d k₂ ε₂ (C.spaceCast hk hε x) =
      C.spaceCast (congrArg (· - 1) hk) (congrArg (· + 1) hε) (C.d k₁ ε₁ x) := by
  subst hk; subst hε; rfl

/-- The outgoing differential vanishes on the image of `dIn`. -/
@[simp]
theorem d_dIn (C : RatParityComplex.{uK, uV} K) (k : ℚ) (ε : ZMod 2)
    (x : C.space (k + 1) (ε + 1)) : C.d k ε (C.dIn k ε x) = 0 := by
  rw [dIn_def, LinearMap.comp_apply, LinearEquiv.coe_coe, d_spaceCast, C.d_comp_d, map_zero]

/-- The image of `dIn k ε` lies in the kernel of `C.d k ε`. -/
theorem range_dIn_le_ker_d (C : RatParityComplex.{uK, uV} K) (k : ℚ) (ε : ZMod 2) :
    LinearMap.range (C.dIn k ε) ≤ LinearMap.ker (C.d k ε) := by
  rintro _ ⟨x, rfl⟩; exact LinearMap.mem_ker.mpr (C.d_dIn k ε x)

/-- The submodule of boundaries inside `ker (C.d k ε)`. -/
abbrev boundaries (C : RatParityComplex.{uK, uV} K) (k : ℚ) (ε : ZMod 2) :
    Submodule K (LinearMap.ker (C.d k ε)) :=
  (LinearMap.range (C.dIn k ε)).comap (LinearMap.ker (C.d k ε)).subtype

/-- Characterization of membership in `C.boundaries k ε`. -/
theorem mem_boundaries_iff (C : RatParityComplex.{uK, uV} K) (k : ℚ) (ε : ZMod 2)
    (z : LinearMap.ker (C.d k ε)) :
    z ∈ C.boundaries k ε ↔ (z : C.space k ε) ∈ LinearMap.range (C.dIn k ε) := Iff.rfl

/-- The `(k, ε)`-graded homology `ker (C.d k ε) ⧸ im (C.dIn k ε)` of `C`. -/
abbrev homology (C : RatParityComplex.{uK, uV} K) (k : ℚ) (ε : ZMod 2) : Type uV :=
  LinearMap.ker (C.d k ε) ⧸ C.boundaries k ε

/-- Definitional expansion of `RatParityComplex.homology`. -/
theorem homology_def (C : RatParityComplex.{uK, uV} K) (k : ℚ) (ε : ZMod 2) :
    C.homology k ε = (LinearMap.ker (C.d k ε) ⧸ C.boundaries k ε) := rfl

/-- The rational support of `C`: all `k : ℚ` where some parity piece of homology is nontrivial. -/
def support (C : RatParityComplex.{uK, uV} K) : Set ℚ :=
  {k : ℚ | ∃ ε : ZMod 2, Nontrivial (C.homology k ε)}

@[simp]
theorem mem_support_iff (C : RatParityComplex.{uK, uV} K) (k : ℚ) :
    k ∈ C.support ↔ ∃ ε : ZMod 2, Nontrivial (C.homology k ε) := Iff.rfl

/-- Two `(ℚ × ZMod 2)`-graded complexes are graded-homology equivalent if their homologies are
`K`-linearly equivalent in every rational degree `k` and parity `ε`. -/
def IsGradedEquiv (C₁ : RatParityComplex.{uK, uV} K) (C₂ : RatParityComplex.{uK, uW} K) : Prop :=
  ∀ k ε, Nonempty (C₁.homology k ε ≃ₗ[K] C₂.homology k ε)

@[simp]
theorem isGradedEquiv_iff (C₁ : RatParityComplex.{uK, uV} K) (C₂ : RatParityComplex.{uK, uW} K) :
    IsGradedEquiv C₁ C₂ ↔ ∀ k ε, Nonempty (C₁.homology k ε ≃ₗ[K] C₂.homology k ε) := Iff.rfl

/-- Graded homology equivalence is reflexive. -/
theorem IsGradedEquiv.refl (C : RatParityComplex.{uK, uV} K) : IsGradedEquiv C C :=
  fun _ _ ↦ ⟨LinearEquiv.refl K _⟩

/-- Graded homology equivalence is symmetric. -/
theorem IsGradedEquiv.symm {C₁ : RatParityComplex.{uK, uV} K} {C₂ : RatParityComplex.{uK, uW} K}
    (h : IsGradedEquiv C₁ C₂) : IsGradedEquiv C₂ C₁ :=
  fun k ε ↦ let ⟨e⟩ := h k ε; ⟨e.symm⟩

/-- Graded homology equivalence is transitive. -/
theorem IsGradedEquiv.trans {C₁ : RatParityComplex.{uK, uV} K} {C₂ : RatParityComplex.{uK, uW} K}
    {C₃ : RatParityComplex.{uK, uU} K}
    (h₁₂ : IsGradedEquiv C₁ C₂) (h₂₃ : IsGradedEquiv C₂ C₃) : IsGradedEquiv C₁ C₃ :=
  fun k ε ↦ let ⟨e₁⟩ := h₁₂ k ε; let ⟨e₂⟩ := h₂₃ k ε; ⟨e₁.trans e₂⟩

/-- Graded homology equivalence preserves the rational support. -/
theorem support_eq_of_gradedEquiv {C₁ : RatParityComplex.{uK, uV} K}
    {C₂ : RatParityComplex.{uK, uW} K} (h : IsGradedEquiv C₁ C₂) :
    C₁.support = C₂.support := by
  ext k; simp only [mem_support_iff]
  exact exists_congr fun ε ↦ let ⟨e⟩ := h k ε; e.toEquiv.nontrivial_congr

/-- Graded homology equivalence preserves finite-dimensionality in every `(k, ε)`. -/
theorem finite_iff_of_gradedEquiv {C₁ : RatParityComplex.{uK, uV} K}
    {C₂ : RatParityComplex.{uK, uW} K} (h : IsGradedEquiv C₁ C₂) (k : ℚ) (ε : ZMod 2) :
    Module.Finite K (C₁.homology k ε) ↔ Module.Finite K (C₂.homology k ε) :=
  let ⟨e⟩ := h k ε; ⟨fun _ ↦ Module.Finite.equiv e, fun _ ↦ Module.Finite.equiv e.symm⟩

/-- Graded homology equivalence preserves `Module.finrank` in every `(k, ε)`. -/
theorem finrank_eq_of_gradedEquiv {C₁ : RatParityComplex.{uK, uV} K}
    {C₂ : RatParityComplex.{uK, uW} K} (h : IsGradedEquiv C₁ C₂) (k : ℚ) (ε : ZMod 2) :
    Module.finrank K (C₁.homology k ε) = Module.finrank K (C₂.homology k ε) :=
  let ⟨e⟩ := h k ε; e.finrank_eq

/-- If `C.space k ε` is finite-dimensional, then `C.homology k ε` is finite-dimensional. -/
theorem finite_homology_of_finite_space (C : RatParityComplex.{uK, uV} K) (k : ℚ) (ε : ZMod 2)
    [Module.Finite K (C.space k ε)] : Module.Finite K (C.homology k ε) := inferInstance

/-- The dimension of homology is bounded by the dimension of the chain space in each `(k, ε)`. -/
theorem finrank_homology_le_space (C : RatParityComplex.{uK, uV} K) (k : ℚ) (ε : ZMod 2)
    [Module.Finite K (C.space k ε)] :
    Module.finrank K (C.homology k ε) ≤ Module.finrank K (C.space k ε) :=
  (Submodule.finrank_quotient_le (C.boundaries k ε)).trans (Submodule.finrank_le _)

/-- If `C.space k ε` is a subsingleton, then `C.homology k ε` is a subsingleton. -/
theorem subsingleton_homology_of_subsingleton_space (C : RatParityComplex.{uK, uV} K)
    (k : ℚ) (ε : ZMod 2) [Subsingleton (C.space k ε)] :
    Subsingleton (C.homology k ε) := inferInstance

/-- If both parity pieces at degree `k` are subsingletons, then `k ∉ C.support`. -/
theorem not_mem_support_of_subsingleton (C : RatParityComplex.{uK, uV} K) (k : ℚ)
    (h : ∀ ε, Subsingleton (C.space k ε)) : k ∉ C.support := by
  rintro ⟨ε, hnt⟩; have := h ε; exact not_subsingleton (C.homology k ε) inferInstance

/-- When both `C.d k ε = 0` and `C.dIn k ε = 0`, `C.homology k ε ≃ₗ[K] C.space k ε`. -/
noncomputable def homologyEquivSpaceOfZero (C : RatParityComplex.{uK, uV} K) (k : ℚ) (ε : ZMod 2)
    (hd : C.d k ε = 0) (hdIn : C.dIn k ε = 0) : C.homology k ε ≃ₗ[K] C.space k ε :=
  (Submodule.quotEquivOfEqBot _ (by ext z; simp [hdIn])).trans
    ((LinearEquiv.ofEq _ _ (by rw [hd, LinearMap.ker_zero])).trans Submodule.topEquiv)

@[simp]
theorem homologyEquivSpaceOfZero_apply (C : RatParityComplex.{uK, uV} K) (k : ℚ) (ε : ZMod 2)
    (hd : C.d k ε = 0) (hdIn : C.dIn k ε = 0) (z : LinearMap.ker (C.d k ε)) :
    C.homologyEquivSpaceOfZero k ε hd hdIn (Submodule.Quotient.mk z) = (z : C.space k ε) :=
  rfl

/-- Induced linear equivalence on homology from local equivalences intertwining differentials. -/
noncomputable def homologyEquivOfLocalEquiv {C₁ : RatParityComplex.{uK, uV} K}
    {C₂ : RatParityComplex.{uK, uW} K} (k : ℚ) (ε : ZMod 2)
    (e : C₁.space k ε ≃ₗ[K] C₂.space k ε)
    (eOut : C₁.space (k - 1) (ε + 1) ≃ₗ[K] C₂.space (k - 1) (ε + 1))
    (eIn : C₁.space (k + 1) (ε + 1) ≃ₗ[K] C₂.space (k + 1) (ε + 1))
    (hOut : ∀ x, eOut (C₁.d k ε x) = C₂.d k ε (e x))
    (hIn : ∀ y, e (C₁.dIn k ε y) = C₂.dIn k ε (eIn y)) :
    C₁.homology k ε ≃ₗ[K] C₂.homology k ε := by
  let eKer : LinearMap.ker (C₁.d k ε) ≃ₗ[K] LinearMap.ker (C₂.d k ε) :=
    { toFun := fun z ↦ ⟨e z.1, by
        rw [LinearMap.mem_ker, ← hOut z.1, LinearMap.mem_ker.mp z.2, map_zero]⟩
      invFun := fun w ↦ ⟨e.symm w.1, by
        rw [LinearMap.mem_ker]
        have hw : eOut (C₁.d k ε (e.symm w.1)) = 0 := by
          rw [hOut, e.apply_symm_apply]; exact LinearMap.mem_ker.mp w.2
        exact eOut.injective (hw.trans (map_zero eOut).symm)⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add e z₁.1 z₂.1)
      map_smul' := fun c z ↦ Subtype.ext (map_smul e c z.1)
      left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
  refine Submodule.Quotient.equiv (C₁.boundaries k ε) (C₂.boundaries k ε) eKer ?_
  ext ⟨w, hw⟩; simp only [Submodule.mem_map, mem_boundaries_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨z, ⟨y, hy⟩, hzw⟩
    have hval : e z.1 = w := congrArg Subtype.val hzw
    exact ⟨eIn y, by rw [← hval, ← hy, hIn y]⟩
  · rintro ⟨y, hy⟩
    refine ⟨eKer.symm ⟨w, hw⟩, ⟨eIn.symm y, ?_⟩, eKer.apply_symm_apply _⟩
    apply e.injective
    rw [hIn, eIn.apply_symm_apply, hy]
    exact (e.apply_symm_apply w).symm

@[simp]
theorem homologyEquivOfLocalEquiv_apply {C₁ : RatParityComplex.{uK, uV} K}
    {C₂ : RatParityComplex.{uK, uW} K} (k : ℚ) (ε : ZMod 2)
    (e : C₁.space k ε ≃ₗ[K] C₂.space k ε)
    (eOut : C₁.space (k - 1) (ε + 1) ≃ₗ[K] C₂.space (k - 1) (ε + 1))
    (eIn : C₁.space (k + 1) (ε + 1) ≃ₗ[K] C₂.space (k + 1) (ε + 1))
    (hOut : ∀ x, eOut (C₁.d k ε x) = C₂.d k ε (e x))
    (hIn : ∀ y, e (C₁.dIn k ε y) = C₂.dIn k ε (eIn y))
    (z : LinearMap.ker (C₁.d k ε)) :
    homologyEquivOfLocalEquiv k ε e eOut eIn hOut hIn (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨e z.1, by
        rw [LinearMap.mem_ker, ← hOut z.1, LinearMap.mem_ker.mp z.2, map_zero]⟩ := rfl

end BasicComplex

/-! ### 3. Upper and lower truncations and homology stability -/

section Truncation

variable {K : Type uK} [Field K]

/-- Carrier keeping `V` when `P` holds and a subsingleton otherwise, with canonical `Module K`. -/
def condSpace (P : Prop) (V : Type uV) : Type uV := PLift P → V

/-- Definitional expansion of `condSpace`. -/
theorem condSpace_def (P : Prop) (V : Type uV) : condSpace P V = (PLift P → V) := rfl

instance instAddCommGroupCondSpace (P : Prop) (V : Type uV) [AddCommGroup V] :
    AddCommGroup (condSpace P V) := Pi.addCommGroup

instance instModuleCondSpace (P : Prop) (V : Type uV) [AddCommGroup V] [Module K V] :
    Module K (condSpace P V) := Pi.module _ _ _

/-- Canonical linear equivalence `condSpace P V ≃ₗ[K] V` when `P` holds. -/
def condSpaceEquivOfPos {P : Prop} {V : Type uV} [AddCommGroup V] [Module K V] (h : P) :
    condSpace P V ≃ₗ[K] V where
  toFun f := f ⟨h⟩
  invFun v _ := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem condSpaceEquivOfPos_apply {P : Prop} {V : Type uV} [AddCommGroup V] [Module K V]
    (h : P) (f : condSpace P V) : condSpaceEquivOfPos (K := K) h f = f ⟨h⟩ := rfl

@[simp]
theorem condSpaceEquivOfPos_symm_apply {P : Prop} {V : Type uV} [AddCommGroup V] [Module K V]
    (h : P) (v : V) (hp : PLift P) :
    (condSpaceEquivOfPos (K := K) h).symm v hp = v := rfl

/-- When `¬ P`, `condSpace P V` is a subsingleton. -/
theorem subsingleton_condSpace_of_neg {P : Prop} {V : Type uV} (h : ¬ P) :
    Subsingleton (condSpace P V) := ⟨fun _ _ ↦ funext fun hp ↦ (h hp.down).elim⟩

/-- The upper truncation `C.truncLe T` keeps `C.space k ε` for `k ≤ T` and makes degrees `k > T`
trivial (`Subsingleton`), restricting the differential to `k ≤ T`. -/
def truncLe (C : RatParityComplex.{uK, uV} K) (T : ℚ) : RatParityComplex.{uK, uV} K where
  space k ε := condSpace (k ≤ T) (C.space k ε)
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  d k ε :=
    if h : k ≤ T then
      { toFun := fun f _ ↦ C.d k ε (f ⟨h⟩)
        map_add' := fun f g ↦ funext fun _ ↦ map_add (C.d k ε) (f ⟨h⟩) (g ⟨h⟩)
        map_smul' := fun c f ↦ funext fun _ ↦ map_smul (C.d k ε) c (f ⟨h⟩) }
    else 0
  d_comp_d k ε x := by
    by_cases h1 : k - 1 ≤ T
    · by_cases h2 : k ≤ T
      · simp only [h1, h2, ↓reduceDIte]; exact funext fun _ ↦ C.d_comp_d k ε (x ⟨h2⟩)
      · simp [h1, h2]
    · simp [h1]

/-- Linear equivalence `(C.truncLe T).space k ε ≃ₗ[K] C.space k ε` for `k ≤ T`. -/
def truncLeSpaceEquiv (C : RatParityComplex.{uK, uV} K) {T k : ℚ} (ε : ZMod 2) (h : k ≤ T) :
    (C.truncLe T).space k ε ≃ₗ[K] C.space k ε := condSpaceEquivOfPos (K := K) h

@[simp]
theorem truncLeSpaceEquiv_apply (C : RatParityComplex.{uK, uV} K) {T k : ℚ} (ε : ZMod 2)
    (h : k ≤ T) (f : (C.truncLe T).space k ε) :
    C.truncLeSpaceEquiv ε h f = f ⟨h⟩ := rfl

@[simp]
theorem truncLeSpaceEquiv_symm_apply (C : RatParityComplex.{uK, uV} K) {T k : ℚ} (ε : ZMod 2)
    (h : k ≤ T) (v : C.space k ε) (hp : PLift (k ≤ T)) :
    (C.truncLeSpaceEquiv ε h).symm v hp = v := rfl

/-- For `T < k`, `(C.truncLe T).space k ε` is a subsingleton. -/
theorem subsingleton_truncLe_space_of_gt (C : RatParityComplex.{uK, uV} K) {T k : ℚ}
    (ε : ZMod 2) (h : T < k) : Subsingleton ((C.truncLe T).space k ε) :=
  subsingleton_condSpace_of_neg (not_le.mpr h)

/-- **Homology stability under upper truncation**: for `k ≤ T - 1`,
`(C.truncLe T).homology k ε ≃ₗ[K] C.homology k ε`. -/
noncomputable def truncLeHomologyEquiv (C : RatParityComplex.{uK, uV} K) (T k : ℚ) (ε : ZMod 2)
    (hk : k ≤ T - 1) : (C.truncLe T).homology k ε ≃ₗ[K] C.homology k ε := by
  have hk0 : k ≤ T := by linarith
  have hkOut : k - 1 ≤ T := by linarith
  have hkIn : k + 1 ≤ T := by linarith
  refine homologyEquivOfLocalEquiv k ε (C.truncLeSpaceEquiv ε hk0)
    (C.truncLeSpaceEquiv (ε + 1) hkOut) (C.truncLeSpaceEquiv (ε + 1) hkIn) ?_ ?_
  · intro x; change ((C.truncLe T).d k ε x) ⟨hkOut⟩ = C.d k ε (x ⟨hk0⟩)
    simp only [truncLe, hk0, ↓reduceDIte]; rfl
  · intro y
    have hcast : ∀ {k₁ k₂ : ℚ} {ε₁ ε₂ : ZMod 2} (hk' : k₁ = k₂) (hε' : ε₁ = ε₂)
        (h₁ : k₁ ≤ T) (h₂ : k₂ ≤ T) (z : (C.truncLe T).space k₁ ε₁),
        (C.truncLeSpaceEquiv ε₂ h₂) ((C.truncLe T).spaceCast hk' hε' z) =
          C.spaceCast hk' hε' ((C.truncLeSpaceEquiv ε₁ h₁) z) := by
      intro _ _ _ _ hk' hε' _ _ _; subst hk'; subst hε'; rfl
    rw [dIn_def, dIn_def, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, hcast _ _ (by linarith) hk0]
    congr 1
    change ((C.truncLe T).d (k + 1) (ε + 1) y) ⟨by linarith⟩ = C.d (k + 1) (ε + 1) (y ⟨hkIn⟩)
    simp only [truncLe, hkIn, ↓reduceDIte]; rfl

/-- The lower truncation `C.truncGe L` keeps `C.space k ε` for `L ≤ k` and makes degrees `k < L`
trivial (`Subsingleton`), zeroing differentials leaving below `L`. -/
def truncGe (C : RatParityComplex.{uK, uV} K) (L : ℚ) : RatParityComplex.{uK, uV} K where
  space k ε := condSpace (L ≤ k) (C.space k ε)
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  d k ε :=
    { toFun := fun f h' ↦ C.d k ε (f ⟨by linarith [h'.down]⟩)
      map_add' := fun f g ↦ funext fun _ ↦ map_add (C.d k ε) _ _
      map_smul' := fun c f ↦ funext fun _ ↦ map_smul (C.d k ε) c _ }
  d_comp_d k ε x := funext fun h'' ↦ C.d_comp_d k ε (x ⟨by linarith [h''.down]⟩)

/-- Linear equivalence `(C.truncGe L).space k ε ≃ₗ[K] C.space k ε` for `L ≤ k`. -/
def truncGeSpaceEquiv (C : RatParityComplex.{uK, uV} K) {L k : ℚ} (ε : ZMod 2) (h : L ≤ k) :
    (C.truncGe L).space k ε ≃ₗ[K] C.space k ε := condSpaceEquivOfPos (K := K) h

@[simp]
theorem truncGeSpaceEquiv_apply (C : RatParityComplex.{uK, uV} K) {L k : ℚ} (ε : ZMod 2)
    (h : L ≤ k) (f : (C.truncGe L).space k ε) :
    C.truncGeSpaceEquiv ε h f = f ⟨h⟩ := rfl

@[simp]
theorem truncGeSpaceEquiv_symm_apply (C : RatParityComplex.{uK, uV} K) {L k : ℚ} (ε : ZMod 2)
    (h : L ≤ k) (v : C.space k ε) (hp : PLift (L ≤ k)) :
    (C.truncGeSpaceEquiv ε h).symm v hp = v := rfl

/-- For `k < L`, `(C.truncGe L).space k ε` is a subsingleton. -/
theorem subsingleton_truncGe_space_of_lt (C : RatParityComplex.{uK, uV} K) {L k : ℚ}
    (ε : ZMod 2) (h : k < L) : Subsingleton ((C.truncGe L).space k ε) :=
  subsingleton_condSpace_of_neg (not_le.mpr h)

/-- **Homology stability under lower truncation**: for `L + 1 ≤ k`,
`(C.truncGe L).homology k ε ≃ₗ[K] C.homology k ε`. -/
noncomputable def truncGeHomologyEquiv (C : RatParityComplex.{uK, uV} K) (L k : ℚ) (ε : ZMod 2)
    (hk : L + 1 ≤ k) : (C.truncGe L).homology k ε ≃ₗ[K] C.homology k ε := by
  have hk0 : L ≤ k := by linarith
  have hkOut : L ≤ k - 1 := by linarith
  have hkIn : L ≤ k + 1 := by linarith
  refine homologyEquivOfLocalEquiv k ε (C.truncGeSpaceEquiv ε hk0)
    (C.truncGeSpaceEquiv (ε + 1) hkOut) (C.truncGeSpaceEquiv (ε + 1) hkIn) (fun _ ↦ rfl) ?_
  intro y
  have hcast : ∀ {k₁ k₂ : ℚ} {ε₁ ε₂ : ZMod 2} (hk' : k₁ = k₂) (hε' : ε₁ = ε₂)
      (h₁ : L ≤ k₁) (h₂ : L ≤ k₂) (z : (C.truncGe L).space k₁ ε₁),
      (C.truncGeSpaceEquiv ε₂ h₂) ((C.truncGe L).spaceCast hk' hε' z) =
        C.spaceCast hk' hε' ((C.truncGeSpaceEquiv ε₁ h₁) z) := by
    intro _ _ _ _ hk' hε' _ _ _; subst hk'; subst hε'; rfl
  rw [dIn_def, dIn_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, hcast _ _ (by linarith) hk0]; rfl

private lemma finrank_homology_sub_space (C : RatParityComplex.{uK, uV} K) (k : ℚ) (ε : ZMod 2)
    [Module.Finite K (C.space k ε)] :
    (Module.finrank K (C.homology k ε) : ℤ) - (Module.finrank K (C.space k ε) : ℤ) =
      -(Module.finrank K (LinearMap.range (C.d k ε)) : ℤ) -
        (Module.finrank K (LinearMap.range (C.d (k + 1) (ε + 1))) : ℤ) := by
  have hfr_b : Module.finrank K (C.boundaries k ε) =
      Module.finrank K (LinearMap.range (C.dIn k ε)) :=
    finrank_comap_subtype_eq (C.range_dIn_le_ker_d k ε)
  have hfr_in : Module.finrank K (LinearMap.range (C.dIn k ε)) =
      Module.finrank K (LinearMap.range (C.d (k + 1) (ε + 1))) := by
    let eCast := C.spaceCast (by ring : k + 1 - 1 = k) (zmod2_add_one_add_one ε)
    exact (LinearEquiv.finrank_eq
      { toFun := fun y ↦ ⟨eCast y.1, let ⟨x, hx⟩ := y.2; ⟨x, by simp [dIn_def, hx, eCast]⟩⟩
        invFun := fun z ↦ ⟨eCast.symm z.1, let ⟨x, hx⟩ := z.2
          ⟨x, by have hx' : eCast (C.d (k + 1) (ε + 1) x) = z.1 := hx
                 rw [← hx', eCast.symm_apply_apply]⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add eCast _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eCast _ _)
        left_inv := fun y ↦ Subtype.ext (eCast.symm_apply_apply y.1)
        right_inv := fun z ↦ Subtype.ext (eCast.apply_symm_apply z.1) }).symm
  have hq : Module.finrank K (C.homology k ε) + Module.finrank K (C.boundaries k ε) =
      Module.finrank K (LinearMap.ker (C.d k ε)) :=
    (C.boundaries k ε).finrank_quotient_add_finrank
  have hrn := (C.d k ε).finrank_range_add_finrank_ker
  rw [hfr_b, hfr_in] at hq
  omega

/-- **Signed Euler characteristic invariance for finitely supported complexes**: if `C.space k ε`
is subsingleton outside `S` and finite-dimensional on `S`, then the sum of signed Euler
characteristics of the homologies over `S` equals that of the chain spaces. -/
theorem sum_signedEulerChar_homology_eq_of_finite_support
    (C : RatParityComplex.{uK, uV} K) (S : Finset ℚ)
    (hsupp : ∀ k ∉ S, ∀ ε, Subsingleton (C.space k ε))
    (hfin : ∀ k ∈ S, ∀ ε, Module.Finite K (C.space k ε)) :
    ∑ k ∈ S, signedEulerChar K (C.homology k 0) (C.homology k 1) =
      ∑ k ∈ S, signedEulerChar K (C.space k 0) (C.space k 1) := by
  let r : ℚ → ZMod 2 → ℤ := fun k ε ↦ (Module.finrank K (LinearMap.range (C.d k ε)) : ℤ)
  have hr_shift : ∀ ε : ZMod 2, ∑ k ∈ S, r (k + 1) ε = ∑ k ∈ S, r k ε := by
    intro ε; let T := S ∪ S.image (· + 1)
    have h1 : ∑ k ∈ S, r (k + 1) ε = ∑ m ∈ S.image (· + 1), r m ε :=
      (Finset.sum_image (f := fun m ↦ r m ε) (g := (· + 1)) fun _ _ _ _ h ↦ add_right_cancel h).symm
    have h2 : ∑ m ∈ S.image (· + 1), r m ε = ∑ m ∈ T, r m ε :=
      Finset.sum_subset Finset.subset_union_right fun m _ hm ↦ by
        have hnot : m - 1 ∉ S := fun hmem ↦
          hm (Finset.mem_image.mpr ⟨m - 1, hmem, sub_add_cancel m 1⟩)
        have := hsupp (m - 1) hnot (ε + 1)
        simp [r, Module.finrank_zero_of_subsingleton]
    have h3 : ∑ m ∈ S, r m ε = ∑ m ∈ T, r m ε :=
      Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ by
        have := hsupp m hm ε
        have : Subsingleton (LinearMap.range (C.d m ε)) := ⟨fun a b ↦ Subtype.ext <| by
          obtain ⟨x, hx⟩ := a.2; obtain ⟨y, hy⟩ := b.2; rw [← hx, ← hy, Subsingleton.elim x y]⟩
        simp [r, Module.finrank_zero_of_subsingleton]
    rw [h1, h2, h3]
  have hdiff : ∑ k ∈ S, (signedEulerChar K (C.homology k 0) (C.homology k 1) -
      signedEulerChar K (C.space k 0) (C.space k 1)) = 0 := by
    have hterm : ∀ k ∈ S,
        signedEulerChar K (C.homology k 0) (C.homology k 1) -
          signedEulerChar K (C.space k 0) (C.space k 1) =
        (r (k + 1) 0 - r k 0) - (r (k + 1) 1 - r k 1) := by
      intro k hk; have := hfin k hk 0; have := hfin k hk 1
      have h0 := finrank_homology_sub_space C k 0
      have h1 := finrank_homology_sub_space C k 1
      have hr01 : r (k + 1) (0 + 1) = r (k + 1) 1 := congrArg (r (k + 1)) (zero_add 1)
      have hr11 : r (k + 1) (1 + 1) = r (k + 1) 0 := congrArg (r (k + 1)) (by decide)
      rw [signedEulerChar_def, signedEulerChar_def]
      change _ - _ = -r k 0 - r (k + 1) (0 + 1) at h0
      change _ - _ = -r k 1 - r (k + 1) (1 + 1) at h1
      rw [hr01] at h0; rw [hr11] at h1; linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, hr_shift 0, hr_shift 1, sub_self, sub_self, sub_self]
  exact sub_eq_zero.mp (by rwa [Finset.sum_sub_distrib] at hdiff)

end Truncation

/-! ### 4. Filtered homological perturbation transfer on `ℕ+`-graded direct sums -/

section FilteredPerturbation

variable {R : Type*} [Ring R]

/-- The filtration submodule `F_n` of `⨁ p : ℕ+, M p` of elements supported on `p ≤ n`. -/
def filtSubmodule (M : ℕ+ → Type*) [∀ p, AddCommGroup (M p)] [∀ p, Module R (M p)]
    (n : ℕ) : Submodule R (⨁ p : ℕ+, M p) where
  carrier := {x | ∀ q : ℕ+, n < (q : ℕ) → x q = 0}
  add_mem' hx hy q hq := by simp [hx q hq, hy q hq]
  zero_mem' q _ := by simp
  smul_mem' c x hx q hq := by rw [DirectSum.smul_apply, hx q hq, smul_zero]

@[simp]
theorem mem_filtSubmodule_iff {M : ℕ+ → Type*} [∀ p, AddCommGroup (M p)] [∀ p, Module R (M p)]
    {n : ℕ} {x : ⨁ p : ℕ+, M p} :
    x ∈ filtSubmodule (R := R) M n ↔ ∀ q : ℕ+, n < (q : ℕ) → x q = 0 := Iff.rfl

/-- `F_0 = ⊥` since every `q : ℕ+` satisfies `0 < (q : ℕ)`. -/
@[simp]
theorem filtSubmodule_zero {M : ℕ+ → Type*} [∀ p, AddCommGroup (M p)] [∀ p, Module R (M p)] :
    filtSubmodule (R := R) M 0 = ⊥ := by
  ext x; simp only [mem_filtSubmodule_iff, Submodule.mem_bot]
  exact ⟨fun hx ↦ DirectSum.ext_component R fun q ↦ hx q q.pos, by rintro rfl q _; simp⟩

/-- Every element of `⨁ p : ℕ+, M p` belongs to `filtSubmodule M n` for some `n : ℕ`. -/
theorem exists_mem_filtSubmodule {M : ℕ+ → Type*} [∀ p, AddCommGroup (M p)] [∀ p, Module R (M p)]
    (x : ⨁ p : ℕ+, M p) : ∃ n : ℕ, x ∈ filtSubmodule (R := R) M n := by
  classical
  refine ⟨x.support.sup (fun p : ℕ+ ↦ (p : ℕ)), fun q hq ↦ ?_⟩
  by_contra hne
  have hle := Finset.le_sup (f := fun p : ℕ+ ↦ (p : ℕ)) (DFinsupp.mem_support_iff.mpr hne)
  omega

private lemma map_mem_filtSubmodule {M N : ℕ+ → Type*}
    [∀ p, AddCommGroup (M p)] [∀ p, Module R (M p)]
    [∀ p, AddCommGroup (N p)] [∀ p, Module R (N p)]
    {f : (⨁ p : ℕ+, M p) →ₗ[R] (⨁ p : ℕ+, N p)} {m n : ℕ}
    (hf : ∀ (p q : ℕ+) (x : M p), (p : ℕ) ≤ n → m < (q : ℕ) →
      f (DirectSum.lof R ℕ+ M p x) q = 0)
    {x : ⨁ p : ℕ+, M p} (hx : x ∈ filtSubmodule (R := R) M n) :
    f x ∈ filtSubmodule (R := R) N m := by
  classical
  intro q hq
  have hxsum : x = ∑ p ∈ x.support, DirectSum.lof R ℕ+ M p (x p) :=
    (DFinsupp.sum_single (f := x)).symm
  rw [hxsum, map_sum]
  change DirectSum.component R ℕ+ N q (∑ p ∈ x.support, f (DirectSum.lof R ℕ+ M p (x p))) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun p hp ↦ hf p q (x p) ?_ hq
  by_contra hgt; exact (DFinsupp.mem_support_iff.mp hp) (hx p (lt_of_not_ge hgt))

/-- **Local nilpotency of filtered perturbations**: if `δ` strictly lowers the `ℕ+`-filtration
degree and `c.homotopy` does not increase it, then `δ * c.homotopy` is pointwise locally
nilpotent on `⨁ p : ℕ+, M p`. -/
theorem locallyNilpotent_comp_homotopy_of_strictlyLowering
    {M : ℕ+ → Type*} [∀ p, AddCommGroup (M p)] [∀ p, Module R (M p)]
    {N : Type*} [AddCommGroup N] [Module R N]
    {d₀ : Module.End R (⨁ p : ℕ+, M p)} {dN : Module.End R N}
    (c : TauCeti.LinearSpecialContraction d₀ dN) {δ : Module.End R (⨁ p : ℕ+, M p)}
    (hδ : ∀ (p q : ℕ+) (x : M p), p ≤ q → δ (DirectSum.lof R ℕ+ M p x) q = 0)
    (hh : ∀ (p q : ℕ+) (x : M p), p < q → c.homotopy (DirectSum.lof R ℕ+ M p x) q = 0) :
    ∀ x : ⨁ p : ℕ+, M p, ∃ k : ℕ, ((δ * c.homotopy) ^ k) x = 0 := by
  have hpow : ∀ (n : ℕ) (x : ⨁ p : ℕ+, M p),
      x ∈ filtSubmodule (R := R) M n → ((δ * c.homotopy) ^ n) x = 0 := by
    intro n; induction n with
    | zero => intro x hx; rw [filtSubmodule_zero, Submodule.mem_bot] at hx; simp [hx]
    | succ n ih =>
      intro x hx
      have h1 : c.homotopy x ∈ filtSubmodule (R := R) M (n + 1) :=
        map_mem_filtSubmodule (fun p q y hp hq ↦ hh p q y (lt_of_le_of_lt (a := (p : ℕ)) hp hq)) hx
      have h2 : δ (c.homotopy x) ∈ filtSubmodule (R := R) M n :=
        map_mem_filtSubmodule (fun p q y hp hq ↦ hδ p q y (show (p : ℕ) ≤ (q : ℕ) by omega)) h1
      rw [pow_succ, mul_apply_eq_comp]; exact ih _ h2
  intro x; obtain ⟨n, hn⟩ := exists_mem_filtSubmodule (R := R) x; exact ⟨n, hpow n x hn⟩

/-- **Filtered homological perturbation homology equivalence**: for a special contraction `c` on
`⨁ p : ℕ+, M p` whose homotopy does not increase `p` and a perturbation `δ` strictly lowering `p`
with `d₀² = 0` and `(d₀ + δ)² = 0`, `H(⨁ M, d₀ + δ) ≃ₗ[R] H(N, dN'(δ))`. -/
noncomputable def filteredPerturbHomologyEquiv
    {M : ℕ+ → Type*} [∀ p, AddCommGroup (M p)] [∀ p, Module R (M p)]
    {N : Type*} [AddCommGroup N] [Module R N]
    {d₀ : Module.End R (⨁ p : ℕ+, M p)} {dN : Module.End R N}
    (c : TauCeti.LinearSpecialContraction d₀ dN) {δ : Module.End R (⨁ p : ℕ+, M p)}
    (hd₀ : d₀ ∘ₗ d₀ = 0) (hδ_sq : (d₀ + δ) ∘ₗ (d₀ + δ) = 0)
    (hδ : ∀ (p q : ℕ+) (x : M p), p ≤ q → δ (DirectSum.lof R ℕ+ M p x) q = 0)
    (hh : ∀ (p q : ℕ+) (x : M p), p < q → c.homotopy (DirectSum.lof R ℕ+ M p x) q = 0) :
    (d₀ + δ).homology hδ_sq ≃ₗ[R]
      (c.perturbedDifferential δ).homology (c.perturbedDifferential_sq_eq_zero hd₀ hδ_sq) :=
  c.perturbHomologyEquivOfLocallyNilpotent hd₀ hδ_sq
    (locallyNilpotent_comp_homotopy_of_strictlyLowering c hδ hh)

/-- Definitional expansion of `filteredPerturbHomologyEquiv`. -/
theorem filteredPerturbHomologyEquiv_def
    {M : ℕ+ → Type*} [∀ p, AddCommGroup (M p)] [∀ p, Module R (M p)]
    {N : Type*} [AddCommGroup N] [Module R N]
    {d₀ : Module.End R (⨁ p : ℕ+, M p)} {dN : Module.End R N}
    (c : TauCeti.LinearSpecialContraction d₀ dN) {δ : Module.End R (⨁ p : ℕ+, M p)}
    (hd₀ : d₀ ∘ₗ d₀ = 0) (hδ_sq : (d₀ + δ) ∘ₗ (d₀ + δ) = 0)
    (hδ : ∀ (p q : ℕ+) (x : M p), p ≤ q → δ (DirectSum.lof R ℕ+ M p x) q = 0)
    (hh : ∀ (p q : ℕ+) (x : M p), p < q → c.homotopy (DirectSum.lof R ℕ+ M p x) q = 0) :
    filteredPerturbHomologyEquiv c hd₀ hδ_sq hδ hh =
      c.perturbHomologyEquivOfLocallyNilpotent hd₀ hδ_sq
        (locallyNilpotent_comp_homotopy_of_strictlyLowering c hδ hh) := rfl

/-- When `dN = 0` and `c.incl`, `c.proj`, `c.homotopy` do not increase filtration degree `p`
while `δ` strictly lowers `p`, `c.perturbedDifferential δ` strictly lowers `p`. -/
theorem perturbedDifferential_strictlyLowering
    {M N : ℕ+ → Type*} [∀ p, AddCommGroup (M p)] [∀ p, Module R (M p)]
    [∀ p, AddCommGroup (N p)] [∀ p, Module R (N p)] {d₀ : Module.End R (⨁ p : ℕ+, M p)}
    (c : TauCeti.LinearSpecialContraction d₀ (0 : Module.End R (⨁ p : ℕ+, N p)))
    {δ : Module.End R (⨁ p : ℕ+, M p)}
    (hδ : ∀ (p q : ℕ+) (x : M p), p ≤ q → δ (DirectSum.lof R ℕ+ M p x) q = 0)
    (hh : ∀ (p q : ℕ+) (x : M p), p < q → c.homotopy (DirectSum.lof R ℕ+ M p x) q = 0)
    (hi : ∀ (p q : ℕ+) (y : N p), p < q → c.incl (DirectSum.lof R ℕ+ N p y) q = 0)
    (hp : ∀ (p q : ℕ+) (x : M p), p < q → c.proj (DirectSum.lof R ℕ+ M p x) q = 0) :
    ∀ (p q : ℕ+) (y : N p), p ≤ q →
      c.perturbedDifferential δ (DirectSum.lof R ℕ+ N p y) q = 0 := by
  have hnil := locallyNilpotent_comp_homotopy_of_strictlyLowering c hδ hh
  have hU : IsUnit (1 + δ * c.homotopy) :=
    Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _ hnil
  have hpow_mem : ∀ (n k : ℕ) (x : ⨁ p : ℕ+, M p),
      x ∈ filtSubmodule (R := R) M n →
        ((-(δ * c.homotopy)) ^ k) x ∈ filtSubmodule (R := R) M n := by
    intro n k; induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx; rw [pow_succ, mul_apply_eq_comp]; apply ih
      rw [LinearMap.neg_apply]; apply Submodule.neg_mem
      have h1 := map_mem_filtSubmodule
        (fun p q y hp hq ↦ hh p q y (lt_of_le_of_lt (a := (p : ℕ)) hp hq)) hx
      exact map_mem_filtSubmodule
        (fun p q y hp hq ↦ hδ p q y (show (p : ℕ) ≤ (q : ℕ) by omega)) h1
  intro p q y hpq
  rw [c.perturbedDifferential_def, zero_add, LinearMap.comp_apply, LinearMap.comp_apply]
  have hz : c.incl (DirectSum.lof R ℕ+ N p y) ∈ filtSubmodule (R := R) M (p : ℕ) :=
    fun r hr ↦ hi p r y hr
  have hδz : δ (c.incl (DirectSum.lof R ℕ+ N p y)) ∈ filtSubmodule (R := R) M ((p : ℕ) - 1) :=
    map_mem_filtSubmodule (fun r s z hr hs ↦ hδ r s z (show (r : ℕ) ≤ (s : ℕ) by
      have := s.pos; omega)) hz
  obtain ⟨k, hk⟩ := hnil (δ (c.incl (DirectSum.lof R ℕ+ N p y)))
  have hX : c.perturbationSeries δ (c.incl (DirectSum.lof R ℕ+ N p y)) ∈
      filtSubmodule (R := R) M ((p : ℕ) - 1) := by
    rw [c.perturbationSeries_apply_eq_sum_of_pow_apply_eq_zero δ hU hk]
    exact Submodule.sum_mem _ fun j _ ↦ hpow_mem _ j _ hδz
  have hproj := map_mem_filtSubmodule
    (fun r s z hr hs ↦ hp r s z (lt_of_le_of_lt (a := (r : ℕ)) hr hs)) hX
  exact hproj q (by have := p.pos; have : (p : ℕ) ≤ (q : ℕ) := hpq; omega)

end FilteredPerturbation

/-! ### 5. Cofinal alternating transfer-map isomorphism lemma -/

section CofinalAlternating

open CategoryTheory

/-- **Cofinal alternating transfer-map isomorphism lemma**: in any category `C`, if `f : X₀ ⟶ X₁`
and `g : Y₀ ⟶ Y₁` are isomorphisms and alternating morphisms `φ : X₀ ⟶ Y₀`, `ψ : Y₀ ⟶ X₁`,
`χ : X₁ ⟶ Y₁` satisfy `φ ≫ ψ = f` and `ψ ≫ χ = g`, then `ψ` is an isomorphism. -/
theorem isIso_of_cofinal_alternating {C : Type*} [Category C] {X₀ X₁ Y₀ Y₁ : C}
    (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁) [IsIso f] [IsIso g]
    (φ : X₀ ⟶ Y₀) (ψ : Y₀ ⟶ X₁) (χ : X₁ ⟶ Y₁)
    (h₁ : φ ≫ ψ = f) (h₂ : ψ ≫ χ = g) : IsIso ψ := by
  have hright : ψ ≫ (χ ≫ inv g) = 𝟙 Y₀ := by rw [← Category.assoc, h₂, IsIso.hom_inv_id]
  have hleft : (inv f ≫ φ) ≫ ψ = 𝟙 X₁ := by rw [Category.assoc, h₁, IsIso.inv_hom_id]
  have hinv_eq : χ ≫ inv g = inv f ≫ φ := calc
    χ ≫ inv g = ((inv f ≫ φ) ≫ ψ) ≫ (χ ≫ inv g) := by rw [hleft, Category.id_comp]
    _ = (inv f ≫ φ) ≫ (ψ ≫ (χ ≫ inv g)) := by simp only [Category.assoc]
    _ = inv f ≫ φ := by rw [hright, Category.comp_id]
  exact ⟨⟨χ ≫ inv g, hright, hinv_eq ▸ hleft⟩⟩

/-- Under the hypotheses of `isIso_of_cofinal_alternating`, `X₀` and `Y₀` are isomorphic. -/
theorem exists_iso_of_cofinal_alternating {C : Type*} [Category C] {X₀ X₁ Y₀ Y₁ : C}
    (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁) [IsIso f] [IsIso g]
    (φ : X₀ ⟶ Y₀) (ψ : Y₀ ⟶ X₁) (χ : X₁ ⟶ Y₁)
    (h₁ : φ ≫ ψ = f) (h₂ : ψ ≫ χ = g) : Nonempty (X₀ ≅ Y₀) :=
  have := isIso_of_cofinal_alternating f g φ ψ χ h₁ h₂
  ⟨asIso f ≪≫ (asIso ψ).symm⟩

/-- **Elementary cofinal alternating bijection lemma**: for arbitrary universe-polymorphic types
`X₀, X₁, Y₀, Y₁`, bijections `f : X₀ → X₁` and `g : Y₀ → Y₁`, and maps `φ : X₀ → Y₀`,
`ψ : Y₀ → X₁`, `χ : X₁ → Y₁` satisfying `ψ ∘ φ = f` and `χ ∘ ψ = g`, `ψ` is bijective. -/
theorem bijective_of_cofinal_alternating {X₀ : Type*} {X₁ : Type*} {Y₀ : Type*} {Y₁ : Type*}
    (f : X₀ → X₁) (g : Y₀ → Y₁) (hf : Function.Bijective f) (hg : Function.Bijective g)
    (φ : X₀ → Y₀) (ψ : Y₀ → X₁) (χ : X₁ → Y₁)
    (h₁ : ψ ∘ φ = f) (h₂ : χ ∘ ψ = g) : Function.Bijective ψ :=
  ⟨Function.Injective.of_comp (f := χ) (h₂.symm ▸ hg.1),
   Function.Surjective.of_comp (g := φ) (h₁.symm ▸ hf.2)⟩

/-- **Cofinal alternating `R`-linear equivalence lemma**: given two `ℕ`-indexed families of
`R`-modules (in arbitrary universes) with bijective contravariant transition maps `f₁, f₂` and
alternating `R`-linear maps `χ : M₂ j₁ →ₗ[R] M₁ i₁`, `ψ : M₁ i₁ →ₗ[R] M₂ j₀`,
`φ : M₂ j₀ →ₗ[R] M₁ i₀` satisfying `φ.comp ψ = f₁ hi` and `ψ.comp χ = f₂ hj`, there is an
`R`-linear equivalence `M₁ 0 ≃ₗ[R] M₂ 0`. -/
theorem nonempty_linearEquiv_of_cofinal_alternating
    {R : Type*} [Ring R] {M₁ : ℕ → Type*} {M₂ : ℕ → Type*}
    [∀ i, AddCommGroup (M₁ i)] [∀ i, Module R (M₁ i)]
    [∀ i, AddCommGroup (M₂ i)] [∀ i, Module R (M₂ i)]
    (f₁ : ∀ {i j}, i ≤ j → M₁ j →ₗ[R] M₁ i)
    (f₂ : ∀ {i j}, i ≤ j → M₂ j →ₗ[R] M₂ i)
    (hf₁ : ∀ {i j} (h : i ≤ j), Function.Bijective (f₁ h))
    (hf₂ : ∀ {i j} (h : i ≤ j), Function.Bijective (f₂ h))
    {i₀ i₁ j₀ j₁ : ℕ} (hi : i₀ ≤ i₁) (hj : j₀ ≤ j₁)
    (χ : M₂ j₁ →ₗ[R] M₁ i₁) (ψ : M₁ i₁ →ₗ[R] M₂ j₀) (φ : M₂ j₀ →ₗ[R] M₁ i₀)
    (h₁ : φ.comp ψ = f₁ hi) (h₂ : ψ.comp χ = f₂ hj) :
    Nonempty (M₁ 0 ≃ₗ[R] M₂ 0) :=
  have hψ : Function.Bijective ψ :=
    bijective_of_cofinal_alternating (f₂ hj) (f₁ hi) (hf₂ hj) (hf₁ hi) χ ψ φ
      (congrArg DFunLike.coe h₂) (congrArg DFunLike.coe h₁)
  let e₁ : M₁ i₁ ≃ₗ[R] M₁ 0 :=
    LinearEquiv.ofBijective (f₁ (Nat.zero_le i₁)) (hf₁ (Nat.zero_le i₁))
  let e₂ : M₂ j₀ ≃ₗ[R] M₂ 0 :=
    LinearEquiv.ofBijective (f₂ (Nat.zero_le j₀)) (hf₂ (Nat.zero_le j₀))
  ⟨(e₁.symm.trans (LinearEquiv.ofBijective ψ hψ)).trans e₂⟩

/-- **Cofinal alternating additive-group equivalence lemma**: given two `ℕ`-indexed families of
additive abelian groups (in arbitrary universes) with bijective contravariant transition
homomorphisms `f₁, f₂` and alternating homomorphisms `χ : M₂ j₁ →+ M₁ i₁`, `ψ : M₁ i₁ →+ M₂ j₀`,
`φ : M₂ j₀ →+ M₁ i₀` satisfying `φ.comp ψ = f₁ hi` and `ψ.comp χ = f₂ hj`, there is an additive
equivalence `M₁ 0 ≃+ M₂ 0`. -/
theorem nonempty_addEquiv_of_cofinal_alternating
    {M₁ : ℕ → Type*} {M₂ : ℕ → Type*}
    [∀ i, AddCommGroup (M₁ i)] [∀ i, AddCommGroup (M₂ i)]
    (f₁ : ∀ {i j}, i ≤ j → M₁ j →+ M₁ i)
    (f₂ : ∀ {i j}, i ≤ j → M₂ j →+ M₂ i)
    (hf₁ : ∀ {i j} (h : i ≤ j), Function.Bijective (f₁ h))
    (hf₂ : ∀ {i j} (h : i ≤ j), Function.Bijective (f₂ h))
    {i₀ i₁ j₀ j₁ : ℕ} (hi : i₀ ≤ i₁) (hj : j₀ ≤ j₁)
    (χ : M₂ j₁ →+ M₁ i₁) (ψ : M₁ i₁ →+ M₂ j₀) (φ : M₂ j₀ →+ M₁ i₀)
    (h₁ : φ.comp ψ = f₁ hi) (h₂ : ψ.comp χ = f₂ hj) :
    Nonempty (M₁ 0 ≃+ M₂ 0) :=
  have hψ : Function.Bijective ψ :=
    bijective_of_cofinal_alternating (f₂ hj) (f₁ hi) (hf₂ hj) (hf₁ hi) χ ψ φ
      (congrArg DFunLike.coe h₂) (congrArg DFunLike.coe h₁)
  let e₁ : M₁ i₁ ≃+ M₁ 0 :=
    AddEquiv.ofBijective (f₁ (Nat.zero_le i₁)) (hf₁ (Nat.zero_le i₁))
  let e₂ : M₂ j₀ ≃+ M₂ 0 :=
    AddEquiv.ofBijective (f₂ (Nat.zero_le j₀)) (hf₂ (Nat.zero_le j₀))
  ⟨(e₁.symm.trans (AddEquiv.ofBijective ψ hψ)).trans e₂⟩

end CofinalAlternating

end RatParityComplex

module

public import PaperLib.Analysis.TotalPositivity.Toeplitz
public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RepresentationTheory.Tensor.Power

/-!
# Equivariantly Log-Concave and Strongly Equivariantly Log-Concave Graded Representations

This module develops the foundational theory of equivariantly log-concave and strongly equivariantly
log-concave $\mathbb{N}$-graded linear representations `ρ : ∀ k : ℕ, Representation A H (V k)` of a
monoid `H` over a commutative semiring `A` (introduced by Gedeon, Proudfoot, and Young in the study
of equivariant Kazhdan--Lusztig polynomials of matroids), together with canonical bridges to
`IsLogConcaveSeq`, `IsLogConcaveAt`, `IsLogConcaveFin`, `natLogConcaveDiscr`, and order-`2` total
nonnegativity of `Matrix.lowerTriangularToeplitz`.

## Main declarations

- **Core predicates and constructors**:
  `PaperLib.Representation.IsEquivariantlyLogConcave`,
  `PaperLib.Representation.IsStronglyEquivariantlyLogConcave`,
  `PaperLib.Representation.isEquivariantlyLogConcave_def`,
  `PaperLib.Representation.isEquivariantlyLogConcave_iff`,
  `PaperLib.Representation.isStronglyEquivariantlyLogConcave_def`,
  `PaperLib.Representation.isStronglyEquivariantlyLogConcave_iff`,
  `PaperLib.Representation.isEquivariantlyLogConcave_iff_succ`,
  `PaperLib.Representation.isStronglyEquivariantlyLogConcave_iff_succ`,
  `PaperLib.Representation.isEquivariantlyLogConcave_iff_isIntertwiningMap`,
  `PaperLib.Representation.isStronglyEquivariantlyLogConcave_iff_isIntertwiningMap`,
  `PaperLib.Representation.IsEquivariantlyLogConcave.of_intertwiningMap`,
  `PaperLib.Representation.IsStronglyEquivariantlyLogConcave.of_intertwiningMap`,
  `PaperLib.Representation.IsEquivariantlyLogConcave.of_linearMap`,
  `PaperLib.Representation.IsStronglyEquivariantlyLogConcave.of_linearMap`,
  `PaperLib.Representation.IsStronglyEquivariantlyLogConcave.isEquivariantlyLogConcave`.
- **Tensor equivalences and structural permanence**:
  `PaperLib.Representation.Equiv.tensor`,
  `PaperLib.Representation.TensorProduct.tensorTensorTensorComm`,
  `PaperLib.Representation.IsEquivariantlyLogConcave.of_equiv`,
  `PaperLib.Representation.isEquivariantlyLogConcave_congr`,
  `PaperLib.Representation.IsStronglyEquivariantlyLogConcave.of_equiv`,
  `PaperLib.Representation.isStronglyEquivariantlyLogConcave_congr`,
  `PaperLib.Representation.IsEquivariantlyLogConcave.comp_monoidHom`,
  `PaperLib.Representation.isEquivariantlyLogConcave_comp_monoidHom_iff_of_surjective`,
  `PaperLib.Representation.IsStronglyEquivariantlyLogConcave.comp_monoidHom`,
  `PaperLib.Representation.isStronglyEquivariantlyLogConcave_comp_monoidHom_iff_of_surjective`,
  `PaperLib.Representation.IsEquivariantlyLogConcave.shift`,
  `PaperLib.Representation.IsStronglyEquivariantlyLogConcave.shift`,
  `PaperLib.Representation.isStronglyEquivariantlyLogConcave_const`,
  `PaperLib.Representation.isEquivariantlyLogConcave_const`,
  `PaperLib.Representation.isStronglyEquivariantlyLogConcave_tensorPower`,
  `PaperLib.Representation.isEquivariantlyLogConcave_tensorPower`,
  `PaperLib.Representation.IsEquivariantlyLogConcave.tprod_const`,
  `PaperLib.Representation.IsStronglyEquivariantlyLogConcave.tprod_const`,
  `PaperLib.Representation.IsEquivariantlyLogConcave.const_tprod`,
  `PaperLib.Representation.IsStronglyEquivariantlyLogConcave.const_tprod`,
  `PaperLib.Representation.IsEquivariantlyLogConcave.tprod`,
  `PaperLib.Representation.IsStronglyEquivariantlyLogConcave.tprod`,
  `PaperLib.Representation.IsEquivariantlyLogConcave.external_tprod`,
  `PaperLib.Representation.IsStronglyEquivariantlyLogConcave.external_tprod`,
  `PaperLib.Representation.permFinThreeTensorPower`,
  `PaperLib.Representation.isStronglyEquivariantlyLogConcave_permFinThreeTensorPower`,
  `PaperLib.Representation.injective_permFinThreeTensorPower_one`,
  `PaperLib.Representation.exists_mul_ne_comm_perm_fin_three`.
- **Finite-rank inequalities, canonical bridges, and separation counterexamples**:
  `PaperLib.Representation.IsEquivariantlyLogConcave.finrank_mul_finrank_le`,
  `PaperLib.Representation.IsStronglyEquivariantlyLogConcave.finrank_mul_finrank_le`,
  `PaperLib.Representation.isEquivariantlyLogConcave_iff_finrank_mul_le_of_isTrivial`,
  `PaperLib.Representation.isStronglyEquivariantlyLogConcave_iff_finrank_mul_le_of_isTrivial`,
  `PaperLib.Representation.IsEquivariantlyLogConcave.isLogConcaveSeq_finrank`,
  `PaperLib.Representation.IsEquivariantlyLogConcave.isLogConcaveAt_finrank`,
  `PaperLib.Representation.IsEquivariantlyLogConcave.isLogConcaveFin_finrank`,
  `PaperLib.Representation.IsEquivariantlyLogConcave.natLogConcaveDiscr_finrank_nonneg`,
  `PaperLib.Representation.isEquivariantlyLogConcave_iff_isLogConcaveSeq_finrank_of_isTrivial`,
  `PaperLib.Representation.IsStronglyEquivariantlyLogConcave.finrank_noInternalZeros`,
  order-`2` lower-triangular Toeplitz total-nonnegativity lift and trivial-action equivalences,
  `PaperLib.Representation.gapGradedRep`,
  `PaperLib.Representation.isEquivariantlyLogConcave_gapGradedRep`,
  `PaperLib.Representation.not_isStronglyEquivariantlyLogConcave_gapGradedRep`,
  `PaperLib.Representation.zmodTwoSign`,
  `PaperLib.Representation.zmodTwoSignGradedRep`,
  `PaperLib.Representation.finrank_zmodTwoSignGradedRep`,
  `PaperLib.Representation.finrank_mul_le_zmodTwoSignGradedRep`,
  `PaperLib.Representation.isLogConcaveSeq_finrank_zmodTwoSignGradedRep`,
  `PaperLib.Representation.isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_zmodTwoSignGradedRep`,
  `PaperLib.Representation.not_isEquivariantlyLogConcave_zmodTwoSignGradedRep`,
  `PaperLib.Representation.not_isStronglyEquivariantlyLogConcave_zmodTwoSignGradedRep`.

## References

- K. Gedeon, N. Proudfoot, and B. Young, *The equivariant Kazhdan--Lusztig polynomial of a
  matroid*, J. Combin. Theory Ser. A **150** (2017), 267--294, DOI:10.1016/j.jcta.2017.03.007.
- J. P. Matherne, D. Miyata, N. Proudfoot, and E. Ramos, *Equivariant log concavity and
  representation stability*, Int. Math. Res. Not. IMRN (2021), DOI:10.1093/imrn/rnab352.
-/

public section

open scoped TensorProduct

namespace PaperLib.Representation

open _root_.Representation

/-! ### 1. Core Definitions, Characterizations, and Constructors -/

section Defs

variable {A H : Type*} {V : ℕ → Type*}
  [CommSemiring A] [Monoid H] [∀ k, AddCommMonoid (V k)] [∀ k, Module A (V k)]

/-- A $\mathbb{N}$-graded `A`-linear representation `ρ : ∀ k : ℕ, Representation A H (V k)` of a
monoid `H` is equivariantly log-concave if for every `i ≥ 1` there exists an injective
`H`-intertwining `A`-linear map `(V (i - 1) ⊗[A] V (i + 1)) →ₗ[A] (V i ⊗[A] V i)`. -/
def IsEquivariantlyLogConcave (ρ : ∀ k : ℕ, Representation A H (V k)) : Prop :=
  ∀ ⦃i : ℕ⦄, 1 ≤ i →
    ∃ f : IntertwiningMap ((ρ (i - 1)).tprod (ρ (i + 1))) ((ρ i).tprod (ρ i)),
      Function.Injective f

/-- Definitional equation for `PaperLib.Representation.IsEquivariantlyLogConcave`. -/
theorem isEquivariantlyLogConcave_def (ρ : ∀ k : ℕ, Representation A H (V k)) :
    IsEquivariantlyLogConcave ρ =
      (∀ ⦃i : ℕ⦄, 1 ≤ i →
        ∃ f : IntertwiningMap ((ρ (i - 1)).tprod (ρ (i + 1))) ((ρ i).tprod (ρ i)),
          Function.Injective f) := by
  rfl

/-- Characterization of `PaperLib.Representation.IsEquivariantlyLogConcave` as an equivalence. -/
theorem isEquivariantlyLogConcave_iff {ρ : ∀ k : ℕ, Representation A H (V k)} :
    IsEquivariantlyLogConcave ρ ↔
      ∀ ⦃i : ℕ⦄, 1 ≤ i →
        ∃ f : IntertwiningMap ((ρ (i - 1)).tprod (ρ (i + 1))) ((ρ i).tprod (ρ i)),
          Function.Injective f := by
  rfl

/-- A $\mathbb{N}$-graded `A`-linear representation `ρ : ∀ k : ℕ, Representation A H (V k)` of a
monoid `H` is strongly equivariantly log-concave if for all `ℓ, k : ℕ` with `1 ≤ ℓ ≤ k` there
exists an injective `H`-intertwining `A`-linear map
`(V (ℓ - 1) ⊗[A] V (k + 1)) →ₗ[A] (V ℓ ⊗[A] V k)`. -/
def IsStronglyEquivariantlyLogConcave (ρ : ∀ k : ℕ, Representation A H (V k)) : Prop :=
  ∀ ⦃ℓ k : ℕ⦄, 1 ≤ ℓ → ℓ ≤ k →
    ∃ f : IntertwiningMap ((ρ (ℓ - 1)).tprod (ρ (k + 1))) ((ρ ℓ).tprod (ρ k)),
      Function.Injective f

/-- Definitional equation for `PaperLib.Representation.IsStronglyEquivariantlyLogConcave`. -/
theorem isStronglyEquivariantlyLogConcave_def (ρ : ∀ k : ℕ, Representation A H (V k)) :
    IsStronglyEquivariantlyLogConcave ρ =
      (∀ ⦃ℓ k : ℕ⦄, 1 ≤ ℓ → ℓ ≤ k →
        ∃ f : IntertwiningMap ((ρ (ℓ - 1)).tprod (ρ (k + 1))) ((ρ ℓ).tprod (ρ k)),
          Function.Injective f) := by
  rfl

/-- Characterization of `PaperLib.Representation.IsStronglyEquivariantlyLogConcave` as an
equivalence. -/
theorem isStronglyEquivariantlyLogConcave_iff {ρ : ∀ k : ℕ, Representation A H (V k)} :
    IsStronglyEquivariantlyLogConcave ρ ↔
      ∀ ⦃ℓ k : ℕ⦄, 1 ≤ ℓ → ℓ ≤ k →
        ∃ f : IntertwiningMap ((ρ (ℓ - 1)).tprod (ρ (k + 1))) ((ρ ℓ).tprod (ρ k)),
          Function.Injective f := by
  rfl

/-- Constructor for `IsEquivariantlyLogConcave` from an explicit family of bundled intertwining
maps and proof of their injectivity. -/
theorem IsEquivariantlyLogConcave.of_intertwiningMap
    {ρ : ∀ k : ℕ, Representation A H (V k)}
    (f : ∀ i : ℕ, 1 ≤ i →
      IntertwiningMap ((ρ (i - 1)).tprod (ρ (i + 1))) ((ρ i).tprod (ρ i)))
    (hf : ∀ i : ℕ, (hi : 1 ≤ i) → Function.Injective (f i hi)) :
    IsEquivariantlyLogConcave ρ :=
  fun i hi ↦ ⟨f i hi, hf i hi⟩

/-- Constructor for `IsStronglyEquivariantlyLogConcave` from an explicit family of bundled
intertwining maps and proof of their injectivity. -/
theorem IsStronglyEquivariantlyLogConcave.of_intertwiningMap
    {ρ : ∀ k : ℕ, Representation A H (V k)}
    (f : ∀ ℓ k : ℕ, 1 ≤ ℓ → ℓ ≤ k →
      IntertwiningMap ((ρ (ℓ - 1)).tprod (ρ (k + 1))) ((ρ ℓ).tprod (ρ k)))
    (hf : ∀ ℓ k : ℕ, (h₁ : 1 ≤ ℓ) → (h₂ : ℓ ≤ k) → Function.Injective (f ℓ k h₁ h₂)) :
    IsStronglyEquivariantlyLogConcave ρ :=
  fun ℓ k h₁ h₂ ↦ ⟨f ℓ k h₁ h₂, hf ℓ k h₁ h₂⟩

/-- Unbundled characterization of `IsEquivariantlyLogConcave` via `IsIntertwiningMap`. -/
theorem isEquivariantlyLogConcave_iff_isIntertwiningMap
    {ρ : ∀ k : ℕ, Representation A H (V k)} :
    IsEquivariantlyLogConcave ρ ↔
      ∀ ⦃i : ℕ⦄, 1 ≤ i →
        ∃ f : (V (i - 1) ⊗[A] V (i + 1)) →ₗ[A] (V i ⊗[A] V i),
          IsIntertwiningMap ((ρ (i - 1)).tprod (ρ (i + 1))) ((ρ i).tprod (ρ i)) f ∧
            Function.Injective f := by
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h hi
    exact ⟨f.toLinearMap, ⟨f.isIntertwining⟩, hf⟩
  · obtain ⟨f, hf₁, hf₂⟩ := h hi
    exact ⟨f.intertwiningMap_of_isIntertwiningMap _ _ hf₁.isIntertwining, hf₂⟩

/-- Unbundled characterization of `IsStronglyEquivariantlyLogConcave` via `IsIntertwiningMap`. -/
theorem isStronglyEquivariantlyLogConcave_iff_isIntertwiningMap
    {ρ : ∀ k : ℕ, Representation A H (V k)} :
    IsStronglyEquivariantlyLogConcave ρ ↔
      ∀ ⦃ℓ k : ℕ⦄, 1 ≤ ℓ → ℓ ≤ k →
        ∃ f : (V (ℓ - 1) ⊗[A] V (k + 1)) →ₗ[A] (V ℓ ⊗[A] V k),
          IsIntertwiningMap ((ρ (ℓ - 1)).tprod (ρ (k + 1))) ((ρ ℓ).tprod (ρ k)) f ∧
            Function.Injective f := by
  refine ⟨fun h ℓ k h₁ h₂ ↦ ?_, fun h ℓ k h₁ h₂ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h h₁ h₂
    exact ⟨f.toLinearMap, ⟨f.isIntertwining⟩, hf⟩
  · obtain ⟨f, hf₁, hf₂⟩ := h h₁ h₂
    exact ⟨f.intertwiningMap_of_isIntertwiningMap _ _ hf₁.isIntertwining, hf₂⟩

/-- Constructor for `IsEquivariantlyLogConcave` from unbundled `A`-linear maps satisfying pointwise
`H`-equivariance and injectivity. -/
theorem IsEquivariantlyLogConcave.of_linearMap
    {ρ : ∀ k : ℕ, Representation A H (V k)}
    (f : ∀ i : ℕ, 1 ≤ i → (V (i - 1) ⊗[A] V (i + 1)) →ₗ[A] (V i ⊗[A] V i))
    (hinter : ∀ (i : ℕ) (hi : 1 ≤ i) (g : H) (z : V (i - 1) ⊗[A] V (i + 1)),
      f i hi (((ρ (i - 1)).tprod (ρ (i + 1))) g z) = ((ρ i).tprod (ρ i)) g (f i hi z))
    (hinj : ∀ (i : ℕ) (hi : 1 ≤ i), Function.Injective (f i hi)) :
    IsEquivariantlyLogConcave ρ :=
  isEquivariantlyLogConcave_iff_isIntertwiningMap.mpr fun i hi ↦
    ⟨f i hi, ⟨hinter i hi⟩, hinj i hi⟩

/-- Constructor for `IsStronglyEquivariantlyLogConcave` from unbundled `A`-linear maps satisfying
pointwise `H`-equivariance and injectivity. -/
theorem IsStronglyEquivariantlyLogConcave.of_linearMap
    {ρ : ∀ k : ℕ, Representation A H (V k)}
    (f : ∀ ℓ k : ℕ, 1 ≤ ℓ → ℓ ≤ k → (V (ℓ - 1) ⊗[A] V (k + 1)) →ₗ[A] (V ℓ ⊗[A] V k))
    (hinter : ∀ (ℓ k : ℕ) (h₁ : 1 ≤ ℓ) (h₂ : ℓ ≤ k) (g : H) (z : V (ℓ - 1) ⊗[A] V (k + 1)),
      f ℓ k h₁ h₂ (((ρ (ℓ - 1)).tprod (ρ (k + 1))) g z) = ((ρ ℓ).tprod (ρ k)) g (f ℓ k h₁ h₂ z))
    (hinj : ∀ (ℓ k : ℕ) (h₁ : 1 ≤ ℓ) (h₂ : ℓ ≤ k), Function.Injective (f ℓ k h₁ h₂)) :
    IsStronglyEquivariantlyLogConcave ρ :=
  isStronglyEquivariantlyLogConcave_iff_isIntertwiningMap.mpr fun ℓ k h₁ h₂ ↦
    ⟨f ℓ k h₁ h₂, ⟨hinter ℓ k h₁ h₂⟩, hinj ℓ k h₁ h₂⟩

/-- Every strongly equivariantly log-concave graded representation is equivariantly log-concave
(specializing `ℓ = k = i`). -/
theorem IsStronglyEquivariantlyLogConcave.isEquivariantlyLogConcave
    {ρ : ∀ k : ℕ, Representation A H (V k)} (h : IsStronglyEquivariantlyLogConcave ρ) :
    IsEquivariantlyLogConcave ρ :=
  fun _ hi ↦ h hi le_rfl

private def indexCongr (ρ : ∀ k : ℕ, Representation A H (V k)) {m n : ℕ} (h : m = n) :
    (ρ m).Equiv (ρ n) :=
  h ▸ _root_.Representation.Equiv.refl (ρ m)

end Defs

/-! ### 2. Tensor Equivalences and Permanence Properties -/

section TensorEquiv

variable {A H : Type*} [CommSemiring A] [Monoid H]

/-- The tensor product of two equivalences of `H`-representations. -/
noncomputable def Equiv.tensor {W₁ W₂ U₁ U₂ : Type*}
    [AddCommMonoid W₁] [AddCommMonoid W₂] [AddCommMonoid U₁] [AddCommMonoid U₂]
    [Module A W₁] [Module A W₂] [Module A U₁] [Module A U₂]
    {ρ₁ : Representation A H W₁} {ρ₂ : Representation A H W₂}
    {σ₁ : Representation A H U₁} {σ₂ : Representation A H U₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) :
    (ρ₁.tprod ρ₂).Equiv (σ₁.tprod σ₂) :=
  .mk (_root_.TensorProduct.congr e₁.toLinearEquiv e₂.toLinearEquiv) fun g ↦ by
    ext x y
    simp [e₁.toIntertwiningMap.isIntertwining, e₂.toIntertwiningMap.isIntertwining]

@[simp, grind =]
theorem Equiv.tensor_apply {W₁ W₂ U₁ U₂ : Type*}
    [AddCommMonoid W₁] [AddCommMonoid W₂] [AddCommMonoid U₁] [AddCommMonoid U₂]
    [Module A W₁] [Module A W₂] [Module A U₁] [Module A U₂]
    {ρ₁ : Representation A H W₁} {ρ₂ : Representation A H W₂}
    {σ₁ : Representation A H U₁} {σ₂ : Representation A H U₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) (x : W₁) (y : W₂) :
    Equiv.tensor e₁ e₂ (x ⊗ₜ[A] y) = e₁ x ⊗ₜ[A] e₂ y := by
  rfl

@[simp]
theorem Equiv.tensor_symm {W₁ W₂ U₁ U₂ : Type*}
    [AddCommMonoid W₁] [AddCommMonoid W₂] [AddCommMonoid U₁] [AddCommMonoid U₂]
    [Module A W₁] [Module A W₂] [Module A U₁] [Module A U₂]
    {ρ₁ : Representation A H W₁} {ρ₂ : Representation A H W₂}
    {σ₁ : Representation A H U₁} {σ₂ : Representation A H U₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) :
    (Equiv.tensor e₁ e₂).symm = Equiv.tensor e₁.symm e₂.symm := by
  ext z
  induction z using _root_.TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => simp [map_add, hx, hy]

/-- Canonical fourfold tensor shuffle equivalence
`((M₁ ⊗ M₂) ⊗ (M₃ ⊗ M₄)) ≃ ((M₁ ⊗ M₃) ⊗ (M₂ ⊗ M₄))` of `H`-representations. -/
noncomputable def TensorProduct.tensorTensorTensorComm {M₁ M₂ M₃ M₄ : Type*}
    [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid M₄]
    [Module A M₁] [Module A M₂] [Module A M₃] [Module A M₄]
    (ρ₁ : Representation A H M₁) (ρ₂ : Representation A H M₂)
    (ρ₃ : Representation A H M₃) (ρ₄ : Representation A H M₄) :
    ((ρ₁.tprod ρ₂).tprod (ρ₃.tprod ρ₄)).Equiv ((ρ₁.tprod ρ₃).tprod (ρ₂.tprod ρ₄)) :=
  (_root_.Representation.TensorProduct.assoc ρ₁ ρ₂ (ρ₃.tprod ρ₄)).trans <|
    (Equiv.tensor (_root_.Representation.Equiv.refl ρ₁) <|
      ((_root_.Representation.TensorProduct.assoc ρ₂ ρ₃ ρ₄).symm.trans
        (Equiv.tensor (_root_.Representation.TensorProduct.comm ρ₂ ρ₃)
          (_root_.Representation.Equiv.refl ρ₄))).trans
          (_root_.Representation.TensorProduct.assoc ρ₃ ρ₂ ρ₄)).trans
      (_root_.Representation.TensorProduct.assoc ρ₁ ρ₃ (ρ₂.tprod ρ₄)).symm

@[simp, grind =]
theorem TensorProduct.tensorTensorTensorComm_apply {M₁ M₂ M₃ M₄ : Type*}
    [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid M₄]
    [Module A M₁] [Module A M₂] [Module A M₃] [Module A M₄]
    (ρ₁ : Representation A H M₁) (ρ₂ : Representation A H M₂)
    (ρ₃ : Representation A H M₃) (ρ₄ : Representation A H M₄)
    (m₁ : M₁) (m₂ : M₂) (m₃ : M₃) (m₄ : M₄) :
    TensorProduct.tensorTensorTensorComm ρ₁ ρ₂ ρ₃ ρ₄ ((m₁ ⊗ₜ[A] m₂) ⊗ₜ[A] (m₃ ⊗ₜ[A] m₄)) =
      (m₁ ⊗ₜ[A] m₃) ⊗ₜ[A] (m₂ ⊗ₜ[A] m₄) := by
  rfl

private lemma exists_injective_intertwiningMap_of_equiv {W₁ W₂ U₁ U₂ : Type*}
    [AddCommMonoid W₁] [AddCommMonoid W₂] [AddCommMonoid U₁] [AddCommMonoid U₂]
    [Module A W₁] [Module A W₂] [Module A U₁] [Module A U₂]
    {ρ₁ : Representation A H W₁} {ρ₂ : Representation A H W₂}
    {σ₁ : Representation A H U₁} {σ₂ : Representation A H U₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂)
    (h : ∃ f : IntertwiningMap ρ₁ ρ₂, Function.Injective f) :
    ∃ g : IntertwiningMap σ₁ σ₂, Function.Injective g := by
  obtain ⟨f, hf⟩ := h
  refine ⟨e₂.toIntertwiningMap.comp (f.comp e₁.symm.toIntertwiningMap), ?_⟩
  exact e₂.injective.comp (hf.comp e₁.symm.injective)

private lemma tprod_apply_eq_id_of_isTrivial {W₁ W₂ : Type*}
    [AddCommMonoid W₁] [AddCommMonoid W₂] [Module A W₁] [Module A W₂]
    (σ₁ : Representation A H W₁) (σ₂ : Representation A H W₂)
    [σ₁.IsTrivial] [σ₂.IsTrivial] (g : H) :
    (σ₁.tprod σ₂) g = LinearMap.id := by
  rw [tprod_apply, isTrivial_def σ₁ g, isTrivial_def σ₂ g, _root_.TensorProduct.map_id]

end TensorEquiv

section Permanence

variable {A H : Type*} {V : ℕ → Type*}
  [CommSemiring A] [Monoid H] [∀ k, AddCommMonoid (V k)] [∀ k, Module A (V k)]

/-- Successor-indexed characterization of `IsEquivariantlyLogConcave` avoiding truncated
subtraction. -/
theorem isEquivariantlyLogConcave_iff_succ {ρ : ∀ k : ℕ, Representation A H (V k)} :
    IsEquivariantlyLogConcave ρ ↔
      ∀ j : ℕ,
        ∃ f : IntertwiningMap ((ρ j).tprod (ρ (j + 2))) ((ρ (j + 1)).tprod (ρ (j + 1))),
          Function.Injective f := by
  refine ⟨fun h j ↦ h (Nat.succ_le_succ (Nat.zero_le j)), fun h i hi ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact h j

/-- Successor-indexed characterization of `IsStronglyEquivariantlyLogConcave` avoiding truncated
subtraction. -/
theorem isStronglyEquivariantlyLogConcave_iff_succ {ρ : ∀ k : ℕ, Representation A H (V k)} :
    IsStronglyEquivariantlyLogConcave ρ ↔
      ∀ a b : ℕ, a ≤ b →
        ∃ f : IntertwiningMap ((ρ a).tprod (ρ (b + 2))) ((ρ (a + 1)).tprod (ρ (b + 1))),
          Function.Injective f := by
  refine ⟨fun h a b hab ↦ h (Nat.succ_le_succ (Nat.zero_le a)) (Nat.succ_le_succ hab),
    fun h ℓ k h₁ h₂ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h₁
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (h₁.trans h₂)
  exact h a b (by omega)

/-- Transport of `IsEquivariantlyLogConcave` across levelwise equivalences of representations. -/
theorem IsEquivariantlyLogConcave.of_equiv {W : ℕ → Type*}
    [∀ k, AddCommMonoid (W k)] [∀ k, Module A (W k)]
    {ρ : ∀ k : ℕ, Representation A H (V k)} {σ : ∀ k : ℕ, Representation A H (W k)}
    (h : IsEquivariantlyLogConcave ρ) (e : ∀ k : ℕ, (ρ k).Equiv (σ k)) :
    IsEquivariantlyLogConcave σ :=
  fun i hi ↦ exists_injective_intertwiningMap_of_equiv
    (Equiv.tensor (e (i - 1)) (e (i + 1))) (Equiv.tensor (e i) (e i)) (h hi)

/-- Levelwise representation equivalences preserve `IsEquivariantlyLogConcave`. -/
theorem isEquivariantlyLogConcave_congr {W : ℕ → Type*}
    [∀ k, AddCommMonoid (W k)] [∀ k, Module A (W k)]
    {ρ : ∀ k : ℕ, Representation A H (V k)} {σ : ∀ k : ℕ, Representation A H (W k)}
    (e : ∀ k : ℕ, (ρ k).Equiv (σ k)) :
    IsEquivariantlyLogConcave ρ ↔ IsEquivariantlyLogConcave σ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv fun k ↦ (e k).symm⟩

/-- Transport of `IsStronglyEquivariantlyLogConcave` across levelwise equivalences of
representations. -/
theorem IsStronglyEquivariantlyLogConcave.of_equiv {W : ℕ → Type*}
    [∀ k, AddCommMonoid (W k)] [∀ k, Module A (W k)]
    {ρ : ∀ k : ℕ, Representation A H (V k)} {σ : ∀ k : ℕ, Representation A H (W k)}
    (h : IsStronglyEquivariantlyLogConcave ρ) (e : ∀ k : ℕ, (ρ k).Equiv (σ k)) :
    IsStronglyEquivariantlyLogConcave σ :=
  fun ℓ k h₁ h₂ ↦ exists_injective_intertwiningMap_of_equiv
    (Equiv.tensor (e (ℓ - 1)) (e (k + 1))) (Equiv.tensor (e ℓ) (e k)) (h h₁ h₂)

/-- Levelwise representation equivalences preserve `IsStronglyEquivariantlyLogConcave`. -/
theorem isStronglyEquivariantlyLogConcave_congr {W : ℕ → Type*}
    [∀ k, AddCommMonoid (W k)] [∀ k, Module A (W k)]
    {ρ : ∀ k : ℕ, Representation A H (V k)} {σ : ∀ k : ℕ, Representation A H (W k)}
    (e : ∀ k : ℕ, (ρ k).Equiv (σ k)) :
    IsStronglyEquivariantlyLogConcave ρ ↔ IsStronglyEquivariantlyLogConcave σ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv fun k ↦ (e k).symm⟩

/-- Restriction (pullback) along a monoid homomorphism `ψ : H' →* H` preserves
`IsEquivariantlyLogConcave`. -/
theorem IsEquivariantlyLogConcave.comp_monoidHom {H' : Type*} [Monoid H']
    {ρ : ∀ k : ℕ, Representation A H (V k)} (h : IsEquivariantlyLogConcave ρ) (ψ : H' →* H) :
    IsEquivariantlyLogConcave (fun k ↦ (ρ k).comp ψ) := by
  intro i hi
  obtain ⟨f, hf⟩ := h hi
  exact ⟨⟨f.toLinearMap, fun h' ↦ f.isIntertwining' (ψ h')⟩, hf⟩

/-- Restriction along a surjective monoid homomorphism `ψ : H' →* H` reflects and preserves
`IsEquivariantlyLogConcave`. -/
theorem isEquivariantlyLogConcave_comp_monoidHom_iff_of_surjective {H' : Type*} [Monoid H']
    {ρ : ∀ k : ℕ, Representation A H (V k)} {ψ : H' →* H} (hψ : Function.Surjective ψ) :
    IsEquivariantlyLogConcave (fun k ↦ (ρ k).comp ψ) ↔ IsEquivariantlyLogConcave ρ := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ h.comp_monoidHom ψ⟩
  obtain ⟨f, hf⟩ := h hi
  refine ⟨⟨f.toLinearMap, fun g ↦ ?_⟩, hf⟩
  obtain ⟨g', rfl⟩ := hψ g
  exact f.isIntertwining' g'

/-- Restriction (pullback) along a monoid homomorphism `ψ : H' →* H` preserves
`IsStronglyEquivariantlyLogConcave`. -/
theorem IsStronglyEquivariantlyLogConcave.comp_monoidHom {H' : Type*} [Monoid H']
    {ρ : ∀ k : ℕ, Representation A H (V k)} (h : IsStronglyEquivariantlyLogConcave ρ)
    (ψ : H' →* H) :
    IsStronglyEquivariantlyLogConcave (fun k ↦ (ρ k).comp ψ) := by
  intro ℓ k h₁ h₂
  obtain ⟨f, hf⟩ := h h₁ h₂
  exact ⟨⟨f.toLinearMap, fun h' ↦ f.isIntertwining' (ψ h')⟩, hf⟩

/-- Restriction along a surjective monoid homomorphism `ψ : H' →* H` reflects and preserves
`IsStronglyEquivariantlyLogConcave`. -/
theorem isStronglyEquivariantlyLogConcave_comp_monoidHom_iff_of_surjective {H' : Type*} [Monoid H']
    {ρ : ∀ k : ℕ, Representation A H (V k)} {ψ : H' →* H} (hψ : Function.Surjective ψ) :
    IsStronglyEquivariantlyLogConcave (fun k ↦ (ρ k).comp ψ) ↔
      IsStronglyEquivariantlyLogConcave ρ := by
  refine ⟨fun h ℓ k h₁ h₂ ↦ ?_, fun h ↦ h.comp_monoidHom ψ⟩
  obtain ⟨f, hf⟩ := h h₁ h₂
  refine ⟨⟨f.toLinearMap, fun g ↦ ?_⟩, hf⟩
  obtain ⟨g', rfl⟩ := hψ g
  exact f.isIntertwining' g'

/-- Left-shifting the grading by `d : ℕ` (`k ↦ ρ (k + d)`) preserves
`IsEquivariantlyLogConcave`. -/
theorem IsEquivariantlyLogConcave.shift {ρ : ∀ k : ℕ, Representation A H (V k)}
    (h : IsEquivariantlyLogConcave ρ) (d : ℕ) :
    IsEquivariantlyLogConcave (fun k ↦ ρ (k + d)) := by
  intro i hi
  have hi' : 1 ≤ i + d := by omega
  exact exists_injective_intertwiningMap_of_equiv
    (Equiv.tensor (indexCongr ρ (by omega : (i + d) - 1 = (i - 1) + d))
      (indexCongr ρ (by omega : (i + d) + 1 = (i + 1) + d)))
    (_root_.Representation.Equiv.refl _) (h hi')

/-- Left-shifting the grading by `d : ℕ` (`k ↦ ρ (k + d)`) preserves
`IsStronglyEquivariantlyLogConcave`. -/
theorem IsStronglyEquivariantlyLogConcave.shift {ρ : ∀ k : ℕ, Representation A H (V k)}
    (h : IsStronglyEquivariantlyLogConcave ρ) (d : ℕ) :
    IsStronglyEquivariantlyLogConcave (fun k ↦ ρ (k + d)) := by
  intro ℓ k h₁ h₂
  have h₁' : 1 ≤ ℓ + d := by omega
  have h₂' : ℓ + d ≤ k + d := by omega
  exact exists_injective_intertwiningMap_of_equiv
    (Equiv.tensor (indexCongr ρ (by omega : (ℓ + d) - 1 = (ℓ - 1) + d))
      (indexCongr ρ (by omega : (k + d) + 1 = (k + 1) + d)))
    (_root_.Representation.Equiv.refl _) (h h₁' h₂')

/-- Every constant graded representation `fun _ : ℕ ↦ σ` is strongly equivariantly log-concave. -/
theorem isStronglyEquivariantlyLogConcave_const {W : Type*} [AddCommMonoid W] [Module A W]
    (σ : Representation A H W) :
    IsStronglyEquivariantlyLogConcave (fun _ : ℕ ↦ σ) :=
  fun _ _ _ _ ↦ ⟨IntertwiningMap.id (σ.tprod σ), Function.injective_id⟩

/-- Every constant graded representation `fun _ : ℕ ↦ σ` is equivariantly log-concave. -/
theorem isEquivariantlyLogConcave_const {W : Type*} [AddCommMonoid W] [Module A W]
    (σ : Representation A H W) :
    IsEquivariantlyLogConcave (fun _ : ℕ ↦ σ) :=
  (isStronglyEquivariantlyLogConcave_const σ).isEquivariantlyLogConcave

/-- For every representation `σ`, the graded tensor-power representation `k ↦ σ.tensorPower k` is
strongly equivariantly log-concave via factor concatenation. -/
theorem isStronglyEquivariantlyLogConcave_tensorPower {W : Type*} [AddCommMonoid W] [Module A W]
    (σ : Representation A H W) :
    IsStronglyEquivariantlyLogConcave (fun k : ℕ ↦ σ.tensorPower k) := by
  intro ℓ k h₁ _
  let e : ((σ.tensorPower (ℓ - 1)).tprod (σ.tensorPower (k + 1))).Equiv
      ((σ.tensorPower ℓ).tprod (σ.tensorPower k)) :=
    ((σ.tensorPowerAddEquiv (ℓ - 1) (k + 1)).trans
      (indexCongr (fun m ↦ σ.tensorPower m) (by omega : (ℓ - 1) + (k + 1) = ℓ + k))).trans
      (σ.tensorPowerAddEquiv ℓ k).symm
  exact ⟨e.toIntertwiningMap, e.injective⟩

/-- For every representation `σ`, the graded tensor-power representation `k ↦ σ.tensorPower k` is
equivariantly log-concave. -/
theorem isEquivariantlyLogConcave_tensorPower {W : Type*} [AddCommMonoid W] [Module A W]
    (σ : Representation A H W) :
    IsEquivariantlyLogConcave (fun k : ℕ ↦ σ.tensorPower k) :=
  (isStronglyEquivariantlyLogConcave_tensorPower σ).isEquivariantlyLogConcave

/-- Tensoring on the right with a flat `H`-representation `τ` preserves
`IsEquivariantlyLogConcave`. -/
theorem IsEquivariantlyLogConcave.tprod_const {U : Type*} [AddCommMonoid U] [Module A U]
    [Module.Flat A U] {ρ : ∀ k : ℕ, Representation A H (V k)} (h : IsEquivariantlyLogConcave ρ)
    (τ : Representation A H U) :
    IsEquivariantlyLogConcave (fun k ↦ (ρ k).tprod τ) := by
  intro i hi
  obtain ⟨f, hf⟩ := h hi
  have hinj : Function.Injective (f.rTensor (τ.tprod τ)) :=
    Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf
  exact exists_injective_intertwiningMap_of_equiv
    (TensorProduct.tensorTensorTensorComm (ρ (i - 1)) τ (ρ (i + 1)) τ).symm
    (TensorProduct.tensorTensorTensorComm (ρ i) τ (ρ i) τ).symm
    ⟨f.rTensor (τ.tprod τ), hinj⟩

/-- Tensoring on the right with a flat `H`-representation `τ` preserves
`IsStronglyEquivariantlyLogConcave`. -/
theorem IsStronglyEquivariantlyLogConcave.tprod_const {U : Type*} [AddCommMonoid U] [Module A U]
    [Module.Flat A U] {ρ : ∀ k : ℕ, Representation A H (V k)}
    (h : IsStronglyEquivariantlyLogConcave ρ) (τ : Representation A H U) :
    IsStronglyEquivariantlyLogConcave (fun k ↦ (ρ k).tprod τ) := by
  intro ℓ k h₁ h₂
  obtain ⟨f, hf⟩ := h h₁ h₂
  have hinj : Function.Injective (f.rTensor (τ.tprod τ)) :=
    Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf
  exact exists_injective_intertwiningMap_of_equiv
    (TensorProduct.tensorTensorTensorComm (ρ (ℓ - 1)) τ (ρ (k + 1)) τ).symm
    (TensorProduct.tensorTensorTensorComm (ρ ℓ) τ (ρ k) τ).symm
    ⟨f.rTensor (τ.tprod τ), hinj⟩

/-- Tensoring on the left with a flat `H`-representation `τ` preserves
`IsEquivariantlyLogConcave`. -/
theorem IsEquivariantlyLogConcave.const_tprod {U : Type*} [AddCommMonoid U] [Module A U]
    [Module.Flat A U] {ρ : ∀ k : ℕ, Representation A H (V k)} (h : IsEquivariantlyLogConcave ρ)
    (τ : Representation A H U) :
    IsEquivariantlyLogConcave (fun k ↦ τ.tprod (ρ k)) :=
  (h.tprod_const τ).of_equiv fun k ↦ _root_.Representation.TensorProduct.comm (ρ k) τ

/-- Tensoring on the left with a flat `H`-representation `τ` preserves
`IsStronglyEquivariantlyLogConcave`. -/
theorem IsStronglyEquivariantlyLogConcave.const_tprod {U : Type*} [AddCommMonoid U] [Module A U]
    [Module.Flat A U] {ρ : ∀ k : ℕ, Representation A H (V k)}
    (h : IsStronglyEquivariantlyLogConcave ρ) (τ : Representation A H U) :
    IsStronglyEquivariantlyLogConcave (fun k ↦ τ.tprod (ρ k)) :=
  (h.tprod_const τ).of_equiv fun k ↦ _root_.Representation.TensorProduct.comm (ρ k) τ

/-- Degreewise internal tensor product of two equivariantly log-concave graded representations with
flat graded pieces is equivariantly log-concave. -/
theorem IsEquivariantlyLogConcave.tprod {W : ℕ → Type*}
    [∀ k, AddCommMonoid (W k)] [∀ k, Module A (W k)]
    [∀ k, Module.Flat A (V k)] [∀ k, Module.Flat A (W k)]
    {ρ : ∀ k : ℕ, Representation A H (V k)} {σ : ∀ k : ℕ, Representation A H (W k)}
    (hρ : IsEquivariantlyLogConcave ρ) (hσ : IsEquivariantlyLogConcave σ) :
    IsEquivariantlyLogConcave (fun k ↦ (ρ k).tprod (σ k)) := by
  intro i hi
  obtain ⟨f, hf⟩ := hρ hi
  obtain ⟨g, hg⟩ := hσ hi
  have hfg : Function.Injective (f.tensor g) := by
    rw [← IntertwiningMap.lTensor_comp_rTensor]
    exact (Module.Flat.lTensor_preserves_injective_linearMap g.toLinearMap hg).comp
      (Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf)
  exact exists_injective_intertwiningMap_of_equiv
    (TensorProduct.tensorTensorTensorComm (ρ (i - 1)) (σ (i - 1)) (ρ (i + 1)) (σ (i + 1))).symm
    (TensorProduct.tensorTensorTensorComm (ρ i) (σ i) (ρ i) (σ i)).symm
    ⟨f.tensor g, hfg⟩

/-- Degreewise internal tensor product of two strongly equivariantly log-concave graded
representations with flat graded pieces is strongly equivariantly log-concave. -/
theorem IsStronglyEquivariantlyLogConcave.tprod {W : ℕ → Type*}
    [∀ k, AddCommMonoid (W k)] [∀ k, Module A (W k)]
    [∀ k, Module.Flat A (V k)] [∀ k, Module.Flat A (W k)]
    {ρ : ∀ k : ℕ, Representation A H (V k)} {σ : ∀ k : ℕ, Representation A H (W k)}
    (hρ : IsStronglyEquivariantlyLogConcave ρ) (hσ : IsStronglyEquivariantlyLogConcave σ) :
    IsStronglyEquivariantlyLogConcave (fun k ↦ (ρ k).tprod (σ k)) := by
  intro ℓ k h₁ h₂
  obtain ⟨f, hf⟩ := hρ h₁ h₂
  obtain ⟨g, hg⟩ := hσ h₁ h₂
  have hfg : Function.Injective (f.tensor g) := by
    rw [← IntertwiningMap.lTensor_comp_rTensor]
    exact (Module.Flat.lTensor_preserves_injective_linearMap g.toLinearMap hg).comp
      (Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf)
  exact exists_injective_intertwiningMap_of_equiv
    (TensorProduct.tensorTensorTensorComm (ρ (ℓ - 1)) (σ (ℓ - 1)) (ρ (k + 1)) (σ (k + 1))).symm
    (TensorProduct.tensorTensorTensorComm (ρ ℓ) (σ ℓ) (ρ k) (σ k)).symm
    ⟨f.tensor g, hfg⟩

/-- Degreewise external tensor product over `H × H'` of two equivariantly log-concave graded
representations with flat graded pieces is equivariantly log-concave. -/
theorem IsEquivariantlyLogConcave.external_tprod {H' : Type*} [Monoid H'] {W : ℕ → Type*}
    [∀ k, AddCommMonoid (W k)] [∀ k, Module A (W k)]
    [∀ k, Module.Flat A (V k)] [∀ k, Module.Flat A (W k)]
    {ρ : ∀ k : ℕ, Representation A H (V k)} {σ : ∀ k : ℕ, Representation A H' (W k)}
    (hρ : IsEquivariantlyLogConcave ρ) (hσ : IsEquivariantlyLogConcave σ) :
    IsEquivariantlyLogConcave
      (fun k ↦ _root_.Representation.tprod
        ((ρ k).comp (MonoidHom.fst H H')) ((σ k).comp (MonoidHom.snd H H'))) :=
  (hρ.comp_monoidHom (MonoidHom.fst H H')).tprod (hσ.comp_monoidHom (MonoidHom.snd H H'))

/-- Degreewise external tensor product over `H × H'` of two strongly equivariantly log-concave
graded representations with flat graded pieces is strongly equivariantly log-concave. -/
theorem IsStronglyEquivariantlyLogConcave.external_tprod {H' : Type*} [Monoid H'] {W : ℕ → Type*}
    [∀ k, AddCommMonoid (W k)] [∀ k, Module A (W k)]
    [∀ k, Module.Flat A (V k)] [∀ k, Module.Flat A (W k)]
    {ρ : ∀ k : ℕ, Representation A H (V k)} {σ : ∀ k : ℕ, Representation A H' (W k)}
    (hρ : IsStronglyEquivariantlyLogConcave ρ) (hσ : IsStronglyEquivariantlyLogConcave σ) :
    IsStronglyEquivariantlyLogConcave
      (fun k ↦ _root_.Representation.tprod
        ((ρ k).comp (MonoidHom.fst H H')) ((σ k).comp (MonoidHom.snd H H'))) :=
  (hρ.comp_monoidHom (MonoidHom.fst H H')).tprod (hσ.comp_monoidHom (MonoidHom.snd H H'))

end Permanence

/-! ### 3. Faithful Non-Abelian `Equiv.Perm (Fin 3)` Graded Witness -/

section PermFinThreeWitness

/-- The graded tensor-power representation of the non-abelian symmetric group `Equiv.Perm (Fin 3)`
built from its natural permutation module `A[Fin 3]`. -/
noncomputable def permFinThreeTensorPower (A : Type*) [CommSemiring A] (k : ℕ) :
    Representation A (_root_.Equiv.Perm (Fin 3)) (⨂[A]^k (MonoidAlgebra A (Fin 3))) :=
  (ofMulAction A (_root_.Equiv.Perm (Fin 3)) (Fin 3)).tensorPower k

/-- Definitional equation for `PaperLib.Representation.permFinThreeTensorPower`. -/
theorem permFinThreeTensorPower_def (A : Type*) [CommSemiring A] (k : ℕ) :
    permFinThreeTensorPower A k =
      (ofMulAction A (_root_.Equiv.Perm (Fin 3)) (Fin 3)).tensorPower k := by
  rfl

/-- `permFinThreeTensorPower A` is strongly `Equiv.Perm (Fin 3)`-equivariantly log-concave over any
commutative semiring `A`. -/
theorem isStronglyEquivariantlyLogConcave_permFinThreeTensorPower (A : Type*) [CommSemiring A] :
    IsStronglyEquivariantlyLogConcave (permFinThreeTensorPower A) :=
  isStronglyEquivariantlyLogConcave_tensorPower
    (ofMulAction A (_root_.Equiv.Perm (Fin 3)) (Fin 3))

/-- The symmetric group `Equiv.Perm (Fin 3)` is non-abelian. -/
theorem exists_mul_ne_comm_perm_fin_three :
    ∃ σ τ : _root_.Equiv.Perm (Fin 3), σ * τ ≠ τ * σ := by
  refine ⟨_root_.Equiv.swap 0 1, _root_.Equiv.swap 1 2, fun h ↦ ?_⟩
  exact absurd (_root_.Equiv.Perm.ext_iff.mp h 0) (by decide)

/-- Over any non-trivial commutative semiring `A`, the degree-`1` piece of
`permFinThreeTensorPower A` is a faithful representation of `Equiv.Perm (Fin 3)`. -/
theorem injective_permFinThreeTensorPower_one (A : Type*) [CommSemiring A] [Nontrivial A] :
    Function.Injective (permFinThreeTensorPower A 1) := by
  intro σ τ hστ
  ext i
  let M := MonoidAlgebra A (Fin 3)
  have hact : ofMulAction A (_root_.Equiv.Perm (Fin 3)) (Fin 3) σ
      (MonoidAlgebra.single i (1 : A)) =
      ofMulAction A (_root_.Equiv.Perm (Fin 3)) (Fin 3) τ
        (MonoidAlgebra.single i (1 : A)) := by
    have h1 := congrArg
      (fun L ↦ TauCeti.TensorPower.oneEquiv A M
        (L ((TauCeti.TensorPower.oneEquiv A M).symm (MonoidAlgebra.single i (1 : A))))) hστ
    simpa [permFinThreeTensorPower_def] using h1
  rw [ofMulAction_single, ofMulAction_single] at hact
  have hcoeff := congrArg (fun x : M ↦ x.coeff (σ i)) hact
  by_contra hne
  have hne' : σ i ≠ τ i := fun h ↦ hne (congrArg Fin.val h)
  simp only [_root_.Equiv.Perm.smul_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne'] at hcoeff
  exact one_ne_zero hcoeff

end PermFinThreeWitness

/-! ### 4. Finite-Rank Log-Concavity and Trivial-Action Characterization -/

section Finrank

variable {A H : Type*} {V : ℕ → Type*}
  [CommSemiring A] [StrongRankCondition A] [Monoid H]
  [∀ k, AddCommMonoid (V k)] [∀ k, Module A (V k)]
  [∀ k, Module.Free A (V k)] [∀ k, Module.Finite A (V k)]

/-- Equivariant log-concavity implies numerical log-concavity of finite module ranks
`finrank A (V (i - 1)) * finrank A (V (i + 1)) ≤ finrank A (V i) ^ 2` for every `i ≥ 1`. -/
theorem IsEquivariantlyLogConcave.finrank_mul_finrank_le
    {ρ : ∀ k : ℕ, Representation A H (V k)} (h : IsEquivariantlyLogConcave ρ)
    ⦃i : ℕ⦄ (hi : 1 ≤ i) :
    Module.finrank A (V (i - 1)) * Module.finrank A (V (i + 1)) ≤ Module.finrank A (V i) ^ 2 := by
  obtain ⟨f, hf⟩ := h hi
  have hle := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hf
  simpa only [Module.finrank_tensorProduct, sq] using hle

/-- Strong equivariant log-concavity implies strong numerical log-concavity of finite module ranks
`finrank A (V (ℓ - 1)) * finrank A (V (k + 1)) ≤ finrank A (V ℓ) * finrank A (V k)` for all
`1 ≤ ℓ ≤ k`. -/
theorem IsStronglyEquivariantlyLogConcave.finrank_mul_finrank_le
    {ρ : ∀ k : ℕ, Representation A H (V k)} (h : IsStronglyEquivariantlyLogConcave ρ)
    ⦃ℓ k : ℕ⦄ (h₁ : 1 ≤ ℓ) (h₂ : ℓ ≤ k) :
    Module.finrank A (V (ℓ - 1)) * Module.finrank A (V (k + 1)) ≤
      Module.finrank A (V ℓ) * Module.finrank A (V k) := by
  obtain ⟨f, hf⟩ := h h₁ h₂
  have hle := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hf
  simpa only [Module.finrank_tensorProduct] using hle

/-- When `H` acts trivially on every graded piece, equivariant log-concavity is equivalent to the
numerical rank inequality `finrank A (V (i - 1)) * finrank A (V (i + 1)) ≤ finrank A (V i) ^ 2` for
all `i ≥ 1`. -/
theorem isEquivariantlyLogConcave_iff_finrank_mul_le_of_isTrivial
    {ρ : ∀ k : ℕ, Representation A H (V k)} [∀ k, (ρ k).IsTrivial] :
    IsEquivariantlyLogConcave ρ ↔
      ∀ ⦃i : ℕ⦄, 1 ≤ i →
        Module.finrank A (V (i - 1)) * Module.finrank A (V (i + 1)) ≤
          Module.finrank A (V i) ^ 2 := by
  refine ⟨fun h i hi ↦ h.finrank_mul_finrank_le hi, fun h i hi ↦ ?_⟩
  have hfin : Module.finrank A (V (i - 1) ⊗[A] V (i + 1)) ≤
      Module.finrank A (V i ⊗[A] V i) := by
    simpa only [Module.finrank_tensorProduct, sq] using h hi
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hfin
  refine ⟨⟨f, fun g ↦ ?_⟩, hf⟩
  rw [tprod_apply_eq_id_of_isTrivial, tprod_apply_eq_id_of_isTrivial,
    LinearMap.comp_id, LinearMap.id_comp]

/-- When `H` acts trivially on every graded piece, strong equivariant log-concavity is equivalent
to the strong numerical rank inequality
`finrank A (V (ℓ - 1)) * finrank A (V (k + 1)) ≤ finrank A (V ℓ) * finrank A (V k)` for all
`1 ≤ ℓ ≤ k`. -/
theorem isStronglyEquivariantlyLogConcave_iff_finrank_mul_le_of_isTrivial
    {ρ : ∀ k : ℕ, Representation A H (V k)} [∀ k, (ρ k).IsTrivial] :
    IsStronglyEquivariantlyLogConcave ρ ↔
      ∀ ⦃ℓ k : ℕ⦄, 1 ≤ ℓ → ℓ ≤ k →
        Module.finrank A (V (ℓ - 1)) * Module.finrank A (V (k + 1)) ≤
          Module.finrank A (V ℓ) * Module.finrank A (V k) := by
  refine ⟨fun h ℓ k h₁ h₂ ↦ h.finrank_mul_finrank_le h₁ h₂, fun h ℓ k h₁ h₂ ↦ ?_⟩
  have hfin : Module.finrank A (V (ℓ - 1) ⊗[A] V (k + 1)) ≤
      Module.finrank A (V ℓ ⊗[A] V k) := by
    simpa only [Module.finrank_tensorProduct] using h h₁ h₂
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hfin
  refine ⟨⟨f, fun g ↦ ?_⟩, hf⟩
  rw [tprod_apply_eq_id_of_isTrivial, tprod_apply_eq_id_of_isTrivial,
    LinearMap.comp_id, LinearMap.id_comp]

/-- Equivariant log-concavity implies that the graded finite-rank sequence
`k ↦ Module.finrank A (V k)` satisfies `IsLogConcaveSeq`. -/
theorem IsEquivariantlyLogConcave.isLogConcaveSeq_finrank
    {ρ : ∀ k : ℕ, Representation A H (V k)} (h : IsEquivariantlyLogConcave ρ) :
    IsLogConcaveSeq (fun k ↦ Module.finrank A (V k)) :=
  fun _ hi ↦ ⟨hi, h.finrank_mul_finrank_le hi⟩

/-- Equivariant log-concavity implies pointwise log-concavity `IsLogConcaveAt` of the graded
finite-rank sequence at every index `i ≥ 1`. -/
theorem IsEquivariantlyLogConcave.isLogConcaveAt_finrank
    {ρ : ∀ k : ℕ, Representation A H (V k)} (h : IsEquivariantlyLogConcave ρ)
    ⦃i : ℕ⦄ (hi : 1 ≤ i) :
    IsLogConcaveAt (fun k ↦ Module.finrank A (V k)) i :=
  h.isLogConcaveSeq_finrank i hi

/-- Every finite prefix `Fin m` of the graded finite-rank sequence of an equivariantly log-concave
representation is log-concave (`IsLogConcaveFin`). -/
theorem IsEquivariantlyLogConcave.isLogConcaveFin_finrank
    {ρ : ∀ k : ℕ, Representation A H (V k)} (h : IsEquivariantlyLogConcave ρ) (m : ℕ) :
    IsLogConcaveFin (fun i : Fin m ↦ Module.finrank A (V i.val)) :=
  h.isLogConcaveSeq_finrank.isLogConcaveFin m

/-- The integer-valued log-concavity discriminant `natLogConcaveDiscr` of the graded finite-rank
sequence of an equivariantly log-concave representation is nonnegative at every `n : ℕ`. -/
theorem IsEquivariantlyLogConcave.natLogConcaveDiscr_finrank_nonneg
    {ρ : ∀ k : ℕ, Representation A H (V k)} (h : IsEquivariantlyLogConcave ρ) (n : ℕ) :
    0 ≤ natLogConcaveDiscr (fun k ↦ Module.finrank A (V k)) n :=
  (isLogConcaveSeq_iff_natLogConcaveDiscr_nonneg _).mp h.isLogConcaveSeq_finrank n

/-- When `H` acts trivially on every graded piece, equivariant log-concavity is equivalent to
`IsLogConcaveSeq` for the graded finite-rank sequence `k ↦ Module.finrank A (V k)`. -/
theorem isEquivariantlyLogConcave_iff_isLogConcaveSeq_finrank_of_isTrivial
    {ρ : ∀ k : ℕ, Representation A H (V k)} [∀ k, (ρ k).IsTrivial] :
    IsEquivariantlyLogConcave ρ ↔ IsLogConcaveSeq (fun k ↦ Module.finrank A (V k)) := by
  rw [isEquivariantlyLogConcave_iff_finrank_mul_le_of_isTrivial]
  exact ⟨fun h _ hi ↦ ⟨hi, h hi⟩, fun h _ hi ↦ (h _ hi).2⟩

/-- Strong equivariant log-concavity implies that the graded finite-rank sequence has no internal
zeros: whenever `i ≤ j ≤ k` and both `V i` and `V k` have positive rank, `V j` also has positive
rank. -/
theorem IsStronglyEquivariantlyLogConcave.finrank_noInternalZeros
    {ρ : ∀ k : ℕ, Representation A H (V k)} (h : IsStronglyEquivariantlyLogConcave ρ)
    ⦃i j k : ℕ⦄ (hij : i ≤ j) (hjk : j ≤ k)
    (hi : 0 < Module.finrank A (V i)) (hk : 0 < Module.finrank A (V k)) :
    0 < Module.finrank A (V j) := by
  let d : ℕ → ℕ := fun m ↦ Module.finrank A (V m)
  change 0 < d j
  by_contra hnot
  have hj0 : d j = 0 := Nat.eq_zero_of_not_pos hnot
  have hij_lt : i < j :=
    lt_of_le_of_ne hij fun heq ↦ by subst heq; exact absurd hj0 (Nat.ne_of_gt hi)
  have hjk_lt : j < k :=
    lt_of_le_of_ne hjk fun heq ↦ by subst heq; exact absurd hj0 (Nat.ne_of_gt hk)
  have hex_left : ∀ m a, 0 < d a → d (a + m + 1) = 0 →
      ∃ u, u < a + m + 1 ∧ 0 < d u ∧ d (u + 1) = 0 := by
    intro m
    induction m with
    | zero => intro a ha h0; exact ⟨a, by omega, ha, h0⟩
    | succ m ih =>
      intro a ha h0
      by_cases h1 : d (a + 1) = 0
      · exact ⟨a, by omega, ha, h1⟩
      · have h0' : d ((a + 1) + m + 1) = 0 := by
          rwa [show (a + 1) + m + 1 = a + (m + 1) + 1 by omega]
        obtain ⟨u, hu1, hu2, hu3⟩ := ih (a + 1) (Nat.pos_of_ne_zero h1) h0'
        exact ⟨u, by omega, hu2, hu3⟩
  have hex_right : ∀ m b, d b = 0 → 0 < d (b + m + 1) →
      ∃ v, b < v ∧ 0 < d v ∧ d (v - 1) = 0 := by
    intro m
    induction m with
    | zero => intro b hb hpos; exact ⟨b + 1, by omega, hpos, by simpa using hb⟩
    | succ m ih =>
      intro b hb hpos
      by_cases h1 : d (b + m + 1) = 0
      · exact ⟨b + (m + 1) + 1, by omega, hpos, by
          rwa [show b + (m + 1) + 1 - 1 = b + m + 1 by omega]⟩
      · exact ih b hb (Nat.pos_of_ne_zero h1)
  have hj_eq : d (i + (j - i - 1) + 1) = 0 := by rwa [show i + (j - i - 1) + 1 = j by omega]
  obtain ⟨u, huj, hu_pos, hu1_zero⟩ := hex_left (j - i - 1) i hi hj_eq
  have hu_lt_j : u < j := by omega
  have hk_pos : 0 < d (j + (k - j - 1) + 1) := by rwa [show j + (k - j - 1) + 1 = k by omega]
  obtain ⟨v, hjv, hv_pos, hv1_zero⟩ := hex_right (k - j - 1) j hj0 hk_pos
  have hle : d ((u + 1) - 1) * d ((v - 1) + 1) ≤ d (u + 1) * d (v - 1) :=
    h.finrank_mul_finrank_le (ℓ := u + 1) (k := v - 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel, show v - 1 + 1 = v by omega, hu1_zero, hv1_zero, mul_zero] at hle
  exact absurd hle (Nat.not_le_of_gt (Nat.mul_pos hu_pos hv_pos))

/-- Strong equivariant log-concavity implies that the lower-triangular Toeplitz matrix of the
real-valued graded finite-rank sequence `k ↦ (Module.finrank A (V k) : ℝ)` is totally nonnegative
of order `2`. -/
theorem
  IsStronglyEquivariantlyLogConcave.isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_finrank
    {ρ : ∀ k : ℕ, Representation A H (V k)} (h : IsStronglyEquivariantlyLogConcave ρ) :
    (Matrix.lowerTriangularToeplitz
      (fun k ↦ (Module.finrank A (V k) : ℝ))).IsTotallyNonnegOfOrder 2 := by
  refine (Matrix.isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_iff
    (fun _ ↦ Nat.cast_nonneg _) (fun _ _ _ hij hjk hi hk ↦ ?_)).mpr ?_
  · exact Nat.cast_pos.mpr (h.finrank_noInternalZeros hij hjk
      (Nat.cast_pos.mp hi) (Nat.cast_pos.mp hk))
  · exact (isLogConcaveSeq_natCast_iff (R := ℝ) _).mpr
      h.isEquivariantlyLogConcave.isLogConcaveSeq_finrank

/-- When `H` acts trivially on every graded piece, strong equivariant log-concavity is equivalent
to the graded finite-rank sequence being log-concave (`IsLogConcaveSeq`) with no internal zeros. -/
theorem isStronglyEquivariantlyLogConcave_iff_isLogConcaveSeq_and_noInternalZeros_of_isTrivial
    {ρ : ∀ k : ℕ, Representation A H (V k)} [∀ k, (ρ k).IsTrivial] :
    IsStronglyEquivariantlyLogConcave ρ ↔
      IsLogConcaveSeq (fun k ↦ Module.finrank A (V k)) ∧
        ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k →
          0 < Module.finrank A (V i) → 0 < Module.finrank A (V k) →
          0 < Module.finrank A (V j) := by
  refine ⟨fun h ↦ ⟨h.isEquivariantlyLogConcave.isLogConcaveSeq_finrank,
      h.finrank_noInternalZeros⟩, fun ⟨hlc, hnoz⟩ ↦ ?_⟩
  rw [isStronglyEquivariantlyLogConcave_iff_finrank_mul_le_of_isTrivial]
  intro ℓ k h₁ h₂
  have hlcR : IsLogConcaveSeq (fun m ↦ (Module.finrank A (V m) : ℝ)) :=
    (isLogConcaveSeq_natCast_iff (R := ℝ) _).mpr hlc
  have hnozR : ∀ ⦃i j m : ℕ⦄, i ≤ j → j ≤ m →
      0 < (Module.finrank A (V i) : ℝ) → 0 < (Module.finrank A (V m) : ℝ) →
      0 < (Module.finrank A (V j) : ℝ) := fun _ _ _ hij hjm hi hm ↦
    Nat.cast_pos.mpr (hnoz hij hjm (Nat.cast_pos.mp hi) (Nat.cast_pos.mp hm))
  have hR := Matrix.isLogConcaveSeq_mul_add_add_le
    (fun _ ↦ Nat.cast_nonneg _) hnozR hlcR (ℓ - 1) 1 (k - ℓ + 1)
  have h1 : ℓ - 1 + 1 = ℓ := by omega
  have h2 : ℓ - 1 + (k - ℓ + 1) = k := by omega
  have h3 : ℓ + (k - ℓ + 1) = k + 1 := by omega
  rw [h1, h2, h3] at hR
  exact_mod_cast hR

/-- When `H` acts trivially on every graded piece, strong equivariant log-concavity is equivalent
to order-`2` total nonnegativity of the lower-triangular Toeplitz matrix of the real-valued graded
finite-rank sequence. -/
theorem isStronglyEquivariantlyLogConcave_iff_isTotallyNonnegOfOrder_two_lowerToeplitz_of_isTrivial
    {ρ : ∀ k : ℕ, Representation A H (V k)} [∀ k, (ρ k).IsTrivial] :
    IsStronglyEquivariantlyLogConcave ρ ↔
      (Matrix.lowerTriangularToeplitz
        (fun k ↦ (Module.finrank A (V k) : ℝ))).IsTotallyNonnegOfOrder 2 := by
  refine ⟨fun h ↦ h.isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_finrank, fun hT ↦ ?_⟩
  rw [isStronglyEquivariantlyLogConcave_iff_finrank_mul_le_of_isTrivial]
  intro ℓ k h₁ h₂
  have hminor := hT.pairMinor_nonneg (i₁ := k) (i₂ := k + 1) (j₁ := 0) (j₂ := k - ℓ + 1)
    le_rfl (Nat.lt_succ_self k) (Nat.succ_pos (k - ℓ))
  rw [Matrix.lowerTriangularToeplitz_apply_of_le _ (show k - ℓ + 1 ≤ k by omega),
    Matrix.lowerTriangularToeplitz_apply_of_le _ (Nat.zero_le (k + 1)),
    Matrix.lowerTriangularToeplitz_apply_of_le _ (Nat.zero_le k),
    Matrix.lowerTriangularToeplitz_apply_of_le _ (show k - ℓ + 1 ≤ k + 1 by omega)] at hminor
  have hsub1 : k - (k - ℓ + 1) = ℓ - 1 := by omega
  have hsub2 : k + 1 - 0 = k + 1 := by omega
  have hsub3 : k - 0 = k := by omega
  have hsub4 : k + 1 - (k - ℓ + 1) = ℓ := by omega
  rw [hsub1, hsub2, hsub3, hsub4, mul_comm (Module.finrank A (V k) : ℝ)] at hminor
  exact_mod_cast hminor

end Finrank

/-! ### 5. Explicit Separation Counterexamples -/

section Counterexamples

/-- Graded `B`-linear trivial `H`-representation supported in degrees `0` and `3` (`V_0 = B`,
`V_1 = 0`, `V_2 = 0`, `V_3 = B`, and `V_k = 0` for `k ≥ 4`), separating equivariant log-concavity
from strong equivariant log-concavity. -/
def gapGradedRep (B H : Type*) [CommSemiring B] [Monoid H] (k : ℕ) :
    Representation B H (Fin (if k = 0 ∨ k = 3 then 1 else 0) → B) :=
  _root_.Representation.trivial B H _

/-- Definitional equation for `PaperLib.Representation.gapGradedRep`. -/
theorem gapGradedRep_def (B H : Type*) [CommSemiring B] [Monoid H] (k : ℕ) :
    gapGradedRep B H k =
      _root_.Representation.trivial B H (Fin (if k = 0 ∨ k = 3 then 1 else 0) → B) := by
  rfl

private lemma finOneTensorEval_one_ne_zero {B : Type*} [CommSemiring B] [Nontrivial B]
    {m n : ℕ} (hm : m = 1) (hn : n = 1) :
    ((fun _ : Fin m ↦ (1 : B)) ⊗ₜ[B] (fun _ : Fin n ↦ (1 : B))) ≠ 0 := by
  subst hm hn
  let π : (Fin 1 → B) →ₗ[B] B := LinearMap.proj 0
  let μ : ((Fin 1 → B) ⊗[B] (Fin 1 → B)) →ₗ[B] B :=
    (_root_.TensorProduct.lid B B).toLinearMap ∘ₗ _root_.TensorProduct.map π π
  intro hzero
  have h1 : μ ((fun _ : Fin 1 ↦ (1 : B)) ⊗ₜ[B] (fun _ : Fin 1 ↦ (1 : B))) = μ 0 :=
    congrArg μ hzero
  simp [μ, π] at h1

private lemma tensorProduct_subsingleton_left {B M N : Type*} [CommSemiring B]
    [AddCommMonoid M] [AddCommMonoid N] [Module B M] [Module B N] [Subsingleton M] :
    Subsingleton (M ⊗[B] N) :=
  ⟨fun x y ↦ by
    have hzero : ∀ z : M ⊗[B] N, z = 0 := fun z ↦ by
      induction z using _root_.TensorProduct.inductionOn with
      | tmul m n => rw [Subsingleton.elim m 0, _root_.TensorProduct.zero_tmul]
      | add u v hu hv => rw [hu, hv, add_zero]
    rw [hzero x, hzero y]⟩

private lemma tensorProduct_subsingleton_right {B M N : Type*} [CommSemiring B]
    [AddCommMonoid M] [AddCommMonoid N] [Module B M] [Module B N] [Subsingleton N] :
    Subsingleton (M ⊗[B] N) :=
  ⟨fun x y ↦ by
    have hzero : ∀ z : M ⊗[B] N, z = 0 := fun z ↦ by
      induction z using _root_.TensorProduct.inductionOn with
      | tmul m n => rw [Subsingleton.elim n 0, _root_.TensorProduct.tmul_zero]
      | add u v hu hv => rw [hu, hv, add_zero]
    rw [hzero x, hzero y]⟩

/-- `gapGradedRep B H` is `H`-equivariantly log-concave because every consecutive product
`V_{i-1} ⊗ V_{i+1}` (`i ≥ 1`) has at least one zero tensor factor. -/
theorem isEquivariantlyLogConcave_gapGradedRep (B H : Type*) [CommSemiring B] [Monoid H] :
    IsEquivariantlyLogConcave (gapGradedRep B H) := by
  intro i hi
  by_cases hleft : i - 1 = 0 ∨ i - 1 = 3
  · have hright : ¬ (i + 1 = 0 ∨ i + 1 = 3) := by omega
    have hsubN : Subsingleton (Fin (if i + 1 = 0 ∨ i + 1 = 3 then 1 else 0) → B) := by
      simp only [hright, ↓reduceIte]; infer_instance
    have hsub : Subsingleton
        ((Fin (if i - 1 = 0 ∨ i - 1 = 3 then 1 else 0) → B) ⊗[B]
          (Fin (if i + 1 = 0 ∨ i + 1 = 3 then 1 else 0) → B)) :=
      tensorProduct_subsingleton_right
    exact ⟨0, fun x y _ ↦ Subsingleton.elim x y⟩
  · have hsubM : Subsingleton (Fin (if i - 1 = 0 ∨ i - 1 = 3 then 1 else 0) → B) := by
      simp only [hleft, ↓reduceIte]; infer_instance
    have hsub : Subsingleton
        ((Fin (if i - 1 = 0 ∨ i - 1 = 3 then 1 else 0) → B) ⊗[B]
          (Fin (if i + 1 = 0 ∨ i + 1 = 3 then 1 else 0) → B)) :=
      tensorProduct_subsingleton_left
    exact ⟨0, fun x y _ ↦ Subsingleton.elim x y⟩

/-- Over any non-trivial commutative semiring `B`, `gapGradedRep B H` is not strongly
`H`-equivariantly log-concave because `V_0 ⊗ V_3 ≅ B` cannot inject into `V_1 ⊗ V_2 = 0` at
`(ℓ, k) = (1, 2)`. -/
theorem not_isStronglyEquivariantlyLogConcave_gapGradedRep (B H : Type*)
    [CommSemiring B] [Nontrivial B] [Monoid H] :
    ¬ IsStronglyEquivariantlyLogConcave (gapGradedRep B H) := by
  intro h
  obtain ⟨f, hf⟩ := h (ℓ := 1) (k := 2) le_rfl (by decide)
  have hsub1 : Subsingleton (Fin (if (1 : ℕ) = 0 ∨ (1 : ℕ) = 3 then 1 else 0) → B) := by
    change Subsingleton (Fin 0 → B); infer_instance
  have hsubCod : Subsingleton
      ((Fin (if (1 : ℕ) = 0 ∨ (1 : ℕ) = 3 then 1 else 0) → B) ⊗[B]
        (Fin (if (2 : ℕ) = 0 ∨ (2 : ℕ) = 3 then 1 else 0) → B)) :=
    tensorProduct_subsingleton_left
  let z : (Fin (if (1 - 1 : ℕ) = 0 ∨ (1 - 1 : ℕ) = 3 then 1 else 0) → B) ⊗[B]
      (Fin (if (2 + 1 : ℕ) = 0 ∨ (2 + 1 : ℕ) = 3 then 1 else 0) → B) :=
    (fun _ ↦ (1 : B)) ⊗ₜ[B] (fun _ ↦ (1 : B))
  have hz : z ≠ 0 := finOneTensorEval_one_ne_zero (by decide) (by decide)
  exact hz (hf (Subsingleton.elim (f z) (f 0)))

/-- The non-trivial rational sign character value `(-1) ^ a.val ∈ ℚ` on `ZMod 2`. -/
def zmodTwoSign (a : ZMod 2) : ℚ :=
  (-1 : ℚ) ^ a.val

@[simp, grind =]
theorem zmodTwoSign_zero : zmodTwoSign 0 = 1 := by rfl

@[simp, grind =]
theorem zmodTwoSign_one : zmodTwoSign 1 = -1 := by rfl

private lemma zmodTwoSign_add (a b : ZMod 2) :
    zmodTwoSign (a + b) = zmodTwoSign a * zmodTwoSign b := by
  match a, b with
  | 0, 0 => norm_num [zmodTwoSign]
  | 0, 1 => norm_num [zmodTwoSign]
  | 1, 0 => norm_num [zmodTwoSign]
  | 1, 1 =>
    rw [show (1 + 1 : ZMod 2) = 0 from rfl, zmodTwoSign_zero, zmodTwoSign_one]
    norm_num

/-- Underlying graded `ℚ`-vector space of `zmodTwoSignGradedRep`, of dimension `1` in degrees
`0, 1, 2` and `0` in degrees `≥ 3`. -/
abbrev ZModTwoSignSpace (k : ℕ) : Type :=
  Fin (if k ≤ 2 then 1 else 0) → ℚ

/-- Graded `ℚ`-linear representation of `Multiplicative (ZMod 2)` with `V_0 = ℚ_triv`,
`V_1 = ℚ_triv`, `V_2 = ℚ_sign`, and `V_k = 0` for `k ≥ 3`, whose dimensions `(1, 1, 1, 0, ...)`
are strongly numerically log-concave while `V_0 ⊗ V_2` admits no equivariant injection into
`V_1 ⊗ V_1`. -/
def zmodTwoSignGradedRep (k : ℕ) :
    Representation ℚ (Multiplicative (ZMod 2)) (ZModTwoSignSpace k) where
  toFun g := (if k = 2 then zmodTwoSign (Multiplicative.toAdd g) else 1) • LinearMap.id
  map_one' := by
    change (if k = 2 then zmodTwoSign 0 else 1) • LinearMap.id = LinearMap.id
    rw [zmodTwoSign_zero, ite_self, one_smul]
  map_mul' g h := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    by_cases hk : k = 2
    · simp only [hk, ↓reduceIte, toAdd_mul, zmodTwoSign_add, mul_apply_eq_comp,
        LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    · simp [hk, mul_apply_eq_comp]

@[simp, grind =]
theorem zmodTwoSignGradedRep_apply (k : ℕ) (g : Multiplicative (ZMod 2))
    (v : ZModTwoSignSpace k) :
    zmodTwoSignGradedRep k g v =
      (if k = 2 then zmodTwoSign (Multiplicative.toAdd g) else 1) • v := by
  rfl

/-- Graded dimensions of `ZModTwoSignSpace`: `1` in degrees `0, 1, 2` and `0` in degrees `≥ 3`. -/
theorem finrank_zmodTwoSignGradedRep (k : ℕ) :
    Module.finrank ℚ (ZModTwoSignSpace k) = if k ≤ 2 then 1 else 0 := by
  simp

/-- The graded dimensions of `ZModTwoSignSpace` satisfy strong numerical log-concavity for all
`1 ≤ ℓ ≤ k`. -/
theorem finrank_mul_le_zmodTwoSignGradedRep ⦃ℓ k : ℕ⦄ (h₁ : 1 ≤ ℓ) (h₂ : ℓ ≤ k) :
    Module.finrank ℚ (ZModTwoSignSpace (ℓ - 1)) *
        Module.finrank ℚ (ZModTwoSignSpace (k + 1)) ≤
      Module.finrank ℚ (ZModTwoSignSpace ℓ) *
        Module.finrank ℚ (ZModTwoSignSpace k) := by
  simp only [finrank_zmodTwoSignGradedRep]
  by_cases hk : k ≤ 1
  · have hℓ1 : ℓ = 1 := by omega
    have hk1 : k = 1 := by omega
    subst hℓ1 hk1
    decide
  · have hk3 : ¬ (k + 1 ≤ 2) := by omega
    simp [hk3]

/-- The graded dimension sequence of `ZModTwoSignSpace` satisfies `IsLogConcaveSeq`. -/
theorem isLogConcaveSeq_finrank_zmodTwoSignGradedRep :
    IsLogConcaveSeq (fun k ↦ Module.finrank ℚ (ZModTwoSignSpace k)) :=
  fun _ hi ↦ ⟨hi, by simpa only [sq] using finrank_mul_le_zmodTwoSignGradedRep hi le_rfl⟩

/-- The lower-triangular Toeplitz matrix of the real-valued graded dimension sequence of
`ZModTwoSignSpace` is totally nonnegative of order `2`, even though `zmodTwoSignGradedRep` is not
equivariantly log-concave. -/
theorem isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_zmodTwoSignGradedRep :
    (Matrix.lowerTriangularToeplitz
      (fun k ↦ (Module.finrank ℚ (ZModTwoSignSpace k) : ℝ))).IsTotallyNonnegOfOrder 2 := by
  refine (Matrix.isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_iff
    (fun _ ↦ Nat.cast_nonneg _) (fun _ j k _ hjk _ hk ↦ ?_)).mpr ?_
  · simp only [finrank_zmodTwoSignGradedRep] at hk ⊢
    have hk2 : k ≤ 2 := by
      by_contra h
      simp [h] at hk
    have hj2 : j ≤ 2 := le_trans hjk hk2
    simp [hj2]
  · exact (isLogConcaveSeq_natCast_iff (R := ℝ) _).mpr
      isLogConcaveSeq_finrank_zmodTwoSignGradedRep

/-- `zmodTwoSignGradedRep` is not `Multiplicative (ZMod 2)`-equivariantly log-concave despite
having strongly log-concave graded dimensions. -/
theorem not_isEquivariantlyLogConcave_zmodTwoSignGradedRep :
    ¬ IsEquivariantlyLogConcave zmodTwoSignGradedRep := by
  intro h
  obtain ⟨f, hf⟩ := h (i := 1) le_rfl
  let γ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let z : (Fin (if (1 - 1 : ℕ) ≤ 2 then 1 else 0) → ℚ) ⊗[ℚ]
      (Fin (if (1 + 1 : ℕ) ≤ 2 then 1 else 0) → ℚ) :=
    (fun _ ↦ (1 : ℚ)) ⊗ₜ[ℚ] (fun _ ↦ (1 : ℚ))
  have hdom : ((zmodTwoSignGradedRep (1 - 1)).tprod (zmodTwoSignGradedRep (1 + 1))) γ z = -z := by
    change (zmodTwoSignGradedRep 0 γ fun _ ↦ (1 : ℚ)) ⊗ₜ[ℚ]
      (zmodTwoSignGradedRep 2 γ fun _ ↦ (1 : ℚ)) = -z
    rw [zmodTwoSignGradedRep_apply, zmodTwoSignGradedRep_apply]
    have hγ : zmodTwoSign (Multiplicative.toAdd γ) = -1 := rfl
    have h02 : ¬ ((0 : ℕ) = 2) := by decide
    simp only [h02, ↓reduceIte, hγ, one_smul, neg_one_smul, _root_.TensorProduct.tmul_neg]
    rfl
  have hcod : ((zmodTwoSignGradedRep 1).tprod (zmodTwoSignGradedRep 1)) γ (f z) = f z := by
    have h12 : ¬ ((1 : ℕ) = 2) := by decide
    have hid : zmodTwoSignGradedRep 1 γ = LinearMap.id :=
      LinearMap.ext fun v ↦ by
        rw [zmodTwoSignGradedRep_apply 1 γ v]
        simp [h12]
    change _root_.TensorProduct.map (zmodTwoSignGradedRep 1 γ) (zmodTwoSignGradedRep 1 γ) (f z) =
      f z
    rw [hid, _root_.TensorProduct.map_id, LinearMap.id_apply]
  have hinter := IntertwiningMap.isIntertwining _ _ f γ z
  rw [hdom, map_neg, hcod] at hinter
  have htwo : (2 : ℚ) • f z = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hinter.symm
  have hfz : f z = 0 := (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hz : z ≠ 0 := finOneTensorEval_one_ne_zero (by decide) (by decide)
  exact hz (hf (hfz.trans (map_zero f).symm))

/-- `zmodTwoSignGradedRep` is not strongly `Multiplicative (ZMod 2)`-equivariantly log-concave. -/
theorem not_isStronglyEquivariantlyLogConcave_zmodTwoSignGradedRep :
    ¬ IsStronglyEquivariantlyLogConcave zmodTwoSignGradedRep :=
  fun h ↦ not_isEquivariantlyLogConcave_zmodTwoSignGradedRep h.isEquivariantlyLogConcave

end Counterexamples

end PaperLib.Representation

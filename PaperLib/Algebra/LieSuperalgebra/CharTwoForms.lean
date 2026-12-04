module

public import PaperLib.Algebra.LieSuperalgebra.CharTwo
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Characteristic-Two Superalgebra Forms, NIS Equivalences, and Left-Alternating Algebras

Theory of bilinear forms on Lie superalgebras in characteristic `2` and their correspondence
with invertible even derivations and left-alternating (hence left-symmetric) star products:

1. **Characteristic-two bilinear forms**: parity-homogeneous forms
   `LinearMap.BilinForm.IsHomogeneous`, `0̄`-antisymmetric (`IsZeroAntisymmetric`),
   `1̄`-antisymmetric (`IsOneAntisymmetric`), representing operators `opOfBilin` and
   `opOfBilinEquiv`, invariant forms (`LieSuperalgebra.IsInvariantForm`), non-degenerate invariant
   `0̄`-antisymmetric forms (`LieSuperalgebra.IsNIS`), and `Δ`-invariant endomorphisms
   (`LieSuperalgebra.IsDeltaInvariant`).
2. **Closed `1̄`-antisymmetric forms and NIS bridge**: closed `2`-cocycle forms
   `LieSuperalgebraTwo.IsClosedForm` and the equivalence
   `isOneAntisymmetric_and_isClosedForm_iff_isDeltaInvariant` linking them to even `B`-invariant
   derivations.
3. **Left-alternating algebras and star products**: `LinearMap.IsLeftAlternating`, polarization to
   `LinearMap.IsLeftSymmetric` in characteristic `2`, the star product `derivStarMul Δ` from an
   invertible derivation (and `2`-step nilpotent / finite-dimensional criteria), the dual star
   product `sympStarMul ℒ ω` from a closed `1̄`-antisymmetric perfect pairing, and reconstruction
   `LieSuperalgebraTwo.ofDerivStarMul`.
4. **Sharpness witnesses**: `LieSuperalgebraTwo.forms_sharpness_witnesses` separating
   `IsZeroAntisymmetric`, `IsOneAntisymmetric`, and `IsDeltaInvariant` from plain self-adjointness.

## Main declarations

- `LinearMap.BilinForm.IsHomogeneous`, `LinearMap.BilinForm.IsZeroAntisymmetric`,
  `LinearMap.BilinForm.IsOneAntisymmetric`,
  `LinearMap.BilinForm.isHomogeneous_compLeft_of_isHomogeneous`,
  `LinearMap.BilinForm.opOfBilin`, `LinearMap.BilinForm.apply_opOfBilin_left`,
  `LinearMap.BilinForm.eq_opOfBilin_of_forall_apply`,
  `LinearMap.BilinForm.opOfBilinEquiv`, `LinearMap.BilinForm.opOfBilinEquiv_toLinearMap`,
  `LinearMap.BilinForm.apply_opOfBilinEquiv_left`, `LinearMap.BilinForm.isPerfPair_compLeft`.
- `LieSuperalgebra.IsInvariantForm`, `LieSuperalgebra.IsNIS`, `LieSuperalgebra.IsDeltaInvariant`,
  `LieSuperalgebra.isDeltaInvariant_iff_of_isHomogeneous_one`.
- `LieSuperalgebraTwo.IsClosedForm`,
  `LieSuperalgebraTwo.isOneAntisymmetric_and_isClosedForm_of_isDeltaInvariant`,
  `LieSuperalgebraTwo.isOneAntisymmetric_and_isClosedForm_iff_isDeltaInvariant`,
  `LieSuperalgebraTwo.exists_isOneAntisymmetric_isClosedForm_iff_isDeltaInvariant`.
- `LinearMap.IsLeftAlternating`, `LinearMap.IsLeftAlternating.isLeftSymmetric`,
  `LieAlgebra.derivStarMul`, `LieAlgebra.commBracket_derivStarMul_apply`,
  `LieAlgebra.isLeftSymmetric_derivStarMul`, `LieAlgebra.mulAssociator_derivStarMul_self`,
  `LieAlgebra.isLeftAlternating_derivStarMul_of_twoStepNilpotent`,
  `LieAlgebra.isLeftAlternating_derivStarMul_of_finiteDimensional`.
- `LieSuperalgebraTwo.lie_derivStarMul_self_eq_iff`, `LieSuperalgebraTwo.ofDerivStarMul`,
  `LieSuperalgebraTwo.ofDerivStarMul_bracket`, `LieSuperalgebraTwo.coe_ofDerivStarMul_squaring`,
  `LieSuperalgebraTwo.sympStarMul`, `LieSuperalgebraTwo.apply_sympStarMul_left`,
  `LieSuperalgebraTwo.sympStarMul_add_swap`, `LieSuperalgebraTwo.sympStarMul_self_eq_squaring`,
  `LieSuperalgebraTwo.sympStarMul_eq_inv_bracket_apply`,
  `LieSuperalgebraTwo.isLeftSymmetric_sympStarMul`,
  `LieSuperalgebraTwo.mulAssociator_sympStarMul_self_of_mem_one`,
  `LieSuperalgebraTwo.forms_sharpness_witnesses`.
-/

@[expose] public section

open Superalgebra

private lemma sub_eq_add_charTwo (R : Type*) {M : Type*} [Semiring R] [CharP R 2]
    [AddCommGroup M] [Module R M] (x y : M) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right (TauCeti.add_self_eq_zero_of_charTwo R y)]

private lemma zmod2_ne_add_one (i : ZMod 2) : i ≠ i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

/-! ### 1. Characteristic-two bilinear forms and `Δ`-invariance -/

namespace LinearMap.BilinForm

section FormsCharTwo

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M)

/-- A bilinear form `B` has parity `γ : ZMod 2` on `(M, ℳ)` if `B x y = 0` whenever
`x ∈ ℳ i`, `y ∈ ℳ j`, and `i + j ≠ γ`. -/
def IsHomogeneous (γ : ZMod 2) (B : LinearMap.BilinForm R M) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → i + j ≠ γ → B x y = 0

@[simp, grind =] theorem isHomogeneous_iff {γ : ZMod 2} {B : LinearMap.BilinForm R M} :
    IsHomogeneous ℳ γ B ↔
      ∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j → i + j ≠ γ → B x y = 0 :=
  ⟨fun h _ _ _ _ hx hy hne ↦ h hx hy hne, fun h _ _ _ _ hx hy hne ↦ h _ _ _ _ hx hy hne⟩

/-- A `0̄`-antisymmetric (`ev`-antisymmetric) bilinear form in characteristic `2`: symmetric on `M`
and vanishing on the diagonal of `ℳ 1`. -/
def IsZeroAntisymmetric (B : LinearMap.BilinForm R M) : Prop :=
  B.IsSymm ∧ ∀ x ∈ ℳ 1, B x x = 0

@[simp, grind =] theorem isZeroAntisymmetric_iff {B : LinearMap.BilinForm R M} :
    IsZeroAntisymmetric ℳ B ↔ B.IsSymm ∧ ∀ x ∈ ℳ 1, B x x = 0 := Iff.rfl

/-- A `1̄`-antisymmetric (`od`-antisymmetric) bilinear form in characteristic `2`: symmetric on `M`
and vanishing on the diagonal of `ℳ 0`. -/
def IsOneAntisymmetric (ω : LinearMap.BilinForm R M) : Prop :=
  ω.IsSymm ∧ ∀ x ∈ ℳ 0, ω x x = 0

@[simp, grind =] theorem isOneAntisymmetric_iff {ω : LinearMap.BilinForm R M} :
    IsOneAntisymmetric ℳ ω ↔ ω.IsSymm ∧ ∀ x ∈ ℳ 0, ω x x = 0 := Iff.rfl

/-- Every symmetric odd (`γ = 1`) bilinear form is `1̄`-antisymmetric. -/
theorem isOneAntisymmetric_of_isHomogeneous_one {ω : LinearMap.BilinForm R M}
    (hodd : IsHomogeneous ℳ 1 ω) (hsymm : ω.IsSymm) : IsOneAntisymmetric ℳ ω :=
  ⟨hsymm, fun x hx ↦ hodd hx hx (by decide)⟩

/-- Every symmetric odd (`γ = 1`) bilinear form is `0̄`-antisymmetric. -/
theorem isZeroAntisymmetric_of_isHomogeneous_one {B : LinearMap.BilinForm R M}
    (hodd : IsHomogeneous ℳ 1 B) (hsymm : B.IsSymm) : IsZeroAntisymmetric ℳ B :=
  ⟨hsymm, fun x hx ↦ hodd hx hx (by decide)⟩

/-- Homogeneous `γ = 0` forms evaluate via diagonal components `ℳ 0 × ℳ 0 + ℳ 1 × ℳ 1`. -/
theorem IsHomogeneous.apply_eq_add_of_zero [DirectSum.Decomposition ℳ] {B : LinearMap.BilinForm R M}
    (h0 : IsHomogeneous ℳ 0 B) (x y : M) :
    B x y = B (Superalgebra.proj ℳ 0 x) (Superalgebra.proj ℳ 0 y) +
      B (Superalgebra.proj ℳ 1 x) (Superalgebra.proj ℳ 1 y) := by
  conv_lhs => rw [← proj_zero_add_proj_one ℳ x, ← proj_zero_add_proj_one ℳ y]
  simp only [map_add, LinearMap.add_apply]
  rw [h0 (proj_mem ℳ 0 x) (proj_mem ℳ 1 y) (by decide),
    h0 (proj_mem ℳ 1 x) (proj_mem ℳ 0 y) (by decide), add_zero, zero_add]

/-- Homogeneous `γ = 1` forms evaluate via off-diagonal components `ℳ 0 × ℳ 1 + ℳ 1 × ℳ 0`. -/
theorem IsHomogeneous.apply_eq_add_of_one [DirectSum.Decomposition ℳ] {B : LinearMap.BilinForm R M}
    (h1 : IsHomogeneous ℳ 1 B) (x y : M) :
    B x y = B (Superalgebra.proj ℳ 0 x) (Superalgebra.proj ℳ 1 y) +
      B (Superalgebra.proj ℳ 1 x) (Superalgebra.proj ℳ 0 y) := by
  conv_lhs => rw [← proj_zero_add_proj_one ℳ x, ← proj_zero_add_proj_one ℳ y]
  simp only [map_add, LinearMap.add_apply]
  rw [h1 (proj_mem ℳ 0 x) (proj_mem ℳ 0 y) (by decide),
    h1 (proj_mem ℳ 1 x) (proj_mem ℳ 1 y) (by decide), zero_add, add_zero, add_comm]

/-- `B.compLeft Δ` inherits parity `γ` whenever `B` has parity `γ` and `Δ` is even. -/
theorem isHomogeneous_compLeft_of_isHomogeneous {γ : ZMod 2} {B : LinearMap.BilinForm R M}
    {Δ : M →ₗ[R] M} (hB : IsHomogeneous ℳ γ B)
    (heven : TauCeti.LinearMap.IsHomogeneous Δ ℳ ℳ 0) :
    IsHomogeneous ℳ γ (B.compLeft Δ) := fun _ _ _ _ hx hy hne ↦
  hB (by simpa only [add_zero] using heven.map_mem hx) hy hne

/-- Operator `Δ = B.toPerfPair.symm ∘ₗ ω` representing `ω(x, y) = B(Δ x, y)` for a perfect pairing
`B`. -/
noncomputable def opOfBilin (B ω : LinearMap.BilinForm R M) [B.IsPerfPair] : M →ₗ[R] M :=
  B.toPerfPair.symm.toLinearMap.comp ω

@[simp, grind =] theorem apply_opOfBilin_left (B ω : LinearMap.BilinForm R M) [B.IsPerfPair]
    (x y : M) : B (opOfBilin B ω x) y = ω x y :=
  DFunLike.congr_fun (B.toPerfPair.apply_symm_apply (ω x)) y

/-- Uniqueness of the representing operator: any `Δ` with `B (Δ x) y = ω x y` equals
`opOfBilin B ω`. -/
theorem eq_opOfBilin_of_forall_apply {B ω : LinearMap.BilinForm R M} [B.IsPerfPair]
    {Δ : M →ₗ[R] M} (h : ∀ x y : M, B (Δ x) y = ω x y) : Δ = opOfBilin B ω := by
  ext x
  apply B.toPerfPair.injective
  ext y
  change B (Δ x) y = B (opOfBilin B ω x) y
  rw [h x y, apply_opOfBilin_left]

/-- Invertible linear equivalence `Δ : M ≃ₗ[R] M` representing `ω(x, y) = B(Δ x, y)` when both
`B` and `ω` are perfect pairings. -/
noncomputable def opOfBilinEquiv (B ω : LinearMap.BilinForm R M) [B.IsPerfPair] [ω.IsPerfPair] :
    M ≃ₗ[R] M :=
  ω.toPerfPair.trans B.toPerfPair.symm

@[simp, grind =] theorem opOfBilinEquiv_toLinearMap (B ω : LinearMap.BilinForm R M) [B.IsPerfPair]
    [ω.IsPerfPair] : (opOfBilinEquiv B ω).toLinearMap = opOfBilin B ω := rfl

@[simp, grind =] theorem apply_opOfBilinEquiv_left (B ω : LinearMap.BilinForm R M) [B.IsPerfPair]
    [ω.IsPerfPair] (x y : M) : B (opOfBilinEquiv B ω x) y = ω x y :=
  apply_opOfBilin_left B ω x y

/-- Precomposing a perfect pairing `B` on the left by a linear automorphism `Δ` preserves
`IsPerfPair`. -/
theorem isPerfPair_compLeft (B : LinearMap.BilinForm R M) [B.IsPerfPair] (Δ : M ≃ₗ[R] M) :
    (B.compLeft (Δ : M →ₗ[R] M)).IsPerfPair := by
  have h : (B.compLeft (Δ : M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] R) =
      B.compl₁₂ Δ (LinearEquiv.refl R M) := by ext; rfl
  rw [h]
  infer_instance

end FormsCharTwo

end LinearMap.BilinForm

namespace LieSuperalgebra

section InvariantAndNIS

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- A bilinear form `B` on `(L, ℒ)` is `ad`-invariant if `B [x, y] z = B x [y, z]` for all
`x, y, z : L`. -/
def IsInvariantForm (B : LinearMap.BilinForm R L) : Prop :=
  ∀ x y z : L, B (bracket ℒ x y) z = B x (bracket ℒ y z)

@[simp, grind =] theorem isInvariantForm_iff {B : LinearMap.BilinForm R L} :
    IsInvariantForm ℒ B ↔ ∀ x y z : L, B (bracket ℒ x y) z = B x (bracket ℒ y z) := Iff.rfl

/-- A NIS (non-degenerate invariant `0̄`-antisymmetric) bilinear form `B` on `(L, ℒ)`. -/
def IsNIS (B : LinearMap.BilinForm R L) : Prop :=
  B.Nondegenerate ∧ LinearMap.BilinForm.IsZeroAntisymmetric ℒ B ∧ IsInvariantForm ℒ B

@[simp, grind =] theorem isNIS_iff {B : LinearMap.BilinForm R L} :
    IsNIS ℒ B ↔
      B.Nondegenerate ∧ LinearMap.BilinForm.IsZeroAntisymmetric ℒ B ∧ IsInvariantForm ℒ B :=
  Iff.rfl

end InvariantAndNIS

section DeltaInvariant

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L)

/-- An endomorphism `Δ : L →ₗ[R] L` makes `B` `Δ`-invariant (`B (Δ x) y = B x (Δ y)` and
`B (Δ x) x = 0` on `ℒ 0`, so `B(Δ -, -)` is `1̄`-antisymmetric). -/
def IsDeltaInvariant (B : LinearMap.BilinForm R L) (Δ : L →ₗ[R] L) : Prop :=
  (∀ x y : L, B (Δ x) y = B x (Δ y)) ∧ (∀ x ∈ ℒ 0, B (Δ x) x = 0)

@[simp, grind =] theorem isDeltaInvariant_iff {B : LinearMap.BilinForm R L} {Δ : L →ₗ[R] L} :
    IsDeltaInvariant ℒ B Δ ↔ (∀ x y : L, B (Δ x) y = B x (Δ y)) ∧ (∀ x ∈ ℒ 0, B (Δ x) x = 0) :=
  Iff.rfl

/-- When `B` is odd (`γ = 1`) and `Δ` is even, `B (Δ x) x = 0` holds automatically on `ℒ 0`. -/
theorem isDeltaInvariant_iff_of_isHomogeneous_one {B : LinearMap.BilinForm R L} {Δ : L →ₗ[R] L}
    (hodd : LinearMap.BilinForm.IsHomogeneous ℒ 1 B)
    (heven : TauCeti.LinearMap.IsHomogeneous Δ ℒ ℒ 0) :
    IsDeltaInvariant ℒ B Δ ↔ ∀ x y : L, B (Δ x) y = B x (Δ y) :=
  ⟨And.left, fun h ↦ ⟨h, fun x hx ↦ hodd (by simpa using heven.map_mem hx) hx (by decide)⟩⟩

end DeltaInvariant

end LieSuperalgebra

/-! ### 2. Closed `1̄`-antisymmetric forms and the NIS correspondence -/

namespace LieSuperalgebraTwo

section ClosedFormsAndNISBridge

variable {R L : Type*} [CommRing R] [CharP R 2] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebraTwo R ℒ]

/-- Closedness (`2`-cocycle conditions) of a bilinear form `ω` on a characteristic-`2`
Lie superalgebra `(L, ℒ)`. -/
def IsClosedForm (ω : LinearMap.BilinForm R L) : Prop :=
  (∀ x y z : L,
    ω (LieSuperalgebra.bracket ℒ x y) z + ω (LieSuperalgebra.bracket ℒ z x) y +
      ω (LieSuperalgebra.bracket ℒ y z) x = 0) ∧
  (∀ (x : ↥(ℒ 1)) (z : L),
    ω (squaring (ℒ := ℒ) x : L) z = ω (x : L) (LieSuperalgebra.bracket ℒ (x : L) z))

@[simp, grind =] theorem isClosedForm_iff {ω : LinearMap.BilinForm R L} :
    IsClosedForm ℒ ω ↔
      (∀ x y z : L,
        ω (LieSuperalgebra.bracket ℒ x y) z + ω (LieSuperalgebra.bracket ℒ z x) y +
          ω (LieSuperalgebra.bracket ℒ y z) x = 0) ∧
      (∀ (x : ↥(ℒ 1)) (z : L),
        ω (squaring (ℒ := ℒ) x : L) z = ω (x : L) (LieSuperalgebra.bracket ℒ (x : L) z)) :=
  Iff.rfl

/-- Forward NIS-to-closed-form construction: if `B` is symmetric, invariant, and `γ`-homogeneous,
and `Δ` is an even derivation such that `B` is `Δ`-invariant, then `ω := B.compLeft Δ` is
`γ`-homogeneous, `1̄`-antisymmetric, and closed. -/
theorem isOneAntisymmetric_and_isClosedForm_of_isDeltaInvariant {γ : ZMod 2}
    {B : LinearMap.BilinForm R L} (hBsymm : B.IsSymm) (hBinv : LieSuperalgebra.IsInvariantForm ℒ B)
    (hBhom : LinearMap.BilinForm.IsHomogeneous ℒ γ B)
    {Δ : L →ₗ[R] L} (hΔhom : TauCeti.LinearMap.IsHomogeneous Δ ℒ ℒ 0)
    (hΔder : IsLieDerivationTwo ℒ Δ) (hΔinv : LieSuperalgebra.IsDeltaInvariant ℒ B Δ) :
    LinearMap.BilinForm.IsHomogeneous ℒ γ (B.compLeft Δ) ∧
      LinearMap.BilinForm.IsOneAntisymmetric ℒ (B.compLeft Δ) ∧
      IsClosedForm ℒ (B.compLeft Δ) := by
  refine ⟨LinearMap.BilinForm.isHomogeneous_compLeft_of_isHomogeneous ℒ hBhom hΔhom,
    ⟨⟨fun x y ↦ ?_⟩, fun x hx ↦ ?_⟩, ⟨fun x y z ↦ ?_, fun x z ↦ ?_⟩⟩
  · simp only [LinearMap.BilinForm.compLeft_apply]; rw [hΔinv.1 x y, hBsymm.eq x (Δ y)]
  · simpa only [LinearMap.BilinForm.compLeft_apply] using hΔinv.2 x hx
  · simp only [LinearMap.BilinForm.compLeft_apply]
    rw [hΔder.leibniz ℒ x y, map_add, LinearMap.add_apply]
    have h1 : B (LieSuperalgebra.bracket ℒ (Δ x) y) z =
        B (Δ (LieSuperalgebra.bracket ℒ y z)) x := by
      rw [bracket_symm ℒ (Δ x) y, hBinv y (Δ x) z, bracket_symm ℒ (Δ x) z,
        ← hBinv y z (Δ x), ← hΔinv.1 (LieSuperalgebra.bracket ℒ y z) x]
    have h2 : B (LieSuperalgebra.bracket ℒ x (Δ y)) z =
        B (Δ (LieSuperalgebra.bracket ℒ z x)) y := by
      rw [hBsymm.eq (LieSuperalgebra.bracket ℒ x (Δ y)) z, ← hBinv z x (Δ y),
        ← hΔinv.1 (LieSuperalgebra.bracket ℒ z x) y]
    rw [h1, h2]
    have ha := TauCeti.add_self_eq_zero_of_charTwo R (B (Δ (LieSuperalgebra.bracket ℒ y z)) x)
    have hb := TauCeti.add_self_eq_zero_of_charTwo R (B (Δ (LieSuperalgebra.bracket ℒ z x)) y)
    calc _ = (B (Δ (LieSuperalgebra.bracket ℒ y z)) x +
            B (Δ (LieSuperalgebra.bracket ℒ y z)) x) +
          (B (Δ (LieSuperalgebra.bracket ℒ z x)) y +
            B (Δ (LieSuperalgebra.bracket ℒ z x)) y) := by abel
      _ = 0 := by rw [ha, hb, add_zero]
  · simp only [LinearMap.BilinForm.compLeft_apply]; rw [hΔder.2 x, hBinv (Δ (x : L)) (x : L) z]

/-- **Main NIS vs. closed `1̄`-antisymmetric form equivalence**: for a symmetric, invariant,
`γ`-homogeneous perfect pairing `B` on `(L, ℒ)`, a `γ`-homogeneous form `ω` is `1̄`-antisymmetric
and closed if and only if its representing endomorphism `Δ = LinearMap.BilinForm.opOfBilin B ω` is
an even `B`-invariant derivation (and invertible whenever `ω` is a perfect pairing). -/
theorem isOneAntisymmetric_and_isClosedForm_iff_isDeltaInvariant {γ : ZMod 2}
    {B : LinearMap.BilinForm R L} [B.IsPerfPair]
    (hBsymm : B.IsSymm) (hBinv : LieSuperalgebra.IsInvariantForm ℒ B)
    (hBhom : LinearMap.BilinForm.IsHomogeneous ℒ γ B)
    {ω : LinearMap.BilinForm R L} (hωhom : LinearMap.BilinForm.IsHomogeneous ℒ γ ω) :
    (LinearMap.BilinForm.IsOneAntisymmetric ℒ ω ∧ IsClosedForm ℒ ω) ↔
      let Δ := LinearMap.BilinForm.opOfBilin B ω
      TauCeti.LinearMap.IsHomogeneous Δ ℒ ℒ 0 ∧ IsLieDerivationTwo ℒ Δ ∧
        LieSuperalgebra.IsDeltaInvariant ℒ B Δ := by
  let Δ := LinearMap.BilinForm.opOfBilin B ω
  have hcomp : B.compLeft Δ = ω := by
    ext x y; exact LinearMap.BilinForm.apply_opOfBilin_left B ω x y
  refine ⟨fun ⟨⟨hωsym, hω0⟩, ⟨hω2, hω3⟩⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hΔhom, hΔder, hΔinv⟩ ↦ ?_⟩
  · rw [TauCeti.LinearMap.isHomogeneous_def]
    intro i x hx
    rw [add_zero]
    have hsplit : proj ℒ i (Δ x) + proj ℒ (i + 1) (Δ x) = Δ x := by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · exact proj_zero_add_proj_one ℒ (Δ x)
      · rw [add_comm]; exact proj_zero_add_proj_one ℒ (Δ x)
    have hzero : proj ℒ (i + 1) (Δ x) = 0 := by
      apply B.toPerfPair.injective
      ext y
      have hy {j : ZMod 2} {w : L} (hw : w ∈ ℒ j) : B (proj ℒ (i + 1) (Δ x)) w = 0 := by
        by_cases hsum : (i + 1) + j = γ
        · have hneq : i + j ≠ γ := by
            intro h; rw [← hsum] at h
            refine zmod2_ne_add_one (i + j) ?_
            calc i + j = i + 1 + j := h
              _ = i + j + 1 := add_right_comm i 1 j
          have htot : B (Δ x) w = ω x w := LinearMap.BilinForm.apply_opOfBilin_left B ω x w
          have hp : B (proj ℒ i (Δ x)) w = 0 := hBhom (proj_mem ℒ i (Δ x)) hw hneq
          rw [← hsplit, map_add, LinearMap.add_apply, hp, zero_add] at htot
          rw [htot, hωhom hx hw hneq]
        · exact hBhom (proj_mem ℒ (i + 1) (Δ x)) hw hsum
      rw [LinearMap.toPerfPair_apply, LinearMap.toPerfPair_apply, map_zero, LinearMap.zero_apply]
      change B (proj ℒ (i + 1) (Δ x)) y = 0
      rw [← proj_zero_add_proj_one ℒ y, map_add, hy (proj_mem ℒ 0 y), hy (proj_mem ℒ 1 y),
        add_zero]
    rw [← hsplit, hzero, add_zero]
    exact proj_mem ℒ i (Δ x)
  · rw [isLieDerivationTwo_iff_leibniz]
    refine ⟨fun x y ↦ B.toPerfPair.injective (LinearMap.ext fun z ↦ ?_), fun x ↦
      B.toPerfPair.injective (LinearMap.ext fun z ↦ ?_)⟩
    · change B (Δ (LieSuperalgebra.bracket ℒ x y)) z =
        B (LieSuperalgebra.bracket ℒ (Δ x) y + LieSuperalgebra.bracket ℒ x (Δ y)) z
      rw [LinearMap.BilinForm.apply_opOfBilin_left, map_add, LinearMap.add_apply]
      have hz1 : ω (LieSuperalgebra.bracket ℒ z x) y =
          B (LieSuperalgebra.bracket ℒ x (Δ y)) z := by
        rw [hωsym.eq, ← LinearMap.BilinForm.apply_opOfBilin_left B ω y, hBsymm.eq,
          hBinv z x (Δ y), hBsymm.eq]
      have hz2 : ω (LieSuperalgebra.bracket ℒ y z) x =
          B (LieSuperalgebra.bracket ℒ (Δ x) y) z := by
        rw [hωsym.eq, ← LinearMap.BilinForm.apply_opOfBilin_left B ω x, ← hBinv (Δ x) y z]
      have hclose := hω2 x y z
      rw [add_assoc, TauCeti.add_eq_zero_iff_eq_of_charTwo R] at hclose
      rw [hclose, hz1, hz2, add_comm]
    · change B (Δ (squaring (ℒ := ℒ) x : L)) z = B (LieSuperalgebra.bracket ℒ (Δ x.1) x.1) z
      rw [LinearMap.BilinForm.apply_opOfBilin_left, hω3 x z,
        ← LinearMap.BilinForm.apply_opOfBilin_left B ω x.1 (LieSuperalgebra.bracket ℒ x.1 z),
        ← hBinv (Δ x.1) x.1 z]
  · refine ⟨fun x y ↦ ?_, fun x hx ↦ ?_⟩
    · rw [LinearMap.BilinForm.apply_opOfBilin_left, hBsymm.eq x (Δ y),
        LinearMap.BilinForm.apply_opOfBilin_left, hωsym.eq]
    · rw [LinearMap.BilinForm.apply_opOfBilin_left]; exact hω0 x hx
  · have hres := isOneAntisymmetric_and_isClosedForm_of_isDeltaInvariant ℒ hBsymm hBinv hBhom
      hΔhom hΔder hΔinv
    rw [hcomp] at hres
    exact ⟨hres.2.1, hres.2.2⟩

/-- Existential non-degenerate NIS vs. closed `1̄`-antisymmetric form equivalence: `(L, ℒ, B)`
admits a `γ`-homogeneous `1̄`-antisymmetric closed perfect pairing `ω` if and only if it admits
an even invertible derivation `Δ : L ≃ₗ[R] L` making `B` `Δ`-invariant. -/
theorem exists_isOneAntisymmetric_isClosedForm_iff_isDeltaInvariant {γ : ZMod 2}
    {B : LinearMap.BilinForm R L} [B.IsPerfPair]
    (hBsymm : B.IsSymm) (hBinv : LieSuperalgebra.IsInvariantForm ℒ B)
    (hBhom : LinearMap.BilinForm.IsHomogeneous ℒ γ B) :
    (∃ ω : LinearMap.BilinForm R L, ω.IsPerfPair ∧
        LinearMap.BilinForm.IsHomogeneous ℒ γ ω ∧
        LinearMap.BilinForm.IsOneAntisymmetric ℒ ω ∧ IsClosedForm ℒ ω) ↔
      (∃ Δ : L ≃ₗ[R] L,
        TauCeti.LinearMap.IsHomogeneous (Δ : L →ₗ[R] L) ℒ ℒ 0 ∧
        IsLieDerivationTwo ℒ (Δ : L →ₗ[R] L) ∧
        LieSuperalgebra.IsDeltaInvariant ℒ B (Δ : L →ₗ[R] L)) := by
  constructor
  · rintro ⟨ω, hωperf, hωhom, hω1, hωcl⟩
    let _ := hωperf
    have hres := (isOneAntisymmetric_and_isClosedForm_iff_isDeltaInvariant ℒ hBsymm hBinv hBhom
      hωhom).mp ⟨hω1, hωcl⟩
    refine ⟨LinearMap.BilinForm.opOfBilinEquiv B ω, ?_⟩
    simpa only [LinearMap.BilinForm.opOfBilinEquiv_toLinearMap] using hres
  · rintro ⟨Δ, hΔhom, hΔder, hΔinv⟩
    have hres := isOneAntisymmetric_and_isClosedForm_of_isDeltaInvariant ℒ hBsymm hBinv hBhom
      hΔhom hΔder hΔinv
    refine ⟨B.compLeft (Δ : L →ₗ[R] L), LinearMap.BilinForm.isPerfPair_compLeft B Δ, hres⟩

end ClosedFormsAndNISBridge

end LieSuperalgebraTwo

/-! ### 3. Left-alternating algebras, `derivStarMul`, `ofDerivStarMul`, and `sympStarMul` -/

namespace LinearMap

section LeftAlternating

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- A bilinear product `mul : U →ₗ[R] U →ₗ[R] U` is *left-alternating* if `ass(x, x, y) = 0` for
all `x, y : U`. -/
def IsLeftAlternating (mul : U →ₗ[R] U →ₗ[R] U) : Prop :=
  ∀ x y : U, mulAssociator mul x x y = 0

theorem isLeftAlternating_def (mul : U →ₗ[R] U →ₗ[R] U) :
    IsLeftAlternating mul = ∀ x y : U, mulAssociator mul x x y = 0 := rfl

@[simp, grind =] theorem isLeftAlternating_iff (mul : U →ₗ[R] U →ₗ[R] U) :
    IsLeftAlternating mul ↔ ∀ x y : U, mulAssociator mul x x y = 0 := Iff.rfl

/-- In characteristic `2`, every left-alternating algebra is left-symmetric. -/
theorem IsLeftAlternating.isLeftSymmetric [CharP R 2] {mul : U →ₗ[R] U →ₗ[R] U}
    (h : IsLeftAlternating mul) : IsLeftSymmetric mul := by
  intro x y z
  have hxy := h (x + y) z
  have hx := h x z
  have hy := h y z
  have hadd : mulAssociator mul x y z + mulAssociator mul y x z =
      mulAssociator mul (x + y) (x + y) z -
        (mulAssociator mul x x z + mulAssociator mul y y z) := by
    simp only [mulAssociator_apply, map_add, LinearMap.add_apply]; abel
  have hsum : mulAssociator mul x y z + mulAssociator mul y x z = 0 := by
    rw [hadd, hxy, hx, hy, add_zero, sub_zero]
  exact (TauCeti.add_eq_zero_iff_eq_of_charTwo R).mp hsum

end LeftAlternating

end LinearMap

namespace LieAlgebra

section DerivStarMul

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The bilinear product `x ⋆ y = Δ⁻¹([x, Δ y])` induced by an invertible linear map
`Δ : L ≃ₗ[R] L` on a Lie `R`-algebra `L`. -/
def derivStarMul (Δ : L ≃ₗ[R] L) : L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R (fun x y ↦ Δ.symm ⁅x, Δ y⁆)
    (fun _ _ _ ↦ by simp only [add_lie, map_add])
    (fun _ _ _ ↦ by simp only [smul_lie, map_smul])
    (fun _ _ _ ↦ by simp only [map_add, lie_add])
    (fun _ _ _ ↦ by simp only [map_smul, lie_smul])

@[simp, grind =] theorem derivStarMul_apply (Δ : L ≃ₗ[R] L) (x y : L) :
    derivStarMul Δ x y = Δ.symm ⁅x, Δ y⁆ := rfl

/-- When `Δ` is a derivation, `commBracket (derivStarMul Δ)` recovers the Lie bracket `[·, ·]` in
arbitrary characteristic. -/
theorem commBracket_derivStarMul_apply {Δ : L ≃ₗ[R] L}
    (hΔ : ∀ x y : L, Δ ⁅x, y⁆ = ⁅Δ x, y⁆ + ⁅x, Δ y⁆) (x y : L) :
    LinearMap.commBracket (derivStarMul Δ) x y = ⁅x, y⁆ := by
  rw [LinearMap.commBracket_apply, derivStarMul_apply, derivStarMul_apply, ← map_sub,
    sub_eq_add_neg, lie_skew (Δ x) y, add_comm, ← hΔ x y, LinearEquiv.symm_apply_apply]

/-- **Main left-symmetric theorem**: when `Δ` is an invertible derivation of a Lie algebra `L` over
any commutative ring `R`, `derivStarMul Δ` is left-symmetric. -/
theorem isLeftSymmetric_derivStarMul {Δ : L ≃ₗ[R] L}
    (hΔ : ∀ x y : L, Δ ⁅x, y⁆ = ⁅Δ x, y⁆ + ⁅x, Δ y⁆) :
    LinearMap.IsLeftSymmetric (derivStarMul Δ) := by
  intro x y z
  rw [← sub_eq_zero, LinearMap.mulAssociator_apply, LinearMap.mulAssociator_apply]
  have hcomb : (derivStarMul Δ (derivStarMul Δ x y) z - derivStarMul Δ x (derivStarMul Δ y z)) -
      (derivStarMul Δ (derivStarMul Δ y x) z - derivStarMul Δ y (derivStarMul Δ x z)) =
      derivStarMul Δ (LinearMap.commBracket (derivStarMul Δ) x y) z -
        derivStarMul Δ x (derivStarMul Δ y z) + derivStarMul Δ y (derivStarMul Δ x z) := by
    rw [LinearMap.commBracket_apply, map_sub, LinearMap.sub_apply]; abel
  rw [hcomb, commBracket_derivStarMul_apply hΔ x y]
  simp only [derivStarMul_apply, LinearEquiv.apply_symm_apply, ← map_sub, ← map_add]
  have hjac : ⁅⁅x, y⁆, Δ z⁆ - ⁅x, ⁅y, Δ z⁆⁆ + ⁅y, ⁅x, Δ z⁆⁆ = 0 := by
    rw [leibniz_lie x y (Δ z)]; abel
  rw [hjac, map_zero]

/-- Formula for the diagonal associator `ass(x, x, z)` of `derivStarMul Δ`. -/
theorem mulAssociator_derivStarMul_self {Δ : L ≃ₗ[R] L} (x z : L) :
    LinearMap.mulAssociator (derivStarMul Δ) x x z =
      Δ.symm (⁅Δ.symm ⁅x, Δ x⁆, Δ z⁆ - ⁅x, ⁅x, Δ z⁆⁆) := by
  simp only [LinearMap.mulAssociator_apply, derivStarMul_apply, LinearEquiv.apply_symm_apply,
    map_sub]

/-- A `2`-step nilpotent Lie algebra with an invertible derivation satisfying `[Δ⁻¹ [a, b], c] = 0`
has left-alternating product `derivStarMul Δ`. -/
theorem isLeftAlternating_derivStarMul_of_twoStepNilpotent {Δ : L ≃ₗ[R] L}
    (h2 : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) (hsurj : ∀ a b c : L, ⁅Δ.symm ⁅a, b⁆, c⁆ = 0) :
    LinearMap.IsLeftAlternating (derivStarMul Δ) := fun x z ↦ by
  rw [mulAssociator_derivStarMul_self, hsurj x (Δ x) (Δ z), h2 x x (Δ z), sub_zero, map_zero]

end DerivStarMul

section DerivStarMulFiniteDim

/-- In finite dimensions over a field, any `2`-step nilpotent Lie algebra with an invertible
derivation satisfies `[Δ⁻¹ [L, L], L] = 0`, making `derivStarMul Δ` left-alternating. -/
theorem isLeftAlternating_derivStarMul_of_finiteDimensional {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] {Δ : L ≃ₗ[K] L}
    (hΔ : ∀ x y : L, Δ ⁅x, y⁆ = ⁅Δ x, y⁆ + ⁅x, Δ y⁆) (h2 : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) :
    LinearMap.IsLeftAlternating (derivStarMul Δ) := by
  let D : Submodule K L := Submodule.span K {z : L | ∃ a b : L, ⁅a, b⁆ = z}
  have hmap_le : D.map Δ.toLinearMap ≤ D := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, hΔ a b]
    exact add_mem (Submodule.subset_span ⟨Δ a, b, rfl⟩) (Submodule.subset_span ⟨a, Δ b, rfl⟩)
  have hmap_eq : D.map Δ.toLinearMap = D :=
    Submodule.eq_of_le_of_finrank_eq hmap_le (LinearEquiv.finrank_map_eq Δ D)
  have hcent : ∀ d ∈ D, ∀ w : L, ⁅d, w⁆ = 0 := fun d hd w ↦ by
    induction hd using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, b, rfl⟩
      have hl := leibniz_lie a b w
      rw [h2 a b w, h2 b a w, add_zero] at hl
      exact hl.symm
    | zero => simp
    | add _ _ _ _ ha hb => simp [add_lie, ha, hb]
    | smul r _ _ ha => simp [smul_lie, ha]
  refine isLeftAlternating_derivStarMul_of_twoStepNilpotent h2 fun a b c ↦ ?_
  have hab : ⁅a, b⁆ ∈ D := Submodule.subset_span ⟨a, b, rfl⟩
  rw [← hmap_eq, Submodule.mem_map] at hab
  rcases hab with ⟨d, hd, hdeq⟩
  have hinv : Δ.symm ⁅a, b⁆ = d := by rw [← hdeq]; exact Δ.symm_apply_apply d
  rw [hinv]
  exact hcent d hd c

end DerivStarMulFiniteDim

end LieAlgebra

namespace LieSuperalgebraTwo

section StarProductDeriv

variable {R L : Type*} [CommRing R] [CharP R 2] [LieRing L] [LieAlgebra R L]

omit [CharP R 2] in
private lemma mem_grading_of_equiv_zero (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {Δ : L ≃ₗ[R] L} (hΔ : TauCeti.LinearMap.IsHomogeneous (Δ : L →ₗ[R] L) ℒ ℒ 0)
    {i : ZMod 2} {y : L} (hy : Δ y ∈ ℒ i) : y ∈ ℒ i := by
  have hyi : Δ (proj ℒ i y) ∈ ℒ i := by
    simpa only [add_zero, LinearEquiv.coe_coe] using hΔ.map_mem (proj_mem ℒ i y)
  have hyi1 : Δ (proj ℒ (i + 1) y) ∈ ℒ (i + 1) := by
    simpa only [add_zero, LinearEquiv.coe_coe] using hΔ.map_mem (proj_mem ℒ (i + 1) y)
  have hsplit : proj ℒ i y + proj ℒ (i + 1) y = y := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact proj_zero_add_proj_one ℒ y
    · rw [add_comm]; exact proj_zero_add_proj_one ℒ y
  have h0 : Δ (proj ℒ (i + 1) y) = 0 := by
    apply Superalgebra.eq_zero_of_mem_of_mem_add_one ℒ _ hyi1
    have hsum : Δ (proj ℒ i y) + Δ (proj ℒ (i + 1) y) = Δ y := by rw [← map_add, hsplit]
    rw [← sub_eq_iff_eq_add'.mpr hsum.symm]
    exact sub_mem hy hyi
  have hzero : proj ℒ (i + 1) y = 0 := Δ.injective (h0.trans (map_zero Δ).symm)
  rw [← hsplit, hzero, add_zero]
  exact proj_mem ℒ i y

/-- In a `ZMod 2`-graded characteristic-`2` Lie algebra equipped with an invertible derivation `Δ`,
`[x ⋆ x, y] = [x, [x, y]]` holds if and only if `mulAssociator (derivStarMul Δ) x x y = 0`. -/
theorem lie_derivStarMul_self_eq_iff {Δ : L ≃ₗ[R] L}
    (hΔder : ∀ x y : L, Δ ⁅x, y⁆ = ⁅Δ x, y⁆ + ⁅x, Δ y⁆) (x y : L) :
    ⁅LieAlgebra.derivStarMul Δ x x, y⁆ = ⁅x, ⁅x, y⁆⁆ ↔
      LinearMap.mulAssociator (LieAlgebra.derivStarMul Δ) x x y = 0 := by
  let star := LieAlgebra.derivStarMul Δ
  have hbr (a b : L) : ⁅a, b⁆ = star a b + star b a := by
    rw [← LieAlgebra.commBracket_derivStarMul_apply hΔder a b, LinearMap.commBracket_apply,
      sub_eq_add_charTwo R]
  have hass : LinearMap.IsLeftSymmetric star := LieAlgebra.isLeftSymmetric_derivStarMul hΔder
  have h1 : ⁅star x x, y⁆ + ⁅x, ⁅x, y⁆⁆ = LinearMap.mulAssociator star x x y := by
    have hs1 : star (star y x) x + star y (star x x) = star (star x y) x + star x (star y x) := by
      simpa only [LinearMap.mulAssociator_apply, sub_eq_add_charTwo R] using hass y x x
    have hdiag := TauCeti.add_self_eq_zero_of_charTwo R (star (star x y) x + star x (star y x))
    rw [hbr (star x x) y, hbr x y, hbr x (star x y + star y x)]
    simp only [map_add, LinearMap.add_apply, LinearMap.mulAssociator_apply, sub_eq_add_charTwo R]
    calc (star (star x x) y + star y (star x x)) +
          (star x (star x y) + star x (star y x) + (star (star x y) x + star (star y x) x))
        = (star (star x x) y + star x (star x y)) +
            ((star (star y x) x + star y (star x x)) +
              (star (star x y) x + star x (star y x))) := by abel
      _ = star (star x x) y + star x (star x y) := by rw [hs1, hdiag, add_zero]
  rw [← TauCeti.add_eq_zero_iff_eq_of_charTwo R, h1]

/-- Turn a `ZMod 2`-graded characteristic-`2` Lie algebra `(L, ℒ)` with an even invertible
derivation `Δ` satisfying `ass(x, x, y) = 0` on `ℒ 1 × L` into a `LieSuperalgebraTwo`. -/
@[instance_reducible] def ofDerivStarMul (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    (hmem : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → ⁅x, y⁆ ∈ ℒ (i + j))
    (Δ : L ≃ₗ[R] L) (hΔhom : TauCeti.LinearMap.IsHomogeneous (Δ : L →ₗ[R] L) ℒ ℒ 0)
    (hΔder : ∀ x y : L, Δ ⁅x, y⁆ = ⁅Δ x, y⁆ + ⁅x, Δ y⁆)
    (hass : ∀ (x : ↥(ℒ 1)) (y : L),
      LinearMap.mulAssociator (LieAlgebra.derivStarMul Δ) (x : L) (x : L) y = 0) :
    LieSuperalgebraTwo R ℒ :=
  mkOfDecomp ℒ (LieAlgebra.lieBracket R L) hmem
    (fun _ _ ↦ lie_self _)
    (fun {x y} _ _ ↦ by
      simp only [LieAlgebra.lieBracket_apply]
      rw [← lie_skew y x, neg_eq_of_add_eq_zero_right (TauCeti.add_self_eq_zero_of_charTwo R _)])
    (fun {x y z} _ _ _ ↦ by simp only [LieAlgebra.lieBracket_apply]; rw [leibniz_lie x y z])
    (fun {x y z} _ _ _ ↦ by simp only [LieAlgebra.lieBracket_apply]; rw [leibniz_lie x y z])
    (fun x ↦ ⟨LieAlgebra.derivStarMul Δ (x : L) (x : L), by
      refine mem_grading_of_equiv_zero ℒ hΔhom ?_
      rw [LieAlgebra.derivStarMul_apply, LinearEquiv.apply_symm_apply]
      have hΔx : Δ (x : L) ∈ ℒ 1 := by
        simpa only [add_zero, LinearEquiv.coe_coe] using hΔhom.map_mem x.2
      exact (by decide : (1 : ZMod 2) + 1 = 0) ▸ hmem x.2 hΔx⟩)
    (fun r x ↦ Subtype.ext <| by
      change LieAlgebra.derivStarMul Δ (r • (x : L)) (r • (x : L)) =
        (r ^ 2) • LieAlgebra.derivStarMul Δ (x : L) (x : L)
      simp only [map_smul, LinearMap.smul_apply, smul_smul, ← sq])
    (fun x y ↦ by
      change LieAlgebra.derivStarMul Δ ((x : L) + (y : L)) ((x : L) + (y : L)) =
        LieAlgebra.derivStarMul Δ (x : L) (x : L) + LieAlgebra.derivStarMul Δ (y : L) (y : L) +
          LieAlgebra.lieBracket R L (x : L) (y : L)
      simp only [map_add, LinearMap.add_apply, LieAlgebra.lieBracket_apply]
      rw [← LieAlgebra.commBracket_derivStarMul_apply hΔder (x : L) (y : L),
        LinearMap.commBracket_apply, sub_eq_add_charTwo R]
      abel)
    (fun x y ↦ by
      simp only [LieAlgebra.lieBracket_apply]
      exact (lie_derivStarMul_self_eq_iff hΔder (x : L) y).mpr (hass x y))

/-- Bracket of `ofDerivStarMul` agrees with the underlying Lie bracket on `L`. -/
theorem ofDerivStarMul_bracket (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ]
    (hmem : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → ⁅x, y⁆ ∈ ℒ (i + j))
    (Δ : L ≃ₗ[R] L) (hΔhom : TauCeti.LinearMap.IsHomogeneous (Δ : L →ₗ[R] L) ℒ ℒ 0)
    (hΔder : ∀ x y : L, Δ ⁅x, y⁆ = ⁅Δ x, y⁆ + ⁅x, Δ y⁆)
    (hass : ∀ (x : ↥(ℒ 1)) (y : L),
      LinearMap.mulAssociator (LieAlgebra.derivStarMul Δ) (x : L) (x : L) y = 0)
    (x y : L) :
    let _ := ofDerivStarMul ℒ hmem Δ hΔhom hΔder hass
    LieSuperalgebra.bracket ℒ x y = ⁅x, y⁆ := rfl

/-- Squaring of `ofDerivStarMul` is the diagonal `x ⋆ x` of `derivStarMul Δ`. -/
theorem coe_ofDerivStarMul_squaring (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ]
    (hmem : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → ⁅x, y⁆ ∈ ℒ (i + j))
    (Δ : L ≃ₗ[R] L) (hΔhom : TauCeti.LinearMap.IsHomogeneous (Δ : L →ₗ[R] L) ℒ ℒ 0)
    (hΔder : ∀ x y : L, Δ ⁅x, y⁆ = ⁅Δ x, y⁆ + ⁅x, Δ y⁆)
    (hass : ∀ (x : ↥(ℒ 1)) (y : L),
      LinearMap.mulAssociator (LieAlgebra.derivStarMul Δ) (x : L) (x : L) y = 0)
    (x : ↥(ℒ 1)) :
    let _ := ofDerivStarMul ℒ hmem Δ hΔhom hΔder hass
    (squaring (ℒ := ℒ) x : L) = LieAlgebra.derivStarMul Δ (x : L) (x : L) := rfl

end StarProductDeriv

section StarProductSymp

variable {R L : Type*} [CommRing R] [CharP R 2] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebraTwo R ℒ]

/-- Left-symmetric star product `x ⋆ y` defined by `ω(x ⋆ y, z) = ω(y, [x, z])` for any
nondegenerate perfect pairing `ω : LinearMap.BilinForm R L`. -/
noncomputable def sympStarMul (ω : LinearMap.BilinForm R L) [ω.IsPerfPair] :
    L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R
    (fun x y ↦ ω.toPerfPair.symm ((ω.toPerfPair y).comp (LieSuperalgebra.bracket ℒ x)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.comp_add])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.comp_smul])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_comp])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_comp])

@[simp, grind =] theorem apply_sympStarMul_left (ω : LinearMap.BilinForm R L) [ω.IsPerfPair]
    (x y z : L) :
    ω (sympStarMul ℒ ω x y) z = ω y (LieSuperalgebra.bracket ℒ x z) :=
  DFunLike.congr_fun
    (ω.toPerfPair.apply_symm_apply ((ω.toPerfPair y).comp (LieSuperalgebra.bracket ℒ x))) z

/-- For a closed symmetric perfect pairing `ω`, `x ⋆ y + y ⋆ x = [x, y]`. -/
theorem sympStarMul_add_swap {ω : LinearMap.BilinForm R L} [ω.IsPerfPair]
    (hωsym : ω.IsSymm) (hclosed : IsClosedForm ℒ ω) (x y : L) :
    sympStarMul ℒ ω x y + sympStarMul ℒ ω y x = LieSuperalgebra.bracket ℒ x y := by
  apply ω.toPerfPair.injective
  ext z
  change ω (sympStarMul ℒ ω x y + sympStarMul ℒ ω y x) z = ω (LieSuperalgebra.bracket ℒ x y) z
  rw [map_add, LinearMap.add_apply, apply_sympStarMul_left, apply_sympStarMul_left,
    hωsym.eq y (LieSuperalgebra.bracket ℒ x z), bracket_symm ℒ x z,
    hωsym.eq x (LieSuperalgebra.bracket ℒ y z)]
  have h2 := hclosed.1 x y z
  rw [add_assoc, TauCeti.add_eq_zero_iff_eq_of_charTwo R] at h2
  exact h2.symm

/-- For a closed perfect pairing `ω`, `x ⋆ x = s(x)` on all odd elements `x ∈ ℒ 1`. -/
theorem sympStarMul_self_eq_squaring {ω : LinearMap.BilinForm R L} [ω.IsPerfPair]
    (hclosed : IsClosedForm ℒ ω) (x : ↥(ℒ 1)) :
    sympStarMul ℒ ω (x : L) (x : L) = (squaring (ℒ := ℒ) x : L) := by
  apply ω.toPerfPair.injective
  ext z
  change ω (sympStarMul ℒ ω (x : L) (x : L)) z = ω (squaring (ℒ := ℒ) x : L) z
  rw [apply_sympStarMul_left, (hclosed.2 x z).symm]

/-- Compatibility of `sympStarMul ℒ ω` with `derivStarMul` via `Δ = opOfBilinEquiv B ω`. -/
theorem sympStarMul_eq_inv_bracket_apply {B ω : LinearMap.BilinForm R L} [B.IsPerfPair]
    [ω.IsPerfPair] (hBinv : LieSuperalgebra.IsInvariantForm ℒ B) (x y : L) :
    sympStarMul ℒ ω x y =
      (LinearMap.BilinForm.opOfBilinEquiv B ω).symm
        (LieSuperalgebra.bracket ℒ x (LinearMap.BilinForm.opOfBilinEquiv B ω y)) := by
  apply ω.toPerfPair.injective
  ext z
  dsimp only [LinearMap.toPerfPair_apply]
  set Δ := LinearMap.BilinForm.opOfBilinEquiv B ω
  rw [apply_sympStarMul_left, ← LinearMap.BilinForm.apply_opOfBilinEquiv_left B ω y,
    ← LinearMap.BilinForm.apply_opOfBilinEquiv_left B ω
      (Δ.symm (LieSuperalgebra.bracket ℒ x (Δ y))),
    Δ.apply_symm_apply, ← hBinv (Δ y) x z, bracket_symm ℒ (Δ y) x]

/-- For a closed symmetric perfect pairing `ω`, `sympStarMul ℒ ω` is left-symmetric. -/
theorem isLeftSymmetric_sympStarMul {ω : LinearMap.BilinForm R L} [ω.IsPerfPair]
    (hωsym : ω.IsSymm) (hclosed : IsClosedForm ℒ ω) :
    LinearMap.IsLeftSymmetric (sympStarMul ℒ ω) := by
  intro x y t
  rw [← TauCeti.add_eq_zero_iff_eq_of_charTwo R]
  apply ω.toPerfPair.injective
  ext z
  dsimp only [LinearMap.toPerfPair_apply]
  rw [map_zero, LinearMap.zero_apply]
  have hstep (a b c : L) :
      ω (sympStarMul ℒ ω a (sympStarMul ℒ ω b c)) z =
        ω c (LieSuperalgebra.bracket ℒ b (LieSuperalgebra.bracket ℒ a z)) := by
    rw [apply_sympStarMul_left, apply_sympStarMul_left]
  simp only [LinearMap.mulAssociator_apply, sub_eq_add_charTwo R]
  have hbr := sympStarMul_add_swap ℒ hωsym hclosed x y
  have hsum : sympStarMul ℒ ω (sympStarMul ℒ ω x y) t +
        sympStarMul ℒ ω x (sympStarMul ℒ ω y t) +
        (sympStarMul ℒ ω (sympStarMul ℒ ω y x) t +
          sympStarMul ℒ ω y (sympStarMul ℒ ω x t)) =
      sympStarMul ℒ ω (LieSuperalgebra.bracket ℒ x y) t +
        (sympStarMul ℒ ω x (sympStarMul ℒ ω y t) +
          sympStarMul ℒ ω y (sympStarMul ℒ ω x t)) := by
    rw [← hbr, map_add, LinearMap.add_apply]; abel
  rw [hsum, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, apply_sympStarMul_left,
    hstep x y t, hstep y x t, ← map_add, ← map_add, bracket_symm ℒ x z,
    bracket_symm ℒ (LieSuperalgebra.bracket ℒ x y) z]
  have hjac := bracket_jacobi_cyclic ℒ x y z
  have hre : LieSuperalgebra.bracket ℒ z (LieSuperalgebra.bracket ℒ x y) +
      (LieSuperalgebra.bracket ℒ y (LieSuperalgebra.bracket ℒ z x) +
        LieSuperalgebra.bracket ℒ x (LieSuperalgebra.bracket ℒ y z)) =
      LieSuperalgebra.bracket ℒ x (LieSuperalgebra.bracket ℒ y z) +
        LieSuperalgebra.bracket ℒ y (LieSuperalgebra.bracket ℒ z x) +
        LieSuperalgebra.bracket ℒ z (LieSuperalgebra.bracket ℒ x y) := by abel
  rw [hre, hjac, map_zero]

/-- For a closed perfect pairing `ω`, `ass(x, x, t) = 0` holds for every odd `x ∈ ℒ 1` and
`t : L`. -/
theorem mulAssociator_sympStarMul_self_of_mem_one {ω : LinearMap.BilinForm R L} [ω.IsPerfPair]
    (hclosed : IsClosedForm ℒ ω) (x : ↥(ℒ 1)) (t : L) :
    LinearMap.mulAssociator (sympStarMul ℒ ω) (x : L) (x : L) t = 0 := by
  apply ω.toPerfPair.injective
  ext z
  dsimp only [LinearMap.toPerfPair_apply]
  rw [LinearMap.mulAssociator_apply, sub_eq_add_charTwo R, map_add, map_zero, LinearMap.add_apply,
    LinearMap.zero_apply, sympStarMul_self_eq_squaring ℒ hclosed x, apply_sympStarMul_left,
    apply_sympStarMul_left, apply_sympStarMul_left, squaring_jacobi (R := R) (ℒ := ℒ) x z,
    ← map_add, TauCeti.add_self_eq_zero_of_charTwo R, map_zero]

end StarProductSymp

/-! ### 4. Form sharpness witnesses -/

section FormWitnesses

variable (R : Type*) [CommRing R]

/-- Sharpness separating `IsZeroAntisymmetric`, `IsOneAntisymmetric`, and `IsDeltaInvariant` from
plain self-adjointness over any nontrivial commutative ring `R`. -/
theorem forms_sharpness_witnesses [Nontrivial R] :
    let B₀ : LinearMap.BilinForm R (R × R) := LinearMap.mk₂ R (fun x y ↦ x.1 * y.1)
      (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ smul_mul_assoc _ _ _)
      (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_smul_comm _ _ _)
    let B₁ : LinearMap.BilinForm R (R × R) := LinearMap.mk₂ R (fun x y ↦ x.2 * y.2)
      (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ smul_mul_assoc _ _ _)
      (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_smul_comm _ _ _)
    let idEnd : (R × R) →ₗ[R] (R × R) := LinearMap.id
    (LinearMap.BilinForm.IsZeroAntisymmetric (prodGrading R R R) B₀ ∧
        ¬ LinearMap.BilinForm.IsOneAntisymmetric (prodGrading R R R) B₀) ∧
      (LinearMap.BilinForm.IsOneAntisymmetric (prodGrading R R R) B₁ ∧
        ¬ LinearMap.BilinForm.IsZeroAntisymmetric (prodGrading R R R) B₁) ∧
      (∀ x y : R × R, B₀ (idEnd x) y = B₀ x (idEnd y)) ∧
        ¬ LieSuperalgebra.IsDeltaInvariant (prodGrading R R R) B₀ idEnd := by
  intro B₀ B₁ idEnd
  refine ⟨⟨⟨⟨fun _ _ ↦ mul_comm _ _⟩, fun x hx ↦ by
      simp [B₀, (mem_prodGrading_one_iff R R R).mp hx]⟩, fun h ↦ ?_⟩,
    ⟨⟨⟨fun _ _ ↦ mul_comm _ _⟩, fun x hx ↦ by
      simp [B₁, (mem_prodGrading_zero_iff R R R).mp hx]⟩, fun h ↦ ?_⟩,
    fun _ _ ↦ rfl, fun h ↦ ?_⟩
  · have h1 := h.2 (1, 0) ((mem_prodGrading_zero_iff R R R).mpr rfl)
    simp [B₀] at h1
  · have h1 := h.2 (0, 1) ((mem_prodGrading_one_iff R R R).mpr rfl)
    simp [B₁] at h1
  · have h1 := h.2 (1, 0) ((mem_prodGrading_zero_iff R R R).mpr rfl)
    dsimp only [idEnd] at h1
    simp [B₀] at h1

end FormWitnesses

end LieSuperalgebraTwo

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Infinite-Dimensional Linear Dirac Structures and Skew-Adjoint Operator Graphs

This module develops under standard Lean axioms the domain-agnostic theory of linear Dirac
structures on arbitrary dual pairs `(E, F, p)` over a commutative ring `R`, together with
infinite-dimensional skew-symmetric operator graph criteria, descriptor representations under
invertible and symmetric positive-definite mass operators, and canonical realizations on algebraic
duals, normed continuous duals, and product Hilbert spaces.

## Main declarations

- **Bond pairing and Dirac structures (`PaperLib.LinearMap`)**: `PaperLib.LinearMap.bondPairing`,
  `PaperLib.LinearMap.bondOrthogonalSet`, `PaperLib.LinearMap.bondOrthogonalSubmodule`,
  `PaperLib.LinearMap.bondOrthogonalSubmodule_coe_submodule`,
  `PaperLib.LinearMap.IsBondIsotropicSet`, `PaperLib.LinearMap.IsDiracSet`,
  `PaperLib.LinearMap.IsBondIsotropicSubmodule`, `PaperLib.LinearMap.IsDiracSubmodule`,
  `PaperLib.LinearMap.IsSkewPaired`, `PaperLib.LinearMap.descriptorSubmodule`.
- **Symmetry, automatic linearity, and power conservation (`PaperLib.LinearMap`)**:
  `PaperLib.LinearMap.bondPairing_symm`, `PaperLib.LinearMap.isSymm_bondPairing`,
  `PaperLib.LinearMap.isRefl_bondPairing`, `PaperLib.LinearMap.bondPairing_self`,
  `PaperLib.LinearMap.separatingLeft_bondPairing_iff`,
  `PaperLib.LinearMap.separatingRight_bondPairing_iff`,
  `PaperLib.LinearMap.nondegenerate_bondPairing_iff`,
  `PaperLib.LinearMap.isBondIsotropicSubmodule_iff_isBondIsotropicSet`,
  `PaperLib.LinearMap.isDiracSubmodule_iff_isDiracSet`,
  `PaperLib.LinearMap.existsUnique_submodule_of_isDiracSet`,
  `PaperLib.LinearMap.IsBondIsotropicSet.two_smul_apply_eq_zero`,
  `PaperLib.LinearMap.IsBondIsotropicSet.apply_eq_zero_of_isLeftRegular_two`,
  `PaperLib.LinearMap.IsBondIsotropicSubmodule.apply_eq_zero_of_isLeftRegular_two`,
  `PaperLib.LinearMap.IsDiracSet.apply_eq_zero_of_isLeftRegular_two`,
  `PaperLib.LinearMap.IsDiracSubmodule.apply_eq_zero_of_isLeftRegular_two`,
  `PaperLib.LinearMap.IsSkewPaired.apply_self_eq_zero_of_isLeftRegular_two`,
  `PaperLib.LinearMap.IsBondIsotropicSet.apply_eq_zero`,
  `PaperLib.LinearMap.IsBondIsotropicSet.apply_eq_zero_of_isUnit_two`,
  `PaperLib.LinearMap.IsBondIsotropicSubmodule.apply_eq_zero`,
  `PaperLib.LinearMap.IsBondIsotropicSubmodule.apply_eq_zero_of_isUnit_two`,
  `PaperLib.LinearMap.IsDiracSet.apply_eq_zero`,
  `PaperLib.LinearMap.IsDiracSet.apply_eq_zero_of_isUnit_two`,
  `PaperLib.LinearMap.IsDiracSubmodule.apply_eq_zero`,
  `PaperLib.LinearMap.IsDiracSubmodule.apply_eq_zero_of_isUnit_two`,
  `PaperLib.LinearMap.IsSkewPaired.apply_self_eq_zero`,
  `PaperLib.LinearMap.IsSkewPaired.apply_self_eq_zero_of_isUnit_two`.
- **Infinite-dimensional graph criteria and SPD mass descriptors (`PaperLib.LinearMap`,
  `PaperLib.Matrix`)**: `PaperLib.LinearMap.isBondIsotropicSubmodule_graph_iff`,
  `PaperLib.LinearMap.isBondIsotropicSet_graph_iff`,
  `PaperLib.LinearMap.isDiracSubmodule_graph_iff`, `PaperLib.LinearMap.isDiracSet_graph_iff`,
  `PaperLib.LinearMap.descriptorSubmodule_eq_graph`, `PaperLib.Matrix.dotPairing`,
  `PaperLib.Matrix.separatingRight_dotPairing`, `PaperLib.Matrix.mulVecLinearMap`,
  `PaperLib.Matrix.massPairing`, `PaperLib.Matrix.PosDef.separatingRight_massPairing`,
  `PaperLib.Matrix.PosDef.bijective_mulVecLinearMap`,
  `PaperLib.Matrix.PosDef.isDiracSubmodule_descriptor_iff_transpose_eq_neg`,
  `PaperLib.Matrix.PosDef.isDiracSet_descriptor_iff_transpose_eq_neg`,
  `PaperLib.Matrix.isDiracSubmodule_mulVec_graph_iff_transpose_eq_neg`,
  `PaperLib.Matrix.isDiracSet_mulVec_graph_iff_transpose_eq_neg`.
- **Dual separation, product Hilbert block couplings, and witnesses**:
  `PaperLib.Module.Dual.pairing`, `PaperLib.Module.Dual.separatingRight_pairing`,
  `PaperLib.LinearMap.separatingRight_topDualPairing`, `PaperLib.LinearMap.separatingRight_innerₗ`,
  `PaperLib.ContinuousLinearMap.skewBlockCLM`, `PaperLib.ContinuousLinearMap.skewDualBlockCLM`,
  `PaperLib.ContinuousLinearMap.prodInnerPairing`,
  `PaperLib.ContinuousLinearMap.separatingRight_prodInnerPairing`,
  `PaperLib.ContinuousLinearMap.prodRieszCLE`, `PaperLib.ContinuousLinearMap.skewProdCLM`,
  `PaperLib.ContinuousLinearMap.skewProdDualCLM`,
  `PaperLib.ContinuousLinearMap.isDiracSubmodule_graph_skewBlockCLM`,
  `PaperLib.ContinuousLinearMap.isDiracSet_graph_skewBlockCLM`,
  `PaperLib.ContinuousLinearMap.isDiracSubmodule_graph_skewDualBlockCLM`,
  `PaperLib.ContinuousLinearMap.isDiracSet_graph_skewDualBlockCLM`,
  `PaperLib.ContinuousLinearMap.isDiracSubmodule_graph_skewProdCLM`,
  `PaperLib.ContinuousLinearMap.isDiracSet_graph_skewProdCLM`,
  `PaperLib.ContinuousLinearMap.isDiracSubmodule_graph_skewProdDualCLM`,
  `PaperLib.ContinuousLinearMap.isDiracSet_graph_skewProdDualCLM`,
  `PaperLib.ContinuousLinearMap.not_finiteDimensional_lp_two`,
  `PaperLib.ContinuousLinearMap.isDiracSubmodule_graph_skewBlockCLM_lp_id`,
  `PaperLib.ContinuousLinearMap.isDiracSubmodule_graph_skewProdDualCLM_lp_id`,
  `PaperLib.LinearMap.not_isBondIsotropicSubmodule_graph_id_mul`,
  `PaperLib.LinearMap.not_isDiracSubmodule_graph_id_mul`,
  `PaperLib.LinearMap.isSkewPaired_zero_zero`,
  `PaperLib.LinearMap.isBondIsotropicSubmodule_zero_graph_zero`,
  `PaperLib.LinearMap.bondOrthogonalSubmodule_zero_graph_zero`,
  `PaperLib.LinearMap.not_isDiracSubmodule_zero_graph_zero`.
-/

public section

open scoped ENNReal Matrix RealInnerProductSpace

/-! ### Bond Pairing, Orthogonal Complements, and Dirac Structures -/

namespace PaperLib.LinearMap

open _root_.LinearMap

section BondPairing

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- The symmetric bond pairing `⟨⟨(e₁, f₁), (e₂, f₂)⟩⟩_p = p e₁ f₂ + p e₂ f₁` on `E × F`
induced by an `R`-bilinear pairing `p : E →ₗ[R] F →ₗ[R] R`. -/
@[expose]
def bondPairing (p : E →ₗ[R] F →ₗ[R] R) : _root_.LinearMap.BilinForm R (E × F) :=
  p.compl₁₂ (_root_.LinearMap.fst R E F) (_root_.LinearMap.snd R E F) +
    p.flip.compl₁₂ (_root_.LinearMap.snd R E F) (_root_.LinearMap.fst R E F)

/-- Definitional expansion of `PaperLib.LinearMap.bondPairing`. -/
theorem bondPairing_def (p : E →ₗ[R] F →ₗ[R] R) :
    bondPairing p =
      p.compl₁₂ (_root_.LinearMap.fst R E F) (_root_.LinearMap.snd R E F) +
        p.flip.compl₁₂ (_root_.LinearMap.snd R E F) (_root_.LinearMap.fst R E F) := rfl

@[simp, grind =] theorem bondPairing_apply (p : E →ₗ[R] F →ₗ[R] R) (a b : E × F) :
    bondPairing p a b = p a.1 b.2 + p b.1 a.2 := rfl

/-- Symmetry of the bond pairing `⟨⟨a, b⟩⟩_p = ⟨⟨b, a⟩⟩_p`. -/
theorem bondPairing_symm (p : E →ₗ[R] F →ₗ[R] R) (a b : E × F) :
    bondPairing p a b = bondPairing p b a := add_comm (p a.1 b.2) (p b.1 a.2)

/-- The bond pairing `bondPairing p` is symmetric as a bilinear form on `E × F`. -/
theorem isSymm_bondPairing (p : E →ₗ[R] F →ₗ[R] R) : (bondPairing p).IsSymm := ⟨bondPairing_symm p⟩

/-- The bond pairing `bondPairing p` is reflexive on `E × F`. -/
theorem isRefl_bondPairing (p : E →ₗ[R] F →ₗ[R] R) : (bondPairing p).IsRefl :=
  (isSymm_bondPairing p).isRefl

/-- Diagonal evaluation `⟨⟨a, a⟩⟩_p = 2 • p a.1 a.2` of the bond pairing. -/
theorem bondPairing_self (p : E →ₗ[R] F →ₗ[R] R) (a : E × F) :
    bondPairing p a a = (2 : R) • p a.1 a.2 := (two_smul R (p a.1 a.2)).symm

/-- `bondPairing p` is left-separating on `E × F` if and only if `p` is both left-separating and
right-separating. -/
theorem separatingLeft_bondPairing_iff {p : E →ₗ[R] F →ₗ[R] R} :
    (bondPairing p).SeparatingLeft ↔ p.SeparatingLeft ∧ p.SeparatingRight := by
  constructor
  · intro h
    exact ⟨fun e he ↦ congrArg Prod.fst (h (e, 0) fun b ↦ by simp [he b.2]),
      fun f hf ↦ congrArg Prod.snd (h (0, f) fun b ↦ by simp [hf b.1])⟩
  · rintro ⟨hL, hR⟩ ⟨e, f⟩ hab
    ext
    · exact hL e fun f' ↦ by simpa using hab (0, f')
    · exact hR f fun e' ↦ by simpa using hab (e', 0)

/-- `bondPairing p` is right-separating on `E × F` if and only if `p` is both left-separating and
right-separating. -/
theorem separatingRight_bondPairing_iff {p : E →ₗ[R] F →ₗ[R] R} :
    (bondPairing p).SeparatingRight ↔ p.SeparatingLeft ∧ p.SeparatingRight := by
  rw [← separatingLeft_bondPairing_iff]
  exact ⟨fun h a ha ↦ h a fun b ↦ by rw [bondPairing_symm]; exact ha b,
    fun h a ha ↦ h a fun b ↦ by rw [bondPairing_symm]; exact ha b⟩

/-- `bondPairing p` is nondegenerate on `E × F` if and only if `p` is nondegenerate. -/
theorem nondegenerate_bondPairing_iff {p : E →ₗ[R] F →ₗ[R] R} :
    (bondPairing p).Nondegenerate ↔ p.Nondegenerate := by
  change (bondPairing p).SeparatingLeft ∧ (bondPairing p).SeparatingRight ↔
    p.SeparatingLeft ∧ p.SeparatingRight
  rw [separatingLeft_bondPairing_iff, separatingRight_bondPairing_iff, and_self]

/-- Set-level bond orthogonal complement `S^{⊥_p} = {a ∈ E × F | ∀ b ∈ S, ⟨⟨a, b⟩⟩_p = 0}`
of a subset `S ⊆ E × F` with respect to `p`. -/
@[expose]
def bondOrthogonalSet (p : E →ₗ[R] F →ₗ[R] R) (S : Set (E × F)) : Set (E × F) :=
  {a | ∀ b ∈ S, bondPairing p a b = 0}

/-- Definitional expansion of `PaperLib.LinearMap.bondOrthogonalSet`. -/
theorem bondOrthogonalSet_def (p : E →ₗ[R] F →ₗ[R] R) (S : Set (E × F)) :
    bondOrthogonalSet p S = {a | ∀ b ∈ S, bondPairing p a b = 0} := rfl

@[grind =] theorem mem_bondOrthogonalSet_iff {p : E →ₗ[R] F →ₗ[R] R} {S : Set (E × F)}
    {a : E × F} : a ∈ bondOrthogonalSet p S ↔ ∀ b ∈ S, bondPairing p a b = 0 := Iff.rfl

/-- Canonical `R`-submodule `𝒪_p(S) ≤ E × F` whose underlying set is `bondOrthogonalSet p S`. -/
@[expose]
def bondOrthogonalSubmodule (p : E →ₗ[R] F →ₗ[R] R) (S : Set (E × F)) : Submodule R (E × F) where
  carrier := bondOrthogonalSet p S
  zero_mem' b _ := by simp
  add_mem' ha₁ ha₂ b hb := by simp [ha₁ b hb, ha₂ b hb]
  smul_mem' r _ ha b hb := by simp [ha b hb]

/-- Definitional characterization of `PaperLib.LinearMap.bondOrthogonalSubmodule`. -/
theorem bondOrthogonalSubmodule_def (p : E →ₗ[R] F →ₗ[R] R) (S : Set (E × F)) :
    bondOrthogonalSubmodule p S =
      { carrier := bondOrthogonalSet p S
        zero_mem' := fun b _ ↦ by simp
        add_mem' := fun ha₁ ha₂ b hb ↦ by simp [ha₁ b hb, ha₂ b hb]
        smul_mem' := fun r _ ha b hb ↦ by simp [ha b hb] } := rfl

@[grind =] theorem mem_bondOrthogonalSubmodule_iff {p : E →ₗ[R] F →ₗ[R] R}
    {S : Set (E × F)} {a : E × F} :
    a ∈ bondOrthogonalSubmodule p S ↔ ∀ b ∈ S, bondPairing p a b = 0 := Iff.rfl

@[simp] theorem coe_bondOrthogonalSubmodule (p : E →ₗ[R] F →ₗ[R] R) (S : Set (E × F)) :
    (bondOrthogonalSubmodule p S : Set (E × F)) = bondOrthogonalSet p S := rfl

/-- When `L ≤ E × F` is an `R`-submodule, `bondOrthogonalSubmodule p (L : Set (E × F))` coincides
with the bilinear orthogonal submodule `(bondPairing p).orthogonal L`. -/
@[simp]
theorem bondOrthogonalSubmodule_coe_submodule (p : E →ₗ[R] F →ₗ[R] R) (L : Submodule R (E × F)) :
    bondOrthogonalSubmodule p (L : Set (E × F)) = (bondPairing p).orthogonal L := by
  ext a
  simp only [mem_bondOrthogonalSubmodule_iff, SetLike.mem_coe, BilinForm.mem_orthogonal_iff]
  exact forall₂_congr fun b _ ↦ by rw [bondPairing_symm]

/-- A subset `S ⊆ E × F` is `p`-bond-isotropic if `S ⊆ S^{⊥_p}`. -/
def IsBondIsotropicSet (p : E →ₗ[R] F →ₗ[R] R) (S : Set (E × F)) : Prop :=
  S ⊆ bondOrthogonalSet p S

@[grind =] theorem isBondIsotropicSet_iff {p : E →ₗ[R] F →ₗ[R] R} {S : Set (E × F)} :
    IsBondIsotropicSet p S ↔ S ⊆ bondOrthogonalSet p S := Iff.rfl

/-- A subset `D ⊆ E × F` is a Dirac set with respect to `p` if `D = D^{⊥_p}`. -/
def IsDiracSet (p : E →ₗ[R] F →ₗ[R] R) (D : Set (E × F)) : Prop := D = bondOrthogonalSet p D

@[grind =] theorem isDiracSet_iff {p : E →ₗ[R] F →ₗ[R] R} {D : Set (E × F)} :
    IsDiracSet p D ↔ D = bondOrthogonalSet p D := Iff.rfl

/-- Every Dirac set is `p`-bond-isotropic. -/
theorem IsDiracSet.isBondIsotropicSet {p : E →ₗ[R] F →ₗ[R] R} {D : Set (E × F)}
    (hD : IsDiracSet p D) : IsBondIsotropicSet p D :=
  isBondIsotropicSet_iff.mpr (isDiracSet_iff.mp hD).le

/-- An `R`-submodule `L ≤ E × F` is `p`-bond-isotropic if `L ≤ L^{⊥_p}`. -/
def IsBondIsotropicSubmodule (p : E →ₗ[R] F →ₗ[R] R) (L : Submodule R (E × F)) : Prop :=
  L ≤ (bondPairing p).orthogonal L

@[grind =]
theorem isBondIsotropicSubmodule_iff {p : E →ₗ[R] F →ₗ[R] R} {L : Submodule R (E × F)} :
    IsBondIsotropicSubmodule p L ↔ L ≤ (bondPairing p).orthogonal L := Iff.rfl

/-- An `R`-submodule `L ≤ E × F` is a Dirac submodule with respect to `p` if `L^{⊥_p} = L`. -/
def IsDiracSubmodule (p : E →ₗ[R] F →ₗ[R] R) (L : Submodule R (E × F)) : Prop :=
  (bondPairing p).orthogonal L = L

@[grind =] theorem isDiracSubmodule_iff {p : E →ₗ[R] F →ₗ[R] R} {L : Submodule R (E × F)} :
    IsDiracSubmodule p L ↔ (bondPairing p).orthogonal L = L := Iff.rfl

/-- Every Dirac submodule is `p`-bond-isotropic. -/
theorem IsDiracSubmodule.isBondIsotropicSubmodule {p : E →ₗ[R] F →ₗ[R] R}
    {L : Submodule R (E × F)} (hL : IsDiracSubmodule p L) : IsBondIsotropicSubmodule p L :=
  isBondIsotropicSubmodule_iff.mpr (isDiracSubmodule_iff.mp hL).ge

/-- An `R`-linear map `J : E →ₗ[R] F` is `p`-skew-symmetric (or `p`-skew-paired) if
`p e₁ (J e₂) + p e₂ (J e₁) = 0` for all `e₁, e₂ ∈ E`. -/
def IsSkewPaired (p : E →ₗ[R] F →ₗ[R] R) (J : E →ₗ[R] F) : Prop :=
  ∀ e₁ e₂ : E, p e₁ (J e₂) + p e₂ (J e₁) = 0

@[grind =] theorem isSkewPaired_iff {p : E →ₗ[R] F →ₗ[R] R} {J : E →ₗ[R] F} :
    IsSkewPaired p J ↔ ∀ e₁ e₂ : E, p e₁ (J e₂) + p e₂ (J e₁) = 0 := Iff.rfl

/-- An `R`-submodule `L ≤ E × F` is `p`-bond-isotropic if and only if its underlying set is
`p`-bond-isotropic. -/
theorem isBondIsotropicSubmodule_iff_isBondIsotropicSet {p : E →ₗ[R] F →ₗ[R] R}
    {L : Submodule R (E × F)} :
    IsBondIsotropicSubmodule p L ↔ IsBondIsotropicSet p (L : Set (E × F)) := by
  rw [isBondIsotropicSubmodule_iff, isBondIsotropicSet_iff, ← bondOrthogonalSubmodule_coe_submodule,
    ← SetLike.coe_subset_coe, coe_bondOrthogonalSubmodule]

/-- An `R`-submodule `L ≤ E × F` is a Dirac submodule with respect to `p` if and only if its
underlying set is a Dirac set with respect to `p`. -/
theorem isDiracSubmodule_iff_isDiracSet {p : E →ₗ[R] F →ₗ[R] R} {L : Submodule R (E × F)} :
    IsDiracSubmodule p L ↔ IsDiracSet p (L : Set (E × F)) := by
  rw [isDiracSubmodule_iff, isDiracSet_iff, ← bondOrthogonalSubmodule_coe_submodule,
    ← SetLike.coe_set_eq, coe_bondOrthogonalSubmodule, eq_comm]

/-- Automatic linearity of Dirac sets: for every subset `D ⊆ E × F` satisfying `IsDiracSet p D`,
there exists a unique `R`-submodule `L ≤ E × F` with underlying set `D`, and `L` satisfies
`IsDiracSubmodule p L`. -/
theorem existsUnique_submodule_of_isDiracSet {p : E →ₗ[R] F →ₗ[R] R} {D : Set (E × F)}
    (hD : IsDiracSet p D) :
    ∃! L : Submodule R (E × F), (L : Set (E × F)) = D ∧ IsDiracSubmodule p L := by
  refine ⟨bondOrthogonalSubmodule p D, ?_, ?_⟩
  · have hcoe : (bondOrthogonalSubmodule p D : Set (E × F)) = D := by
      rw [coe_bondOrthogonalSubmodule, ← isDiracSet_iff.mp hD]
    exact ⟨hcoe, isDiracSubmodule_iff_isDiracSet.mpr (hcoe.symm ▸ hD)⟩
  · rintro L ⟨hL, -⟩
    apply SetLike.coe_injective
    rw [hL, coe_bondOrthogonalSubmodule, ← isDiracSet_iff.mp hD]

/-- Characteristic-free power conservation `2 • p x.1 x.2 = 0` on any `p`-bond-isotropic set. -/
theorem IsBondIsotropicSet.two_smul_apply_eq_zero {p : E →ₗ[R] F →ₗ[R] R} {S : Set (E × F)}
    (hS : IsBondIsotropicSet p S) {x : E × F} (hx : x ∈ S) : (2 : R) • p x.1 x.2 = 0 := by
  rw [← bondPairing_self]
  exact isBondIsotropicSet_iff.mp hS hx x hx

/-- Power conservation `p x.1 x.2 = 0` on any `p`-bond-isotropic set when `2` is a unit in `R`. -/
theorem IsBondIsotropicSet.apply_eq_zero_of_isUnit_two {p : E →ₗ[R] F →ₗ[R] R} {S : Set (E × F)}
    (h2 : IsUnit (2 : R)) (hS : IsBondIsotropicSet p S) {x : E × F} (hx : x ∈ S) :
    p x.1 x.2 = 0 :=
  h2.isRegular.left (by simpa [smul_eq_mul] using hS.two_smul_apply_eq_zero hx)

/-- Power conservation `p x.1 x.2 = 0` on any Dirac set when `2` is a unit in `R`. -/
theorem IsDiracSet.apply_eq_zero_of_isUnit_two {p : E →ₗ[R] F →ₗ[R] R} {D : Set (E × F)}
    (h2 : IsUnit (2 : R)) (hD : IsDiracSet p D) {x : E × F} (hx : x ∈ D) : p x.1 x.2 = 0 :=
  hD.isBondIsotropicSet.apply_eq_zero_of_isUnit_two h2 hx

/-- Power conservation `p x.1 x.2 = 0` on any Dirac submodule when `2` is a unit in `R`. -/
theorem IsDiracSubmodule.apply_eq_zero_of_isUnit_two {p : E →ₗ[R] F →ₗ[R] R}
    {L : Submodule R (E × F)} (h2 : IsUnit (2 : R)) (hL : IsDiracSubmodule p L) {x : E × F}
    (hx : x ∈ L) : p x.1 x.2 = 0 :=
  (isDiracSubmodule_iff_isDiracSet.mp hL).apply_eq_zero_of_isUnit_two h2 hx

/-- Diagonal vanishing `p e (J e) = 0` for a `p`-skew-symmetric map `J` when `2` is a unit in
`R`. -/
theorem IsSkewPaired.apply_self_eq_zero_of_isUnit_two {p : E →ₗ[R] F →ₗ[R] R} {J : E →ₗ[R] F}
    (h2 : IsUnit (2 : R)) (hJ : IsSkewPaired p J) (e : E) : p e (J e) = 0 := by
  have hsum : (2 : R) * p e (J e) = 0 := by rw [two_mul]; exact isSkewPaired_iff.mp hJ e e
  exact h2.isRegular.left (by simpa using hsum)

section TorsionFree

variable [Module.IsTorsionFree ℕ R]

private lemma eq_zero_of_add_self_eq_zero {r : R} (hr : r + r = 0) : r = 0 := by
  have h2 : (2 : ℕ) • r = 0 := by rwa [two_nsmul]
  exact (smul_eq_zero.mp h2).resolve_left (by omega)

/-- Power conservation `p x.1 x.2 = 0` on any `p`-bond-isotropic set over an `ℕ`-torsion-free
commutative ring `R`. -/
theorem IsBondIsotropicSet.apply_eq_zero {p : E →ₗ[R] F →ₗ[R] R} {S : Set (E × F)}
    (hS : IsBondIsotropicSet p S) {x : E × F} (hx : x ∈ S) : p x.1 x.2 = 0 :=
  eq_zero_of_add_self_eq_zero
    (by simpa [bondPairing_apply] using isBondIsotropicSet_iff.mp hS hx x hx)

/-- Power conservation `p x.1 x.2 = 0` on any `p`-bond-isotropic submodule over an
`ℕ`-torsion-free commutative ring `R`. -/
theorem IsBondIsotropicSubmodule.apply_eq_zero {p : E →ₗ[R] F →ₗ[R] R}
    {L : Submodule R (E × F)} (hL : IsBondIsotropicSubmodule p L) {x : E × F} (hx : x ∈ L) :
    p x.1 x.2 = 0 :=
  (isBondIsotropicSubmodule_iff_isBondIsotropicSet.mp hL).apply_eq_zero hx

/-- Power conservation `p x.1 x.2 = 0` on any Dirac set over an `ℕ`-torsion-free commutative ring
`R`. -/
theorem IsDiracSet.apply_eq_zero {p : E →ₗ[R] F →ₗ[R] R} {D : Set (E × F)}
    (hD : IsDiracSet p D) {x : E × F} (hx : x ∈ D) : p x.1 x.2 = 0 :=
  hD.isBondIsotropicSet.apply_eq_zero hx

/-- Power conservation `p x.1 x.2 = 0` on any Dirac submodule over an `ℕ`-torsion-free
commutative ring `R`. -/
theorem IsDiracSubmodule.apply_eq_zero {p : E →ₗ[R] F →ₗ[R] R} {L : Submodule R (E × F)}
    (hL : IsDiracSubmodule p L) {x : E × F} (hx : x ∈ L) : p x.1 x.2 = 0 :=
  (isDiracSubmodule_iff_isDiracSet.mp hL).apply_eq_zero hx

/-- Diagonal vanishing `p e (J e) = 0` for any `p`-skew-symmetric linear map `J : E →ₗ[R] F` over
an `ℕ`-torsion-free commutative ring `R`. -/
theorem IsSkewPaired.apply_self_eq_zero {p : E →ₗ[R] F →ₗ[R] R} {J : E →ₗ[R] F}
    (hJ : IsSkewPaired p J) (e : E) : p e (J e) = 0 :=
  eq_zero_of_add_self_eq_zero (isSkewPaired_iff.mp hJ e e)

end TorsionFree

/-! ### Infinite-Dimensional Skew-Symmetric Operator Graph Criterion -/

/-- For any `R`-linear map `J : E →ₗ[R] F` (with no dimension or separation assumptions), the
operator graph `J.graph` is `p`-bond-isotropic if and only if `J` is `p`-skew-symmetric. -/
theorem isBondIsotropicSubmodule_graph_iff {p : E →ₗ[R] F →ₗ[R] R} {J : E →ₗ[R] F} :
    IsBondIsotropicSubmodule p J.graph ↔ IsSkewPaired p J := by
  rw [isBondIsotropicSubmodule_iff, isSkewPaired_iff]
  constructor
  · intro h e₁ e₂
    have he₂ : (e₂, J e₂) ∈ (bondPairing p).orthogonal J.graph := h (by simp)
    simpa [bondPairing_apply] using BilinForm.mem_orthogonal_iff.mp he₂ (e₁, J e₁) (by simp)
  · intro h x hx
    rw [BilinForm.mem_orthogonal_iff]
    intro y hy
    rw [mem_graph_iff] at hx hy
    simp only [bondPairing_apply, hx, hy]
    exact h y.1 x.1

/-- Set-level operator graph isotropy criterion: `{x : E × F | x.2 = J x.1}` is `p`-bond-isotropic
if and only if `J` is `p`-skew-symmetric. -/
theorem isBondIsotropicSet_graph_iff {p : E →ₗ[R] F →ₗ[R] R} {J : E →ₗ[R] F} :
    IsBondIsotropicSet p {x : E × F | x.2 = J x.1} ↔ IsSkewPaired p J :=
  (isBondIsotropicSubmodule_iff_isBondIsotropicSet (L := J.graph)).symm.trans
    isBondIsotropicSubmodule_graph_iff

/-- Infinite-dimensional skew-symmetric graph Dirac criterion: whenever `p` is right-separating
(with no finite-dimensionality assumption on `E` or `F`), `J.graph` is a Dirac submodule with
respect to `p` if and only if `J` is `p`-skew-symmetric. -/
theorem isDiracSubmodule_graph_iff {p : E →ₗ[R] F →ₗ[R] R} (hp : p.SeparatingRight)
    {J : E →ₗ[R] F} : IsDiracSubmodule p J.graph ↔ IsSkewPaired p J := by
  refine ⟨fun h ↦ isBondIsotropicSubmodule_graph_iff.mp h.isBondIsotropicSubmodule, fun hJ ↦ ?_⟩
  rw [isDiracSubmodule_iff]
  refine le_antisymm ?_ (isBondIsotropicSubmodule_graph_iff.mpr hJ)
  intro x hx
  rw [mem_graph_iff, ← sub_eq_zero]
  refine hp (x.2 - J x.1) fun e₂ ↦ ?_
  have horth : p e₂ x.2 + p x.1 (J e₂) = 0 := by
    simpa [bondPairing_apply] using BilinForm.mem_orthogonal_iff.mp hx (e₂, J e₂) (by simp)
  have hskew : p x.1 (J e₂) + p e₂ (J x.1) = 0 := isSkewPaired_iff.mp hJ x.1 e₂
  rw [map_sub, sub_eq_zero]
  exact add_left_cancel (a := p x.1 (J e₂)) (by rw [add_comm, horth, hskew])

/-- Set-level infinite-dimensional skew-symmetric graph Dirac criterion: whenever `p` is
right-separating, `{x : E × F | x.2 = J x.1}` is a Dirac set with respect to `p` if and only if
`J` is `p`-skew-symmetric. -/
theorem isDiracSet_graph_iff {p : E →ₗ[R] F →ₗ[R] R} (hp : p.SeparatingRight) {J : E →ₗ[R] F} :
    IsDiracSet p {x : E × F | x.2 = J x.1} ↔ IsSkewPaired p J :=
  (isDiracSubmodule_iff_isDiracSet (L := J.graph)).symm.trans (isDiracSubmodule_graph_iff hp)

end BondPairing

section Descriptor

variable {R E F G : Type*} [CommRing R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]

/-- Descriptor submodule `𝒟_{M, K} = {(e, f) ∈ E × F | M f = K e} = ker(M ∘ pr₂ - K ∘ pr₁)`
determined by `R`-linear maps `M : F →ₗ[R] G` and `K : E →ₗ[R] G`. -/
@[expose]
def descriptorSubmodule (M : F →ₗ[R] G) (K : E →ₗ[R] G) : Submodule R (E × F) :=
  _root_.LinearMap.ker (M.comp (_root_.LinearMap.snd R E F) - K.comp (_root_.LinearMap.fst R E F))

/-- Definitional expansion of `PaperLib.LinearMap.descriptorSubmodule`. -/
theorem descriptorSubmodule_def (M : F →ₗ[R] G) (K : E →ₗ[R] G) :
    descriptorSubmodule M K =
      _root_.LinearMap.ker
        (M.comp (_root_.LinearMap.snd R E F) - K.comp (_root_.LinearMap.fst R E F)) := rfl

@[simp, grind =]
theorem mem_descriptorSubmodule_iff {M : F →ₗ[R] G} {K : E →ₗ[R] G} {x : E × F} :
    x ∈ descriptorSubmodule M K ↔ M x.2 = K x.1 := by
  simp [descriptorSubmodule_def, sub_eq_zero]

/-- When `M : F ≃ₗ[R] G` is an `R`-linear isomorphism, `descriptorSubmodule M.toLinearMap K`
coincides with the operator graph `(M⁻¹ ∘ K).graph`. -/
theorem descriptorSubmodule_eq_graph (M : F ≃ₗ[R] G) (K : E →ₗ[R] G) :
    descriptorSubmodule M.toLinearMap K = (M.symm.toLinearMap.comp K).graph := by
  ext x
  simp only [mem_descriptorSubmodule_iff, LinearEquiv.coe_coe, mem_graph_iff, coe_comp,
    Function.comp_apply]
  exact ⟨fun h ↦ (M.symm_apply_eq.mpr h.symm).symm, fun h ↦ by rw [h, M.apply_symm_apply]⟩

end Descriptor

section SharpnessWitnesses

/-- On `ℝ × ℝ` equipped with standard multiplication `LinearMap.mul ℝ ℝ`, the identity graph
`(LinearMap.id : ℝ →ₗ[ℝ] ℝ).graph` is not bond-isotropic. -/
theorem not_isBondIsotropicSubmodule_graph_id_mul :
    ¬ IsBondIsotropicSubmodule (_root_.LinearMap.mul ℝ ℝ)
        (_root_.LinearMap.id : ℝ →ₗ[ℝ] ℝ).graph := by
  rw [isBondIsotropicSubmodule_graph_iff, isSkewPaired_iff]
  intro h; have h1 := h 1 1; norm_num at h1

/-- On `ℝ × ℝ` equipped with standard multiplication `LinearMap.mul ℝ ℝ`, the identity graph
`(LinearMap.id : ℝ →ₗ[ℝ] ℝ).graph` is not a Dirac submodule. -/
theorem not_isDiracSubmodule_graph_id_mul :
    ¬ IsDiracSubmodule (_root_.LinearMap.mul ℝ ℝ) (_root_.LinearMap.id : ℝ →ₗ[ℝ] ℝ).graph :=
  fun h ↦ not_isBondIsotropicSubmodule_graph_id_mul h.isBondIsotropicSubmodule

/-- `0 : ℝ →ₗ[ℝ] ℝ` is skew-paired with respect to the degenerate zero pairing on `ℝ`. -/
theorem isSkewPaired_zero_zero :
    IsSkewPaired (0 : _root_.LinearMap.BilinForm ℝ ℝ) (0 : ℝ →ₗ[ℝ] ℝ) := by
  rw [isSkewPaired_iff]; simp

/-- Under the degenerate zero pairing on `ℝ`, `(0 : ℝ →ₗ[ℝ] ℝ).graph` is bond-isotropic. -/
theorem isBondIsotropicSubmodule_zero_graph_zero :
    IsBondIsotropicSubmodule (0 : _root_.LinearMap.BilinForm ℝ ℝ) (0 : ℝ →ₗ[ℝ] ℝ).graph :=
  isBondIsotropicSubmodule_graph_iff.mpr isSkewPaired_zero_zero

/-- Under the degenerate zero pairing on `ℝ`, the bond orthogonal complement of
`(0 : ℝ →ₗ[ℝ] ℝ).graph` is the entire ambient module `⊤`. -/
theorem bondOrthogonalSubmodule_zero_graph_zero :
    (bondPairing (0 : _root_.LinearMap.BilinForm ℝ ℝ)).orthogonal (0 : ℝ →ₗ[ℝ] ℝ).graph = ⊤ := by
  ext x; simp

/-- Sharpness of right-separation in `PaperLib.LinearMap.isDiracSubmodule_graph_iff`: under the
degenerate zero pairing on `ℝ`, `0 : ℝ →ₗ[ℝ] ℝ` is skew-paired and its graph is bond-isotropic, yet
its graph is not a Dirac submodule. -/
theorem not_isDiracSubmodule_zero_graph_zero :
    ¬ IsDiracSubmodule (0 : _root_.LinearMap.BilinForm ℝ ℝ) (0 : ℝ →ₗ[ℝ] ℝ).graph := by
  rw [isDiracSubmodule_iff, bondOrthogonalSubmodule_zero_graph_zero]
  intro h; have hmem : ((0 : ℝ), (1 : ℝ)) ∈ (0 : ℝ →ₗ[ℝ] ℝ).graph := h ▸ Submodule.mem_top
  norm_num at hmem

end SharpnessWitnesses
end PaperLib.LinearMap

/-! ### Finite-Dimensional Symmetric Positive-Definite Mass Matrices and Descriptors -/

namespace PaperLib.Matrix

open _root_.Matrix

section MassPairing

variable {I : Type*} [Fintype I]

/-- Standard Euclidean dot-product bilinear pairing `(e, f) ↦ e ⬝ᵥ f` on `I → ℝ`, constructed
without a `[DecidableEq I]` hypothesis. -/
@[expose]
def dotPairing : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ where
  toFun e :=
    { toFun := dotProduct e, map_add' := dotProduct_add e,
      map_smul' := fun c f ↦ by simp [dotProduct_smul] }
  map_add' e₁ e₂ := _root_.LinearMap.ext fun f ↦ add_dotProduct e₁ e₂ f
  map_smul' c e := _root_.LinearMap.ext fun f ↦ by simp [smul_dotProduct]

/-- Definitional characterization of `PaperLib.Matrix.dotPairing`. -/
theorem dotPairing_def (e : I → ℝ) : (dotPairing e : (I → ℝ) → ℝ) = dotProduct e := rfl

@[simp, grind =] theorem dotPairing_apply (e f : I → ℝ) : dotPairing e f = e ⬝ᵥ f := rfl

/-- The Euclidean dot-product pairing `PaperLib.Matrix.dotPairing` on `I → ℝ` is
right-separating. -/
theorem separatingRight_dotPairing : (dotPairing (I := I)).SeparatingRight := by
  intro f hf
  have hall : ∀ i ∈ Finset.univ, f i * f i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (f i)).mp (hf f)
  ext i; exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

/-- Matrix-vector multiplication `f ↦ M *ᵥ f` as an `ℝ`-linear map `(I → ℝ) →ₗ[ℝ] (I → ℝ)`
constructed directly without a `[DecidableEq I]` hypothesis. -/
@[expose]
def mulVecLinearMap (M : _root_.Matrix I I ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun f := M *ᵥ f
  map_add' := mulVec_add M
  map_smul' c f := by simp [mulVec_smul]

/-- Definitional characterization of `PaperLib.Matrix.mulVecLinearMap`. -/
theorem mulVecLinearMap_def (M : _root_.Matrix I I ℝ) :
    (mulVecLinearMap M : (I → ℝ) → (I → ℝ)) = M.mulVec := rfl

@[simp, grind =] theorem mulVecLinearMap_apply (M : _root_.Matrix I I ℝ) (f : I → ℝ) :
    mulVecLinearMap M f = M *ᵥ f := rfl

/-- Mass-weighted bilinear pairing `p_M(e, f) = e ⬝ᵥ (M *ᵥ f)` on `I → ℝ`. -/
@[expose]
def massPairing (M : _root_.Matrix I I ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ :=
  dotPairing.compl₂ (mulVecLinearMap M)

/-- Definitional expansion of `PaperLib.Matrix.massPairing`. -/
theorem massPairing_def (M : _root_.Matrix I I ℝ) :
    massPairing M = dotPairing.compl₂ (mulVecLinearMap M) := rfl

@[simp, grind =] theorem massPairing_apply (M : _root_.Matrix I I ℝ) (e f : I → ℝ) :
    massPairing M e f = e ⬝ᵥ (M *ᵥ f) := rfl

private lemma skew_dotProduct_mulVec_iff_transpose_eq_neg (K : _root_.Matrix I I ℝ) :
    (∀ e₁ e₂ : I → ℝ, e₁ ⬝ᵥ (K *ᵥ e₂) + e₂ ⬝ᵥ (K *ᵥ e₁) = 0) ↔ Kᵀ = -K := by
  have hsum : ∀ e₁ e₂ : I → ℝ,
      e₁ ⬝ᵥ (K *ᵥ e₂) + e₂ ⬝ᵥ (K *ᵥ e₁) = e₁ ⬝ᵥ ((K + Kᵀ) *ᵥ e₂) := by
    intro e₁ e₂
    have htr : e₂ ⬝ᵥ (K *ᵥ e₁) = e₁ ⬝ᵥ (Kᵀ *ᵥ e₂) := by
      rw [dotProduct_comm, ← transpose_transpose K, mulVec_transpose, dotProduct_mulVec,
        transpose_transpose]
    rw [htr, ← dotProduct_add, ← add_mulVec]
  simp_rw [hsum]
  constructor
  · intro h
    classical
    have hzero : K + Kᵀ = 0 := _root_.Matrix.ext fun i j ↦ by
      simpa [mulVec_single] using h (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    exact add_eq_zero_iff_eq_neg.mp (by rwa [add_comm] at hzero)
  · intro hK e₁ e₂
    have hzero : K + Kᵀ = 0 := by rw [hK, add_neg_cancel]
    simp [hzero]

/-- When `M : Matrix I I ℝ` is symmetric positive definite, `PaperLib.Matrix.massPairing M` is
right-separating on `I → ℝ`. -/
theorem PosDef.separatingRight_massPairing {M : _root_.Matrix I I ℝ} (hM : M.PosDef) :
    (massPairing M).SeparatingRight := by
  intro f hf
  by_contra hne
  have hpos : 0 < f ⬝ᵥ (M *ᵥ f) := by simpa using hM.dotProduct_mulVec_pos hne
  exact hpos.ne' (hf f)

/-- When `M : Matrix I I ℝ` is symmetric positive definite, `PaperLib.Matrix.mulVecLinearMap M` is
bijective on `I → ℝ`. -/
theorem PosDef.bijective_mulVecLinearMap {M : _root_.Matrix I I ℝ} (hM : M.PosDef) :
    Function.Bijective (mulVecLinearMap M) := by
  have hinj : Function.Injective (mulVecLinearMap M) := hM.mulVec_injective
  classical
  exact ⟨hinj, _root_.LinearMap.injective_iff_surjective.mp hinj⟩

/-- For symmetric positive-definite `M : Matrix I I ℝ`, the descriptor submodule
`{(e, f) | M *ᵥ f = K *ᵥ e}` is a Dirac submodule under `PaperLib.Matrix.massPairing M` if and only
if `Kᵀ = -K`. -/
theorem PosDef.isDiracSubmodule_descriptor_iff_transpose_eq_neg {M : _root_.Matrix I I ℝ}
    (hM : M.PosDef) (K : _root_.Matrix I I ℝ) :
    PaperLib.LinearMap.IsDiracSubmodule (massPairing M)
        (PaperLib.LinearMap.descriptorSubmodule (mulVecLinearMap M) (mulVecLinearMap K)) ↔
      Kᵀ = -K := by
  let eM : (I → ℝ) ≃ₗ[ℝ] (I → ℝ) :=
    LinearEquiv.ofBijective (mulVecLinearMap M) (PosDef.bijective_mulVecLinearMap hM)
  have hdesc : PaperLib.LinearMap.descriptorSubmodule (mulVecLinearMap M) (mulVecLinearMap K) =
      (eM.symm.toLinearMap.comp (mulVecLinearMap K)).graph :=
    PaperLib.LinearMap.descriptorSubmodule_eq_graph eM (mulVecLinearMap K)
  have hMeM : ∀ v : I → ℝ, M *ᵥ eM.symm v = v := fun v ↦ eM.apply_symm_apply v
  rw [hdesc, PaperLib.LinearMap.isDiracSubmodule_graph_iff (PosDef.separatingRight_massPairing hM),
    PaperLib.LinearMap.isSkewPaired_iff]
  simp_rw [_root_.LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    mulVecLinearMap_apply, massPairing_apply, hMeM]
  exact skew_dotProduct_mulVec_iff_transpose_eq_neg K

/-- For symmetric positive-definite `M : Matrix I I ℝ`, the descriptor set
`{ef : (I → ℝ) × (I → ℝ) | M *ᵥ ef.2 = K *ᵥ ef.1}` is a Dirac set under
`PaperLib.Matrix.massPairing M` if and only if `Kᵀ = -K`. -/
theorem PosDef.isDiracSet_descriptor_iff_transpose_eq_neg {M : _root_.Matrix I I ℝ}
    (hM : M.PosDef) (K : _root_.Matrix I I ℝ) :
    PaperLib.LinearMap.IsDiracSet (massPairing M)
        {ef : (I → ℝ) × (I → ℝ) | M *ᵥ ef.2 = K *ᵥ ef.1} ↔
      Kᵀ = -K := by
  have hset : (PaperLib.LinearMap.descriptorSubmodule (mulVecLinearMap M) (mulVecLinearMap K) :
      Set ((I → ℝ) × (I → ℝ))) = {ef | M *ᵥ ef.2 = K *ᵥ ef.1} := by ext ef; simp
  rw [← hset, ← PaperLib.LinearMap.isDiracSubmodule_iff_isDiracSet]
  exact PosDef.isDiracSubmodule_descriptor_iff_transpose_eq_neg hM K

/-- Under `PaperLib.Matrix.dotPairing`, `(mulVecLinearMap K).graph` is a Dirac submodule on
`(I → ℝ) × (I → ℝ)` if and only if `Kᵀ = -K`. -/
theorem isDiracSubmodule_mulVec_graph_iff_transpose_eq_neg (K : _root_.Matrix I I ℝ) :
    PaperLib.LinearMap.IsDiracSubmodule dotPairing (mulVecLinearMap K).graph ↔ Kᵀ = -K := by
  rw [PaperLib.LinearMap.isDiracSubmodule_graph_iff separatingRight_dotPairing,
    PaperLib.LinearMap.isSkewPaired_iff]
  simp_rw [dotPairing_apply, mulVecLinearMap_apply]
  exact skew_dotProduct_mulVec_iff_transpose_eq_neg K

/-- Under `PaperLib.Matrix.dotPairing`, `{ef : (I → ℝ) × (I → ℝ) | ef.2 = K *ᵥ ef.1}` is a Dirac
set on `(I → ℝ) × (I → ℝ)` if and only if `Kᵀ = -K`. -/
theorem isDiracSet_mulVec_graph_iff_transpose_eq_neg (K : _root_.Matrix I I ℝ) :
    PaperLib.LinearMap.IsDiracSet dotPairing
        {ef : (I → ℝ) × (I → ℝ) | ef.2 = K *ᵥ ef.1} ↔ Kᵀ = -K :=
  (PaperLib.LinearMap.isDiracSubmodule_iff_isDiracSet
      (L := (mulVecLinearMap K).graph)).symm.trans
    (isDiracSubmodule_mulVec_graph_iff_transpose_eq_neg K)

end MassPairing

end PaperLib.Matrix

/-! ### Dual Separation: Algebraic Dual, Continuous Dual, and Real Inner Product -/

namespace PaperLib.Module.Dual

/-- Canonical evaluation bilinear pairing `(φ, v) ↦ φ v` between `Module.Dual R V` and `V`. -/
@[expose]
def pairing (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V] :
    _root_.Module.Dual R V →ₗ[R] V →ₗ[R] R := _root_.LinearMap.id

/-- Definitional expansion of `PaperLib.Module.Dual.pairing`. -/
theorem pairing_def (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V] :
    pairing R V = _root_.LinearMap.id := rfl

@[simp, grind =]
theorem pairing_apply {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (φ : _root_.Module.Dual R V) (v : V) : pairing R V φ v = φ v := rfl

/-- Over any field `K`, the evaluation pairing `PaperLib.Module.Dual.pairing K V` on
`(V →ₗ[K] K) × V` is right-separating without any finite-dimensionality assumption on `V`. -/
theorem separatingRight_pairing {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    (pairing K V).SeparatingRight :=
  _root_.LinearMap.SeparatingRight.id

end PaperLib.Module.Dual

namespace PaperLib.LinearMap

open _root_.LinearMap

/-- Hahn–Banach right-separation: for any real normed space `V`, the continuous evaluation pairing
`topDualPairing ℝ V : StrongDual ℝ V →ₗ[ℝ] V →ₗ[ℝ] ℝ` is right-separating. -/
theorem separatingRight_topDualPairing {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (topDualPairing ℝ V).SeparatingRight := by
  intro v hv
  by_contra hne
  obtain ⟨g, -, hgv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hne)
  have h0 : g v = 0 := hv g
  rw [h0] at hgv
  exact norm_ne_zero_iff.mpr hne hgv.symm

/-- For any real inner product space `H`, the inner product bilinear map `innerₗ H` is
right-separating. -/
theorem separatingRight_innerₗ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (innerₗ H).SeparatingRight :=
  fun f hf ↦ inner_self_eq_zero.mp (hf f)

end PaperLib.LinearMap

/-! ### Product Hilbert Block Couplings and Infinite-Dimensional Realizations -/

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section BlockOperators

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Bounded skew-coupled block operator `e ↦ WithLp.toLp 2 (-A e.snd, B e.fst)` on the `L²`
product space `WithLp 2 (H₁ × H₂)`. -/
@[expose]
noncomputable def skewBlockCLM (A : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂) :
    WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm :
      (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)).comp
    ((-A.comp (WithLp.sndL 2 ℝ H₁ H₂)).prod (B.comp (WithLp.fstL 2 ℝ H₁ H₂)))

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.skewBlockCLM`. -/
theorem skewBlockCLM_def (A : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂) :
    skewBlockCLM A B =
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm :
          (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)).comp
        ((-A.comp (WithLp.sndL 2 ℝ H₁ H₂)).prod (B.comp (WithLp.fstL 2 ℝ H₁ H₂))) := rfl

@[simp, grind =] theorem skewBlockCLM_apply (A : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂)
    (e : WithLp 2 (H₁ × H₂)) : skewBlockCLM A B e = WithLp.toLp 2 (-A e.snd, B e.fst) := rfl

@[grind =] theorem fst_skewBlockCLM (A : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂)
    (e : WithLp 2 (H₁ × H₂)) : (skewBlockCLM A B e).fst = -A e.snd := rfl

@[grind =] theorem snd_skewBlockCLM (A : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂)
    (e : WithLp 2 (H₁ × H₂)) : (skewBlockCLM A B e).snd = B e.fst := rfl

variable (H₁ H₂) in
/-- Direct-product inner-product bilinear pairing `(u, v) ↦ ⟪u.1, v.1⟫_ℝ + ⟪u.2, v.2⟫_ℝ` on
`H₁ × H₂`. -/
@[expose]
noncomputable def prodInnerPairing : (H₁ × H₂) →ₗ[ℝ] (H₁ × H₂) →ₗ[ℝ] ℝ :=
  (innerₗ H₁).compl₁₂ (_root_.LinearMap.fst ℝ H₁ H₂) (_root_.LinearMap.fst ℝ H₁ H₂) +
    (innerₗ H₂).compl₁₂ (_root_.LinearMap.snd ℝ H₁ H₂) (_root_.LinearMap.snd ℝ H₁ H₂)

variable (H₁ H₂) in
/-- Definitional expansion of `PaperLib.ContinuousLinearMap.prodInnerPairing`. -/
theorem prodInnerPairing_def :
    prodInnerPairing H₁ H₂ =
      (innerₗ H₁).compl₁₂ (_root_.LinearMap.fst ℝ H₁ H₂) (_root_.LinearMap.fst ℝ H₁ H₂) +
        (innerₗ H₂).compl₁₂ (_root_.LinearMap.snd ℝ H₁ H₂) (_root_.LinearMap.snd ℝ H₁ H₂) := rfl

@[simp, grind =] theorem prodInnerPairing_apply (u v : H₁ × H₂) :
    prodInnerPairing H₁ H₂ u v = ⟪u.1, v.1⟫ + ⟪u.2, v.2⟫ := rfl

/-- `PaperLib.ContinuousLinearMap.prodInnerPairing H₁ H₂` is right-separating on `H₁ × H₂`. -/
theorem separatingRight_prodInnerPairing : (prodInnerPairing H₁ H₂).SeparatingRight := by
  intro v hv
  ext
  · simpa using hv (v.1, 0)
  · simpa using hv (0, v.2)

/-- Bounded skew-coupled block operator `e ↦ (-A e.2, B e.1)` on `H₁ × H₂`. -/
@[expose]
def skewProdCLM (A : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂) : (H₁ × H₂) →L[ℝ] (H₁ × H₂) :=
  (-A.comp (_root_.ContinuousLinearMap.snd ℝ H₁ H₂)).prod
    (B.comp (_root_.ContinuousLinearMap.fst ℝ H₁ H₂))

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.skewProdCLM`. -/
theorem skewProdCLM_def (A : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂) :
    skewProdCLM A B =
      (-A.comp (_root_.ContinuousLinearMap.snd ℝ H₁ H₂)).prod
        (B.comp (_root_.ContinuousLinearMap.fst ℝ H₁ H₂)) := rfl

@[simp, grind =] theorem skewProdCLM_apply (A : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂) (e : H₁ × H₂) :
    skewProdCLM A B e = (-A e.2, B e.1) := rfl

end BlockOperators

section HilbertDualCouplings

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Dualized block operator `StrongDual ℝ (WithLp 2 (H₁ × H₂)) →L[ℝ] WithLp 2 (H₁ × H₂)` obtained
by precomposing `skewBlockCLM A B` with the inverse Riesz isomorphism of `WithLp 2 (H₁ × H₂)`. -/
@[expose]
noncomputable def skewDualBlockCLM (A : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂) :
    StrongDual ℝ (WithLp 2 (H₁ × H₂)) →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (skewBlockCLM A B).comp
    (InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂))).symm.toLinearIsometry.toContinuousLinearMap

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.skewDualBlockCLM`. -/
theorem skewDualBlockCLM_def (A : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂) :
    skewDualBlockCLM A B =
      (skewBlockCLM A B).comp
        (InnerProductSpace.toDual ℝ
          (WithLp 2 (H₁ × H₂))).symm.toLinearIsometry.toContinuousLinearMap := rfl

@[simp, grind =]
theorem skewDualBlockCLM_apply (A : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂)
    (ℓ : StrongDual ℝ (WithLp 2 (H₁ × H₂))) :
    skewDualBlockCLM A B ℓ =
      skewBlockCLM A B ((InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂))).symm ℓ) := rfl

variable (H₁ H₂) in
/-- Canonical Fréchet–Riesz continuous linear equivalence `(H₁ × H₂) ≃L[ℝ] StrongDual ℝ (H₁ × H₂)`
sending `(e₁, e₂)` to `(f₁, f₂) ↦ ⟪e₁, f₁⟫_ℝ + ⟪e₂, f₂⟫_ℝ`. -/
@[expose]
noncomputable def prodRieszCLE : (H₁ × H₂) ≃L[ℝ] StrongDual ℝ (H₁ × H₂) :=
  let eLp : (H₁ × H₂) ≃L[ℝ] WithLp 2 (H₁ × H₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm
  eLp.trans <|
    (InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂))).toContinuousLinearEquiv.trans <|
      eLp.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)

variable (H₁ H₂) in
/-- Definitional expansion of `PaperLib.ContinuousLinearMap.prodRieszCLE`. -/
theorem prodRieszCLE_def :
    prodRieszCLE H₁ H₂ =
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.trans <|
        (InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂))).toContinuousLinearEquiv.trans <|
          (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.symm.arrowCongr
            (ContinuousLinearEquiv.refl ℝ ℝ)) := rfl

@[simp, grind =] theorem prodRieszCLE_apply_apply (u v : H₁ × H₂) :
    prodRieszCLE H₁ H₂ u v = ⟪u.1, v.1⟫ + ⟪u.2, v.2⟫ := rfl

/-- Evaluating `prodInnerPairing H₁ H₂` at `(prodRieszCLE H₁ H₂).symm ℓ` recovers `ℓ`. -/
@[grind =]
theorem prodInnerPairing_prodRieszCLE_symm (ℓ : StrongDual ℝ (H₁ × H₂)) (v : H₁ × H₂) :
    prodInnerPairing H₁ H₂ ((prodRieszCLE H₁ H₂).symm ℓ) v = ℓ v := by
  rw [prodInnerPairing_apply, ← prodRieszCLE_apply_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Dualized block operator `StrongDual ℝ (H₁ × H₂) →L[ℝ] (H₁ × H₂)` obtained by precomposing
`skewProdCLM A B` with `(prodRieszCLE H₁ H₂).symm`. -/
@[expose]
noncomputable def skewProdDualCLM (A : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂) :
    StrongDual ℝ (H₁ × H₂) →L[ℝ] (H₁ × H₂) :=
  (skewProdCLM A B).comp (prodRieszCLE H₁ H₂).symm.toContinuousLinearMap

/-- Definitional expansion of `PaperLib.ContinuousLinearMap.skewProdDualCLM`. -/
theorem skewProdDualCLM_def (A : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂) :
    skewProdDualCLM A B = (skewProdCLM A B).comp (prodRieszCLE H₁ H₂).symm.toContinuousLinearMap :=
  rfl

@[simp, grind =]
theorem skewProdDualCLM_apply (A : H₂ →L[ℝ] H₁) (B : H₁ →L[ℝ] H₂)
    (ℓ : StrongDual ℝ (H₁ × H₂)) :
    skewProdDualCLM A B ℓ = skewProdCLM A B ((prodRieszCLE H₁ H₂).symm ℓ) := rfl

/-- When `B.adjoint = A`, `(skewProdCLM A B).toLinearMap` is skew-paired with respect to
`prodInnerPairing H₁ H₂`. -/
theorem isSkewPaired_skewProdCLM {A : H₂ →L[ℝ] H₁} {B : H₁ →L[ℝ] H₂} (hAB : B.adjoint = A) :
    PaperLib.LinearMap.IsSkewPaired (prodInnerPairing H₁ H₂) (skewProdCLM A B).toLinearMap := by
  rw [PaperLib.LinearMap.isSkewPaired_iff]
  intro u v
  subst hAB
  simp only [prodInnerPairing_apply, coe_coe, skewProdCLM_apply, inner_neg_right,
    adjoint_inner_right]
  rw [real_inner_comm (B u.1) v.2, real_inner_comm (B v.1) u.2]
  ring

/-- When `B.adjoint = A`, `(skewBlockCLM A B).toLinearMap` is skew-paired with respect to
`innerₗ (WithLp 2 (H₁ × H₂))`. -/
theorem isSkewPaired_skewBlockCLM {A : H₂ →L[ℝ] H₁} {B : H₁ →L[ℝ] H₂} (hAB : B.adjoint = A) :
    PaperLib.LinearMap.IsSkewPaired (innerₗ (WithLp 2 (H₁ × H₂)))
      (skewBlockCLM A B).toLinearMap := by
  rw [PaperLib.LinearMap.isSkewPaired_iff]
  intro u v
  simpa [innerₗ_apply_apply, WithLp.prod_inner_apply] using
    PaperLib.LinearMap.isSkewPaired_iff.mp (isSkewPaired_skewProdCLM hAB)
      (WithLp.ofLp u) (WithLp.ofLp v)

/-- When `B.adjoint = A`, `(skewDualBlockCLM A B).toLinearMap` is skew-paired with respect to
`topDualPairing ℝ (WithLp 2 (H₁ × H₂))`. -/
theorem isSkewPaired_skewDualBlockCLM {A : H₂ →L[ℝ] H₁} {B : H₁ →L[ℝ] H₂} (hAB : B.adjoint = A) :
    PaperLib.LinearMap.IsSkewPaired (topDualPairing ℝ (WithLp 2 (H₁ × H₂)))
      (skewDualBlockCLM A B).toLinearMap := by
  rw [PaperLib.LinearMap.isSkewPaired_iff]
  intro ℓ₁ ℓ₂
  simp only [topDualPairing_apply, coe_coe, skewDualBlockCLM_apply,
    ← InnerProductSpace.toDual_symm_apply]
  exact PaperLib.LinearMap.isSkewPaired_iff.mp (isSkewPaired_skewBlockCLM hAB)
    ((InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂))).symm ℓ₁)
    ((InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂))).symm ℓ₂)

/-- When `B.adjoint = A`, `(skewProdDualCLM A B).toLinearMap` is skew-paired with respect to
`topDualPairing ℝ (H₁ × H₂)`. -/
theorem isSkewPaired_skewProdDualCLM {A : H₂ →L[ℝ] H₁} {B : H₁ →L[ℝ] H₂} (hAB : B.adjoint = A) :
    PaperLib.LinearMap.IsSkewPaired (topDualPairing ℝ (H₁ × H₂))
      (skewProdDualCLM A B).toLinearMap := by
  rw [PaperLib.LinearMap.isSkewPaired_iff]
  intro ℓ₁ ℓ₂
  simp only [topDualPairing_apply, coe_coe, skewProdDualCLM_apply,
    ← prodInnerPairing_prodRieszCLE_symm]
  exact PaperLib.LinearMap.isSkewPaired_iff.mp (isSkewPaired_skewProdCLM hAB)
    ((prodRieszCLE H₁ H₂).symm ℓ₁) ((prodRieszCLE H₁ H₂).symm ℓ₂)

/-- When `B.adjoint = A`, the graph of `skewBlockCLM A B` is a Dirac submodule on
`WithLp 2 (H₁ × H₂) × WithLp 2 (H₁ × H₂)` under `innerₗ (WithLp 2 (H₁ × H₂))`. -/
theorem isDiracSubmodule_graph_skewBlockCLM {A : H₂ →L[ℝ] H₁} {B : H₁ →L[ℝ] H₂}
    (hAB : B.adjoint = A) :
    PaperLib.LinearMap.IsDiracSubmodule (innerₗ (WithLp 2 (H₁ × H₂)))
      (skewBlockCLM A B).toLinearMap.graph :=
  (PaperLib.LinearMap.isDiracSubmodule_graph_iff PaperLib.LinearMap.separatingRight_innerₗ).mpr
    (isSkewPaired_skewBlockCLM hAB)

/-- When `B.adjoint = A`, `{ef | ef.2 = skewBlockCLM A B ef.1}` is a Dirac set under
`innerₗ (WithLp 2 (H₁ × H₂))`. -/
theorem isDiracSet_graph_skewBlockCLM {A : H₂ →L[ℝ] H₁} {B : H₁ →L[ℝ] H₂} (hAB : B.adjoint = A) :
    PaperLib.LinearMap.IsDiracSet (innerₗ (WithLp 2 (H₁ × H₂)))
      {ef | ef.2 = skewBlockCLM A B ef.1} :=
  PaperLib.LinearMap.isDiracSubmodule_iff_isDiracSet.mp (isDiracSubmodule_graph_skewBlockCLM hAB)

/-- When `B.adjoint = A`, the graph of `skewDualBlockCLM A B` is a Dirac submodule under
`topDualPairing ℝ (WithLp 2 (H₁ × H₂))`. -/
theorem isDiracSubmodule_graph_skewDualBlockCLM {A : H₂ →L[ℝ] H₁} {B : H₁ →L[ℝ] H₂}
    (hAB : B.adjoint = A) :
    PaperLib.LinearMap.IsDiracSubmodule (topDualPairing ℝ (WithLp 2 (H₁ × H₂)))
      (skewDualBlockCLM A B).toLinearMap.graph :=
  (PaperLib.LinearMap.isDiracSubmodule_graph_iff
      PaperLib.LinearMap.separatingRight_topDualPairing).mpr
    (isSkewPaired_skewDualBlockCLM hAB)

/-- When `B.adjoint = A`, `{ef | ef.2 = skewDualBlockCLM A B ef.1}` is a Dirac set under
`topDualPairing ℝ (WithLp 2 (H₁ × H₂))`. -/
theorem isDiracSet_graph_skewDualBlockCLM {A : H₂ →L[ℝ] H₁} {B : H₁ →L[ℝ] H₂}
    (hAB : B.adjoint = A) :
    PaperLib.LinearMap.IsDiracSet (topDualPairing ℝ (WithLp 2 (H₁ × H₂)))
      {ef | ef.2 = skewDualBlockCLM A B ef.1} :=
  PaperLib.LinearMap.isDiracSubmodule_iff_isDiracSet.mp
    (isDiracSubmodule_graph_skewDualBlockCLM hAB)

/-- When `B.adjoint = A`, the graph of `skewProdCLM A B` is a Dirac submodule on
`(H₁ × H₂) × (H₁ × H₂)` under `prodInnerPairing H₁ H₂`. -/
theorem isDiracSubmodule_graph_skewProdCLM {A : H₂ →L[ℝ] H₁} {B : H₁ →L[ℝ] H₂}
    (hAB : B.adjoint = A) :
    PaperLib.LinearMap.IsDiracSubmodule (prodInnerPairing H₁ H₂)
      (skewProdCLM A B).toLinearMap.graph :=
  (PaperLib.LinearMap.isDiracSubmodule_graph_iff separatingRight_prodInnerPairing).mpr
    (isSkewPaired_skewProdCLM hAB)

/-- When `B.adjoint = A`, `{ef | ef.2 = skewProdCLM A B ef.1}` is a Dirac set under
`prodInnerPairing H₁ H₂`. -/
theorem isDiracSet_graph_skewProdCLM {A : H₂ →L[ℝ] H₁} {B : H₁ →L[ℝ] H₂} (hAB : B.adjoint = A) :
    PaperLib.LinearMap.IsDiracSet (prodInnerPairing H₁ H₂) {ef | ef.2 = skewProdCLM A B ef.1} :=
  PaperLib.LinearMap.isDiracSubmodule_iff_isDiracSet.mp (isDiracSubmodule_graph_skewProdCLM hAB)

/-- When `B.adjoint = A`, the graph of `skewProdDualCLM A B` is a Dirac submodule under
`topDualPairing ℝ (H₁ × H₂)`. -/
theorem isDiracSubmodule_graph_skewProdDualCLM {A : H₂ →L[ℝ] H₁} {B : H₁ →L[ℝ] H₂}
    (hAB : B.adjoint = A) :
    PaperLib.LinearMap.IsDiracSubmodule (topDualPairing ℝ (H₁ × H₂))
      (skewProdDualCLM A B).toLinearMap.graph :=
  (PaperLib.LinearMap.isDiracSubmodule_graph_iff
      PaperLib.LinearMap.separatingRight_topDualPairing).mpr
    (isSkewPaired_skewProdDualCLM hAB)

/-- When `B.adjoint = A`, `{ef | ef.2 = skewProdDualCLM A B ef.1}` is a Dirac set under
`topDualPairing ℝ (H₁ × H₂)`. -/
theorem isDiracSet_graph_skewProdDualCLM {A : H₂ →L[ℝ] H₁} {B : H₁ →L[ℝ] H₂}
    (hAB : B.adjoint = A) :
    PaperLib.LinearMap.IsDiracSet (topDualPairing ℝ (H₁ × H₂))
      {ef | ef.2 = skewProdDualCLM A B ef.1} :=
  PaperLib.LinearMap.isDiracSubmodule_iff_isDiracSet.mp
    (isDiracSubmodule_graph_skewProdDualCLM hAB)

end HilbertDualCouplings

/-! ### Infinite-Dimensional `ℓ²(ℕ; ℝ)` Witness -/

section LpWitness

/-- The real sequence Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_two : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have hortho : Orthonormal ℝ e := by
    refine ⟨fun n ↦ ?_, fun {i j} hij ↦ ?_⟩
    · dsimp [e]
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    · dsimp [e]
      rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hij, inner_zero_right]
  intro hfd
  exact Infinite.not_finite hortho.linearIndependent.finite

/-- Genuine infinite-dimensional Dirac submodule on `WithLp 2 (ℓ²(ℕ; ℝ) × ℓ²(ℕ; ℝ))` induced by
`A = B = ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`. -/
theorem isDiracSubmodule_graph_skewBlockCLM_lp_id :
    PaperLib.LinearMap.IsDiracSubmodule
      (innerₗ (WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)))
      (skewBlockCLM (_root_.ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
        (_root_.ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2))).toLinearMap.graph :=
  isDiracSubmodule_graph_skewBlockCLM _root_.ContinuousLinearMap.adjoint_id

/-- Genuine infinite-dimensional dualized Dirac submodule on `ℓ²(ℕ; ℝ) × ℓ²(ℕ; ℝ)` under
canonical continuous-dual evaluation `topDualPairing ℝ (ℓ²(ℕ; ℝ) × ℓ²(ℕ; ℝ))`. -/
theorem isDiracSubmodule_graph_skewProdDualCLM_lp_id :
    PaperLib.LinearMap.IsDiracSubmodule
      (topDualPairing ℝ (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2))
      (skewProdDualCLM (_root_.ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
        (_root_.ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2))).toLinearMap.graph :=
  isDiracSubmodule_graph_skewProdDualCLM _root_.ContinuousLinearMap.adjoint_id

end LpWitness

end PaperLib.ContinuousLinearMap

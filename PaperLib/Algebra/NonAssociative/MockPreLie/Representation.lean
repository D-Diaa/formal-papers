module

public import PaperLib.Algebra.NonAssociative.MockPreLie.MockLie
public import PaperLib.Algebra.NonAssociative.MockPreLie.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sub-Adjacent Mock-Lie Algebras, Representations, and Symplectic Constructions

Sub-adjacent mock-Lie algebra `(U, {·, ·}_c)` of a mock-pre-Lie algebra `(U, ·)`, coordinate-free
representations `(V; ρ, μ)`, semidirect products `U ⋉_{ρ, μ} V`, regular representations, dual
operator identities, symplectic mock-Lie algebras `(g, [·, ·], ω)` with compatible mock-pre-Lie
multiplications `ω(x · y, z) = ω(y, [x, z])`, and characteristic-free separation witnesses proved
under standard Lean axioms.

## Main declarations

- `LinearMap.IsMockPreLie.isMockLieBracket_subAdjacentBracket`,
  `LinearMap.IsMockPreLie.isMockLieRep_left`,
  `LinearMap.IsMockPreLie.isMockLieRep_neg_negDualAction_left`,
  `LinearMap.IsMockPreLie.isJacobiJordan_subAdjacent`: the sub-adjacent mock-Lie algebra
  `{x, y}_c = x · y + y · x`, left-multiplication representation of `g_c` on `g`, and bundled
  `IsJacobiJordan` bridge on `BilinAlg (subAdjacentBracket mul)`.
- `LinearMap.IsMockPreLieRep`, `LinearMap.IsMockPreLieRep.conj`,
  `LinearMap.semidirectMockPreLieMul`, `LinearMap.subAdjacentBracket_semidirectMockPreLieMul`,
  `LinearMap.isMockPreLie_semidirectMockPreLieMul_iff`,
  `LinearMap.IsMockPreLie.isMockPreLieRep_regular`: representations of mock-pre-Lie algebras,
  exact semidirect-product characterization on `U × V`, and the regular representation
  `(mul, mul.flip)`.
- `LinearMap.IsSymplecticMockLie`, `LinearMap.IsSymplecticMockLie.isMockPreLie_of_pairing`,
  `LinearMap.IsSymplecticMockLie.unique_mul_of_pairing`, `LinearMap.symplecticMockPreLieMul`,
  `LinearMap.IsSymplecticMockLie.isMockPreLie_symplecticMockPreLieMul`,
  `LinearMap.symplecticDualEquivOfSeparatingLeft`,
  `LinearMap.IsSymplecticMockLie.isMockPreLie_of_finiteDimensional`: symplectic mock-Lie algebras
  and the unique compatible mock-pre-Lie multiplication determined by `ω(x · y, z) = ω(y, [x, z])`.
- `LinearMap.isMockPreLieRep_regular_quadNilpMul`, `LinearMap.exists_not_isMockPreLieRep`,
  `LinearMap.exists_not_isSymplecticMockLie`: characteristic-free nontrivial and negative
  separation witnesses.
-/

public section

namespace LinearMap

/-! ### 1. Sub-Adjacent Mock-Lie Algebra and Left-Multiplication Representation -/

section SubAdjacent
variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- **Sub-adjacent mock-Lie algebra**: for any mock-pre-Lie multiplication `mul`, its symmetrized
bracket `subAdjacentBracket mul` (`{x, y}_c = x · y + y · x`) is a mock-Lie bracket. -/
theorem IsMockPreLie.isMockLieBracket_subAdjacentBracket {mul : U →ₗ[R] U →ₗ[R] U}
    (h : IsMockPreLie mul) : PaperLib.LinearMap.IsMockLieBracket (subAdjacentBracket mul) := by
  rw [PaperLib.LinearMap.isMockLieBracket_iff]
  refine ⟨subAdjacentBracket_symm mul, fun x y z ↦ ?_⟩
  have h1 := isMockPreLie_iff_add_eq_zero.mp h x y z
  have h2 := isMockPreLie_iff_add_eq_zero.mp h y z x
  have h3 := isMockPreLie_iff_add_eq_zero.mp h z x y
  simp only [cyclicSum_apply, subAdjacentBracket_apply]
  have htot :
      (mul (mul x y + mul y x) z + mul z (mul x y + mul y x)) +
          (mul (mul y z + mul z y) x + mul x (mul y z + mul z y)) +
          (mul (mul z x + mul x z) y + mul y (mul z x + mul x z)) =
        (mul (mul x y) z + mul x (mul y z) + mul (mul y x) z + mul y (mul x z)) +
          (mul (mul y z) x + mul y (mul z x) + mul (mul z y) x + mul z (mul y x)) +
          (mul (mul z x) y + mul z (mul x y) + mul (mul x z) y + mul x (mul z y)) := by
    simp only [map_add, LinearMap.add_apply]
    abel
  rw [htot, h1, h2, h3, zero_add, zero_add]

/-- Left multiplication `mul` (`x ↦ (y ↦ x · y)`) is a representation of the sub-adjacent
mock-Lie algebra `subAdjacentBracket mul` on `U`. -/
theorem IsMockPreLie.isMockLieRep_left {mul : U →ₗ[R] U →ₗ[R] U} (h : IsMockPreLie mul) :
    PaperLib.LinearMap.IsMockLieRep (subAdjacentBracket mul) mul := by
  rw [isMockLieRep_iff_apply]
  intro x y v
  simp only [subAdjacentBracket_apply, map_add, LinearMap.add_apply]
  exact eq_neg_of_add_eq_zero_left <| by
    have hadd := (isMockPreLie_iff_add_eq_zero.mp h) x y v
    rw [← hadd]
    abel

/-- Positive left-multiplication transpose `-negDualAction mul` is a representation of the
sub-adjacent mock-Lie algebra `subAdjacentBracket mul` on `Module.Dual R U`. -/
theorem IsMockPreLie.isMockLieRep_neg_negDualAction_left {mul : U →ₗ[R] U →ₗ[R] U}
    (h : IsMockPreLie mul) :
    PaperLib.LinearMap.IsMockLieRep (subAdjacentBracket mul) (-negDualAction mul) :=
  IsMockLieRep.neg_negDualAction h.isMockLieRep_left

/-- Every mock-pre-Lie multiplication `mul` makes `BilinAlg (subAdjacentBracket mul)` a
Jacobi–Jordan algebra. -/
theorem IsMockPreLie.isJacobiJordan_subAdjacent {mul : U →ₗ[R] U →ₗ[R] U}
    (h : IsMockPreLie mul) :
    @IsJacobiJordan (BilinAlg (subAdjacentBracket mul))
      (BilinAlg.nonUnitalNonAssocCommRing h.isMockLieBracket_subAdjacentBracket) :=
  IsMockLieBracket.isJacobiJordan_bilinAlg h.isMockLieBracket_subAdjacentBracket

end SubAdjacent

/-! ### 2. Representations of Mock-Pre-Lie Algebras, Semidirect Products, and Regular Action -/

section MockPreLieRep
variable {R U V W : Type*} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A representation of a mock-pre-Lie algebra `(U, mul)` on `V` is a pair `(ρ, μ)` of `R`-linear
maps `U →ₗ[R] Module.End R V` such that `ρ` is a representation of `subAdjacentBracket mul` and
`ρ x ∘ₗ μ y + μ y ∘ₗ ρ x = -(μ (mul x y) + μ y ∘ₗ μ x)` for all `x, y ∈ U`. -/
def IsMockPreLieRep (mul : U →ₗ[R] U →ₗ[R] U) (ρ μ : U →ₗ[R] Module.End R V) : Prop :=
  PaperLib.LinearMap.IsMockLieRep (subAdjacentBracket mul) ρ ∧
    ∀ x y : U, ρ x ∘ₗ μ y + μ y ∘ₗ ρ x = -(μ (mul x y) + μ y ∘ₗ μ x)

/-- Definitional unfolding of `LinearMap.IsMockPreLieRep`. -/
theorem isMockPreLieRep_def (mul : U →ₗ[R] U →ₗ[R] U) (ρ μ : U →ₗ[R] Module.End R V) :
    IsMockPreLieRep mul ρ μ =
      (PaperLib.LinearMap.IsMockLieRep (subAdjacentBracket mul) ρ ∧
        ∀ x y : U, ρ x ∘ₗ μ y + μ y ∘ₗ ρ x = -(μ (mul x y) + μ y ∘ₗ μ x)) := by rfl

/-- Pointwise characterization of `LinearMap.IsMockPreLieRep`. -/
@[simp, grind =] theorem isMockPreLieRep_iff {mul : U →ₗ[R] U →ₗ[R] U}
    {ρ μ : U →ₗ[R] Module.End R V} :
    IsMockPreLieRep mul ρ μ ↔
      PaperLib.LinearMap.IsMockLieRep (subAdjacentBracket mul) ρ ∧
        ∀ (x y : U) (v : V), ρ x (μ y v) + μ y (ρ x v) = -(μ (mul x y) v + μ y (μ x v)) := by
  rw [isMockPreLieRep_def]
  refine ⟨fun ⟨hρ, hμ⟩ ↦ ⟨hρ, fun x y v ↦ ?_⟩, fun ⟨hρ, hμ⟩ ↦ ⟨hρ, fun x y ↦ ?_⟩⟩
  · simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply] using
      LinearMap.congr_fun (hμ x y) v
  · exact LinearMap.ext fun v ↦ hμ x y v

/-- Projection to the sub-adjacent mock-Lie representation `ρ`. -/
theorem IsMockPreLieRep.isMockLieRep {mul : U →ₗ[R] U →ₗ[R] U}
    {ρ μ : U →ₗ[R] Module.End R V} (h : IsMockPreLieRep mul ρ μ) :
    PaperLib.LinearMap.IsMockLieRep (subAdjacentBracket mul) ρ := by
  rw [isMockPreLieRep_def] at h
  exact h.1

/-- Operator form of the mixed representation identity for `IsMockPreLieRep`. -/
theorem IsMockPreLieRep.map_mul {mul : U →ₗ[R] U →ₗ[R] U} {ρ μ : U →ₗ[R] Module.End R V}
    (h : IsMockPreLieRep mul ρ μ) (x y : U) :
    ρ x ∘ₗ μ y + μ y ∘ₗ ρ x = -(μ (mul x y) + μ y ∘ₗ μ x) := by
  rw [isMockPreLieRep_def] at h
  exact h.2 x y

/-- Elementwise form of the mixed representation identity for `IsMockPreLieRep`. -/
theorem IsMockPreLieRep.map_mul_apply {mul : U →ₗ[R] U →ₗ[R] U}
    {ρ μ : U →ₗ[R] Module.End R V} (h : IsMockPreLieRep mul ρ μ) (x y : U) (v : V) :
    ρ x (μ y v) + μ y (ρ x v) = -(μ (mul x y) v + μ y (μ x v)) :=
  (isMockPreLieRep_iff.mp h).2 x y v

/-- The zero pair `(0, 0)` is a representation of any bilinear multiplication `mul`. -/
theorem isMockPreLieRep_zero (mul : U →ₗ[R] U →ₗ[R] U) :
    IsMockPreLieRep mul (0 : U →ₗ[R] Module.End R V) 0 := by
  rw [isMockPreLieRep_def]
  exact ⟨isMockLieRep_zero _, fun _ _ ↦ by ext; simp⟩

/-- Conjugating a mock-pre-Lie representation along a linear equivalence `e : V ≃ₗ[R] W` yields a
mock-pre-Lie representation on `W`. -/
theorem IsMockPreLieRep.conj {mul : U →ₗ[R] U →ₗ[R] U} {ρ μ : U →ₗ[R] Module.End R V}
    (h : IsMockPreLieRep mul ρ μ) (e : V ≃ₗ[R] W) :
    IsMockPreLieRep mul (e.conj.toLinearMap ∘ₗ ρ) (e.conj.toLinearMap ∘ₗ μ) := by
  rw [isMockPreLieRep_def]
  refine ⟨IsMockLieRep.conj h.isMockLieRep e, fun x y ↦ ?_⟩
  ext w
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
    LinearEquiv.coe_coe, LinearEquiv.conj_apply, e.symm_apply_apply]
  rw [← map_add e, ← map_add e, ← map_neg e, h.map_mul_apply]

/-- Semidirect product bilinear multiplication `(x, u) · (y, v) = (x · y, ρ x v + μ y u)` on
`U × V`. -/
def semidirectMockPreLieMul (mul : U →ₗ[R] U →ₗ[R] U) (ρ μ : U →ₗ[R] Module.End R V) :
    (U × V) →ₗ[R] (U × V) →ₗ[R] (U × V) where
  toFun a :=
    { toFun := fun b ↦ (mul a.1 b.1, ρ a.1 b.2 + μ b.1 a.2)
      map_add' := fun _ _ ↦ Prod.ext (by simp)
        (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
      map_smul' := fun _ _ ↦ Prod.ext (by simp)
        (by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add]
          rfl) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp)
    (by
      simp only [coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, map_add]
      abel)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp)
    (by
      simp only [coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
        map_smul, smul_add]
      rfl)

/-- Definitional unfolding of `LinearMap.semidirectMockPreLieMul`. -/
theorem semidirectMockPreLieMul_def (mul : U →ₗ[R] U →ₗ[R] U)
    (ρ μ : U →ₗ[R] Module.End R V) (a b : U × V) :
    semidirectMockPreLieMul mul ρ μ a b = (mul a.1 b.1, ρ a.1 b.2 + μ b.1 a.2) := by rfl

@[simp, grind =] theorem semidirectMockPreLieMul_apply (mul : U →ₗ[R] U →ₗ[R] U)
    (ρ μ : U →ₗ[R] Module.End R V) (x y : U) (u v : V) :
    semidirectMockPreLieMul mul ρ μ (x, u) (y, v) = (mul x y, ρ x v + μ y u) := by rfl

/-- The sub-adjacent bracket of `semidirectMockPreLieMul mul ρ μ` equals the semidirect mock-Lie
bracket of `(subAdjacentBracket mul, ρ + μ)`. -/
theorem subAdjacentBracket_semidirectMockPreLieMul (mul : U →ₗ[R] U →ₗ[R] U)
    (ρ μ : U →ₗ[R] Module.End R V) :
    subAdjacentBracket (semidirectMockPreLieMul mul ρ μ) =
      semidirectMockLieBracket (subAdjacentBracket mul) (ρ + μ) := by
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ Prod.ext ?_ ?_
  · simp [subAdjacentBracket_apply, semidirectMockPreLieMul_def, semidirectMockLieBracket_def]
  · simp only [subAdjacentBracket_apply, Prod.snd_add, semidirectMockPreLieMul_def,
      semidirectMockLieBracket_def, LinearMap.add_apply]
    abel

/-- `LinearMap.inl` embeds `U` into `semidirectMockPreLieMul mul ρ μ` as a multiplication
homomorphism. -/
theorem isMulHom_inl_semidirect (mul : U →ₗ[R] U →ₗ[R] U) (ρ μ : U →ₗ[R] Module.End R V) :
    IsMulHom mul (semidirectMockPreLieMul mul ρ μ) (LinearMap.inl R U V) := by
  rw [isMulHom_iff]
  intro _ _
  simp

/-- **Semidirect product characterization**: for a mock-pre-Lie algebra `(U, mul)`, `(V; ρ, μ)`
is a representation of `(U, mul)` if and only if `semidirectMockPreLieMul mul ρ μ` makes `U × V`
a mock-pre-Lie algebra. -/
theorem isMockPreLie_semidirectMockPreLieMul_iff {mul : U →ₗ[R] U →ₗ[R] U}
    (h : IsMockPreLie mul) (ρ μ : U →ₗ[R] Module.End R V) :
    IsMockPreLie (semidirectMockPreLieMul mul ρ μ) ↔ IsMockPreLieRep mul ρ μ := by
  rw [isMockPreLie_iff, isMockPreLieRep_iff]
  refine ⟨fun hs ↦ ⟨?_, fun x y v ↦ ?_⟩, fun ⟨hρ, hμ⟩ a b c ↦ ?_⟩
  · rw [isMockLieRep_iff_apply]
    intro x y v
    have h2 := congrArg Prod.snd (hs (x, 0) (y, 0) (0, v))
    simp only [semidirectMockPreLieMul_apply, map_zero, add_zero, Prod.snd_add,
      Prod.snd_neg] at h2
    simp only [subAdjacentBracket_apply, map_add, LinearMap.add_apply]
    exact eq_neg_of_add_eq_zero_left <| by
      rw [eq_neg_iff_add_eq_zero] at h2
      rw [← h2]
      abel
  · have h2 := congrArg Prod.snd (hs (x, 0) (0, v) (y, 0))
    simp only [semidirectMockPreLieMul_apply, map_zero, LinearMap.zero_apply,
      add_zero, zero_add, Prod.snd_add, Prod.snd_neg] at h2
    exact eq_neg_of_add_eq_zero_left <| by
      rw [eq_neg_iff_add_eq_zero] at h2
      rw [← h2]
      abel
  · refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_neg, semidirectMockPreLieMul_def]
      exact isMockPreLie_iff.mp h a.1 b.1 c.1
    · have h1 := (isMockLieRep_iff_apply.mp hρ) a.1 b.1 c.2
      have h2 := hμ a.1 c.1 b.2
      have h3 := hμ b.1 c.1 a.2
      simp only [subAdjacentBracket_apply, map_add, LinearMap.add_apply] at h1
      simp only [Prod.snd_add, Prod.snd_neg, semidirectMockPreLieMul_def, map_add]
      rw [eq_neg_iff_add_eq_zero]
      rw [eq_neg_iff_add_eq_zero] at h1 h2 h3
      have hsum :
          (ρ (mul a.1 b.1) c.2 + ρ (mul b.1 a.1) c.2 + ρ a.1 (ρ b.1 c.2) + ρ b.1 (ρ a.1 c.2)) +
            (ρ a.1 (μ c.1 b.2) + μ c.1 (ρ a.1 b.2) + μ (mul a.1 c.1) b.2 + μ c.1 (μ a.1 b.2)) +
            (ρ b.1 (μ c.1 a.2) + μ c.1 (ρ b.1 a.2) + μ (mul b.1 c.1) a.2 + μ c.1 (μ b.1 a.2)) =
            0 := by
        have ha1 : ρ (mul a.1 b.1) c.2 + ρ (mul b.1 a.1) c.2 +
            ρ a.1 (ρ b.1 c.2) + ρ b.1 (ρ a.1 c.2) = 0 := by rw [← h1]; abel
        have ha2 : ρ a.1 (μ c.1 b.2) + μ c.1 (ρ a.1 b.2) +
            μ (mul a.1 c.1) b.2 + μ c.1 (μ a.1 b.2) = 0 := by rw [← h2]; abel
        have ha3 : ρ b.1 (μ c.1 a.2) + μ c.1 (ρ b.1 a.2) +
            μ (mul b.1 c.1) a.2 + μ c.1 (μ b.1 a.2) = 0 := by rw [← h3]; abel
        rw [ha1, ha2, ha3, zero_add, zero_add]
      rw [← hsum]
      abel

/-- Constructing the semidirect product mock-pre-Lie multiplication from a mock-pre-Lie algebra and
representation. -/
theorem IsMockPreLie.semidirectMockPreLieMul {mul : U →ₗ[R] U →ₗ[R] U} (h : IsMockPreLie mul)
    {ρ μ : U →ₗ[R] Module.End R V} (hrep : IsMockPreLieRep mul ρ μ) :
    IsMockPreLie (semidirectMockPreLieMul mul ρ μ) :=
  (isMockPreLie_semidirectMockPreLieMul_iff h ρ μ).mpr hrep

/-- Algebraic identity `-negDualAction f - negDualAction g = dualTransposeAction (f + g)`. -/
theorem neg_negDualAction_sub_negDualAction_eq (f g : U →ₗ[R] Module.End R V) :
    -negDualAction f - negDualAction g = dualTransposeAction (f + g) := by
  rw [negDualAction_def, negDualAction_def, dualTransposeAction_add]
  abel

/-- Algebraic identity `-negDualAction f - negDualAction g = -negDualAction (f + g)`. -/
theorem neg_negDualAction_sub_negDualAction_eq_neg (f g : U →ₗ[R] Module.End R V) :
    -negDualAction f - negDualAction g = -negDualAction (f + g) := by
  rw [neg_negDualAction_sub_negDualAction_eq, neg_negDualAction_eq]

/-- **Regular representation**: for a mock-pre-Lie algebra `(U, mul)`, `(U; mul, mul.flip)`
(i.e. `(U; L, R)`) is a representation of `(U, mul)` on itself. -/
theorem IsMockPreLie.isMockPreLieRep_regular {mul : U →ₗ[R] U →ₗ[R] U} (h : IsMockPreLie mul) :
    IsMockPreLieRep mul mul mul.flip := by
  rw [isMockPreLieRep_iff]
  refine ⟨h.isMockLieRep_left, fun x y v ↦ ?_⟩
  simp only [LinearMap.flip_apply]
  have hadd := (isMockPreLie_iff_add_eq_zero.mp h) x v y
  exact eq_neg_of_add_eq_zero_left <| by rw [← hadd]; abel

end MockPreLieRep

/-! ### 3. Symplectic Mock-Lie Algebras and Compatible Mock-Pre-Lie Multiplications -/

section SymplecticMockLie
variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

private lemma eq_of_separatingLeft {ω : g →ₗ[R] g →ₗ[R] R} (hsep : ω.SeparatingLeft)
    {u v : g} (h : ∀ z : g, ω u z = ω v z) : u = v :=
  sub_eq_zero.mp <| hsep (u - v) fun z ↦ by simp [map_sub, h z]

/-- A *symplectic mock-Lie algebra* `(g, bracket, ω)` consists of a mock-Lie bracket `bracket` and
a left-separating skew-symmetric bilinear form `ω` satisfying the cyclic 2-cocycle condition
`ω (bracket x y) z + ω (bracket y z) x + ω (bracket z x) y = 0`. -/
def IsSymplecticMockLie (bracket : g →ₗ[R] g →ₗ[R] g) (ω : g →ₗ[R] g →ₗ[R] R) : Prop :=
  PaperLib.LinearMap.IsMockLieBracket bracket ∧ ω.SeparatingLeft ∧ (∀ x y : g, ω x y = -ω y x) ∧
    ∀ x y z : g, ω (bracket x y) z + ω (bracket y z) x + ω (bracket z x) y = 0

/-- Definitional unfolding of `LinearMap.IsSymplecticMockLie`. -/
theorem isSymplecticMockLie_def (bracket : g →ₗ[R] g →ₗ[R] g) (ω : g →ₗ[R] g →ₗ[R] R) :
    IsSymplecticMockLie bracket ω =
      (PaperLib.LinearMap.IsMockLieBracket bracket ∧ ω.SeparatingLeft ∧
        (∀ x y : g, ω x y = -ω y x) ∧
        ∀ x y z : g, ω (bracket x y) z + ω (bracket y z) x + ω (bracket z x) y = 0) := by rfl

/-- Equational characterization of `LinearMap.IsSymplecticMockLie`. -/
@[simp, grind =] theorem isSymplecticMockLie_iff {bracket : g →ₗ[R] g →ₗ[R] g}
    {ω : g →ₗ[R] g →ₗ[R] R} :
    IsSymplecticMockLie bracket ω ↔
      PaperLib.LinearMap.IsMockLieBracket bracket ∧ ω.SeparatingLeft ∧
        (∀ x y : g, ω x y = -ω y x) ∧
        ∀ x y z : g, ω (bracket x y) z + ω (bracket y z) x + ω (bracket z x) y = 0 := by rfl

/-- Projection to `PaperLib.LinearMap.IsMockLieBracket bracket` from `IsSymplecticMockLie`. -/
theorem IsSymplecticMockLie.isMockLieBracket {bracket : g →ₗ[R] g →ₗ[R] g}
    {ω : g →ₗ[R] g →ₗ[R] R} (h : IsSymplecticMockLie bracket ω) :
    PaperLib.LinearMap.IsMockLieBracket bracket :=
  (isSymplecticMockLie_iff.mp h).1

/-- Left nondegeneracy of the symplectic form `ω`. -/
theorem IsSymplecticMockLie.separatingLeft {bracket : g →ₗ[R] g →ₗ[R] g}
    {ω : g →ₗ[R] g →ₗ[R] R} (h : IsSymplecticMockLie bracket ω) : ω.SeparatingLeft :=
  (isSymplecticMockLie_iff.mp h).2.1

/-- Skew-symmetry `ω x y = -ω y x` of the symplectic form. -/
theorem IsSymplecticMockLie.skew {bracket : g →ₗ[R] g →ₗ[R] g} {ω : g →ₗ[R] g →ₗ[R] R}
    (h : IsSymplecticMockLie bracket ω) (x y : g) : ω x y = -ω y x :=
  (isSymplecticMockLie_iff.mp h).2.2.1 x y

/-- Cyclic 2-cocycle condition for a symplectic mock-Lie algebra. -/
theorem IsSymplecticMockLie.cocycle {bracket : g →ₗ[R] g →ₗ[R] g} {ω : g →ₗ[R] g →ₗ[R] R}
    (h : IsSymplecticMockLie bracket ω) (x y z : g) :
    ω (bracket x y) z + ω (bracket y z) x + ω (bracket z x) y = 0 :=
  (isSymplecticMockLie_iff.mp h).2.2.2 x y z

/-- If `(g, bracket, ω)` is a symplectic mock-Lie algebra and an `R`-bilinear product `mul`
satisfies `ω (mul x y) z = ω y (bracket x z)` for all `x, y, z ∈ g`, then `subAdjacentBracket mul =
bracket` and `mul` is a mock-pre-Lie multiplication. -/
theorem IsSymplecticMockLie.isMockPreLie_of_pairing
    {bracket mul : g →ₗ[R] g →ₗ[R] g} {ω : g →ₗ[R] g →ₗ[R] R}
    (h : IsSymplecticMockLie bracket ω)
    (hmul : ∀ x y z : g, ω (mul x y) z = ω y (bracket x z)) :
    subAdjacentBracket mul = bracket ∧ IsMockPreLie mul := by
  have hsub : subAdjacentBracket mul = bracket := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ eq_of_separatingLeft h.separatingLeft ?_
    intro z
    rw [subAdjacentBracket_apply, map_add, LinearMap.add_apply, hmul x y z, hmul y x z,
      h.skew y (bracket x z), h.skew x (bracket y z), h.isMockLieBracket.comm x z]
    have hcoc := h.cocycle x y z
    exact eq_of_sub_eq_zero <| by rw [← neg_zero, ← hcoc]; abel
  refine ⟨hsub, ?_⟩
  rw [isMockPreLie_def]
  intro x y z
  refine eq_of_separatingLeft h.separatingLeft fun w ↦ ?_
  have hm : antiAssociator mul x y z + antiAssociator mul y x z =
      mul (bracket x y) z + (mul x (mul y z) + mul y (mul x z)) := by
    simp only [antiAssociator_apply, ← hsub, subAdjacentBracket_apply, map_add,
      LinearMap.add_apply]
    abel
  have hw : ω (antiAssociator mul x y z + antiAssociator mul y x z) w = 0 := by
    rw [hm, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
      hmul (bracket x y) z w, hmul x (mul y z) w, hmul y (mul x z) w,
      hmul y z (bracket x w), hmul x z (bracket y w)]
    have hjac := IsMockLieBracket.jacobi_right h.isMockLieBracket x y w
    have hjac' : bracket (bracket x y) w + (bracket y (bracket x w) +
        bracket x (bracket y w)) = 0 := by
      rw [h.isMockLieBracket.comm (bracket x y) w, h.isMockLieBracket.comm x w, ← hjac]; abel
    rw [← map_add (ω z), ← map_add (ω z), hjac', map_zero]
  rw [map_add, LinearMap.add_apply] at hw
  rw [map_neg, LinearMap.neg_apply]
  exact eq_neg_of_add_eq_zero_left hw

/-- Uniqueness of the compatible bilinear multiplication satisfying
`ω (mul x y) z = ω y (bracket x z)` on a symplectic mock-Lie algebra `(g, bracket, ω)`. -/
theorem IsSymplecticMockLie.unique_mul_of_pairing {bracket mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {ω : g →ₗ[R] g →ₗ[R] R} (h : IsSymplecticMockLie bracket ω)
    (h₁ : ∀ x y z : g, ω (mul₁ x y) z = ω y (bracket x z))
    (h₂ : ∀ x y z : g, ω (mul₂ x y) z = ω y (bracket x z)) :
    mul₁ = mul₂ :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ eq_of_separatingLeft h.separatingLeft fun z ↦
    (h₁ x y z).trans (h₂ x y z).symm

/-- Explicit compatible bilinear multiplication induced by a dual equivalence
`e : g ≃ₗ[R] Module.Dual R g` and bracket `bracket` via
`e (symplecticMockPreLieMul e bracket x y) z = e y (bracket x z)`. -/
def symplecticMockPreLieMul (e : g ≃ₗ[R] Module.Dual R g)
    (bracket : g →ₗ[R] g →ₗ[R] g) : g →ₗ[R] g →ₗ[R] g where
  toFun x :=
    { toFun := fun y ↦ e.symm ((bracket x).dualMap (e y))
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← LinearEquiv.map_add]
    exact congrArg e.symm <| LinearMap.ext fun z ↦ by simp [map_add]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [← LinearEquiv.map_smul]
    exact congrArg e.symm <| LinearMap.ext fun z ↦ by simp [map_smul]

/-- Definitional unfolding of `LinearMap.symplecticMockPreLieMul`. -/
theorem symplecticMockPreLieMul_def (e : g ≃ₗ[R] Module.Dual R g)
    (bracket : g →ₗ[R] g →ₗ[R] g) (x y : g) :
    symplecticMockPreLieMul e bracket x y = e.symm ((bracket x).dualMap (e y)) := by rfl

@[simp, grind =] theorem apply_symplecticMockPreLieMul (e : g ≃ₗ[R] Module.Dual R g)
    (bracket : g →ₗ[R] g →ₗ[R] g) (x y z : g) :
    e (symplecticMockPreLieMul e bracket x y) z = e y (bracket x z) := by
  simp [symplecticMockPreLieMul_def]

/-- For a strongly nondegenerate symplectic mock-Lie algebra `(g, bracket, ω)` represented by `e`,
`symplecticMockPreLieMul e bracket` is a mock-pre-Lie multiplication with sub-adjacent bracket
`bracket`. -/
theorem IsSymplecticMockLie.isMockPreLie_symplecticMockPreLieMul
    (e : g ≃ₗ[R] Module.Dual R g) {bracket : g →ₗ[R] g →ₗ[R] g} {ω : g →ₗ[R] g →ₗ[R] R}
    (he : ∀ x y : g, ω x y = e x y) (h : IsSymplecticMockLie bracket ω) :
    subAdjacentBracket (symplecticMockPreLieMul e bracket) = bracket ∧
      IsMockPreLie (symplecticMockPreLieMul e bracket) :=
  h.isMockPreLie_of_pairing fun x y z ↦ by
    rw [he, apply_symplecticMockPreLieMul, ← he]

end SymplecticMockLie

section FiniteFieldSymplectic
variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g] [FiniteDimensional K g]

/-- Over a field `K` on a finite-dimensional space `g`, any left-separating bilinear form `ω`
induces a linear equivalence `g ≃ₗ[K] Module.Dual K g`. -/
noncomputable def symplecticDualEquivOfSeparatingLeft {ω : g →ₗ[K] g →ₗ[K] K}
    (hsep : ω.SeparatingLeft) : g ≃ₗ[K] Module.Dual K g :=
  ω.linearEquivOfInjective
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hsep))
    Subspace.dual_finrank_eq.symm

/-- Definitional unfolding of `LinearMap.symplecticDualEquivOfSeparatingLeft`. -/
theorem symplecticDualEquivOfSeparatingLeft_def {ω : g →ₗ[K] g →ₗ[K] K}
    (hsep : ω.SeparatingLeft) :
    symplecticDualEquivOfSeparatingLeft hsep =
      ω.linearEquivOfInjective
        (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hsep))
        Subspace.dual_finrank_eq.symm := by rfl

@[simp, grind =] theorem symplecticDualEquivOfSeparatingLeft_apply {ω : g →ₗ[K] g →ₗ[K] K}
    (hsep : ω.SeparatingLeft) (x y : g) :
    symplecticDualEquivOfSeparatingLeft hsep x y = ω x y := by rfl

/-- Every finite-dimensional symplectic mock-Lie algebra `(g, bracket, ω)` over a field `K` carries
the canonical compatible mock-pre-Lie multiplication
`symplecticMockPreLieMul (symplecticDualEquivOfSeparatingLeft h.separatingLeft) bracket` whose
sub-adjacent bracket recovers `bracket`. -/
theorem IsSymplecticMockLie.isMockPreLie_of_finiteDimensional
    {bracket : g →ₗ[K] g →ₗ[K] g} {ω : g →ₗ[K] g →ₗ[K] K}
    (h : IsSymplecticMockLie bracket ω) :
    subAdjacentBracket
        (symplecticMockPreLieMul (symplecticDualEquivOfSeparatingLeft h.separatingLeft) bracket) =
      bracket ∧
      IsMockPreLie
        (symplecticMockPreLieMul (symplecticDualEquivOfSeparatingLeft h.separatingLeft) bracket) :=
  h.isMockPreLie_symplecticMockPreLieMul (symplecticDualEquivOfSeparatingLeft h.separatingLeft)
    fun _ _ ↦ (symplecticDualEquivOfSeparatingLeft_apply h.separatingLeft _ _).symm

end FiniteFieldSymplectic

/-! ### 4. Characteristic-Free Separation Witnesses -/

section Witnesses
variable (R : Type*) [CommRing R]

/-- On `quadNilpMul R` (`Fin 2 → R`), the regular representation `(mul, mul.flip)` is a
nontrivial mock-pre-Lie representation over every commutative ring `R`. -/
theorem isMockPreLieRep_regular_quadNilpMul :
    IsMockPreLieRep (quadNilpMul R) (quadNilpMul R) (quadNilpMul R).flip :=
  (isMockPreLie_quadNilpMul R).isMockPreLieRep_regular

/-- Over any nontrivial commutative ring `R`, `μ x v = (x₀ * v₀, 0)` paired with `ρ = 0` fails
`IsMockPreLieRep (quadNilpMul R)`, separating linear endomorphism families from mock-pre-Lie
representations in every characteristic. -/
theorem exists_not_isMockPreLieRep [Nontrivial R] :
    ∃ (ρ μ : (Fin 2 → R) →ₗ[R] Module.End R (Fin 2 → R)),
      ¬ IsMockPreLieRep (quadNilpMul R) ρ μ := by
  let μ : (Fin 2 → R) →ₗ[R] Module.End R (Fin 2 → R) :=
    { toFun := fun x ↦
        { toFun := fun v i ↦ if i = 0 then x 0 * v 0 else 0
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
      map_add' := fun _ _ ↦ by ext v i; fin_cases i <;> simp [add_mul]
      map_smul' := fun _ _ ↦ by ext v i; fin_cases i <;> simp [mul_assoc] }
  refine ⟨0, μ, fun h ↦ ?_⟩
  let e₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  have h0 := congrFun (h.map_mul_apply e₀ e₀ e₀) 0
  simp [μ, e₀] at h0

/-- Over any nontrivial commutative ring `R`, the standard skew-symmetric bilinear form
`ω(x, y) = x₀ y₁ - x₁ y₀` on `Fin 2 → R` together with `nonMockLieBracket R` fails
`IsSymplecticMockLie`. -/
theorem exists_not_isSymplecticMockLie [Nontrivial R] :
    ∃ (bracket : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R))
      (ω : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] R),
      ¬ IsSymplecticMockLie bracket ω := by
  let ω : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] R :=
    { toFun := fun x ↦
        { toFun := fun y ↦ x 0 * y 1 - x 1 * y 0
          map_add' := fun _ _ ↦ by simp [mul_add]; ring
          map_smul' := fun _ _ ↦ by simp [mul_left_comm]; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_assoc]; ring }
  refine ⟨nonMockLieBracket R, ω, fun h ↦ ?_⟩
  let e₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → R := fun i ↦ if i = 1 then 1 else 0
  have hcoc := h.cocycle e₀ e₀ e₁
  simp [ω, nonMockLieBracket_apply, e₀, e₁] at hcoc

end Witnesses
end LinearMap

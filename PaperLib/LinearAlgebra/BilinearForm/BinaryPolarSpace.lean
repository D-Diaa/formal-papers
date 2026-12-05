module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.AlgebraicGeometry.ThetaFunction.Characteristic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Binary Symplectic Polar Spaces and Quadratic Refinements

Linear-algebraic theory of alternating bilinear forms and quadratic refinements over `ZMod 2`,
proved strictly under standard Lean axioms:

1. **Standard Binary Symplectic Space (`stdBinarySymplecticForm`)**: nondegenerate alternating
   `BilinForm (ZMod 2)` of rank `2 * n` classifying finite-dimensional binary symplectic spaces.
2. **Quadratic Refinements (`IsModTwoRefinement`) and Orthogonally Additive Maps
   (`IsOrthoAdditive`)**: affine torsor structure, linear restrictions on isotropic subspaces, and
   decomposition `g v = α v + c * q₀ v` (unique when `V` is nontrivial).
3. **Witt Index (`refinementWittIndex`), Arf Canonical Forms, and Zero-Locus Counts**: isometric
   classification into `AlgebraicGeometry.arfInvariant n` (Witt index `n`, zero locus
   `2 ^ (2 * n - 1) + 2 ^ (n - 1)`) and `stdEllipticRefinement n` (Witt index `n - 1`, zero locus
   `2 ^ (2 * n - 1) - 2 ^ (n - 1)`), with hyperplane kernels on every Lagrangian.
-/

public section

namespace LinearMap

namespace BilinForm

open scoped BigOperators
open PaperLib.LinearMap.BilinForm

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl

private lemma zmod2_two : (2 : ZMod 2) = 0 := rfl

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

private lemma zmod2_add_eq_zero_iff {x y : ZMod 2} : x + y = 0 ↔ x = y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide

private lemma zmod2_vec_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by rw [← one_smul (ZMod 2) x, ← add_smul, zmod2_add_self, zero_smul]

private lemma zmod2_vec_neg_eq_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    -x = x := neg_eq_iff_add_eq_zero.mpr (zmod2_vec_add_self x)

private lemma zmod2_symm_of_isAlt {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (x y : V) : B x y = B y x := by
  have h := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB x, hB y, zero_add, add_zero] at h
  exact (zmod2_add_eq_zero_iff.mp h).symm

/-! ### 1. Standard Binary Symplectic Space -/

section StandardBinarySymplectic

/-- The standard alternating bilinear form on `(Fin n → ZMod 2) × (Fin n → ZMod 2)`, sending
`u, v` to `∑ i : Fin n, (u.1 i * v.2 i + u.2 i * v.1 i)`. -/
def stdBinarySymplecticForm (n : ℕ) :
    LinearMap.BilinForm (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  ∑ i : Fin n,
    ((LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂ ((LinearMap.proj i).comp (LinearMap.fst _ _ _))
        ((LinearMap.proj i).comp (LinearMap.snd _ _ _)) +
      (LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂ ((LinearMap.proj i).comp (LinearMap.snd _ _ _))
        ((LinearMap.proj i).comp (LinearMap.fst _ _ _)))

/-- Unfolding identity for `stdBinarySymplecticForm`. -/
theorem stdBinarySymplecticForm_def (n : ℕ) :
    stdBinarySymplecticForm n =
      ∑ i : Fin n,
        ((LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂ ((LinearMap.proj i).comp (LinearMap.fst _ _ _))
            ((LinearMap.proj i).comp (LinearMap.snd _ _ _)) +
          (LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂ ((LinearMap.proj i).comp (LinearMap.snd _ _ _))
            ((LinearMap.proj i).comp (LinearMap.fst _ _ _))) := by rfl

@[simp, grind =]
theorem stdBinarySymplecticForm_apply (n : ℕ) (u v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    stdBinarySymplecticForm n u v = ∑ i : Fin n, (u.1 i * v.2 i + u.2 i * v.1 i) := by
  simp [stdBinarySymplecticForm]

/-- `stdBinarySymplecticForm n` agrees pointwise with `AlgebraicGeometry.symplecticPairing2 n`. -/
theorem stdBinarySymplecticForm_eq_symplecticPairing2 (n : ℕ)
    (u v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    stdBinarySymplecticForm n u v = AlgebraicGeometry.symplecticPairing2 n u v := by simp

private def stdBasisFst (n : ℕ) (i : Fin n) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (Pi.single i 1, 0)

private def stdBasisSnd (n : ℕ) (i : Fin n) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (0, Pi.single i 1)

private lemma stdBinarySymplecticForm_fst_right (n : ℕ)
    (u : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin n) :
    stdBinarySymplecticForm n u (stdBasisFst n i) = u.2 i := by
  classical simp [stdBasisFst, Pi.single_apply]

private lemma stdBinarySymplecticForm_snd_right (n : ℕ)
    (u : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin n) :
    stdBinarySymplecticForm n u (stdBasisSnd n i) = u.1 i := by
  classical simp [stdBasisSnd, Pi.single_apply]

/-- `stdBinarySymplecticForm n` is an alternating bilinear form. -/
theorem isAlt_stdBinarySymplecticForm (n : ℕ) : (stdBinarySymplecticForm n).IsAlt := fun u ↦ by
  rw [stdBinarySymplecticForm_eq_symplecticPairing2]
  exact AlgebraicGeometry.symplecticPairing2_self n u

/-- `stdBinarySymplecticForm n` is nondegenerate. -/
theorem nondegenerate_stdBinarySymplecticForm (n : ℕ) :
    (stdBinarySymplecticForm n).Nondegenerate := by
  have hleft : (stdBinarySymplecticForm n).SeparatingLeft := fun u hu ↦ by
    ext i
    · rw [← stdBinarySymplecticForm_snd_right]; exact hu (stdBasisSnd n i)
    · rw [← stdBinarySymplecticForm_fst_right]; exact hu (stdBasisFst n i)
  refine ⟨hleft, fun v hv ↦ hleft v fun u ↦ ?_⟩
  rw [zmod2_symm_of_isAlt (isAlt_stdBinarySymplecticForm n) v u]; exact hv u

/-- `(Fin n → ZMod 2) × (Fin n → ZMod 2)` has rank `2 * n` over `ZMod 2`. -/
theorem finrank_stdBinarySymplecticSpace (n : ℕ) :
    Module.finrank (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) = 2 * n := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, two_mul]

/-- Every finite-dimensional `ZMod 2`-module of rank `2 * n` carrying a nondegenerate alternating
bilinear form is isometrically equivalent to `stdBinarySymplecticForm n`. -/
theorem IsAlt.exists_isometryEquiv_stdBinarySymplecticForm
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) :
    Nonempty (B.IsometryEquiv (stdBinarySymplecticForm n)) := by
  obtain ⟨m, b, hb⟩ := hB.exists_basis_toMatrix_eq_J hnd
  have hm : m = n := by
    have hcard := Module.finrank_eq_card_basis b
    rw [hdim, Fintype.card_sum, Fintype.card_fin] at hcard; omega
  subst hm
  let e := b.equivFun.trans (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin m) (ZMod 2) (ZMod 2))
  have heq : (stdBinarySymplecticForm m).comp e.toLinearMap e.toLinearMap = B := by
    refine b.ext fun x ↦ b.ext fun y ↦ ?_
    simp only [comp_apply, LinearEquiv.coe_coe]
    rw [show B (b x) (b y) = Matrix.J (Fin m) (ZMod 2) x y by rw [← hb, toMatrix_apply]]
    cases x <;> cases y <;> simp [e, Module.Basis.equivFun_apply, Matrix.J, Matrix.fromBlocks,
      Matrix.one_apply, Finsupp.single_apply, eq_comm]
  exact ⟨{ e with
    map_app' := fun u v ↦ by simpa using DFunLike.congr_fun (DFunLike.congr_fun heq u) v }⟩

end StandardBinarySymplectic

/-! ### 2. Quadratic Refinements and Orthogonally Additive Maps -/

section RefinementsAndOrthoAdditive

variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]

/-- `q : V → ZMod 2` is a quadratic refinement of `B` if `q (x + y) = q x + q y + B x y`. -/
def IsModTwoRefinement (B : LinearMap.BilinForm (ZMod 2) V) (q : V → ZMod 2) : Prop :=
  ∀ x y : V, q (x + y) = q x + q y + B x y

/-- Unfolding identity for `IsModTwoRefinement`. -/
theorem isModTwoRefinement_def (B : LinearMap.BilinForm (ZMod 2) V) (q : V → ZMod 2) :
    B.IsModTwoRefinement q = (∀ x y : V, q (x + y) = q x + q y + B x y) := by rfl

@[simp, grind =]
theorem isModTwoRefinement_iff {B : LinearMap.BilinForm (ZMod 2) V} {q : V → ZMod 2} :
    B.IsModTwoRefinement q ↔ ∀ x y : V, q (x + y) = q x + q y + B x y := Iff.rfl

/-- Every quadratic refinement over `ZMod 2` vanishes at `0`. -/
theorem IsModTwoRefinement.map_zero {B : LinearMap.BilinForm (ZMod 2) V} {q : V → ZMod 2}
    (hq : B.IsModTwoRefinement q) : q 0 = 0 := by simpa [zmod2_add_self] using hq 0 0

/-- On `stdBinarySymplecticForm n`, `IsModTwoRefinement` equals `IsQuadraticRefinement2 n`. -/
theorem isModTwoRefinement_stdBinarySymplecticForm_iff {n : ℕ}
    {q : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ZMod 2} :
    (stdBinarySymplecticForm n).IsModTwoRefinement q ↔
      AlgebraicGeometry.IsQuadraticRefinement2 n q := by simp [IsModTwoRefinement]

/-- `AlgebraicGeometry.arfInvariant n` refines `stdBinarySymplecticForm n`. -/
theorem isModTwoRefinement_arfInvariant (n : ℕ) :
    (stdBinarySymplecticForm n).IsModTwoRefinement (AlgebraicGeometry.arfInvariant n) := by
  rw [isModTwoRefinement_stdBinarySymplecticForm_iff, AlgebraicGeometry.isQuadraticRefinement2_iff]
  exact AlgebraicGeometry.arfInvariant_add n

/-- Every `AlgebraicGeometry.mumfordQuadForm n c` refines `stdBinarySymplecticForm n`. -/
theorem isModTwoRefinement_mumfordQuadForm (n : ℕ) (c : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (stdBinarySymplecticForm n).IsModTwoRefinement (AlgebraicGeometry.mumfordQuadForm n c) :=
  isModTwoRefinement_stdBinarySymplecticForm_iff.mpr
    (AlgebraicGeometry.isQuadraticRefinement2_mumfordQuadForm n c)

/-- Restriction of a quadratic refinement `q` to an isotropic submodule `U` as a `ZMod 2`-linear
functional `U →ₗ[ZMod 2] ZMod 2`. -/
def IsModTwoRefinement.toLinearOnIsotropic {B : LinearMap.BilinForm (ZMod 2) V} {q : V → ZMod 2}
    (hq : B.IsModTwoRefinement q) {U : Submodule (ZMod 2) V} (hU : IsIsotropic B U) :
    Module.Dual (ZMod 2) U where
  toFun x := q x.1
  map_add' x y := by
    change q (x.1 + y.1) = q x.1 + q y.1
    rw [hq x.1 y.1, isIsotropic_iff_forall.mp hU x.1 x.2 y.1 y.2, add_zero]
  map_smul' c x := by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [hq.map_zero]

/-- Unfolding identity for `IsModTwoRefinement.toLinearOnIsotropic`. -/
theorem IsModTwoRefinement.toLinearOnIsotropic_def {B : LinearMap.BilinForm (ZMod 2) V}
    {q : V → ZMod 2} (hq : B.IsModTwoRefinement q) {U : Submodule (ZMod 2) V}
    (hU : IsIsotropic B U) : ⇑(hq.toLinearOnIsotropic hU) = fun x : U ↦ q x.1 := by rfl

@[simp, grind =]
theorem IsModTwoRefinement.toLinearOnIsotropic_apply {B : LinearMap.BilinForm (ZMod 2) V}
    {q : V → ZMod 2} (hq : B.IsModTwoRefinement q) {U : Submodule (ZMod 2) V}
    (hU : IsIsotropic B U) (x : U) : hq.toLinearOnIsotropic hU x = q x.1 := by rfl

/-- Precomposing with an isometric equivalence preserves and reflects quadratic refinements. -/
theorem IsometryEquiv.isModTwoRefinement_comp_iff {B₁ : LinearMap.BilinForm (ZMod 2) V₁}
    {B₂ : LinearMap.BilinForm (ZMod 2) V₂} (φ : B₁.IsometryEquiv B₂) {q : V₂ → ZMod 2} :
    B₁.IsModTwoRefinement (q ∘ φ) ↔ B₂.IsModTwoRefinement q := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ by simpa [map_add, φ.map_app] using h (φ x) (φ y)⟩
  have hx : φ (φ.symm x) = x := φ.toLinearEquiv.apply_symm_apply x
  have hy : φ (φ.symm y) = y := φ.toLinearEquiv.apply_symm_apply y
  simpa [Function.comp_apply, map_add, hx, hy, show B₁ (φ.symm x) (φ.symm y) = B₂ x y by
    rw [← φ.map_app, hx, hy]] using h (φ.symm x) (φ.symm y)

/-- Relative to any base quadratic refinement `q₀` of `B`, the quadratic refinements of `B` form
an affine torsor over `Module.Dual (ZMod 2) V`. -/
theorem isModTwoRefinement_iff_existsUnique_add_dual {B : LinearMap.BilinForm (ZMod 2) V}
    {q₀ q : V → ZMod 2} (hq₀ : B.IsModTwoRefinement q₀) :
    B.IsModTwoRefinement q ↔ ∃! α : Module.Dual (ZMod 2) V, ∀ w : V, q w = q₀ w + α w := by
  refine ⟨fun hq ↦ ?_, fun ⟨α, hα, _⟩ x y ↦ by rw [hα, hα, hα, hq₀, map_add]; ring⟩
  refine ⟨{ toFun := fun w ↦ q w + q₀ w
            map_add' := fun x y ↦ by rw [hq, hq₀]; ring_nf; simp [zmod2_two]
            map_smul' := fun c x ↦ by
              rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [hq.map_zero, hq₀.map_zero] },
    fun w ↦ by change q w = q₀ w + (q w + q₀ w); ring_nf; simp [zmod2_two],
    fun β hβ ↦ LinearMap.ext fun w ↦ by
      change β w = q w + q₀ w; rw [hβ w]; ring_nf; simp [zmod2_two]⟩

/-- On a finite-dimensional nondegenerate `ZMod 2`-bilinear space, quadratic refinements form an
affine torsor over `V` via `w ↦ q₀ w + B v w`. -/
theorem isModTwoRefinement_iff_existsUnique_add_bilin [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hnd : B.Nondegenerate) {q₀ q : V → ZMod 2}
    (hq₀ : B.IsModTwoRefinement q₀) :
    B.IsModTwoRefinement q ↔ ∃! v : V, ∀ w : V, q w = q₀ w + B v w := by
  rw [isModTwoRefinement_iff_existsUnique_add_dual hq₀]
  exact ((B.toDual hnd).toEquiv.existsUnique_congr fun _ ↦ Iff.rfl).symm

/-- `g : V → ZMod 2` is orthogonally additive if `g 0 = 0` and `B x y = 0 → g (x + y) = g x + g y`.
-/
def IsOrthoAdditive (B : LinearMap.BilinForm (ZMod 2) V) (g : V → ZMod 2) : Prop :=
  g 0 = 0 ∧ ∀ ⦃x y : V⦄, B x y = 0 → g (x + y) = g x + g y

/-- Unfolding identity for `IsOrthoAdditive`. -/
theorem isOrthoAdditive_def (B : LinearMap.BilinForm (ZMod 2) V) (g : V → ZMod 2) :
    B.IsOrthoAdditive g = (g 0 = 0 ∧ ∀ ⦃x y : V⦄, B x y = 0 → g (x + y) = g x + g y) := by rfl

@[simp, grind =]
theorem isOrthoAdditive_iff {B : LinearMap.BilinForm (ZMod 2) V} {g : V → ZMod 2} :
    B.IsOrthoAdditive g ↔ g 0 = 0 ∧ ∀ ⦃x y : V⦄, B x y = 0 → g (x + y) = g x + g y := Iff.rfl

/-- Precomposing with an isometric equivalence preserves and reflects orthogonal additivity. -/
theorem IsometryEquiv.isOrthoAdditive_comp_iff {B₁ : LinearMap.BilinForm (ZMod 2) V₁}
    {B₂ : LinearMap.BilinForm (ZMod 2) V₂} (φ : B₁.IsometryEquiv B₂) {g : V₂ → ZMod 2} :
    B₁.IsOrthoAdditive (g ∘ φ) ↔ B₂.IsOrthoAdditive g := by
  refine ⟨fun ⟨h0, hadd⟩ ↦ ⟨by simpa using h0, fun x y hxy ↦ ?_⟩,
    fun ⟨h0, hadd⟩ ↦ ⟨by simpa using h0, fun x y hxy ↦ by
      simpa [Function.comp_apply, map_add] using hadd (by rw [φ.map_app, hxy])⟩⟩
  have hx : φ (φ.symm x) = x := φ.toLinearEquiv.apply_symm_apply x
  have hy : φ (φ.symm y) = y := φ.toLinearEquiv.apply_symm_apply y
  simpa [Function.comp_apply, map_add, hx, hy] using
    hadd (by rw [← φ.map_app, hx, hy, hxy] : B₁ (φ.symm x) (φ.symm y) = 0)

/-- Every `v ↦ α v + c * q₀ v` with `α` linear and `q₀` a quadratic refinement is orthogonally
additive. -/
theorem isOrthoAdditive_linear_add_smul_refinement {B : LinearMap.BilinForm (ZMod 2) V}
    (α : Module.Dual (ZMod 2) V) (c : ZMod 2) {q₀ : V → ZMod 2} (hq₀ : B.IsModTwoRefinement q₀) :
    B.IsOrthoAdditive (fun v ↦ α v + c * q₀ v) :=
  ⟨by simp [hq₀.map_zero], fun x y hxy ↦ by dsimp only; rw [map_add, hq₀ x y, hxy, add_zero]; ring⟩

private lemma stdBinarySymplecticForm_fst_fst (n : ℕ) (i j : Fin n) :
    stdBinarySymplecticForm n (stdBasisFst n i) (stdBasisFst n j) = 0 :=
  stdBinarySymplecticForm_fst_right n _ j

private lemma stdBinarySymplecticForm_snd_snd (n : ℕ) (i j : Fin n) :
    stdBinarySymplecticForm n (stdBasisSnd n i) (stdBasisSnd n j) = 0 :=
  stdBinarySymplecticForm_snd_right n _ j

private lemma stdBinarySymplecticForm_fst_snd (n : ℕ) (i j : Fin n) :
    stdBinarySymplecticForm n (stdBasisFst n i) (stdBasisSnd n j) = if j = i then 1 else 0 := by
  classical rw [stdBinarySymplecticForm_snd_right]; simp [stdBasisFst, Pi.single_apply]

private lemma stdBinarySymplecticForm_snd_fst (n : ℕ) (i j : Fin n) :
    stdBinarySymplecticForm n (stdBasisSnd n i) (stdBasisFst n j) = if j = i then 1 else 0 := by
  classical rw [stdBinarySymplecticForm_fst_right]; simp [stdBasisSnd, Pi.single_apply]

private lemma stdPlane_ortho {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a₁ b₁ a₂ b₂ : ZMod 2) :
    stdBinarySymplecticForm n (a₁ • stdBasisFst n i + b₁ • stdBasisSnd n i)
      (a₂ • stdBasisFst n j + b₂ • stdBasisSnd n j) = 0 := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    stdBinarySymplecticForm_fst_fst, stdBinarySymplecticForm_snd_snd,
    stdBinarySymplecticForm_fst_snd, stdBinarySymplecticForm_snd_fst, Ne.symm hij, ↓reduceIte,
    mul_zero, add_zero]

private lemma sum_stdPlanes (n : ℕ) (v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (∑ i : Fin n, (v.1 i • stdBasisFst n i + v.2 i • stdBasisSnd n i)) = v := by
  classical ext i <;> simp [Prod.fst_sum, Prod.snd_sum, stdBasisFst, stdBasisSnd, Pi.single_apply]

private def stdDual {n : ℕ} (a b : Fin n → ZMod 2) :
    Module.Dual (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) where
  toFun v := ∑ i : Fin n, (v.1 i * a i + v.2 i * b i)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' r v := by rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp

@[simp] private lemma stdDual_fst {n : ℕ} (a b : Fin n → ZMod 2) (i : Fin n) :
    stdDual a b (stdBasisFst n i) = a i := by
  classical simp [stdDual, stdBasisFst, Pi.single_apply]

@[simp] private lemma stdDual_snd {n : ℕ} (a b : Fin n → ZMod 2) (i : Fin n) :
    stdDual a b (stdBasisSnd n i) = b i := by
  classical simp [stdDual, stdBasisSnd, Pi.single_apply]

private lemma exists_linear_add_arfInvariant_of_isOrthoAdditive (n : ℕ)
    {g : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ZMod 2}
    (hg : (stdBinarySymplecticForm n).IsOrthoAdditive g) :
    ∃ (α : Module.Dual (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) (c : ZMod 2),
      ∀ v, g v = α v + c * AlgebraicGeometry.arfInvariant n v := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, fun v ↦ by rw [Subsingleton.elim v 0]; simp [hg.1]⟩
  · let e := stdBasisFst n; let f := stdBasisSnd n
    let cPlane : Fin n → ZMod 2 := fun i ↦ g (e i + f i) + g (e i) + g (f i)
    have hc_eq : ∀ i j : Fin n, cPlane i = cPlane j := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; rfl
      · have h₁ : g ((e i + f i) + (e j + f j)) = g (e i + f i) + g (e j + f j) :=
          hg.2 (by simpa [e, f] using stdPlane_ortho hij 1 1 1 1)
        have h₂ : stdBinarySymplecticForm n (e i + f j) (e j + f i) = 0 := by
          simp only [e, f, map_add, LinearMap.add_apply, stdBinarySymplecticForm_fst_fst,
            stdBinarySymplecticForm_snd_snd, stdBinarySymplecticForm_fst_snd,
            stdBinarySymplecticForm_snd_fst, ↓reduceIte, zero_add, add_zero, zmod2_add_self]
        rw [show (e i + f i) + (e j + f j) = (e i + f j) + (e j + f i) by abel, hg.2 h₂,
          hg.2 (by rw [stdBinarySymplecticForm_fst_snd,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij]),
          hg.2 (by rw [stdBinarySymplecticForm_fst_snd,
            ite_eq_right_iff.mpr fun h ↦ absurd h hij])] at h₁
        exact zmod2_add_eq_zero_iff.mp <| by
          calc cPlane i + cPlane j = (g (e i + f i) + g (e j + f j)) +
              ((g (e i) + g (f j)) + (g (e j) + g (f i))) := by dsimp [cPlane]; ring
            _ = 0 := by rw [← h₁, zmod2_add_self]
    let c : ZMod 2 := cPlane ⟨0, hn⟩
    let h := fun v ↦ g v + c * AlgebraicGeometry.arfInvariant n v
    have hh : (stdBinarySymplecticForm n).IsOrthoAdditive h := by
      have hc_oa :=
        isOrthoAdditive_linear_add_smul_refinement 0 c (isModTwoRefinement_arfInvariant n)
      exact ⟨by simp [h, hg.1], fun x y hxy ↦ by
        have h₂ := hc_oa.2 hxy; simp only [LinearMap.zero_apply, zero_add] at h₂
        dsimp [h]; rw [hg.2 hxy, h₂]; ring⟩
    have hh_plane : ∀ (i : Fin n) (a b : ZMod 2),
        h (a • e i + b • f i) = a * g (e i) + b * g (f i) := fun i a b ↦ by
      have hef : AlgebraicGeometry.arfInvariant n (e i + f i) = 1 := by
        simp [e, f, stdBasisFst, stdBasisSnd, Pi.single_apply]
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl
      · simpa using hh.1
      · simp [h, f, stdBasisSnd]
      · simp [h, e, stdBasisFst]
      · simp only [one_smul, one_mul, h, hef, mul_one, c, hc_eq ⟨0, hn⟩ i, cPlane]; ring_nf
        simp [zmod2_two]
    let α := stdDual (fun i ↦ g (e i)) (fun i ↦ g (f i))
    refine ⟨α, c, fun v ↦ ?_⟩
    have hsum_eval : ∀ s : Finset (Fin n),
        h (∑ i ∈ s, (v.1 i • e i + v.2 i • f i)) =
          ∑ i ∈ s, (v.1 i * g (e i) + v.2 i * g (f i)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using hh.1
      | insert j s hj ih =>
        have horth : stdBinarySymplecticForm n (v.1 j • e j + v.2 j • f j)
            (∑ i ∈ s, (v.1 i • e i + v.2 i • f i)) = 0 := by
          rw [map_sum]; exact Finset.sum_eq_zero fun k hk ↦
            stdPlane_ortho (ne_of_mem_of_not_mem hk hj).symm _ _ _ _
        rw [Finset.sum_insert hj, Finset.sum_insert hj, hh.2 horth, hh_plane, ih]
    have hv := hsum_eval Finset.univ; rw [sum_stdPlanes] at hv
    change g v + c * AlgebraicGeometry.arfInvariant n v = α v at hv
    rw [← hv]; ring_nf; simp [zmod2_two]

/-- **Orthogonal Additivity Decomposition Theorem**: on a finite-dimensional nondegenerate
alternating `ZMod 2`-space with base quadratic refinement `q₀`, `B.IsOrthoAdditive g` holds if
and only if `g v = α v + c * q₀ v` for some `α : Module.Dual (ZMod 2) V` and `c : ZMod 2`. -/
theorem isOrthoAdditive_iff_exists_linear_add_refinement [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {q₀ : V → ZMod 2}
    (hq₀ : B.IsModTwoRefinement q₀) {g : V → ZMod 2} :
    B.IsOrthoAdditive g ↔
      ∃ (α : Module.Dual (ZMod 2) V) (c : ZMod 2), ∀ v : V, g v = α v + c * q₀ v := by
  refine ⟨fun hg ↦ ?_, fun ⟨α, c, h⟩ ↦
    (funext h : g = _).symm ▸ isOrthoAdditive_linear_add_smul_refinement α c hq₀⟩
  obtain ⟨n, hn⟩ := hB.even_finrank hnd; rw [← two_mul] at hn
  obtain ⟨φ⟩ := hB.exists_isometryEquiv_stdBinarySymplecticForm hnd hn
  obtain ⟨α', c, hα'⟩ := exists_linear_add_arfInvariant_of_isOrthoAdditive n
    (φ.symm.isOrthoAdditive_comp_iff.mpr hg)
  obtain ⟨β, hβ, -⟩ := (isModTwoRefinement_iff_existsUnique_add_dual hq₀).mp
    (φ.isModTwoRefinement_comp_iff.mpr (isModTwoRefinement_arfInvariant n))
  refine ⟨α'.comp (φ : V ≃ₗ[ZMod 2] _).toLinearMap + c • β, c, fun v ↦ ?_⟩
  have hv := hα' (φ v); simp only [Function.comp_apply] at hv hβ
  have hsymm : φ.symm (φ v) = v := φ.toLinearEquiv.symm_apply_apply v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    IsometryEquiv.coe_toLinearEquiv, LinearMap.smul_apply, smul_eq_mul]
  rw [← hsymm, hv, hsymm, hβ v]; ring

/-- On a nontrivial finite-dimensional nondegenerate alternating `ZMod 2`-space, the pair `(α, c)`
in `g v = α v + c * q₀ v` is unique. -/
theorem existsUnique_linear_add_refinement_of_isOrthoAdditive
    [FiniteDimensional (ZMod 2) V] [Nontrivial V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {q₀ : V → ZMod 2}
    (hq₀ : B.IsModTwoRefinement q₀) {g : V → ZMod 2} (hg : B.IsOrthoAdditive g) :
    ∃! p : Module.Dual (ZMod 2) V × ZMod 2, ∀ v : V, g v = p.1 v + p.2 * q₀ v := by
  obtain ⟨α, c, hαc⟩ := (isOrthoAdditive_iff_exists_linear_add_refinement hB hnd hq₀).mp hg
  refine ⟨(α, c), hαc, fun ⟨α', c'⟩ h' ↦ ?_⟩
  have hdiff : ∀ v : V, (α + α') v = (c + c') * q₀ v := fun v ↦ zmod2_add_eq_zero_iff.mp <| by
    calc (α + α') v + (c + c') * q₀ v = (α v + c * q₀ v) + (α' v + c' * q₀ v) := by simp; ring
      _ = 0 := by rw [(hαc v).symm.trans (h' v), zmod2_add_self]
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨y, hy⟩ : ∃ y : V, B x y ≠ 0 := by by_contra! hall; exact hx (hnd.1 x hall)
  have hxy := hdiff (x + y); rw [map_add, hdiff x, hdiff y, hq₀ x y] at hxy
  have hc0 : (c + c') * B x y = 0 := by
    calc (c + c') * B x y
        = (c + c') * (q₀ x + q₀ y + B x y) + ((c + c') * q₀ x + (c + c') * q₀ y) := by
          ring_nf; simp [zmod2_two]
      _ = 0 := by rw [← hxy, zmod2_add_self]
  have hcc : c' = c := (zmod2_add_eq_zero_iff.mp ((mul_eq_zero.mp hc0).resolve_right hy)).symm
  subst hcc; refine Prod.ext (LinearMap.ext fun v ↦ ?_) rfl
  have hv := hdiff v; rw [zmod2_add_self, zero_mul, LinearMap.add_apply] at hv
  exact (zmod2_add_eq_zero_iff.mp hv).symm

end RefinementsAndOrthoAdditive

/-! ### 3. Refinement Witt Index, Arf Canonical Forms, and Zero-Locus Counts -/

section WittIndexAndArf

variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]

/-- The Witt index of `(B, q)`: supremum of `finrank` over `B`-isotropic subspaces on which `q`
vanishes. -/
noncomputable def refinementWittIndex (B : LinearMap.BilinForm (ZMod 2) V) (q : V → ZMod 2) : ℕ :=
  sSup ((fun U : Submodule (ZMod 2) V ↦ Module.finrank (ZMod 2) U) ''
    {U | IsIsotropic B U ∧ ∀ x ∈ U, q x = 0})

/-- Unfolding identity for `refinementWittIndex`. -/
theorem refinementWittIndex_def (B : LinearMap.BilinForm (ZMod 2) V) (q : V → ZMod 2) :
    B.refinementWittIndex q =
      sSup ((fun U : Submodule (ZMod 2) V ↦ Module.finrank (ZMod 2) U) ''
        {U | IsIsotropic B U ∧ ∀ x ∈ U, q x = 0}) := by rfl

/-- Isometric equivalences preserve `refinementWittIndex`. -/
theorem IsometryEquiv.refinementWittIndex_comp {B₁ : LinearMap.BilinForm (ZMod 2) V₁}
    {B₂ : LinearMap.BilinForm (ZMod 2) V₂} (φ : B₁.IsometryEquiv B₂) (q : V₂ → ZMod 2) :
    B₁.refinementWittIndex (q ∘ φ) = B₂.refinementWittIndex q := by
  simp only [refinementWittIndex_def]; congr 1; ext d; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨U, ⟨hU, hqU⟩, hd⟩ ↦ ⟨U.map (φ : V₁ ≃ₗ[ZMod 2] V₂).toLinearMap,
      ⟨(PaperLib.LinearMap.BilinForm.IsometryEquiv.isIsotropic_map_iff φ).mpr hU,
        by rintro _ ⟨x, hx, rfl⟩; exact hqU x hx⟩,
      hd ▸ ((φ : V₁ ≃ₗ[ZMod 2] V₂).submoduleMap U).symm.finrank_eq⟩,
    fun ⟨W, ⟨hW, hqW⟩, hd⟩ ↦ ⟨W.map (φ.symm : V₂ ≃ₗ[ZMod 2] V₁).toLinearMap,
      ⟨(PaperLib.LinearMap.BilinForm.IsometryEquiv.isIsotropic_map_iff φ.symm).mpr hW, by
        rintro _ ⟨y, hy, rfl⟩
        change q (φ ((φ.symm : V₂ ≃ₗ[ZMod 2] V₁).toLinearMap y)) = 0
        rw [show (φ ((φ.symm : V₂ ≃ₗ[ZMod 2] V₁).toLinearMap y)) = y from
          φ.toLinearEquiv.apply_symm_apply y]
        exact hqW y hy⟩,
      hd ▸ ((φ.symm : V₂ ≃ₗ[ZMod 2] V₁).submoduleMap W).symm.finrank_eq⟩⟩

private lemma le_refinementWittIndex [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} {q : V → ZMod 2} {U : Submodule (ZMod 2) V}
    (hU : IsIsotropic B U) (hqU : ∀ x ∈ U, q x = 0) :
    Module.finrank (ZMod 2) U ≤ B.refinementWittIndex q :=
  le_csSup ⟨Module.finrank (ZMod 2) V, by rintro _ ⟨W, -, rfl⟩; exact Submodule.finrank_le W⟩
    ⟨U, ⟨hU, hqU⟩, rfl⟩

private lemma exists_isIsotropic_finrank_eq_refinementWittIndex [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} {q : V → ZMod 2} (hq : B.IsModTwoRefinement q) :
    ∃ U : Submodule (ZMod 2) V, IsIsotropic B U ∧ (∀ x ∈ U, q x = 0) ∧
      Module.finrank (ZMod 2) U = B.refinementWittIndex q := by
  let S : Set ℕ := (fun U : Submodule (ZMod 2) V ↦ Module.finrank (ZMod 2) U) ''
    {U | IsIsotropic B U ∧ ∀ x ∈ U, q x = 0}
  have hne : S.Nonempty :=
    ⟨0, ⊥, ⟨isIsotropic_bot B, fun x hx ↦ by rw [(hx : x = 0)]; exact hq.map_zero⟩,
      finrank_bot (ZMod 2) V⟩
  have hbdd : BddAbove S :=
    ⟨Module.finrank (ZMod 2) V, by rintro _ ⟨W, -, rfl⟩; exact Submodule.finrank_le W⟩
  obtain ⟨U, ⟨hU, hqU⟩, hd⟩ := Nat.sSup_mem hne hbdd
  exact ⟨U, hU, hqU, hd⟩

/-- Standard elliptic quadratic refinement on `(Fin n → ZMod 2) × (Fin n → ZMod 2)`, obtained by
flipping the Arf parity on plane `0` when `0 < n`. -/
def stdEllipticRefinement (n : ℕ) (v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ZMod 2 :=
  AlgebraicGeometry.arfInvariant n v + if h : 0 < n then v.1 ⟨0, h⟩ + v.2 ⟨0, h⟩ else 0

/-- Unfolding identity for `stdEllipticRefinement`. -/
theorem stdEllipticRefinement_def (n : ℕ) (v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    stdEllipticRefinement n v =
      AlgebraicGeometry.arfInvariant n v +
        if h : 0 < n then v.1 ⟨0, h⟩ + v.2 ⟨0, h⟩ else 0 := by rfl

@[simp, grind =]
theorem stdEllipticRefinement_apply (n : ℕ) (v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    stdEllipticRefinement n v =
      AlgebraicGeometry.arfInvariant n v +
        if h : 0 < n then v.1 ⟨0, h⟩ + v.2 ⟨0, h⟩ else 0 := by rfl

private def stdEllipticChar (n : ℕ) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  if h : 0 < n then stdBasisFst n ⟨0, h⟩ + stdBasisSnd n ⟨0, h⟩ else 0

private lemma stdEllipticRefinement_eq_mumfordQuadForm (n : ℕ)
    (v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    stdEllipticRefinement n v = AlgebraicGeometry.mumfordQuadForm n (stdEllipticChar n) v := by
  simp only [stdEllipticRefinement_apply, AlgebraicGeometry.mumfordQuadForm_apply,
    ← stdBinarySymplecticForm_eq_symplecticPairing2, stdEllipticChar]
  split_ifs with h
  · rw [map_add, LinearMap.add_apply, zmod2_symm_of_isAlt (isAlt_stdBinarySymplecticForm n) _ v,
      zmod2_symm_of_isAlt (isAlt_stdBinarySymplecticForm n) _ v,
      stdBinarySymplecticForm_fst_right, stdBinarySymplecticForm_snd_right]; ring
  · simp

/-- `stdEllipticRefinement n` refines `stdBinarySymplecticForm n`. -/
theorem isModTwoRefinement_stdEllipticRefinement (n : ℕ) :
    (stdBinarySymplecticForm n).IsModTwoRefinement (stdEllipticRefinement n) :=
  (funext (stdEllipticRefinement_eq_mumfordQuadForm n)).symm ▸
    isModTwoRefinement_mumfordQuadForm n (stdEllipticChar n)

private def shearSinglePlanesEquiv (n : ℕ) (c : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (stdBinarySymplecticForm n).IsometryEquiv (stdBinarySymplecticForm n) := by
  let s₁ : Fin n → ZMod 2 := fun i ↦ c.1 i * (1 + c.2 i)
  let s₂ : Fin n → ZMod 2 := fun i ↦ c.2 i * (1 + c.1 i)
  have hs₁₂ : ∀ i, s₁ i * s₂ i = 0 := fun i ↦ by
    dsimp [s₁, s₂]; rcases zmod2_eq_zero_or_one (c.1 i) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (c.2 i) with h2 | h2 <;> simp [h1, h2, zmod2_add_self]
  let f : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2] _ :=
    { toFun := fun u ↦ (fun i ↦ u.1 i + s₁ i * u.2 i, fun i ↦ u.2 i + s₂ i * u.1 i)
      map_add' := fun u v ↦ by ext i <;> simp <;> ring
      map_smul' := fun r u ↦ by rcases zmod2_eq_zero_or_one r with rfl | rfl <;> ext i <;> simp }
  have hinv : Function.LeftInverse f f := fun u ↦ by
    ext i <;>
    · dsimp [f]
      rcases zmod2_eq_zero_or_one (c.1 i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (c.2 i) with h2 | h2 <;>
        simp [s₁, s₂, h1, h2, zmod2_add_self, add_assoc]
  exact
    { f with
      invFun := f, left_inv := hinv, right_inv := hinv
      map_app' := fun u v ↦ by
        simp only [stdBinarySymplecticForm_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [f]
        rcases zmod2_eq_zero_or_one (c.1 i) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (c.2 i) with h2 | h2 <;>
          simp only [s₁, s₂, h1, h2, zmod2_add_self, mul_zero, zero_mul, mul_one, one_mul,
            add_zero] <;>
          ring_nf <;>
          simp only [zmod2_two, mul_zero, add_zero] }

private lemma mumfordQuadForm_eq_diag_comp_shearSinglePlanesEquiv (n : ℕ)
    (c v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    AlgebraicGeometry.mumfordQuadForm n c v =
      AlgebraicGeometry.mumfordQuadForm n (fun i ↦ c.1 i * c.2 i, fun i ↦ c.1 i * c.2 i)
        (shearSinglePlanesEquiv n c v) := by
  simp only [AlgebraicGeometry.mumfordQuadForm_apply, AlgebraicGeometry.arfInvariant_apply,
    AlgebraicGeometry.symplecticPairing2_apply, shearSinglePlanesEquiv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v.1 i * v.2 i + (c.1 i * v.2 i + c.2 i * v.1 i) =
    (v.1 i + c.1 i * (1 + c.2 i) * v.2 i) * (v.2 i + c.2 i * (1 + c.1 i) * v.1 i) +
      ((c.1 i * c.2 i) * (v.2 i + c.2 i * (1 + c.1 i) * v.1 i) +
        (c.1 i * c.2 i) * (v.1 i + c.1 i * (1 + c.2 i) * v.2 i))
  rcases zmod2_eq_zero_or_one (c.1 i) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (c.2 i) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (v.1 i) with hv1 | hv1 <;>
    rcases zmod2_eq_zero_or_one (v.2 i) with hv2 | hv2 <;> simp [h1, h2, hv1, hv2, zmod2_add_self]

private lemma stdBilin_shift_right {n : ℕ} {i j : Fin n} (w : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (a b : ZMod 2) :
    stdBinarySymplecticForm n w (a • stdBasisFst n i + b • stdBasisSnd n j) =
      a * w.2 i + b * w.1 j := by
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    stdBinarySymplecticForm_fst_right, stdBinarySymplecticForm_snd_right]

private lemma stdBilin_shift_left {n : ℕ} {i j : Fin n} (w : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (a b : ZMod 2) :
    stdBinarySymplecticForm n (a • stdBasisFst n i + b • stdBasisSnd n j) w =
      a * w.2 i + b * w.1 j := by
  rw [zmod2_symm_of_isAlt (isAlt_stdBinarySymplecticForm n), stdBilin_shift_right]

private def pairCancelEquiv {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (stdBinarySymplecticForm n).IsometryEquiv (stdBinarySymplecticForm n) := by
  classical
  let f : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2] _ :=
    LinearMap.id + ((LinearMap.proj j).comp (LinearMap.fst _ _ _)).smulRight (stdBasisFst n i) +
      ((LinearMap.proj i).comp (LinearMap.snd _ _ _)).smulRight (stdBasisSnd n j)
  have hf : ∀ u, f u = u + (u.1 j • stdBasisFst n i + u.2 i • stdBasisSnd n j) := fun u ↦ by
    change u + u.1 j • stdBasisFst n i + u.2 i • stdBasisSnd n j = _; abel
  have hinv : Function.LeftInverse f f := fun u ↦ by
    have h1 : (f u).1 j = u.1 j := by simp [hf, stdBasisFst, stdBasisSnd, Ne.symm hij]
    have h2 : (f u).2 i = u.2 i := by simp [hf, stdBasisFst, stdBasisSnd, hij]
    rw [hf, h1, h2, hf, add_assoc, zmod2_vec_add_self, add_zero]
  exact
    { f with
      invFun := f, left_inv := hinv, right_inv := hinv
      map_app' := fun u v ↦ by
        change stdBinarySymplecticForm n (f u) (f v) = _; rw [hf, hf]
        let s := u.1 j • stdBasisFst n i + u.2 i • stdBasisSnd n j
        let t := v.1 j • stdBasisFst n i + v.2 i • stdBasisSnd n j
        change stdBinarySymplecticForm n (u + s) (v + t) = _
        have h1 : stdBinarySymplecticForm n (u + s) t = v.1 j * u.2 i + v.2 i * u.1 j := by
          dsimp [s, t]; rw [stdBilin_shift_right]; simp [stdBasisFst, stdBasisSnd, hij, hij.symm]
        rw [map_add (stdBinarySymplecticForm n (u + s)), h1,
          map_add (stdBinarySymplecticForm n) u s, LinearMap.add_apply,
          stdBilin_shift_left v (u.1 j) (u.2 i)]
        ring_nf; simp [zmod2_two] }

private lemma mumfordQuadForm_comp_pairCancelEquiv {n : ℕ}
    (c : (Fin n → ZMod 2) × (Fin n → ZMod 2)) {i j : Fin n} (hij : i ≠ j)
    (hi : c.2 i = 1) (hj : c.1 j = 1) (v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    AlgebraicGeometry.mumfordQuadForm n c v =
      AlgebraicGeometry.mumfordQuadForm n (c + stdBasisFst n i + stdBasisSnd n j)
        (pairCancelEquiv i j hij v) := by
  classical
  let s := v.1 j • stdBasisFst n i + v.2 i • stdBasisSnd n j
  have happ : pairCancelEquiv i j hij v = v + s := by
    change v + v.1 j • stdBasisFst n i + v.2 i • stdBasisSnd n j = v + s; dsimp [s]; abel
  have harf_shift : AlgebraicGeometry.arfInvariant n (pairCancelEquiv i j hij v) =
      AlgebraicGeometry.arfInvariant n v := by
    rw [happ, AlgebraicGeometry.arfInvariant_add, ← stdBinarySymplecticForm_eq_symplecticPairing2,
      show AlgebraicGeometry.arfInvariant n s = 0 by
        simp [s, stdBasisFst, stdBasisSnd, Pi.single_apply, Ne.symm hij],
      show stdBinarySymplecticForm n v s = 0 by
        dsimp [s]; rw [stdBilin_shift_right, mul_comm (v.2 i), zmod2_add_self],
      add_zero, add_zero]
  rw [AlgebraicGeometry.mumfordQuadForm_apply, AlgebraicGeometry.mumfordQuadForm_apply, harf_shift,
    ← stdBinarySymplecticForm_eq_symplecticPairing2,
    ← stdBinarySymplecticForm_eq_symplecticPairing2, happ]
  let d := (1 : ZMod 2) • stdBasisFst n i + (1 : ZMod 2) • stdBasisSnd n j
  rw [show c + stdBasisFst n i + stdBasisSnd n j = c + d by dsimp [d]; simp only [one_smul]; abel,
    map_add (stdBinarySymplecticForm n) c d, LinearMap.add_apply,
    map_add (stdBinarySymplecticForm n c) v s, map_add (stdBinarySymplecticForm n d) v s,
    show stdBinarySymplecticForm n c s = v.1 j + v.2 i by
      dsimp [s]; rw [stdBilin_shift_right, hi, hj, mul_one, mul_one],
    show stdBinarySymplecticForm n d v = v.2 i + v.1 j by
      dsimp [d]; rw [stdBilin_shift_left, one_mul, one_mul],
    show stdBinarySymplecticForm n d s = 0 by
      dsimp [d, s]; rw [stdBilin_shift_right]; simp [stdBasisFst, stdBasisSnd, hij, hij.symm]]
  ring_nf; simp [zmod2_two]

private def swapPlanesEquiv {n : ℕ} (i j : Fin n) :
    (stdBinarySymplecticForm n).IsometryEquiv (stdBinarySymplecticForm n) := by
  classical
  let σ := Equiv.swap i j
  exact { (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ).prodCongr
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ) with
    map_app' := fun u v ↦ by
      rw [stdBinarySymplecticForm_apply, stdBinarySymplecticForm_apply]
      exact Equiv.sum_comp σ fun k ↦ u.1 k * v.2 k + u.2 k * v.1 k }

private lemma arfReduction_aux (n : ℕ) :
    ∀ k : ℕ, ∀ c : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      (Finset.univ.filter fun i : Fin n ↦ c.1 i * c.2 i = 1).card = k →
      if AlgebraicGeometry.arfInvariant n c = 0 then
        ∃ φ : (stdBinarySymplecticForm n).IsometryEquiv (stdBinarySymplecticForm n),
          ∀ v, AlgebraicGeometry.mumfordQuadForm n c v = AlgebraicGeometry.arfInvariant n (φ v)
      else
        ∃ φ : (stdBinarySymplecticForm n).IsometryEquiv (stdBinarySymplecticForm n),
          ∀ v, AlgebraicGeometry.mumfordQuadForm n c v = stdEllipticRefinement n (φ v) := by
  classical
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c hcard
    let d : (Fin n → ZMod 2) × (Fin n → ZMod 2) := (fun i ↦ c.1 i * c.2 i, fun i ↦ c.1 i * c.2 i)
    let S := Finset.univ.filter fun i : Fin n ↦ c.1 i * c.2 i = 1
    have hd_arf : AlgebraicGeometry.arfInvariant n d = AlgebraicGeometry.arfInvariant n c := by
      simp [d, zmod2_mul_self]
    rcases k with _ | _ | k
    · have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      have hd0 : d = 0 := by
        ext i <;>
        · change c.1 i * c.2 i = 0; by_contra hne
          exact Finset.notMem_empty i (hS ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, (zmod2_ne_zero_iff _).mp hne⟩)
      have harf0 : AlgebraicGeometry.arfInvariant n c = 0 := by rw [← hd_arf, hd0]; simp
      rw [ite_eq_left_iff.mpr fun h ↦ absurd harf0 h]
      exact ⟨shearSinglePlanesEquiv n c, fun v ↦ by
        rw [mumfordQuadForm_eq_diag_comp_shearSinglePlanesEquiv]
        change AlgebraicGeometry.mumfordQuadForm n d _ = _; rw [hd0]; simp⟩
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
      have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i₀
      have hprod : ∀ i : Fin n, c.1 i * c.2 i = if i = i₀ then 1 else 0 := fun i ↦ by
        by_cases h : i = i₀
        · subst h
          have hiS : i ∈ Finset.univ.filter (fun j : Fin n ↦ c.1 j * c.2 j = 1) := by
            rw [hi₀]; exact Finset.mem_singleton_self i
          simp [(Finset.mem_filter.mp hiS).2]
        · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]; by_contra hne
          exact h (Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, (zmod2_ne_zero_iff _).mp hne⟩))
      have harf_ne : AlgebraicGeometry.arfInvariant n c ≠ 0 := by
        rw [show AlgebraicGeometry.arfInvariant n c = 1 by
          simp [AlgebraicGeometry.arfInvariant_apply, hprod]]; exact one_ne_zero
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h harf_ne]
      let j₀ : Fin n := ⟨0, hn⟩
      refine ⟨(shearSinglePlanesEquiv n c).trans (swapPlanesEquiv i₀ j₀), fun v ↦ ?_⟩
      rw [mumfordQuadForm_eq_diag_comp_shearSinglePlanesEquiv,
        stdEllipticRefinement_eq_mumfordQuadForm]
      let w := shearSinglePlanesEquiv n c v
      have harf_sw : AlgebraicGeometry.arfInvariant n (swapPlanesEquiv i₀ j₀ w) =
          AlgebraicGeometry.arfInvariant n w := by
        rw [AlgebraicGeometry.arfInvariant_apply, AlgebraicGeometry.arfInvariant_apply]
        exact Equiv.sum_comp (Equiv.swap i₀ j₀) fun r ↦ w.1 r * w.2 r
      have hchar : swapPlanesEquiv i₀ j₀ d = stdEllipticChar n := by
        rw [show stdEllipticChar n = stdBasisFst n j₀ + stdBasisSnd n j₀ by
          simp [stdEllipticChar, hn, j₀]]
        ext r <;>
        · change c.1 (Equiv.swap i₀ j₀ r) * c.2 (Equiv.swap i₀ j₀ r) = _; rw [hprod]
          by_cases hr : r = j₀
          · subst hr; simp [stdBasisFst, stdBasisSnd]
          · have hsw : Equiv.swap i₀ j₀ r ≠ i₀ := fun heq ↦ hr (by
              simpa using congrArg (Equiv.swap i₀ j₀) heq)
            simp [hr, hsw, stdBasisFst, stdBasisSnd]
      change AlgebraicGeometry.mumfordQuadForm n d w =
        AlgebraicGeometry.mumfordQuadForm n (stdEllipticChar n) (swapPlanesEquiv i₀ j₀ w)
      simp only [AlgebraicGeometry.mumfordQuadForm_apply, harf_sw,
        ← stdBinarySymplecticForm_eq_symplecticPairing2, ← hchar, (swapPlanesEquiv i₀ j₀).map_app]
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp
        (show 1 < S.card by dsimp [S]; rw [hcard]; omega)
      have hdi : d.2 i = 1 := (Finset.mem_filter.mp hi).2
      have hdj : d.1 j = 1 := (Finset.mem_filter.mp hj).2
      let d' := d + stdBasisFst n i + stdBasisSnd n j
      have hS' : (Finset.univ.filter fun r : Fin n ↦ d'.1 r * d'.2 r = 1) =
          (S.erase i).erase j := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
        by_cases hri : r = i
        · subst hri; simp [d', d, stdBasisFst, stdBasisSnd, show c.1 r * c.2 r = 1 from hdi,
            zmod2_add_self]
        · by_cases hrj : r = j
          · subst hrj; simp [d', d, stdBasisFst, stdBasisSnd, show c.1 r * c.2 r = 1 from hdj,
              zmod2_add_self]
          · simp [d', d, stdBasisFst, stdBasisSnd, hri, hrj, zmod2_mul_self]
      have hcard' : (Finset.univ.filter fun r : Fin n ↦ d'.1 r * d'.2 r = 1).card = k := by
        rw [hS', Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
          Finset.card_erase_of_mem hi, hcard]; rfl
      have harf_d' : AlgebraicGeometry.arfInvariant n d' = AlgebraicGeometry.arfInvariant n c := by
        have hsum_eq : ∀ u : (Fin n → ZMod 2) × (Fin n → ZMod 2),
            AlgebraicGeometry.arfInvariant n u =
              ((Finset.univ.filter fun r : Fin n ↦ u.1 r * u.2 r = 1).card : ZMod 2) := fun u ↦ by
          rw [AlgebraicGeometry.arfInvariant_apply]
          calc _ = ∑ r : Fin n, if u.1 r * u.2 r = 1 then (1 : ZMod 2) else 0 :=
                Finset.sum_congr rfl fun r _ ↦ by
                  rcases zmod2_eq_zero_or_one (u.1 r * u.2 r) with hr | hr <;> simp [hr]
            _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_eq d', hsum_eq c, hcard', hcard]; push_cast; simp [add_assoc, zmod2_add_self]
      have hstep := ih k (by omega) d' hcard'; rw [harf_d'] at hstep
      let ψ := (shearSinglePlanesEquiv n c).trans (pairCancelEquiv i j hij)
      have hψ : ∀ v, AlgebraicGeometry.mumfordQuadForm n c v =
          AlgebraicGeometry.mumfordQuadForm n d' (ψ v) := fun v ↦ by
        rw [mumfordQuadForm_eq_diag_comp_shearSinglePlanesEquiv,
          mumfordQuadForm_comp_pairCancelEquiv d hij hdi hdj]; rfl
      split_ifs at hstep ⊢ with h0 <;>
        (obtain ⟨φ', hφ'⟩ := hstep; exact ⟨ψ.trans φ', fun v ↦ (hψ v).trans (hφ' (ψ v))⟩)

/-- Every even Mumford refinement is symplectically isometric to `arfInvariant n`. -/
theorem exists_isometryEquiv_arfInvariant_of_even (n : ℕ)
    {c : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hc : AlgebraicGeometry.arfInvariant n c = 0) :
    ∃ φ : (stdBinarySymplecticForm n).IsometryEquiv (stdBinarySymplecticForm n),
      ∀ v, AlgebraicGeometry.mumfordQuadForm n c v = AlgebraicGeometry.arfInvariant n (φ v) := by
  classical have h := arfReduction_aux n _ c rfl
  rwa [ite_eq_left_iff.mpr fun hne ↦ absurd hc hne] at h

/-- Every odd Mumford refinement is symplectically isometric to `stdEllipticRefinement n`. -/
theorem exists_isometryEquiv_stdEllipticRefinement_of_odd (n : ℕ)
    {c : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hc : AlgebraicGeometry.arfInvariant n c = 1) :
    ∃ φ : (stdBinarySymplecticForm n).IsometryEquiv (stdBinarySymplecticForm n),
      ∀ v, AlgebraicGeometry.mumfordQuadForm n c v = stdEllipticRefinement n (φ v) := by
  classical have h := arfReduction_aux n _ c rfl
  rwa [ite_eq_right_iff.mpr fun h0 ↦ absurd (h0.symm.trans hc) zero_ne_one] at h

/-- Every Lagrangian subspace of a `2 * n`-dimensional nondegenerate `ZMod 2`-space has rank `n`.
-/
theorem IsLagrangian.finrank_eq [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} {L : Submodule (ZMod 2) V} (hL : IsLagrangian B L)
    (hnd : B.Nondegenerate) {n : ℕ} (hdim : Module.finrank (ZMod 2) V = 2 * n) :
    Module.finrank (ZMod 2) L = n := by have h2 := hL.two_mul_finrank hnd; omega

private lemma exists_dual_eq_one {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {φ : Module.Dual (ZMod 2) W} (hφ : φ ≠ 0) : ∃ w : W, φ w = 1 := by
  by_contra! hall
  exact hφ (LinearMap.ext fun w ↦ (zmod2_eq_zero_or_one (φ w)).resolve_right (hall w))

private lemma finrank_ker_dual_ne_zero {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {m : ℕ} (hm : Module.finrank (ZMod 2) W = m)
    {φ : Module.Dual (ZMod 2) W} (hφ : φ ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker φ) = m - 1 := by
  obtain ⟨w₀, hw₀⟩ := exists_dual_eq_one hφ
  have hrange : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun a _ ↦ ⟨a • w₀, by simp [hw₀]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, hm] at hrk; omega

private lemma natCard_fiber_dual_ne_zero {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] {m : ℕ} (hm : Module.finrank (ZMod 2) W = m)
    {φ : Module.Dual (ZMod 2) W} (hφ : φ ≠ 0) (a : ZMod 2) :
    Nat.card {w : W | φ w = a} = 2 ^ (m - 1) := by
  obtain ⟨w₀, hw₀⟩ := exists_dual_eq_one hφ
  let e : ↥(LinearMap.ker φ) ≃ {w : W | φ w = a} :=
    { toFun := fun k ↦ ⟨a • w₀ + k.1, by simp [LinearMap.mem_ker.mp k.2, hw₀]⟩
      invFun := fun w ↦ ⟨w.1 + a • w₀, by
        rw [LinearMap.mem_ker, map_add, w.2, map_smul, hw₀, smul_eq_mul, mul_one, zmod2_add_self]⟩
      left_inv := fun k ↦ Subtype.ext (by
        change a • w₀ + k.1 + a • w₀ = k.1
        rw [add_comm (a • w₀) k.1, add_assoc, zmod2_vec_add_self, add_zero])
      right_inv := fun w ↦ Subtype.ext (by
        change a • w₀ + (w.1 + a • w₀) = w.1
        rw [show a • w₀ + (w.1 + a • w₀) = w.1 + (a • w₀ + a • w₀) by abel,
          zmod2_vec_add_self, add_zero]) }
  have : Finite ↥(LinearMap.ker φ) := Module.finite_of_finite (ZMod 2)
  rw [← Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    finrank_ker_dual_ne_zero hm hφ]

private lemma two_pow_sub_ne_add {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (2 * n - 1) - 2 ^ (n - 1) ≠ 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by
  have : 0 < 2 ^ (n - 1) := Nat.pos_of_ne_zero (by positivity)
  have : 2 ^ (n - 1) ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- If `q` vanishes on a Lagrangian subspace (`1 ≤ n`), its zero locus has size
`2 ^ (2 * n - 1) + 2 ^ (n - 1)`. -/
theorem natCard_zeroLocus_of_exists_isLagrangian [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) (hn : 1 ≤ n) {q : V → ZMod 2}
    (hq : B.IsModTwoRefinement q)
    (hL : ∃ L : Submodule (ZMod 2) V, IsLagrangian B L ∧ ∀ x ∈ L, q x = 0) :
    Nat.card {x : V | q x = 0} = 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by
  classical
  obtain ⟨L, hLag, hqL⟩ := hL
  have hLdim := LinearMap.BilinForm.IsLagrangian.finrank_eq hLag hnd hdim
  have hQdim : Module.finrank (ZMod 2) (V ⧸ L) = n := by
    have h := Submodule.finrank_quotient_add_finrank L; rw [hdim, hLdim] at h; omega
  have : Finite V := Module.finite_of_finite (ZMod 2)
  have : Finite L := Module.finite_of_finite (ZMod 2)
  have : Finite (V ⧸ L) := Module.finite_of_finite (ZMod 2)
  let _ : Fintype (V ⧸ L) := Fintype.ofFinite (V ⧸ L)
  let fib : V ⧸ L → Type _ := fun z ↦ {x : V // L.mkQ x = z ∧ q x = 0}
  let eTot : {x : V | q x = 0} ≃ Σ z : V ⧸ L, fib z :=
    { toFun := fun x ↦ ⟨L.mkQ x.1, ⟨x.1, rfl, x.2⟩⟩, invFun := fun y ↦ ⟨y.2.1, y.2.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, ⟨_, h1, _⟩⟩ ↦ by subst h1; rfl }
  have hcard0 : Nat.card (fib 0) = 2 ^ n := by
    rw [← Nat.card_congr
      { toFun := fun w : L ↦ (⟨w.1, (Submodule.Quotient.mk_eq_zero L).mpr w.2,
          hqL w.1 w.2⟩ : fib 0)
        invFun := fun x ↦ ⟨x.1, (Submodule.Quotient.mk_eq_zero L).mp x.2.1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hLdim]
  have hcard_ne : ∀ z : V ⧸ L, z ≠ 0 → Nat.card (fib z) = 2 ^ (n - 1) := fun z hz ↦ by
    obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective L z
    have hx₀ : x₀ ∉ L := fun hmem ↦ hz ((Submodule.Quotient.mk_eq_zero L).mpr hmem)
    let φ : Module.Dual (ZMod 2) L := (B x₀).comp L.subtype
    have hφ : φ ≠ 0 := fun h0 ↦ hx₀ <| by
      rw [← hLag.orthogonal_eq, mem_orthogonal_iff]
      intro w hw; rw [zmod2_symm_of_isAlt hB w x₀]; exact DFunLike.congr_fun h0 ⟨w, hw⟩
    have hmem_add : ∀ y : V, L.mkQ y = Submodule.Quotient.mk x₀ → x₀ + y ∈ L := fun y hy ↦ by
      have hsub := (Submodule.Quotient.eq L).mp hy
      rwa [sub_eq_add_neg, zmod2_vec_neg_eq_self, add_comm] at hsub
    have hmk_add : ∀ w : L, L.mkQ (x₀ + w.1) = Submodule.Quotient.mk x₀ := fun w ↦ by
      rw [map_add, L.mkQ_apply, L.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr w.2, add_zero]
    let ez : {w : L | φ w = q x₀} ≃ fib (Submodule.Quotient.mk x₀) :=
      { toFun := fun w ↦ ⟨x₀ + w.1.1, hmk_add w.1, by
          have hw : B x₀ w.1.1 = q x₀ := w.2
          rw [hq x₀ w.1.1, hqL w.1.1 w.1.2, add_zero, hw, zmod2_add_self]⟩
        invFun := fun y ↦ ⟨⟨x₀ + y.1, hmem_add y.1 y.2.1⟩, by
          change B x₀ (x₀ + y.1) = q x₀
          have hsum : q y.1 = q x₀ + B x₀ (x₀ + y.1) := by
            conv_lhs => rw [show y.1 = x₀ + (x₀ + y.1) by
              rw [← add_assoc, zmod2_vec_add_self, zero_add]]
            rw [hq x₀ (x₀ + y.1), hqL _ (hmem_add y.1 y.2.1), add_zero]
          rw [y.2.2] at hsum; exact (zmod2_add_eq_zero_iff.mp hsum.symm).symm⟩
        left_inv := fun w ↦ Subtype.ext (Subtype.ext (by
          change x₀ + (x₀ + w.1.1) = w.1.1; rw [← add_assoc, zmod2_vec_add_self, zero_add]))
        right_inv := fun y ↦ Subtype.ext (by
          change x₀ + (x₀ + y.1) = y.1; rw [← add_assoc, zmod2_vec_add_self, zero_add]) }
    rw [← Nat.card_congr ez]; exact natCard_fiber_dual_ne_zero hLdim hφ (q x₀)
  have hQcard : Fintype.card (V ⧸ L) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
      hQdim]
  rw [Nat.card_congr eTot, Nat.card_sigma, ← Finset.insert_erase (Finset.mem_univ (0 : V ⧸ L)),
    Finset.sum_insert (Finset.notMem_erase 0 _), hcard0,
    Finset.sum_congr rfl fun z hz ↦ hcard_ne z (Finset.ne_of_mem_erase hz), Finset.sum_const,
    smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hQcard]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
  calc 2 ^ (m + 1) + (2 ^ (m + 1) - 1) * 2 ^ m
      = (2 + (2 ^ (m + 1) - 1)) * 2 ^ m := by rw [pow_succ', ← add_mul]
    _ = (2 ^ (m + 1) + 1) * 2 ^ m := by congr 1; omega
    _ = 2 ^ (2 * (m + 1) - 1) + 2 ^ m := by rw [add_mul, one_mul, ← pow_add]; congr 2; omega

private lemma isLagrangian_fstSubmodule (n : ℕ) :
    IsLagrangian (stdBinarySymplecticForm n)
      (LinearMap.range (LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2))) := by
  refine (isIsotropic_iff_forall.mpr
      (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; simp)).isLagrangian_of_two_mul_finrank_eq
    (nondegenerate_stdBinarySymplecticForm n) ?_
  rw [LinearMap.finrank_range_of_inj (LinearMap.inl_injective (R := ZMod 2)),
    Module.finrank_fin_fun, finrank_stdBinarySymplecticSpace]

/-- For `1 ≤ n`, the zero locus of `stdEllipticRefinement n` has size
`2 ^ (2 * n - 1) - 2 ^ (n - 1)`. -/
theorem natCard_zeroLocus_stdEllipticRefinement {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {x : (Fin n → ZMod 2) × (Fin n → ZMod 2) | stdEllipticRefinement n x = 0} =
      2 ^ (2 * n - 1) - 2 ^ (n - 1) := by
  classical
  have hn0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn0⟩; let b₀ : Fin n → ZMod 2 := Pi.single i₀ 1
  let fib : (Fin n → ZMod 2) → Type :=
    fun b ↦ {a : Fin n → ZMod 2 // stdEllipticRefinement n (a, b) = 0}
  let eTot : {x : (Fin n → ZMod 2) × (Fin n → ZMod 2) | stdEllipticRefinement n x = 0} ≃
      Σ b : Fin n → ZMod 2, fib b :=
    { toFun := fun x ↦ ⟨x.1.2, ⟨x.1.1, x.2⟩⟩, invFun := fun y ↦ ⟨(y.2.1, y.1), y.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hfib0 : Nat.card (fib b₀) = 0 := by
    have : IsEmpty (fib b₀) := ⟨fun ⟨a, ha⟩ ↦ by
      simp only [stdEllipticRefinement_apply, hn0, ↓reduceDIte,
        AlgebraicGeometry.arfInvariant_apply] at ha
      rw [show (∑ x, a x * b₀ x) = a i₀ by simp [b₀, Pi.single_apply, Finset.sum_ite_eq'],
        show b₀ i₀ = 1 from Pi.single_eq_same i₀ 1, ← add_assoc, zmod2_add_self, zero_add] at ha
      exact one_ne_zero ha⟩
    exact Nat.card_of_isEmpty
  have hfib_ne : ∀ b : Fin n → ZMod 2, b ≠ b₀ → Nat.card (fib b) = 2 ^ (n - 1) := fun b hb ↦ by
    let φ : Module.Dual (ZMod 2) (Fin n → ZMod 2) :=
      ∑ i : Fin n, (b i + if i = i₀ then 1 else 0) • LinearMap.proj i
    have hφ_app : ∀ a, stdEllipticRefinement n (a, b) = φ a + b i₀ := fun a ↦ by
      simp only [stdEllipticRefinement_apply, hn0, ↓reduceDIte,
        AlgebraicGeometry.arfInvariant_apply, φ, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul]
      calc (∑ i, a i * b i) + (a i₀ + b i₀)
          = (∑ i, a i * b i + ∑ i, a i * if i = i₀ then 1 else 0) + b i₀ := by
            simp [Finset.sum_ite_eq', add_assoc]
        _ = (∑ i, (b i + if i = i₀ then 1 else 0) * a i) + b i₀ := by
            rw [← Finset.sum_add_distrib]
            exact congrArg (· + b i₀) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hφ_ne : φ ≠ 0 := fun h0 ↦ hb <| funext fun j ↦ by
      have hj := DFunLike.congr_fun h0 (Pi.single j 1)
      simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
        LinearMap.zero_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hj
      by_cases hji : j = i₀
      · subst hji; simp [b₀, zmod2_add_eq_zero_iff.mp hj]
      · simp only [hji, ↓reduceIte, add_zero] at hj; simp [b₀, hji, hj]
    let e : {a : Fin n → ZMod 2 | φ a = b i₀} ≃ fib b :=
      Equiv.subtypeEquivRight fun a ↦ by rw [Set.mem_ofPred_eq, hφ_app, zmod2_add_eq_zero_iff]
    rw [← Nat.card_congr e]
    exact natCard_fiber_dual_ne_zero (Module.finrank_fin_fun (ZMod 2)) hφ_ne (b i₀)
  rw [Nat.card_congr eTot, Nat.card_sigma, ← Finset.insert_erase (Finset.mem_univ b₀),
    Finset.sum_insert (Finset.notMem_erase b₀ _), hfib0, zero_add,
    Finset.sum_congr rfl fun b hb ↦ hfib_ne b (Finset.ne_of_mem_erase hb), Finset.sum_const,
    smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  calc (2 ^ (m + 1) - 1) * 2 ^ m = 2 ^ (m + 1) * 2 ^ m - 2 ^ m := by rw [Nat.sub_mul, one_mul]
    _ = 2 ^ (2 * (m + 1) - 1) - 2 ^ m := by rw [← pow_add]; congr 2; omega

/-- The Witt index of `stdBinarySymplecticForm n` with `AlgebraicGeometry.arfInvariant n` is `n`. -/
theorem refinementWittIndex_arfInvariant (n : ℕ) :
    (stdBinarySymplecticForm n).refinementWittIndex (AlgebraicGeometry.arfInvariant n) = n := by
  apply le_antisymm
  · obtain ⟨U, hU, -, hd⟩ :=
      exists_isIsotropic_finrank_eq_refinementWittIndex (isModTwoRefinement_arfInvariant n)
    have h2 := two_mul_finrank_le_finrank_of_le_orthogonal
      (nondegenerate_stdBinarySymplecticForm n) hU
    rw [finrank_stdBinarySymplecticSpace] at h2; omega
  · calc n = Module.finrank (ZMod 2)
            (LinearMap.range (LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2))) :=
          (LinearMap.BilinForm.IsLagrangian.finrank_eq (isLagrangian_fstSubmodule n)
            (nondegenerate_stdBinarySymplecticForm n) (finrank_stdBinarySymplecticSpace n)).symm
      _ ≤ _ := le_refinementWittIndex (isLagrangian_fstSubmodule n).isIsotropic
          (by rintro _ ⟨a, rfl⟩; simp)

/-- For `1 ≤ n`, the Witt index of `stdBinarySymplecticForm n` with `stdEllipticRefinement n` is
`n - 1`. -/
theorem refinementWittIndex_stdEllipticRefinement {n : ℕ} (hn : 1 ≤ n) :
    (stdBinarySymplecticForm n).refinementWittIndex (stdEllipticRefinement n) = n - 1 := by
  have hnoLag : ¬ ∃ L, IsLagrangian (stdBinarySymplecticForm n) L ∧
      ∀ x ∈ L, stdEllipticRefinement n x = 0 := fun hLag ↦
    two_pow_sub_ne_add hn ((natCard_zeroLocus_stdEllipticRefinement hn).symm.trans
      (natCard_zeroLocus_of_exists_isLagrangian (isAlt_stdBinarySymplecticForm n)
        (nondegenerate_stdBinarySymplecticForm n) (finrank_stdBinarySymplecticSpace n) hn
        (isModTwoRefinement_stdEllipticRefinement n) hLag))
  apply le_antisymm
  · obtain ⟨U, hU, hqU, hd⟩ :=
      exists_isIsotropic_finrank_eq_refinementWittIndex (isModTwoRefinement_stdEllipticRefinement n)
    have h2 := two_mul_finrank_le_finrank_of_le_orthogonal
      (nondegenerate_stdBinarySymplecticForm n) hU
    rw [finrank_stdBinarySymplecticSpace] at h2
    have hne : Module.finrank (ZMod 2) U ≠ n := fun heq ↦ hnoLag ⟨U,
      hU.isLagrangian_of_two_mul_finrank_eq (nondegenerate_stdBinarySymplecticForm n)
        (by rw [heq, finrank_stdBinarySymplecticSpace]), hqU⟩
    omega
  · let L := LinearMap.range (LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2))
    let hLag := isLagrangian_fstSubmodule n; let hq := isModTwoRefinement_stdEllipticRefinement n
    let K := Submodule.map L.subtype (LinearMap.ker (hq.toLinearOnIsotropic hLag.isIsotropic))
    have hKdim : Module.finrank (ZMod 2) K = n - 1 := by
      rw [Submodule.finrank_map_subtype_eq]
      exact finrank_ker_dual_ne_zero (LinearMap.BilinForm.IsLagrangian.finrank_eq hLag
        (nondegenerate_stdBinarySymplecticForm n) (finrank_stdBinarySymplecticSpace n)) fun h0 ↦
        hnoLag ⟨L, hLag, fun x hx ↦ DFunLike.congr_fun h0 ⟨x, hx⟩⟩
    calc n - 1 = Module.finrank (ZMod 2) K := hKdim.symm
      _ ≤ _ := le_refinementWittIndex (hLag.isIsotropic.mono (Submodule.map_subtype_le L _))
          (by rintro _ ⟨y, hy, rfl⟩; exact LinearMap.mem_ker.mp hy)

private lemma exists_arfInvariant_or_stdEllipticRefinement [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) {q : V → ZMod 2} (hq : B.IsModTwoRefinement q) :
    (∃ φ : B.IsometryEquiv (stdBinarySymplecticForm n),
        ∀ x, q x = AlgebraicGeometry.arfInvariant n (φ x)) ∨
      (∃ φ : B.IsometryEquiv (stdBinarySymplecticForm n),
        ∀ x, q x = stdEllipticRefinement n (φ x)) := by
  obtain ⟨φ₀⟩ := hB.exists_isometryEquiv_stdBinarySymplecticForm hnd hdim
  obtain ⟨c, hc, -⟩ := (isModTwoRefinement_iff_existsUnique_add_bilin
    (nondegenerate_stdBinarySymplecticForm n) (isModTwoRefinement_arfInvariant n)).mp
    (φ₀.symm.isModTwoRefinement_comp_iff.mpr hq)
  have hmc : ∀ v, q (φ₀.symm v) = AlgebraicGeometry.mumfordQuadForm n c v := fun v ↦ by
    simpa [AlgebraicGeometry.mumfordQuadForm_apply,
      ← stdBinarySymplecticForm_eq_symplecticPairing2] using hc v
  rcases zmod2_eq_zero_or_one (AlgebraicGeometry.arfInvariant n c) with hc0 | hc1
  · obtain ⟨ψ, hψ⟩ := exists_isometryEquiv_arfInvariant_of_even n hc0
    exact Or.inl ⟨φ₀.trans ψ, fun x ↦
      ((φ₀.toLinearEquiv.symm_apply_apply x : φ₀.symm (φ₀ x) = x) ▸ hmc (φ₀ x)).trans (hψ (φ₀ x))⟩
  · obtain ⟨ψ, hψ⟩ := exists_isometryEquiv_stdEllipticRefinement_of_odd n hc1
    exact Or.inr ⟨φ₀.trans ψ, fun x ↦
      ((φ₀.toLinearEquiv.symm_apply_apply x : φ₀.symm (φ₀ x) = x) ▸ hmc (φ₀ x)).trans (hψ (φ₀ x))⟩

private lemma natCard_zeroLocus_congr {B₁ : LinearMap.BilinForm (ZMod 2) V₁}
    {B₂ : LinearMap.BilinForm (ZMod 2) V₂} (φ : B₁.IsometryEquiv B₂)
    {q₁ : V₁ → ZMod 2} {q₂ : V₂ → ZMod 2} (hφ : ∀ x, q₁ x = q₂ (φ x)) :
    Nat.card {x : V₁ | q₁ x = 0} = Nat.card {y : V₂ | q₂ y = 0} :=
  Nat.card_congr ((φ : V₁ ≃ₗ[ZMod 2] V₂).toEquiv.subtypeEquiv fun x ↦ by simp [hφ x])

/-- Every quadratic refinement on a `2 * n`-dimensional nondegenerate alternating space (`1 ≤ n`)
has Witt index `n` or `n - 1`. -/
theorem refinementWittIndex_eq_or_sub_one [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) (hn : 1 ≤ n) {q : V → ZMod 2}
    (hq : B.IsModTwoRefinement q) :
    B.refinementWittIndex q = n ∨ B.refinementWittIndex q = n - 1 := by
  rcases exists_arfInvariant_or_stdEllipticRefinement hB hnd hdim hq with ⟨φ, hφ⟩ | ⟨φ, hφ⟩
  · left; rw [show q = AlgebraicGeometry.arfInvariant n ∘ φ from funext hφ,
      φ.refinementWittIndex_comp, refinementWittIndex_arfInvariant]
  · right; rw [show q = stdEllipticRefinement n ∘ φ from funext hφ,
      φ.refinementWittIndex_comp, refinementWittIndex_stdEllipticRefinement hn]

/-- A refinement has Witt index `n` iff it vanishes on some Lagrangian subspace. -/
theorem refinementWittIndex_eq_iff [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) {q : V → ZMod 2} (hq : B.IsModTwoRefinement q) :
    B.refinementWittIndex q = n ↔
      ∃ L : Submodule (ZMod 2) V, IsLagrangian B L ∧ ∀ x ∈ L, q x = 0 := by
  refine ⟨fun hw ↦ ?_, fun ⟨L, hL, hqL⟩ ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨U, hU, hqU, hd⟩ := exists_isIsotropic_finrank_eq_refinementWittIndex hq
    exact ⟨U, hU.isLagrangian_of_two_mul_finrank_eq hnd (by omega), hqU⟩
  · obtain ⟨U, hU, -, hd⟩ := exists_isIsotropic_finrank_eq_refinementWittIndex hq
    have h2 := two_mul_finrank_le_finrank_of_le_orthogonal hnd hU; omega
  · rw [← LinearMap.BilinForm.IsLagrangian.finrank_eq hL hnd hdim]
    exact le_refinementWittIndex hL.isIsotropic hqL

/-- For `1 ≤ n`, a refinement has Witt index `n` iff `|q⁻¹(0)| = 2^(2n-1) + 2^(n-1)`. -/
theorem refinementWittIndex_eq_iff_natCard_eq [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) (hn : 1 ≤ n) {q : V → ZMod 2}
    (hq : B.IsModTwoRefinement q) :
    B.refinementWittIndex q = n ↔
      Nat.card {x : V | q x = 0} = 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by
  refine ⟨fun hw ↦ natCard_zeroLocus_of_exists_isLagrangian hB hnd hdim hn hq
    ((refinementWittIndex_eq_iff hnd hdim hq).mp hw), fun hcard ↦ ?_⟩
  rcases exists_arfInvariant_or_stdEllipticRefinement hB hnd hdim hq with ⟨φ, hφ⟩ | ⟨φ, hφ⟩
  · rw [show q = AlgebraicGeometry.arfInvariant n ∘ φ from funext hφ,
      φ.refinementWittIndex_comp, refinementWittIndex_arfInvariant]
  · exact absurd (((natCard_zeroLocus_congr φ hφ).trans
      (natCard_zeroLocus_stdEllipticRefinement hn)).symm.trans hcard) (two_pow_sub_ne_add hn)

/-- For `1 ≤ n`, a refinement has Witt index `n` iff it is isometric to `arfInvariant n`. -/
theorem refinementWittIndex_eq_iff_nonempty_isometryEquiv [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) (hn : 1 ≤ n) {q : V → ZMod 2}
    (hq : B.IsModTwoRefinement q) :
    B.refinementWittIndex q = n ↔
      Nonempty {φ : B.IsometryEquiv (stdBinarySymplecticForm n) //
        ∀ x, q x = AlgebraicGeometry.arfInvariant n (φ x)} := by
  refine ⟨fun hw ↦ ?_, fun ⟨⟨φ, hφ⟩⟩ ↦ by
    rw [show q = AlgebraicGeometry.arfInvariant n ∘ φ from funext hφ,
      φ.refinementWittIndex_comp, refinementWittIndex_arfInvariant]⟩
  rcases exists_arfInvariant_or_stdEllipticRefinement hB hnd hdim hq with ⟨φ, hφ⟩ | ⟨φ, hφ⟩
  · exact ⟨⟨φ, hφ⟩⟩
  · exfalso; rw [show q = stdEllipticRefinement n ∘ φ from funext hφ,
      φ.refinementWittIndex_comp, refinementWittIndex_stdEllipticRefinement hn] at hw; omega

/-- For `1 ≤ n`, a refinement has Witt index `n - 1` iff no Lagrangian is totally singular. -/
theorem refinementWittIndex_eq_sub_one_iff [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) (hn : 1 ≤ n) {q : V → ZMod 2}
    (hq : B.IsModTwoRefinement q) :
    B.refinementWittIndex q = n - 1 ↔
      ∀ L : Submodule (ZMod 2) V, IsLagrangian B L → ∃ x ∈ L, q x ≠ 0 := by
  have hor := refinementWittIndex_eq_or_sub_one hB hnd hdim hn hq
  have heq := refinementWittIndex_eq_iff hnd hdim hq
  refine ⟨fun hw L hL ↦ by by_contra! hz; have := heq.mpr ⟨L, hL, hz⟩; omega,
    fun hall ↦ hor.resolve_left fun h1 ↦ ?_⟩
  obtain ⟨L, hL, hz⟩ := heq.mp h1; obtain ⟨x, hxL, hne⟩ := hall L hL; exact hne (hz x hxL)

/-- For `1 ≤ n`, a refinement has Witt index `n - 1` iff `|q⁻¹(0)| = 2^(2n-1) - 2^(n-1)`. -/
theorem refinementWittIndex_eq_sub_one_iff_natCard_eq [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) (hn : 1 ≤ n) {q : V → ZMod 2}
    (hq : B.IsModTwoRefinement q) :
    B.refinementWittIndex q = n - 1 ↔
      Nat.card {x : V | q x = 0} = 2 ^ (2 * n - 1) - 2 ^ (n - 1) := by
  refine ⟨fun hw ↦ ?_,
    fun hcard ↦ (refinementWittIndex_eq_or_sub_one hB hnd hdim hn hq).resolve_left fun h1 ↦
      two_pow_sub_ne_add hn (hcard.symm.trans
        ((refinementWittIndex_eq_iff_natCard_eq hB hnd hdim hn hq).mp h1))⟩
  rcases exists_arfInvariant_or_stdEllipticRefinement hB hnd hdim hq with ⟨φ, hφ⟩ | ⟨φ, hφ⟩
  · exfalso; rw [show q = AlgebraicGeometry.arfInvariant n ∘ φ from funext hφ,
      φ.refinementWittIndex_comp, refinementWittIndex_arfInvariant] at hw; omega
  · exact (natCard_zeroLocus_congr φ hφ).trans (natCard_zeroLocus_stdEllipticRefinement hn)

/-- For `1 ≤ n`, a refinement has Witt index `n - 1` iff it is isometric to
`stdEllipticRefinement n`. -/
theorem refinementWittIndex_eq_sub_one_iff_nonempty_isometryEquiv [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) (hn : 1 ≤ n) {q : V → ZMod 2}
    (hq : B.IsModTwoRefinement q) :
    B.refinementWittIndex q = n - 1 ↔
      Nonempty {φ : B.IsometryEquiv (stdBinarySymplecticForm n) //
        ∀ x, q x = stdEllipticRefinement n (φ x)} := by
  refine ⟨fun hw ↦ ?_, fun ⟨⟨φ, hφ⟩⟩ ↦ by
    rw [show q = stdEllipticRefinement n ∘ φ from funext hφ,
      φ.refinementWittIndex_comp, refinementWittIndex_stdEllipticRefinement hn]⟩
  rcases exists_arfInvariant_or_stdEllipticRefinement hB hnd hdim hq with ⟨φ, hφ⟩ | ⟨φ, hφ⟩
  · exfalso; rw [show q = AlgebraicGeometry.arfInvariant n ∘ φ from funext hφ,
      φ.refinementWittIndex_comp, refinementWittIndex_arfInvariant] at hw; omega
  · exact ⟨⟨φ, hφ⟩⟩

/-- Embedded kernel of `hq.toLinearOnIsotropic hU` equals `{x ∈ U | q x = 0}`. -/
theorem coe_map_ker_toLinearOnIsotropic {B : LinearMap.BilinForm (ZMod 2) V} {q : V → ZMod 2}
    (hq : B.IsModTwoRefinement q) {U : Submodule (ZMod 2) V} (hU : IsIsotropic B U) :
    (Submodule.map U.subtype (LinearMap.ker (hq.toLinearOnIsotropic hU)) : Set V) =
      {x : V | x ∈ U ∧ q x = 0} := by
  ext x; exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨hxy ▸ y.2, hxy ▸ hy⟩, fun ⟨hxU, hqx⟩ ↦ ⟨⟨x, hxU⟩, hqx, rfl⟩⟩

/-- When `1 ≤ n` and `B.refinementWittIndex q = n - 1`, `q` vanishes on a rank-`(n - 1)`
hyperplane of every Lagrangian subspace `L`. -/
theorem finrank_ker_on_lagrangian_of_wittIndex_sub_one [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) (hn : 1 ≤ n) {q : V → ZMod 2}
    (hq : B.IsModTwoRefinement q) (hw : B.refinementWittIndex q = n - 1)
    {L : Submodule (ZMod 2) V} (hL : IsLagrangian B L) :
    Module.finrank (ZMod 2)
        (Submodule.map L.subtype (LinearMap.ker (hq.toLinearOnIsotropic hL.isIsotropic))) =
      n - 1 := by
  rw [Submodule.finrank_map_subtype_eq]
  refine finrank_ker_dual_ne_zero (LinearMap.BilinForm.IsLagrangian.finrank_eq hL hnd hdim)
    fun h0 ↦ ?_
  obtain ⟨x, hxL, hqx⟩ := (refinementWittIndex_eq_sub_one_iff hB hnd hdim hn hq).mp hw L hL
  exact hqx (DFunLike.congr_fun h0 ⟨x, hxL⟩)

/-- Shifting a Witt-index-`n` refinement `q₀` by `B v ·` yields Witt index `n - 1` iff `q₀ v = 1`.
-/
theorem refinementWittIndex_add_bilin_eq_sub_one_iff [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) (hn : 1 ≤ n) {q₀ : V → ZMod 2}
    (hq₀ : B.IsModTwoRefinement q₀) (hw₀ : B.refinementWittIndex q₀ = n) (v : V) :
    B.refinementWittIndex (fun w ↦ q₀ w + B v w) = n - 1 ↔ q₀ v = 1 := by
  obtain ⟨⟨φ, hφ⟩⟩ :=
    (refinementWittIndex_eq_iff_nonempty_isometryEquiv hB hnd hdim hn hq₀).mp hw₀
  have hshift : (fun w ↦ q₀ w + B v w) = AlgebraicGeometry.mumfordQuadForm n (φ v) ∘ φ :=
    funext fun w ↦ by
      rw [Function.comp_apply, AlgebraicGeometry.mumfordQuadForm_apply,
        ← stdBinarySymplecticForm_eq_symplecticPairing2, φ.map_app, hφ w]
  rw [hshift, φ.refinementWittIndex_comp, hφ v]
  rcases zmod2_eq_zero_or_one (AlgebraicGeometry.arfInvariant n (φ v)) with h0 | h1
  · obtain ⟨ψ, hψ⟩ := exists_isometryEquiv_arfInvariant_of_even n h0
    rw [show AlgebraicGeometry.mumfordQuadForm n (φ v) = AlgebraicGeometry.arfInvariant n ∘ ψ
        from funext hψ, ψ.refinementWittIndex_comp, refinementWittIndex_arfInvariant, h0]
    exact ⟨fun h ↦ by omega, fun h ↦ absurd h zero_ne_one⟩
  · obtain ⟨ψ, hψ⟩ := exists_isometryEquiv_stdEllipticRefinement_of_odd n h1
    rw [show AlgebraicGeometry.mumfordQuadForm n (φ v) = stdEllipticRefinement n ∘ ψ
        from funext hψ, ψ.refinementWittIndex_comp,
      refinementWittIndex_stdEllipticRefinement hn, h1]
    simp

/-- Shifting a Witt-index-`n` refinement `q₀` by `B v ·` preserves Witt index `n` iff `q₀ v = 0`.
-/
theorem refinementWittIndex_add_bilin_eq_iff [FiniteDimensional (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {n : ℕ}
    (hdim : Module.finrank (ZMod 2) V = 2 * n) (hn : 1 ≤ n) {q₀ : V → ZMod 2}
    (hq₀ : B.IsModTwoRefinement q₀) (hw₀ : B.refinementWittIndex q₀ = n) (v : V) :
    B.refinementWittIndex (fun w ↦ q₀ w + B v w) = n ↔ q₀ v = 0 := by
  have hq : B.IsModTwoRefinement (fun w ↦ q₀ w + B v w) := fun x y ↦ by
    dsimp only; rw [hq₀ x y, map_add]; ring
  have hor := refinementWittIndex_eq_or_sub_one hB hnd hdim hn hq
  have hsub := refinementWittIndex_add_bilin_eq_sub_one_iff hB hnd hdim hn hq₀ hw₀ v
  rcases zmod2_eq_zero_or_one (q₀ v) with h0 | h1
  · exact ⟨fun _ ↦ h0, fun _ ↦ hor.resolve_right fun heq ↦ zero_ne_one (h0 ▸ hsub.mp heq)⟩
  · rw [hsub.mpr h1, h1]; exact ⟨fun h ↦ by omega, fun h ↦ absurd h one_ne_zero⟩

end WittIndexAndArf

end BilinForm

end LinearMap

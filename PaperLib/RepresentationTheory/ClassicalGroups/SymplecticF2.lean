module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.Combinatorics.BooleanFunction.SymplecticCard
public import PaperLib.Combinatorics.BooleanFunction.SymplecticForm
public import PaperLib.LinearAlgebra.BilinearForm.WittExtension
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

import Mathlib.FieldTheory.Finiteness
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Order, Class-2B Involutions, and Isotropic Geometry of $\mathrm{Sp}(6, \mathbb{F}_2)$

This module develops the finite-field symplectic group $\mathrm{Sp}(2m, \mathbb{F}_2)$ realized as
`TauCeti.GLSymplecticFin m (ZMod 2)`, together with the class-2B involution geometry in
$\mathrm{Sp}(6, \mathbb{F}_2)$:

1. **Order of $\mathrm{Sp}(2m, \mathbb{F}_2)$ and $|\mathrm{Sp}(6, \mathbb{F}_2)| = 1451520$**:
   a symplectic-basis isometry between `TauCeti.stdJFinBilin m (ZMod 2)` and
   `BooleanFunction.offDiagSymplecticBilin (m + m)` yields the group isomorphism
   `TauCeti.glSymplecticFinZModTwoMulEquivOffDiag` and the exact cardinality formula
   `TauCeti.natCard_glSymplecticFin_zmod_two`, specializing to `1451520` at $m = 3$.
2. **Class-2B representative and centralizer–stabilizer identity**:
   the concrete block-diagonal permutation involution `TauCeti.sp6F2Class2BRep` has $2$-dimensional
   totally isotropic displacement image `TauCeti.sp6F2Class2BImSubspace`, centralizer equal to the
   setwise stabilizer of that plane (`TauCeti.centralizer_sp6F2Class2BRep_eq_stabilizer`), and
   exact centralizer order `4608` (`TauCeti.natCard_centralizer_sp6F2Class2BRep`) from the `315`
   isotropic planes (`TauCeti.card_isotropicPlaneSp6`).

The complete four-class involution classification (`2A`, `2B`, `2C`, `2D`) is developed in
`PaperLib.RepresentationTheory.ClassicalGroups.SymplecticF2Classes`, and the $15$-dimensional
irreducible complex representation `TauCeti.sp6F2Rep15` with class-2B fixed-space codimension $4$
is developed in `PaperLib.RepresentationTheory.ClassicalGroups.SymplecticF2Rep15`.

## Main declarations

* `TauCeti.stdJFinBilin`, `TauCeti.isAlt_stdJFinBilin`, `TauCeti.nondegenerate_stdJFinBilin`,
  `TauCeti.glSymplecticFinMulEquivIsometryGroup`,
  `TauCeti.glSymplecticFinZModTwoMulEquivOffDiag`,
  `TauCeti.natCard_glSymplecticFin_zmod_two`,
  `TauCeti.natCard_glSymplecticFin_three_zmod_two`
* `TauCeti.sp6F2Class2BMatrix`, `TauCeti.sp6F2Class2BRep`, `TauCeti.sp6F2Class2BRep_sq`,
  `TauCeti.sp6F2Class2BRep_ne_one`, `TauCeti.orderOf_sp6F2Class2BRep`,
  `TauCeti.sp6F2Class2BImSubspace`, `TauCeti.finrank_sp6F2Class2BImSubspace`,
  `TauCeti.isTotallyIsotropic_sp6F2Class2BImSubspace`
* `TauCeti.centralizer_sp6F2Class2BRep_eq_stabilizer`,
  `TauCeti.centralizer_sp6F2Class2BRep_eq_stabilizer_isotropicPlane`, `TauCeti.IsotropicPlaneSp6`,
  `TauCeti.isPretransitive_sp6F2_isotropicPlane`, `TauCeti.card_isotropicPlaneSp6`,
  `TauCeti.natCard_centralizer_sp6F2Class2BRep`
-/

@[expose] public section

open Finset Matrix PaperLib.LinearMap.BilinForm

namespace TauCeti

/-! ### Section 1: Isometry-group bridge and cardinality of $\mathrm{Sp}(2m, \mathbb{F}_2)$ -/

section SymplecticF2Order

/-- The standard alternating bilinear form $\omega_m(u, v) = u^\top J_m v$ on
`Fin (m + m) → R` associated to `TauCeti.JFin m R`. -/
def stdJFinBilin (m : ℕ) (R : Type*) [CommRing R] :
    LinearMap.BilinForm R (Fin (m + m) → R) :=
  Matrix.toBilin' (JFin m R)

/-- Definitional expansion of `TauCeti.stdJFinBilin`. -/
theorem stdJFinBilin_def (m : ℕ) (R : Type*) [CommRing R] :
    stdJFinBilin m R = Matrix.toBilin' (JFin m R) := rfl

@[simp, grind =]
theorem stdJFinBilin_apply {m : ℕ} {R : Type*} [CommRing R] (u v : Fin (m + m) → R) :
    stdJFinBilin m R u v = u ⬝ᵥ (JFin m R *ᵥ v) :=
  Matrix.toBilin'_apply' (JFin m R) u v

/-- `TauCeti.stdJFinBilin` is alternating. -/
theorem isAlt_stdJFinBilin (m : ℕ) (R : Type*) [CommRing R] : (stdJFinBilin m R).IsAlt :=
  fun v ↦ by rw [stdJFinBilin_apply, dotProduct_JFin_mulVec_self]

/-- Over a field, `TauCeti.stdJFinBilin` is nondegenerate. -/
theorem nondegenerate_stdJFinBilin (m : ℕ) (K : Type*) [Field K] :
    (stdJFinBilin m K).Nondegenerate := by
  have hsep : (stdJFinBilin m K).SeparatingLeft := fun u hu ↦ by
    have hmul : u ᵥ* JFin m K = 0 := by
      ext j
      have h := hu (Pi.single j 1)
      rw [stdJFinBilin_apply, Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at h
      exact h
    have hinv := congrArg (· ᵥ* JFin m K) hmul
    rwa [Matrix.vecMul_vecMul, JFin_mul_self, Matrix.vecMul_neg, Matrix.vecMul_one,
      Matrix.zero_vecMul, neg_eq_zero] at hinv
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
    rw [stdJFinBilin_apply, dotProduct_JFin_mulVec_eq_neg, ← stdJFinBilin_apply, hv u, neg_zero]⟩

private lemma dotProduct_mulVec_bilin {n : Type*} [Fintype n] {R : Type*} [CommRing R]
    (M J : Matrix n n R) (u v : n → R) :
    (M *ᵥ u) ⬝ᵥ (J *ᵥ (M *ᵥ v)) = u ⬝ᵥ ((Mᵀ * J * M) *ᵥ v) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Canonical group isomorphism identifying `TauCeti.GLSymplecticFin m R` with the isometry group
`(stdJFinBilin m R).isometryGroup`. -/
def glSymplecticFinMulEquivIsometryGroup (m : ℕ) (R : Type*) [CommRing R] :
    GLSymplecticFin m R ≃* (stdJFinBilin m R).isometryGroup where
  toFun g :=
    ⟨{ toLinearMap := (g.1.val : Matrix (Fin (m + m)) (Fin (m + m)) R).mulVecLin
       invFun := (g.1.inv : Matrix (Fin (m + m)) (Fin (m + m)) R).mulVecLin
       left_inv := fun v ↦ by
         change g.1.inv *ᵥ (g.1.val *ᵥ v) = v
         rw [Matrix.mulVec_mulVec, g.1.inv_val, Matrix.one_mulVec]
       right_inv := fun v ↦ by
         change g.1.val *ᵥ (g.1.inv *ᵥ v) = v
         rw [Matrix.mulVec_mulVec, g.1.val_inv, Matrix.one_mulVec] }, by
      rw [LinearMap.BilinForm.mem_isometryGroup_iff]; intro u v
      simp only [stdJFinBilin_apply, LinearEquiv.coe_mk, Matrix.mulVecLin_apply]
      rw [dotProduct_mulVec_bilin, GLSymplecticFin.mem_iff'.mp g.2]⟩
  invFun e :=
    ⟨Units.mk (LinearMap.toMatrix' (e.1.toLinearMap : (Fin (m + m) → R) →ₗ[R] (Fin (m + m) → R)))
        (LinearMap.toMatrix' (e.1.symm.toLinearMap : (Fin (m + m) → R) →ₗ[R] (Fin (m + m) → R)))
        (by rw [← LinearMap.toMatrix'_comp,
              show e.1.toLinearMap.comp e.1.symm.toLinearMap = LinearMap.id by ext v; simp,
              LinearMap.toMatrix'_id])
        (by rw [← LinearMap.toMatrix'_comp,
              show e.1.symm.toLinearMap.comp e.1.toLinearMap = LinearMap.id by ext v; simp,
              LinearMap.toMatrix'_id]), by
      rw [GLSymplecticFin.mem_iff']
      set M := LinearMap.toMatrix' e.1.toLinearMap
      have hM : ∀ v, M *ᵥ v = e.1 v := fun v ↦ by
        simpa only [M, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
          LinearEquiv.coe_toLinearMap] using
          LinearMap.congr_fun (Matrix.toLin'_toMatrix' e.1.toLinearMap) v
      change Mᵀ * JFin m R * M = JFin m R; ext i j
      have hij := LinearMap.BilinForm.mem_isometryGroup_iff.mp e.2 (Pi.single i 1) (Pi.single j 1)
      simp only [stdJFinBilin_apply] at hij
      rw [← hM (Pi.single i 1), ← hM (Pi.single j 1), dotProduct_mulVec_bilin] at hij
      simpa [dotProduct_single, Matrix.mulVec_single] using hij⟩
  left_inv g := Subtype.ext (Units.ext (by
    ext i j; simp [LinearMap.toMatrix'_apply, Matrix.mulVec_single]))
  right_inv e := Subtype.ext (LinearEquiv.ext fun v ↦ by
    simpa only [LinearEquiv.coe_mk, Matrix.mulVecLin_apply, Matrix.toLin'_apply',
      LinearEquiv.coe_toLinearMap] using
      LinearMap.congr_fun (Matrix.toLin'_toMatrix' e.1.toLinearMap) v)
  map_mul' g₁ g₂ := Subtype.ext (LinearEquiv.ext fun v ↦ by
    change (g₁.1.val * g₂.1.val) *ᵥ v = g₁.1.val *ᵥ (g₂.1.val *ᵥ v)
    exact (Matrix.mulVec_mulVec v g₁.1.val g₂.1.val).symm)

@[simp, grind =]
theorem coe_glSymplecticFinMulEquivIsometryGroup_apply {m : ℕ} {R : Type*} [CommRing R]
    (g : GLSymplecticFin m R) (v : Fin (m + m) → R) :
    (glSymplecticFinMulEquivIsometryGroup m R g : (Fin (m + m) → R) ≃ₗ[R] (Fin (m + m) → R)) v =
      (g.1.val : Matrix (Fin (m + m)) (Fin (m + m)) R) *ᵥ v := by
  simp [glSymplecticFinMulEquivIsometryGroup]

@[simp, grind =]
theorem coe_glSymplecticFinMulEquivIsometryGroup_symm_mulVec {m : ℕ} {R : Type*} [CommRing R]
    (e : (stdJFinBilin m R).isometryGroup) (v : Fin (m + m) → R) :
    (((glSymplecticFinMulEquivIsometryGroup m R).symm e).1.val :
        Matrix (Fin (m + m)) (Fin (m + m)) R) *ᵥ v =
      (e : (Fin (m + m) → R) ≃ₗ[R] (Fin (m + m) → R)) v := by
  change LinearMap.toMatrix' e.1.toLinearMap *ᵥ v = e.1 v
  simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, LinearEquiv.coe_toLinearMap] using
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' e.1.toLinearMap) v

/-- Group isomorphism $\mathrm{Sp}(2m, \mathbb{F}_2) \simeq^*
\mathrm{BooleanFunction.offDiagSymplecticGroup}\,(m + m)$ induced by a symplectic-basis isometry
between `TauCeti.JFin m (ZMod 2)` and `BooleanFunction.offDiagSymplecticBilin (m + m)`. -/
noncomputable def glSymplecticFinZModTwoMulEquivOffDiag (m : ℕ) :
    GLSymplecticFin m (ZMod 2) ≃* BooleanFunction.offDiagSymplecticGroup (m + m) :=
  let hex : Nonempty ((stdJFinBilin m (ZMod 2)).IsometryEquiv
      (BooleanFunction.offDiagSymplecticBilin (m + m))) := by
    obtain ⟨k, b, hb⟩ :=
      (BooleanFunction.isAlt_offDiagSymplecticBilin (m + m)).exists_basis_toMatrix_eq_J
        (BooleanFunction.nondegenerate_offDiagSymplecticBilin_iff.mpr (Even.add_self m))
    have hk : k = m := by
      have hcard := Module.finrank_eq_card_basis b
      simp only [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin] at hcard; omega
    subst hk
    let b₀ : Module.Basis (Fin k ⊕ Fin k) (ZMod 2) (Fin (k + k) → ZMod 2) :=
      (Pi.basisFun (ZMod 2) (Fin (k + k))).reindex finSumFinEquiv.symm
    have hb₀ : LinearMap.BilinForm.toMatrix b₀ (stdJFinBilin k (ZMod 2)) =
        Matrix.J (Fin k) (ZMod 2) := by
      ext i j
      simp only [LinearMap.BilinForm.toMatrix_apply, b₀, Module.Basis.reindex_apply,
        Equiv.symm_symm, Pi.basisFun_apply, stdJFinBilin_apply, JFin_eq_submatrix,
        Matrix.mulVec_single]
      simp
    exact ⟨b₀.isometryEquivOfToMatrixEq b (hb₀.trans hb.symm)⟩
  let φ := Classical.choice hex
  (glSymplecticFinMulEquivIsometryGroup m (ZMod 2)).trans
    ((LinearMap.BilinForm.isometryGroupCongr (stdJFinBilin m (ZMod 2)) φ.toLinearEquiv).trans
      (MulEquiv.subgroupCongr (by
        rw [BooleanFunction.offDiagSymplecticGroup_eq_isometryGroup]; congr 1
        refine LinearMap.ext₂ fun u v ↦ ?_
        have h := (φ.map_app (φ.symm v) (φ.symm u)).symm
        simp only [LinearMap.BilinForm.congr_apply]
        rw [φ.apply_symm_apply, φ.apply_symm_apply] at h
        exact h)))

/-- Exact product formula for the order of $\mathrm{Sp}(2m, \mathbb{F}_2)$:
$|\mathrm{Sp}(2m, \mathbb{F}_2)| = \prod_{j=0}^{m-1} (2^{2(j+1)} - 1)\, 2^{2(j+1) - 1}$. -/
theorem natCard_glSymplecticFin_zmod_two (m : ℕ) :
    Nat.card (GLSymplecticFin m (ZMod 2)) =
      ∏ j ∈ Finset.range m, ((2 ^ (2 * (j + 1)) - 1) * 2 ^ (2 * (j + 1) - 1)) := by
  rw [Nat.card_congr (glSymplecticFinZModTwoMulEquivOffDiag m).toEquiv,
    BooleanFunction.natCard_offDiagSymplecticGroup (Even.add_self m),
    show (m + m) / 2 = m by omega]

/-- Exact order of $\mathrm{Sp}(6, \mathbb{F}_2)$: $|\mathrm{Sp}(6, \mathbb{F}_2)| = 1451520$. -/
theorem natCard_glSymplecticFin_three_zmod_two :
    Nat.card (GLSymplecticFin 3 (ZMod 2)) = 1451520 := by
  rw [natCard_glSymplecticFin_zmod_two 3]; norm_num [Finset.prod_range_succ]

end SymplecticF2Order

/-! ### Section 2: Class-2B representative, centralizer–stabilizer identity, and isotropic counts -/

section Class2BAndIsotropicGeometry

/-- Standard alternating bilinear form $\omega$ on $\mathbb{F}_2^6$. -/
abbrev sp6F2Bilin : LinearMap.BilinForm (ZMod 2) (Fin 6 → ZMod 2) :=
  stdJFinBilin 3 (ZMod 2)

/-- Underlying $6 \times 6$ matrix of an element of $\mathrm{Sp}(6, \mathbb{F}_2)$. -/
abbrev sp6Mat (g : GLSymplecticFin 3 (ZMod 2)) : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  ((g : GL (Fin 6) (ZMod 2)) : Matrix (Fin 6) (Fin 6) (ZMod 2))

@[simp]
theorem sp6Mat_one : sp6Mat 1 = 1 := rfl

@[simp]
theorem sp6Mat_mul (g h : GLSymplecticFin 3 (ZMod 2)) :
    sp6Mat (g * h) = sp6Mat g * sp6Mat h := rfl

@[simp]
theorem sp6Mat_mul_inv (g : GLSymplecticFin 3 (ZMod 2)) : sp6Mat g * sp6Mat g⁻¹ = 1 := by
  rw [← sp6Mat_mul, mul_inv_cancel, sp6Mat_one]

@[simp]
theorem sp6Mat_inv_mul (g : GLSymplecticFin 3 (ZMod 2)) : sp6Mat g⁻¹ * sp6Mat g = 1 := by
  rw [← sp6Mat_mul, inv_mul_cancel, sp6Mat_one]

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Symmetry of `TauCeti.sp6F2Bilin` over $\mathbb{F}_2$. -/
theorem sp6F2Bilin_comm (u v : Fin 6 → ZMod 2) :
    sp6F2Bilin u v = sp6F2Bilin v u := by
  rw [stdJFinBilin_apply, stdJFinBilin_apply]
  exact (dotProduct_JFin_mulVec_eq_neg (m := 3) (R := ZMod 2) v u).trans (CharTwo.neg_eq _)

/-- `TauCeti.sp6F2Bilin` vanishes on the diagonal. -/
@[simp]
theorem sp6F2Bilin_self (u : Fin 6 → ZMod 2) : sp6F2Bilin u u = 0 :=
  isAlt_stdJFinBilin 3 (ZMod 2) u

/-- Symplectic invariance of `TauCeti.sp6F2Bilin` under `TauCeti.GLSymplecticFin 3 (ZMod 2)`. -/
@[simp]
theorem sp6F2Bilin_map (g : GLSymplecticFin 3 (ZMod 2)) (u v : Fin 6 → ZMod 2) :
    sp6F2Bilin (sp6Mat g *ᵥ u) (sp6Mat g *ᵥ v) = sp6F2Bilin u v := by
  simpa only [coe_glSymplecticFinMulEquivIsometryGroup_apply] using
    (LinearMap.BilinForm.mem_isometryGroup_iff.mp
      (glSymplecticFinMulEquivIsometryGroup 3 (ZMod 2) g).2) u v

/-- Explicit coordinate expansion of the standard symplectic form `TauCeti.sp6F2Bilin`. -/
theorem sp6F2Bilin_apply_explicit (u v : Fin 6 → ZMod 2) :
    sp6F2Bilin u v =
      u 0 * v 3 + u 1 * v 4 + u 2 * v 5 + u 3 * v 0 + u 4 * v 1 + u 5 * v 2 := by
  rw [stdJFinBilin_apply]
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv (m := 3) (n := 3)
  have hmul : JFin 3 (ZMod 2) *ᵥ v = (J (Fin 3) (ZMod 2) *ᵥ (v ∘ e)) ∘ e.symm := by
    have hv : v = (v ∘ e) ∘ e.symm := by ext k; simp
    conv_lhs => rw [hv]
    rw [JFin_eq_submatrix, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
      Function.comp_assoc, e.symm_comp_self, Function.comp_id]
  rw [hmul, dotProduct, ← e.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Matrix.J, Matrix.fromBlocks_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add, add_zero,
    Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, CharTwo.neg_eq]
  change u (e (Sum.inl 0)) * v (e (Sum.inr 0)) + u (e (Sum.inl 1)) * v (e (Sum.inr 1)) +
      u (e (Sum.inl 2)) * v (e (Sum.inr 2)) + (u (e (Sum.inr 0)) * v (e (Sum.inl 0)) +
      u (e (Sum.inr 1)) * v (e (Sum.inl 1)) + u (e (Sum.inr 2)) * v (e (Sum.inl 2))) = _
  have hv : e (Sum.inl 0) = 0 ∧ e (Sum.inl 1) = 1 ∧ e (Sum.inl 2) = 2 ∧
      e (Sum.inr 0) = 3 ∧ e (Sum.inr 1) = 4 ∧ e (Sum.inr 2) = 5 := by decide
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2]; ring

/-- Coordinate permutation $(1\;2)(4\;5)$ on $\mathrm{Fin}\,6$ underlying the class-2B
involution. -/
def sp6F2Class2BPerm : Equiv.Perm (Fin 6) :=
  Equiv.swap (1 : Fin 6) 2 * Equiv.swap (4 : Fin 6) 5

/-- Concrete block-diagonal permutation matrix $\mathrm{diag}(P, P) \in M_6(\mathbb{F}_2)$
swapping $1 \leftrightarrow 2$ and $4 \leftrightarrow 5$ while fixing $0$ and $3$. -/
def sp6F2Class2BMatrix : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = sp6F2Class2BPerm j then 1 else 0

/-- Definitional expansion of `TauCeti.sp6F2Class2BMatrix`. -/
theorem sp6F2Class2BMatrix_def :
    sp6F2Class2BMatrix = Matrix.of fun i j ↦ if i = sp6F2Class2BPerm j then 1 else 0 := rfl

@[simp, grind =]
theorem sp6F2Class2BMatrix_apply (i j : Fin 6) :
    sp6F2Class2BMatrix i j = if i = sp6F2Class2BPerm j then 1 else 0 := rfl

private lemma sp6F2Class2BPerm_involutive (i : Fin 6) :
    sp6F2Class2BPerm (sp6F2Class2BPerm i) = i := by fin_cases i <;> decide

private lemma sp6F2Class2BMatrix_mulVec (v : Fin 6 → ZMod 2) (i : Fin 6) :
    (sp6F2Class2BMatrix *ᵥ v) i = v (sp6F2Class2BPerm i) := by
  simp only [Matrix.mulVec, dotProduct, sp6F2Class2BMatrix_apply]
  rw [Finset.sum_eq_single (sp6F2Class2BPerm i)]
  · simp [sp6F2Class2BPerm_involutive]
  · intro j _ hj
    simp [show i ≠ sp6F2Class2BPerm j from fun h ↦ hj (by rw [h, sp6F2Class2BPerm_involutive])]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `TauCeti.sp6F2Class2BMatrix` is an involution. -/
theorem sp6F2Class2BMatrix_mul_self : sp6F2Class2BMatrix * sp6F2Class2BMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `TauCeti.sp6F2Class2BMatrix` preserves the standard symplectic form $J_3$. -/
theorem sp6F2Class2BMatrix_mem_symplectic :
    sp6F2Class2BMatrixᵀ * JFin 3 (ZMod 2) * sp6F2Class2BMatrix = JFin 3 (ZMod 2) := by
  have hpres : ∀ u v, sp6F2Bilin (sp6F2Class2BMatrix *ᵥ u) (sp6F2Class2BMatrix *ᵥ v) =
      sp6F2Bilin u v := fun u v ↦ by
    rw [sp6F2Bilin_apply_explicit, sp6F2Bilin_apply_explicit]
    simp only [sp6F2Class2BMatrix_mulVec]
    have hvals : sp6F2Class2BPerm 0 = 0 ∧ sp6F2Class2BPerm 1 = 2 ∧ sp6F2Class2BPerm 2 = 1 ∧
        sp6F2Class2BPerm 3 = 3 ∧ sp6F2Class2BPerm 4 = 5 ∧ sp6F2Class2BPerm 5 = 4 := by decide
    rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.1, hvals.2.2.2.2.2]; ring
  ext i j
  have h := hpres (Pi.single i 1) (Pi.single j 1)
  rw [stdJFinBilin_apply, stdJFinBilin_apply, dotProduct_mulVec_bilin, Matrix.mulVec_single,
    Matrix.mulVec_single, single_dotProduct, single_dotProduct] at h
  simpa using h

/-- Concrete class-2B involution representative in $\mathrm{Sp}(6, \mathbb{F}_2)$ acting by
swapping coordinates $1 \leftrightarrow 2$ and $4 \leftrightarrow 5$. -/
def sp6F2Class2BRep : GLSymplecticFin 3 (ZMod 2) :=
  ⟨Units.mk sp6F2Class2BMatrix sp6F2Class2BMatrix
      sp6F2Class2BMatrix_mul_self sp6F2Class2BMatrix_mul_self,
    GLSymplecticFin.mem_iff'.mpr sp6F2Class2BMatrix_mem_symplectic⟩

@[simp, grind =]
theorem coe_sp6F2Class2BRep : sp6Mat sp6F2Class2BRep = sp6F2Class2BMatrix := rfl

/-- `TauCeti.sp6F2Class2BRep` squares to the identity. -/
@[simp]
theorem sp6F2Class2BRep_sq : sp6F2Class2BRep ^ 2 = 1 := by
  rw [sq]; exact Subtype.ext (Units.ext sp6F2Class2BMatrix_mul_self)

/-- `TauCeti.sp6F2Class2BRep` is non-identity. -/
theorem sp6F2Class2BRep_ne_one : sp6F2Class2BRep ≠ 1 := fun h ↦ by
  have h12 : sp6F2Class2BMatrix 1 2 = (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) 1 2 :=
    congrFun (congrFun (congrArg sp6Mat h) 1) 2
  revert h12; decide

/-- `TauCeti.sp6F2Class2BRep` has exact order $2$. -/
@[simp]
theorem orderOf_sp6F2Class2BRep : orderOf sp6F2Class2BRep = 2 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp
    (orderOf_dvd_of_pow_eq_one sp6F2Class2BRep_sq) with h1 | h2
  · exact absurd (orderOf_eq_one_iff.mp h1) sp6F2Class2BRep_ne_one
  · exact h2

/-- Displacement operator $g - I$ on $\mathbb{F}_2^6$ for $g \in \mathrm{Sp}(6, \mathbb{F}_2)$. -/
def sp6DispLin (g : GLSymplecticFin 3 (ZMod 2)) :
    (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
  (sp6Mat g).mulVecLin - LinearMap.id

/-- Definitional expansion of `TauCeti.sp6DispLin`. -/
theorem sp6DispLin_def (g : GLSymplecticFin 3 (ZMod 2)) :
    sp6DispLin g = (sp6Mat g).mulVecLin - LinearMap.id := rfl

@[simp, grind =]
theorem sp6DispLin_apply (g : GLSymplecticFin 3 (ZMod 2)) (v : Fin 6 → ZMod 2) :
    sp6DispLin g v = sp6Mat g *ᵥ v + v := by
  ext i; simp [sp6DispLin_def, CharTwo.sub_eq_add]

/-- Displacement image subspace $\mathrm{im}(X - I) \le \mathbb{F}_2^6$ of
`TauCeti.sp6F2Class2BRep`. -/
def sp6F2Class2BImSubspace : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  LinearMap.range (sp6DispLin sp6F2Class2BRep)

/-- Definitional expansion of `TauCeti.sp6F2Class2BImSubspace`. -/
theorem sp6F2Class2BImSubspace_def :
    sp6F2Class2BImSubspace =
      LinearMap.range ((sp6Mat sp6F2Class2BRep).mulVecLin - LinearMap.id) := rfl

private def sp6W₁ : Fin 6 → ZMod 2 := Pi.single 1 1 + Pi.single 2 1

private def sp6W₂ : Fin 6 → ZMod 2 := Pi.single 4 1 + Pi.single 5 1

private lemma sp6F2Class2B_disp_formula (v : Fin 6 → ZMod 2) :
    sp6DispLin sp6F2Class2BRep v =
      sp6F2Bilin v sp6W₂ • sp6W₁ + sp6F2Bilin v sp6W₁ • sp6W₂ := by
  have hw2 : sp6F2Bilin v sp6W₂ = v 1 + v 2 := by rw [sp6F2Bilin_apply_explicit]; simp [sp6W₂]
  have hw1 : sp6F2Bilin v sp6W₁ = v 4 + v 5 := by rw [sp6F2Bilin_apply_explicit]; simp [sp6W₁]
  have hvals : sp6F2Class2BPerm 0 = 0 ∧ sp6F2Class2BPerm 1 = 2 ∧ sp6F2Class2BPerm 2 = 1 ∧
      sp6F2Class2BPerm 3 = 3 ∧ sp6F2Class2BPerm 4 = 5 ∧ sp6F2Class2BPerm 5 = 4 := by decide
  ext i
  change (sp6F2Class2BMatrix *ᵥ v) i - v i =
    (sp6F2Bilin v sp6W₂ • sp6W₁ + sp6F2Bilin v sp6W₁ • sp6W₂) i
  rw [sp6F2Class2BMatrix_mulVec, CharTwo.sub_eq_add, hw1, hw2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.1,
    hvals.2.2.2.2.2, sp6W₁, sp6W₂, CharTwo.add_self_eq_zero, add_comm]

private lemma sp6F2Class2BImSubspace_eq_span :
    sp6F2Class2BImSubspace = Submodule.span (ZMod 2) ({sp6W₁, sp6W₂} : Set (Fin 6 → ZMod 2)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩; rw [sp6F2Class2B_disp_formula]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro x (rfl | rfl)
    · exact ⟨Pi.single 1 1, by rw [sp6F2Class2B_disp_formula, sp6F2Bilin_apply_explicit,
        sp6F2Bilin_apply_explicit]; simp [sp6W₁, sp6W₂]⟩
    · exact ⟨Pi.single 4 1, by rw [sp6F2Class2B_disp_formula, sp6F2Bilin_apply_explicit,
        sp6F2Bilin_apply_explicit]; simp [sp6W₁, sp6W₂]⟩

private lemma sp6W₁_sp6W₂_linearIndependent : LinearIndependent (ZMod 2) ![sp6W₁, sp6W₂] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h1 := congrFun hc 1; have h4 := congrFun hc 4
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sp6W₁, sp6W₂, Pi.single_apply, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, add_zero, mul_one, mul_zero, zero_add] at h1 h4
  fin_cases i <;> assumption

/-- The displacement image `TauCeti.sp6F2Class2BImSubspace` has dimension $2$. -/
theorem finrank_sp6F2Class2BImSubspace : Module.finrank (ZMod 2) sp6F2Class2BImSubspace = 2 := by
  have hrange : Set.range ![sp6W₁, sp6W₂] = ({sp6W₁, sp6W₂} : Set (Fin 6 → ZMod 2)) := by
    ext; simp [or_comm]
  rw [sp6F2Class2BImSubspace_eq_span, ← hrange,
    finrank_span_eq_card sp6W₁_sp6W₂_linearIndependent, Fintype.card_fin]

/-- The displacement image `TauCeti.sp6F2Class2BImSubspace` is totally isotropic. -/
theorem isTotallyIsotropic_sp6F2Class2BImSubspace :
    IsIsotropic sp6F2Bilin sp6F2Class2BImSubspace := by
  rw [isIsotropic_iff_forall]
  have h12 : sp6F2Bilin sp6W₁ sp6W₂ = 0 := by
    rw [sp6F2Bilin_apply_explicit]; simp [sp6W₁, sp6W₂, CharTwo.add_self_eq_zero]
  intro u hu v hv
  rw [sp6F2Class2BImSubspace_eq_span, Submodule.mem_span_pair] at hu hv
  rcases hu with ⟨a, b, rfl⟩; rcases hv with ⟨c, d, rfl⟩
  simp [sp6F2Bilin_self, h12, sp6F2Bilin_comm sp6W₂ sp6W₁]

private lemma zmod_two_det_one_of_ne {a b c d : ZMod 2}
    (h10 : ¬ (a = 0 ∧ b = 0)) (h01 : ¬ (c = 0 ∧ d = 0)) (heq : ¬ (a = c ∧ b = d)) :
    a * d + b * c = 1 := by
  revert h10 h01 heq; revert a b c d; decide

private lemma zmod_two_basis_swap_bilin_eq {w₁ w₂ w₁' w₂' : Fin 6 → ZMod 2}
    (h1 : w₁' ∈ Submodule.span (ZMod 2) ({w₁, w₂} : Set (Fin 6 → ZMod 2)))
    (h2 : w₂' ∈ Submodule.span (ZMod 2) ({w₁, w₂} : Set (Fin 6 → ZMod 2)))
    (hli : LinearIndependent (ZMod 2) ![w₁', w₂']) (v : Fin 6 → ZMod 2) :
    sp6F2Bilin v w₂' • w₁' + sp6F2Bilin v w₁' • w₂' =
      sp6F2Bilin v w₂ • w₁ + sp6F2Bilin v w₁ • w₂ := by
  rcases Submodule.mem_span_pair.mp h1 with ⟨a, b, rfl⟩
  rcases Submodule.mem_span_pair.mp h2 with ⟨c, d, rfl⟩
  have hdet : a * d + b * c = 1 := by
    have hcomb : ∀ x y : ZMod 2, x • (a • w₁ + b • w₂) + y • (c • w₁ + d • w₂) = 0 →
        x = 0 ∧ y = 0 := fun x y hxy ↦
      let h := Fintype.linearIndependent_iff.mp hli ![x, y] (by simpa [Fin.sum_univ_two] using hxy)
      ⟨h 0, h 1⟩
    have h10 : ¬ (a = 0 ∧ b = 0) := fun ⟨ha, hb⟩ ↦
      (one_ne_zero : (1 : ZMod 2) ≠ 0) (hcomb 1 0 (by simp [ha, hb])).1
    have h01 : ¬ (c = 0 ∧ d = 0) := fun ⟨hc, hd⟩ ↦
      (one_ne_zero : (1 : ZMod 2) ≠ 0) (hcomb 0 1 (by simp [hc, hd])).2
    have heq : ¬ (a = c ∧ b = d) := fun ⟨hac, hbd⟩ ↦
      (one_ne_zero : (1 : ZMod 2) ≠ 0) (hcomb 1 1 (by
        ext i; simp [hac, hbd, CharTwo.add_self_eq_zero])).1
    exact zmod_two_det_one_of_ne h10 h01 heq
  ext i; simp only [map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  generalize sp6F2Bilin v w₁ = x, sp6F2Bilin v w₂ = y, w₁ i = u₁, w₂ i = u₂
  rw [show (c * x + d * y) * (a * u₁ + b * u₂) + (a * x + b * y) * (c * u₁ + d * u₂) =
      (a * d + b * c) * (y * u₁ + x * u₂) +
      (a * c * x * u₁ + a * c * x * u₁) + (b * d * y * u₂ + b * d * y * u₂) by ring,
    hdet, one_mul, CharTwo.add_self_eq_zero (a * c * x * u₁),
    CharTwo.add_self_eq_zero (b * d * y * u₂), add_zero, add_zero]

/-- Multiplication by a symplectic matrix in $\mathrm{Sp}(6, \mathbb{F}_2)$ is injective. -/
theorem sp6_mulVec_injective (g : GLSymplecticFin 3 (ZMod 2)) :
    Function.Injective (sp6Mat g *ᵥ ·) := fun x y h ↦
  (glSymplecticFinMulEquivIsometryGroup 3 (ZMod 2) g).1.injective (by
    simpa only [coe_glSymplecticFinMulEquivIsometryGroup_apply] using h)

/-- **Centralizer–Stabilizer Identity for class 2B**: $g \in \mathrm{Sp}(6, \mathbb{F}_2)$ commutes
with `TauCeti.sp6F2Class2BRep` if and only if $g$ stabilizes the $2$-dimensional totally isotropic
plane `TauCeti.sp6F2Class2BImSubspace`. -/
theorem centralizer_sp6F2Class2BRep_eq_stabilizer (g : GLSymplecticFin 3 (ZMod 2)) :
    g * sp6F2Class2BRep = sp6F2Class2BRep * g ↔
      ∀ v ∈ sp6F2Class2BImSubspace, sp6Mat g *ᵥ v ∈ sp6F2Class2BImSubspace := by
  refine ⟨fun hcomm v ⟨u, hu⟩ ↦ ⟨sp6Mat g *ᵥ u, ?_⟩, fun hstab ↦ Subtype.ext (Units.ext ?_)⟩
  · have hmat : sp6Mat g * sp6Mat sp6F2Class2BRep = sp6Mat sp6F2Class2BRep * sp6Mat g := by
      simpa only [sp6Mat, Subgroup.coe_mul, Units.val_mul] using congrArg sp6Mat hcomm
    rw [sp6DispLin_def] at hu ⊢
    rw [← hu]; simp only [LinearMap.sub_apply,
      Matrix.mulVecLin_apply, LinearMap.id_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hmat]
  · change sp6Mat g * sp6Mat sp6F2Class2BRep = sp6Mat sp6F2Class2BRep * sp6Mat g
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hdisp : sp6Mat g *ᵥ sp6DispLin sp6F2Class2BRep (Pi.single j 1) =
        sp6DispLin sp6F2Class2BRep (sp6Mat g *ᵥ Pi.single j 1) := by
      rw [sp6F2Class2B_disp_formula, sp6F2Class2B_disp_formula, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, ← sp6F2Bilin_map g _ sp6W₂,
        ← sp6F2Bilin_map g _ sp6W₁]
      have h1 : sp6Mat g *ᵥ sp6W₁ ∈ Submodule.span (ZMod 2) ({sp6W₁, sp6W₂} : Set _) :=
        sp6F2Class2BImSubspace_eq_span ▸ hstab sp6W₁
          (sp6F2Class2BImSubspace_eq_span.symm ▸ Submodule.subset_span (by simp))
      have h2 : sp6Mat g *ᵥ sp6W₂ ∈ Submodule.span (ZMod 2) ({sp6W₁, sp6W₂} : Set _) :=
        sp6F2Class2BImSubspace_eq_span ▸ hstab sp6W₂
          (sp6F2Class2BImSubspace_eq_span.symm ▸ Submodule.subset_span (by simp))
      have hli : LinearIndependent (ZMod 2) ![sp6Mat g *ᵥ sp6W₁, sp6Mat g *ᵥ sp6W₂] := by
        have hcomp : ![sp6Mat g *ᵥ sp6W₁, sp6Mat g *ᵥ sp6W₂] =
            (sp6Mat g).mulVecLin ∘ ![sp6W₁, sp6W₂] := by ext i; fin_cases i <;> rfl
        rw [hcomp]
        exact sp6W₁_sp6W₂_linearIndependent.map' (sp6Mat g).mulVecLin
          (LinearMap.ker_eq_bot.mpr (sp6_mulVec_injective g))
      exact zmod_two_basis_swap_bilin_eq h1 h2 hli (sp6Mat g *ᵥ Pi.single j 1)
    rw [sp6DispLin_def] at hdisp
    simp only [LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
      Matrix.mulVec_sub] at hdisp
    simpa [sub_add_cancel] using congrArg (· + sp6Mat g *ᵥ Pi.single j 1) hdisp

/-- Displacement formula for `TauCeti.sp6F2Class2BRep` in any basis `(w₁, w₂)` of
`TauCeti.sp6F2Class2BImSubspace`. -/
theorem sp6F2Class2B_disp_of_basis {w₁ w₂ : Fin 6 → ZMod 2}
    (h1 : w₁ ∈ sp6F2Class2BImSubspace) (h2 : w₂ ∈ sp6F2Class2BImSubspace)
    (hli : LinearIndependent (ZMod 2) ![w₁, w₂]) (v : Fin 6 → ZMod 2) :
    sp6DispLin sp6F2Class2BRep v =
      sp6F2Bilin v w₂ • w₁ + sp6F2Bilin v w₁ • w₂ := by
  rw [sp6F2Class2B_disp_formula]; rw [sp6F2Class2BImSubspace_eq_span] at h1 h2
  exact (zmod_two_basis_swap_bilin_eq h1 h2 hli v).symm

/-- Existence of a basis of `TauCeti.sp6F2Class2BImSubspace` giving the canonical alternating
displacement formula for `TauCeti.sp6F2Class2BRep`. -/
theorem exists_basis_sp6F2Class2BImSubspace :
    ∃ w : Fin 2 → Fin 6 → ZMod 2,
      LinearIndependent (ZMod 2) w ∧ (∀ i j, sp6F2Bilin (w i) (w j) = 0) ∧
      ∀ v, sp6DispLin sp6F2Class2BRep v =
        sp6F2Bilin v (w 1) • w 0 + sp6F2Bilin v (w 0) • w 1 := by
  refine ⟨![sp6W₁, sp6W₂], sp6W₁_sp6W₂_linearIndependent, fun i j ↦ ?_, sp6F2Class2B_disp_formula⟩
  have h12 : sp6F2Bilin sp6W₁ sp6W₂ = 0 := by
    rw [sp6F2Bilin_apply_explicit]; simp [sp6W₁, sp6W₂, CharTwo.add_self_eq_zero]
  fin_cases i <;> fin_cases j <;> simp [sp6F2Bilin_self, h12, sp6F2Bilin_comm]

/-- The type of $2$-dimensional totally isotropic subspaces (isotropic planes) in
$(\mathbb{F}_2^6, \omega)$. -/
abbrev IsotropicPlaneSp6 : Type :=
  {W : Submodule (ZMod 2) (Fin 6 → ZMod 2) //
    Module.finrank (ZMod 2) W = 2 ∧ IsIsotropic sp6F2Bilin W}

/-- Finiteness of the set of all submodules of $\mathbb{F}_2^6$. -/
instance instFiniteSubmoduleFinSixZModTwo :
    Finite (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
  Finite.of_injective (fun W : Submodule (ZMod 2) (Fin 6 → ZMod 2) ↦ (W : Set (Fin 6 → ZMod 2)))
    SetLike.coe_injective

/-- Canonical `Fintype` instance on `TauCeti.IsotropicPlaneSp6`. -/
noncomputable instance instFintypeIsotropicPlaneSp6 : Fintype IsotropicPlaneSp6 :=
  Fintype.ofFinite IsotropicPlaneSp6

/-- The image of a submodule under `sp6Mat g` has the same dimension. -/
theorem sp6_map_finrank (g : GLSymplecticFin 3 (ZMod 2))
    (W : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
    Module.finrank (ZMod 2) (W.map (sp6Mat g).mulVecLin) = Module.finrank (ZMod 2) W :=
  (Submodule.equivMapOfInjective (sp6Mat g).mulVecLin (sp6_mulVec_injective g) W).finrank_eq.symm

/-- The image of a totally isotropic submodule under `sp6Mat g` is totally isotropic. -/
theorem sp6_map_isIsotropic (g : GLSymplecticFin 3 (ZMod 2))
    {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)} (hW : IsIsotropic sp6F2Bilin W) :
    IsIsotropic sp6F2Bilin (W.map (sp6Mat g).mulVecLin) := by
  rw [isIsotropic_iff_forall] at hW ⊢
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, sp6F2Bilin_map]; exact hW u hu v hv

/-- Left action of $\mathrm{Sp}(6, \mathbb{F}_2)$ on `TauCeti.IsotropicPlaneSp6`. -/
instance instMulActionSp6F2IsotropicPlane :
    MulAction (GLSymplecticFin 3 (ZMod 2)) IsotropicPlaneSp6 where
  smul g W := ⟨W.1.map (sp6Mat g).mulVecLin,
    by rw [sp6_map_finrank, W.2.1], sp6_map_isIsotropic g W.2.2⟩
  one_smul W := Subtype.ext (by
    change W.1.map (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)).mulVecLin = W.1
    rw [Matrix.mulVecLin_one, Submodule.map_id])
  mul_smul g₁ g₂ W := Subtype.ext (by
    change W.1.map (sp6Mat g₁ * sp6Mat g₂).mulVecLin =
      (W.1.map (sp6Mat g₂).mulVecLin).map (sp6Mat g₁).mulVecLin
    rw [Matrix.mulVecLin_mul, Submodule.map_comp])

/-- Witt extension for arbitrary linearly independent totally isotropic families in
$(\mathbb{F}_2^6, \omega)$. -/
theorem exists_sp6_map_isotropic_family {r : ℕ} {w₁ w₂ : Fin r → Fin 6 → ZMod 2}
    (hli₁ : LinearIndependent (ZMod 2) w₁) (hli₂ : LinearIndependent (ZMod 2) w₂)
    (hiso₁ : ∀ i j, sp6F2Bilin (w₁ i) (w₁ j) = 0) (hiso₂ : ∀ i j, sp6F2Bilin (w₂ i) (w₂ j) = 0) :
    ∃ h : GLSymplecticFin 3 (ZMod 2), ∀ i, sp6Mat h *ᵥ w₁ i = w₂ i := by
  let b₁ := Module.Basis.span hli₁
  let f : Submodule.span (ZMod 2) (Set.range w₁) →ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
    b₁.constr (ZMod 2) w₂
  have hfw : ∀ i, f (b₁ i) = w₂ i := b₁.constr_basis (ZMod 2) w₂
  have hbi : ∀ i, (b₁ i : Fin 6 → ZMod 2) = w₁ i := fun i ↦
    congrArg Subtype.val (Module.Basis.span_apply hli₁ i)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hx' := (b₁.sum_repr x).symm
    rw [hx', map_sum] at hx; simp only [map_smul, hfw] at hx
    have h0 := Fintype.linearIndependent_iff.mp hli₂ (b₁.repr x) hx
    rw [hx']; exact Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, zero_smul]
  have hf_iso : ∀ x y, sp6F2Bilin (f x) (f y) = sp6F2Bilin (x : Fin 6 → ZMod 2) y := fun x y ↦ by
    have hval : ∀ z : Submodule.span (ZMod 2) (Set.range w₁),
        (z : Fin 6 → ZMod 2) = ∑ i, b₁.repr z i • w₁ i := fun z ↦ by
      conv_lhs => rw [(b₁.sum_repr z).symm]; rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [hbi]
    have hfz : ∀ z, f z = ∑ i, b₁.repr z i • w₂ i := fun z ↦ by
      conv_lhs => rw [(b₁.sum_repr z).symm]; rw [map_sum]; simp [map_smul, hfw]
    rw [hfz x, hfz y, hval x, hval y]; simp [map_sum, map_smul, hiso₁, hiso₂]
  obtain ⟨Φ, hΦ⟩ := (isAlt_stdJFinBilin 3 (ZMod 2)).exists_isometryGroup_extend
    (nondegenerate_stdJFinBilin 3 (ZMod 2)) f hf_inj hf_iso
  exact ⟨(glSymplecticFinMulEquivIsometryGroup 3 (ZMod 2)).symm Φ, fun i ↦ by
    rw [← hbi i, coe_glSymplecticFinMulEquivIsometryGroup_symm_mulVec, hΦ, hfw]⟩

/-- Witt transitivity on totally isotropic subspaces of equal dimension in
$(\mathbb{F}_2^6, \omega)$. -/
theorem exists_sp6_map_eq_of_isIsotropic {W₁ W₂ : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (hdim : Module.finrank (ZMod 2) W₁ = Module.finrank (ZMod 2) W₂)
    (h1 : IsIsotropic sp6F2Bilin W₁) (h2 : IsIsotropic sp6F2Bilin W₂) :
    ∃ g : GLSymplecticFin 3 (ZMod 2), W₁.map (sp6Mat g).mulVecLin = W₂ := by
  let e : W₁ ≃ₗ[ZMod 2] W₂ := LinearEquiv.ofFinrankEq W₁ W₂ hdim
  let f : W₁ →ₗ[ZMod 2] (Fin 6 → ZMod 2) := W₂.subtype ∘ₗ e.toLinearMap
  obtain ⟨Φ, hΦ⟩ := (isAlt_stdJFinBilin 3 (ZMod 2)).exists_isometryGroup_extend
    (nondegenerate_stdJFinBilin 3 (ZMod 2)) f (W₂.injective_subtype.comp e.injective)
    (fun x y ↦ by
      change sp6F2Bilin (e x : Fin 6 → ZMod 2) (e y : Fin 6 → ZMod 2) = sp6F2Bilin x y
      rw [isIsotropic_iff_forall.mp h1 x x.2 y y.2,
        isIsotropic_iff_forall.mp h2 (e x) (e x).2 (e y) (e y).2])
  let g : GLSymplecticFin 3 (ZMod 2) := (glSymplecticFinMulEquivIsometryGroup 3 (ZMod 2)).symm Φ
  refine ⟨g, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Matrix.mulVecLin_apply, coe_glSymplecticFinMulEquivIsometryGroup_symm_mulVec, hΦ ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).2
  · intro y hy
    refine ⟨(e.symm ⟨y, hy⟩ : Fin 6 → ZMod 2), (e.symm ⟨y, hy⟩).2, ?_⟩
    rw [Matrix.mulVecLin_apply, coe_glSymplecticFinMulEquivIsometryGroup_symm_mulVec, hΦ]; simp [f]

/-- $\mathrm{Sp}(6, \mathbb{F}_2)$ acts transitively on isotropic planes. -/
theorem isPretransitive_sp6F2_isotropicPlane :
    MulAction.IsPretransitive (GLSymplecticFin 3 (ZMod 2)) IsotropicPlaneSp6 where
  exists_smul_eq W₁ W₂ := by
    obtain ⟨g, hg⟩ := exists_sp6_map_eq_of_isIsotropic (W₁.2.1.trans W₂.2.1.symm) W₁.2.2 W₂.2.2
    exact ⟨g, Subtype.ext hg⟩

/-- Cardinality of a subspace $W \le \mathbb{F}_2^6$ is $2^{\dim W}$. -/
theorem natCard_submodule_zmod_two (W : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
    Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
  classical
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]

/-- Dimension of the symplectic orthogonal complement $W^\perp$ in $\mathbb{F}_2^6$. -/
theorem finrank_orthogonal_sp6 (W : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
    Module.finrank (ZMod 2) (sp6F2Bilin.orthogonal W) = 6 - Module.finrank (ZMod 2) W := by
  simpa using LinearMap.BilinForm.finrank_orthogonal (nondegenerate_stdJFinBilin 3 (ZMod 2)) W

/-- Number of vectors in $U \setminus W$ for subspaces $W \le U \le \mathbb{F}_2^6$. -/
theorem natCard_sdiff_submodules {U W : Submodule (ZMod 2) (Fin 6 → ZMod 2)} (hWU : W ≤ U) :
    Nat.card {v : Fin 6 → ZMod 2 // v ∈ U ∧ v ∉ W} =
      2 ^ Module.finrank (ZMod 2) U - 2 ^ Module.finrank (ZMod 2) W := by
  classical
  let sU : Finset (Fin 6 → ZMod 2) := Finset.univ.filter (· ∈ U)
  let sW : Finset (Fin 6 → ZMod 2) := Finset.univ.filter (· ∈ W)
  have hsub : sW ⊆ sU := fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWU (Finset.mem_filter.mp hx).2⟩
  have hfilt : Finset.univ.filter (fun v : Fin 6 → ZMod 2 ↦ v ∈ U ∧ v ∉ W) = sU \ sW := by
    ext; simp [sU, sW]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfilt, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hsub,
    show sU.card = Nat.card U by rw [Nat.card_eq_fintype_card, Fintype.card_subtype],
    show sW.card = Nat.card W by rw [Nat.card_eq_fintype_card, Fintype.card_subtype],
    natCard_submodule_zmod_two, natCard_submodule_zmod_two]

/-- Number of vectors in $W^\perp \setminus W$ for a totally isotropic subspace
$W \le \mathbb{F}_2^6$. -/
theorem natCard_orthogonal_sdiff {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (hiso : IsIsotropic sp6F2Bilin W) :
    Nat.card {v : Fin 6 → ZMod 2 // v ∈ sp6F2Bilin.orthogonal W ∧ v ∉ W} =
      2 ^ (6 - Module.finrank (ZMod 2) W) - 2 ^ Module.finrank (ZMod 2) W := by
  rw [natCard_sdiff_submodules (isIsotropic_iff_le.mp hiso),
    finrank_orthogonal_sp6]

/-- Number of nonzero vectors in a subspace $W \le \mathbb{F}_2^6$ is $2^{\dim W} - 1$. -/
theorem natCard_nonzero_mem_submodule (W : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
    Nat.card {u : Fin 6 → ZMod 2 // u ∈ W ∧ u ≠ 0} = 2 ^ Module.finrank (ZMod 2) W - 1 := by
  have hsub := natCard_sdiff_submodules (U := W) (W := ⊥) bot_le
  rw [finrank_bot, pow_zero] at hsub
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)).trans hsub

/-- Membership in a $1$-dimensional span over $\mathbb{F}_2$. -/
theorem mem_span_singleton_zmod_two {u v : Fin 6 → ZMod 2} :
    v ∈ Submodule.span (ZMod 2) ({u} : Set (Fin 6 → ZMod 2)) ↔ v = 0 ∨ v = u := by
  rw [Submodule.mem_span_singleton]
  refine ⟨by rintro ⟨a, rfl⟩; rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> simp,
    by rintro (rfl | rfl) <;> [exact ⟨0, zero_smul _ _⟩; exact ⟨1, one_smul _ _⟩]⟩

/-- The span of two distinct nonzero orthogonal vectors in $(\mathbb{F}_2^6, \omega)$ is an
isotropic plane. -/
theorem span_pair_of_isotropic_pair {u v : Fin 6 → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (hB : sp6F2Bilin u v = 0) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u, v} : Set (Fin 6 → ZMod 2))) = 2 ∧
      IsIsotropic sp6F2Bilin (Submodule.span (ZMod 2) ({u, v} : Set (Fin 6 → ZMod 2))) := by
  have hli : LinearIndependent (ZMod 2) ![u, v] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hsum : c 0 • u + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
    rcases zmod_two_eq_zero_or_one (c 0) with h0 | h0 <;>
      rcases zmod_two_eq_zero_or_one (c 1) with h1 | h1
    · fin_cases i <;> assumption
    · rw [h0, h1, zero_smul, one_smul, zero_add] at hsum; exact absurd hsum hv
    · rw [h0, h1, one_smul, zero_smul, add_zero] at hsum; exact absurd hsum hu
    · rw [h0, h1, one_smul, one_smul] at hsum
      exact absurd (funext fun k ↦ CharTwo.add_eq_zero.mp (congrFun hsum k)) huv
  have hrange : Set.range ![u, v] = ({u, v} : Set (Fin 6 → ZMod 2)) := by ext; simp [or_comm]
  refine ⟨by rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin],
    isIsotropic_iff_forall.mpr fun x hx y hy ↦ ?_⟩
  rcases Submodule.mem_span_pair.mp hx with ⟨a, b, rfl⟩
  rcases Submodule.mem_span_pair.mp hy with ⟨c, d, rfl⟩
  simp [sp6F2Bilin_self, hB, sp6F2Bilin_comm v u]

/-- Double-counting lemma: if every fiber of `f : α → β` between finite types has cardinality `k`,
then `Nat.card α = Nat.card β * k`. -/
theorem natCard_eq_mul_of_fiber_card {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (k : ℕ) (hfib : ∀ b : β, Nat.card {a : α // f a = b} = k) :
    Nat.card α = Nat.card β * k := by
  have hB : Fintype β := Fintype.ofFinite β
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, @Nat.card_sigma _ _ hB _,
    Nat.card_eq_fintype_card (α := β)]
  simp [hfib]

private lemma natCard_sp6_nonzero : Nat.card {u : Fin 6 → ZMod 2 // u ≠ 0} = 63 := by
  have h := natCard_nonzero_mem_submodule ⊤
  rw [finrank_top, show Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 6 by simp] at h
  have h' : Nat.card {u : Fin 6 → ZMod 2 // u ∈ (⊤ : Submodule (ZMod 2) _) ∧ u ≠ 0} = 63 := by
    omega
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun u ↦
    (and_iff_right (Submodule.mem_top (x := u))).symm)).trans h'

/-- Exact count of $2$-dimensional totally isotropic planes in $(\mathbb{F}_2^6, \omega)$: $315$. -/
theorem card_isotropicPlaneSp6 : Fintype.card IsotropicPlaneSp6 = 315 := by
  let P := {p : (Fin 6 → ZMod 2) × (Fin 6 → ZMod 2) //
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧ sp6F2Bilin p.1 p.2 = 0}
  have hP : Nat.card P = 1890 := by
    have h1 := natCard_eq_mul_of_fiber_card
      (f := fun p : P ↦ (⟨p.1.1, p.2.1⟩ : {u : Fin 6 → ZMod 2 // u ≠ 0})) 30 fun ⟨u, hu0⟩ ↦ by
        have hiso : IsIsotropic sp6F2Bilin
            (Submodule.span (ZMod 2) ({u} : Set (Fin 6 → ZMod 2))) :=
          isIsotropic_iff_forall.mpr fun x hx y hy ↦ by
            rcases mem_span_singleton_zmod_two.mp hx with rfl | rfl <;>
              rcases mem_span_singleton_zmod_two.mp hy with rfl | rfl <;> simp
        have h30 : Nat.card {v : Fin 6 → ZMod 2 //
            v ∈ sp6F2Bilin.orthogonal (Submodule.span (ZMod 2) ({u} : Set (Fin 6 → ZMod 2))) ∧
            v ∉ Submodule.span (ZMod 2) ({u} : Set (Fin 6 → ZMod 2))} = 30 := by
          rw [natCard_orthogonal_sdiff hiso, finrank_span_singleton hu0]; norm_num
        refine (Nat.card_congr
          { toFun := fun ⟨⟨⟨u', v⟩, _, hv0, huv, hB⟩, hfst⟩ ↦ ⟨v,
              LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx ↦ by
                have hu' : u' = u := congrArg Subtype.val hfst; subst hu'
                rcases mem_span_singleton_zmod_two.mp hx with rfl | rfl
                · simp
                · exact hB,
              fun hvmem ↦ by
                rcases mem_span_singleton_zmod_two.mp hvmem with rfl | rfl
                · exact hv0 rfl
                · exact huv (congrArg Subtype.val hfst)⟩
            invFun := fun ⟨v, horth, hvnot⟩ ↦ ⟨⟨(u, v), hu0,
              fun (h : v = 0) ↦ hvnot (h ▸ mem_span_singleton_zmod_two.mpr (Or.inl rfl)),
              fun (h : u = v) ↦ hvnot (h.symm ▸ mem_span_singleton_zmod_two.mpr (Or.inr rfl)),
              LinearMap.BilinForm.mem_orthogonal_iff.mp horth u (Submodule.subset_span rfl)⟩, rfl⟩
            left_inv := fun ⟨⟨⟨u', v⟩, _⟩, hfst⟩ ↦ by
              have hu' : u' = u := congrArg Subtype.val hfst; subst hu'; rfl
            right_inv := fun ⟨_, _, _⟩ ↦ rfl }).trans h30
    rw [h1, natCard_sp6_nonzero]
  let φ : P → IsotropicPlaneSp6 := fun p ↦
    ⟨Submodule.span (ZMod 2) ({p.1.1, p.1.2} : Set (Fin 6 → ZMod 2)),
      span_pair_of_isotropic_pair p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2⟩
  have h2 := natCard_eq_mul_of_fiber_card φ 6 fun W ↦ by
    let Q := {q : (Fin 6 → ZMod 2) × (Fin 6 → ZMod 2) //
      q.1 ∈ W.1 ∧ q.1 ≠ 0 ∧ q.2 ∈ W.1 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2}
    have hQ : Nat.card Q = 6 := by
      have hQ1 := natCard_eq_mul_of_fiber_card
        (f := fun q : Q ↦ (⟨q.1.1, q.2.1, q.2.2.1⟩ : {u : Fin 6 → ZMod 2 // u ∈ W.1 ∧ u ≠ 0})) 2
        fun ⟨u, huW, hu0⟩ ↦ by
          have h2' : Nat.card {v : Fin 6 → ZMod 2 //
              v ∈ W.1 ∧ v ∉ Submodule.span (ZMod 2) ({u} : Set (Fin 6 → ZMod 2))} = 2 := by
            rw [natCard_sdiff_submodules (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huW)),
              W.2.1, finrank_span_singleton hu0]; norm_num
          refine (Nat.card_congr
            { toFun := fun ⟨⟨⟨u', v⟩, _, _, hvW, hv0, huv⟩, hfst⟩ ↦ ⟨v, hvW, fun hvmem ↦ by
                rcases mem_span_singleton_zmod_two.mp hvmem with rfl | rfl
                · exact hv0 rfl
                · exact huv (congrArg Subtype.val hfst)⟩
              invFun := fun ⟨v, hvW, hvnot⟩ ↦ ⟨⟨(u, v), huW, hu0, hvW,
                fun (h : v = 0) ↦ hvnot (h ▸ mem_span_singleton_zmod_two.mpr (Or.inl rfl)),
                fun (h : u = v) ↦
                  hvnot (h.symm ▸ mem_span_singleton_zmod_two.mpr (Or.inr rfl))⟩, rfl⟩
              left_inv := fun ⟨⟨⟨u', v⟩, _⟩, hfst⟩ ↦ by
                have hu' : u' = u := congrArg Subtype.val hfst; subst hu'; rfl
              right_inv := fun ⟨_, _, _⟩ ↦ rfl }).trans h2'
      have hWnz := natCard_nonzero_mem_submodule W.1; rw [W.2.1] at hWnz
      rw [hQ1, hWnz]; norm_num
    exact (Nat.card_congr
      { toFun := fun ⟨⟨⟨u, v⟩, hu0, hv0, huv, _⟩, hφ⟩ ↦
          ⟨(u, v), (congrArg Subtype.val hφ ▸ Submodule.subset_span (by simp) : u ∈ W.1), hu0,
            (congrArg Subtype.val hφ ▸ Submodule.subset_span (by simp) : v ∈ W.1), hv0, huv⟩
        invFun := fun ⟨⟨u, v⟩, huW, hu0, hvW, hv0, huv⟩ ↦
          have hB := isIsotropic_iff_forall.mp W.2.2 u huW v hvW
          ⟨⟨(u, v), hu0, hv0, huv, hB⟩, Subtype.ext (Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (by rintro x (rfl | rfl) <;> assumption))
            ((span_pair_of_isotropic_pair hu0 hv0 huv hB).1.trans W.2.1.symm))⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }).trans hQ
  rw [← Nat.card_eq_fintype_card]; omega

/-- Orbit–stabilizer cardinality formula for transitive $\mathrm{Sp}(6, \mathbb{F}_2)$-actions. -/
theorem sp6_orbit_stabilizer_card {α : Type*}
    [MulAction (GLSymplecticFin 3 (ZMod 2)) α] (x₀ : α)
    (htrans : ∀ x : α, ∃ g : GLSymplecticFin 3 (ZMod 2), g • x₀ = x) :
    Nat.card α * Nat.card (MulAction.stabilizer (GLSymplecticFin 3 (ZMod 2)) x₀) = 1451520 := by
  have horb : Nat.card α = (MulAction.stabilizer (GLSymplecticFin 3 (ZMod 2)) x₀).index := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (((Equiv.Set.univ α).symm.trans
      (Set.equivOfEq (Set.eq_univ_iff_forall.mpr htrans).symm)).trans
      (MulAction.orbitEquivQuotientStabilizer (GLSymplecticFin 3 (ZMod 2)) x₀))
  rw [horb, Subgroup.index_mul_card, natCard_glSymplecticFin_three_zmod_two]

/-- Exact subgroup identity $C_{\mathrm{Sp}(6, \mathbb{F}_2)}(X) =
\mathrm{Stab}_{\mathrm{Sp}(6, \mathbb{F}_2)}(W)$ between the centralizer of
`TauCeti.sp6F2Class2BRep` and the stabilizer of its $2$-dimensional totally isotropic displacement
plane `TauCeti.sp6F2Class2BImSubspace`. -/
theorem centralizer_sp6F2Class2BRep_eq_stabilizer_isotropicPlane :
    Subgroup.centralizer ({sp6F2Class2BRep} : Set (GLSymplecticFin 3 (ZMod 2))) =
      MulAction.stabilizer (GLSymplecticFin 3 (ZMod 2))
        (⟨sp6F2Class2BImSubspace, finrank_sp6F2Class2BImSubspace,
          isTotallyIsotropic_sp6F2Class2BImSubspace⟩ : IsotropicPlaneSp6) := by
  let W₀ : IsotropicPlaneSp6 :=
    ⟨sp6F2Class2BImSubspace, finrank_sp6F2Class2BImSubspace,
      isTotallyIsotropic_sp6F2Class2BImSubspace⟩
  ext g; rw [Subgroup.mem_centralizer_iff, MulAction.mem_stabilizer_iff]
  refine ⟨fun h ↦ Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_ (sp6_map_finrank g W₀.1)),
    fun h x hx ↦ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (centralizer_sp6F2Class2BRep_eq_stabilizer g).mp (h sp6F2Class2BRep rfl).symm v hv
  · rw [Set.mem_singleton_iff.mp hx]
    have hW : W₀.1.map (sp6Mat g).mulVecLin = W₀.1 := congrArg Subtype.val h
    exact ((centralizer_sp6F2Class2BRep_eq_stabilizer g).mpr fun v hv ↦ by
      change sp6Mat g *ᵥ v ∈ W₀.1; rw [← hW]; exact ⟨v, hv, rfl⟩).symm

/-- The centralizer of `TauCeti.sp6F2Class2BRep` in $\mathrm{Sp}(6, \mathbb{F}_2)$ has exact
order $4608$. -/
theorem natCard_centralizer_sp6F2Class2BRep :
    Nat.card (Subgroup.centralizer ({sp6F2Class2BRep} : Set (GLSymplecticFin 3 (ZMod 2)))) =
      4608 := by
  let W₀ : IsotropicPlaneSp6 :=
    ⟨sp6F2Class2BImSubspace, finrank_sp6F2Class2BImSubspace,
      isTotallyIsotropic_sp6F2Class2BImSubspace⟩
  have hos := sp6_orbit_stabilizer_card W₀
    (fun W ↦ isPretransitive_sp6F2_isotropicPlane.exists_smul_eq W₀ W)
  rw [Nat.card_eq_fintype_card, card_isotropicPlaneSp6,
    ← centralizer_sp6F2Class2BRep_eq_stabilizer_isotropicPlane] at hos
  omega

end Class2BAndIsotropicGeometry

end TauCeti

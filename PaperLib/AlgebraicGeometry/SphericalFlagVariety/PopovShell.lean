/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovPencil
public import TauCeti.Algebra.Lie.NormTwoShell.Serre
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin

/-!
# Signed Norm-Two Shell Realizations, Gradings, and Symmetries for Exceptional Types

This module develops signed norm-two shell realizations, Serre base-change Lie equivalences,
coordinate-grading derivations, exceptional diagram symmetries, and root-lattice quadratic bounds
across the exceptional Dynkin types $G_2$, $F_4$, $E_6$, $E_7$, and $E_8$.

All declarations live in `namespace PaperLib.AlgebraicGeometry.SphericalFlagVariety` and are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Positive-definite facts & shell basis**: `instFactPosDefE6`, `instFactPosDefE7`,
  `instFactPosDefE8`, `instFactEvenDiagE`, `shellBasis`, `shellBasis_sum_repr`,
  `shellBasis_inl`, `shellBasis_inr`, `shellCartan`, `shellRoot`, `shellCartan_def`,
  `shellRoot_def`, `shellCartan_zero`, `shellCartan_add`, `shellCartan_smul`,
  `shellBasis_repr_shellCartan_{inl, inr}`, `shellBasis_repr_shellRoot_{inl, inr}`,
  `shellCartan_lie_shellCartan`, `shellCartan_lie_shellRoot`, `shellRoot_lie_shellRoot`.
- **Serre shell equivalences**: `lieHomBaseChangeOfIsSerreSystem` (`_h`, `_e`, `_f`),
  `isSerreSystem_shell_baseChange`, `shellLieEquivOfCartan` (`_h`, `_e`, `_f`),
  `e6ShellEquiv` (`_e`, `_f`), `e7ShellEquiv` (`_e`, `_f`), `e8ShellEquiv` (`_e`, `_f`).
- **Coordinate-grading derivations**: `shellGradeDeriv`, `shellGradeDeriv_{cartan, root, lie}`,
  `shellGradeDeriv_single_chevalleyE`, `shellGradeDeriv_single_chevalleyF`,
  `shellGradeDeriv_eq_smul_iff`, `shell_mem_gradeSubmodule_iff`,
  `shell_rootCoord_eq_zero_or_exists`, `shell_abs_rootCoord_le`, `shell_exists_rootCoord_eq`,
  `shell_mem_negUnipotentSubmodule_iff`, `shell_mem_parabolicIntersectOpp_iff`.
- **Exceptional diagram symmetries & opposition**: `diagramSymmetry_G2_eq_bot`,
  `diagramSymmetry_F4_eq_bot`, `diagramSymmetry_E7_eq_bot`, `mem_diagramSymmetry_E6_iff`,
  `oppositionDynkinPerm_E6`, `e6_rootCoord_longestRootPerm`.
- **Root-lattice quadratic identities & dual-vector bounds**: `e6_quad_eq`, `e6_quad_sos`,
  `e7_quad_eq`, `e8_quad_eq`, `eq_highestRoot_of_coord_eq_two`, `abs_coord_le_of_dualVec`.

## References

- C. Chevalley, *Sur certains groupes simples*, Tohoku Math. J. **7** (1955), 14–66,
  doi:10.2748/tmj/1178245104.
- J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*,
  Springer, New York, 1972, doi:10.1007/978-1-4612-6398-2.
- S. Kumar, *Kac-Moody Groups, their Flag Varieties and Representation Theory*,
  Birkhäuser, Boston, 2002, doi:10.1007/978-1-4612-0105-2.
- R. Steinberg, *Lectures on Chevalley Groups*, Amer. Math. Soc., Providence, RI, 2016,
  doi:10.1090/ulect/066.
-/

namespace PaperLib.AlgebraicGeometry.SphericalFlagVariety

universe u

open TauCeti TauCeti.DynkinType TauCeti.PopovProof
open scoped TensorProduct _root_.Matrix

/-! ### Section 1: Positive-Definite Cartan Facts and Shell Basis -/

section ShellFacts

/-- Positive-definiteness of the integral Cartan matrix `CartanMatrix.E 6`. -/
public scoped instance instFactPosDefE6 : Fact (CartanMatrix.E 6).PosDef :=
  ⟨TauCeti.Matrix.posDef_map_intCast_iff.mp TauCeti.posDef_map_intCast_cartanMatrix_E6⟩

/-- Positive-definiteness of the integral Cartan matrix `CartanMatrix.E 7`. -/
public scoped instance instFactPosDefE7 : Fact (CartanMatrix.E 7).PosDef :=
  ⟨TauCeti.Matrix.posDef_map_intCast_iff.mp TauCeti.posDef_map_intCast_cartanMatrix_E7⟩

/-- Positive-definiteness of the integral Cartan matrix `CartanMatrix.E 8`. -/
public scoped instance instFactPosDefE8 : Fact (CartanMatrix.E 8).PosDef :=
  ⟨TauCeti.Matrix.posDef_map_intCast_iff.mp TauCeti.posDef_map_intCast_cartanMatrix_E8⟩

/-- Every diagonal entry of `CartanMatrix.E n` is even (in fact equal to `2`). -/
public scoped instance instFactEvenDiagE (n : ℕ) :
    Fact (∀ i : Fin n, Even (CartanMatrix.E n i i)) :=
  ⟨fun i ↦ by rw [CartanMatrix.E_diag]; exact even_two⟩

/-- The `K`-basis of `K ⊗[ℤ] Matrix.ShellLieAlgebra B` obtained by base change of the integral
Cartan-and-root basis. -/
public noncomputable def shellBasis {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] :
    Module.Basis (Fin n ⊕ B.normTwoShell) K (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra B) :=
  (_root_.Matrix.ShellLieAlgebra.basis B).baseChange K

/-- Expansion of `v` as a finite sum over the support of its `shellBasis B K` coordinates. -/
public theorem shellBasis_sum_repr {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (v : K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra B) :
    ∑ idx ∈ ((shellBasis B K).repr v).support,
      (shellBasis B K).repr v idx • shellBasis B K idx = v := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
    (shellBasis B K).linearCombination_repr v

/-- The Cartan basis vector `shellBasis B K (.inl i)` is `1 ⊗ₜ cartan B (Pi.single i 1)`. -/
@[simp]
public theorem shellBasis_inl {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (i : Fin n) :
    shellBasis B K (.inl i) =
      (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.cartan B (Pi.single i 1) := by
  simp [shellBasis, Module.Basis.baseChange_apply]

/-- The root basis vector `shellBasis B K (.inr a)` is `1 ⊗ₜ root B a`. -/
@[simp]
public theorem shellBasis_inr {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (a : B.normTwoShell) :
    shellBasis B K (.inr a) = (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.root B a := by
  simp [shellBasis, Module.Basis.baseChange_apply]

/-- Cartan vector `1 ⊗ₜ H_h` in `K ⊗[ℤ] Matrix.ShellLieAlgebra B`. -/
public noncomputable def shellCartan {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (h : Fin n → ℤ) :
    K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra B :=
  (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.cartan B h

/-- Root vector `1 ⊗ₜ x_a` in `K ⊗[ℤ] Matrix.ShellLieAlgebra B`. -/
public noncomputable def shellRoot {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (a : B.normTwoShell) :
    K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra B :=
  (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.root B a

/-- Definitional unfolding of `shellCartan B K h` as a pure tensor. -/
public theorem shellCartan_def {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (h : Fin n → ℤ) :
    shellCartan B K h = (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.cartan B h := by rfl

/-- Definitional unfolding of `shellRoot B K a` as a pure tensor. -/
public theorem shellRoot_def {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (a : B.normTwoShell) :
    shellRoot B K a = (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.root B a := by rfl

/-- The Cartan vector `shellCartan B K 0` vanishes. -/
@[simp]
public theorem shellCartan_zero {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] :
    shellCartan B K 0 = 0 := by
  simp [shellCartan]

/-- Additivity of `shellCartan B K` in the integral Cartan vector. -/
@[simp]
public theorem shellCartan_add {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (h k : Fin n → ℤ) :
    shellCartan B K (h + k) = shellCartan B K h + shellCartan B K k := by
  simp [shellCartan, TensorProduct.tmul_add]

/-- Integral scalar compatibility of `shellCartan B K`. -/
public theorem shellCartan_smul {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (c : ℤ) (h : Fin n → ℤ) :
    shellCartan B K (c • h) = (c : K) • shellCartan B K h := by
  rw [shellCartan_def, map_smul, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul K,
    shellCartan_def]

/-- The `i`-th Cartan coordinate of `shellCartan B K h` in `shellBasis B K` is `(h i : K)`. -/
@[simp]
public theorem shellBasis_repr_shellCartan_inl {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (h : Fin n → ℤ) (i : Fin n) :
    (shellBasis B K).repr (shellCartan B K h) (.inl i) = (h i : K) := by
  simp [shellBasis, shellCartan]

/-- Every root coordinate of `shellCartan B K h` in `shellBasis B K` is `0`. -/
@[simp]
public theorem shellBasis_repr_shellCartan_inr {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (h : Fin n → ℤ) (a : B.normTwoShell) :
    (shellBasis B K).repr (shellCartan B K h) (.inr a) = 0 := by
  simp [shellBasis, shellCartan]

/-- Every Cartan coordinate of `shellRoot B K a` in `shellBasis B K` is `0`. -/
@[simp]
public theorem shellBasis_repr_shellRoot_inl {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (a : B.normTwoShell) (i : Fin n) :
    (shellBasis B K).repr (shellRoot B K a) (.inl i) = 0 := by
  rw [shellRoot_def, ← shellBasis_inr, (shellBasis B K).repr_self,
    Finsupp.single_eq_of_ne (by simp)]

/-- The `b`-th root coordinate of `shellRoot B K a` is `1` if `a = b` and `0` otherwise. -/
@[simp]
public theorem shellBasis_repr_shellRoot_inr {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (a b : B.normTwoShell) :
    (shellBasis B K).repr (shellRoot B K a) (.inr b) = if a = b then 1 else 0 := by
  rw [shellRoot_def, ← shellBasis_inr, (shellBasis B K).repr_self, Finsupp.single_apply]
  by_cases hab : a = b <;> simp [hab]

/-- Cartan vectors commute in `K ⊗[ℤ] Matrix.ShellLieAlgebra B`. -/
@[simp]
public theorem shellCartan_lie_shellCartan {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    [Fact B.PosDef] [Fact (∀ i, Even (B i i))] (K : Type u) [Field K] (h k : Fin n → ℤ) :
    ⁅shellCartan B K h, shellCartan B K k⁆ = 0 := by
  simp [shellCartan, LieAlgebra.ExtendScalars.bracket_tmul]

/-- Adjoint action of a Cartan vector `shellCartan B K h` on a root vector `shellRoot B K a`. -/
@[simp]
public theorem shellCartan_lie_shellRoot {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    [Fact B.PosDef] [Fact (∀ i, Even (B i i))] (K : Type u) [Field K]
    (h : Fin n → ℤ) (a : B.normTwoShell) :
    ⁅shellCartan B K h, shellRoot B K a⁆ =
      ((h ⬝ᵥ B *ᵥ (a : Fin n → ℤ) : ℤ) : K) • shellRoot B K a := by
  rw [shellCartan_def, shellRoot_def, LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
    _root_.Matrix.ShellLieAlgebra.cartan_lie_root, TensorProduct.tmul_smul,
    ← Int.cast_smul_eq_zsmul K]

/-- Lie bracket of two root vectors in `K ⊗[ℤ] Matrix.ShellLieAlgebra B`. -/
@[simp]
public theorem shellRoot_lie_shellRoot {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    [Fact B.PosDef] [Fact (∀ i, Even (B i i))] (K : Type u) [Field K]
    (a b : B.normTwoShell) :
    ⁅shellRoot B K a, shellRoot B K b⁆ =
      (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.rootBracket B a b := by
  simp [shellRoot, LieAlgebra.ExtendScalars.bracket_tmul]

end ShellFacts

/-! ### Section 2: Serre Lie Equivalences for `E_6`, `E_7`, `E_8` -/

section ShellSerreEquiv

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] in
private lemma rat_smul_eq_algebraMap_smul {M : Type*} [AddCommGroup M] [Module K M]
    (hM : Module ℚ M) (q : ℚ) (v : M) :
    @HSMul.hSMul ℚ M M (@instHSMul ℚ M hM.toDistribMulAction.toSMul) q v =
      (algebraMap ℚ K q) • v := by
  have hdK : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  apply smul_right_injective M hdK
  have hl : (q.den : K) •
      (@HSMul.hSMul ℚ M M (@instHSMul ℚ M hM.toDistribMulAction.toSMul) q v) = q.num • v := by
    rw [Nat.cast_smul_eq_nsmul K q.den, ← @Nat.cast_smul_eq_nsmul ℚ M _ _ hM q.den,
      @smul_smul ℚ M _ hM.toMulAction, Rat.den_mul_eq_num, @Int.cast_smul_eq_zsmul ℚ M _ _ hM]
  have hr : (q.den : K) • ((algebraMap ℚ K q) • v) = q.num • v := by
    rw [smul_smul, ← map_natCast (algebraMap ℚ K) q.den, ← map_mul, Rat.den_mul_eq_num,
      map_intCast, Int.cast_smul_eq_zsmul K]
  exact hl.trans hr.symm

omit [IsAlgClosed K] in
/-- Canonical `K`-Lie homomorphism `K ⊗[ℚ] t.lieAlgebra ht →ₗ⁅K⁆ L` induced by a Serre
system over `K` in an arbitrary `K`-Lie algebra `L`. -/
public noncomputable def lieHomBaseChangeOfIsSerreSystem {t : DynkinType} {ht : t.Valid}
    {L : Type*} [LieRing L] [LieAlgebra K L]
    {H E F : Fin t.rank → L} (hS : TauCeti.IsSerreSystem K t.cartanMatrixᵀ H E F) :
    (K ⊗[ℚ] t.lieAlgebra ht) →ₗ⁅K⁆ L := by
  let instRat : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  let φQ : t.lieAlgebra ht →ₗ⁅ℚ⁆ L :=
    (_root_.TauCeti.serreLift (R := ℚ) (hS.changeScalars (S := ℚ))).comp
      (t.serreLiftEquiv ht).symm.toLieHom
  exact
    { toFun := TensorProduct.lift
        { toFun := fun c ↦ c • φQ.toLinearMap
          map_add' := fun c₁ c₂ ↦ by ext x; simp [add_smul]
          map_smul' := fun q c ↦ by
            ext x
            simp only [LinearMap.smul_apply, RingHom.id_apply, Algebra.smul_def, mul_smul]
            exact (rat_smul_eq_algebraMap_smul K instRat.toModule q (c • φQ x)).symm }
      map_add' := map_add _
      map_smul' := fun c z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a x => simp [TensorProduct.smul_tmul', mul_smul]
        | add z₁ z₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
      map_lie' := fun {z₁ z₂} ↦ by
        induction z₁ using TensorProduct.inductionOn with
        | tmul a x =>
          induction z₂ using TensorProduct.inductionOn with
          | tmul b y =>
            simp only [LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.lift.tmul,
              LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LieHom.coe_toLinearMap,
              LieHom.map_lie, smul_lie, lie_smul, mul_smul]
            exact smul_comm a b _
          | add w₁ w₂ h₁ h₂ => simp [lie_add, map_add, h₁, h₂]
        | add w₁ w₂ h₁ h₂ => simp [add_lie, map_add, h₁, h₂] }

omit [IsAlgClosed K] in
/-- `lieHomBaseChangeOfIsSerreSystem` maps the `i`-th Cartan generator `1 ⊗ₜ h i` to `H i`. -/
@[simp]
public theorem lieHomBaseChangeOfIsSerreSystem_h {t : DynkinType} {ht : t.Valid}
    {L : Type*} [LieRing L] [LieAlgebra K L]
    {H E F : Fin t.rank → L} (hS : TauCeti.IsSerreSystem K t.cartanMatrixᵀ H E F)
    (i : Fin t.rank) :
    lieHomBaseChangeOfIsSerreSystem K (ht := ht) hS
      ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i) = H i := by
  let instRat : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  change (1 : K) • (_root_.TauCeti.serreLift (R := ℚ) (hS.changeScalars (S := ℚ))
    ((t.serreLiftEquiv ht).symm ((t.lieBasis ht).h i))) = H i
  rw [DynkinType.serreLiftEquiv_symm_lieBasis_h, TauCeti.serreLift_serreH, one_smul]

omit [IsAlgClosed K] in
/-- `lieHomBaseChangeOfIsSerreSystem` maps the `i`-th raising generator `1 ⊗ₜ e i` to `E i`. -/
@[simp]
public theorem lieHomBaseChangeOfIsSerreSystem_e {t : DynkinType} {ht : t.Valid}
    {L : Type*} [LieRing L] [LieAlgebra K L]
    {H E F : Fin t.rank → L} (hS : TauCeti.IsSerreSystem K t.cartanMatrixᵀ H E F)
    (i : Fin t.rank) :
    lieHomBaseChangeOfIsSerreSystem K (ht := ht) hS
      ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e i) = E i := by
  let instRat : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  change (1 : K) • (_root_.TauCeti.serreLift (R := ℚ) (hS.changeScalars (S := ℚ))
    ((t.serreLiftEquiv ht).symm ((t.lieBasis ht).e i))) = E i
  rw [DynkinType.serreLiftEquiv_symm_lieBasis_e, TauCeti.serreLift_serreE, one_smul]

omit [IsAlgClosed K] in
/-- `lieHomBaseChangeOfIsSerreSystem` maps the `i`-th lowering generator `1 ⊗ₜ f i` to `F i`. -/
@[simp]
public theorem lieHomBaseChangeOfIsSerreSystem_f {t : DynkinType} {ht : t.Valid}
    {L : Type*} [LieRing L] [LieAlgebra K L]
    {H E F : Fin t.rank → L} (hS : TauCeti.IsSerreSystem K t.cartanMatrixᵀ H E F)
    (i : Fin t.rank) :
    lieHomBaseChangeOfIsSerreSystem K (ht := ht) hS
      ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f i) = F i := by
  let instRat : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  change (1 : K) • (_root_.TauCeti.serreLift (R := ℚ) (hS.changeScalars (S := ℚ))
    ((t.serreLiftEquiv ht).symm ((t.lieBasis ht).f i))) = F i
  rw [DynkinType.serreLiftEquiv_symm_lieBasis_f, TauCeti.serreLift_serreF, one_smul]

omit [IsAlgClosed K] [CharZero K] in
/-- Base-change of an integral Serre system in `ShellLieAlgebra B` to
`K ⊗[ℤ] ShellLieAlgebra B`. -/
public theorem isSerreSystem_shell_baseChange {n : ℕ} {B : _root_.Matrix (Fin n) (Fin n) ℤ}
    [Fact B.PosDef] [Fact (∀ i, Even (B i i))]
    {H0 E0 F0 : Fin n → _root_.Matrix.ShellLieAlgebra B}
    {C : _root_.Matrix (Fin n) (Fin n) ℤ}
    (hS : TauCeti.IsSerreSystem ℤ C H0 E0 F0) :
    TauCeti.IsSerreSystem K C
      (fun i ↦ (1 : K) ⊗ₜ[ℤ] H0 i)
      (fun i ↦ (1 : K) ⊗ₜ[ℤ] E0 i)
      (fun i ↦ (1 : K) ⊗ₜ[ℤ] F0 i) := by
  let fZ :
      _root_.Matrix.ShellLieAlgebra B →ₗ⁅ℤ⁆ (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra B) :=
    { toFun := fun x ↦ (1 : K) ⊗ₜ[ℤ] x
      map_add' := fun x y ↦ TensorProduct.tmul_add (1 : K) x y
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, TensorProduct.tmul_smul]
      map_lie' := fun {x y} ↦ by simp [LieAlgebra.ExtendScalars.bracket_tmul] }
  have hmap := hS.map fZ
  have hpow : ∀ (k : ℕ) (u v : K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra B),
      (LieAlgebra.ad K _ u ^ k) v = (LieAlgebra.ad ℤ _ u ^ k) v := fun k u v ↦ by
    induction k generalizing v with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl
  refine
    { lie_H_H := hmap.lie_H_H
      lie_E_F_self := hmap.lie_E_F_self
      lie_E_F_of_ne := hmap.lie_E_F_of_ne
      lie_H_E := hmap.lie_H_E
      lie_H_F := hmap.lie_H_F
      ad_pow_lie_E_E := fun i j ↦ by rw [hpow]; exact hmap.ad_pow_lie_E_E i j
      ad_pow_lie_F_F := fun i j ↦ by rw [hpow]; exact hmap.ad_pow_lie_F_F i j }

omit [IsAlgClosed K] [CharZero K] in
private theorem isSerreSystem_shell_cartan {t : DynkinType}
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) :
    TauCeti.IsSerreSystem K t.cartanMatrixᵀ
      (fun i ↦ (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.cartan B (Pi.single i 1))
      (fun i ↦ (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyE B hdiag i)
      (fun i ↦ (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyF B hdiag i) := by
  rw [hCM]
  exact isSerreSystem_shell_baseChange K
    (_root_.Matrix.ShellLieAlgebra.isSerreSystem hB.out hdiag hoff)

/-- Canonical `K`-Lie isomorphism `K ⊗[ℚ] t.lieAlgebra ht ≃ₗ⁅K⁆ K ⊗[ℤ] ShellLieAlgebra B` for
a simply-laced valid Dynkin type `t` whose transposed Cartan matrix equals `B`. -/
public noncomputable def shellLieEquivOfCartan {t : DynkinType} {ht : t.Valid}
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) :
    (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra B) := by
  let hS_K := isSerreSystem_shell_cartan K B hdiag hoff hCM
  let φ := lieHomBaseChangeOfIsSerreSystem K (ht := ht) hS_K
  have hSimple : LieAlgebra.IsSimple K (K ⊗[ℚ] t.lieAlgebra ht) :=
    isSimple_lieAlgebra_baseChange (ht := ht) K
  have hker_ne : φ.ker ≠ ⊤ := by
    intro htop
    let i0 : Fin t.rank := ⟨0, t.rank_pos ht⟩
    have hmem : (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e i0 ∈ φ.ker := by rw [htop]; trivial
    have hval : (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyE B hdiag i0 = 0 :=
      (lieHomBaseChangeOfIsSerreSystem_e K hS_K i0).symm.trans hmem
    have hne : (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyE B hdiag i0 ≠ 0 := by
      rw [_root_.Matrix.ShellLieAlgebra.chevalleyE_def, ← shellBasis_inr B K]
      exact (shellBasis B K).ne_zero _
    exact hne hval
  have hinj : Function.Injective φ :=
    (LieHom.ker_eq_bot φ).mp ((hSimple.eq_bot_or_eq_top φ.ker).resolve_right hker_ne)
  have hsurj : Function.Surjective φ := by
    let S_Z : LieSubalgebra ℤ (_root_.Matrix.ShellLieAlgebra B) :=
      { carrier := {z | (1 : K) ⊗ₜ[ℤ] z ∈ φ.range}
        add_mem' := fun {x y} hx hy ↦ by
          change (1 : K) ⊗ₜ[ℤ] (x + y) ∈ φ.range
          rw [TensorProduct.tmul_add]; exact φ.range.add_mem hx hy
        zero_mem' := by
          change (1 : K) ⊗ₜ[ℤ] (0 : _root_.Matrix.ShellLieAlgebra B) ∈ φ.range
          rw [TensorProduct.tmul_zero]; exact φ.range.zero_mem
        smul_mem' := fun r {x} hx ↦ by
          change (1 : K) ⊗ₜ[ℤ] (r • x) ∈ φ.range
          rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul K]
          exact φ.range.smul_mem _ hx
        lie_mem' := fun {x y} hx hy ↦ by
          change (1 : K) ⊗ₜ[ℤ] ⁅x, y⁆ ∈ φ.range
          have hbr :
              (1 : K) ⊗ₜ[ℤ] ⁅x, y⁆ = ⁅(1 : K) ⊗ₜ[ℤ] x, (1 : K) ⊗ₜ[ℤ] y⁆ := by
            simp [LieAlgebra.ExtendScalars.bracket_tmul]
          rw [hbr]; exact φ.range.lie_mem hx hy }
    have hspan_le : LieSubalgebra.lieSpan ℤ (_root_.Matrix.ShellLieAlgebra B)
        (Set.range (_root_.Matrix.ShellLieAlgebra.chevalleyE B hdiag) ∪
          Set.range (_root_.Matrix.ShellLieAlgebra.chevalleyF B hdiag)) ≤ S_Z := by
      rw [LieSubalgebra.lieSpan_le]
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨(1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e i,
          lieHomBaseChangeOfIsSerreSystem_e K hS_K i⟩
      · exact ⟨(1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f i,
          lieHomBaseChangeOfIsSerreSystem_f K hS_K i⟩
    rw [_root_.Matrix.ShellLieAlgebra.lieSpan_chevalleyE_chevalleyF_eq_top hB.out hdiag hoff,
      top_le_iff] at hspan_le
    intro w
    suffices w ∈ φ.range from this
    induction w using TensorProduct.inductionOn with
    | tmul c z =>
      have hz : (1 : K) ⊗ₜ[ℤ] z ∈ φ.range := by
        have : z ∈ S_Z := by rw [hspan_le]; trivial
        exact this
      have hsm : c ⊗ₜ[ℤ] z = c • ((1 : K) ⊗ₜ[ℤ] z) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsm]; exact φ.range.smul_mem c hz
    | add w₁ w₂ h₁ h₂ => exact φ.range.add_mem h₁ h₂
  exact LieEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- `shellLieEquivOfCartan` maps `1 ⊗ₜ h i` to `shellCartan B K (Pi.single i 1)`. -/
@[simp]
public theorem shellLieEquivOfCartan_h {t : DynkinType} {ht : t.Valid}
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) (i : Fin t.rank) :
    shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i) =
      shellCartan B K (Pi.single i 1) :=
  lieHomBaseChangeOfIsSerreSystem_h K (ht := ht) (isSerreSystem_shell_cartan K B hdiag hoff hCM) i

/-- `shellLieEquivOfCartan` maps `1 ⊗ₜ e i` to `1 ⊗ₜ chevalleyE B hdiag i`. -/
@[simp]
public theorem shellLieEquivOfCartan_e {t : DynkinType} {ht : t.Valid}
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) (i : Fin t.rank) :
    shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).e i) =
      (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyE B hdiag i :=
  lieHomBaseChangeOfIsSerreSystem_e K (ht := ht) (isSerreSystem_shell_cartan K B hdiag hoff hCM) i

/-- `shellLieEquivOfCartan` maps `1 ⊗ₜ f i` to `1 ⊗ₜ chevalleyF B hdiag i`. -/
@[simp]
public theorem shellLieEquivOfCartan_f {t : DynkinType} {ht : t.Valid}
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) (i : Fin t.rank) :
    shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).f i) =
      (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyF B hdiag i :=
  lieHomBaseChangeOfIsSerreSystem_f K (ht := ht) (isSerreSystem_shell_cartan K B hdiag hoff hCM) i

/-- Canonical `K`-Lie isomorphism for `E_6` into `K ⊗[ℤ] ShellLieAlgebra (E 6)`. -/
public noncomputable def e6ShellEquiv (ht : DynkinType.E6.Valid) :
    (K ⊗[ℚ] DynkinType.E6.lieAlgebra ht) ≃ₗ⁅K⁆
      (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)) :=
  shellLieEquivOfCartan (t := .E6) (ht := ht) K (CartanMatrix.E 6) (hB := instFactPosDefE6)
    (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6)
    (by rw [DynkinType.cartanMatrix_E6]; exact CartanMatrix.E_isSymm 6)

/-- Canonical `K`-Lie isomorphism for `E_7` into `K ⊗[ℤ] ShellLieAlgebra (E 7)`. -/
public noncomputable def e7ShellEquiv (ht : DynkinType.E7.Valid) :
    (K ⊗[ℚ] DynkinType.E7.lieAlgebra ht) ≃ₗ⁅K⁆
      (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 7)) :=
  shellLieEquivOfCartan (t := .E7) (ht := ht) K (CartanMatrix.E 7) (hB := instFactPosDefE7)
    (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7) (CartanMatrix.E_off_diag_nonpos 7)
    (by rw [DynkinType.cartanMatrix_E7]; exact CartanMatrix.E_isSymm 7)

/-- Canonical `K`-Lie isomorphism for `E_8` into `K ⊗[ℤ] ShellLieAlgebra (E 8)`. -/
public noncomputable def e8ShellEquiv (ht : DynkinType.E8.Valid) :
    (K ⊗[ℚ] DynkinType.E8.lieAlgebra ht) ≃ₗ⁅K⁆
      (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 8)) :=
  shellLieEquivOfCartan (t := .E8) (ht := ht) K (CartanMatrix.E 8) (hB := instFactPosDefE8)
    (hev := instFactEvenDiagE 8) (CartanMatrix.E_diag 8) (CartanMatrix.E_off_diag_nonpos 8)
    (by rw [DynkinType.cartanMatrix_E8]; exact CartanMatrix.E_isSymm 8)

/-- `e6ShellEquiv` maps `1 ⊗ₜ e i` to the Chevalley raising generator in `E_6`. -/
@[simp]
public theorem e6ShellEquiv_e (ht : DynkinType.E6.Valid) (i : Fin 6) :
    e6ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.E6.lieBasis ht).e i) =
      (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyE (CartanMatrix.E 6)
        (CartanMatrix.E_diag 6) i :=
  shellLieEquivOfCartan_e (t := .E6) (ht := ht) K (CartanMatrix.E 6) (hB := instFactPosDefE6)
    (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) _ i

/-- `e6ShellEquiv` maps `1 ⊗ₜ f i` to the Chevalley lowering generator in `E_6`. -/
@[simp]
public theorem e6ShellEquiv_f (ht : DynkinType.E6.Valid) (i : Fin 6) :
    e6ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.E6.lieBasis ht).f i) =
      (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyF (CartanMatrix.E 6)
        (CartanMatrix.E_diag 6) i :=
  shellLieEquivOfCartan_f (t := .E6) (ht := ht) K (CartanMatrix.E 6) (hB := instFactPosDefE6)
    (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) _ i

/-- `e7ShellEquiv` maps `1 ⊗ₜ e i` to the Chevalley raising generator in `E_7`. -/
@[simp]
public theorem e7ShellEquiv_e (ht : DynkinType.E7.Valid) (i : Fin 7) :
    e7ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.E7.lieBasis ht).e i) =
      (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyE (CartanMatrix.E 7)
        (CartanMatrix.E_diag 7) i :=
  shellLieEquivOfCartan_e (t := .E7) (ht := ht) K (CartanMatrix.E 7) (hB := instFactPosDefE7)
    (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7) (CartanMatrix.E_off_diag_nonpos 7) _ i

/-- `e7ShellEquiv` maps `1 ⊗ₜ f i` to the Chevalley lowering generator in `E_7`. -/
@[simp]
public theorem e7ShellEquiv_f (ht : DynkinType.E7.Valid) (i : Fin 7) :
    e7ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.E7.lieBasis ht).f i) =
      (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyF (CartanMatrix.E 7)
        (CartanMatrix.E_diag 7) i :=
  shellLieEquivOfCartan_f (t := .E7) (ht := ht) K (CartanMatrix.E 7) (hB := instFactPosDefE7)
    (hev := instFactEvenDiagE 7) (CartanMatrix.E_diag 7) (CartanMatrix.E_off_diag_nonpos 7) _ i

/-- `e8ShellEquiv` maps `1 ⊗ₜ e i` to the Chevalley raising generator in `E_8`. -/
@[simp]
public theorem e8ShellEquiv_e (ht : DynkinType.E8.Valid) (i : Fin 8) :
    e8ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.E8.lieBasis ht).e i) =
      (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyE (CartanMatrix.E 8)
        (CartanMatrix.E_diag 8) i :=
  shellLieEquivOfCartan_e (t := .E8) (ht := ht) K (CartanMatrix.E 8) (hB := instFactPosDefE8)
    (hev := instFactEvenDiagE 8) (CartanMatrix.E_diag 8) (CartanMatrix.E_off_diag_nonpos 8) _ i

/-- `e8ShellEquiv` maps `1 ⊗ₜ f i` to the Chevalley lowering generator in `E_8`. -/
@[simp]
public theorem e8ShellEquiv_f (ht : DynkinType.E8.Valid) (i : Fin 8) :
    e8ShellEquiv K ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.E8.lieBasis ht).f i) =
      (1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyF (CartanMatrix.E 8)
        (CartanMatrix.E_diag 8) i :=
  shellLieEquivOfCartan_f (t := .E8) (ht := ht) K (CartanMatrix.E 8) (hB := instFactPosDefE8)
    (hev := instFactEvenDiagE 8) (CartanMatrix.E_diag 8) (CartanMatrix.E_off_diag_nonpos 8) _ i

end ShellSerreEquiv

/-! ### Section 3: Coordinate-Grading Derivations on `ShellLieAlgebra` -/

section ShellGrading

/-- The `K`-linear coordinate-grading derivation on `K ⊗[ℤ] Matrix.ShellLieAlgebra B` for
an integer weight `w : Fin n → ℤ`: kills Cartan vectors and scales `1 ⊗ₜ root a` by
`(w ⬝ᵥ a : K)`. -/
public noncomputable def shellGradeDeriv {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (w : Fin n → ℤ) :
    (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra B) →ₗ[K]
      (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra B) :=
  (shellBasis B K).constr K fun idx ↦
    match idx with
    | .inl _ => 0
    | .inr a => ((w ⬝ᵥ (a : Fin n → ℤ) : ℤ) : K) • shellBasis B K (.inr a)

/-- `shellGradeDeriv B K w` annihilates every Cartan vector `shellCartan B K h`. -/
@[simp]
public theorem shellGradeDeriv_cartan {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (w h : Fin n → ℤ) :
    shellGradeDeriv B K w (shellCartan B K h) = 0 := by
  have hh : h = ∑ i : Fin n, h i • Pi.single i (1 : ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hc : shellCartan B K h = ∑ i : Fin n, (h i : K) • shellBasis B K (.inl i) := by
    rw [shellCartan_def]
    conv_lhs => rw [hh, map_sum]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul K, shellBasis_inl]
  rw [hc, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, shellGradeDeriv, Module.Basis.constr_basis, smul_zero]

/-- `shellGradeDeriv B K w` scales `shellRoot B K a` by `(w ⬝ᵥ a : K)`. -/
@[simp]
public theorem shellGradeDeriv_root {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (w : Fin n → ℤ) (a : B.normTwoShell) :
    shellGradeDeriv B K w (shellRoot B K a) =
      ((w ⬝ᵥ (a : Fin n → ℤ) : ℤ) : K) • shellRoot B K a := by
  rw [shellRoot_def, ← shellBasis_inr, shellGradeDeriv, Module.Basis.constr_basis]

/-- `shellGradeDeriv B K w` is a Lie derivation of `K ⊗[ℤ] Matrix.ShellLieAlgebra B`. -/
public theorem shellGradeDeriv_lie {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    [Fact B.PosDef] [Fact (∀ i, Even (B i i))]
    (K : Type u) [Field K] (w : Fin n → ℤ)
    (u v : K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra B) :
    shellGradeDeriv B K w ⁅u, v⁆ =
      ⁅shellGradeDeriv B K w u, v⁆ + ⁅u, shellGradeDeriv B K w v⁆ := by
  suffices hbasis : ∀ p q : Fin n ⊕ B.normTwoShell,
      shellGradeDeriv B K w ⁅shellBasis B K p, shellBasis B K q⁆ =
        ⁅shellGradeDeriv B K w (shellBasis B K p), shellBasis B K q⁆ +
          ⁅shellBasis B K p, shellGradeDeriv B K w (shellBasis B K q)⁆ by
    rw [← shellBasis_sum_repr B K u, ← shellBasis_sum_repr B K v]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hbasis q p, smul_add, smul_add]
  intro p q
  rcases p with i | a <;> rcases q with j | c
  · simp [← shellCartan_def]
  · simp only [shellBasis_inl, shellBasis_inr, ← shellCartan_def, ← shellRoot_def]
    rw [shellCartan_lie_shellRoot, map_smul, shellGradeDeriv_root, shellGradeDeriv_cartan,
      zero_lie, zero_add, lie_smul, shellCartan_lie_shellRoot, smul_comm]
  · simp only [shellBasis_inl, shellBasis_inr, ← shellCartan_def, ← shellRoot_def]
    rw [← lie_skew (shellRoot B K a), shellCartan_lie_shellRoot, map_neg, map_smul,
      shellGradeDeriv_root, shellGradeDeriv_cartan, lie_zero, add_zero, smul_lie,
      ← lie_skew (shellRoot B K a), shellCartan_lie_shellRoot, smul_neg, smul_comm]
  · simp only [shellBasis_inr, ← shellRoot_def, shellRoot_lie_shellRoot, shellGradeDeriv_root,
      smul_lie, lie_smul]
    by_cases hm : (a : Fin n → ℤ) + c ∈ B.normTwoShell
    · rw [_root_.Matrix.ShellLieAlgebra.rootBracket_of_mem hm, Units.smul_def,
        TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul K, map_smul, ← shellRoot_def,
        shellGradeDeriv_root, dotProduct_add, Int.cast_add, add_smul, smul_add,
        smul_comm (((B.orderedSignForm a c).negOnePow : ℤ) : K),
        smul_comm (((B.orderedSignForm a c).negOnePow : ℤ) : K)]
    · by_cases hz : (a : Fin n → ℤ) + c = 0
      · rw [_root_.Matrix.ShellLieAlgebra.rootBracket_of_add_eq_zero hz, Units.smul_def,
          TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul K, map_smul, ← shellCartan_def,
          shellGradeDeriv_cartan, smul_zero, ← add_smul, ← Int.cast_add, ← dotProduct_add, hz,
          dotProduct_zero, Int.cast_zero, zero_smul]
      · rw [_root_.Matrix.ShellLieAlgebra.rootBracket_of_notMem_of_add_ne_zero hm hz,
          TensorProduct.tmul_zero, map_zero, smul_zero, smul_zero, add_zero]

/-- Action of `shellGradeDeriv B K (Pi.single i 1)` on the raising generator `chevalleyE`. -/
public theorem shellGradeDeriv_single_chevalleyE {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (hdiag : ∀ i, B i i = 2) (i j : Fin n) :
    shellGradeDeriv B K (Pi.single i 1)
        ((1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyE B hdiag j) =
      (if j = i then (1 : K) else 0) •
        ((1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyE B hdiag j) := by
  rw [_root_.Matrix.ShellLieAlgebra.chevalleyE_def]
  change shellGradeDeriv B K (Pi.single i 1) (shellRoot B K _) = _
  rw [shellGradeDeriv_root]; congr 1
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- Action of `shellGradeDeriv B K (Pi.single i 1)` on the lowering generator `chevalleyF`. -/
public theorem shellGradeDeriv_single_chevalleyF {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] (hdiag : ∀ i, B i i = 2) (i j : Fin n) :
    shellGradeDeriv B K (Pi.single i 1)
        ((1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyF B hdiag j) =
      (if j = i then (-1 : K) else 0) •
        ((1 : K) ⊗ₜ[ℤ] _root_.Matrix.ShellLieAlgebra.chevalleyF B hdiag j) := by
  rw [_root_.Matrix.ShellLieAlgebra.chevalleyF_def]
  change shellGradeDeriv B K (Pi.single i 1) (shellRoot B K _) = _
  rw [shellGradeDeriv_root]; congr 1
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- Exact characterization of `shellGradeDeriv B K w v = (k : K) • v` in coordinates of
`shellBasis B K`. -/
public theorem shellGradeDeriv_eq_smul_iff {n : ℕ} (B : _root_.Matrix (Fin n) (Fin n) ℤ)
    (K : Type u) [Field K] [CharZero K] (w : Fin n → ℤ) (k : ℤ)
    (v : K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra B) :
    shellGradeDeriv B K w v = (k : K) • v ↔
      (k ≠ 0 → ∀ j : Fin n, (shellBasis B K).repr v (.inl j) = 0) ∧
        ∀ a : B.normTwoShell, w ⬝ᵥ (a : Fin n → ℤ) ≠ k →
          (shellBasis B K).repr v (.inr a) = 0 := by
  let b := shellBasis B K
  have hrepr : ∀ idx : Fin n ⊕ B.normTwoShell,
      b.repr (shellGradeDeriv B K w v) idx =
        match idx with
        | .inl _ => 0
        | .inr a => ((w ⬝ᵥ (a : Fin n → ℤ) : ℤ) : K) * b.repr v (.inr a) := by
    intro idx
    conv_lhs => rw [← shellBasis_sum_repr B K v, map_sum, map_sum]
    rw [Finsupp.coe_finsetSum, Finset.sum_apply]
    have hterm : ∀ idx' : Fin n ⊕ B.normTwoShell,
        (shellBasis B K).repr
            (shellGradeDeriv B K w ((shellBasis B K).repr v idx' • shellBasis B K idx')) idx =
          if idx' = idx then
            match idx with
            | .inl _ => 0
            | .inr a => ((w ⬝ᵥ (a : Fin n → ℤ) : ℤ) : K) * b.repr v (.inr a)
          else 0 := by
      intro idx'
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      cases idx' with
      | inl j =>
        rw [shellBasis_inl, ← shellCartan_def, shellGradeDeriv_cartan, map_zero,
          Finsupp.zero_apply, mul_zero]
        by_cases h : (Sum.inl j : Fin n ⊕ B.normTwoShell) = idx
        · subst h; simp
        · simp [h]
      | inr a =>
        rw [shellBasis_inr, ← shellRoot_def, shellGradeDeriv_root, map_smul, Finsupp.smul_apply,
          smul_eq_mul, shellRoot_def, ← shellBasis_inr, (shellBasis B K).repr_self,
          Finsupp.single_apply]
        by_cases h : (Sum.inr a : Fin n ⊕ B.normTwoShell) = idx
        · subst h; simp [b, mul_comm]
        · simp [h]
    change ∑ x ∈ ((shellBasis B K).repr v).support,
        (shellBasis B K).repr
          (shellGradeDeriv B K w ((shellBasis B K).repr v x • shellBasis B K x)) idx = _
    simp_rw [hterm]
    by_cases hmem : idx ∈ ((shellBasis B K).repr v).support
    · simp [hmem]
    · have h0 : b.repr v idx = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [Finset.sum_eq_zero fun idx' hidx' ↦ by
        have hne : idx' ≠ idx := fun heq ↦ hmem (heq ▸ hidx'); simp [hne]]
      cases idx with | inl _ => rfl | inr a => simp [h0]
  constructor
  · intro heq
    refine ⟨fun hk j ↦ ?_, fun a ha ↦ ?_⟩
    · have h0 := congrArg (fun z ↦ b.repr z (.inl j)) heq
      rw [hrepr (.inl j), map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left (by exact_mod_cast hk)
    · have h0 := congrArg (fun z ↦ b.repr z (.inr a)) heq
      rw [hrepr (.inr a), map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
      have hsub : (((w ⬝ᵥ (a : Fin n → ℤ) : ℤ) : K) - (k : K)) * b.repr v (.inr a) = 0 := by
        linear_combination h0
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (by exact_mod_cast ha))
  · rintro ⟨hcart, hroot⟩
    apply b.repr.injective; ext idx
    rw [hrepr idx, map_smul, Finsupp.smul_apply, smul_eq_mul]
    cases idx with
    | inl j =>
      by_cases hk : k = 0
      · subst hk; simp
      · rw [hcart hk j, mul_zero]
    | inr a =>
      dsimp only
      by_cases ha : w ⬝ᵥ (a : Fin n → ℤ) = k
      · rw [ha]
      · rw [hroot a ha, mul_zero, mul_zero]

/-- For a Cartan shell equivalence `φ = shellLieEquivOfCartan`, `x ∈ gradeSubmodule t ht i k K`
iff `φ x` is supported purely on Cartan (when `k = 0`) and roots `a` with `a i = k`. -/
public theorem shell_mem_gradeSubmodule_iff {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) (i : Fin t.rank) (k : ℤ) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x ∈ gradeSubmodule t ht i k K ↔
      (k ≠ 0 → ∀ j : Fin t.rank,
        (shellBasis B K).repr (shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM x)
          (.inl j) = 0) ∧
        ∀ a : B.normTwoShell, a.1 i ≠ k →
          (shellBasis B K).repr (shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM x)
            (.inr a) = 0 := by
  let φ := shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM
  rw [mem_gradeSubmodule_iff_deriv K φ i (shellGradeDeriv B K (Pi.single i 1))
    (shellGradeDeriv_lie B K (Pi.single i 1))
    (fun j ↦ by
      rw [shellLieEquivOfCartan_e]; exact shellGradeDeriv_single_chevalleyE B K hdiag i j)
    (fun j ↦ by
      rw [shellLieEquivOfCartan_f]; exact shellGradeDeriv_single_chevalleyF B K hdiag i j),
    shellGradeDeriv_eq_smul_iff]
  have hdot (a : B.normTwoShell) : (Pi.single i (1 : ℤ) : Fin t.rank → ℤ) ⬝ᵥ a.1 = a.1 i := by simp
  simp_rw [hdot]; rfl

/-- Every nonzero simple-root coordinate `rootCoord t ht γ i` occurs as `a i` for some
`a ∈ B.normTwoShell`. -/
public theorem shell_rootCoord_eq_zero_or_exists {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) (i : Fin t.rank) (γ : Fin t.numRoots) :
    rootCoord t ht γ i = 0 ∨ ∃ a : B.normTwoShell, a.1 i = rootCoord t ht γ i := by
  by_cases h0 : rootCoord t ht γ i = 0
  · exact Or.inl h0
  · right
    let φ := shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM
    obtain ⟨v, hv_ne, hv_eq⟩ := exists_ne_zero_deriv_eq_rootCoord K φ i
      (shellGradeDeriv B K (Pi.single i 1)) (shellGradeDeriv_lie B K (Pi.single i 1))
      (fun j ↦ by
        rw [shellLieEquivOfCartan_e]; exact shellGradeDeriv_single_chevalleyE B K hdiag i j)
      (fun j ↦ by
        rw [shellLieEquivOfCartan_f]; exact shellGradeDeriv_single_chevalleyF B K hdiag i j) γ
    obtain ⟨hcart, hroot⟩ := (shellGradeDeriv_eq_smul_iff B K (Pi.single i 1) _ v).mp hv_eq
    have hne_root : ∃ a : B.normTwoShell, (shellBasis B K).repr v (.inr a) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hv_ne; apply (shellBasis B K).repr.injective
      ext (j | a)
      · exact hcart h0 j
      · exact hall a
    obtain ⟨a, ha⟩ := hne_root
    refine ⟨a, ?_⟩
    by_contra hne
    exact ha (hroot a (by simpa using hne))

/-- If every `a ∈ B.normTwoShell` satisfies `|a i| ≤ M` (for `0 ≤ M`), then every root `γ`
of `t` satisfies `|rootCoord t ht γ i| ≤ M`. -/
public theorem shell_abs_rootCoord_le {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) (i : Fin t.rank) {M : ℤ} (hM : 0 ≤ M)
    (hbound : ∀ a : B.normTwoShell, |a.1 i| ≤ M) (γ : Fin t.numRoots) :
    |rootCoord t ht γ i| ≤ M := by
  rcases shell_rootCoord_eq_zero_or_exists (ht := ht) K B hdiag hoff hCM i γ with h0 | ⟨a, ha⟩
  · simpa [h0] using hM
  · rw [← ha]; exact hbound a

/-- If there exists a root `a ∈ B.normTwoShell` with `a i = k` (`k ≠ 0`), then there exists
`γ : Fin t.numRoots` with `rootCoord t ht γ i = k`. -/
public theorem shell_exists_rootCoord_eq {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) (i : Fin t.rank) {k : ℤ} (hk : k ≠ 0)
    (a : B.normTwoShell) (ha : a.1 i = k) :
    ∃ γ : Fin t.numRoots, rootCoord t ht γ i = k := by
  let φ := shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM
  let x := φ.symm (shellRoot B K a)
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have h1 := congrArg φ h0
    rw [show φ x = shellRoot B K a from φ.apply_symm_apply _, map_zero, shellRoot_def,
      ← shellBasis_inr] at h1
    exact (shellBasis B K).ne_zero (.inr a) h1
  have hx_mem : x ∈ gradeSubmodule t ht i k K := by
    rw [shell_mem_gradeSubmodule_iff K (ht := ht) B hdiag hoff hCM i k x]
    dsimp only [x]; rw [LieEquiv.apply_symm_apply]
    refine ⟨fun _ j ↦ shellBasis_repr_shellRoot_inl B K a j, fun c hc ↦ ?_⟩
    rw [shellBasis_repr_shellRoot_inr]
    have hne : a ≠ c := fun heq ↦ hc (heq ▸ ha); simp [hne]
  obtain ⟨hcart, hroot⟩ := (mem_gradeSubmodule_iff K i k x).mp hx_mem
  have hex : ∃ γ : Fin t.numRoots,
      ((chevalleyLieBasis t ht).baseChange K).repr x (.inr γ) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hx_ne; apply ((chevalleyLieBasis t ht).baseChange K).repr.injective
    ext (j | γ)
    · exact hcart hk j
    · exact hall γ
  obtain ⟨γ, hγ⟩ := hex
  exact ⟨γ, by_contra fun hne ↦ hγ (hroot γ hne)⟩

/-- Characterization of `negUnipotentSubmodule t ht ({i}ᶜ) K` via `shellLieEquivOfCartan`. -/
public theorem shell_mem_negUnipotentSubmodule_iff {t : DynkinType} {ht : t.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) (i : Fin t.rank) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x ∈ negUnipotentSubmodule t ht ({i}ᶜ) K ↔
      (∀ j : Fin t.rank,
        (shellBasis B K).repr (shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM x)
          (.inl j) = 0) ∧
        ∀ a : B.normTwoShell, 0 ≤ a.1 i →
          (shellBasis B K).repr (shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM x)
            (.inr a) = 0 := by
  let φ := shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM
  let b := (chevalleyLieBasis t ht).baseChange K
  let sb := shellBasis B K
  constructor
  · intro hx
    obtain ⟨hinl, hinr⟩ := (mem_negUnipotentSubmodule_iff K ({i}ᶜ) x).mp hx
    have hterm : ∀ γ : Fin t.numRoots, γ ∉ parabolicRoots t ht ({i}ᶜ) →
        (∀ j, sb.repr (φ (b (.inr γ))) (.inl j) = 0) ∧
          ∀ a : B.normTwoShell, 0 ≤ a.1 i → sb.repr (φ (b (.inr γ))) (.inr a) = 0 := by
      intro γ hγ
      have hlt : rootCoord t ht γ i < 0 := by
        by_contra hge; push Not at hge
        apply hγ; rw [mem_parabolicRoots]; intro j hj
        have hji : j = i := by simpa using hj
        rwa [hji]
      have hmem : b (.inr γ) ∈ gradeSubmodule t ht i (rootCoord t ht γ i) K := by
        rw [show b (.inr γ) = (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ by
          simp [b, Module.Basis.baseChange_apply]]
        exact one_tmul_chevalleySystem_mem_gradeSubmodule K rfl
      obtain ⟨hc, hr⟩ :=
        (shell_mem_gradeSubmodule_iff K (ht := ht) B hdiag hoff hCM i _ _).mp hmem
      exact ⟨hc (by omega), fun a ha ↦ hr a (by omega)⟩
    have hzero : ∀ idx' : Fin t.rank ⊕ B.normTwoShell,
        (∀ γ, γ ∉ parabolicRoots t ht ({i}ᶜ) → sb.repr (φ (b (.inr γ))) idx' = 0) →
        sb.repr (φ x) idx' = 0 := fun idx' hγ0 ↦ by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rcases idx with m | γ
      · rw [hinl m, zero_mul]
      · by_cases hγ : γ ∈ parabolicRoots t ht ({i}ᶜ)
        · rw [hinr γ hγ, zero_mul]
        · rw [hγ0 γ hγ, mul_zero]
    exact ⟨fun j ↦ hzero (.inl j) fun γ hγ ↦ (hterm γ hγ).1 j,
      fun a ha ↦ hzero (.inr a) fun γ hγ ↦ (hterm γ hγ).2 a ha⟩
  · rintro ⟨hc, hr⟩
    have hx_eq : x =
        ∑ idx ∈ (sb.repr (φ x)).support, sb.repr (φ x) idx • φ.symm (sb idx) := by
      apply φ.injective; rw [map_sum]
      trans ∑ idx ∈ (sb.repr (φ x)).support, sb.repr (φ x) idx • sb idx
      · exact (shellBasis_sum_repr B K (φ x)).symm
      · refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [map_smul]
        exact congrArg (sb.repr (φ x) idx • ·) (φ.apply_symm_apply (sb idx)).symm
    rw [hx_eq]
    refine Submodule.sum_mem _ fun idx _ ↦ ?_
    cases idx with
    | inl j => rw [hc j, zero_smul]; exact Submodule.zero_mem _
    | inr a =>
      by_cases ha : 0 ≤ a.1 i
      · rw [hr a ha, zero_smul]; exact Submodule.zero_mem _
      · push Not at ha
        refine Submodule.smul_mem _ _ (gradeSubmodule_le_negUnipotent K ha ?_)
        rw [shell_mem_gradeSubmodule_iff K (ht := ht) B hdiag hoff hCM i (a.1 i)
          (φ.symm (sb (.inr a))), LieEquiv.apply_symm_apply]
        refine ⟨fun _ j ↦ by
            rw [shellBasis_inr, ← shellRoot_def]; exact shellBasis_repr_shellRoot_inl B K a j,
          fun c hc' ↦ ?_⟩
        rw [shellBasis_inr, ← shellRoot_def, shellBasis_repr_shellRoot_inr]
        have hne : a ≠ c := fun heq ↦ hc' (heq ▸ rfl); simp [hne]

/-- Characterization of `parabolicIntersectOpp D K ({i}ᶜ)` via `shellLieEquivOfCartan` when
`w₀` negates simple-root coordinate `i` to `i'`. -/
public theorem shell_mem_parabolicIntersectOpp_iff {t : DynkinType} {ht : t.Valid}
    (D : DynkinType.ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (B : _root_.Matrix (Fin t.rank) (Fin t.rank) ℤ)
    [hB : Fact B.PosDef] [hev : Fact (∀ i, Even (B i i))]
    (hdiag : ∀ i, B i i = 2) (hoff : ∀ i j, i ≠ j → B i j ≤ 0)
    (hCM : t.cartanMatrixᵀ = B) {i i' : Fin t.rank}
    (hopp : ∀ γ : Fin t.numRoots,
      rootCoord t ht (longestRootPerm t ht γ) i = -rootCoord t ht γ i')
    (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x ∈ parabolicIntersectOpp D K ({i}ᶜ) ↔
      ∀ a : B.normTwoShell, (a.1 i < 0 ∨ 0 < a.1 i') →
        (shellBasis B K).repr (shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM x)
          (.inr a) = 0 := by
  let φ := shellLieEquivOfCartan K (ht := ht) B hdiag hoff hCM
  let b := (chevalleyLieBasis t ht).baseChange K
  let sb := shellBasis B K
  rw [mem_parabolicIntersectOpp_iff_of_opp K D hopp]
  constructor
  · intro hx a ha
    have hb_inl (m k : Fin t.rank) : b (.inl m) ∈ gradeSubmodule t ht k 0 K := by
      rw [show b (.inl m) = (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h m by
        simp [b, Module.Basis.baseChange_apply]]
      exact one_tmul_h_mem_gradeSubmodule_zero K k m
    have hb_inr (γ : Fin t.numRoots) (k : Fin t.rank) :
        b (.inr γ) ∈ gradeSubmodule t ht k (rootCoord t ht γ k) K := by
      rw [show b (.inr γ) = (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ by
        simp [b, Module.Basis.baseChange_apply]]
      exact one_tmul_chevalleySystem_mem_gradeSubmodule K rfl
    have hterm : ∀ idx : Fin t.rank ⊕ Fin t.numRoots,
        b.repr x idx ≠ 0 → sb.repr (φ (b idx)) (.inr a) = 0 := fun idx hidx ↦ by
      cases idx with
      | inl m =>
        rcases ha with h1 | h2
        · exact ((shell_mem_gradeSubmodule_iff K (ht := ht) B hdiag hoff hCM i 0 _).mp
            (hb_inl m i)).2 a (by omega)
        · exact ((shell_mem_gradeSubmodule_iff K (ht := ht) B hdiag hoff hCM i' 0 _).mp
            (hb_inl m i')).2 a (by omega)
      | inr γ =>
        have hok : ¬ (rootCoord t ht γ i < 0 ∨ 0 < rootCoord t ht γ i') :=
          fun hbad ↦ hidx (hx γ hbad)
        push Not at hok
        rcases ha with h1 | h2
        · exact ((shell_mem_gradeSubmodule_iff K (ht := ht) B hdiag hoff hCM i _ _).mp
            (hb_inr γ i)).2 a (by omega)
        · exact ((shell_mem_gradeSubmodule_iff K (ht := ht) B hdiag hoff hCM i' _ _).mp
            (hb_inr γ i')).2 a (by omega)
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases h0 : b.repr x idx = 0
    · rw [h0, zero_mul]
    · rw [hterm idx h0, mul_zero]
  · intro hshell γ hγ
    have hsb_inl (m k : Fin t.rank) : φ.symm (sb (.inl m)) ∈ gradeSubmodule t ht k 0 K := by
      rw [shell_mem_gradeSubmodule_iff K (ht := ht) B hdiag hoff hCM k 0,
        LieEquiv.apply_symm_apply]
      refine ⟨fun h0 _ ↦ (h0 rfl).elim, fun c _ ↦ ?_⟩
      rw [shellBasis_inl, ← shellCartan_def]; exact shellBasis_repr_shellCartan_inr B K _ c
    have hsb_inr (a : B.normTwoShell) (k : Fin t.rank) :
        φ.symm (sb (.inr a)) ∈ gradeSubmodule t ht k (a.1 k) K := by
      rw [shell_mem_gradeSubmodule_iff K (ht := ht) B hdiag hoff hCM k (a.1 k),
        LieEquiv.apply_symm_apply]
      refine ⟨fun _ j ↦ by
          rw [shellBasis_inr, ← shellRoot_def]; exact shellBasis_repr_shellRoot_inl B K a j,
        fun c hc ↦ ?_⟩
      rw [shellBasis_inr, ← shellRoot_def, shellBasis_repr_shellRoot_inr]
      have hne : a ≠ c := fun heq ↦ hc (heq ▸ rfl); simp [hne]
    have hterm : ∀ idx : Fin t.rank ⊕ B.normTwoShell,
        sb.repr (φ x) idx ≠ 0 → b.repr (φ.symm (sb idx)) (.inr γ) = 0 := fun idx hidx ↦ by
      cases idx with
      | inl m =>
        rcases hγ with h1 | h2
        · exact ((mem_gradeSubmodule_iff K i 0 _).mp (hsb_inl m i)).2 γ (by omega)
        · exact ((mem_gradeSubmodule_iff K i' 0 _).mp (hsb_inl m i')).2 γ (by omega)
      | inr a =>
        have hok : ¬ (a.1 i < 0 ∨ 0 < a.1 i') := fun hbad ↦ hidx (hshell a hbad)
        push Not at hok
        rcases hγ with h1 | h2
        · exact ((mem_gradeSubmodule_iff K i (a.1 i) _).mp (hsb_inr a i)).2 γ (by omega)
        · exact ((mem_gradeSubmodule_iff K i' (a.1 i') _).mp (hsb_inr a i')).2 γ (by omega)
    have hx_eq : x =
        ∑ idx ∈ (sb.repr (φ x)).support, sb.repr (φ x) idx • φ.symm (sb idx) := by
      apply φ.injective; rw [map_sum]
      trans ∑ idx ∈ (sb.repr (φ x)).support, sb.repr (φ x) idx • sb idx
      · exact (shellBasis_sum_repr B K (φ x)).symm
      · refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [map_smul]
        exact congrArg (sb.repr (φ x) idx • ·) (φ.apply_symm_apply (sb idx)).symm
    rw [hx_eq, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun idx hidx ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
      hterm idx (Finsupp.mem_support_iff.mp hidx), mul_zero]

end ShellGrading

/-! ### Section 4: Exceptional Diagram Symmetries and `E_6` Opposition -/

section ExceptionalSymmetry

private theorem mulVec_comp_eq_of_submatrix {n : ℕ} {B : _root_.Matrix (Fin n) (Fin n) ℤ}
    {σ : Equiv.Perm (Fin n)} (hσ : B.submatrix σ σ = B)
    {v : Fin n → ℤ} (hv : v ∘ σ = v) :
    (B *ᵥ v) ∘ σ = B *ᵥ v := by
  conv_rhs => rw [← hσ, ← hv]
  rw [_root_.Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id]

/-- The Dynkin diagram of `G_2` has no nontrivial symmetry. -/
public theorem diagramSymmetry_G2_eq_bot : DynkinType.G2.diagramSymmetry = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  have hsub : (CartanMatrix.G₂ᵀ).submatrix σ σ = CartanMatrix.G₂ᵀ := by
    have h := DynkinType.mem_diagramSymmetry_iff_submatrix.mp hσ
    rwa [DynkinType.cartanMatrix_G2] at h
  have hfix := mulVec_comp_eq_of_submatrix hsub (v := fun _ ↦ 1) rfl
  have hinj : Function.Injective (CartanMatrix.G₂ᵀ *ᵥ fun _ ↦ (1 : ℤ)) := by decide
  ext i; exact congrArg Fin.val (hinj (congrFun hfix i))

/-- The Dynkin diagram of `F_4` has no nontrivial symmetry. -/
public theorem diagramSymmetry_F4_eq_bot : DynkinType.F4.diagramSymmetry = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  have hsub : CartanMatrix.F₄.submatrix σ σ = CartanMatrix.F₄ := by
    have h := DynkinType.mem_diagramSymmetry_iff_submatrix.mp hσ
    rwa [DynkinType.cartanMatrix_F4] at h
  have hfix := mulVec_comp_eq_of_submatrix hsub
    (mulVec_comp_eq_of_submatrix hsub (v := fun _ ↦ 1) rfl)
  have hinj :
      Function.Injective (CartanMatrix.F₄ *ᵥ (CartanMatrix.F₄ *ᵥ fun _ ↦ (1 : ℤ))) := by decide
  ext i; exact congrArg Fin.val (hinj (congrFun hfix i))

/-- The Dynkin diagram of `E_7` has no nontrivial symmetry. -/
public theorem diagramSymmetry_E7_eq_bot : DynkinType.E7.diagramSymmetry = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  have hsub : (CartanMatrix.E 7).submatrix σ σ = CartanMatrix.E 7 := by
    have h := DynkinType.mem_diagramSymmetry_iff_submatrix.mp hσ
    rwa [DynkinType.cartanMatrix_E7] at h
  have hfix := mulVec_comp_eq_of_submatrix hsub
    (mulVec_comp_eq_of_submatrix hsub (mulVec_comp_eq_of_submatrix hsub (v := fun _ ↦ 1) rfl))
  have hinj : Function.Injective (CartanMatrix.E 7 *ᵥ (CartanMatrix.E 7 *ᵥ
      (CartanMatrix.E 7 *ᵥ fun _ ↦ (1 : ℤ)))) := by decide
  ext i; exact congrArg Fin.val (hinj (congrFun hfix i))

/-- Every diagram symmetry of `E_6` is either the identity or `graphPermE6`. -/
public theorem mem_diagramSymmetry_E6_iff (σ : Equiv.Perm (Fin 6)) :
    σ ∈ DynkinType.E6.diagramSymmetry ↔ σ = 1 ∨ σ = graphPermE6 := by
  constructor
  · intro hσ
    have hent : ∀ i j : Fin 6, CartanMatrix.E 6 (σ i) (σ j) = CartanMatrix.E 6 i j := fun i j ↦ by
      have h := DynkinType.mem_diagramSymmetry_iff.mp hσ i j
      rwa [DynkinType.cartanMatrix_E6] at h
    have hsub : (CartanMatrix.E 6).submatrix σ σ = CartanMatrix.E 6 := by
      ext i j; exact hent i j
    have hfix := mulVec_comp_eq_of_submatrix hsub
      (mulVec_comp_eq_of_submatrix hsub (v := fun _ ↦ 1) rfl)
    let w : Fin 6 → ℤ := CartanMatrix.E 6 *ᵥ (CartanMatrix.E 6 *ᵥ fun _ ↦ (1 : ℤ))
    have hw : ∀ i : Fin 6, w (σ i) = w i := fun i ↦ congrFun hfix i
    have hw_vals : w 0 = 2 ∧ w 1 = 3 ∧ w 2 = 0 ∧ w 3 = -3 ∧ w 4 = 0 ∧ w 5 = 2 := by decide
    have hσ1 : σ 1 = 1 := by
      have h1 := hw 1; generalize hk : σ 1 = k at h1; fin_cases k <;> simp_all
    have hσ3 : σ 3 = 3 := by
      have h3 := hw 3; generalize hk : σ 3 = k at h3; fin_cases k <;> simp_all
    have hσ0 : σ 0 = 0 ∨ σ 0 = 5 := by
      have h0 := hw 0; generalize hk : σ 0 = k at h0; fin_cases k <;> simp_all
    have hσ2 : σ 2 = 2 ∨ σ 2 = 4 := by
      have h2 := hw 2; generalize hk : σ 2 = k at h2; fin_cases k <;> simp_all
    rcases hσ0 with h0 | h0
    · left
      have hσ5 : σ 5 = 5 := by
        have h5 := hw 5; generalize hk : σ 5 = k at h5
        fin_cases k <;> first | exact absurd (σ.injective (hk.trans h0.symm)) (by decide) | simp_all
      have hσ2' : σ 2 = 2 := hσ2.resolve_right fun h2 ↦ by
        have := hent 0 2; rw [h0, h2] at this; exact absurd this (by decide)
      have hσ4 : σ 4 = 4 := by
        have h4 := hw 4; generalize hk : σ 4 = k at h4
        fin_cases k <;>
          first | exact absurd (σ.injective (hk.trans hσ2'.symm)) (by decide) | simp_all
      ext i; fin_cases i <;> simp [h0, hσ1, hσ2', hσ3, hσ4, hσ5]
    · right
      have hσ5 : σ 5 = 0 := by
        have h5 := hw 5; generalize hk : σ 5 = k at h5
        fin_cases k <;> first | exact absurd (σ.injective (hk.trans h0.symm)) (by decide) | simp_all
      have hσ2' : σ 2 = 4 := hσ2.resolve_left fun h2 ↦ by
        have := hent 0 2; rw [h0, h2] at this; exact absurd this (by decide)
      have hσ4 : σ 4 = 2 := by
        have h4 := hw 4; generalize hk : σ 4 = k at h4
        fin_cases k <;>
          first | exact absurd (σ.injective (hk.trans hσ2'.symm)) (by decide) | simp_all
      ext i; fin_cases i <;> simp [h0, hσ1, hσ2', hσ3, hσ4, hσ5]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact DynkinType.mem_diagramSymmetry_iff.mpr fun i j ↦ cartanMatrix_E6_graphPermE6 i j

/-- The opposition involution `-w₀` of `E_6` equals `graphPermE6`. -/
public theorem oppositionDynkinPerm_E6 (ht : DynkinType.E6.Valid) :
    oppositionDynkinPerm .E6 ht = graphPermE6 := by
  have hmem := (mem_diagramSymmetry_E6_iff _).mp (oppositionDynkinPerm_mem_diagramSymmetry .E6 ht)
  rcases hmem with h1 | hgraph
  · exfalso
    let P := DynkinType.E6.rationalRootSystem ht
    let b := DynkinType.E6.rationalBase ht
    let α : Fin DynkinType.E6.rank → (Fin DynkinType.E6.rank → ℚ) :=
      fun k ↦ P.root (DynkinType.E6.simpleIndex ht k)
    let Q : AddSubgroup (Fin DynkinType.E6.rank → ℚ) := AddSubgroup.closure (Set.range α)
    let c₀ : Fin DynkinType.E6.rank → ℚ := fun k ↦
      match k.1 with | 0 => 4 / 3 | 1 => 1 | 2 => 5 / 3 | 3 => 2 | 4 => 4 / 3 | _ => 2 / 3
    let ω₀ : Fin DynkinType.E6.rank → ℚ := ∑ k : Fin DynkinType.E6.rank, c₀ k • α k
    have hpair_α : ∀ j k : Fin DynkinType.E6.rank,
        P.coroot' (DynkinType.E6.simpleIndex ht j) (α k) = (CartanMatrix.E 6 k j : ℚ) := by
      intro j k
      have hcart := DynkinType.cartanMatrix_rationalBase .E6 ht k j
      rw [DynkinType.cartanMatrix_E6] at hcart
      have h1' := (DynkinType.E6.rationalBase ht).algebraMap_cartanMatrixIn_apply (S := ℤ)
        (DynkinType.E6.simpleSupportEquiv ht k) (DynkinType.E6.simpleSupportEquiv ht j)
      dsimp only [P, α]
      rw [← hcart, RootPairing.root_coroot'_eq_pairing]
      simpa only [DynkinType.coe_simpleSupportEquiv, eq_intCast] using h1'.symm
    have hpair_ω₀ : ∀ j : Fin DynkinType.E6.rank,
        P.coroot' (DynkinType.E6.simpleIndex ht j) ω₀ = if j.1 = 0 then (1 : ℚ) else 0 := by
      intro j; dsimp only [ω₀]; rw [map_sum]; simp_rw [map_smul, smul_eq_mul, hpair_α]
      change (∑ k : Fin 6, c₀ k * (CartanMatrix.E 6 k j : ℚ)) = _
      rcases j with ⟨jv, hjv⟩; have hj6 : jv < 6 := hjv
      interval_cases jv <;>
        simp [Fin.sum_univ_six, c₀, CartanMatrix.E_six_eq] <;> norm_num
    have hpair_Q : ∀ x ∈ Q, ∀ j : Fin DynkinType.E6.rank,
        ∃ z : ℤ, P.coroot' (DynkinType.E6.simpleIndex ht j) x = (z : ℚ) := fun x hx ↦
      AddSubgroup.closure_induction (p := fun y _ ↦ ∀ j : Fin DynkinType.E6.rank,
          ∃ z : ℤ, P.coroot' (DynkinType.E6.simpleIndex ht j) y = (z : ℚ))
        (by rintro _ ⟨k, rfl⟩ j; exact ⟨CartanMatrix.E 6 k j, hpair_α j k⟩)
        (fun j ↦ ⟨0, by rw [map_zero, Int.cast_zero]⟩)
        (fun _ _ _ _ hu hv j ↦ let ⟨zu, hzu⟩ := hu j; let ⟨zv, hzv⟩ := hv j
          ⟨zu + zv, by rw [map_add, hzu, hzv, Int.cast_add]⟩)
        (fun _ _ hu j ↦ let ⟨zu, hzu⟩ := hu j; ⟨-zu, by rw [map_neg, hzu, Int.cast_neg]⟩) hx
    have hweyl_pres : ∀ (L : List b.support), TauCeti.wordProd P b L • ω₀ - ω₀ ∈ Q := by
      intro L
      induction L with
      | nil => rw [TauCeti.wordProd_nil, one_smul, sub_self]; exact Q.zero_mem
      | cons a rest ih =>
        rw [TauCeti.wordProd_cons, mul_smul]
        let j : Fin DynkinType.E6.rank := (DynkinType.E6.simpleSupportEquiv ht).symm a
        have ha_eq : (a : Fin DynkinType.E6.numRoots) = DynkinType.E6.simpleIndex ht j := by
          rw [← DynkinType.coe_simpleSupportEquiv]
          exact (congrArg Subtype.val (Equiv.apply_symm_apply _ a)).symm
        let y := TauCeti.wordProd P b rest • ω₀
        have hrefl : RootPairing.weylGroup.ofIdx P (a : Fin DynkinType.E6.numRoots) • y =
            y - P.coroot' (DynkinType.E6.simpleIndex ht j) y • α j := by
          change P.reflection (a : Fin DynkinType.E6.numRoots) y = _
          rw [ha_eq, RootPairing.reflection_apply]
        rw [hrefl]
        obtain ⟨zq, hzq⟩ := hpair_Q (y - ω₀) ih j
        have hpy : ∃ z : ℤ, P.coroot' (DynkinType.E6.simpleIndex ht j) y = (z : ℚ) := by
          have hsub : P.coroot' (DynkinType.E6.simpleIndex ht j) y =
              P.coroot' (DynkinType.E6.simpleIndex ht j) (y - ω₀) +
                P.coroot' (DynkinType.E6.simpleIndex ht j) ω₀ := by rw [map_sub]; ring
          rw [hsub, hzq, hpair_ω₀]
          by_cases hj : j.1 = 0
          · exact ⟨zq + 1, by simp [hj]⟩
          · exact ⟨zq, by simp [hj]⟩
        obtain ⟨z, hz⟩ := hpy
        have hstep : y - (z : ℚ) • α j - ω₀ = (y - ω₀) - z • α j := by
          rw [← Int.cast_smul_eq_zsmul ℚ]; abel
        rw [hz, hstep]
        exact Q.sub_mem ih (Q.zsmul_mem (AddSubgroup.subset_closure ⟨j, rfl⟩) z)
    obtain ⟨L, hL⟩ := TauCeti.exists_wordProd_eq P b (TauCeti.longestElement P b)
    have hw0_mem : TauCeti.longestElement P b • ω₀ - ω₀ ∈ Q := hL ▸ hweyl_pres L
    have hw0_neg : TauCeti.longestElement P b • ω₀ = -ω₀ := by
      dsimp only [ω₀]; rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_comm]
      have hneg : TauCeti.longestElement P b • α k = -α k := by
        have hw_root : TauCeti.longestElement P b • α k =
            P.root (longestRootPerm .E6 ht (DynkinType.E6.simpleIndex ht k)) := by
          rw [longestRootPerm_apply]
          exact RootPairing.weylGroup_apply_root P (TauCeti.longestElement P b)
            (DynkinType.E6.simpleIndex ht k)
        rw [hw_root, root_eq_sum_rootCoord .E6 ht]
        have hcoords : ∀ j : Fin DynkinType.E6.rank,
            (rootCoord .E6 ht (longestRootPerm .E6 ht (DynkinType.E6.simpleIndex ht k)) j : ℚ) =
              -(rootCoord .E6 ht (DynkinType.E6.simpleIndex ht k) j : ℚ) := fun j ↦ by
          have hj1 : oppositionDynkinPerm .E6 ht j = j := by rw [h1]; rfl
          rw [rootCoord_longestRootPerm_eq_neg_opposition, hj1, Int.cast_neg]
        simp_rw [hcoords, neg_smul, Finset.sum_neg_distrib]
        rw [← root_eq_sum_rootCoord .E6 ht (DynkinType.E6.simpleIndex ht k)]
      rw [hneg, smul_neg]
    rw [hw0_neg] at hw0_mem
    have h2ω : -ω₀ - ω₀ = ∑ k : Fin DynkinType.E6.rank, (-(2 : ℚ) * c₀ k) • α k := by
      dsimp only [ω₀]; rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← neg_smul, ← sub_smul]; congr 1; ring
    have hQ_int : ∀ x ∈ Q, ∃ f : Fin DynkinType.E6.rank → ℤ,
        x = ∑ k : Fin DynkinType.E6.rank, (f k : ℚ) • α k := fun x hx ↦
      AddSubgroup.closure_induction (p := fun y _ ↦ ∃ f : Fin DynkinType.E6.rank → ℤ,
          y = ∑ k : Fin DynkinType.E6.rank, (f k : ℚ) • α k)
        (by
          rintro _ ⟨k, rfl⟩; refine ⟨Pi.single k 1, ?_⟩
          rw [Finset.sum_eq_single k]
          · rw [Pi.single_eq_same, Int.cast_one, one_smul]
          · intro m _ hm; rw [Pi.single_eq_of_ne hm, Int.cast_zero, zero_smul]
          · intro hm; exact absurd (Finset.mem_univ k) hm)
        ⟨fun _ ↦ 0, by simp only [Int.cast_zero, zero_smul, Finset.sum_const_zero]⟩
        (fun _ _ _ _ ⟨fu, hfu⟩ ⟨fv, hfv⟩ ↦ ⟨fu + fv, by
          rw [hfu, hfv, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.add_apply, Int.cast_add, add_smul]⟩)
        (fun _ _ ⟨fu, hfu⟩ ↦ ⟨-fu, by
          rw [hfu, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.neg_apply, Int.cast_neg, neg_smul]⟩) hx
    obtain ⟨f, hf⟩ := hQ_int _ hw0_mem
    rw [h2ω] at hf
    have hli : LinearIndependent ℚ α := by
      have hcomp : α =
          (fun s : b.support ↦ P.root s) ∘ DynkinType.E6.simpleSupportEquiv ht := by
        funext k; dsimp only [α, Function.comp_apply]; rw [DynkinType.coe_simpleSupportEquiv]
      rw [hcomp]
      exact b.linearIndepOn_root.comp _ (DynkinType.E6.simpleSupportEquiv ht).injective
    have hlin := (Fintype.linearIndependent_iff.mp hli)
      (fun k ↦ -(2 : ℚ) * c₀ k - (f k : ℚ))
      (by simp_rw [sub_smul, Finset.sum_sub_distrib, hf, sub_self])
    let i0 : Fin DynkinType.E6.rank := ⟨0, by decide⟩
    have h0 := hlin i0
    have hf0 : (f i0 : ℚ) = -(8 / 3 : ℚ) := by
      rw [show c₀ i0 = 4 / 3 from rfl] at h0; linarith
    have h3f : 3 * f i0 = -8 :=
      Int.cast_injective (α := ℚ) (by push_cast; linarith)
    omega
  · exact hgraph

/-- For `E_6`, `longestRootPerm` negates the `i`-th root coordinate via `graphPermE6 i`. -/
public theorem e6_rootCoord_longestRootPerm (ht : DynkinType.E6.Valid)
    (γ : Fin DynkinType.E6.numRoots) (i : Fin 6) :
    rootCoord .E6 ht (longestRootPerm .E6 ht γ) i = -rootCoord .E6 ht γ (graphPermE6 i) := by
  refine (rootCoord_longestRootPerm_eq_neg_opposition .E6 ht γ i).trans ?_
  rw [oppositionDynkinPerm_E6 ht]; rfl

end ExceptionalSymmetry

/-! ### Section 5: Integral Sum-of-Squares Root Classification Identities -/

section RootIdentities

/-- Exact quadratic form of `CartanMatrix.E 6`. -/
public theorem e6_quad_eq (a : Fin 6 → ℤ) :
    a ⬝ᵥ CartanMatrix.E 6 *ᵥ a =
      2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2 + a 5 ^ 2) -
        2 * (a 0 * a 2 + a 1 * a 3 + a 2 * a 3 + a 3 * a 4 + a 4 * a 5) := by
  rw [CartanMatrix.E_six_eq]; simp [dotProduct, _root_.Matrix.mulVec, Fin.sum_univ_six]; ring

/-- Universal `E_6` sum-of-squares identity classifying all 72 roots of `E_6`. -/
public theorem e6_quad_sos (a : (CartanMatrix.E 6).normTwoShell) :
    (2 * a.1 5 - a.1 0) ^ 2 + (2 * (a.1 4 - a.1 5) - a.1 0) ^ 2 +
      (2 * (a.1 3 - a.1 4) - a.1 0) ^ 2 + (2 * (a.1 1 + a.1 2 - a.1 3) - a.1 0) ^ 2 +
      (2 * (a.1 1 - a.1 2) + a.1 0) ^ 2 + 3 * a.1 0 ^ 2 = 8 := by
  have h := _root_.Matrix.mem_normTwoShell.mp a.2; rw [e6_quad_eq] at h; linarith

/-- Exact quadratic form of `CartanMatrix.E 7`. -/
public theorem e7_quad_eq (a : Fin 7 → ℤ) :
    a ⬝ᵥ CartanMatrix.E 7 *ᵥ a =
      2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2 + a 5 ^ 2 + a 6 ^ 2) -
        2 * (a 0 * a 2 + a 1 * a 3 + a 2 * a 3 + a 3 * a 4 + a 4 * a 5 + a 5 * a 6) := by
  rw [CartanMatrix.E_seven_eq]; simp [dotProduct, _root_.Matrix.mulVec, Fin.sum_univ_seven]; ring

/-- Exact quadratic form of `CartanMatrix.E 8`. -/
public theorem e8_quad_eq (a : Fin 8 → ℤ) :
    a ⬝ᵥ CartanMatrix.E 8 *ᵥ a =
      2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2 + a 5 ^ 2 + a 6 ^ 2 + a 7 ^ 2) -
        2 * (a 0 * a 2 + a 1 * a 3 + a 2 * a 3 + a 3 * a 4 +
          a 4 * a 5 + a 5 * a 6 + a 6 * a 7) := by
  rw [CartanMatrix.E_eight_eq]; simp [dotProduct, _root_.Matrix.mulVec, Fin.sum_univ_eight]; ring

/-- If `θ ∈ B.normTwoShell` satisfies `B *ᵥ θ = Pi.single i 1`, then any root
`a ∈ B.normTwoShell` with `a i = 2` equals `θ` (unique grade-2 root). -/
public theorem eq_highestRoot_of_coord_eq_two {n : ℕ} {B : _root_.Matrix (Fin n) (Fin n) ℤ}
    (hB : B.PosDef) {i : Fin n} {θ : Fin n → ℤ}
    (hθ : θ ∈ B.normTwoShell) (hBθ : B *ᵥ θ = Pi.single i 1)
    {a : B.normTwoShell} (ha : a.1 i = 2) : a.1 = θ := by
  by_contra hne
  have hpos := hB.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hS := hB.isHermitian.isSymm
  have hcalc : (a.1 - θ) ⬝ᵥ B *ᵥ (a.1 - θ) =
      a.1 ⬝ᵥ B *ᵥ a.1 - 2 * (a.1 ⬝ᵥ B *ᵥ θ) + θ ⬝ᵥ B *ᵥ θ := by
    rw [_root_.Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have hcomm : θ ⬝ᵥ B *ᵥ a.1 = a.1 ⬝ᵥ B *ᵥ θ := by
      rw [_root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.mulVec_transpose, hS.eq,
        dotProduct_comm]
    rw [hcomm]; ring
  have haθ : a.1 ⬝ᵥ B *ᵥ θ = 2 := by rw [hBθ]; simp [ha]
  rw [star_trivial, hcalc, _root_.Matrix.mem_normTwoShell.mp a.2,
    _root_.Matrix.mem_normTwoShell.mp hθ, haθ] at hpos
  omega

/-- Cauchy-Schwarz coordinate bound `d * (a i)^2 ≤ 2 * w i` from a dual vector `w` satisfying
`B *ᵥ w = d • Pi.single i 1` with `d > 0`. -/
public theorem abs_coord_le_of_dualVec {n : ℕ} {B : _root_.Matrix (Fin n) (Fin n) ℤ}
    (hB : B.PosDef) {i : Fin n} {w : Fin n → ℤ} {d : ℤ} (hd : 0 < d)
    (hBw : B *ᵥ w = d • Pi.single i 1) (a : B.normTwoShell) :
    d * (a.1 i) ^ 2 ≤ 2 * w i := by
  have hS := hB.isHermitian.isSymm
  have hnn : 0 ≤ (w i • a.1 - a.1 i • w) ⬝ᵥ B *ᵥ (w i • a.1 - a.1 i • w) := by
    by_cases hz : w i • a.1 - a.1 i • w = 0
    · rw [hz, _root_.Matrix.mulVec_zero, dotProduct_zero]
    · exact le_of_lt (hB.dotProduct_mulVec_pos hz)
  have hwi : 0 < w i := by
    have hw_ne : w ≠ 0 := by
      intro hw0; rw [hw0, _root_.Matrix.mulVec_zero] at hBw
      have h0 := congrFun hBw i; simp at h0; omega
    have hpos := hB.dotProduct_mulVec_pos hw_ne
    rw [hBw] at hpos
    simp only [star_trivial, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at hpos
    nlinarith
  have hcalc : (w i • a.1 - a.1 i • w) ⬝ᵥ B *ᵥ (w i • a.1 - a.1 i • w) =
      w i * (2 * w i - d * a.1 i ^ 2) := by
    rw [_root_.Matrix.mulVec_sub, _root_.Matrix.mulVec_smul, _root_.Matrix.mulVec_smul,
      sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, _root_.Matrix.mem_normTwoShell.mp a.2]
    have haw : a.1 ⬝ᵥ B *ᵥ w = d * a.1 i := by
      rw [hBw, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    have hwa : w ⬝ᵥ B *ᵥ a.1 = d * a.1 i := by
      rw [_root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.mulVec_transpose, hS.eq,
        dotProduct_comm, haw]
    have hww : w ⬝ᵥ B *ᵥ w = d * w i := by
      rw [hBw, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    rw [haw, hwa, hww]; simp only [smul_eq_mul]; ring
  rw [hcalc] at hnn; nlinarith

end RootIdentities

end PaperLib.AlgebraicGeometry.SphericalFlagVariety

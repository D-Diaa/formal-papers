module

public import PaperLib.AlgebraicGeometry.ModularCurve.DiamondDegeneracy.Diamond

import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples

/-!
# Level-Degeneracy Tower and Fine-Moduli `Y₁(N)` Tower

Across divisible positive levels `M ∣ N` (`d = N / M`), precomposition with the torsion-scaling
embedding `ι_{M, N} : ℤ/Mℤ ↪ ℤ/Nℤ` (`ZMod.scaleAddMonoidHom`) induces functorial naive
level-degeneracy morphisms `[Γ₁(N)]_naive ⟶ [Γ₁(M)]_naive` and `[Γ(N)]_naive ⟶ [Γ(M)]_naive`
(`P ↦ dP`, `(P, Q) ↦ (dP, dQ)`) over arbitrary bases `B`. Where `N` is invertible on `B` (so `M` is
also invertible on `B`), naive-Drinfeld transport yields `[Γ(N)] ⟶ [Γ₁(N)]`
(`ModuliProblem.gammaToGammaOne`) and the Drinfeld degeneracy tower `[Γ₁(N)] ⟶ [Γ₁(M)]` and
`[Γ(N)] ⟶ [Γ(M)]`. For `4 ≤ M` and `M ∣ N` over arbitrary `B`, Yoneda transport across `Y₁(N)_B`
(`EllObj.yOne`) produces cartesian degeneracy arrows `Y₁(N)_B ⟶ Y₁(M)_B` (`EllObj.yOneDegeneracy`)
pulling `yOnePoint` back to `(N / M) • yOnePoint`, together with the right diamond action on
`Y₁(N)_B` (`EllObj.yOneDiamondAction`).

## Main declarations

* `AlgebraicGeometry.ModuliProblem.gammaOneNaiveDegeneracy`,
  `AlgebraicGeometry.ModuliProblem.gammaNaiveDegeneracy`,
  `AlgebraicGeometry.ModuliProblem.gammaToGammaOne`,
  `AlgebraicGeometry.ModuliProblem.gammaOneDegeneracy`, and
  `AlgebraicGeometry.ModuliProblem.gammaDegeneracy`: naive and Drinfeld degeneracy towers.
* `AlgebraicGeometry.EllObj.yOneDegeneracy` and
  `AlgebraicGeometry.EllObj.yOneDiamondAction`: fine-moduli degeneracy arrows and diamond
  automorphisms on `Y₁(N)_B` (`N ≥ 4`).
* `AlgebraicGeometry.curve37a1AlgClosureObj`,
  `AlgebraicGeometry.exists_nontrivial_gammaOneDiamondAction_five`, and
  `AlgebraicGeometry.nontrivial_yOneDiamondAction_and_degeneracy`: non-vacuity and
  non-tautology witnesses over `Spec (AlgebraicClosure ℚ)`.
-/

public section

open scoped MatrixGroups

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj

universe u

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

namespace ModuliProblem

open TauCeti.AlgebraicGeometry.ModuliProblem

/-! ### Naive level-degeneracy tower across `M ∣ N` -/

section NaiveDegeneracy

variable (B : Scheme.{u}) {L M N : ℕ} [NeZero N]

private theorem injective_toMultiplicative_scaleAddMonoidHom (h : M ∣ N) :
    Function.Injective (AddMonoidHom.toMultiplicative (ZMod.scaleAddMonoidHom h)) := by
  intro x y hxy
  exact Multiplicative.toAdd.injective
    (ZMod.scaleAddMonoidHom_injective h (congrArg Multiplicative.toAdd hxy))

private theorem injective_toMultiplicative_scaleAddMonoidHom_prodMap (h : M ∣ N) :
    Function.Injective (AddMonoidHom.toMultiplicative
      ((ZMod.scaleAddMonoidHom h).prodMap (ZMod.scaleAddMonoidHom h))) := by
  intro x y hxy
  have hxy' := congrArg Multiplicative.toAdd hxy
  exact Multiplicative.toAdd.injective (Prod.ext
    (ZMod.scaleAddMonoidHom_injective h (congrArg Prod.fst hxy'))
    (ZMod.scaleAddMonoidHom_injective h (congrArg Prod.snd hxy')))

/-- **The naive `[Γ₁]` degeneracy morphism `[Γ₁(N)]_naive ⟶ [Γ₁(M)]_naive` across `M ∣ N`.** -/
noncomputable def gammaOneNaiveDegeneracy (h : M ∣ N) : gammaOneNaive B N ⟶ gammaOneNaive B M :=
  naiveLevelMap B (AddMonoidHom.toMultiplicative (ZMod.scaleAddMonoidHom h))
    (injective_toMultiplicative_scaleAddMonoidHom h)

/-- **The naive `[Γ]` level-degeneracy morphism `[Γ(N)]_naive ⟶ [Γ(M)]_naive` across `M ∣ N`.** -/
noncomputable def gammaNaiveDegeneracy (h : M ∣ N) : gammaNaive B N ⟶ gammaNaive B M :=
  naiveLevelMap B
    (AddMonoidHom.toMultiplicative ((ZMod.scaleAddMonoidHom h).prodMap (ZMod.scaleAddMonoidHom h)))
    (injective_toMultiplicative_scaleAddMonoidHom_prodMap h)

variable {B}

/-- Evaluation of `gammaOneNaiveDegeneracy` on underlying group homomorphisms. -/
@[simp]
theorem naiveLevelEquiv_gammaOneNaiveDegeneracy_app (h : M ∣ N) (X : EllObj B)
    (α : (gammaOneNaive B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaOneNaiveDegeneracy B h).app (op X) α)).1 =
      (naiveLevelEquiv X α).1.comp (AddMonoidHom.toMultiplicative (ZMod.scaleAddMonoidHom h)) :=
  naiveLevelEquiv_naiveLevelMap_app _ _ X α

/-- Evaluation of `gammaNaiveDegeneracy` on underlying group homomorphisms. -/
@[simp]
theorem naiveLevelEquiv_gammaNaiveDegeneracy_app (h : M ∣ N) (X : EllObj B)
    (α : (gammaNaive B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaNaiveDegeneracy B h).app (op X) α)).1 =
      (naiveLevelEquiv X α).1.comp (AddMonoidHom.toMultiplicative
        ((ZMod.scaleAddMonoidHom h).prodMap (ZMod.scaleAddMonoidHom h))) :=
  naiveLevelEquiv_naiveLevelMap_app _ _ X α

/-- On `S`-points of `E`, `gammaOneNaiveDegeneracy B h` sends `P` to `P ^ (N / M)`. -/
theorem gammaOneNaiveEquiv_gammaOneNaiveDegeneracy_app_torsionι [NeZero M] (h : M ∣ N)
    (X : EllObj B) (α : (gammaOneNaive B N).obj (op X)) :
    (gammaOneNaiveEquiv X ((gammaOneNaiveDegeneracy B h).app (op X) α)).1 ≫ X.curve.torsionι M =
      ((gammaOneNaiveEquiv X α).1 ≫ X.curve.torsionι N) ^ (N / M) := by
  rw [gammaOneNaiveEquiv_apply_torsionι, naiveLevelEquiv_gammaOneNaiveDegeneracy_app,
    MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
    Function.comp_apply, toAdd_ofAdd, ZMod.scaleAddMonoidHom_one,
    gammaOneNaiveEquiv_apply_torsionι, ← map_pow]
  exact congrArg _ (Multiplicative.toAdd.injective (by simp))

/-- On first `S`-points of `E`, `gammaNaiveDegeneracy B h` sends `(P, Q)` to `P ^ (N / M)`. -/
theorem gammaNaiveEquiv_gammaNaiveDegeneracy_app_fst_torsionι [NeZero M] (h : M ∣ N)
    (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaNaiveEquiv X ((gammaNaiveDegeneracy B h).app (op X) α)).1.1 ≫ X.curve.torsionι M =
      ((gammaNaiveEquiv X α).1.1 ≫ X.curve.torsionι N) ^ (N / M) := by
  rw [gammaNaiveEquiv_apply_fst_torsionι, naiveLevelEquiv_gammaNaiveDegeneracy_app,
    MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
    Function.comp_apply, toAdd_ofAdd, AddMonoidHom.coe_prodMap, Prod.map_apply,
    ZMod.scaleAddMonoidHom_one, map_zero, gammaNaiveEquiv_apply_fst_torsionι, ← map_pow]
  exact congrArg _ (Multiplicative.toAdd.injective (by ext <;> simp))

/-- On second `S`-points of `E`, `gammaNaiveDegeneracy B h` sends `(P, Q)` to `Q ^ (N / M)`. -/
theorem gammaNaiveEquiv_gammaNaiveDegeneracy_app_snd_torsionι [NeZero M] (h : M ∣ N)
    (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaNaiveEquiv X ((gammaNaiveDegeneracy B h).app (op X) α)).1.2 ≫ X.curve.torsionι M =
      ((gammaNaiveEquiv X α).1.2 ≫ X.curve.torsionι N) ^ (N / M) := by
  rw [gammaNaiveEquiv_apply_snd_torsionι, naiveLevelEquiv_gammaNaiveDegeneracy_app,
    MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
    Function.comp_apply, toAdd_ofAdd, AddMonoidHom.coe_prodMap, Prod.map_apply,
    ZMod.scaleAddMonoidHom_one, map_zero, gammaNaiveEquiv_apply_snd_torsionι, ← map_pow]
  exact congrArg _ (Multiplicative.toAdd.injective (by ext <;> simp))

variable (B) in
/-- At equal levels `N ∣ N`, `gammaOneNaiveDegeneracy` is the identity morphism. -/
@[simp]
theorem gammaOneNaiveDegeneracy_self (h : N ∣ N := dvd_rfl) :
    gammaOneNaiveDegeneracy B h = 𝟙 (gammaOneNaive B N) := by ext X α z; simp

variable (B) in
/-- **Functoriality of naive `[Γ₁]` degeneracy morphisms across `L ∣ M ∣ N`.** -/
@[reassoc (attr := simp)]
theorem gammaOneNaiveDegeneracy_comp [NeZero L] [NeZero M] (hLM : L ∣ M) (hMN : M ∣ N) :
    gammaOneNaiveDegeneracy B hMN ≫ gammaOneNaiveDegeneracy B hLM =
      gammaOneNaiveDegeneracy B (hLM.trans hMN) := by
  refine naiveLevel_hom_ext fun X α ↦ MonoidHom.ext fun z ↦ ?_
  change (naiveLevelEquiv X ((gammaOneNaiveDegeneracy B hLM).app (op X)
      ((gammaOneNaiveDegeneracy B hMN).app (op X) α))).1 z =
    (naiveLevelEquiv X ((gammaOneNaiveDegeneracy B (hLM.trans hMN)).app (op X) α)).1 z
  rw [naiveLevelEquiv_gammaOneNaiveDegeneracy_app, naiveLevelEquiv_gammaOneNaiveDegeneracy_app,
    naiveLevelEquiv_gammaOneNaiveDegeneracy_app, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative, AddMonoidHom.coe_toMultiplicative,
    AddMonoidHom.coe_toMultiplicative, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    toAdd_ofAdd, ← AddMonoidHom.comp_apply, ZMod.scaleAddMonoidHom_comp]

variable (B) in
/-- At equal levels `N ∣ N`, `gammaNaiveDegeneracy` is the identity morphism. -/
@[simp]
theorem gammaNaiveDegeneracy_self (h : N ∣ N := dvd_rfl) :
    gammaNaiveDegeneracy B h = 𝟙 (gammaNaive B N) := by ext X α z; simp

variable (B) in
/-- **Functoriality of naive `[Γ]` degeneracy morphisms across `L ∣ M ∣ N`.** -/
@[reassoc (attr := simp)]
theorem gammaNaiveDegeneracy_comp [NeZero L] [NeZero M] (hLM : L ∣ M) (hMN : M ∣ N) :
    gammaNaiveDegeneracy B hMN ≫ gammaNaiveDegeneracy B hLM =
      gammaNaiveDegeneracy B (hLM.trans hMN) := by
  refine naiveLevel_hom_ext fun X α ↦ MonoidHom.ext fun z ↦ ?_
  change (naiveLevelEquiv X ((gammaNaiveDegeneracy B hLM).app (op X)
      ((gammaNaiveDegeneracy B hMN).app (op X) α))).1 z =
    (naiveLevelEquiv X ((gammaNaiveDegeneracy B (hLM.trans hMN)).app (op X) α)).1 z
  have hprod : ((ZMod.scaleAddMonoidHom hMN).prodMap (ZMod.scaleAddMonoidHom hMN)).comp
      ((ZMod.scaleAddMonoidHom hLM).prodMap (ZMod.scaleAddMonoidHom hLM)) =
      (ZMod.scaleAddMonoidHom (hLM.trans hMN)).prodMap
        (ZMod.scaleAddMonoidHom (hLM.trans hMN)) := by
    ext p <;> exact DFunLike.congr_fun (ZMod.scaleAddMonoidHom_comp hLM hMN) _
  rw [naiveLevelEquiv_gammaNaiveDegeneracy_app, naiveLevelEquiv_gammaNaiveDegeneracy_app,
    naiveLevelEquiv_gammaNaiveDegeneracy_app, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative, AddMonoidHom.coe_toMultiplicative,
    AddMonoidHom.coe_toMultiplicative, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    toAdd_ofAdd, ← AddMonoidHom.comp_apply, hprod]

variable (B) in
/-- **Compatibility of naive level-degeneracy morphisms with `[Γ(-)]_naive ⟶ [Γ₁(-)]_naive`.** -/
@[reassoc (attr := simp)]
theorem gammaNaiveDegeneracy_comp_gammaNaiveToGammaOneNaive (h : M ∣ N) :
    gammaNaiveDegeneracy B h ≫ gammaNaiveToGammaOneNaive B M =
      gammaNaiveToGammaOneNaive B N ≫ gammaOneNaiveDegeneracy B h := by ext X α z; simp

variable (B) in
/-- **Equivariance of `gammaOneNaiveDegeneracy` under unit reduction `ZMod.unitsMap h`.** -/
@[reassoc (attr := simp)]
theorem gammaOneNaiveDiamondAction_hom_comp_gammaOneNaiveDegeneracy (h : M ∣ N) (u : (ZMod N)ˣ) :
    (gammaOneNaiveDiamondAction B N (.op u)).asIso.hom ≫ gammaOneNaiveDegeneracy B h =
      gammaOneNaiveDegeneracy B h ≫
        (gammaOneNaiveDiamondAction B M (.op (ZMod.unitsMap h u))).asIso.hom := by
  refine naiveLevel_hom_ext fun X α ↦ ?_
  change (naiveLevelEquiv X ((gammaOneNaiveDegeneracy B h).app (op X)
      (((gammaOneNaiveDiamondAction B N (.op u)).asIso.hom).app (op X) α))).1 =
    (naiveLevelEquiv X (((gammaOneNaiveDiamondAction B M (.op (ZMod.unitsMap h u))).asIso.hom).app
      (op X) ((gammaOneNaiveDegeneracy B h).app (op X) α))).1
  rw [naiveLevelEquiv_gammaOneNaiveDegeneracy_app,
    naiveLevelEquiv_gammaOneNaiveDiamondAction_hom_app,
    naiveLevelEquiv_gammaOneNaiveDiamondAction_hom_app,
    naiveLevelEquiv_gammaOneNaiveDegeneracy_app, MulOpposite.unop_op, MulOpposite.unop_op,
    MonoidHom.comp_assoc, MonoidHom.comp_assoc, ZMod.zmodUnitsMulAutEquiv_comp_scaleAddMonoidHom]

variable (B) in
/-- **Equivariance of `gammaNaiveDegeneracy` under matrix reduction `GL₂(ℤ/Nℤ) → GL₂(ℤ/Mℤ)`.** -/
@[reassoc (attr := simp)]
theorem gammaNaiveAction_hom_comp_gammaNaiveDegeneracy (h : M ∣ N) (g : GL (Fin 2) (ZMod N)) :
    (gammaNaiveAction B N (.op g)).asIso.hom ≫ gammaNaiveDegeneracy B h =
      gammaNaiveDegeneracy B h ≫
        (gammaNaiveAction B M
          (.op (Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod M)) g))).asIso.hom := by
  refine naiveLevel_hom_ext fun X α ↦ ?_
  change (naiveLevelEquiv X ((gammaNaiveDegeneracy B h).app (op X)
      (((gammaNaiveAction B N (.op g)).asIso.hom).app (op X) α))).1 =
    (naiveLevelEquiv X (((gammaNaiveAction B M
      (.op (Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod M)) g))).asIso.hom).app (op X)
        ((gammaNaiveDegeneracy B h).app (op X) α))).1
  rw [naiveLevelEquiv_gammaNaiveDegeneracy_app, naiveLevelEquiv_gammaNaiveAction_hom_app,
    naiveLevelEquiv_gammaNaiveAction_hom_app, naiveLevelEquiv_gammaNaiveDegeneracy_app,
    MulOpposite.unop_op, MulOpposite.unop_op, MonoidHom.comp_assoc, MonoidHom.comp_assoc,
    ZMod.zmodProdMulAutEquiv_comp_scaleAddMonoidHom_prodMap]

end NaiveDegeneracy

/-! ### Integral Drinfeld projection and level-degeneracy tower where `N` is invertible on `B` -/

section DrinfeldDegeneracy

variable (B : Scheme.{u})

/-- **The Drinfeld `[Γ(N)] ⟶ [Γ₁(N)]` first-point projection where `N` is invertible on `B`.** -/
noncomputable def gammaToGammaOne (N : ℕ) [NeZero N]
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) : gamma B N ⟶ gammaOne B N :=
  gammaToGammaNaive B N hN ≫ gammaNaiveToGammaOneNaive B N ≫ inv (gammaOneToGammaOneNaive B N hN)

/-- Definitional formula for `gammaToGammaOne` via naive-Drinfeld comparisons. -/
theorem gammaToGammaOne_def (N : ℕ) [NeZero N] (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gammaToGammaOne B N hN = gammaToGammaNaive B N hN ≫ gammaNaiveToGammaOneNaive B N ≫
      inv (gammaOneToGammaOneNaive B N hN) := by rfl

variable {L M N : ℕ} [NeZero M] [NeZero N]

/-- **Drinfeld `[Γ₁]` degeneracy morphism `[Γ₁(N)] ⟶ [Γ₁(M)]` where `N` is invertible on `B`.** -/
noncomputable def gammaOneDegeneracy (h : M ∣ N) (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gammaOne B N ⟶ gammaOne B M :=
  gammaOneToGammaOneNaive B N hN ≫ gammaOneNaiveDegeneracy B h ≫
    inv (gammaOneToGammaOneNaive B M (Scheme.natCast_residueField_ne_zero_of_dvd h hN))

/-- Definitional formula for `gammaOneDegeneracy` via naive-Drinfeld comparisons. -/
theorem gammaOneDegeneracy_def (h : M ∣ N) (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gammaOneDegeneracy B h hN = gammaOneToGammaOneNaive B N hN ≫ gammaOneNaiveDegeneracy B h ≫
      inv (gammaOneToGammaOneNaive B M (Scheme.natCast_residueField_ne_zero_of_dvd h hN)) := by rfl

/-- **The Drinfeld `[Γ]` degeneracy morphism `[Γ(N)] ⟶ [Γ(M)]` where `N` is invertible on `B`.** -/
noncomputable def gammaDegeneracy (h : M ∣ N) (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gamma B N ⟶ gamma B M :=
  gammaToGammaNaive B N hN ≫ gammaNaiveDegeneracy B h ≫ gammaNaiveToGamma B M

/-- Definitional formula for `gammaDegeneracy` via naive-Drinfeld comparisons. -/
theorem gammaDegeneracy_def (h : M ∣ N) (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gammaDegeneracy B h hN =
      gammaToGammaNaive B N hN ≫ gammaNaiveDegeneracy B h ≫ gammaNaiveToGamma B M := by rfl

variable {B}

/-- On `S`-points, `gammaToGammaOne` extracts the first basis point `(1, 0)`. -/
@[simp, grind =]
theorem gammaOneEquiv_gammaToGammaOne_app
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (X : EllObj B) (α : (gamma B N).obj (op X)) :
    (gammaOneEquiv X ((gammaToGammaOne B N hN).app (op X) α)).1 =
      (gammaEquiv X α).1 (.ofAdd (1, 0)) := by simp [gammaToGammaOne, NatIso.isIso_inv_app]

/-- On `S`-points, `gammaOneDegeneracy` sends a point `P` of exact order `N` to `P ^ (N / M)`. -/
@[simp, grind =]
theorem gammaOneEquiv_gammaOneDegeneracy_app (h : M ∣ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (X : EllObj B) (α : (gammaOne B N).obj (op X)) :
    (gammaOneEquiv X ((gammaOneDegeneracy B h hN).app (op X) α)).1 =
      (gammaOneEquiv X α).1 ^ (N / M) := by
  let hM := Scheme.natCast_residueField_ne_zero_of_dvd h hN
  change (gammaOneEquiv X ((inv (gammaOneToGammaOneNaive B M hM)).app (op X)
      ((gammaOneNaiveDegeneracy B h).app (op X) ((gammaOneToGammaOneNaive B N hN).app (op X) α)))).1
    = (gammaOneEquiv X α).1 ^ (N / M)
  rw [NatIso.isIso_inv_app, gammaOneEquiv_inv_gammaOneToGammaOneNaive_app,
    naiveLevelEquiv_gammaOneNaiveDegeneracy_app, MonoidHom.comp_apply,
    AddMonoidHom.coe_toMultiplicative, Function.comp_apply, Function.comp_apply, toAdd_ofAdd,
    ZMod.scaleAddMonoidHom_one, naiveLevelEquiv_gammaOneToGammaOneNaive_app_apply, ZMod.val_natCast]
  have hP := (gammaOneEquiv X α).2.pow_eq_one
  conv_rhs => rw [← Nat.div_add_mod (N / M) N, pow_add, pow_mul, hP, one_pow, _root_.one_mul]

/-- Evaluation of `gammaDegeneracy` on Drinfeld basis homomorphisms `(ℤ/Nℤ)² → E(S)`. -/
@[simp, grind =]
theorem gammaEquiv_gammaDegeneracy_app (h : M ∣ N) (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (X : EllObj B) (α : (gamma B N).obj (op X)) :
    (gammaEquiv X ((gammaDegeneracy B h hN).app (op X) α)).1 =
      (gammaEquiv X α).1.comp (AddMonoidHom.toMultiplicative
        ((ZMod.scaleAddMonoidHom h).prodMap (ZMod.scaleAddMonoidHom h))) := by
  simp [gammaDegeneracy]

/-- Compatibility of `gammaOneDegeneracy` with `[Γ₁(-)] ⟶ [Γ₁(-)]_naive`. -/
@[reassoc (attr := simp)]
theorem gammaOneDegeneracy_comp_gammaOneToGammaOneNaive (h : M ∣ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gammaOneDegeneracy B h hN ≫
        gammaOneToGammaOneNaive B M (Scheme.natCast_residueField_ne_zero_of_dvd h hN) =
      gammaOneToGammaOneNaive B N hN ≫ gammaOneNaiveDegeneracy B h := by simp [gammaOneDegeneracy]

/-- Compatibility of `gammaDegeneracy` with `[Γ(-)] ⟶ [Γ(-)]_naive`. -/
@[reassoc (attr := simp)]
theorem gammaDegeneracy_comp_gammaToGammaNaive (h : M ∣ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gammaDegeneracy B h hN ≫
        gammaToGammaNaive B M (Scheme.natCast_residueField_ne_zero_of_dvd h hN) =
      gammaToGammaNaive B N hN ≫ gammaNaiveDegeneracy B h := by simp [gammaDegeneracy]

/-- Compatibility of `gammaToGammaOne` with the naive comparison morphisms. -/
@[reassoc (attr := simp)]
theorem gammaToGammaOne_comp_gammaOneToGammaOneNaive
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gammaToGammaOne B N hN ≫ gammaOneToGammaOneNaive B N hN =
      gammaToGammaNaive B N hN ≫ gammaNaiveToGammaOneNaive B N := by simp [gammaToGammaOne]

/-- Compatibility of `gammaToGammaOne` with upper-triangular matrices in `GL₂(ℤ/Nℤ)`. -/
@[reassoc]
theorem gammaAction_hom_comp_gammaToGammaOne_of_upperTriangular
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) {g : GL (Fin 2) (ZMod N)} {u : (ZMod N)ˣ}
    (hu : (u : ZMod N) = g 0 0) (h₁₀ : g 1 0 = 0) :
    (gammaAction B N (.op g)).asIso.hom ≫ gammaToGammaOne B N hN =
      gammaToGammaOne B N hN ≫ (gammaOneDiamondAction B N (.op u)).asIso.hom := by
  rw [← cancel_mono (gammaOneToGammaOneNaive B N hN)]
  simp only [Category.assoc, gammaToGammaOne_comp_gammaOneToGammaOneNaive,
    gammaAction_hom_comp_gammaToGammaNaive_assoc,
    gammaNaiveAction_hom_comp_gammaNaiveToGammaOneNaive_of_upperTriangular hu h₁₀,
    gammaOneDiamondAction_hom_comp_gammaOneToGammaOneNaive,
    gammaToGammaOne_comp_gammaOneToGammaOneNaive_assoc]

/-- At equal levels `N ∣ N`, `gammaOneDegeneracy` is the identity morphism. -/
@[simp]
theorem gammaOneDegeneracy_self (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (h : N ∣ N := dvd_rfl) : gammaOneDegeneracy B h hN = 𝟙 (gammaOne B N) := by
  rw [← cancel_mono (gammaOneToGammaOneNaive B N (Scheme.natCast_residueField_ne_zero_of_dvd h hN)),
    gammaOneDegeneracy_comp_gammaOneToGammaOneNaive, gammaOneNaiveDegeneracy_self, Category.comp_id,
    Category.id_comp]

/-- **Functoriality of Drinfeld `[Γ₁]` degeneracy morphisms across `L ∣ M ∣ N` where `N` is
invertible on `B`.** -/
@[reassoc (attr := simp)]
theorem gammaOneDegeneracy_comp [NeZero L] (hLM : L ∣ M) (hMN : M ∣ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gammaOneDegeneracy B hMN hN ≫
        gammaOneDegeneracy B hLM (Scheme.natCast_residueField_ne_zero_of_dvd hMN hN) =
      gammaOneDegeneracy B (hLM.trans hMN) hN := by
  rw [← cancel_mono (gammaOneToGammaOneNaive B L
    (Scheme.natCast_residueField_ne_zero_of_dvd (hLM.trans hMN) hN))]
  simp only [Category.assoc, gammaOneDegeneracy_comp_gammaOneToGammaOneNaive,
    gammaOneDegeneracy_comp_gammaOneToGammaOneNaive_assoc, gammaOneNaiveDegeneracy_comp]

/-- At equal levels `N ∣ N`, `gammaDegeneracy` is the identity morphism. -/
@[simp]
theorem gammaDegeneracy_self (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    (h : N ∣ N := dvd_rfl) : gammaDegeneracy B h hN = 𝟙 (gamma B N) := by ext X α z; simp

/-- **Functoriality of Drinfeld `[Γ]` degeneracy morphisms across `L ∣ M ∣ N` where `N` is
invertible on `B`.** -/
@[reassoc (attr := simp)]
theorem gammaDegeneracy_comp [NeZero L] (hLM : L ∣ M) (hMN : M ∣ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gammaDegeneracy B hMN hN ≫
        gammaDegeneracy B hLM (Scheme.natCast_residueField_ne_zero_of_dvd hMN hN) =
      gammaDegeneracy B (hLM.trans hMN) hN := by
  rw [← cancel_mono (gammaToGammaNaive B L
    (Scheme.natCast_residueField_ne_zero_of_dvd (hLM.trans hMN) hN))]
  simp only [Category.assoc, gammaDegeneracy_comp_gammaToGammaNaive,
    gammaDegeneracy_comp_gammaToGammaNaive_assoc, gammaNaiveDegeneracy_comp]

/-- **Compatibility of Drinfeld degeneracy morphisms with `[Γ(-)] ⟶ [Γ₁(-)]`.** -/
@[reassoc (attr := simp)]
theorem gammaDegeneracy_comp_gammaToGammaOne (h : M ∣ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    gammaDegeneracy B h hN ≫
        gammaToGammaOne B M (Scheme.natCast_residueField_ne_zero_of_dvd h hN) =
      gammaToGammaOne B N hN ≫ gammaOneDegeneracy B h hN := by
  rw [← cancel_mono (gammaOneToGammaOneNaive B M (Scheme.natCast_residueField_ne_zero_of_dvd h hN))]
  simp only [Category.assoc, gammaToGammaOne_comp_gammaOneToGammaOneNaive,
    gammaDegeneracy_comp_gammaToGammaNaive_assoc,
    gammaNaiveDegeneracy_comp_gammaNaiveToGammaOneNaive,
    gammaOneDegeneracy_comp_gammaOneToGammaOneNaive,
    gammaToGammaOne_comp_gammaOneToGammaOneNaive_assoc]

/-- **Equivariance of `gammaOneDegeneracy` under unit reduction `ZMod.unitsMap h`.** -/
@[reassoc (attr := simp)]
theorem gammaOneDiamondAction_hom_comp_gammaOneDegeneracy (h : M ∣ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (u : (ZMod N)ˣ) :
    (gammaOneDiamondAction B N (.op u)).asIso.hom ≫ gammaOneDegeneracy B h hN =
      gammaOneDegeneracy B h hN ≫
        (gammaOneDiamondAction B M (.op (ZMod.unitsMap h u))).asIso.hom := by
  rw [← cancel_mono (gammaOneToGammaOneNaive B M (Scheme.natCast_residueField_ne_zero_of_dvd h hN))]
  simp only [Category.assoc, gammaOneDegeneracy_comp_gammaOneToGammaOneNaive,
    gammaOneDiamondAction_hom_comp_gammaOneToGammaOneNaive_assoc,
    gammaOneNaiveDiamondAction_hom_comp_gammaOneNaiveDegeneracy,
    gammaOneDiamondAction_hom_comp_gammaOneToGammaOneNaive,
    gammaOneDegeneracy_comp_gammaOneToGammaOneNaive_assoc]

/-- **Equivariance of `gammaDegeneracy` under matrix reduction `GL₂(ℤ/Nℤ) → GL₂(ℤ/Mℤ)`.** -/
@[reassoc (attr := simp)]
theorem gammaAction_hom_comp_gammaDegeneracy (h : M ∣ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (g : GL (Fin 2) (ZMod N)) :
    (gammaAction B N (.op g)).asIso.hom ≫ gammaDegeneracy B h hN =
      gammaDegeneracy B h hN ≫
        (gammaAction B M
          (.op (Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod M)) g))).asIso.hom := by
  rw [← cancel_mono (gammaToGammaNaive B M (Scheme.natCast_residueField_ne_zero_of_dvd h hN))]
  simp only [Category.assoc, gammaDegeneracy_comp_gammaToGammaNaive,
    gammaAction_hom_comp_gammaToGammaNaive_assoc,
    gammaNaiveAction_hom_comp_gammaNaiveDegeneracy,
    gammaAction_hom_comp_gammaToGammaNaive,
    gammaDegeneracy_comp_gammaToGammaNaive_assoc]

end DrinfeldDegeneracy

end ModuliProblem

/-! ### Fine-moduli Yoneda degeneracy arrows and diamond automorphisms on `Y₁(N)` (`N ≥ 4`) -/

namespace EllObj

open TauCeti.AlgebraicGeometry.EllObj

section YOneTower

variable (B : Scheme.{u}) {L M N : ℕ}

/-- **The fine-moduli level-degeneracy arrow `Y₁(N)_B ⟶ Y₁(M)_B` in `Ell/B`** (`4 ≤ M`, `M ∣ N`),
pulling `yOnePoint` back to `(N / M) • yOnePoint` (`pointsPullback_yOneDegeneracy`). -/
noncomputable def yOneDegeneracy [NeZero M] [NeZero N] (h4 : 4 ≤ M) (h : M ∣ N) :
    yOne B N ⟶ yOne B M :=
  have h4N : 4 ≤ N := le_trans h4 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h)
  (ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv.symm
    ((ModuliProblem.gammaOneNaiveDegeneracy B h).app (op (yOne B N))
      ((ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4N).homEquiv (𝟙 (yOne B N))))

/-- Action of postcomposition with `yOneDegeneracy` under the Yoneda equivalence for `Y₁`. -/
@[simp]
theorem gammaOneNaiveRepresentableBy_homEquiv_comp_yOneDegeneracy [NeZero M] [NeZero N]
    (h4 : 4 ≤ M) (h : M ∣ N) {X : EllObj B} (k : X ⟶ yOne B N) :
    (ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv (k ≫ yOneDegeneracy B h4 h) =
      (ModuliProblem.gammaOneNaiveDegeneracy B h).app (op X)
        ((ModuliProblem.gammaOneNaiveRepresentableBy (B := B)
          (le_trans h4 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h))).homEquiv k) := by
  have h4N : 4 ≤ N := le_trans h4 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h)
  rw [(ModuliProblem.gammaOneNaiveRepresentableBy h4).homEquiv_comp, yOneDegeneracy,
    Equiv.apply_symm_apply]
  have hnat := congrArg (fun f ↦ f ((ModuliProblem.gammaOneNaiveRepresentableBy h4N).homEquiv
    (𝟙 (yOne B N)))) ((ModuliProblem.gammaOneNaiveDegeneracy B h).naturality k.op)
  simpa only [TypeCat.Fun.toFun_apply, comp_apply,
    ← (ModuliProblem.gammaOneNaiveRepresentableBy h4N).homEquiv_comp, Category.comp_id]
    using hnat.symm

/-- Image of `yOneDegeneracy` under the Yoneda equivalence for `Y₁(M)_B`. -/
@[simp]
theorem gammaOneNaiveRepresentableBy_homEquiv_yOneDegeneracy [NeZero M] [NeZero N]
    (h4 : 4 ≤ M) (h : M ∣ N) :
    (ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv (yOneDegeneracy B h4 h) =
      (ModuliProblem.gammaOneNaiveDegeneracy B h).app (op (yOne B N))
        ((ModuliProblem.gammaOneNaiveRepresentableBy (B := B)
          (le_trans h4 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h))).homEquiv
          (𝟙 (yOne B N))) := Equiv.apply_symm_apply _ _

private theorem pointsPullback_yOnePoint_eq [NeZero N] (h4 : 4 ≤ N) {X : EllObj B}
    (k : X ⟶ yOne B N) :
    EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (yOnePoint (B := B) (N := N)) =
      (ModuliProblem.naiveLevelEquiv X
        ((ModuliProblem.gammaOneNaiveRepresentableBy h4).homEquiv k)).1 (.ofAdd 1) := by
  have hcomp := (ModuliProblem.gammaOneNaiveRepresentableBy h4).homEquiv_comp k (𝟙 _)
  rw [Category.comp_id] at hcomp
  have hmap := DFunLike.congr_fun
    (ModuliProblem.naiveLevelEquiv_map k
      ((ModuliProblem.gammaOneNaiveRepresentableBy h4).homEquiv (𝟙 _))) (.ofAdd 1)
  rw [hcomp, hmap, MonoidHom.comp_apply,
    ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id h4]

/-- **Universal-point pullback formula for `yOneDegeneracy`.** -/
@[simp, grind =]
theorem pointsPullback_yOneDegeneracy [NeZero M] [NeZero N] (h4 : 4 ≤ M) (h : M ∣ N) :
    EllipticCurveGeom.pointsPullback (yOneDegeneracy B h4 h).isPullback
        (yOneDegeneracy B h4 h).zero_total (yOnePoint (B := B) (N := M)) =
      (yOnePoint (B := B) (N := N)) ^ (N / M) := by
  have h4N : 4 ≤ N := le_trans h4 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h)
  rw [pointsPullback_yOnePoint_eq B h4 (yOneDegeneracy B h4 h),
    gammaOneNaiveRepresentableBy_homEquiv_yOneDegeneracy,
    ModuliProblem.naiveLevelEquiv_gammaOneNaiveDegeneracy_app, MonoidHom.comp_apply]
  have hd : AddMonoidHom.toMultiplicative (ZMod.scaleAddMonoidHom h) (.ofAdd 1) =
      (.ofAdd 1 : Multiplicative (ZMod N)) ^ (N / M) :=
    Multiplicative.toAdd.injective (by
      rw [AddMonoidHom.coe_toMultiplicative, Function.comp_apply, Function.comp_apply, toAdd_ofAdd,
        toAdd_ofAdd, ZMod.scaleAddMonoidHom_one, toAdd_pow]
      exact (nsmul_one (N / M)).symm)
  rw [hd, map_pow, ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id h4N]

/-- At equal levels `N ∣ N`, `yOneDegeneracy` is the identity morphism on `Y₁(N)_B`. -/
@[simp]
theorem yOneDegeneracy_self [NeZero N] (h4 : 4 ≤ N) (h : N ∣ N := dvd_rfl) :
    yOneDegeneracy B h4 h = 𝟙 (yOne B N) :=
  (ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv.injective (by simp)

/-- **Functoriality of fine-moduli degeneracy arrows `Y₁(N)_B ⟶ Y₁(M)_B ⟶ Y₁(L)_B`.** -/
@[reassoc (attr := simp)]
theorem yOneDegeneracy_comp [NeZero L] [NeZero M] [NeZero N] (h4 : 4 ≤ L)
    (hLM : L ∣ M) (hMN : M ∣ N) :
    yOneDegeneracy B (le_trans h4 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hLM)) hMN ≫
        yOneDegeneracy B h4 hLM = yOneDegeneracy B h4 (hLM.trans hMN) := by
  apply (ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv.injective
  rw [gammaOneNaiveRepresentableBy_homEquiv_comp_yOneDegeneracy,
    gammaOneNaiveRepresentableBy_homEquiv_yOneDegeneracy,
    gammaOneNaiveRepresentableBy_homEquiv_yOneDegeneracy]
  exact congrArg (fun f : ModuliProblem.gammaOneNaive B N ⟶ ModuliProblem.gammaOneNaive B L ↦
    f.app (op (yOne B N)) _) (ModuliProblem.gammaOneNaiveDegeneracy_comp B hLM hMN)

private noncomputable def yOneDiamondEnd [NeZero N] (h4 : 4 ≤ N) (u : (ZMod N)ˣ) :
    yOne B N ⟶ yOne B N :=
  (ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv.symm
    (((ModuliProblem.gammaOneNaiveDiamondAction B N (.op u)).asIso.hom).app (op (yOne B N))
      ((ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv (𝟙 (yOne B N))))

private theorem homEquiv_comp_yOneDiamondEnd [NeZero N] (h4 : 4 ≤ N) (u : (ZMod N)ˣ)
    {X : EllObj B} (k : X ⟶ yOne B N) :
    (ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv (k ≫ yOneDiamondEnd B h4 u) =
      ((ModuliProblem.gammaOneNaiveDiamondAction B N (.op u)).asIso.hom).app (op X)
        ((ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv k) := by
  rw [(ModuliProblem.gammaOneNaiveRepresentableBy h4).homEquiv_comp, yOneDiamondEnd,
    Equiv.apply_symm_apply]
  have hnat := congrArg
    (fun f ↦ f ((ModuliProblem.gammaOneNaiveRepresentableBy h4).homEquiv (𝟙 (yOne B N))))
    (((ModuliProblem.gammaOneNaiveDiamondAction B N (.op u)).asIso.hom).naturality k.op)
  simpa only [TypeCat.Fun.toFun_apply, comp_apply,
    ← (ModuliProblem.gammaOneNaiveRepresentableBy h4).homEquiv_comp, Category.comp_id]
    using hnat.symm

private theorem yOneDiamondEnd_comp [NeZero N] (h4 : 4 ≤ N) (u v : (ZMod N)ˣ) :
    yOneDiamondEnd B h4 u ≫ yOneDiamondEnd B h4 v = yOneDiamondEnd B h4 (u * v) := by
  apply (ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv.injective
  rw [homEquiv_comp_yOneDiamondEnd, yOneDiamondEnd, Equiv.apply_symm_apply, yOneDiamondEnd,
    Equiv.apply_symm_apply]
  have hmul : (ModuliProblem.gammaOneNaiveDiamondAction B N (.op u)).asIso.hom ≫
      (ModuliProblem.gammaOneNaiveDiamondAction B N (.op v)).asIso.hom =
      (ModuliProblem.gammaOneNaiveDiamondAction B N (.op (u * v))).asIso.hom := by
    have := congrArg (fun a : Aut _ ↦ a.asIso.hom)
      ((ModuliProblem.gammaOneNaiveDiamondAction B N).map_mul (.op v) (.op u))
    rw [← MulOpposite.op_mul, Aut.mul_asIso, Iso.trans_hom] at this
    exact this.symm
  exact congrArg (fun f : ModuliProblem.gammaOneNaive B N ⟶ _ ↦
    f.app (op (yOne B N)) ((ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv (𝟙 _)))
    hmul

private theorem yOneDiamondEnd_one [NeZero N] (h4 : 4 ≤ N) :
    yOneDiamondEnd B h4 1 = 𝟙 (yOne B N) := by
  apply (ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv.injective
  rw [yOneDiamondEnd, Equiv.apply_symm_apply]
  have h1 : (ModuliProblem.gammaOneNaiveDiamondAction B N 1).asIso.hom = 𝟙 _ := by
    rw [map_one, Aut.one_asIso, Iso.refl_hom]
  exact congrArg (fun f : ModuliProblem.gammaOneNaive B N ⟶ _ ↦
    f.app (op (yOne B N)) ((ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv (𝟙 _)))
    h1

/-- **The right diamond action of `(ℤ/Nℤ)ˣ` by automorphisms of `Y₁(N)_B` in `Ell/B` (`4 ≤ N`).** -/
noncomputable def yOneDiamondAction [NeZero N] (h4 : 4 ≤ N) : (ZMod N)ˣᵐᵒᵖ →* Aut (yOne B N) where
  toFun u := Aut.of
    { hom := yOneDiamondEnd B h4 u.unop
      inv := yOneDiamondEnd B h4 u.unop⁻¹
      hom_inv_id := by rw [yOneDiamondEnd_comp, mul_inv_cancel, yOneDiamondEnd_one]
      inv_hom_id := by rw [yOneDiamondEnd_comp, inv_mul_cancel, yOneDiamondEnd_one] }
  map_one' := Aut.ext (by rw [Aut.one_asIso]; exact Iso.ext (yOneDiamondEnd_one B h4))
  map_mul' u v := Aut.ext (by
    rw [Aut.mul_asIso]; exact Iso.ext (yOneDiamondEnd_comp B h4 v.unop u.unop).symm)

/-- Action of postcomposition with `yOneDiamondAction` under the Yoneda equivalence for `Y₁`. -/
@[simp]
theorem gammaOneNaiveRepresentableBy_homEquiv_comp_yOneDiamondAction_hom [NeZero N] (h4 : 4 ≤ N)
    (u : (ZMod N)ˣᵐᵒᵖ) {X : EllObj B} (k : X ⟶ yOne B N) :
    (ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv
        (k ≫ (yOneDiamondAction B h4 u).asIso.hom) =
      ((ModuliProblem.gammaOneNaiveDiamondAction B N u).asIso.hom).app (op X)
        ((ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv k) :=
  homEquiv_comp_yOneDiamondEnd B h4 u.unop k

/-- **Universal-point pullback formula for `yOneDiamondAction`.** -/
@[simp, grind =]
theorem pointsPullback_yOneDiamondAction_hom [NeZero N] (h4 : 4 ≤ N) (u : (ZMod N)ˣᵐᵒᵖ) :
    EllipticCurveGeom.pointsPullback ((yOneDiamondAction B h4 u).asIso.hom).isPullback
        ((yOneDiamondAction B h4 u).asIso.hom).zero_total (yOnePoint (B := B) (N := N)) =
      (yOnePoint (B := B) (N := N)) ^ u.unop.val.val := by
  rw [pointsPullback_yOnePoint_eq B h4 ((yOneDiamondAction B h4 u).asIso.hom)]
  have hid : (yOneDiamondAction B h4 u).asIso.hom =
      𝟙 (yOne B N) ≫ (yOneDiamondAction B h4 u).asIso.hom := (Category.id_comp _).symm
  conv_lhs => rw [hid, gammaOneNaiveRepresentableBy_homEquiv_comp_yOneDiamondAction_hom]
  rw [ModuliProblem.naiveLevelEquiv_gammaOneNaiveDiamondAction_hom_app,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, TauCeti.zmodUnitsMulAutEquiv_apply,
    _root_.mul_one]
  have hu : (.ofAdd (u.unop : ZMod N) : Multiplicative (ZMod N)) =
      (.ofAdd 1 : Multiplicative (ZMod N)) ^ u.unop.val.val :=
    Multiplicative.toAdd.injective (by simp)
  rw [hu, map_pow, ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id h4]

/-- **Diamond equivariance of the fine-moduli degeneracy arrow `Y₁(N)_B ⟶ Y₁(M)_B`.** -/
@[reassoc (attr := simp)]
theorem yOneDiamondAction_hom_comp_yOneDegeneracy [NeZero M] [NeZero N]
    (h4 : 4 ≤ M) (h : M ∣ N) (u : (ZMod N)ˣ) :
    yOneDegeneracy B h4 h ≫ (yOneDiamondAction B h4 (.op (ZMod.unitsMap h u))).asIso.hom =
      (yOneDiamondAction B
          (le_trans h4 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h)) (.op u)).asIso.hom ≫
        yOneDegeneracy B h4 h := by
  have h4N : 4 ≤ N := le_trans h4 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h)
  apply (ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4).homEquiv.injective
  rw [gammaOneNaiveRepresentableBy_homEquiv_comp_yOneDiamondAction_hom,
    gammaOneNaiveRepresentableBy_homEquiv_comp_yOneDegeneracy,
    ← Category.id_comp ((yOneDiamondAction B h4N (.op u)).asIso.hom),
    gammaOneNaiveRepresentableBy_homEquiv_comp_yOneDiamondAction_hom,
    gammaOneNaiveRepresentableBy_homEquiv_yOneDegeneracy]
  exact (congrArg (fun f : ModuliProblem.gammaOneNaive B N ⟶ ModuliProblem.gammaOneNaive B M ↦
    f.app (op (yOne B N)) _)
    (ModuliProblem.gammaOneNaiveDiamondAction_hom_comp_gammaOneNaiveDegeneracy B h u)).symm

end YOneTower

end EllObj

/-! ### Non-vacuity and non-tautology witnesses over `Spec (AlgebraicClosure ℚ)` -/

section Witnesses

private theorem isElliptic_curve37a1_algClosureRat :
    (TauCeti.WorkedExamples.curve37a1.baseChange (AlgebraicClosure ℚ)).IsElliptic :=
  TauCeti.WorkedExamples.isElliptic_baseChange_curve37a1_of_isUnit
    (IsUnit.mk0 (37 : AlgebraicClosure ℚ) (by norm_num))

/-- Cremona's elliptic curve `37a1` over `Spec (AlgebraicClosure ℚ)` in `EllObj`. -/
noncomputable def curve37a1AlgClosureObj : EllObj (Spec (.of (AlgebraicClosure ℚ))) where
  base := Spec (.of (AlgebraicClosure ℚ))
  structureMap := 𝟙 _
  curve :=
    have := isElliptic_curve37a1_algClosureRat
    (TauCeti.WorkedExamples.curve37a1.baseChange (AlgebraicClosure ℚ)).toEllipticCurveGeom

/-- The base `Spec (AlgebraicClosure ℚ)` of `curve37a1AlgClosureObj` is nonempty. -/
scoped instance instNonemptyCurve37a1AlgClosureObjBase : Nonempty curve37a1AlgClosureObj.base :=
  inferInstanceAs (Nonempty (Spec (.of (AlgebraicClosure ℚ))))

/-- Non-vacuity and non-tautology witness at level `N = 5` on `37a1` over `AlgebraicClosure ℚ`:
`-1 ∈ (ZMod 5)ˣ` is a non-identity unit whose diamond operator moves a Drinfeld `[Γ₁(5)]`-structure
while preserving its generated `[Γ₀(5)]` cyclic subgroup. -/
theorem exists_nontrivial_gammaOneDiamondAction_five :
    ∃ (X : EllObj (Spec (.of (AlgebraicClosure ℚ)))) (α : (ModuliProblem.gammaOne _ 5).obj (op X))
      (u : (ZMod 5)ˣ), u ≠ 1 ∧
      (ModuliProblem.gammaOneDiamondAction _ 5 (.op u)).asIso.hom.app (op X) α ≠ α ∧
      (ModuliProblem.gammaOneToGammaZero _ 5).app (op X)
          ((ModuliProblem.gammaOneDiamondAction _ 5 (.op u)).asIso.hom.app (op X) α) =
        (ModuliProblem.gammaOneToGammaZero _ 5).app (op X) α := by
  have h5 : (5 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  have hres := Spec.natCast_residueField_ne_zero (K := AlgebraicClosure ℚ) h5
  obtain ⟨P, hP⟩ := curve37a1AlgClosureObj.curve.exists_isOfNaiveExactOrder h5
  let α := (ModuliProblem.gammaOneEquiv curve37a1AlgClosureObj).symm ⟨P, hP.isOfExactOrder hres⟩
  have hu : (-1 : (ZMod 5)ˣ) ≠ 1 := by decide
  refine ⟨curve37a1AlgClosureObj, α, -1, hu, fun hfix ↦ hu (congrArg MulOpposite.unop
    (ModuliProblem.eq_one_of_gammaOneDiamondAction_hom_app_eq_self hres hfix)), ?_⟩
  exact congrArg (fun f : ModuliProblem.gammaOne _ 5 ⟶ ModuliProblem.gammaZero _ 5 ↦
    f.app (op curve37a1AlgClosureObj) α)
    (ModuliProblem.gammaOneDiamondAction_hom_comp_gammaOneToGammaZero _ 5 (.op (-1)))

/-- `[Nontrivial]` witness for the fine moduli scheme `Y₁(5)` over `Spec (AlgebraicClosure ℚ)`:
the diamond automorphism of `-1 ∈ (ZMod 5)ˣ` on `Y₁(5)` is non-identity and commutes with the
level-degeneracy morphism `Y₁(10) ⟶ Y₁(5)`. -/
theorem nontrivial_yOneDiamondAction_and_degeneracy :
    (EllObj.yOneDiamondAction (Spec (.of (AlgebraicClosure ℚ))) (N := 5) (by decide)
        (.op (-1))).asIso.hom ≠ 𝟙 _ ∧
      (EllObj.yOneDiamondAction (Spec (.of (AlgebraicClosure ℚ))) (N := 10) (by decide)
          (.op (-1))).asIso.hom ≫
        EllObj.yOneDegeneracy (Spec (.of (AlgebraicClosure ℚ))) (M := 5) (N := 10)
          (by decide) (by decide) =
      EllObj.yOneDegeneracy (Spec (.of (AlgebraicClosure ℚ))) (M := 5) (N := 10)
          (by decide) (by decide) ≫
        (EllObj.yOneDiamondAction (Spec (.of (AlgebraicClosure ℚ))) (N := 5) (by decide)
          (.op (-1))).asIso.hom := by
  refine ⟨fun hid ↦ ?_, ?_⟩
  · have h5 : (5 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
    have hres := Spec.natCast_residueField_ne_zero (K := AlgebraicClosure ℚ) h5
    obtain ⟨P, hP⟩ := curve37a1AlgClosureObj.curve.exists_isOfNaiveExactOrder h5
    let α := (ModuliProblem.gammaOneEquiv curve37a1AlgClosureObj).symm ⟨P, hP.isOfExactOrder hres⟩
    let α0 := (ModuliProblem.gammaOneToGammaOneNaive _ 5 hres).app (op curve37a1AlgClosureObj) α
    let k := (ModuliProblem.gammaOneNaiveRepresentableBy (N := 5) (by decide)).homEquiv.symm α0
    have hk := EllObj.gammaOneNaiveRepresentableBy_homEquiv_comp_yOneDiamondAction_hom
      (Spec (.of (AlgebraicClosure ℚ))) (N := 5) (by decide) (.op (-1)) k
    rw [hid, Category.comp_id, Equiv.apply_symm_apply] at hk
    have hneg : (-1 : (ZMod 5)ˣ) ≠ 1 := by decide
    exact hneg (congrArg MulOpposite.unop
      (ModuliProblem.eq_one_of_gammaOneNaiveDiamondAction_hom_app_eq_self hk.symm))
  · have hmap : ZMod.unitsMap (by decide : 5 ∣ 10) (-1 : (ZMod 10)ˣ) = (-1 : (ZMod 5)ˣ) := by
      simp [ZMod.unitsMap_def]
    simpa [hmap] using (EllObj.yOneDiamondAction_hom_comp_yOneDegeneracy
      (Spec (.of (AlgebraicClosure ℚ))) (M := 5) (N := 10) (by decide) (by decide) (-1)).symm

end Witnesses

end AlgebraicGeometry

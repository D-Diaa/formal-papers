module

public import PaperLib.Algebra.Lie.RotaBaxter.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Lie.Cochain

/-!
# Weight-Zero Rota–Baxter Lie Cohomology

This module develops the Jiang–Sheng cochain complex and cohomology theory for weight-zero
Rota–Baxter Lie algebras `(L, T)` with coefficients in weight-zero Rota–Baxter Lie
representations `(M, S)` over a commutative ring `R`, building on `TauCeti.LieModule.Cohomology`:

1. **Sub-adjacent cochains and differential**: `RotaBaxter.subAdjacentCochainEquiv`,
   `RotaBaxter.subAdjacentDiff`, `RotaBaxter.subAdjacentDiffOne`.
2. **Connecting map and cochain map identity**: `RotaBaxter.connectingMap` (`Υ_n`),
   `RotaBaxter.curryLeft_connectingMap`, `RotaBaxter.lie_subAdjacent_connectingMap`,
   `RotaBaxter.subAdjacentDiff_comp_postOp`, `RotaBaxter.subAdjacentDiff_connectingMap`,
   `RotaBaxter.connectingCochainComplexMap`.
3. **Jiang–Sheng cochain complex and cohomology**: `RotaBaxter.rbCochain`, `RotaBaxter.rbDiff`,
   `RotaBaxter.rbCochainComplex`, `RotaBaxter.rbCohomology`.
4. **Derivations, conjugation, and discrete second cohomology**: `RotaBaxter.rbDerivation`,
   `RotaBaxter.rbDerivationEquivCohomologyOne`, `RotaBaxter.rbDerivationCongrEquiv`,
   `RotaBaxter.CompatibleRepPair`, `RotaBaxter.connectingTwo`, `RotaBaxter.rbTwoCocycle`,
   `RotaBaxter.rbOneToTwoCochain`, `RotaBaxter.rbTwoCoboundary`,
   `RotaBaxter.rbDiscSecondCohomology`, `RotaBaxter.rbDiscSecondCohomologyEquiv`.
5. **Nontriviality examples on `M₂(R)`**: `RotaBaxter.matrixAdUpperDerivation` and
   `RotaBaxter.matrixTraceTwoCocycle`, proving nontriviality of `rbCohomology` in degrees
   `1` and `2` over any nontrivial commutative ring `R`.

## Main declarations

- `RotaBaxter.subAdjacentCochainEquiv`, `RotaBaxter.subAdjacentDiff`,
  `RotaBaxter.subAdjacentDiffOne`, `RotaBaxter.twoCochainEquiv_subAdjacentDiff_one`.
- `RotaBaxter.connectingMap`, `RotaBaxter.curryLeft_connectingMap`,
  `RotaBaxter.lie_subAdjacent_connectingMap`, `RotaBaxter.subAdjacentDiff_comp_postOp`,
  `RotaBaxter.subAdjacentDiff_connectingMap`, `RotaBaxter.connectingCochainComplexMap`.
- `RotaBaxter.rbCochain`, `RotaBaxter.rbDiff`, `RotaBaxter.rbDiff_rbDiff`,
  `RotaBaxter.rbCochainComplex`, `RotaBaxter.rbCohomology`.
- `RotaBaxter.rbDerivation`, `RotaBaxter.rbDerivationEquivKerDiffOne`,
  `RotaBaxter.rbDerivationEquivCohomologyOne`, `RotaBaxter.rbDerivationCongrEquiv`,
  `RotaBaxter.CompatibleRepPair`, `RotaBaxter.connectingTwo`, `RotaBaxter.rbTwoCocycle`,
  `RotaBaxter.rbOneToTwoCochain`, `RotaBaxter.rbTwoCoboundary`,
  `RotaBaxter.rbDiscSecondCohomology`, `RotaBaxter.rbDiscSecondCohomologyMk`,
  `RotaBaxter.rbDiscSecondCohomologyEquiv`.
- `RotaBaxter.matrixAdUpperDerivation`, `RotaBaxter.matrixAdUpperDerivation_ne_zero`,
  `RotaBaxter.nontrivial_rbCohomology_one_matrix`, `RotaBaxter.matrixTraceTwoCocycle`,
  `RotaBaxter.matrixTraceTwoCocycle_not_mem_rbTwoCoboundary`,
  `RotaBaxter.nontrivial_rbDiscSecondCohomology_matrix`,
  `RotaBaxter.nontrivial_rbCohomology_two_matrix`.
-/

@[expose] public section

open CategoryTheory

namespace RotaBaxter

/-! ### Sub-Adjacent Cochains and Differential -/

section SubAdjacentDiff

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]

/-- Canonical `R`-linear equivalence between `n`-cochains on `(L, M)` and `(L_*, M_*)`. -/
def subAdjacentCochainEquiv (T : L →ₗ[R] L) (S : M →ₗ[R] M) [IsLieRotaBaxterOp (0 : R) T]
    (n : ℕ) : (L [⋀^Fin n]→ₗ[R] M) ≃ₗ[R]
      (SubAdjacentLie (LieRotaBaxterPostLie (0 : R) T) [⋀^Fin n]→ₗ[R]
        SubAdjacentModule M (0 : R) T S) :=
  (AlternatingMap.domLCongr R M (Fin n) R
      (LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T)).trans
    (LinearEquiv.alternatingMapCongrRight (SubAdjacentModule.linearEquiv (0 : R) T S))

/-- Pointwise evaluation of `subAdjacentCochainEquiv`. -/
@[simp] theorem subAdjacentCochainEquiv_apply (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] {n : ℕ} (ω : L [⋀^Fin n]→ₗ[R] M)
    (v : Fin n → SubAdjacentLie (LieRotaBaxterPostLie (0 : R) T)) :
    subAdjacentCochainEquiv T S n ω v = SubAdjacentModule.ofSubAdjacent (0 : R) T S
      (ω (fun i ↦ (LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T).symm (v i))) := rfl

/-- Pointwise evaluation of `(subAdjacentCochainEquiv T S n).symm`. -/
@[simp] theorem subAdjacentCochainEquiv_symm_apply (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] {n : ℕ}
    (η : SubAdjacentLie (LieRotaBaxterPostLie (0 : R) T) [⋀^Fin n]→ₗ[R]
      SubAdjacentModule M (0 : R) T S) (v : Fin n → L) :
    (subAdjacentCochainEquiv T S n).symm η v = (SubAdjacentModule.ofSubAdjacent (0 : R) T S).symm
      (η (fun i ↦ LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T (v i))) := rfl

private theorem curryLeft_subAdjacentCochainEquiv (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) (x : L) :
    (subAdjacentCochainEquiv T S (n + 1) ω).curryLeft
        (LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T x) =
      subAdjacentCochainEquiv T S n (ω.curryLeft x) := by
  ext v; simp only [AlternatingMap.curryLeft_apply_apply, subAdjacentCochainEquiv_apply]
  refine congrArg (SubAdjacentModule.ofSubAdjacent (0 : R) T S) (congrArg ω (funext fun i ↦ ?_))
  exact Fin.cases (by simp [Matrix.vecCons]) (fun j ↦ by simp [Matrix.vecCons]) i

variable [LieRingModule L M] [LieModule R L M]

/-- The sub-adjacent Chevalley–Eilenberg differential `∂^n` on `L [⋀^Fin n]→ₗ[R] M`. -/
def subAdjacentDiff (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] (n : ℕ) :
    (L [⋀^Fin n]→ₗ[R] M) →ₗ[R] (L [⋀^Fin (n + 1)]→ₗ[R] M) :=
  (subAdjacentCochainEquiv T S (n + 1)).symm.toLinearMap ∘ₗ TauCeti.LieModule.Cohomology.d R
    (SubAdjacentLie (LieRotaBaxterPostLie (0 : R) T)) (SubAdjacentModule M (0 : R) T S) n ∘ₗ
    (subAdjacentCochainEquiv T S n).toLinearMap

/-- Cartan's magic formula in degree `0` for `subAdjacentDiff`. -/
@[simp] theorem curryLeft_subAdjacentDiff_zero (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S]
    (ω : L [⋀^Fin 0]→ₗ[R] M) (x : L) :
    (subAdjacentDiff T S 0 ω).curryLeft x = (subAdjacentCochainEquiv T S 0).symm
      ⁅LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T x,
        subAdjacentCochainEquiv T S 0 ω⁆ := by
  ext v; simp only [AlternatingMap.curryLeft_apply_apply, subAdjacentDiff, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, subAdjacentCochainEquiv_symm_apply]
  have hcons : (fun i : Fin 1 ↦
        LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T (Matrix.vecCons x v i)) =
      Matrix.vecCons (LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T x)
        (fun i ↦ LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T (v i)) := by
    ext i; fin_cases i; rfl
  rw [hcons, ← AlternatingMap.curryLeft_apply_apply, TauCeti.LieModule.Cohomology.curryLeft_d_zero]

/-- Cartan's magic formula in positive degree for `subAdjacentDiff`. -/
@[simp] theorem curryLeft_subAdjacentDiff_succ (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S]
    {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) (x : L) :
    (subAdjacentDiff T S (n + 1) ω).curryLeft x = (subAdjacentCochainEquiv T S (n + 1)).symm
        ⁅LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T x,
          subAdjacentCochainEquiv T S (n + 1) ω⁆ - subAdjacentDiff T S n (ω.curryLeft x) := by
  ext v; simp only [AlternatingMap.curryLeft_apply_apply, subAdjacentDiff, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, subAdjacentCochainEquiv_symm_apply, sub_apply]
  have hcons : (fun i : Fin (n + 2) ↦
        LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T (Matrix.vecCons x v i)) =
      Matrix.vecCons (LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T x)
        (fun i ↦ LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T (v i)) := by
    ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [hcons, ← AlternatingMap.curryLeft_apply_apply, TauCeti.LieModule.Cohomology.curryLeft_d_succ,
    sub_apply, SubAdjacentModule.symm_sub, curryLeft_subAdjacentCochainEquiv]

/-- Explicit formula for `subAdjacentDiff` in degree `0`. -/
@[simp] theorem subAdjacentDiff_zero_apply (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S]
    (ω : L [⋀^Fin 0]→ₗ[R] M) (v : Fin 1 → L) :
    subAdjacentDiff T S 0 ω v = ⁅T (v 0), ω ![]⁆ - S ⁅v 0, ω ![]⁆ := by
  simp only [subAdjacentDiff, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    subAdjacentCochainEquiv_symm_apply, TauCeti.LieModule.Cohomology.d_zero_apply,
    SubAdjacentModule.symm_lie, LinearEquiv.symm_apply_apply, subAdjacentCochainEquiv_apply]
  rw [Subsingleton.elim (fun i : Fin 0 ↦
    (LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T).symm (![] i)) ![]]; rfl

/-- Explicit formula for `subAdjacentDiff` in positive degrees. -/
theorem subAdjacentDiff_succ_apply (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S]
    {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) (v : Fin (n + 2) → L) :
    subAdjacentDiff T S (n + 1) ω v =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          (⁅T (v i), ω (i.removeNth v)⁆ - S ⁅v i, ω (i.removeNth v)⁆) +
        ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          ω (Matrix.vecCons (⁅T (v i.castSucc), v j.succ⁆ + ⁅v i.castSucc, T (v j.succ)⁆)
            (j.removeNth (i.castSucc.removeNth v))) := by
  rw [subAdjacentDiff, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, subAdjacentCochainEquiv_symm_apply,
    TauCeti.LieModule.Cohomology.d_succ_apply, ← SubAdjacentModule.linearEquiv_symm_apply,
    map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, SubAdjacentModule.linearEquiv_symm_apply, subAdjacentCochainEquiv_apply,
    Equiv.symm_apply_apply]
  refine congrArg (fun u ↦ (-1 : ℤ) ^ (i + j + 1 : ℕ) • ω u) ?_
  ext k; exact Fin.cases (by simp [Matrix.vecCons,
    LieRotaBaxterPostLie.symm_subAdjacentLieLinearEquiv_lie])
    (fun k' ↦ by simp [Matrix.vecCons, Fin.removeNth]) k

/-- Consecutive sub-adjacent differentials square to zero. -/
@[simp] theorem subAdjacentDiff_subAdjacentDiff (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] (n : ℕ)
    (ω : L [⋀^Fin n]→ₗ[R] M) : subAdjacentDiff T S (n + 1) (subAdjacentDiff T S n ω) = 0 := by
  simp [subAdjacentDiff]

/-- Composition of consecutive sub-adjacent differentials vanishes. -/
@[simp] theorem subAdjacentDiff_comp_subAdjacentDiff (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] (n : ℕ) :
    subAdjacentDiff T S (n + 1) ∘ₗ subAdjacentDiff T S n = 0 :=
  LinearMap.ext (subAdjacentDiff_subAdjacentDiff T S n)

/-- The sub-adjacent degree-`1` differential on `oneCochain R L M` into `twoCochain R L M`. -/
def subAdjacentDiffOne (T : L →ₗ[R] L) (S : M →ₗ[R] M) :
    LieModule.Cohomology.oneCochain R L M →ₗ[R] LieModule.Cohomology.twoCochain R L M where
  toFun f :=
    { val :=
        { toFun x :=
            { toFun y := ⁅T x, f y⁆ - S ⁅x, f y⁆ - (⁅T y, f x⁆ - S ⁅y, f x⁆) -
                f (⁅T x, y⁆ + ⁅x, T y⁆)
              map_add' _ _ := by simp only [map_add, lie_add, add_lie]; abel
              map_smul' _ _ := by
                simp only [map_smul, lie_smul, smul_lie, ← smul_add, smul_sub, RingHom.id_apply] }
          map_add' _ _ := by
            ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
              map_add, add_lie, lie_add]; abel
          map_smul' _ _ := by
            ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
              map_smul, smul_lie, lie_smul, ← smul_add, smul_sub, RingHom.id_apply] }
      property x := by
        have hskew : ⁅T x, x⁆ + ⁅x, T x⁆ = 0 := by rw [← lie_skew x (T x)]; abel
        simp only [LinearMap.coe_mk, AddHom.coe_mk, sub_self, hskew, map_zero] }
  map_add' _ _ := by
    refine Subtype.ext (LinearMap.ext₂ fun x y ↦ ?_)
    simp only [Submodule.coe_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, lie_add]; abel
  map_smul' _ _ := by
    refine Subtype.ext (LinearMap.ext₂ fun x y ↦ ?_)
    simp only [SetLike.val_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_smul, lie_smul, RingHom.id_apply, smul_sub]

/-- Pointwise evaluation of `subAdjacentDiffOne`. -/
@[simp] theorem subAdjacentDiffOne_apply_apply (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    (f : LieModule.Cohomology.oneCochain R L M) (x y : L) :
    subAdjacentDiffOne T S f x y =
      ⁅T x, f y⁆ - S ⁅x, f y⁆ - (⁅T y, f x⁆ - S ⁅y, f x⁆) - f (⁅T x, y⁆ + ⁅x, T y⁆) := rfl

/-- Compatibility of `subAdjacentDiff T S 1` with `subAdjacentDiffOne T S`. -/
theorem twoCochainEquiv_subAdjacentDiff_one (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] (ω : L [⋀^Fin 1]→ₗ[R] M) :
    TauCeti.LieModule.Cohomology.twoCochainEquiv R L M (subAdjacentDiff T S 1 ω) =
      subAdjacentDiffOne T S (TauCeti.LieModule.Cohomology.oneCochainEquiv R L M ω) := by
  ext x y
  have h0 : Fin.removeNth 0 (![x, y] : Fin 2 → L) = ![y] := by ext i; fin_cases i; rfl
  have h1 : Fin.removeNth 1 (![x, y] : Fin 2 → L) = ![x] := by ext i; fin_cases i; rfl
  have hIci : Finset.Ici (0 : Fin 1) = {0} := by decide
  simp only [LieModule.Cohomology.twoCochain_val_apply,
    TauCeti.LieModule.Cohomology.twoCochainEquiv_apply, subAdjacentDiffOne_apply_apply,
    TauCeti.LieModule.Cohomology.oneCochainEquiv_apply]
  change subAdjacentDiff T S (0 + 1) ω ![x, y] = _
  rw [subAdjacentDiff_succ_apply]; simp [Fin.sum_univ_two, h0, h1, hIci]; abel

end SubAdjacentDiff

/-! ### Connecting Map `Υ_n` and Cochain Map Identity -/

section ConnectingMap

section Linear

variable {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]

private theorem sum_connecting_update_eq_zero (T : L →ₗ[R] L) (S : M →ₗ[R] M) {n : ℕ}
    (ω : L [⋀^Fin n]→ₗ[R] M) (v : Fin n → L) {a b : Fin n} (hv : v a = v b) (hab : a ≠ b) :
    ∑ i : Fin n, S (ω (Function.update (T ∘ v) i (v i))) = 0 := by
  rw [Fintype.sum_eq_add a b hab]
  · have hswap : Function.update (T ∘ v) b (v b) =
        Function.update (T ∘ v) a (v a) ∘ Equiv.swap a b := by
      rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left, ← hv]
      congr 1; ext j
      rcases eq_or_ne j a with rfl | hja; · simp [hv]
      rcases eq_or_ne j b with rfl | hjb; · simp [hv]
      simp [Equiv.swap_apply_of_ne_of_ne hja hjb]
    rw [hswap, ← map_add, add_comm, ω.map_swap_add (Function.update (T ∘ v) a (v a)) hab, map_zero]
  · rintro i ⟨hia, hib⟩
    exact (congrArg S (ω.map_eq_zero_of_eq _ (by
      simp [Function.update_of_ne hia.symm, Function.update_of_ne hib.symm, hv]) hab)).trans
      (map_zero S)

/-- The Jiang–Sheng connecting map `Υ_n : C^n(L, M) → C^n(L, M)`. -/
def connectingMap (T : L →ₗ[R] L) (S : M →ₗ[R] M) (n : ℕ) :
    (L [⋀^Fin n]→ₗ[R] M) →ₗ[R] (L [⋀^Fin n]→ₗ[R] M) where
  toFun ω :=
    { toMultilinearMap := (ω.compLinearMap T).toMultilinearMap - ∑ i : Fin n,
        S.compMultilinearMap (ω.toMultilinearMap.compLinearMap
          (Function.update (fun _ ↦ T) i LinearMap.id))
      map_eq_zero_of_eq' := fun v a b hv hab ↦ by
        simp only [MultilinearMap.toFun_eq_coe, sub_apply, AlternatingMap.coe_multilinearMap,
          AlternatingMap.compLinearMap_apply, sum_apply, LinearMap.compMultilinearMap_apply,
          MultilinearMap.compLinearMap_apply]
        have h1 : (ω fun i ↦ T (v i)) = 0 :=
          ω.map_eq_zero_of_eq (T ∘ v) (by simp [Function.comp_apply, hv]) hab
        have hcomp (i : Fin n) : (fun j ↦ Function.update (fun _ ↦ T) i LinearMap.id j (v j)) =
            Function.update (T ∘ v) i (v i) := by
          ext j; rcases eq_or_ne j i with rfl | hj
          · simp
          · simp [hj]
        simp_rw [hcomp]; rw [h1, zero_sub, sum_connecting_update_eq_zero T S ω v hv hab, neg_zero] }
  map_add' ω₁ ω₂ := by
    ext v; dsimp only
    simp only [AlternatingMap.coe_mk, sub_apply, AlternatingMap.coe_multilinearMap,
      AlternatingMap.compLinearMap_apply, sum_apply, LinearMap.compMultilinearMap_apply,
      MultilinearMap.compLinearMap_apply, add_apply, map_add, Finset.sum_add_distrib]; abel
  map_smul' r ω := by
    ext v; dsimp only
    simp only [AlternatingMap.coe_mk, sub_apply, AlternatingMap.coe_multilinearMap,
      AlternatingMap.compLinearMap_apply, sum_apply, LinearMap.compMultilinearMap_apply,
      MultilinearMap.compLinearMap_apply, smul_apply, map_smul, Finset.smul_sum, smul_sub,
      RingHom.id_apply]

/-- Pointwise evaluation of `RotaBaxter.connectingMap`. -/
@[simp, grind =] theorem connectingMap_apply (T : L →ₗ[R] L) (S : M →ₗ[R] M) (n : ℕ)
    (ω : L [⋀^Fin n]→ₗ[R] M) (v : Fin n → L) : connectingMap T S n ω v =
      ω (T ∘ v) - ∑ i : Fin n, S (ω (Function.update (T ∘ v) i (v i))) := by
  simp only [connectingMap, LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.coe_mk, sub_apply,
    AlternatingMap.coe_multilinearMap, AlternatingMap.compLinearMap_apply, sum_apply,
    LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply]
  refine congrArg (ω (T ∘ v) - ·) (Finset.sum_congr rfl fun i _ ↦ congrArg (fun u ↦ S (ω u)) ?_)
  ext j; rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

/-- Definitional formula for `RotaBaxter.connectingMap`. -/
theorem connectingMap_def (T : L →ₗ[R] L) (S : M →ₗ[R] M) (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M)
    (v : Fin n → L) : connectingMap T S n ω v =
      ω (T ∘ v) - ∑ i : Fin n, S (ω (Function.update (T ∘ v) i (v i))) :=
  connectingMap_apply T S n ω v

/-- In degree `0`, `connectingMap` is the identity map. -/
@[simp] theorem connectingMap_zero (T : L →ₗ[R] L) (S : M →ₗ[R] M) :
    connectingMap T S 0 = LinearMap.id := by ext ω v; simp [Subsingleton.elim (T ∘ v) v]

/-- Explicit evaluation of `connectingMap` in degree `1`. -/
theorem connectingMap_one_apply (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    (ω : L [⋀^Fin 1]→ₗ[R] M) (x : L) : connectingMap T S 1 ω ![x] = ω ![T x] - S (ω ![x]) := by
  have h1 : T ∘ (![x] : Fin 1 → L) = ![T x] := by ext i; fin_cases i; rfl
  have h2 : Function.update (![T x] : Fin 1 → L) 0 x = ![x] := by ext i; fin_cases i; rfl
  simp [h1, h2]

/-- Explicit evaluation of `connectingMap` in degree `2`. -/
theorem connectingMap_two_apply (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    (ω : L [⋀^Fin 2]→ₗ[R] M) (x y : L) :
    connectingMap T S 2 ω ![x, y] = ω ![T x, T y] - (S (ω ![x, T y]) + S (ω ![T x, y])) := by
  have h1 : T ∘ (![x, y] : Fin 2 → L) = ![T x, T y] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update (![T x, T y] : Fin 2 → L) 0 x = ![x, T y] := by
    ext i; fin_cases i <;> rfl
  have h3 : Function.update (![T x, T y] : Fin 2 → L) 1 y = ![T x, y] := by
    ext i; fin_cases i <;> rfl
  simp [Fin.sum_univ_two, h1, h2, h3]

/-- Interior product identity `ι_x Υ_{n+1}(ω) = Υ_n(ι_{T x} ω) - S ∘ (ι_x ω ∘ T^{\otimes n})`.
-/
theorem curryLeft_connectingMap (T : L →ₗ[R] L) (S : M →ₗ[R] M) {n : ℕ}
    (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) (x : L) :
    (connectingMap T S (n + 1) ω).curryLeft x =
      connectingMap T S n (ω.curryLeft (T x)) -
        S.compAlternatingMap ((ω.curryLeft x).compLinearMap T) := by
  ext v; simp only [AlternatingMap.curryLeft_apply_apply, connectingMap_apply, sub_apply,
    LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply]
  have hcons : T ∘ Matrix.vecCons x v = Matrix.vecCons (T x) (T ∘ v) := by
    ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  have h0 : Function.update (Matrix.vecCons (T x) (T ∘ v)) 0 (Matrix.vecCons x v 0) =
      Matrix.vecCons x (T ∘ v) := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  have htail : ∑ i : Fin n, S (ω (Function.update (Matrix.vecCons (T x) (T ∘ v)) i.succ
        (Matrix.vecCons x v i.succ))) =
      ∑ i : Fin n, S (ω (Matrix.vecCons (T x) (Function.update (T ∘ v) i (v i)))) := by
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun u ↦ S (ω u)) ?_
    ext k; refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp [Matrix.vecCons, Function.update_of_ne (Fin.succ_ne_zero i).symm]
    · rcases eq_or_ne j i with rfl | hj
      · simp [Matrix.vecCons]
      · simp [Matrix.vecCons, hj]
  rw [hcons, Fin.sum_univ_succ, h0, htail, Function.comp_def]; abel

end Linear

section CochainMap

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]

private theorem rb_op_zero (T : L →ₗ[R] L) [hT : IsLieRotaBaxterOp (0 : R) T] (x y : L) :
    T (⁅T x, y⁆ + ⁅x, T y⁆) = ⁅T x, T y⁆ := by
  have h := (hT.map_lie_rotaBaxter x y).symm; rwa [zero_smul, add_zero] at h

private theorem update_comp_rb (T : L →ₗ[R] L) [IsLieRotaBaxterOp (0 : R) T]
    {m : ℕ} (x : L) (v : Fin m → L) (j : Fin m) :
    T ∘ Function.update v j (⁅T x, v j⁆ + ⁅x, T (v j)⁆) =
      Function.update (T ∘ v) j ⁅T x, T (v j)⁆ := by
  ext k; rcases eq_or_ne k j with rfl | hkj
  · simp [rb_op_zero T x (v k)]
  · simp [hkj]

private theorem sum_lie_connecting_split (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] {m : ℕ} (x : L) (ω : L [⋀^Fin m]→ₗ[R] M) (v : Fin m → L) :
    ∑ j : Fin m, ∑ i : Fin m,
        S (ω (Function.update (T ∘ Function.update v j (⁅T x, v j⁆ + ⁅x, T (v j)⁆)) i
          (Function.update v j (⁅T x, v j⁆ + ⁅x, T (v j)⁆) i))) =
      ∑ j : Fin m, S (ω (Function.update (T ∘ v) j ⁅T x, v j⁆)) +
        ∑ j : Fin m, S (ω (Function.update (T ∘ v) j ⁅x, T (v j)⁆)) +
          ∑ i : Fin m, ∑ j : Fin m, (if i = j then 0
            else S (ω (Function.update (Function.update (T ∘ v) i (v i)) j ⁅T x, T (v j)⁆))) := by
  have hterm (j i : Fin m) :
      S (ω (Function.update (T ∘ Function.update v j (⁅T x, v j⁆ + ⁅x, T (v j)⁆)) i
          (Function.update v j (⁅T x, v j⁆ + ⁅x, T (v j)⁆) i))) =
        (if i = j then S (ω (Function.update (T ∘ v) j ⁅T x, v j⁆)) +
            S (ω (Function.update (T ∘ v) j ⁅x, T (v j)⁆)) else 0) +
          (if i = j then 0
           else S (ω (Function.update (Function.update (T ∘ v) i (v i)) j ⁅T x, T (v j)⁆))) := by
    rw [update_comp_rb T x v j]; rcases eq_or_ne i j with rfl | hij
    · simp [Function.update_idem, ω.map_update_add, map_add]
    · simp only [hij, ↓reduceIte, zero_add]
      rw [Function.update_of_ne hij, Function.update_comm hij.symm]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ if i = j then _ else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

private theorem sum_subAdj_connecting_arg (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] {m : ℕ} (x : L) (ω : L [⋀^Fin m]→ₗ[R] M) (v : Fin m → L) :
    ∑ j : Fin m, (SubAdjacentModule.ofSubAdjacent (0 : R) T S).symm
          (subAdjacentCochainEquiv T S m (connectingMap T S m ω)
            (Function.update
              (fun k ↦ LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T (v k)) j
              ⁅LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T x,
                LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T (v j)⁆)) =
      ∑ j : Fin m, ω (Function.update (T ∘ v) j ⁅T x, T (v j)⁆) -
        ∑ j : Fin m, ∑ i : Fin m,
          S (ω (Function.update (T ∘ Function.update v j (⁅T x, v j⁆ + ⁅x, T (v j)⁆)) i
            (Function.update v j (⁅T x, v j⁆ + ⁅x, T (v j)⁆) i))) := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [subAdjacentCochainEquiv_apply, Equiv.symm_apply_apply]
  have harg : (fun k ↦ (LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T).symm
        (Function.update
          (fun k' ↦ LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T (v k')) j
          ⁅LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T x,
            LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T (v j)⁆ k)) =
      Function.update v j (⁅T x, v j⁆ + ⁅x, T (v j)⁆) := by
    ext k; rcases eq_or_ne k j with rfl | hkj
    · simp [LieRotaBaxterPostLie.lie_subAdjacentLieLinearEquiv]
    · simp [hkj]
  rw [harg, connectingMap_apply, update_comp_rb T x v j]

variable [LieRingModule L M]

private theorem rb_rep_zero (T : L →ₗ[R] L) (S : M →ₗ[R] M) [hS : IsLieRotaBaxterRep (0 : R) T S]
    (x : L) (u : M) : ⁅T x, S u⁆ - S ⁅x, S u⁆ = S ⁅T x, u⁆ := by
  have h := hS.lie_op x u; rw [zero_smul, add_zero, map_add] at h; rw [h]; abel

variable [LieModule R L M]

/-- Sub-adjacent Lie derivative identity on `connectingMap`:
`L^*_x Υ_m(ω) = Υ_m(L_{T x} ω) - S ∘ (L_x ω ∘ T^{\otimes m})`. -/
theorem lie_subAdjacent_connectingMap (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S]
    (m : ℕ) (x : L) (ω : L [⋀^Fin m]→ₗ[R] M) :
    (subAdjacentCochainEquiv T S m).symm
        ⁅LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T x,
          subAdjacentCochainEquiv T S m (connectingMap T S m ω)⁆ =
      connectingMap T S m ⁅T x, ω⁆ - S.compAlternatingMap (⁅x, ω⁆.compLinearMap T) := by
  ext v
  have hdiag (i : Fin m) :
      ∑ j : Fin m, ω (Function.update (Function.update (T ∘ v) i (v i)) j
          ⁅T x, Function.update (T ∘ v) i (v i) j⁆) =
        ω (Function.update (T ∘ v) i ⁅T x, v i⁆) + ∑ j : Fin m, (if i = j then 0
          else ω (Function.update (Function.update (T ∘ v) i (v i)) j ⁅T x, T (v j)⁆)) := by
    have hsplit (j : Fin m) :
        ω (Function.update (Function.update (T ∘ v) i (v i)) j
            ⁅T x, Function.update (T ∘ v) i (v i) j⁆) =
          (if i = j then ω (Function.update (T ∘ v) i ⁅T x, v i⁆) else 0) +
            (if i = j then 0
             else ω (Function.update (Function.update (T ∘ v) i (v i)) j ⁅T x, T (v j)⁆)) := by
      rcases eq_or_ne i j with rfl | hij
      · simp [Function.update_idem]
      · simp [Function.update_of_ne hij.symm, hij]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsub_zero : (fun j : Fin m ↦ (LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T).symm
      (LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T (v j))) = v := by ext j; simp
  rw [subAdjacentCochainEquiv_symm_apply, AlternatingMap.lie_apply,
    ← SubAdjacentModule.linearEquiv_symm_apply, map_sub, map_sum]
  simp_rw [SubAdjacentModule.linearEquiv_symm_apply]
  rw [SubAdjacentModule.symm_lie, LinearEquiv.symm_apply_apply,
    sum_subAdj_connecting_arg T S x ω v, sum_lie_connecting_split T S x ω v]
  simp only [subAdjacentCochainEquiv_apply, hsub_zero, Equiv.symm_apply_apply,
    connectingMap_apply, AlternatingMap.lie_apply, lie_sub, lie_sum, sub_apply,
    LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply]
  simp_rw [hdiag]
  simp only [map_sub, map_add, map_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hrep_sum : ∑ i : Fin m, (⁅T x, S (ω (Function.update (T ∘ v) i (v i)))⁆ -
        S ⁅x, S (ω (Function.update (T ∘ v) i (v i)))⁆) =
      ∑ i : Fin m, S ⁅T x, ω (Function.update (T ∘ v) i (v i))⁆ :=
    Finset.sum_congr rfl fun i _ ↦ rb_rep_zero T S x _
  have hreorg : (⁅T x, ω (T ∘ v)⁆ - ∑ i, ⁅T x, S (ω (Function.update (T ∘ v) i (v i)))⁆) -
        (S ⁅x, ω (T ∘ v)⁆ - ∑ i, S ⁅x, S (ω (Function.update (T ∘ v) i (v i)))⁆) =
      ⁅T x, ω (T ∘ v)⁆ - S ⁅x, ω (T ∘ v)⁆ -
        ∑ i : Fin m, S ⁅T x, ω (Function.update (T ∘ v) i (v i))⁆ := by
    rw [← hrep_sum, Finset.sum_sub_distrib]; abel
  have htv : (fun i : Fin m ↦ T (v i)) = T ∘ v := rfl
  rw [hreorg, htv]; simp only [apply_ite S, map_zero, Function.comp_apply]; abel

/-- Chain-shift identity `∂^n (S ∘ η ∘ T^{\otimes n}) = S ∘ (δ^n η ∘ T^{\otimes (n+1)})`. -/
theorem subAdjacentDiff_comp_postOp (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S]
    (n : ℕ) (η : L [⋀^Fin n]→ₗ[R] M) :
    subAdjacentDiff T S n (S.compAlternatingMap (η.compLinearMap T)) =
      S.compAlternatingMap ((TauCeti.LieModule.Cohomology.d R L M n η).compLinearMap T) := by
  cases n with
  | zero =>
    ext v; simp [Subsingleton.elim (fun i : Fin 0 ↦ T (![] i)) ![], rb_rep_zero T S (v 0) (η ![])]
  | succ m =>
    ext v; simp only [subAdjacentDiff_succ_apply, LinearMap.compAlternatingMap_apply,
      AlternatingMap.compLinearMap_apply, TauCeti.LieModule.Cohomology.d_succ_apply,
      map_add, map_sum, map_zsmul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    · simp only [Fin.removeNth]; exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (rb_rep_zero T S (v i) _)
    · congr 3; ext k
      exact Fin.cases (by simp [Matrix.vecCons, rb_op_zero T (v i.castSucc) (v j.succ)])
        (fun k' ↦ by simp [Matrix.vecCons, Fin.removeNth]) k

/-- **Connecting cochain map identity**: `∂^n (Υ_n ω) = Υ_{n+1} (δ^n ω)` in every degree `n`. -/
theorem subAdjacentDiff_connectingMap (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S]
    (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) :
    subAdjacentDiff T S n (connectingMap T S n ω) =
      connectingMap T S (n + 1) (TauCeti.LieModule.Cohomology.d R L M n ω) := by
  induction n with
  | zero =>
    ext v; have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, connectingMap_zero, LinearMap.id_apply, subAdjacentDiff_zero_apply,
      connectingMap_one_apply]; simp [TauCeti.LieModule.Cohomology.d_zero_apply]
  | succ n ih =>
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    have hcomp : S.compAlternatingMap ((⁅x, ω⁆ -
          TauCeti.LieModule.Cohomology.d R L M n (ω.curryLeft x)).compLinearMap T) =
        S.compAlternatingMap (⁅x, ω⁆.compLinearMap T) - S.compAlternatingMap
          ((TauCeti.LieModule.Cohomology.d R L M n (ω.curryLeft x)).compLinearMap T) := by
      ext v; simp only [sub_apply, LinearMap.compAlternatingMap_apply,
        AlternatingMap.compLinearMap_apply, map_sub]
    rw [curryLeft_subAdjacentDiff_succ, lie_subAdjacent_connectingMap, curryLeft_connectingMap,
      map_sub, ih, subAdjacentDiff_comp_postOp, curryLeft_connectingMap,
      TauCeti.LieModule.Cohomology.curryLeft_d_succ,
      TauCeti.LieModule.Cohomology.curryLeft_d_succ, map_sub, hcomp]; abel

/-- Composite form `∂^n ∘ Υ_n = Υ_{n+1} ∘ δ^n` of the connecting cochain map identity. -/
theorem subAdjacentDiff_comp_connectingMap (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] (n : ℕ) :
    subAdjacentDiff T S n ∘ₗ connectingMap T S n =
      connectingMap T S (n + 1) ∘ₗ TauCeti.LieModule.Cohomology.d R L M n :=
  LinearMap.ext (subAdjacentDiff_connectingMap T S n)

/-- The connecting map `Υ_•` as a morphism `C^•(L, M) ⟶ C^•(L_*, M_*)`. -/
noncomputable def connectingCochainComplexMap (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] :
    TauCeti.LieModule.Cohomology.cochainComplex R L M ⟶
      TauCeti.LieModule.Cohomology.cochainComplex R
        (SubAdjacentLie (LieRotaBaxterPostLie (0 : R) T)) (SubAdjacentModule M (0 : R) T S) :=
  CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom ((subAdjacentCochainEquiv T S n).toLinearMap ∘ₗ connectingMap T S n))
    fun n ↦ by
      rw [TauCeti.LieModule.Cohomology.cochainComplex_d_succ,
        TauCeti.LieModule.Cohomology.cochainComplex_d_succ]
      refine ModuleCat.hom_ext <| LinearMap.ext fun ω ↦ ?_
      exact ((subAdjacentCochainEquiv T S (n + 1)).apply_symm_apply _).symm.trans
        (congrArg (subAdjacentCochainEquiv T S (n + 1)) (subAdjacentDiff_connectingMap T S n ω))

/-- Degree-`n` component of `connectingCochainComplexMap`. -/
theorem connectingCochainComplexMap_f (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] (n : ℕ) :
    (connectingCochainComplexMap T S).f n =
      ModuleCat.ofHom ((subAdjacentCochainEquiv T S n).toLinearMap ∘ₗ connectingMap T S n) := rfl

end CochainMap

end ConnectingMap

/-! ### Jiang–Sheng Cochain Complex and Cohomology -/

section RBComplex

section Carrier

universe u v w

/-- Degree-`n` Jiang–Sheng cochain module: `PUnit` in degree `0`, `C^1(L, M)` in degree `1`,
and `C^{n+2}(L, M) × C^{n+1}(L, M)` in degree `n + 2`. -/
def rbCochain (R : Type u) (L : Type v) (M : Type w) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] : ℕ → Type (max v w)
  | 0 => PUnit.{max v w + 1}
  | 1 => L [⋀^Fin 1]→ₗ[R] M
  | n + 2 => (L [⋀^Fin (n + 2)]→ₗ[R] M) × (L [⋀^Fin (n + 1)]→ₗ[R] M)

variable {R : Type u} {L : Type v} {M : Type w} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M]

/-- Additive commutative group instance on `rbCochain R L M n`. -/
instance instAddCommGroupRbCochain (n : ℕ) : AddCommGroup (rbCochain R L M n) :=
  match n with
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | 1 => inferInstanceAs (AddCommGroup (L [⋀^Fin 1]→ₗ[R] M))
  | _ + 2 => inferInstanceAs (AddCommGroup (_ × _))

/-- `R`-module instance on `rbCochain R L M n`. -/
instance instModuleRbCochain (n : ℕ) : Module R (rbCochain R L M n) :=
  match n with
  | 0 => inferInstanceAs (Module R PUnit)
  | 1 => inferInstanceAs (Module R (L [⋀^Fin 1]→ₗ[R] M))
  | _ + 2 => inferInstanceAs (Module R (_ × _))

end Carrier

section Differential

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The Jiang–Sheng differential `δ^n_RBLie : rbCochain R L M n →ₗ[R] rbCochain R L M (n + 1)`. -/
def rbDiff (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] :
    (n : ℕ) → rbCochain R L M n →ₗ[R] rbCochain R L M (n + 1)
  | 0 => 0
  | 1 =>
    { toFun f := (TauCeti.LieModule.Cohomology.d R L M 1 f, -connectingMap T S 1 f)
      map_add' f₁ f₂ := by
        let g₁ : L [⋀^Fin 1]→ₗ[R] M := f₁; let g₂ : L [⋀^Fin 1]→ₗ[R] M := f₂
        change (TauCeti.LieModule.Cohomology.d R L M 1 (g₁ + g₂), -connectingMap T S 1 (g₁ + g₂)) =
          ((TauCeti.LieModule.Cohomology.d R L M 1 g₁, -connectingMap T S 1 g₁) +
            (TauCeti.LieModule.Cohomology.d R L M 1 g₂, -connectingMap T S 1 g₂) :
            (L [⋀^Fin 2]→ₗ[R] M) × (L [⋀^Fin 1]→ₗ[R] M))
        refine Prod.ext (map_add _ g₁ g₂) ?_; simp only [Prod.snd_add, map_add, neg_add]
      map_smul' r f := by
        let g : L [⋀^Fin 1]→ₗ[R] M := f
        change (TauCeti.LieModule.Cohomology.d R L M 1 (r • g), -connectingMap T S 1 (r • g)) =
          (r • (TauCeti.LieModule.Cohomology.d R L M 1 g, -connectingMap T S 1 g) :
            (L [⋀^Fin 2]→ₗ[R] M) × (L [⋀^Fin 1]→ₗ[R] M))
        refine Prod.ext (map_smul _ r g) ?_
        change -connectingMap T S 1 (r • g) = r • (-connectingMap T S 1 g)
        rw [map_smul, smul_neg] }
  | k + 2 =>
    { toFun p := (TauCeti.LieModule.Cohomology.d R L M (k + 2) p.1,
        subAdjacentDiff T S (k + 1) p.2 + (-1 : ℤ) ^ (k + 2) • connectingMap T S (k + 2) p.1)
      map_add' p₁ p₂ := by
        let a₁ : L [⋀^Fin (k + 2)]→ₗ[R] M := p₁.1; let b₁ : L [⋀^Fin (k + 1)]→ₗ[R] M := p₁.2
        let a₂ : L [⋀^Fin (k + 2)]→ₗ[R] M := p₂.1; let b₂ : L [⋀^Fin (k + 1)]→ₗ[R] M := p₂.2
        change (TauCeti.LieModule.Cohomology.d R L M (k + 2) (a₁ + a₂),
            subAdjacentDiff T S (k + 1) (b₁ + b₂) +
              (-1 : ℤ) ^ (k + 2) • connectingMap T S (k + 2) (a₁ + a₂)) =
          ((TauCeti.LieModule.Cohomology.d R L M (k + 2) a₁, subAdjacentDiff T S (k + 1) b₁ +
              (-1 : ℤ) ^ (k + 2) • connectingMap T S (k + 2) a₁) +
            (TauCeti.LieModule.Cohomology.d R L M (k + 2) a₂, subAdjacentDiff T S (k + 1) b₂ +
              (-1 : ℤ) ^ (k + 2) • connectingMap T S (k + 2) a₂) :
            (L [⋀^Fin (k + 3)]→ₗ[R] M) × (L [⋀^Fin (k + 2)]→ₗ[R] M))
        refine Prod.ext (map_add _ a₁ a₂) ?_; simp only [Prod.snd_add, map_add, smul_add]; abel
      map_smul' r p := by
        let a : L [⋀^Fin (k + 2)]→ₗ[R] M := p.1; let b : L [⋀^Fin (k + 1)]→ₗ[R] M := p.2
        change (TauCeti.LieModule.Cohomology.d R L M (k + 2) (r • a),
            subAdjacentDiff T S (k + 1) (r • b) +
              (-1 : ℤ) ^ (k + 2) • connectingMap T S (k + 2) (r • a)) =
          (r • (TauCeti.LieModule.Cohomology.d R L M (k + 2) a,
              subAdjacentDiff T S (k + 1) b + (-1 : ℤ) ^ (k + 2) • connectingMap T S (k + 2) a) :
            (L [⋀^Fin (k + 3)]→ₗ[R] M) × (L [⋀^Fin (k + 2)]→ₗ[R] M))
        refine Prod.ext (map_smul _ r a) ?_
        change subAdjacentDiff T S (k + 1) (r • b) +
            (-1 : ℤ) ^ (k + 2) • connectingMap T S (k + 2) (r • a) =
          r • (subAdjacentDiff T S (k + 1) b + (-1 : ℤ) ^ (k + 2) • connectingMap T S (k + 2) a)
        simp only [map_smul, smul_add, smul_comm r ((-1 : ℤ) ^ (k + 2))] }

/-- In degree `0`, `rbDiff` is identically zero. -/
@[simp] theorem rbDiff_zero (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] : rbDiff T S 0 = 0 := rfl

/-- Evaluation of `rbDiff` in degree `1`. -/
@[simp] theorem rbDiff_one_apply (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] (f : rbCochain R L M 1) :
    rbDiff T S 1 f = (TauCeti.LieModule.Cohomology.d R L M 1 f, -connectingMap T S 1 f) := rfl

/-- Evaluation of `rbDiff` in degree `n + 2`. -/
@[simp] theorem rbDiff_add_two_apply (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S]
    (n : ℕ) (p : rbCochain R L M (n + 2)) :
    rbDiff T S (n + 2) p = (TauCeti.LieModule.Cohomology.d R L M (n + 2) p.1,
      subAdjacentDiff T S (n + 1) p.2 + (-1 : ℤ) ^ (n + 2) • connectingMap T S (n + 2) p.1) := rfl

/-- Consecutive differentials in the Jiang–Sheng cochain complex square to zero. -/
@[simp] theorem rbDiff_rbDiff (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S]
    (n : ℕ) (c : rbCochain R L M n) : rbDiff T S (n + 1) (rbDiff T S n c) = 0 := by
  cases n with
  | zero =>
    change (TauCeti.LieModule.Cohomology.d R L M 1 (0 : L [⋀^Fin 1]→ₗ[R] M),
        -connectingMap T S 1 (0 : L [⋀^Fin 1]→ₗ[R] M)) =
      ((0, 0) : (L [⋀^Fin 2]→ₗ[R] M) × (L [⋀^Fin 1]→ₗ[R] M)); simp
  | succ m =>
    cases m with
    | zero =>
      let f : L [⋀^Fin 1]→ₗ[R] M := c
      change (TauCeti.LieModule.Cohomology.d R L M 2 (TauCeti.LieModule.Cohomology.d R L M 1 f),
          subAdjacentDiff T S 1 (-connectingMap T S 1 f) +
            (-1 : ℤ) ^ 2 • connectingMap T S 2 (TauCeti.LieModule.Cohomology.d R L M 1 f)) =
        ((0, 0) : (L [⋀^Fin 3]→ₗ[R] M) × (L [⋀^Fin 2]→ₗ[R] M))
      refine Prod.ext (TauCeti.LieModule.Cohomology.d_d 1 f) ?_
      rw [map_neg, subAdjacentDiff_connectingMap, even_two.neg_pow, one_pow, one_zsmul,
        neg_add_cancel]
    | succ k =>
      let a : L [⋀^Fin (k + 2)]→ₗ[R] M := c.1; let b : L [⋀^Fin (k + 1)]→ₗ[R] M := c.2
      have hsign : (-1 : ℤ) ^ (k + 2) + (-1 : ℤ) ^ (k + 3) = 0 := by rw [pow_succ]; ring
      change (TauCeti.LieModule.Cohomology.d R L M (k + 3)
            (TauCeti.LieModule.Cohomology.d R L M (k + 2) a),
          subAdjacentDiff T S (k + 2) (subAdjacentDiff T S (k + 1) b +
              (-1 : ℤ) ^ (k + 2) • connectingMap T S (k + 2) a) +
            (-1 : ℤ) ^ (k + 3) • connectingMap T S (k + 3)
              (TauCeti.LieModule.Cohomology.d R L M (k + 2) a)) =
        ((0, 0) : (L [⋀^Fin (k + 4)]→ₗ[R] M) × (L [⋀^Fin (k + 3)]→ₗ[R] M))
      refine Prod.ext (TauCeti.LieModule.Cohomology.d_d (k + 2) a) ?_
      simp only [map_add, map_zsmul, subAdjacentDiff_subAdjacentDiff, zero_add,
        subAdjacentDiff_connectingMap, ← add_zsmul, hsign, zero_zsmul]

/-- Composition of consecutive Jiang–Sheng differentials is zero. -/
theorem rbDiff_comp_rbDiff (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] (n : ℕ) :
    rbDiff T S (n + 1) ∘ₗ rbDiff T S n = 0 := LinearMap.ext (rbDiff_rbDiff T S n)

/-- The Jiang–Sheng Rota–Baxter Lie cochain complex in `ModuleCat R`. -/
noncomputable def rbCochainComplex (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] :
    CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (rbCochain R L M n))
    (fun n ↦ ModuleCat.ofHom (rbDiff T S n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, rbDiff_comp_rbDiff, ModuleCat.ofHom_zero]

/-- Degree-`n` object of `rbCochainComplex`. -/
@[simp] theorem rbCochainComplex_X (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] (n : ℕ) :
    (rbCochainComplex T S).X n = ModuleCat.of R (rbCochain R L M n) := rfl

/-- Differential from degree `n` to `n + 1` in `rbCochainComplex`. -/
@[simp] theorem rbCochainComplex_d_succ (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] (n : ℕ) :
    (rbCochainComplex T S).d n (n + 1) = ModuleCat.ofHom (rbDiff T S n) := by
  simp [rbCochainComplex]

/-- The `n`-th Jiang–Sheng Rota–Baxter Lie cohomology module `H^n_RBLie(L_T, M_S)`. -/
noncomputable def rbCohomology (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] (n : ℕ) : ModuleCat R :=
  (rbCochainComplex T S).homology n

end Differential

end RBComplex

/-! ### Derivations, Conjugation Action, and Discrete Second Cohomology -/

section Derivations

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The `R`-submodule of weight-zero Rota–Baxter derivations `L_T → M_S`. -/
def rbDerivation (T : L →ₗ[R] L) (S : M →ₗ[R] M) : Submodule R (L →ₗ[R] M) where
  carrier := {d | (∀ x y : L, d ⁅x, y⁆ = ⁅x, d y⁆ - ⁅y, d x⁆) ∧ (∀ x : L, S (d x) = d (T x))}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' {d₁ d₂} h₁ h₂ := ⟨fun x y ↦ by
      simp only [LinearMap.add_apply, h₁.1 x y, h₂.1 x y, lie_add]; abel,
    fun x ↦ by simp only [LinearMap.add_apply, map_add, h₁.2 x, h₂.2 x]⟩
  smul_mem' c {d} h := ⟨fun x y ↦ by simp only [LinearMap.smul_apply, h.1 x y, lie_smul, smul_sub],
    fun x ↦ by simp only [LinearMap.smul_apply, map_smul, h.2 x]⟩

/-- Membership characterization for `RotaBaxter.rbDerivation`. -/
theorem mem_rbDerivation_iff {T : L →ₗ[R] L} {S : M →ₗ[R] M} {d : L →ₗ[R] M} :
    d ∈ rbDerivation T S ↔
      (∀ x y : L, d ⁅x, y⁆ = ⁅x, d y⁆ - ⁅y, d x⁆) ∧ (∀ x : L, S (d x) = d (T x)) := Iff.rfl

/-- Characterization of `rbDerivation` in terms of `TauCeti.LieModule.Cohomology.oneCocycle`. -/
theorem mem_rbDerivation_iff_oneCocycle {T : L →ₗ[R] L} {S : M →ₗ[R] M} {d : L →ₗ[R] M} :
    d ∈ rbDerivation T S ↔
      d ∈ TauCeti.LieModule.Cohomology.oneCocycle R L M ∧ ∀ x : L, S (d x) = d (T x) := by
  rw [mem_rbDerivation_iff, TauCeti.LieModule.Cohomology.mem_oneCocycle_iff]

/-- Equivalence between `rbDerivation T S` and `ker (rbDiff T S 1)`. -/
def rbDerivationEquivKerDiffOne (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] :
    rbDerivation T S ≃ₗ[R] LinearMap.ker (rbDiff T S 1) where
  toFun d :=
    ⟨(TauCeti.LieModule.Cohomology.oneCochainEquiv R L M).symm d.1,
      LinearMap.mem_ker.mpr <| by
        have hd := mem_rbDerivation_iff_oneCocycle.mp d.2
        rw [TauCeti.LieModule.Cohomology.mem_oneCocycle_iff] at hd
        let ω : L [⋀^Fin 1]→ₗ[R] M := (TauCeti.LieModule.Cohomology.oneCochainEquiv R L M).symm d.1
        change (TauCeti.LieModule.Cohomology.d R L M 1 ω, -connectingMap T S 1 ω) =
          ((0, 0) : (L [⋀^Fin 2]→ₗ[R] M) × (L [⋀^Fin 1]→ₗ[R] M))
        refine Prod.ext ?_ ?_
        · ext v; have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
          have hd12 : LieModule.Cohomology.d₁₂ R L M d.1 = 0 := by
            refine Subtype.ext (LinearMap.ext₂ fun x y ↦ ?_)
            change ⁅x, d.1 y⁆ - ⁅y, d.1 x⁆ - d.1 ⁅x, y⁆ = 0; rw [hd.1 x y]; abel
          have h2 : TauCeti.LieModule.Cohomology.twoCochainEquiv R L M
              (TauCeti.LieModule.Cohomology.d R L M 1 ω) = 0 := by
            rw [TauCeti.LieModule.Cohomology.twoCochainEquiv_d_one]; simpa [ω] using hd12
          rw [hv, ← TauCeti.LieModule.Cohomology.twoCochainEquiv_apply, h2]; rfl
        · ext v; have hv : v = ![v 0] := by ext i; fin_cases i; rfl
          rw [hv, neg_apply, connectingMap_one_apply]; simp [ω, hd.2 (v 0)]⟩
  map_add' d₁ d₂ :=
    Subtype.ext (map_add (TauCeti.LieModule.Cohomology.oneCochainEquiv R L M).symm d₁.1 d₂.1)
  map_smul' r d :=
    Subtype.ext (map_smul (TauCeti.LieModule.Cohomology.oneCochainEquiv R L M).symm r d.1)
  invFun ω :=
    ⟨TauCeti.LieModule.Cohomology.oneCochainEquiv R L M ω.1, by
      rw [mem_rbDerivation_iff_oneCocycle, TauCeti.LieModule.Cohomology.mem_oneCocycle_iff]
      let η : L [⋀^Fin 1]→ₗ[R] M := ω.1
      have hker : (TauCeti.LieModule.Cohomology.d R L M 1 η, -connectingMap T S 1 η) =
          ((0, 0) : (L [⋀^Fin 2]→ₗ[R] M) × (L [⋀^Fin 1]→ₗ[R] M)) := LinearMap.mem_ker.mp ω.2
      rw [Prod.ext_iff] at hker; dsimp only at hker
      refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
      · have hd12 := congrArg (fun c : LieModule.Cohomology.twoCochain R L M ↦ c x y)
          (TauCeti.LieModule.Cohomology.twoCochainEquiv_d_one η)
        rw [hker.1, map_zero, LieModule.Cohomology.d₁₂_apply_apply] at hd12
        change 0 = ⁅x, _⁆ - ⁅y, _⁆ - _ at hd12; exact (sub_eq_zero.mp hd12.symm).symm
      · have hx := congrArg (fun ξ : L [⋀^Fin 1]→ₗ[R] M ↦ ξ ![x]) (neg_eq_zero.mp hker.2)
        rw [connectingMap_one_apply, zero_apply, sub_eq_zero] at hx
        change S (TauCeti.LieModule.Cohomology.oneCochainEquiv R L M η x) =
          TauCeti.LieModule.Cohomology.oneCochainEquiv R L M η (T x)
        rw [TauCeti.LieModule.Cohomology.oneCochainEquiv_apply,
          TauCeti.LieModule.Cohomology.oneCochainEquiv_apply, hx]⟩
  left_inv d :=
    Subtype.ext ((TauCeti.LieModule.Cohomology.oneCochainEquiv R L M).apply_symm_apply d.1)
  right_inv ω :=
    Subtype.ext ((TauCeti.LieModule.Cohomology.oneCochainEquiv R L M).symm_apply_apply
      (ω.1 : L [⋀^Fin 1]→ₗ[R] M))

/-- Evaluation of `rbDerivationEquivKerDiffOne`. -/
@[simp] theorem coe_rbDerivationEquivKerDiffOne (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] (d : rbDerivation T S) :
    ((rbDerivationEquivKerDiffOne T S d : rbCochain R L M 1) : L [⋀^Fin 1]→ₗ[R] M) =
      (TauCeti.LieModule.Cohomology.oneCochainEquiv R L M).symm d.1 := rfl

/-- Canonical `R`-linear equivalence `rbDerivation T S ≃ₗ[R] rbCohomology T S 1`. -/
noncomputable def rbDerivationEquivCohomologyOne (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] :
    rbDerivation T S ≃ₗ[R] rbCohomology T S 1 :=
  let C := rbCochainComplex T S; let Sc := C.sc' 0 1 2
  let eKer : LinearMap.ker Sc.g.hom ≃ₗ[R] LinearMap.ker (rbDiff T S 1) :=
    LinearEquiv.ofEq _ _ (congrArg (fun f : C.X 1 ⟶ C.X 2 ↦ LinearMap.ker f.hom)
      (CochainComplex.of_d (fun n ↦ ModuleCat.of R (rbCochain R L M n))
        (fun n ↦ ModuleCat.ofHom (rbDiff T S n)) 1))
  have hbot : LinearMap.range Sc.moduleCatToCycles = ⊥ := by
    rw [LinearMap.range_eq_bot]; ext x
    have hf : Sc.f = ModuleCat.ofHom (rbDiff T S 0) := CochainComplex.of_d
      (fun n ↦ ModuleCat.of R (rbCochain R L M n)) (fun n ↦ ModuleCat.ofHom (rbDiff T S n)) 0
    have hfx : Sc.f x = ModuleCat.ofHom (rbDiff T S 0) x :=
      congrArg (fun f : C.X 0 ⟶ C.X 1 ↦ f x) hf
    change (Sc.f x : rbCochain R L M 1) = 0
    rw [hfx]; change rbDiff T S 0 x = 0; rw [rbDiff_zero]; exact LinearMap.zero_apply x
  let eIso := C.homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫ Sc.moduleCatHomologyIso
  (rbDerivationEquivKerDiffOne T S).trans
    (eIso.toLinearEquiv.trans ((Submodule.quotEquivOfEqBot _ hbot).trans eKer)).symm

end Derivations

section Conjugation

section Subgroup

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M]

/-- Subgroup `C(L_T, M_S)` of compatible automorphism pairs `(β, α) ∈ Aut_R(M, S) × Aut(L_T)`
satisfying `β ⁅x, m⁆ = ⁅α x, β m⁆` for all `x : L`, `m : M`. -/
def CompatibleRepPair (T : L →ₗ[R] L) (S : M →ₗ[R] M) :
    Subgroup ((M ≃ₗ[R] M) × LieRotaBaxterEquiv T T) where
  carrier := {p | (∀ m : M, p.1 (S m) = S (p.1 m)) ∧
    (∀ (x : L) (m : M), p.1 ⁅x, m⁆ = ⁅p.2 x, p.1 m⁆)}
  one_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  mul_mem' {p₁ p₂} h₁ h₂ :=
    ⟨fun m ↦ by change p₁.1 (p₂.1 (S m)) = S (p₁.1 (p₂.1 m)); rw [h₂.1 m, h₁.1],
     fun x m ↦ by change p₁.1 (p₂.1 ⁅x, m⁆) = ⁅p₁.2 (p₂.2 x), p₁.1 (p₂.1 m)⁆; rw [h₂.2 x m, h₁.2]⟩
  inv_mem' {p} hp :=
    ⟨fun m ↦ p.1.injective <| by
        change p.1 (p.1.symm (S m)) = p.1 (S (p.1.symm m))
        rw [p.1.apply_symm_apply, hp.1, p.1.apply_symm_apply],
     fun x m ↦ p.1.injective <| by
        have h2 : p.2 (p.2.symm x) = x := p.2.toLieEquiv.apply_symm_apply x
        change p.1 (p.1.symm ⁅x, m⁆) = p.1 ⁅p.2.symm x, p.1.symm m⁆
        rw [p.1.apply_symm_apply, hp.2, h2, p.1.apply_symm_apply]⟩

/-- Membership characterization for `RotaBaxter.CompatibleRepPair`. -/
theorem mem_compatibleRepPair_iff {T : L →ₗ[R] L} {S : M →ₗ[R] M}
    {p : (M ≃ₗ[R] M) × LieRotaBaxterEquiv T T} :
    p ∈ CompatibleRepPair T S ↔
      (∀ m : M, p.1 (S m) = S (p.1 m)) ∧ (∀ (x : L) (m : M), p.1 ⁅x, m⁆ = ⁅p.2 x, p.1 m⁆) :=
  Iff.rfl

end Subgroup

section GeneralCongr

variable {R L L' M M' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [LieRingModule L' M] [LieModule R L' M] [LieRingModule L M'] [LieModule R L M']

/-- Compatible Rota–Baxter isomorphisms `α : L'_{T'} ≃ L_T` and `β : M_S ≃ M'_{S'}` induce
an `R`-linear equivalence `rbDerivation T' S ≃ₗ[R] rbDerivation T S'` via `d ↦ β ∘ d ∘ α⁻¹`. -/
def rbDerivationCongrEquiv {T' : L' →ₗ[R] L'} {T : L →ₗ[R] L}
    (S : M →ₗ[R] M) (S' : M' →ₗ[R] M') (α : LieRotaBaxterEquiv T' T) (β : M ≃ₗ[R] M')
    (hS : ∀ m : M, β (S m) = S' (β m)) (hact : ∀ (x' : L') (m : M), β ⁅x', m⁆ = ⁅α x', β m⁆) :
    rbDerivation T' S ≃ₗ[R] rbDerivation T S' where
  toFun d :=
    ⟨β.toLinearMap ∘ₗ d.1 ∘ₗ (α.toLieEquiv : L' ≃ₗ[R] L).symm.toLinearMap, by
      have hd := mem_rbDerivation_iff.mp d.2
      refine mem_rbDerivation_iff.mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
      · have hbr : (α.toLieEquiv : L' ≃ₗ[R] L).symm ⁅x, y⁆ = ⁅α.symm x, α.symm y⁆ :=
          α.toLieEquiv.symm.map_lie x y
        have ha : α (α.symm x) = x := α.toLieEquiv.apply_symm_apply x
        have hb : α (α.symm y) = y := α.toLieEquiv.apply_symm_apply y
        change β (d.1 ((α.toLieEquiv : L' ≃ₗ[R] L).symm ⁅x, y⁆)) =
          ⁅x, β (d.1 (α.symm y))⁆ - ⁅y, β (d.1 (α.symm x))⁆
        rw [hbr, hd.1, map_sub, hact, hact, ha, hb]
      · change S' (β (d.1 (α.symm x))) = β (d.1 (α.symm (T x))); rw [← hS, hd.2, α.symm_map_op]⟩
  invFun d' :=
    ⟨β.symm.toLinearMap ∘ₗ d'.1 ∘ₗ (α.toLieEquiv : L' ≃ₗ[R] L).toLinearMap, by
      have hd' := mem_rbDerivation_iff.mp d'.2
      refine mem_rbDerivation_iff.mpr ⟨fun x' y' ↦ ?_, fun x' ↦ ?_⟩
      · apply β.injective
        change β (β.symm (d'.1 (α ⁅x', y'⁆))) =
          β (⁅x', β.symm (d'.1 (α y'))⁆ - ⁅y', β.symm (d'.1 (α x'))⁆)
        rw [β.apply_symm_apply, α.map_lie, hd'.1, map_sub, hact, hact, β.apply_symm_apply,
          β.apply_symm_apply]
      · apply β.injective; change β (S (β.symm (d'.1 (α x')))) = β (β.symm (d'.1 (α (T' x'))))
        rw [hS, β.apply_symm_apply, β.apply_symm_apply, hd'.2, α.map_op]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv d := by
    ext x'; change β.symm (β (d.1 (α.toLieEquiv.symm (α.toLieEquiv x')))) = d.1 x'
    rw [α.toLieEquiv.symm_apply_apply, β.symm_apply_apply]
  right_inv d' := by
    ext x; change β (β.symm (d'.1 (α.toLieEquiv (α.toLieEquiv.symm x)))) = d'.1 x
    rw [α.toLieEquiv.apply_symm_apply, β.apply_symm_apply]

/-- Evaluation of `rbDerivationCongrEquiv`. -/
@[simp] theorem rbDerivationCongrEquiv_apply {T' : L' →ₗ[R] L'} {T : L →ₗ[R] L}
    (S : M →ₗ[R] M) (S' : M' →ₗ[R] M') (α : LieRotaBaxterEquiv T' T) (β : M ≃ₗ[R] M')
    (hS : ∀ m : M, β (S m) = S' (β m)) (hact : ∀ (x' : L') (m : M), β ⁅x', m⁆ = ⁅α x', β m⁆)
    (d : rbDerivation T' S) (x : L) :
    (rbDerivationCongrEquiv S S' α β hS hact d : L →ₗ[R] M') x = β (d.1 (α.symm x)) := rfl

end GeneralCongr

section Action

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {T : L →ₗ[R] L} {S : M →ₗ[R] M}

/-- Left group action `(β, α) • d := β ∘ d ∘ α⁻¹` of `CompatibleRepPair T S` on
`rbDerivation T S`. -/
instance instDistribMulActionCompatibleRepPair :
    DistribMulAction (CompatibleRepPair T S) (rbDerivation T S) where
  smul g d := rbDerivationCongrEquiv S S g.1.2 g.1.1 g.2.1 g.2.2 d
  one_smul d := by ext x; rfl
  mul_smul g₁ g₂ d := by ext x; rfl
  smul_zero g := map_zero (rbDerivationCongrEquiv S S g.1.2 g.1.1 g.2.1 g.2.2)
  smul_add g d₁ d₂ := map_add (rbDerivationCongrEquiv S S g.1.2 g.1.1 g.2.1 g.2.2) d₁ d₂

/-- Evaluation formula for the conjugation action of `CompatibleRepPair T S` on
`rbDerivation T S`. -/
@[simp] theorem compatibleRepPair_smul_apply (g : CompatibleRepPair T S) (d : rbDerivation T S)
    (x : L) : (g • d : rbDerivation T S).1 x = g.1.1 (d.1 (g.1.2.symm x)) := rfl

/-- Compatibility of the conjugation action with `R`-scalar multiplication. -/
instance instSMulCommClassCompatibleRepPair :
    SMulCommClass (CompatibleRepPair T S) R (rbDerivation T S) where
  smul_comm g r d := by ext x; simp

end Action

end Conjugation

section DiscSecondCohomology

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]

/-- The degree-`2` connecting map `Υ_2` on `twoCochain R L M`. -/
def connectingTwo (T : L →ₗ[R] L) (S : M →ₗ[R] M) :
    LieModule.Cohomology.twoCochain R L M →ₗ[R] LieModule.Cohomology.twoCochain R L M where
  toFun χ :=
    { val :=
        { toFun x :=
            { toFun y := χ (T x) (T y) - S (χ (T x) y + χ x (T y))
              map_add' _ _ := by simp only [map_add]; abel
              map_smul' _ _ := by simp only [map_smul, ← smul_add, smul_sub, RingHom.id_apply] }
          map_add' _ _ := by
            ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel
          map_smul' _ _ := by
            ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
              ← smul_add, smul_sub, RingHom.id_apply] }
      property x := by
        have hskew : χ (T x) x + χ x (T x) = 0 := by
          rw [← LieModule.Cohomology.twoCochain_skew χ (T x) x, add_neg_cancel]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LieModule.Cohomology.twoCochain_alt,
          hskew, map_zero, sub_zero] }
  map_add' χ₁ χ₂ := by
    ext x y
    change (χ₁ + χ₂) (T x) (T y) - S ((χ₁ + χ₂) (T x) y + (χ₁ + χ₂) x (T y)) =
      (χ₁ (T x) (T y) - S (χ₁ (T x) y + χ₁ x (T y))) +
        (χ₂ (T x) (T y) - S (χ₂ (T x) y + χ₂ x (T y)))
    simp only [LieModule.Cohomology.add_apply_apply, map_add]; abel
  map_smul' r χ := by
    ext x y
    change (r • χ) (T x) (T y) - S ((r • χ) (T x) y + (r • χ) x (T y)) =
      (RingHom.id R) r • (χ (T x) (T y) - S (χ (T x) y + χ x (T y)))
    simp only [LieModule.Cohomology.smul_apply_apply, map_smul, ← smul_add, smul_sub,
      RingHom.id_apply]

/-- Pointwise evaluation of `connectingTwo`. -/
@[simp] theorem connectingTwo_apply_apply (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    (χ : LieModule.Cohomology.twoCochain R L M) (x y : L) :
    connectingTwo T S χ x y = χ (T x) (T y) - S (χ (T x) y + χ x (T y)) := rfl

/-- Under `twoCochainEquiv`, `connectingMap T S 2` agrees with `connectingTwo T S`. -/
theorem twoCochainEquiv_connectingMap_two (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    (ω : L [⋀^Fin 2]→ₗ[R] M) :
    TauCeti.LieModule.Cohomology.twoCochainEquiv R L M (connectingMap T S 2 ω) =
      connectingTwo T S (TauCeti.LieModule.Cohomology.twoCochainEquiv R L M ω) := by
  ext x y; simp only [LieModule.Cohomology.twoCochain_val_apply,
    TauCeti.LieModule.Cohomology.twoCochainEquiv_apply, connectingTwo_apply_apply]
  rw [connectingMap_two_apply, map_add, add_comm (S (ω ![x, T y]))]

variable [LieRingModule L M] [LieModule R L M]

/-- The `R`-submodule `Z^2_RBLie(L_T, M_S)` of discrete Rota–Baxter `2`-cocycles. -/
def rbTwoCocycle (T : L →ₗ[R] L) (S : M →ₗ[R] M) :
    Submodule R (LieModule.Cohomology.twoCochain R L M ×
      LieModule.Cohomology.oneCochain R L M) where
  carrier := {p | p.1 ∈ LieModule.Cohomology.twoCocycle R L M ∧
    subAdjacentDiffOne T S p.2 + connectingTwo T S p.1 = 0}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' {p₁ p₂} h₁ h₂ := ⟨Submodule.add_mem _ h₁.1 h₂.1, by
    simp only [Prod.fst_add, Prod.snd_add, map_add]; rw [add_add_add_comm, h₁.2, h₂.2, add_zero]⟩
  smul_mem' c {p} h := ⟨Submodule.smul_mem _ c h.1, by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ← smul_add, h.2, smul_zero]⟩

/-- Additive commutative group instance on `rbTwoCocycle T S`. -/
instance instAddCommGroupRbTwoCocycle (T : L →ₗ[R] L) (S : M →ₗ[R] M) :
    AddCommGroup (rbTwoCocycle T S) :=
  Submodule.addCommGroup
    (M := LieModule.Cohomology.twoCochain R L M × LieModule.Cohomology.oneCochain R L M)
    (rbTwoCocycle T S)

/-- Membership characterization for `RotaBaxter.rbTwoCocycle`. -/
@[simp] theorem mem_rbTwoCocycle_iff {T : L →ₗ[R] L} {S : M →ₗ[R] M}
    {p : LieModule.Cohomology.twoCochain R L M × LieModule.Cohomology.oneCochain R L M} :
    p ∈ rbTwoCocycle T S ↔ p.1 ∈ LieModule.Cohomology.twoCocycle R L M ∧
      subAdjacentDiffOne T S p.2 + connectingTwo T S p.1 = 0 := Iff.rfl

/-- Discrete degree-`1` coboundary map `φ ↦ (d₁₂ φ, S ∘ₗ φ - φ ∘ₗ T)` into `rbTwoCocycle T S`.
-/
def rbOneToTwoCochain (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] :
    LieModule.Cohomology.oneCochain R L M →ₗ[R] rbTwoCocycle T S where
  toFun φ :=
    ⟨(LieModule.Cohomology.d₁₂ R L M φ, S ∘ₗ φ - φ ∘ₗ T), by
      refine ⟨LieModule.Cohomology.range_d₁₂_le_twoCocycle ⟨φ, rfl⟩, ?_⟩
      let ω : L [⋀^Fin 1]→ₗ[R] M := (TauCeti.LieModule.Cohomology.oneCochainEquiv R L M).symm φ
      have hconn : TauCeti.LieModule.Cohomology.oneCochainEquiv R L M (connectingMap T S 1 ω) =
          -(S ∘ₗ φ - φ ∘ₗ T) := by
        ext x; rw [TauCeti.LieModule.Cohomology.oneCochainEquiv_apply, connectingMap_one_apply]
        simp [ω]
      have hcm := congrArg (TauCeti.LieModule.Cohomology.twoCochainEquiv R L M)
        (subAdjacentDiff_connectingMap T S 1 ω)
      rw [twoCochainEquiv_subAdjacentDiff_one, hconn, map_neg, twoCochainEquiv_connectingMap_two,
        TauCeti.LieModule.Cohomology.twoCochainEquiv_d_one, neg_eq_iff_add_eq_zero,
        add_comm] at hcm
      simpa [ω, add_comm] using hcm⟩
  map_add' φ₁ φ₂ := by ext x y <;> simp [sub_add_sub_comm]
  map_smul' c φ := by ext x y <;> simp [smul_sub]

/-- Underlying `(twoCochain, oneCochain)` pair of `rbOneToTwoCochain T S φ`. -/
@[simp] theorem rbOneToTwoCochain_coe (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S]
    (φ : LieModule.Cohomology.oneCochain R L M) :
    (rbOneToTwoCochain T S φ :
        LieModule.Cohomology.twoCochain R L M × LieModule.Cohomology.oneCochain R L M) =
      (LieModule.Cohomology.d₁₂ R L M φ, S ∘ₗ φ - φ ∘ₗ T) := rfl

/-- Discrete Rota–Baxter `2`-coboundaries `B^2_RBLie(L_T, M_S)` inside `rbTwoCocycle T S`. -/
def rbTwoCoboundary (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] :
    Submodule R (rbTwoCocycle T S) := LinearMap.range (rbOneToTwoCochain T S)

/-- Membership characterization for `RotaBaxter.rbTwoCoboundary`. -/
theorem mem_rbTwoCoboundary_iff {T : L →ₗ[R] L} {S : M →ₗ[R] M}
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] {c : rbTwoCocycle T S} :
    c ∈ rbTwoCoboundary T S ↔
      ∃ φ : LieModule.Cohomology.oneCochain R L M, rbOneToTwoCochain T S φ = c :=
  LinearMap.mem_range

/-- Discrete second Rota–Baxter Lie cohomology `H^2_{RBLie,disc}(L_T, M_S)`. -/
abbrev rbDiscSecondCohomology (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] :=
  rbTwoCocycle T S ⧸ rbTwoCoboundary T S

/-- Quotient map from discrete Rota–Baxter `2`-cocycles to discrete second cohomology. -/
def rbDiscSecondCohomologyMk (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] :
    rbTwoCocycle T S →ₗ[R] rbDiscSecondCohomology T S := (rbTwoCoboundary T S).mkQ

/-- A discrete `2`-cocycle vanishes in `rbDiscSecondCohomology` iff it is a `2`-coboundary. -/
@[simp] theorem rbDiscSecondCohomologyMk_eq_zero_iff (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] (c : rbTwoCocycle T S) :
    rbDiscSecondCohomologyMk T S c = 0 ↔
      ∃ φ : LieModule.Cohomology.oneCochain R L M, rbOneToTwoCochain T S φ = c := by
  rw [rbDiscSecondCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_rbTwoCoboundary_iff]

/-- Two discrete `2`-cocycles represent the same class iff their difference is a `2`-coboundary. -/
theorem rbDiscSecondCohomologyMk_eq_iff (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] (c₁ c₂ : rbTwoCocycle T S) :
    rbDiscSecondCohomologyMk T S c₁ = rbDiscSecondCohomologyMk T S c₂ ↔
      ∃ φ : LieModule.Cohomology.oneCochain R L M, rbOneToTwoCochain T S φ = c₁ - c₂ := by
  rw [← sub_eq_zero, ← map_sub, rbDiscSecondCohomologyMk_eq_zero_iff]

/-- Canonical `R`-linear equivalence `rbDiscSecondCohomology T S ≃ₗ[R] rbCohomology T S 2`. -/
noncomputable def rbDiscSecondCohomologyEquiv (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S] :
    rbDiscSecondCohomology T S ≃ₗ[R] rbCohomology T S 2 := by
  let e₂ : rbCochain R L M 2 ≃ₗ[R]
      (LieModule.Cohomology.twoCochain R L M × LieModule.Cohomology.oneCochain R L M) :=
    LinearEquiv.prodCongr (TauCeti.LieModule.Cohomology.twoCochainEquiv R L M)
      (TauCeti.LieModule.Cohomology.oneCochainEquiv R L M)
  have he₂_mem (p : rbCochain R L M 2) :
      p ∈ LinearMap.ker (ModuleCat.ofHom (rbDiff T S 2)).hom ↔ e₂ p ∈ rbTwoCocycle T S := by
    let p1 : L [⋀^Fin 2]→ₗ[R] M := p.1; let p2 : L [⋀^Fin 1]→ₗ[R] M := p.2
    have hf1 : (e₂ p).1 = TauCeti.LieModule.Cohomology.twoCochainEquiv R L M p1 := rfl
    have hf2 : (e₂ p).2 = TauCeti.LieModule.Cohomology.oneCochainEquiv R L M p2 := rfl
    rw [LinearMap.mem_ker, ModuleCat.hom_ofHom, rbDiff_add_two_apply,
      show (0 : rbCochain R L M 3) = ((0, 0) : (L [⋀^Fin 3]→ₗ[R] M) × (L [⋀^Fin 2]→ₗ[R] M)) from
        rfl]
    change (TauCeti.LieModule.Cohomology.d R L M 2 p1,
        subAdjacentDiff T S 1 p2 + (-1 : ℤ) ^ 2 • connectingMap T S 2 p1) = (0, 0) ↔
      e₂ p ∈ rbTwoCocycle T S
    rw [Prod.ext_iff, mem_rbTwoCocycle_iff, LieModule.Cohomology.mem_twoCocycle_iff, hf1, hf2]
    dsimp only; refine and_congr ?_ ?_
    · constructor
      · intro h; ext x y z; rw [TauCeti.LieModule.Cohomology.d₂₃_twoCochainEquiv, h]; rfl
      · intro h; ext v; have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
        rw [hv, ← TauCeti.LieModule.Cohomology.d₂₃_twoCochainEquiv, h]; rfl
    · simp only [even_two, Even.neg_pow, one_pow, one_zsmul]; constructor
      · intro h; have h' := congrArg (TauCeti.LieModule.Cohomology.twoCochainEquiv R L M) h
        simpa [twoCochainEquiv_subAdjacentDiff_one, twoCochainEquiv_connectingMap_two] using h'
      · intro h; apply (TauCeti.LieModule.Cohomology.twoCochainEquiv R L M).injective
        simpa [twoCochainEquiv_subAdjacentDiff_one, twoCochainEquiv_connectingMap_two] using h
  let eKer : LinearMap.ker (ModuleCat.ofHom (rbDiff T S 2)).hom ≃ₗ[R] rbTwoCocycle T S :=
    { toFun p := ⟨e₂ p.1, (he₂_mem p.1).mp p.2⟩
      invFun q := ⟨e₂.symm q.1, (he₂_mem (e₂.symm q.1)).mpr (by simp)⟩
      map_add' _ _ := Subtype.ext (e₂.map_add _ _)
      map_smul' _ _ := Subtype.ext (e₂.map_smul _ _)
      left_inv p := Subtype.ext (e₂.left_inv p.1)
      right_inv q := Subtype.ext (e₂.right_inv q.1) }
  let C := rbCochainComplex T S; let Sc := C.sc' 1 2 3
  let eSc : LinearMap.ker Sc.g.hom ≃ₗ[R] LinearMap.ker (ModuleCat.ofHom (rbDiff T S 2)).hom :=
    LinearEquiv.ofEq _ _ (congrArg (fun f : C.X 2 ⟶ C.X 3 ↦ LinearMap.ker f.hom)
      (CochainComplex.of_d (fun n ↦ ModuleCat.of R (rbCochain R L M n))
        (fun n ↦ ModuleCat.ofHom (rbDiff T S n)) 2))
  have hsc : Submodule.map eSc.toLinearMap (LinearMap.range Sc.moduleCatToCycles) =
      LinearMap.range ((ModuleCat.ofHom (rbDiff T S 1)).hom.codRestrict
        (LinearMap.ker (ModuleCat.ofHom (rbDiff T S 2)).hom) fun x ↦
          LinearMap.mem_ker.mpr (rbDiff_rbDiff T S 1 x)) := by
    have hf : Sc.f = ModuleCat.ofHom (rbDiff T S 1) := CochainComplex.of_d
      (fun n ↦ ModuleCat.of R (rbCochain R L M n)) (fun n ↦ ModuleCat.ofHom (rbDiff T S n)) 1
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe,
      Subtype.ext_iff, LinearMap.codRestrict_apply]
    constructor
    · rintro ⟨⟨_, _⟩, ⟨x, rfl⟩, rfl⟩; exact ⟨x, congrArg (fun f : C.X 1 ⟶ C.X 2 ↦ f x) hf.symm⟩
    · rintro ⟨x, hx⟩; refine ⟨⟨Sc.f x, LinearMap.mem_ker.mpr (Sc.zero_apply x)⟩, ⟨x, rfl⟩, ?_⟩
      exact (congrArg (fun f : C.X 1 ⟶ C.X 2 ↦ f x) hf).trans hx
  have heKer_diff (ω : L [⋀^Fin 1]→ₗ[R] M)
      (h : (ModuleCat.ofHom (rbDiff T S 1)).hom ω ∈
        LinearMap.ker (ModuleCat.ofHom (rbDiff T S 2)).hom) :
      eKer ⟨(ModuleCat.ofHom (rbDiff T S 1)).hom ω, h⟩ =
        rbOneToTwoCochain T S (TauCeti.LieModule.Cohomology.oneCochainEquiv R L M ω) := by
    refine Subtype.ext (Prod.ext (TauCeti.LieModule.Cohomology.twoCochainEquiv_d_one ω) ?_)
    ext x
    change (TauCeti.LieModule.Cohomology.oneCochainEquiv R L M (-connectingMap T S 1 ω)) x =
      S (TauCeti.LieModule.Cohomology.oneCochainEquiv R L M ω x) -
        TauCeti.LieModule.Cohomology.oneCochainEquiv R L M ω (T x)
    rw [map_neg, LinearMap.neg_apply, TauCeti.LieModule.Cohomology.oneCochainEquiv_apply,
      connectingMap_one_apply, TauCeti.LieModule.Cohomology.oneCochainEquiv_apply,
      TauCeti.LieModule.Cohomology.oneCochainEquiv_apply, neg_sub]
  have hmap : Submodule.map eKer.toLinearMap
      (LinearMap.range ((ModuleCat.ofHom (rbDiff T S 1)).hom.codRestrict
        (LinearMap.ker (ModuleCat.ofHom (rbDiff T S 2)).hom) fun x ↦
          LinearMap.mem_ker.mpr (rbDiff_rbDiff T S 1 x))) = rbTwoCoboundary T S := by
    ext c
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe, mem_rbTwoCoboundary_iff]
    constructor
    · rintro ⟨_, ⟨ω, rfl⟩, rfl⟩
      exact ⟨TauCeti.LieModule.Cohomology.oneCochainEquiv R L M ω, (heKer_diff ω _).symm⟩
    · rintro ⟨φ, rfl⟩; let ω := (TauCeti.LieModule.Cohomology.oneCochainEquiv R L M).symm φ
      refine ⟨_, ⟨ω, rfl⟩, ?_⟩
      change eKer ⟨(ModuleCat.ofHom (rbDiff T S 1)).hom ω,
          LinearMap.mem_ker.mpr (rbDiff_rbDiff T S 1 ω)⟩ = rbOneToTwoCochain T S φ
      simpa [ω] using heKer_diff ω (LinearMap.mem_ker.mpr (rbDiff_rbDiff T S 1 ω))
  let eIso := C.homologyIsoSc' 1 2 3 (by simp) (by simp) ≪≫ Sc.moduleCatHomologyIso
  exact (eIso.toLinearEquiv.trans ((Submodule.Quotient.equiv _ _ eSc hsc).trans
    (Submodule.Quotient.equiv _ _ eKer hmap))).symm

end DiscSecondCohomology

/-! ### Non-Vacuity Witnesses on `M₂(R)` -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R]

/-- The inner derivation `ad(E_{0,1})` on `M₂(R)` is a weight-zero Rota–Baxter derivation
with respect to `lowerToUpperMatrixEnd R`. -/
def matrixAdUpperDerivation : rbDerivation (lowerToUpperMatrixEnd R) (lowerToUpperMatrixEnd R) :=
  let E01 : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 1], ![0, 0]]
  ⟨LieModule.toEnd R (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R) E01, by
    rw [mem_rbDerivation_iff]; refine ⟨fun X Y ↦ ?_, fun X ↦ ?_⟩
    · simp only [LieModule.toEnd_apply_apply]
      rw [leibniz_lie, ← lie_skew Y ⁅E01, X⁆, sub_neg_eq_add, add_comm]
    · simp only [LieModule.toEnd_apply_apply]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [E01, lowerToUpperMatrixEnd_apply, LieRing.of_associative_ring_bracket,
          Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]⟩

/-- Evaluation of `matrixAdUpperDerivation R`. -/
@[simp] theorem matrixAdUpperDerivation_apply (X : Matrix (Fin 2) (Fin 2) R) :
    (matrixAdUpperDerivation R : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2) (Fin 2) R) X =
      ⁅(Matrix.of ![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) R), X⁆ := rfl

/-- Over any nontrivial commutative ring `R`, `matrixAdUpperDerivation R` is nonzero
(witnessed at `E_{1,0}`). -/
theorem matrixAdUpperDerivation_ne_zero [Nontrivial R] : matrixAdUpperDerivation R ≠ 0 := fun h ↦ by
  have h10 := congrArg (fun d : rbDerivation (lowerToUpperMatrixEnd R) (lowerToUpperMatrixEnd R) ↦
    d.1 (Matrix.of ![![0, 0], ![1, 0]]) 0 0) h
  simp [matrixAdUpperDerivation_apply, LieRing.of_associative_ring_bracket] at h10

/-- Over any nontrivial commutative ring `R`, `H^1_RBLie(M₂(R)_T, M₂(R)_T)` is nontrivial. -/
theorem nontrivial_rbCohomology_one_matrix [Nontrivial R] :
    Nontrivial (rbCohomology (lowerToUpperMatrixEnd R) (lowerToUpperMatrixEnd R) 1) := by
  have hder : Nontrivial (rbDerivation (lowerToUpperMatrixEnd R) (lowerToUpperMatrixEnd R)) :=
    ⟨⟨matrixAdUpperDerivation R, 0, matrixAdUpperDerivation_ne_zero R⟩⟩
  exact (rbDerivationEquivCohomologyOne (lowerToUpperMatrixEnd R)
    (lowerToUpperMatrixEnd R)).injective.nontrivial

/-- Over `TrivialLieModule R (M₂(R)) R` with `S = 0`, matrix trace gives a `2`-cocycle `(0, tr)`.
-/
def matrixTraceTwoCocycle :
    rbTwoCocycle (lowerToUpperMatrixEnd R)
      (0 : TrivialLieModule R (Matrix (Fin 2) (Fin 2) R) R →ₗ[R]
        TrivialLieModule R (Matrix (Fin 2) (Fin 2) R) R) :=
  ⟨(0, (TrivialLieModule.equiv R (Matrix (Fin 2) (Fin 2) R) R).symm.toLinearMap ∘ₗ
      Matrix.traceLinearMap (Fin 2) R R), by
    refine ⟨Submodule.zero_mem _, ?_⟩; rw [map_zero, add_zero]
    refine Subtype.ext (LinearMap.ext₂ fun X Y ↦ ?_)
    have htr (A B : Matrix (Fin 2) (Fin 2) R) : Matrix.trace ⁅A, B⁆ = 0 := by
      simp [LieRing.of_associative_ring_bracket, Matrix.trace_sub, Matrix.trace_mul_comm A B]
    change subAdjacentDiffOne (lowerToUpperMatrixEnd R) 0
      ((TrivialLieModule.equiv R (Matrix (Fin 2) (Fin 2) R) R).symm.toLinearMap ∘ₗ
        Matrix.traceLinearMap (Fin 2) R R) X Y = 0
    simp only [subAdjacentDiffOne_apply_apply, LinearMap.zero_apply, trivial_lie_zero,
      sub_self, zero_sub, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Matrix.traceLinearMap_apply, Matrix.trace_add]
    rw [htr (lowerToUpperMatrixEnd R X) Y, htr X (lowerToUpperMatrixEnd R Y), add_zero, map_zero,
      neg_zero]⟩

/-- Evaluation of the second component of `matrixTraceTwoCocycle R`. -/
@[simp] theorem matrixTraceTwoCocycle_snd_apply (X : Matrix (Fin 2) (Fin 2) R) :
    TrivialLieModule.equiv R (Matrix (Fin 2) (Fin 2) R) R ((matrixTraceTwoCocycle R).1.2 X) =
      Matrix.trace X :=
  (TrivialLieModule.equiv R (Matrix (Fin 2) (Fin 2) R) R).apply_symm_apply (Matrix.trace X)

/-- Over any nontrivial commutative ring `R`, `(0, tr)` is not a discrete Rota–Baxter
`2`-coboundary (witnessed at `E_{0,0}`). -/
theorem matrixTraceTwoCocycle_not_mem_rbTwoCoboundary [Nontrivial R] :
    matrixTraceTwoCocycle R ∉ rbTwoCoboundary (lowerToUpperMatrixEnd R)
      (0 : TrivialLieModule R (Matrix (Fin 2) (Fin 2) R) R →ₗ[R]
        TrivialLieModule R (Matrix (Fin 2) (Fin 2) R) R) := by
  rintro ⟨φ, hφ⟩
  have hsnd := congrArg (fun c : rbTwoCocycle (lowerToUpperMatrixEnd R)
      (0 : TrivialLieModule R (Matrix (Fin 2) (Fin 2) R) R →ₗ[R]
        TrivialLieModule R (Matrix (Fin 2) (Fin 2) R) R) ↦
    TrivialLieModule.equiv R (Matrix (Fin 2) (Fin 2) R) R
      (c.1.2 (Matrix.of ![![1, 0], ![0, 0]]))) hφ
  have hzero : lowerToUpperMatrixEnd R (Matrix.of ![![1, 0], ![0, 0]]) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lowerToUpperMatrixEnd_apply]
  simp only [rbOneToTwoCochain_coe, LinearMap.zero_comp, zero_sub, LinearMap.neg_apply,
    LinearMap.comp_apply, hzero, map_zero, neg_zero, matrixTraceTwoCocycle_snd_apply,
    Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, add_zero] at hsnd
  exact one_ne_zero hsnd.symm

/-- Over any nontrivial commutative ring `R`, discrete second Rota–Baxter Lie cohomology
`H^2_{RBLie,disc}(M₂(R)_T, R_0)` is nontrivial. -/
theorem nontrivial_rbDiscSecondCohomology_matrix [Nontrivial R] :
    Nontrivial (rbDiscSecondCohomology (lowerToUpperMatrixEnd R)
      (0 : TrivialLieModule R (Matrix (Fin 2) (Fin 2) R) R →ₗ[R]
        TrivialLieModule R (Matrix (Fin 2) (Fin 2) R) R)) := by
  refine ⟨⟨rbDiscSecondCohomologyMk _ _ (matrixTraceTwoCocycle R), 0, fun h ↦ ?_⟩⟩
  rw [rbDiscSecondCohomologyMk_eq_zero_iff] at h
  exact matrixTraceTwoCocycle_not_mem_rbTwoCoboundary R h

/-- Over any nontrivial commutative ring `R`, `H^2_RBLie(M₂(R)_T, R_0)` is nontrivial. -/
theorem nontrivial_rbCohomology_two_matrix [Nontrivial R] :
    Nontrivial (rbCohomology (lowerToUpperMatrixEnd R)
      (0 : TrivialLieModule R (Matrix (Fin 2) (Fin 2) R) R →ₗ[R]
        TrivialLieModule R (Matrix (Fin 2) (Fin 2) R) R) 2) := by
  have hdisc := nontrivial_rbDiscSecondCohomology_matrix R
  exact (rbDiscSecondCohomologyEquiv (lowerToUpperMatrixEnd R)
    (0 : TrivialLieModule R (Matrix (Fin 2) (Fin 2) R) R →ₗ[R]
      TrivialLieModule R (Matrix (Fin 2) (Fin 2) R) R)).injective.nontrivial

end Witnesses

end RotaBaxter

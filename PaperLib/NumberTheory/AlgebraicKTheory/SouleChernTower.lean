module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.ZMod

/-!
# Higher Mod-$p^m$ Chern Towers, $p$-Adic Nakayama Lifting, and Factorial Normalization

This module develops the algebraic foundations of compatible mod-$p^m$ higher étale Chern class
towers on odd algebraic $K$-groups, topological $p$-adic Nakayama surjectivity and equal-rank
isomorphism lifting, Adams weight eigenspace filtering, and signed factorial Chern-character
normalization, following C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et
cohomologie étale*, Invent. Math. **55** (1979), 251--295, and W. G. Dwyer and E. M. Friedlander,
*Algebraic and étale $K$-theory*, Trans. Amer. Math. Soc. **292** (1985), 247--280, under standard
Lean axioms.

## Main declarations

* `NumberTheory.AlgebraicKTheory.SouleChernTower.ChernLevelTower`: compatible inverse towers of
  additive group homomorphisms `K →+ (Fin d → ZMod (p ^ m))` commuting with canonical mod-$p^m$
  projections, equipped with `AddCommGroup` and `ℤ_[p]`-module structures, contravariant pullback,
  assembled $p$-adic homomorphism `completedChernMap : K →+ (Fin d → ℤ_[p])`, universal recovery
  `toZModPow_completedChernMap`, additive equivalence `chernTowerEquivPadicHom`, and $\mathbb{Z}_p$
  lattice extension `completedLinearMap`.
* `NumberTheory.AlgebraicKTheory.SouleChernTower.modPLinearMap` and
  `NumberTheory.AlgebraicKTheory.SouleChernTower.modPowLinearMap`: finite-level mod-$p$ and
  mod-$p^m$ reductions of finitely generated free `ℤ_[p]`-linear maps, inductive $p^m$-adic
  approximation `exists_approx_step_of_surjective_modP`, explicit `ℤ_[p]`-linear right-inverse
  section `nakayamaSectionMap`, three-way topological Nakayama surjectivity equivalences
  `surjective_iff_surjective_modPLinearMap` and `surjective_iff_forall_surjective_modPowLinearMap`,
  and equal-rank `ℤ_[p]`-linear isomorphism `nakayamaLinearEquiv`.
* `NumberTheory.AlgebraicKTheory.SouleChernTower.AdamsChernTower`,
  `NumberTheory.AlgebraicKTheory.SouleChernTower.souleFactorialFactor`, and
  `NumberTheory.AlgebraicKTheory.SouleChernTower.IntegralChernCharacter`: Adams-equivariant Chern
  towers, rational and primitive-root finite-level annihilation of non-weight-$i$ eigenspaces
  (`isUnit_adamsDiff_iff_zmod_pow_ne`), exact $p$-adic unit criterion
  `isUnit_souleFactorialFactor_padicInt_iff` ($i \le p$), canonical small-weight character
  `integralChernCharacterOfLePrime`, and general $(i - 1)!$ cokernel annihilation
  `cokernel_annihilated_by_factorial`.
* Concrete non-diagonal $3$-adic and $5$-adic ground producers (`souleShearTowerMod3`,
  `souleNonUnimodularTowerMod5`, `adamsMixedTowerMod3Weight2`, `adamsMixedTowerMod5Weight3`,
  `integralChernCharMod3Weight2`, `integralChernCharMod3Weight3`, `integralChernCharMod5Weight4`)
  and sharpness counterexamples (`not_surjective_souleFactorialScale_p3_i4`,
  `no_integralChernCharacter_idTower_p3_i4`, `sharpness_modP_surjectivity_dwyer_friedlander`,
  `not_isUnit_adamsDiff_congruent_weights_p3`).
-/

@[expose] public section

namespace NumberTheory.AlgebraicKTheory.SouleChernTower

open scoped BigOperators Matrix

noncomputable section

/-! ### Section 1: Compatible Mod-$p^m$ Chern Towers and the Assembled $p$-Adic Map -/

/-- A compatible inverse tower of additive homomorphisms `K →+ (Fin d → ZMod (p ^ m))` commuting
with canonical projections `ZMod (p ^ m') →+* ZMod (p ^ m)` for all `m ≤ m'`. -/
@[scoped ext]
structure ChernLevelTower (K : Type*) [AddCommGroup K] (p d : ℕ) where
  /-- The finite-level higher Chern homomorphism modulo `p ^ m`. -/
  chernMod : ∀ m : ℕ, K →+ (Fin d → ZMod (p ^ m))
  /-- Compatibility of finite-level maps along canonical reduction from `p ^ m'` to `p ^ m`. -/
  compat_le : ∀ {m m' : ℕ} (hle : m ≤ m') (x : K) (j : Fin d),
    ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m)) (chernMod m' x j) = chernMod m x j

namespace ChernLevelTower

section AlgebraicStructure
variable {K K' : Type*} [AddCommGroup K] [AddCommGroup K'] {p d : ℕ}

/-- At level `m = 0`, every mod-`p^0` Chern coordinate vanishes in `ZMod 1`. -/
@[scoped simp]
theorem chernMod_zero (T : ChernLevelTower K p d) (x : K) (j : Fin d) :
    T.chernMod 0 x j = 0 := by
  have hsub : Subsingleton (ZMod (p ^ 0)) := by
    rw [pow_zero]
    infer_instance
  exact Subsingleton.elim _ _

/-- One-step compatibility from level `m + 1` to level `m`. -/
theorem compat_succ (T : ChernLevelTower K p d) (m : ℕ) (x : K) (j : Fin d) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) (T.chernMod (m + 1) x j) =
      T.chernMod m x j :=
  T.compat_le (Nat.le_succ m) x j

/-- Additive commutative group structure on `ChernLevelTower K p d`. -/
scoped instance instAddCommGroup : AddCommGroup (ChernLevelTower K p d) where
  add T₁ T₂ :=
    { chernMod := fun m ↦ T₁.chernMod m + T₂.chernMod m
      compat_le := fun hle x j ↦ by
        simp only [AddMonoidHom.add_apply, Pi.add_apply, map_add,
          T₁.compat_le hle, T₂.compat_le hle] }
  add_assoc a b c :=
    ChernLevelTower.ext (funext fun _ ↦ AddMonoidHom.ext fun _ ↦ funext fun _ ↦ add_assoc _ _ _)
  zero := { chernMod := fun _ ↦ 0, compat_le := fun _ _ _ ↦ by simp }
  zero_add a :=
    ChernLevelTower.ext (funext fun _ ↦ AddMonoidHom.ext fun _ ↦ funext fun _ ↦ zero_add _)
  add_zero a :=
    ChernLevelTower.ext (funext fun _ ↦ AddMonoidHom.ext fun _ ↦ funext fun _ ↦ add_zero _)
  nsmul n a :=
    { chernMod := fun m ↦ n • a.chernMod m
      compat_le := fun hle x j ↦ by
        simp only [AddMonoidHom.nsmul_apply, Pi.smul_apply, map_nsmul, a.compat_le hle] }
  nsmul_zero a :=
    ChernLevelTower.ext (funext fun _ ↦ AddMonoidHom.ext fun _ ↦ funext fun _ ↦ zero_nsmul _)
  nsmul_succ n a :=
    ChernLevelTower.ext (funext fun _ ↦ AddMonoidHom.ext fun _ ↦ funext fun _ ↦ succ_nsmul _ _)
  neg T :=
    { chernMod := fun m ↦ -T.chernMod m
      compat_le := fun hle x j ↦ by
        simp only [AddMonoidHom.neg_apply, Pi.neg_apply, map_neg, T.compat_le hle] }
  sub T₁ T₂ :=
    { chernMod := fun m ↦ T₁.chernMod m - T₂.chernMod m
      compat_le := fun hle x j ↦ by
        simp only [AddMonoidHom.sub_apply, Pi.sub_apply, map_sub,
          T₁.compat_le hle, T₂.compat_le hle] }
  sub_eq_add_neg a b :=
    ChernLevelTower.ext (funext fun _ ↦ AddMonoidHom.ext fun _ ↦ funext fun _ ↦ sub_eq_add_neg _ _)
  zsmul n a :=
    { chernMod := fun m ↦ n • a.chernMod m
      compat_le := fun hle x j ↦ by
        simp only [AddMonoidHom.zsmul_apply, Pi.smul_apply, map_zsmul, a.compat_le hle] }
  zsmul_zero' a :=
    ChernLevelTower.ext (funext fun _ ↦ AddMonoidHom.ext fun _ ↦ funext fun _ ↦ zero_zsmul _)
  zsmul_succ' n a := ChernLevelTower.ext
    (funext fun _ ↦ AddMonoidHom.ext fun _ ↦ funext fun _ ↦ SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := ChernLevelTower.ext
    (funext fun _ ↦ AddMonoidHom.ext fun _ ↦ funext fun _ ↦ SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel a :=
    ChernLevelTower.ext (funext fun _ ↦ AddMonoidHom.ext fun _ ↦ funext fun _ ↦ neg_add_cancel _)
  add_comm a b :=
    ChernLevelTower.ext (funext fun _ ↦ AddMonoidHom.ext fun _ ↦ funext fun _ ↦ add_comm _ _)

@[scoped simp]
theorem zero_chernMod (m : ℕ) (x : K) (j : Fin d) :
    (0 : ChernLevelTower K p d).chernMod m x j = 0 := rfl

@[scoped simp]
theorem add_chernMod (T₁ T₂ : ChernLevelTower K p d) (m : ℕ) (x : K) (j : Fin d) :
    (T₁ + T₂).chernMod m x j = T₁.chernMod m x j + T₂.chernMod m x j := rfl

@[scoped simp]
theorem neg_chernMod (T : ChernLevelTower K p d) (m : ℕ) (x : K) (j : Fin d) :
    (-T).chernMod m x j = -T.chernMod m x j := rfl

@[scoped simp]
theorem sub_chernMod (T₁ T₂ : ChernLevelTower K p d) (m : ℕ) (x : K) (j : Fin d) :
    (T₁ - T₂).chernMod m x j = T₁.chernMod m x j - T₂.chernMod m x j := rfl

/-- Contravariant pullback of a mod-`p^m` Chern level tower along `f : K' →+ K`. -/
def compAddMonoidHom (T : ChernLevelTower K p d) (f : K' →+ K) : ChernLevelTower K' p d where
  chernMod m := (T.chernMod m).comp f
  compat_le hle x j := T.compat_le hle (f x) j

@[scoped simp]
theorem compAddMonoidHom_chernMod
    (T : ChernLevelTower K p d) (f : K' →+ K) (m : ℕ) (x : K') (j : Fin d) :
    (T.compAddMonoidHom f).chernMod m x j = T.chernMod m (f x) j := rfl

end AlgebraicStructure

section CompletedMap
variable {K : Type*} [AddCommGroup K] {p d : ℕ} [Fact p.Prime]

/-- The canonical integer lifts of adjacent level Chern coordinates are congruent modulo `p ^ m`. -/
theorem pow_dvd_val_sub_succ (T : ChernLevelTower K p d) (m : ℕ) (x : K) (j : Fin d) :
    (p : ℤ) ^ m ∣ ((T.chernMod (m + 1) x j).val : ℤ) - ((T.chernMod m x j).val : ℤ) := by
  rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
    Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ← T.compat_succ m x j,
    ZMod.castHom_apply, ZMod.natCast_val, sub_self]

/-- Scalar action of `ℤ_[p]` on `ChernLevelTower K p d` via `PadicInt.toZModPow m`. -/
scoped instance instSMulPadicInt : SMul ℤ_[p] (ChernLevelTower K p d) where
  smul c T :=
    { chernMod := fun m ↦
        { toFun := fun x j ↦ PadicInt.toZModPow m c * T.chernMod m x j
          map_zero' := funext fun _ ↦ by simp
          map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add] }
      compat_le := fun {m m'} hle x j ↦ by
        change ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))
          (PadicInt.toZModPow m' c * T.chernMod m' x j) =
            PadicInt.toZModPow m c * T.chernMod m x j
        rw [map_mul, T.compat_le hle]
        have hcast := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m m' hle) c
        simpa only [RingHom.comp_apply] using congrArg (· * T.chernMod m x j) hcast }

@[scoped simp]
theorem smul_chernMod (c : ℤ_[p]) (T : ChernLevelTower K p d) (m : ℕ) (x : K) (j : Fin d) :
    (c • T).chernMod m x j = PadicInt.toZModPow m c * T.chernMod m x j := rfl

/-- `ℤ_[p]`-module structure on `ChernLevelTower K p d` via levelwise `PadicInt.toZModPow m`. -/
scoped instance instModulePadicInt : Module ℤ_[p] (ChernLevelTower K p d) where
  one_smul T := ChernLevelTower.ext (funext fun m ↦ AddMonoidHom.ext fun x ↦ funext fun j ↦ by
    rw [smul_chernMod, map_one, one_mul])
  mul_smul c₁ c₂ T := ChernLevelTower.ext (funext fun m ↦ AddMonoidHom.ext fun x ↦ funext fun j ↦ by
    rw [smul_chernMod, smul_chernMod, smul_chernMod, map_mul, mul_assoc])
  smul_zero c := ChernLevelTower.ext (funext fun m ↦ AddMonoidHom.ext fun x ↦ funext fun j ↦ by
    rw [smul_chernMod, zero_chernMod, mul_zero])
  smul_add c T₁ T₂ := ChernLevelTower.ext (funext fun m ↦ AddMonoidHom.ext fun x ↦ funext fun j ↦ by
    rw [smul_chernMod, add_chernMod, add_chernMod, smul_chernMod, smul_chernMod, mul_add])
  add_smul c₁ c₂ T := ChernLevelTower.ext (funext fun m ↦ AddMonoidHom.ext fun x ↦ funext fun j ↦ by
    rw [smul_chernMod, add_chernMod, smul_chernMod, smul_chernMod, map_add, add_mul])
  zero_smul T := ChernLevelTower.ext (funext fun m ↦ AddMonoidHom.ext fun x ↦ funext fun j ↦ by
    rw [smul_chernMod, zero_chernMod, map_zero, zero_mul])

private theorem toZModPow_ofIntSeq_tower
    (T : ChernLevelTower K p d) (j : Fin d) (x : K) (m : ℕ) :
    PadicInt.toZModPow m
      (PadicInt.ofIntSeq (fun n ↦ ((T.chernMod n x j).val : ℤ))
        (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n ↦ ((T.chernMod n x j).val : ℤ)) p
          (fun n ↦ T.pow_dvd_val_sub_succ n x j))) = T.chernMod m x j := by
  have h := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub
    (fun n ↦ ((T.chernMod n x j).val : ℤ)) p (fun n ↦ T.pow_dvd_val_sub_succ n x j) m
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  exact h

/-- The `j`-th coordinate `p`-adic homomorphism `K →+ ℤ_[p]` assembled as the projective limit of
`T.chernMod m · j` over all `m : ℕ`. -/
def completedCoord (T : ChernLevelTower K p d) (j : Fin d) : K →+ ℤ_[p] where
  toFun x :=
    PadicInt.ofIntSeq (fun n ↦ ((T.chernMod n x j).val : ℤ))
      (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n ↦ ((T.chernMod n x j).val : ℤ)) p
        (fun n ↦ T.pow_dvd_val_sub_succ n x j))
  map_zero' := PadicInt.ext_of_toZModPow.mp fun m ↦ by
    rw [T.toZModPow_ofIntSeq_tower j 0 m, map_zero, Pi.zero_apply, map_zero]
  map_add' x y := PadicInt.ext_of_toZModPow.mp fun m ↦ by
    rw [T.toZModPow_ofIntSeq_tower j (x + y) m, map_add, Pi.add_apply, map_add,
      T.toZModPow_ofIntSeq_tower j x m, T.toZModPow_ofIntSeq_tower j y m]

/-- The assembled `p`-adic higher Chern homomorphism `K →+ (Fin d → ℤ_[p])` induced by a compatible
tower of mod-`p^m` Chern homomorphisms. -/
def completedChernMap (T : ChernLevelTower K p d) : K →+ (Fin d → ℤ_[p]) where
  toFun x j := T.completedCoord j x
  map_zero' := funext fun j ↦ map_zero (T.completedCoord j)
  map_add' x y := funext fun j ↦ map_add (T.completedCoord j) x y

@[scoped simp]
theorem completedChernMap_apply_eq_completedCoord
    (T : ChernLevelTower K p d) (x : K) (j : Fin d) :
    T.completedChernMap x j = T.completedCoord j x := rfl

/-- Exact mod-`p^m` recovery: reducing the assembled `p`-adic Chern map modulo `p ^ m` recovers
`T.chernMod m` at every level `m` and coordinate `j`. -/
@[scoped simp]
theorem toZModPow_completedChernMap
    (T : ChernLevelTower K p d) (m : ℕ) (x : K) (j : Fin d) :
    PadicInt.toZModPow m (T.completedChernMap x j) = T.chernMod m x j :=
  T.toZModPow_ofIntSeq_tower j x m

private theorem toZMod_eq_castHom_toZModPow_one (z : ℤ_[p]) :
    PadicInt.toZMod z =
      ZMod.castHom (show p ∣ p ^ 1 by simp) (ZMod p) (PadicInt.toZModPow 1 z) := by
  let cast1 : ZMod (p ^ 1) →+* ZMod p := ZMod.castHom (show p ∣ p ^ 1 by simp) (ZMod p)
  have hbij : Function.Bijective cast1 := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨ZMod.ringHom_surjective cast1, ?_⟩
    simp [ZMod.card]
  have hker : RingHom.ker (PadicInt.toZMod (p := p)) =
      RingHom.ker (cast1.comp (PadicInt.toZModPow 1)) := by
    ext w
    have h1 : w ∈ RingHom.ker (PadicInt.toZMod (p := p)) ↔
        w ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        PadicInt.ker_toZModPow, pow_one]
    rw [RingHom.mem_ker, RingHom.mem_ker] at h1
    rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply, h1]
    exact ⟨fun hw ↦ by simp [hw], fun hw ↦ hbij.injective (by simpa using hw)⟩
  exact RingHom.congr_fun (ZMod.ringHom_eq_of_ker_eq _ _ hker) z

/-- Specialization to mod-`p` reduction via level `m = 1`. -/
theorem toZMod_completedChernMap (T : ChernLevelTower K p d) (x : K) (j : Fin d) :
    PadicInt.toZMod (T.completedChernMap x j) =
      ZMod.castHom (show p ∣ p ^ 1 by simp) (ZMod p) (T.chernMod 1 x j) := by
  rw [toZMod_eq_castHom_toZModPow_one, T.toZModPow_completedChernMap 1 x j]

/-- Uniqueness of the assembled `p`-adic Chern map: any additive homomorphism
`g : K →+ (Fin d → ℤ_[p])` matching `T.chernMod m` modulo `p ^ m` for every `m` equals
`T.completedChernMap`. -/
theorem completedChernMap_unique
    (T : ChernLevelTower K p d) (g : K →+ (Fin d → ℤ_[p]))
    (hg : ∀ (m : ℕ) (x : K) (j : Fin d), PadicInt.toZModPow m (g x j) = T.chernMod m x j) :
    g = T.completedChernMap := by
  ext x : 1
  funext j
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  rw [hg m x j, T.toZModPow_completedChernMap m x j]

/-- An element `x : K` lies in the kernel of the assembled `p`-adic Chern map if and only if it lies
in the kernel of every finite-level map `T.chernMod m`. -/
theorem mem_ker_completedChernMap_iff (T : ChernLevelTower K p d) (x : K) :
    x ∈ T.completedChernMap.ker ↔ ∀ m : ℕ, x ∈ (T.chernMod m).ker := by
  rw [AddMonoidHom.mem_ker]
  refine ⟨fun hx m ↦ ?_, fun hall ↦ funext fun j ↦ PadicInt.ext_of_toZModPow.mp fun m ↦ ?_⟩
  · rw [AddMonoidHom.mem_ker]
    funext j
    rw [← T.toZModPow_completedChernMap m x j, hx, Pi.zero_apply, Pi.zero_apply, map_zero]
  · have hm := hall m
    rw [AddMonoidHom.mem_ker] at hm
    rw [T.toZModPow_completedChernMap m x j, hm, Pi.zero_apply, Pi.zero_apply, map_zero]

/-- For a finitely generated free abelian lattice `Fin r → ℤ`, the canonical `ℤ_[p]`-linear
completion `(Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])` extending `T.completedChernMap`. -/
def completedLinearMap {r : ℕ} (T : ChernLevelTower (Fin r → ℤ) p d) :
    (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p]) :=
  Matrix.mulVecLin (Matrix.of fun (j : Fin d) (a : Fin r) ↦ T.completedChernMap (Pi.single a 1) j)

/-- On the integral lattice `Fin r → ℤ`, `T.completedLinearMap` agrees identically with
`T.completedChernMap`. -/
@[scoped simp]
theorem completedLinearMap_intVec
    {r : ℕ} (T : ChernLevelTower (Fin r → ℤ) p d) (v : Fin r → ℤ) :
    T.completedLinearMap (fun a ↦ (v a : ℤ_[p])) = T.completedChernMap v := by
  have hv : v = ∑ a : Fin r, v a • Pi.single a (1 : ℤ) := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply]
  funext j
  rw [completedLinearMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  conv_rhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.of_apply, map_zsmul, Pi.smul_apply, zsmul_eq_mul, mul_comm]

end CompletedMap
end ChernLevelTower
open scoped ChernLevelTower

/-- Canonical mod-`p^m` Chern level tower induced by reducing any `p`-adic homomorphism
`g : K →+ (Fin d → ℤ_[p])` modulo `p ^ m` at each level. -/
def towerOfPadicHom {K : Type*} [AddCommGroup K] (p d : ℕ) [Fact p.Prime]
    (g : K →+ (Fin d → ℤ_[p])) : ChernLevelTower K p d where
  chernMod m :=
    { toFun := fun x j ↦ PadicInt.toZModPow m (g x j)
      map_zero' := funext fun _ ↦ by simp
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp }
  compat_le {m m'} hle x j := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have h := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m m' hle) (g x j)
    simpa only [RingHom.comp_apply] using h

@[scoped simp]
theorem towerOfPadicHom_chernMod {K : Type*} [AddCommGroup K] (p d : ℕ) [Fact p.Prime]
    (g : K →+ (Fin d → ℤ_[p])) (m : ℕ) (x : K) (j : Fin d) :
    (towerOfPadicHom p d g).chernMod m x j = PadicInt.toZModPow m (g x j) := rfl

/-- Additive isomorphism identifying compatible mod-`p^m` Chern level towers on `K` with additive
homomorphisms `K →+ (Fin d → ℤ_[p])`. -/
def chernTowerEquivPadicHom (K : Type*) [AddCommGroup K] (p d : ℕ) [Fact p.Prime] :
    ChernLevelTower K p d ≃+ (K →+ (Fin d → ℤ_[p])) where
  toFun T := T.completedChernMap
  invFun g := towerOfPadicHom p d g
  left_inv T := ChernLevelTower.ext (funext fun m ↦ AddMonoidHom.ext fun x ↦
    funext fun j ↦ T.toZModPow_completedChernMap m x j)
  right_inv g := (ChernLevelTower.completedChernMap_unique (towerOfPadicHom p d g) g
    fun _ _ _ ↦ rfl).symm
  map_add' T₁ T₂ := by
    symm
    apply ChernLevelTower.completedChernMap_unique (T₁ + T₂)
      (T₁.completedChernMap + T₂.completedChernMap)
    intro m x j
    simp only [AddMonoidHom.add_apply, Pi.add_apply, map_add, ChernLevelTower.add_chernMod,
      T₁.toZModPow_completedChernMap, T₂.toZModPow_completedChernMap]

@[scoped simp]
theorem chernTowerEquivPadicHom_apply
    {K : Type*} [AddCommGroup K] {p d : ℕ} [Fact p.Prime] (T : ChernLevelTower K p d) :
    chernTowerEquivPadicHom K p d T = T.completedChernMap := rfl

@[scoped simp]
theorem chernTowerEquivPadicHom_symm_apply
    {K : Type*} [AddCommGroup K] {p d : ℕ} [Fact p.Prime] (g : K →+ (Fin d → ℤ_[p])) :
    (chernTowerEquivPadicHom K p d).symm g = towerOfPadicHom p d g := rfl

/-! ### Section 2: Topological Nakayama Surjectivity and Equal-Rank Isomorphism -/

/-- Coordinatewise mod-`p` reduction `(Fin d → ℤ_[p]) →+ (Fin d → ZMod p)`. -/
def reduceVecModP (p d : ℕ) [Fact p.Prime] : (Fin d → ℤ_[p]) →+ (Fin d → ZMod p) where
  toFun v j := PadicInt.toZMod (v j)
  map_zero' := funext fun _ ↦ by simp
  map_add' _ _ := funext fun _ ↦ by simp

@[scoped simp]
theorem reduceVecModP_apply {p d : ℕ} [Fact p.Prime] (v : Fin d → ℤ_[p]) (j : Fin d) :
    reduceVecModP p d v j = PadicInt.toZMod (v j) := rfl

/-- Coordinatewise mod-`p^m` reduction `(Fin d → ℤ_[p]) →+ (Fin d → ZMod (p ^ m))`. -/
def reduceVecPow (p d m : ℕ) [Fact p.Prime] : (Fin d → ℤ_[p]) →+ (Fin d → ZMod (p ^ m)) where
  toFun v j := PadicInt.toZModPow m (v j)
  map_zero' := funext fun _ ↦ by simp
  map_add' _ _ := funext fun _ ↦ by simp

@[scoped simp]
theorem reduceVecPow_apply {p d : ℕ} [Fact p.Prime] (m : ℕ) (v : Fin d → ℤ_[p]) (j : Fin d) :
    reduceVecPow p d m v j = PadicInt.toZModPow m (v j) := rfl

/-- Coordinatewise mod-`p` reduction from `Fin d → ℤ_[p]` onto `Fin d → ZMod p` is surjective. -/
theorem surjective_reduceVecModP (p d : ℕ) [Fact p.Prime] :
    Function.Surjective (reduceVecModP p d) :=
  fun w ↦ ⟨fun j ↦ ((w j).val : ℤ_[p]), funext fun j ↦ by simp⟩

/-- Coordinatewise mod-`p^m` reduction from `Fin d → ℤ_[p]` onto `Fin d → ZMod (p ^ m)` is
surjective. -/
theorem surjective_reduceVecPow (p d m : ℕ) [Fact p.Prime] :
    Function.Surjective (reduceVecPow p d m) :=
  fun w ↦ ⟨fun j ↦ ((w j).val : ℤ_[p]), funext fun j ↦ by simp⟩

section NakayamaSurjectivity
variable {p r d : ℕ} [hp : Fact p.Prime]

/-- The `d × r` standard-basis matrix `A_{j, a} = Φ (Pi.single a 1) j` of a `ℤ_[p]`-linear map
`Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])`. -/
def padicMatrixOfLinear (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) :
    Matrix (Fin d) (Fin r) ℤ_[p] :=
  Matrix.of fun j a ↦ Φ (Pi.single a 1) j

@[scoped simp]
theorem padicMatrixOfLinear_apply
    (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) (j : Fin d) (a : Fin r) :
    padicMatrixOfLinear Φ j a = Φ (Pi.single a 1) j := rfl

/-- Multiplying by `padicMatrixOfLinear Φ` recovers the `ℤ_[p]`-linear map `Φ`. -/
@[scoped simp]
theorem mulVecLin_padicMatrixOfLinear (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) :
    Matrix.mulVecLin (padicMatrixOfLinear Φ) = Φ := by
  apply LinearMap.ext
  intro v
  funext j
  have hv : v = ∑ a : Fin r, v a • Pi.single a (1 : ℤ_[p]) := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, padicMatrixOfLinear_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The mod-`p` reduced linear map `(Fin r → ZMod p) →ₗ[ZMod p] (Fin d → ZMod p)` induced by
entrywise reduction of `padicMatrixOfLinear Φ`. -/
def modPLinearMap (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) :
    (Fin r → ZMod p) →ₗ[ZMod p] (Fin d → ZMod p) :=
  Matrix.mulVecLin ((padicMatrixOfLinear Φ).map (PadicInt.toZMod (p := p)))

/-- The mod-`p^m` reduced linear map
`(Fin r → ZMod (p ^ m)) →ₗ[ZMod (p ^ m)] (Fin d → ZMod (p ^ m))` induced by entrywise reduction of
`padicMatrixOfLinear Φ`. -/
def modPowLinearMap (m : ℕ) (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) :
    (Fin r → ZMod (p ^ m)) →ₗ[ZMod (p ^ m)] (Fin d → ZMod (p ^ m)) :=
  Matrix.mulVecLin ((padicMatrixOfLinear Φ).map (PadicInt.toZModPow (p := p) m))

/-- Intertwining of `Φ` and `modPLinearMap Φ` along `reduceVecModP`. -/
@[scoped simp]
theorem modPLinearMap_reduceVecModP
    (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) (v : Fin r → ℤ_[p]) :
    modPLinearMap Φ (reduceVecModP p r v) = reduceVecModP p d (Φ v) := by
  have hv := congrFun (congrArg (fun L ↦ L v) (mulVecLin_padicMatrixOfLinear Φ))
  funext j
  rw [reduceVecModP_apply, ← hv j]
  simp only [modPLinearMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    reduceVecModP_apply, map_sum, map_mul]

/-- Intertwining of `Φ` and `modPowLinearMap m Φ` along `reduceVecPow`. -/
@[scoped simp]
theorem modPowLinearMap_reduceVecPow
    (m : ℕ) (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) (v : Fin r → ℤ_[p]) :
    modPowLinearMap m Φ (reduceVecPow p r m v) = reduceVecPow p d m (Φ v) := by
  have hv := congrFun (congrArg (fun L ↦ L v) (mulVecLin_padicMatrixOfLinear Φ))
  funext j
  rw [reduceVecPow_apply, ← hv j]
  simp only [modPowLinearMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    reduceVecPow_apply, map_sum, map_mul]

/-- A `p`-adic integer `z : ℤ_[p]` is a unit if and only if its mod-`p` residue is non-zero. -/
theorem isUnit_padicInt_iff_toZMod_ne_zero {z : ℤ_[p]} :
    IsUnit z ↔ PadicInt.toZMod z ≠ 0 := by
  rw [← not_iff_not, Classical.not_not, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

/-- If the mod-`p` reduction of `Φ` is surjective, the target rank is at most the source rank. -/
theorem rank_le_of_surjective_modPLinearMap
    {Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])}
    (hsurj : Function.Surjective (modPLinearMap Φ)) : d ≤ r := by
  have hcard : Fintype.card (Fin d → ZMod p) ≤ Fintype.card (Fin r → ZMod p) :=
    Fintype.card_le_of_surjective (modPLinearMap Φ) hsurj
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hcard

/-- Inductive `p^m`-adic Newton--Nakayama approximation step: any mod-`p^m` approximate solution `x`
to `Φ x = y` refines by a `p^m • δ` correction to a mod-`p^(m + 1)` approximate solution whenever
`modPLinearMap Φ` is surjective. -/
theorem exists_approx_step_of_surjective_modP
    {Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])}
    (hsurj : Function.Surjective (modPLinearMap Φ)) (y : Fin d → ℤ_[p]) (m : ℕ)
    (x : Fin r → ℤ_[p]) (hx : ∀ j : Fin d, (p : ℤ_[p]) ^ m ∣ Φ x j - y j) :
    ∃ δ : Fin r → ℤ_[p],
      ∀ j : Fin d, (p : ℤ_[p]) ^ (m + 1) ∣ Φ (x + (p : ℤ_[p]) ^ m • δ) j - y j := by
  have hr : ∀ j : Fin d, ∃ q : ℤ_[p], y j - Φ x j = (p : ℤ_[p]) ^ m * q := fun j ↦ by
    obtain ⟨q, hq⟩ := hx j
    exact ⟨-q, by rw [mul_neg, ← hq, neg_sub]⟩
  choose rVec hrVec using hr
  obtain ⟨u, hu⟩ := hsurj (reduceVecModP p d rVec)
  obtain ⟨δ, rfl⟩ := surjective_reduceVecModP p r u
  refine ⟨δ, fun j ↦ ?_⟩
  rw [modPLinearMap_reduceVecModP] at hu
  have huj := congrFun hu j
  simp only [reduceVecModP_apply] at huj
  have hmem : Φ δ j - rVec j ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, huj, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  have hcalc : Φ (x + (p : ℤ_[p]) ^ m • δ) j - y j = (p : ℤ_[p]) ^ m * (Φ δ j - rVec j) := by
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hyj := hrVec j
    linear_combination -hyj
  rw [hcalc, hc, pow_succ, mul_assoc]

/-- By inductive `p^m`-adic approximation, surjectivity of `modPLinearMap Φ` implies surjectivity
of `modPowLinearMap m Φ` for every finite level `m : ℕ`. -/
theorem surjective_modPowLinearMap_of_surjective_modP
    {Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])}
    (hsurj : Function.Surjective (modPLinearMap Φ)) (m : ℕ) :
    Function.Surjective (modPowLinearMap m Φ) := by
  intro w
  obtain ⟨y, rfl⟩ := surjective_reduceVecPow p d m w
  have hex : ∃ x : Fin r → ℤ_[p], ∀ j : Fin d, (p : ℤ_[p]) ^ m ∣ Φ x j - y j := by
    induction m with
    | zero => exact ⟨0, fun j ↦ by simp⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨δ, hδ⟩ := exists_approx_step_of_surjective_modP hsurj y n x hx
      exact ⟨x + (p : ℤ_[p]) ^ n • δ, hδ⟩
  obtain ⟨x, hx⟩ := hex
  refine ⟨reduceVecPow p r m x, ?_⟩
  rw [modPowLinearMap_reduceVecPow]
  funext j
  simp only [reduceVecPow_apply]
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  exact hx j

/-- Canonical `r × d` matrix lifting preimages of standard basis vectors along `modPLinearMap Φ`
into `{0, …, p - 1} ⊆ ℤ_[p]`. -/
def liftedBasisRightInverseMatrix
    (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (hsurj : Function.Surjective (modPLinearMap Φ)) : Matrix (Fin r) (Fin d) ℤ_[p] :=
  Matrix.of fun (a : Fin r) (k : Fin d) ↦
    ((Classical.choose (hsurj (fun i ↦ if i = k then 1 else 0)) a).val : ℤ_[p])

private theorem map_mul_liftedBasisRightInverseMatrix_eq_one
    (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (hsurj : Function.Surjective (modPLinearMap Φ)) :
    (PadicInt.toZMod (p := p)).mapMatrix
      (padicMatrixOfLinear Φ * liftedBasisRightInverseMatrix Φ hsurj) = 1 := by
  ext j k
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, Matrix.one_apply]
  have hsum :
      (∑ a : Fin r,
        PadicInt.toZMod (padicMatrixOfLinear Φ j a * liftedBasisRightInverseMatrix Φ hsurj a k)) =
      modPLinearMap Φ
        (fun a ↦ PadicInt.toZMod (liftedBasisRightInverseMatrix Φ hsurj a k)) j := by
    dsimp only [modPLinearMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.map_apply, map_mul]
  rw [hsum]
  dsimp only [liftedBasisRightInverseMatrix]
  simp only [Matrix.of_apply, map_natCast, ZMod.natCast_zmod_val]
  exact congrFun (Classical.choose_spec (hsurj (fun i ↦ if i = k then 1 else 0))) j

private theorem isUnit_det_mul_liftedBasisRightInverseMatrix
    (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (hsurj : Function.Surjective (modPLinearMap Φ)) :
    IsUnit (padicMatrixOfLinear Φ * liftedBasisRightInverseMatrix Φ hsurj).det := by
  rw [isUnit_padicInt_iff_toZMod_ne_zero, RingHom.map_det,
    map_mul_liftedBasisRightInverseMatrix_eq_one Φ hsurj, Matrix.det_one]
  exact one_ne_zero

/-- Explicit `ℤ_[p]`-linear right-inverse section `(Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r → ℤ_[p])` to `Φ`
constructed from `B₀ = liftedBasisRightInverseMatrix Φ hsurj` via `B₀ * (A * B₀)⁻¹`. -/
def nakayamaSectionMap
    (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (hsurj : Function.Surjective (modPLinearMap Φ)) :
    (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r → ℤ_[p]) :=
  let B₀ := liftedBasisRightInverseMatrix Φ hsurj
  Matrix.mulVecLin (B₀ * (padicMatrixOfLinear Φ * B₀)⁻¹)

/-- Pointwise right-inverse identity `Φ (nakayamaSectionMap Φ hsurj y) = y`. -/
@[scoped simp]
theorem nakayamaSectionMap_apply
    (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (hsurj : Function.Surjective (modPLinearMap Φ)) (y : Fin d → ℤ_[p]) :
    Φ (nakayamaSectionMap Φ hsurj y) = y := by
  have hA :=
    congrArg (fun L ↦ L (nakayamaSectionMap Φ hsurj y)) (mulVecLin_padicMatrixOfLinear Φ).symm
  rw [hA]
  dsimp only [nakayamaSectionMap]
  rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_mul_liftedBasisRightInverseMatrix Φ hsurj)]
  funext j
  simp

/-- Composing `Φ` with `nakayamaSectionMap Φ hsurj` yields `LinearMap.id` on `Fin d → ℤ_[p]`. -/
@[scoped simp]
theorem comp_nakayamaSectionMap
    (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (hsurj : Function.Surjective (modPLinearMap Φ)) :
    Φ.comp (nakayamaSectionMap Φ hsurj) = LinearMap.id :=
  LinearMap.ext fun y ↦ nakayamaSectionMap_apply Φ hsurj y

/-- Dwyer--Friedlander--Soulé topological Nakayama surjectivity: if the mod-`p` reduction of a
finitely generated free `ℤ_[p]`-linear map `Φ` is surjective, then `Φ` itself is surjective. -/
theorem surjective_of_surjective_modPLinearMap
    {Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])}
    (hsurj : Function.Surjective (modPLinearMap Φ)) : Function.Surjective Φ :=
  fun y ↦ ⟨nakayamaSectionMap Φ hsurj y, nakayamaSectionMap_apply Φ hsurj y⟩

/-- Equivalence between `ℤ_[p]`-surjectivity of `Φ` and surjectivity of its mod-`p` reduction. -/
theorem surjective_iff_surjective_modPLinearMap
    (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) :
    Function.Surjective Φ ↔ Function.Surjective (modPLinearMap Φ) := by
  refine ⟨fun hΦ w ↦ ?_, surjective_of_surjective_modPLinearMap⟩
  obtain ⟨y, rfl⟩ := surjective_reduceVecModP p d w
  obtain ⟨v, rfl⟩ := hΦ y
  exact ⟨reduceVecModP p r v, modPLinearMap_reduceVecModP Φ v⟩

/-- Equivalence between `ℤ_[p]`-surjectivity of `Φ` and surjectivity of all mod-`p^m` reductions. -/
theorem surjective_iff_forall_surjective_modPowLinearMap
    (Φ : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) :
    Function.Surjective Φ ↔ ∀ m : ℕ, Function.Surjective (modPowLinearMap m Φ) := by
  rw [surjective_iff_surjective_modPLinearMap]
  refine ⟨fun h m ↦ surjective_modPowLinearMap_of_surjective_modP h m, fun hall w ↦ ?_⟩
  let cast1 : ZMod (p ^ 1) →+* ZMod p := ZMod.castHom (show p ∣ p ^ 1 by simp) (ZMod p)
  let inv1 : ZMod p →+* ZMod (p ^ 1) := ZMod.castHom (show p ^ 1 ∣ p by simp) (ZMod (p ^ 1))
  obtain ⟨u1, hu1⟩ := hall 1 (fun j ↦ inv1 (w j))
  obtain ⟨v, hv⟩ := surjective_reduceVecPow p r 1 u1
  refine ⟨reduceVecModP p r v, ?_⟩
  rw [modPLinearMap_reduceVecModP]
  have hvw := congrArg (fun f : Fin d → ZMod (p ^ 1) ↦ fun j ↦ cast1 (f j)) hu1
  rw [← hv, modPowLinearMap_reduceVecPow] at hvw
  funext j
  have hj := congrFun hvw j
  simp only [reduceVecPow_apply, reduceVecModP_apply] at hj ⊢
  rw [ChernLevelTower.toZMod_eq_castHom_toZModPow_one, hj]
  simp [cast1, inv1]

/-- Equal-rank determinant unit criterion: for an endomorphism `Φ` of `Fin d → ℤ_[p]`, mod-`p`
surjectivity implies `IsUnit (padicMatrixOfLinear Φ).det` in `ℤ_[p]`. -/
theorem isUnit_det_of_surjective_modPLinearMap
    {Φ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])}
    (hsurj : Function.Surjective (modPLinearMap Φ)) :
    IsUnit (padicMatrixOfLinear Φ).det := by
  have hunitC := isUnit_det_mul_liftedBasisRightInverseMatrix Φ hsurj
  rw [Matrix.det_mul] at hunitC
  exact isUnit_of_mul_isUnit_left hunitC

/-- Equal-rank isomorphism corollary: when source and target ranks coincide (`r = d`), mod-`p`
surjectivity upgrades `Φ` to an explicit `ℤ_[p]`-linear isomorphism `nakayamaLinearEquiv`. -/
def nakayamaLinearEquiv
    (Φ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (hsurj : Function.Surjective (modPLinearMap Φ)) :
    (Fin d → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]) :=
  let A := padicMatrixOfLinear Φ
  have hdet : IsUnit A.det := isUnit_det_of_surjective_modPLinearMap hsurj
  LinearEquiv.ofLinearMap Φ (Matrix.mulVecLin A⁻¹)
    (LinearMap.ext fun v ↦ funext fun j ↦ by
      have hA := congrArg (fun L ↦ L (Matrix.mulVecLin A⁻¹ v) j)
        (mulVecLin_padicMatrixOfLinear Φ).symm
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [hA, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv A hdet]
      simp)
    (LinearMap.ext fun v ↦ funext fun j ↦ by
      have hA := congrArg (fun L ↦ Matrix.mulVecLin A⁻¹ (L v) j)
        (mulVecLin_padicMatrixOfLinear Φ).symm
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [hA, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul A hdet]
      simp)

@[scoped simp]
theorem coe_nakayamaLinearEquiv
    (Φ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (hsurj : Function.Surjective (modPLinearMap Φ)) :
    (nakayamaLinearEquiv Φ hsurj : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) = Φ := rfl

/-- For equal source and target rank `d`, `Φ` is bijective on `Fin d → ℤ_[p]` if and only if its
mod-`p` reduction is surjective. -/
theorem bijective_iff_surjective_modPLinearMap
    (Φ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])) :
    Function.Bijective Φ ↔ Function.Surjective (modPLinearMap Φ) := by
  refine ⟨fun hbij ↦ (surjective_iff_surjective_modPLinearMap Φ).mp hbij.surjective, fun hsurj ↦ ?_⟩
  rw [← coe_nakayamaLinearEquiv Φ hsurj]
  exact (nakayamaLinearEquiv Φ hsurj).bijective

end NakayamaSurjectivity

/-! ### Section 3: Adams Operations $\psi^k$ and Soulé's $(-(i-1)!)$ Factorial Normalization -/

/-- An Adams-equivariant mod-`p^m` Chern tower of weight `i` and multiplier `k` on an additive
abelian group `K`, equipping a `ChernLevelTower K p d` with an additive endomorphism `psi : K →+ K`
acting on level-`m` Chern classes by multiplication by `k ^ i`. -/
structure AdamsChernTower (K : Type*) [AddCommGroup K] (p i d k : ℕ)
    extends ChernLevelTower K p d where
  /-- The Adams endomorphism `ψ^k : K →+ K`. -/
  psi : K →+ K
  /-- Weight-`i` Adams equivariance on finite-level Chern classes modulo `p ^ m`. -/
  chernMod_psi : ∀ (m : ℕ) (x : K) (j : Fin d),
    chernMod m (psi x) j = (k ^ i : ZMod (p ^ m)) * chernMod m x j

/-- The weight-`w` Adams eigen-subgroup `{ x : K | psi x = (k ^ w) • x }` of `K`. -/
def adamsWeightSubgroup {K : Type*} [AddCommGroup K] (psi : K →+ K) (k w : ℕ) : AddSubgroup K :=
  ⟨⟨⟨{ x : K | psi x = (k ^ w) • x }, fun {x y} hx hy ↦ by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, hx, hy, smul_add]⟩, by simp⟩, fun {x} hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [map_neg, hx, smul_neg]⟩

@[scoped simp]
theorem mem_adamsWeightSubgroup_iff
    {K : Type*} [AddCommGroup K] {psi : K →+ K} {k w : ℕ} {x : K} :
    x ∈ adamsWeightSubgroup psi k w ↔ psi x = (k ^ w) • x := Iff.rfl

namespace AdamsChernTower
section WeightSeparation
variable {K : Type*} [AddCommGroup K] {p i d k : ℕ} [Fact p.Prime]

/-- The assembled `p`-adic Chern homomorphism intertwines `A.psi` with multiplication by `k ^ i` in
`ℤ_[p]`. -/
@[scoped simp]
theorem completedChernMap_psi (A : AdamsChernTower K p i d k) (x : K) (j : Fin d) :
    A.completedChernMap (A.psi x) j = (k : ℤ_[p]) ^ i * A.completedChernMap x j :=
  PadicInt.ext_of_toZModPow.mp fun m ↦ by
    rw [A.toZModPow_completedChernMap m (A.psi x) j, A.chernMod_psi m x j, map_mul, map_pow,
      map_natCast, A.toZModPow_completedChernMap m x j]

/-- On any weight-`w` Adams eigenvector `x ∈ adamsWeightSubgroup A.psi k w`, the eigenvalue
difference `(k ^ i - k ^ w)` annihilates `A.completedChernMap x j` in `ℤ_[p]`. -/
theorem adams_eigenvalue_annihilation
    (A : AdamsChernTower K p i d k) {w : ℕ} {x : K}
    (hx : x ∈ adamsWeightSubgroup A.psi k w) (j : Fin d) :
    ((k : ℤ_[p]) ^ i - (k : ℤ_[p]) ^ w) * A.completedChernMap x j = 0 := by
  rw [sub_mul, ← A.completedChernMap_psi x j, hx, map_nsmul, Pi.smul_apply, nsmul_eq_mul,
    Nat.cast_pow, sub_self]

/-- Non-weight-`i` Adams eigenspaces (`k ≥ 2`, `w ≠ i`) lie in `A.completedChernMap.ker`. -/
theorem completedChernMap_eq_zero_of_ne_weight
    (A : AdamsChernTower K p i d k) {w : ℕ} (hk : 2 ≤ k) (hwi : w ≠ i) {x : K}
    (hx : x ∈ adamsWeightSubgroup A.psi k w) : A.completedChernMap x = 0 := by
  have hkne : (k : ℤ_[p]) ^ i - (k : ℤ_[p]) ^ w ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    have hnat : k ^ i = k ^ w := by exact_mod_cast heq
    exact hwi (Nat.pow_right_injective hk hnat).symm
  exact funext fun j ↦ (mul_eq_zero.mp (A.adams_eigenvalue_annihilation hx j)).resolve_left hkne

/-- When `(k : ℤ_[p]) ^ i - (k : ℤ_[p]) ^ w` is a `p`-adic unit, every weight-`w` Adams eigenvector
vanishes under `A.chernMod m` at every finite level `m : ℕ`. -/
theorem chernMod_eq_zero_of_isUnit_adamsDiff
    (A : AdamsChernTower K p i d k) {w : ℕ}
    (hunit : IsUnit ((k : ℤ_[p]) ^ i - (k : ℤ_[p]) ^ w))
    {x : K} (hx : x ∈ adamsWeightSubgroup A.psi k w) (m : ℕ) : A.chernMod m x = 0 := by
  funext j
  have hmod : ((k : ZMod (p ^ m)) ^ i - (k : ZMod (p ^ m)) ^ w) * A.chernMod m x j = 0 := by
    rw [sub_mul, ← A.chernMod_psi m x j, hx, map_nsmul, Pi.smul_apply, nsmul_eq_mul,
      Nat.cast_pow, sub_self]
  have hunit_mod : IsUnit ((k : ZMod (p ^ m)) ^ i - (k : ZMod (p ^ m)) ^ w) := by
    simpa only [map_sub, map_pow, map_natCast] using hunit.map (PadicInt.toZModPow m)
  exact hunit_mod.mul_right_eq_zero.mp hmod

end WeightSeparation
end AdamsChernTower
open scoped AdamsChernTower

section AdamsUnitCriterion
variable {p : ℕ} [hp : Fact p.Prime]

/-- The Adams eigenvalue difference `k ^ i - k ^ w` is a unit in `ℤ_[p]` if and only if
`k ^ i ≠ k ^ w` in `ZMod p`. -/
theorem isUnit_adamsDiff_iff_zmod_pow_ne (k i w : ℕ) :
    IsUnit ((k : ℤ_[p]) ^ i - (k : ℤ_[p]) ^ w) ↔ (k : ZMod p) ^ i ≠ (k : ZMod p) ^ w := by
  rw [isUnit_padicInt_iff_toZMod_ne_zero, map_sub, map_pow, map_pow, map_natCast, sub_ne_zero]

/-- Primitive-root weight separation: if `u : (ZMod p)ˣ` has multiplicative order `p - 1`,
`(k : ZMod p) = u`, and `i % (p - 1) ≠ w % (p - 1)`, then `k ^ i - k ^ w` is a unit in `ℤ_[p]`. -/
theorem isUnit_adamsDiff_of_orderOf_sub_one
    {u : (ZMod p)ˣ} (hord : orderOf u = p - 1) {k i w : ℕ}
    (hku : (k : ZMod p) = (u : ZMod p)) (hmod : i % (p - 1) ≠ w % (p - 1)) :
    IsUnit ((k : ℤ_[p]) ^ i - (k : ℤ_[p]) ^ w) := by
  rw [isUnit_adamsDiff_iff_zmod_pow_ne, hku, ← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val, ne_eq, Units.val_inj, pow_eq_pow_iff_modEq, hord]
  exact hmod

/-- Existence of a primitive-root Adams multiplier: for any prime `p` and weights `i, w` with
`i % (p - 1) ≠ w % (p - 1)`, there exists `k` with `1 ≤ k ∧ k < p` such that `k ^ i - k ^ w` is a
unit in `ℤ_[p]`. -/
theorem exists_adamsMultiplier_unit_diff {i w : ℕ} (hmod : i % (p - 1) ≠ w % (p - 1)) :
    ∃ k : ℕ, 1 ≤ k ∧ k < p ∧ IsUnit ((k : ℤ_[p]) ^ i - (k : ℤ_[p]) ^ w) := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  rw [hcard] at hu
  let k := (u : ZMod p).val
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hu0 : ((u : ZMod p) : ZMod p) = 0 := by
      rw [← ZMod.natCast_zmod_val (u : ZMod p)]
      change (k : ZMod p) = 0
      rw [hk0, Nat.cast_zero]
    exact Units.ne_zero u hu0
  refine ⟨k, hk_pos, (u : ZMod p).val_lt, ?_⟩
  exact isUnit_adamsDiff_of_orderOf_sub_one hu (ZMod.natCast_zmod_val (u : ZMod p)) hmod

end AdamsUnitCriterion

section FactorialNormalization

/-- Soulé's signed factorial normalization factor `(-1) ^ (i - 1) * (i - 1)!` relating the higher
Chern class `c_{i, 1}` to the Chern character component `ch_{i, 1}` via
`souleFactorialFactor i • ch_{i, 1} = c_{i, 1}`. -/
def souleFactorialFactor (i : ℕ) : ℤ :=
  (-1 : ℤ) ^ (i - 1) * ((i - 1).factorial : ℤ)

@[scoped simp] theorem souleFactorialFactor_two : souleFactorialFactor 2 = -1 := by decide

@[scoped simp] theorem souleFactorialFactor_three : souleFactorialFactor 3 = 2 := by decide

@[scoped simp] theorem souleFactorialFactor_four : souleFactorialFactor 4 = -6 := by decide

@[scoped simp] theorem souleFactorialFactor_five : souleFactorialFactor 5 = 24 := by decide

/-- Soulé's signed factorial factor `souleFactorialFactor i` is non-zero for every `i : ℕ`. -/
theorem souleFactorialFactor_ne_zero (i : ℕ) : souleFactorialFactor i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by decide)) (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero (i - 1)))

variable {p : ℕ} [hp : Fact p.Prime]

/-- Small-weight `p`-adic unit theorem: for every `i ≤ p`, `(souleFactorialFactor i : ℤ_[p])` is a
unit in `ℤ_[p]`. -/
theorem isUnit_souleFactorialFactor_padicInt_of_le {i : ℕ} (hle : i ≤ p) :
    IsUnit (souleFactorialFactor i : ℤ_[p]) := by
  dsimp only [souleFactorialFactor]
  push_cast
  refine IsUnit.mul (IsUnit.pow _ isUnit_one.neg) ?_
  rw [isUnit_padicInt_iff_toZMod_ne_zero, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff,
    hp.out.dvd_factorial, not_le]
  have hp_pos : 0 < p := hp.out.pos
  omega

/-- Beyond the unit threshold (`p + 1 ≤ i`), `p` divides `souleFactorialFactor i` in `ℤ_[p]`. -/
theorem dvd_souleFactorialFactor_padicInt_of_gt {i : ℕ} (hgt : p + 1 ≤ i) :
    (p : ℤ_[p]) ∣ (souleFactorialFactor i : ℤ_[p]) := by
  dsimp only [souleFactorialFactor]
  push_cast
  have hdvd : p ∣ (i - 1).factorial := hp.out.dvd_factorial.mpr (by omega)
  exact dvd_mul_of_dvd_right (map_dvd (Nat.castRingHom ℤ_[p]) hdvd) _

/-- Beyond the unit threshold (`p + 1 ≤ i`), `(souleFactorialFactor i : ℤ_[p])` is not a unit in
`ℤ_[p]`. -/
theorem not_isUnit_souleFactorialFactor_padicInt_of_gt {i : ℕ} (hgt : p + 1 ≤ i) :
    ¬ IsUnit (souleFactorialFactor i : ℤ_[p]) :=
  fun hunit ↦ PadicInt.irreducible_p.not_dvd_isUnit hunit
    (dvd_souleFactorialFactor_padicInt_of_gt hgt)

/-- Exact characterization of `p`-adic invertibility of Soulé's factorial factor:
`(souleFactorialFactor i : ℤ_[p])` is a unit in `ℤ_[p]` if and only if `i ≤ p`. -/
theorem isUnit_souleFactorialFactor_padicInt_iff {i : ℕ} :
    IsUnit (souleFactorialFactor i : ℤ_[p]) ↔ i ≤ p := by
  refine ⟨fun hunit ↦ ?_, isUnit_souleFactorialFactor_padicInt_of_le⟩
  by_contra hnot
  exact not_isUnit_souleFactorialFactor_padicInt_of_gt (by omega) hunit

end FactorialNormalization

/-- An integral `p`-adic Chern character of weight `i` on an additive abelian group `K`, coupling a
mod-`p^m` Chern tower `chernTower` with an integral lift `chernCharMap : K →+ (Fin d → ℤ_[p])`
satisfying `(souleFactorialFactor i : ℤ_[p]) * chernCharMap x j = chernTower.completedChernMap x j`.
-/
structure IntegralChernCharacter (K : Type*) [AddCommGroup K] (p i d : ℕ) [Fact p.Prime] where
  /-- The underlying compatible mod-`p^m` higher Chern tower. -/
  chernTower : ChernLevelTower K p d
  /-- The integral `p`-adic Chern character homomorphism `ch_{i, 1} : K →+ (Fin d → ℤ_[p])`. -/
  chernCharMap : K →+ (Fin d → ℤ_[p])
  /-- Signed factorial identity `(-1)^(i-1) (i-1)! • ch_{i, 1} = c_{i, 1}` in `ℤ_[p]`. -/
  factorial_rel : ∀ (x : K) (j : Fin d),
    (souleFactorialFactor i : ℤ_[p]) * chernCharMap x j = chernTower.completedChernMap x j

section IntegralChernCharacterResults
variable {p : ℕ} [hp : Fact p.Prime]

namespace IntegralChernCharacter
variable {K : Type*} [AddCommGroup K] {i d : ℕ}

/-- Uniqueness of the integral `p`-adic Chern character over the domain `ℤ_[p]` for all weights `i`:
two integral Chern characters with the same underlying `chernTower` have identical
`chernCharMap`. -/
theorem chernCharMap_unique
    (C₁ C₂ : IntegralChernCharacter K p i d) (hT : C₁.chernTower = C₂.chernTower) :
    C₁.chernCharMap = C₂.chernCharMap := by
  have hne : (souleFactorialFactor i : ℤ_[p]) ≠ 0 :=
    Int.cast_ne_zero.mpr (souleFactorialFactor_ne_zero i)
  ext x : 1
  refine funext fun j ↦ mul_left_cancel₀ hne ?_
  rw [C₁.factorial_rel x j, C₂.factorial_rel x j, hT]

/-- For all weights `i`, `C.chernCharMap` and `C.chernTower.completedChernMap` have identical
kernels in `K`. -/
theorem ker_chernCharMap_eq (C : IntegralChernCharacter K p i d) :
    C.chernCharMap.ker = C.chernTower.completedChernMap.ker := by
  have hne : (souleFactorialFactor i : ℤ_[p]) ≠ 0 :=
    Int.cast_ne_zero.mpr (souleFactorialFactor_ne_zero i)
  ext x
  simp only [AddMonoidHom.mem_ker, funext_iff, Pi.zero_apply]
  refine ⟨fun hx j ↦ ?_, fun hx j ↦ ?_⟩
  · rw [← C.factorial_rel x j, hx j, mul_zero]
  · have hmul : (souleFactorialFactor i : ℤ_[p]) * C.chernCharMap x j = 0 := by
      rw [C.factorial_rel x j, hx j]
    exact (mul_eq_zero.mp hmul).resolve_left hne

/-- In the small-weight range `i ≤ p`, an element `y : Fin d → ℤ_[p]` lies in the range of
`C.chernCharMap` if and only if `souleFactorialFactor i • y` lies in the range of
`C.chernTower.completedChernMap`. -/
theorem range_chernCharMap_eq (C : IntegralChernCharacter K p i d) (hle : i ≤ p) :
    ∀ y : Fin d → ℤ_[p],
      y ∈ Set.range C.chernCharMap ↔
        (fun j ↦ (souleFactorialFactor i : ℤ_[p]) * y j) ∈
          Set.range C.chernTower.completedChernMap := by
  obtain ⟨u, hu⟩ := isUnit_souleFactorialFactor_padicInt_of_le (p := p) hle
  intro y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, funext fun j ↦ (C.factorial_rel x j).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, funext fun j ↦ ?_⟩
    have hxj : C.chernTower.completedChernMap x j = (souleFactorialFactor i : ℤ_[p]) * y j :=
      congrFun hx j
    rw [← C.factorial_rel x j, ← hu] at hxj
    exact (Units.mul_right_inj u).mp hxj

end IntegralChernCharacter

/-- Canonical construction of an `IntegralChernCharacter` from any `ChernLevelTower K p d` in the
small-weight range `i ≤ p`, dividing by the `ℤ_[p]`-unit `souleFactorialFactor i`. -/
def integralChernCharacterOfLePrime {K : Type*} [AddCommGroup K] {i d : ℕ}
    (T : ChernLevelTower K p d) (hle : i ≤ p) : IntegralChernCharacter K p i d :=
  let u : ℤ_[p]ˣ := (isUnit_souleFactorialFactor_padicInt_of_le (p := p) hle).unit
  { chernTower := T
    chernCharMap :=
      { toFun := fun x j ↦ ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * T.completedChernMap x j
        map_zero' := funext fun _ ↦ by simp
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add] }
    factorial_rel := fun x j ↦ by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hu : ((u : ℤ_[p]ˣ) : ℤ_[p]) = (souleFactorialFactor i : ℤ_[p]) := IsUnit.unit_spec _
      rw [← hu, ← mul_assoc, Units.mul_inv, one_mul] }

@[scoped simp]
theorem integralChernCharacterOfLePrime_chernTower {K : Type*} [AddCommGroup K] {i d : ℕ}
    (T : ChernLevelTower K p d) (hle : i ≤ p) :
    (integralChernCharacterOfLePrime T hle).chernTower = T := rfl

/-- Soulé's factorial cokernel annihilation: if
`Φ_ch : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p])` has surjective mod-`p` reduction and
`Φ_c = (souleFactorialFactor i : ℤ_[p]) • Φ_ch`, then every element of the cokernel
`(Fin d → ℤ_[p]) ⧸ LinearMap.range Φ_c` is annihilated by `(i - 1)!`, and for `i ≤ p`, `Φ_c` is
integrally surjective onto `Fin d → ℤ_[p]`. -/
theorem cokernel_annihilated_by_factorial
    {r d i : ℕ} (Φ_ch : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (hsurj : Function.Surjective (modPLinearMap Φ_ch)) :
    let Φ_c := (souleFactorialFactor i : ℤ_[p]) • Φ_ch
    (∀ q : (Fin d → ℤ_[p]) ⧸ LinearMap.range Φ_c, (i - 1).factorial • q = 0) ∧
      (i ≤ p → Function.Surjective Φ_c) := by
  have hΦ_surj : Function.Surjective Φ_ch := surjective_of_surjective_modPLinearMap hsurj
  constructor
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    obtain ⟨x, hx⟩ := hΦ_surj (((-1 : ℤ) ^ (i - 1) : ℤ_[p]) • y)
    refine ⟨x, funext fun j ↦ ?_⟩
    have hxj := congrFun hx j
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hxj ⊢
    rw [hxj, souleFactorialFactor]
    push_cast
    have hsign : (-1 : ℤ_[p]) ^ (i - 1) * (-1 : ℤ_[p]) ^ (i - 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      (-1 : ℤ_[p]) ^ (i - 1) * ((i - 1).factorial : ℤ_[p]) * ((-1 : ℤ_[p]) ^ (i - 1) * y j) =
          ((-1 : ℤ_[p]) ^ (i - 1) * (-1 : ℤ_[p]) ^ (i - 1)) *
            (((i - 1).factorial : ℤ_[p]) * y j) := by ring
      _ = ((i - 1).factorial : ℤ_[p]) * y j := by rw [hsign, one_mul]
      _ = ((i - 1).factorial • y) j := by simp [nsmul_eq_mul]
  · intro hle y
    obtain ⟨u, hu⟩ := isUnit_souleFactorialFactor_padicInt_of_le (p := p) hle
    obtain ⟨x, hx⟩ := hΦ_surj (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • y)
    exact ⟨x, by simp only [LinearMap.smul_apply, ← hu, hx, ← mul_smul, Units.mul_inv, one_smul]⟩

end IntegralChernCharacterResults

/-! ### Section 4: Concrete Non-Diagonal Ground Producers and Sharpness Counterexamples -/

section ConcreteProducersAndSharpness

/-- Canonical rank-`d` mod-`p^m` Chern level tower on `Fin r → ℤ` generated by reducing an integer
matrix `M : Matrix (Fin d) (Fin r) ℤ` modulo `p ^ m` at each level. -/
def towerOfIntMatrix {r d : ℕ} (p : ℕ) (M : Matrix (Fin d) (Fin r) ℤ) :
    ChernLevelTower (Fin r → ℤ) p d where
  chernMod m :=
    { toFun := fun v j ↦ ∑ a : Fin r, (M j a : ZMod (p ^ m)) * (v a : ZMod (p ^ m))
      map_zero' := funext fun _ ↦ by simp
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib] }
  compat_le {_ _} _ _ _ := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_mul, map_intCast]

private theorem completedChernMap_towerOfIntMatrix
    {p r d : ℕ} [Fact p.Prime] (M : Matrix (Fin d) (Fin r) ℤ) (v : Fin r → ℤ) (j : Fin d) :
    (towerOfIntMatrix p M).completedChernMap v j =
      ∑ a : Fin r, (M j a : ℤ_[p]) * (v a : ℤ_[p]) := by
  have hg : (towerOfIntMatrix p M).completedChernMap =
      { toFun := fun w k ↦ ∑ a : Fin r, (M k a : ℤ_[p]) * (w a : ℤ_[p])
        map_zero' := funext fun _ ↦ by simp
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib] } := by
    symm
    apply ChernLevelTower.completedChernMap_unique
    intro m x k
    simp [towerOfIntMatrix]
  exact congrFun (congrArg (fun f : (Fin r → ℤ) →+ (Fin d → ℤ_[p]) ↦ f v) hg) j

private theorem padicMatrixOfLinear_towerOfIntMatrix
    {p r d : ℕ} [Fact p.Prime] (M : Matrix (Fin d) (Fin r) ℤ) :
    padicMatrixOfLinear (towerOfIntMatrix p M).completedLinearMap =
      M.map (Int.cast : ℤ → ℤ_[p]) := by
  ext j a
  let eInt : Fin r → ℤ := Pi.single a 1
  have hsingle : (Pi.single a (1 : ℤ_[p])) = fun b : Fin r ↦ (eInt b : ℤ_[p]) := by
    funext b
    by_cases hba : b = a
    · subst hba
      simp [eInt]
    · simp [eInt, Pi.single_eq_of_ne hba]
  rw [padicMatrixOfLinear_apply, hsingle, ChernLevelTower.completedLinearMap_intVec,
    completedChernMap_towerOfIntMatrix]
  simp [eInt, Pi.single_apply]

/-- Non-diagonal integer `2 × 2` shear matrix `[[1, 2], [2, 2]]` of determinant `-2 ≡ 1 (mod 3)`. -/
def shearMat3 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else 2

/-- Non-diagonal integer `2 × 2` matrix `[[2, 1], [1, 2]]` of determinant `3` (non-invertible over
`ℤ` yet invertible over `ℤ_[5]`). -/
def nonUnimodularMat5 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Primality witness `Fact (Nat.Prime 5)` in `Prop` for `5`-adic ground towers. -/
theorem fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- First concrete `0`-axiom ground `ChernLevelTower`: rank-`2` mod-`3^m` tower on `Fin 2 → ℤ`
generated by the non-diagonal integer matrix `shearMat3` (`det = -2 ≡ 1 mod 3`). -/
def souleShearTowerMod3 : ChernLevelTower (Fin 2 → ℤ) 3 2 :=
  towerOfIntMatrix 3 shearMat3

/-- Second concrete `0`-axiom ground `ChernLevelTower`: rank-`2` mod-`5^m` tower on `Fin 2 → ℤ`
generated by `nonUnimodularMat5` (`det = 3`, non-unit in `ℤ` yet invertible in `ℤ_[5]`). -/
def souleNonUnimodularTowerMod5 : ChernLevelTower (Fin 2 → ℤ) 5 2 :=
  towerOfIntMatrix 5 nonUnimodularMat5

/-- The `3`-adic linear completion of `souleShearTowerMod3` is a bijection on `Fin 2 → ℤ_[3]`. -/
theorem bijective_completedLinearMap_souleShearTowerMod3 :
    Function.Bijective souleShearTowerMod3.completedLinearMap := by
  rw [bijective_iff_surjective_modPLinearMap]
  intro w
  let invA : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else 1
  refine ⟨Matrix.mulVecLin invA w, ?_⟩
  have hmat :
      (padicMatrixOfLinear souleShearTowerMod3.completedLinearMap).map (PadicInt.toZMod (p := 3)) *
        invA = 1 := by
    rw [souleShearTowerMod3, padicMatrixOfLinear_towerOfIntMatrix]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, map_intCast, shearMat3,
      invA, Matrix.of_apply, Matrix.one_apply]
    fin_cases i
    · fin_cases j
      · norm_num
        rfl
      · norm_num
        rfl
    · fin_cases j
      · norm_num
        rfl
      · norm_num
        rfl
  change Matrix.mulVecLin
    ((padicMatrixOfLinear souleShearTowerMod3.completedLinearMap).map (PadicInt.toZMod (p := 3)))
    (Matrix.mulVecLin invA w) = w
  rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hmat]
  funext j
  simp

/-- Over `ℤ`, the underlying non-unimodular lattice map `v ↦ nonUnimodularMat5 *ᵥ v` (`det = 3`) is
NOT surjective onto `Fin 2 → ℤ`, because `(1, 0)` has no integral preimage. -/
theorem not_surjective_int_nonUnimodularMat5 :
    ¬ Function.Surjective (Matrix.mulVec nonUnimodularMat5) := by
  intro hsurj
  let e0 : Fin 2 → ℤ := Pi.single 0 1
  obtain ⟨v, hv⟩ := hsurj e0
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nonUnimodularMat5, Matrix.of_apply,
    Fin.isValue] at h0 h1
  have hp0 : e0 0 = 1 := by simp [e0]
  have hp1 : e0 1 = 0 := by decide
  rw [hp0] at h0
  rw [hp1] at h1
  have h0' : 2 * v 0 + 1 * v 1 = 1 := by simpa using h0
  have h1' : 1 * v 0 + 2 * v 1 = 0 := by simpa using h1
  omega

/-- Upon `5`-adic completion, the prime-to-`5` determinant `3` becomes invertible in `ℤ_[5]`, and
the completed linear map of `souleNonUnimodularTowerMod5` is a bijection on `Fin 2 → ℤ_[5]`. -/
theorem bijective_completedLinearMap_souleTowerMod5 :
    let h5 : Fact (Nat.Prime 5) := fact_prime_five
    Function.Bijective
      (@ChernLevelTower.completedLinearMap 5 2 h5 2 souleNonUnimodularTowerMod5) := by
  have h5 : Fact (Nat.Prime 5) := fact_prime_five
  rw [bijective_iff_surjective_modPLinearMap]
  intro w
  let invA5 : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of fun i j ↦ if i = j then 4 else 3
  refine ⟨Matrix.mulVecLin invA5 w, ?_⟩
  have hmat :
      (padicMatrixOfLinear souleNonUnimodularTowerMod5.completedLinearMap).map
        (PadicInt.toZMod (p := 5)) * invA5 = 1 := by
    rw [souleNonUnimodularTowerMod5, padicMatrixOfLinear_towerOfIntMatrix]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, map_intCast,
      nonUnimodularMat5, invA5, Matrix.of_apply, Matrix.one_apply]
    fin_cases i
    · fin_cases j
      · norm_num
        rfl
      · norm_num
        rfl
    · fin_cases j
      · norm_num
        rfl
      · norm_num
        rfl
  change Matrix.mulVecLin
    ((padicMatrixOfLinear souleNonUnimodularTowerMod5.completedLinearMap).map
      (PadicInt.toZMod (p := 5)))
    (Matrix.mulVecLin invA5 w) = w
  rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hmat]
  funext j
  simp

/-- First concrete `0`-axiom ground `AdamsChernTower`: mixed-weight tower on `(Fin 2 → ℤ) × ℤ` at
`(p, i, d, k) = (3, 2, 2, 2)` with `ψ^2(v, z) = (4 • v, 2 • z)`. -/
def adamsMixedTowerMod3Weight2 : AdamsChernTower ((Fin 2 → ℤ) × ℤ) 3 2 2 2 where
  toChernLevelTower := souleShearTowerMod3.compAddMonoidHom (AddMonoidHom.fst (Fin 2 → ℤ) ℤ)
  psi :=
    { toFun := fun x ↦ ((4 : ℕ) • x.1, (2 : ℕ) • x.2)
      map_zero' := by simp
      map_add' := fun x y ↦ Prod.ext (smul_add (4 : ℕ) x.1 y.1) (smul_add (2 : ℕ) x.2 y.2) }
  chernMod_psi m x j := by
    rw [ChernLevelTower.compAddMonoidHom_chernMod, ChernLevelTower.compAddMonoidHom_chernMod]
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.coe_fst]
    rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul]
    norm_num

/-- Second concrete `0`-axiom ground `AdamsChernTower`: mixed-weight tower on `(Fin 2 → ℤ) × ℤ` at
`(p, i, d, k) = (5, 3, 2, 2)` with `ψ^2(v, z) = (8 • v, 2 • z)`. -/
def adamsMixedTowerMod5Weight3 : AdamsChernTower ((Fin 2 → ℤ) × ℤ) 5 3 2 2 where
  toChernLevelTower :=
    souleNonUnimodularTowerMod5.compAddMonoidHom (AddMonoidHom.fst (Fin 2 → ℤ) ℤ)
  psi :=
    { toFun := fun x ↦ ((8 : ℕ) • x.1, (2 : ℕ) • x.2)
      map_zero' := by simp
      map_add' := fun x y ↦ Prod.ext (smul_add (8 : ℕ) x.1 y.1) (smul_add (2 : ℕ) x.2 y.2) }
  chernMod_psi m x j := by
    rw [ChernLevelTower.compAddMonoidHom_chernMod, ChernLevelTower.compAddMonoidHom_chernMod]
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.coe_fst]
    rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul]
    norm_num

/-- Both concrete `AdamsChernTower` producers act non-trivially on their weight-`i` summand while
annihilating every element `(0, z)` of their weight-`1` Adams eigen-subgroup at all levels `m`. -/
theorem adamsMixedTower_nonvanishing_and_annihilation :
    adamsMixedTowerMod3Weight2.chernMod 1 (Pi.single 0 1, 0) 0 ≠ 0 ∧
      adamsMixedTowerMod5Weight3.chernMod 1 (Pi.single 0 1, 0) 0 ≠ 0 ∧
      (∀ (z : ℤ) (m : ℕ),
        (0, z) ∈ adamsWeightSubgroup adamsMixedTowerMod3Weight2.psi 2 1 ∧
          adamsMixedTowerMod3Weight2.chernMod m (0, z) = 0) ∧
      (∀ (z : ℤ) (m : ℕ),
        (0, z) ∈ adamsWeightSubgroup adamsMixedTowerMod5Weight3.psi 2 1 ∧
          adamsMixedTowerMod5Weight3.chernMod m (0, z) = 0) := by
  let e0 : Fin 2 → ℤ := Pi.single 0 1
  have hp0 : e0 0 = 1 := by simp [e0]
  have hp1 : e0 1 = 0 := by decide
  have h1ne3 : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide
  have h2ne5 : (2 : ZMod (5 ^ 1)) ≠ 0 := by decide
  have hdiff3 : (2 : ZMod 3) ^ 2 ≠ (2 : ZMod 3) ^ 1 := by decide
  have hdiff5 : (2 : ZMod 5) ^ 3 ≠ (2 : ZMod 5) ^ 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hval3 : adamsMixedTowerMod3Weight2.chernMod 1 (e0, 0) 0 = (1 : ZMod (3 ^ 1)) := by
      simp [adamsMixedTowerMod3Weight2, ChernLevelTower.compAddMonoidHom_chernMod,
        souleShearTowerMod3, towerOfIntMatrix, shearMat3, Fin.sum_univ_two, hp0, hp1]
    rw [hval3]
    exact h1ne3
  · have hval5 : adamsMixedTowerMod5Weight3.chernMod 1 (e0, 0) 0 = (2 : ZMod (5 ^ 1)) := by
      simp [adamsMixedTowerMod5Weight3, ChernLevelTower.compAddMonoidHom_chernMod,
        souleNonUnimodularTowerMod5, towerOfIntMatrix, nonUnimodularMat5, Fin.sum_univ_two,
        hp0, hp1]
    rw [hval5]
    exact h2ne5
  · intro z m
    have hmem3 : (0, z) ∈ adamsWeightSubgroup adamsMixedTowerMod3Weight2.psi 2 1 := by
      simp [adamsMixedTowerMod3Weight2]
    refine ⟨hmem3, ?_⟩
    apply adamsMixedTowerMod3Weight2.chernMod_eq_zero_of_isUnit_adamsDiff _ hmem3 m
    rw [isUnit_adamsDiff_iff_zmod_pow_ne (p := 3)]
    exact hdiff3
  · intro z m
    have hmem5 : (0, z) ∈ adamsWeightSubgroup adamsMixedTowerMod5Weight3.psi 2 1 := by
      simp [adamsMixedTowerMod5Weight3]
    refine ⟨hmem5, ?_⟩
    have h5 : Fact (Nat.Prime 5) := fact_prime_five
    apply adamsMixedTowerMod5Weight3.chernMod_eq_zero_of_isUnit_adamsDiff _ hmem5 m
    rw [isUnit_adamsDiff_iff_zmod_pow_ne (p := 5)]
    exact hdiff5

/-- First concrete `0`-axiom ground `IntegralChernCharacter`: weight `i = 2` (`ν_2 = -1 ∈ ℤ_[3]ˣ`)
refining `souleShearTowerMod3`. -/
def integralChernCharMod3Weight2 : IntegralChernCharacter (Fin 2 → ℤ) 3 2 2 :=
  integralChernCharacterOfLePrime souleShearTowerMod3 (by decide)

/-- Second concrete `0`-axiom ground `IntegralChernCharacter`: boundary weight `i = 3 = p`
(`ν_3 = 2 ∈ ℤ_[3]ˣ`) refining `souleShearTowerMod3`. -/
def integralChernCharMod3Weight3 : IntegralChernCharacter (Fin 2 → ℤ) 3 3 2 :=
  integralChernCharacterOfLePrime souleShearTowerMod3 (by decide)

/-- Third concrete `0`-axiom ground `IntegralChernCharacter`: weight `i = 4 < 5`
(`ν_4 = -6 ∈ ℤ_[5]ˣ`) refining `souleNonUnimodularTowerMod5`. -/
def integralChernCharMod5Weight4 :
    @IntegralChernCharacter (Fin 2 → ℤ) inferInstance 5 4 2 fact_prime_five :=
  @integralChernCharacterOfLePrime 5 fact_prime_five (Fin 2 → ℤ) inferInstance 4 2
    souleNonUnimodularTowerMod5 (by decide)

/-- All three concrete `IntegralChernCharacter` ground producers induce surjective `ℤ_[p]`-linear
Chern character extensions onto `Fin 2 → ℤ_[p]`. -/
theorem surjective_chernChar_mod3_and_mod5 :
    let h5 : Fact (Nat.Prime 5) := fact_prime_five
    Function.Surjective
      (towerOfPadicHom 3 2 integralChernCharMod3Weight2.chernCharMap).completedLinearMap ∧
      Function.Surjective
        (towerOfPadicHom 3 2 integralChernCharMod3Weight3.chernCharMap).completedLinearMap ∧
      Function.Surjective
        (@ChernLevelTower.completedLinearMap 5 2 h5 2
          (@towerOfPadicHom (Fin 2 → ℤ) inferInstance 5 2 h5
            integralChernCharMod5Weight4.chernCharMap)) := by
  have h5 : Fact (Nat.Prime 5) := fact_prime_five
  have hlin_scale : ∀ {p i : ℕ} [Fact p.Prime] (C : IntegralChernCharacter (Fin 2 → ℤ) p i 2),
      (souleFactorialFactor i : ℤ_[p]) •
        (towerOfPadicHom p 2 C.chernCharMap).completedLinearMap =
          C.chernTower.completedLinearMap := by
    intro p i _ C
    apply LinearMap.ext
    intro v
    funext j
    have hv : v = ∑ a : Fin 2, v a • Pi.single a (1 : ℤ_[p]) := by
      funext b
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    let eInt : Fin 2 → ℤ := Pi.single a 1
    have h1 : (Pi.single a (1 : ℤ_[p])) = fun b : Fin 2 ↦ (eInt b : ℤ_[p]) := by
      funext b
      by_cases hba : b = a
      · subst hba
        simp [eInt]
      · simp [eInt, Pi.single_eq_of_ne hba]
    rw [map_smul, map_smul, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, h1, ChernLevelTower.completedLinearMap_intVec,
      ChernLevelTower.completedLinearMap_intVec]
    have hrec : (towerOfPadicHom p 2 C.chernCharMap).completedChernMap = C.chernCharMap :=
      (chernTowerEquivPadicHom (Fin 2 → ℤ) p 2).apply_symm_apply C.chernCharMap
    rw [hrec, ← C.factorial_rel]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := bijective_completedLinearMap_souleShearTowerMod3.surjective
      ((souleFactorialFactor 2 : ℤ_[3]) • y)
    refine ⟨x, funext fun j ↦ ?_⟩
    have hrel := LinearMap.congr_fun (hlin_scale integralChernCharMod3Weight2) x
    dsimp only [integralChernCharMod3Weight2] at hrel
    rw [integralChernCharacterOfLePrime_chernTower, hx] at hrel
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr (souleFactorialFactor_ne_zero 2))
      (congrFun hrel j)
  · intro y
    obtain ⟨x, hx⟩ := bijective_completedLinearMap_souleShearTowerMod3.surjective
      ((souleFactorialFactor 3 : ℤ_[3]) • y)
    refine ⟨x, funext fun j ↦ ?_⟩
    have hrel := LinearMap.congr_fun (hlin_scale integralChernCharMod3Weight3) x
    dsimp only [integralChernCharMod3Weight3] at hrel
    rw [integralChernCharacterOfLePrime_chernTower, hx] at hrel
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr (souleFactorialFactor_ne_zero 3))
      (congrFun hrel j)
  · intro y
    obtain ⟨x, hx⟩ := bijective_completedLinearMap_souleTowerMod5.surjective
      ((souleFactorialFactor 4 : ℤ_[5]) • y)
    refine ⟨x, funext fun j ↦ ?_⟩
    have hrel := LinearMap.congr_fun (hlin_scale integralChernCharMod5Weight4) x
    dsimp only [integralChernCharMod5Weight4] at hrel
    rw [integralChernCharacterOfLePrime_chernTower, hx] at hrel
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr (souleFactorialFactor_ne_zero 4))
      (congrFun hrel j)

/-- Sharpness counterexample 1a (`p = 3, i = 4 = p + 1`): multiplication by
`souleFactorialFactor 4 = -6` on `ℤ_[3]` is injective, yet `1 ∉ Set.range (ν_4 * ·)`, so scaling by
`souleFactorialFactor 4` is NOT surjective on `ℤ_[3]`. -/
theorem not_surjective_souleFactorialScale_p3_i4 :
    Function.Injective (fun z : ℤ_[3] ↦ (souleFactorialFactor 4 : ℤ_[3]) * z) ∧
      (1 : ℤ_[3]) ∉ Set.range (fun z : ℤ_[3] ↦ (souleFactorialFactor 4 : ℤ_[3]) * z) ∧
      ¬ Function.Surjective (fun z : ℤ_[3] ↦ (souleFactorialFactor 4 : ℤ_[3]) * z) := by
  have hne : (souleFactorialFactor 4 : ℤ_[3]) ≠ 0 :=
    Int.cast_ne_zero.mpr (souleFactorialFactor_ne_zero 4)
  have hnot_mem :
      (1 : ℤ_[3]) ∉ Set.range (fun z : ℤ_[3] ↦ (souleFactorialFactor 4 : ℤ_[3]) * z) := by
    rintro ⟨z, hz⟩
    exact not_isUnit_souleFactorialFactor_padicInt_of_gt (p := 3) (i := 4) (by decide)
      (IsUnit.of_mul_eq_one z hz)
  exact ⟨mul_right_injective₀ hne, hnot_mem, fun hsurj ↦ hnot_mem (hsurj 1)⟩

/-- Tautological rank-`1` mod-`3^m` identity tower `z ↦ (z : ZMod (3 ^ m))` on `ℤ`. -/
def idTowerMod3 : ChernLevelTower ℤ 3 1 where
  chernMod m :=
    { toFun := fun z _ ↦ (z : ZMod (3 ^ m))
      map_zero' := funext fun _ ↦ by simp
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp }
  compat_le _ _ _ := by simp

/-- Sharpness counterexample 1b (`p = 3, i = 4 = p + 1`): the tautological mod-`3^m` identity tower
`idTowerMod3` on `ℤ` admits NO integral `3`-adic Chern character of weight `4`, proving sharpness of
`i ≤ p`. -/
theorem no_integralChernCharacter_idTower_p3_i4 :
    ¬ ∃ C : IntegralChernCharacter ℤ 3 4 1, C.chernTower = idTowerMod3 := by
  rintro ⟨C, hT⟩
  have hone : idTowerMod3.completedChernMap 1 0 = 1 := PadicInt.ext_of_toZModPow.mp fun m ↦ by
    rw [idTowerMod3.toZModPow_completedChernMap m 1 0]
    simp [idTowerMod3]
  have hrel := C.factorial_rel 1 0
  rw [hT, hone] at hrel
  exact not_surjective_souleFactorialScale_p3_i4.2.1 ⟨C.chernCharMap 1 0, hrel⟩

/-- The uniformizer scaling endomorphism `v ↦ p • v` on `Fin d → ℤ_[p]`. -/
def uniformizerScaleMap (p d : ℕ) [Fact p.Prime] :
    (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p]) :=
  (p : ℤ_[p]) • LinearMap.id

@[scoped simp]
theorem uniformizerScaleMap_apply
    {p d : ℕ} [Fact p.Prime] (v : Fin d → ℤ_[p]) (j : Fin d) :
    uniformizerScaleMap p d v j = (p : ℤ_[p]) * v j := rfl

/-- Sharpness counterexample 2 (`r = d = 1, p = 3`): the equal-rank endomorphism
`uniformizerScaleMap 3 1` (`v ↦ 3 • v`) is injective on `Fin 1 → ℤ_[3]`, yet its mod-`3` reduction
vanishes (`modPLinearMap = 0`, hence non-surjective) and `uniformizerScaleMap 3 1` is NOT surjective
onto `Fin 1 → ℤ_[3]`, proving necessity of mod-`p` surjectivity in the equal-rank isomorphism. -/
theorem sharpness_modP_surjectivity_dwyer_friedlander :
    Function.Injective (uniformizerScaleMap 3 1) ∧
      modPLinearMap (uniformizerScaleMap 3 1) = 0 ∧
      ¬ Function.Surjective (modPLinearMap (uniformizerScaleMap 3 1)) ∧
      ¬ Function.Surjective (uniformizerScaleMap 3 1) := by
  have hinj : Function.Injective (uniformizerScaleMap 3 1) := fun u v huv ↦ funext fun j ↦ by
    have hj := congrFun huv j
    simp only [uniformizerScaleMap_apply] at hj
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by decide) : ((3 : ℕ) : ℤ_[3]) ≠ 0) hj
  have hmod0 : modPLinearMap (uniformizerScaleMap 3 1) = 0 := by
    ext a j
    fin_cases a
    fin_cases j
    have h3z : PadicInt.toZMod ((3 : ℕ) : ℤ_[3]) = 0 := by
      rw [map_natCast, ZMod.natCast_self]
    simpa [modPLinearMap, padicMatrixOfLinear, uniformizerScaleMap] using h3z
  have hnot_mod : ¬ Function.Surjective (modPLinearMap (uniformizerScaleMap 3 1)) := by
    rw [hmod0]
    intro hsurj
    obtain ⟨v, hv⟩ := hsurj (fun _ ↦ (1 : ZMod 3))
    have h0 := congrFun hv 0
    simp at h0
  exact ⟨hinj, hmod0, hnot_mod, fun h ↦ hnot_mod ((surjective_iff_surjective_modPLinearMap _).mp h)⟩

/-- Sharpness counterexample 3 (`p = 3, k = 2, i = 4, w = 2`): when distinct weights `i ≠ w` satisfy
`i ≡ w mod (p - 1)` (`4 ≡ 2 mod 2`), even for the primitive root `k = 2` modulo `3`, the Adams
eigenvalue difference `2 ^ 4 - 2 ^ 2 = 12` is NOT a unit in `ℤ_[3]` and fails to annihilate
`(1 : ZMod 3)`. -/
theorem not_isUnit_adamsDiff_congruent_weights_p3 :
    (4 : ℕ) ≠ 2 ∧
      4 % (3 - 1) = 2 % (3 - 1) ∧
      ¬ IsUnit ((2 : ℤ_[3]) ^ 4 - (2 : ℤ_[3]) ^ 2) ∧
      ∃ c : ZMod 3, c ≠ 0 ∧ ((2 : ZMod 3) ^ 4 - (2 : ZMod 3) ^ 2) * c = 0 := by
  refine ⟨by decide, by decide, ?_, ⟨1, by decide, by decide⟩⟩
  rw [isUnit_padicInt_iff_toZMod_ne_zero, map_sub, map_pow, map_pow, map_ofNat]
  decide

end ConcreteProducersAndSharpness

end

end NumberTheory.AlgebraicKTheory.SouleChernTower

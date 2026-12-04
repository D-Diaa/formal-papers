module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.AddCommGroup
public import TauCeti.NumberTheory.Padics.RingHoms

import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Inverse-Tower Chern Descent and Finite-Fiber Mittag–Leffler Surjectivity

This module develops, under standard Lean axioms, the inverse-tower module structures, finite-fiber
Mittag–Leffler surjectivity theorems, and level-`n` cyclotomic norm-twisting descent underlying the
comparison between algebraic $K$-theory and continuous $p$-adic étale (or Galois) cohomology (Tate,
*Invent. Math.* 36, 1976, §6, Theorem 6.2; Soulé, *Invent. Math.* 55, 1979, §§III.1–III.2):

1. **Projective limits and canonical `ℤ_[p]`-module action**: the concrete projective limit
   `ProjLim H r` of an inverse tower `(H_n, r_n : H_{n+1} →+ H_n)` is realized as an additive
   subgroup of `∀ n, H n` and equipped with its canonical `ℤ_[p]`-module structure
   (`projLimPadicModule`) whenever each `H_n` is a `ZMod (p ^ n)`-module, together with functorial
   `ℤ_[p]`-linear maps (`ProjLim.mapPadicLinear`).
2. **Mod-`p^n` quotients, pro-`p` completions, and descended Chern and norm maps**: compatible
   homomorphisms `c_n : K →+ H_n` descend modulo `p^n K` to `ZMod (p ^ n)`-linear maps
   `modPowChernMap` and induce the `ℤ_[p]`-linear pro-`p` Chern map `proPChernMap` on
   `ProPCompletion p K = ProjLim (ModPowQuotient p K) (modPowTransition p K)`, while group
   homomorphisms `f : M →+ N` induce `modPowNormMap` and `ProPCompletion.mapLinear`.
3. **Finite-fiber Mittag–Leffler surjectivity and finite-limit stabilization**: levelwise
   surjective tower morphisms with finite kernels induce surjections on `ProjLim`
   (`projLimMap_surjective_of_finite_ker`, `proPChernMap_surjective_of_finite_ker`), while finite
   projective limits inject into a single finite level `N` and are annihilated by `p ^ N`
   (`exists_proj_injective_of_finite`).
4. **Soulé's level-`n` cyclotomic twisting descent and infinite-fiber sharpness**: transfer
   commutativity `cor_n ∘ c̄_{F_n, n} = c̄_{F, n} ∘ N̄_n` descends twisted surjectivity down to
   `c̄_{F, n}` (`soule_modPowChernMap_surjective_of_twisted_cor`), while
   `0 → p^n ℤ → ℤ → ZMod (p ^ n) → 0` demonstrates the failure of inverse-limit surjectivity for
   infinite fibers (`infinite_fiber_mittagLeffler_counterexample`).

## Main declarations

* `Iwasawa.ChernTwistDescent.ProjLim`, `Iwasawa.ChernTwistDescent.ProjLim.proj`,
  `Iwasawa.ChernTwistDescent.ProjLim.transitionOfLE`, `Iwasawa.ChernTwistDescent.ProjLim.lift`,
  `Iwasawa.ChernTwistDescent.ProjLim.map`, `Iwasawa.ChernTwistDescent.projLimPadicModule`,
  `Iwasawa.ChernTwistDescent.ProjLim.mapPadicLinear`.
* `Iwasawa.ChernTwistDescent.ModPowQuotient`, `Iwasawa.ChernTwistDescent.modPowZModModule`,
  `Iwasawa.ChernTwistDescent.modPowMk`, `Iwasawa.ChernTwistDescent.modPowTransition`,
  `Iwasawa.ChernTwistDescent.ProPCompletion`, `Iwasawa.ChernTwistDescent.toProPCompletion`,
  `Iwasawa.ChernTwistDescent.modPowChernMap`, `Iwasawa.ChernTwistDescent.proPChernMap`,
  `Iwasawa.ChernTwistDescent.modPowNormMap`, `Iwasawa.ChernTwistDescent.ProPCompletion.mapLinear`.
* `Iwasawa.ChernTwistDescent.projLimMap_surjective_of_finite_ker`,
  `Iwasawa.ChernTwistDescent.proPChernMap_surjective_of_finite_ker`,
  `Iwasawa.ChernTwistDescent.proPChernMap_bijective`,
  `Iwasawa.ChernTwistDescent.proPChernEquiv`,
  `Iwasawa.ChernTwistDescent.exists_proj_injective_of_finite`,
  `Iwasawa.ChernTwistDescent.projLimLift_surjective_of_range_proj_le`.
* `Iwasawa.ChernTwistDescent.cor_comp_modPowChernMap_eq`,
  `Iwasawa.ChernTwistDescent.soule_modPowChernMap_surjective_of_twisted_cor`,
  `Iwasawa.ChernTwistDescent.soule_modPowChernMap_surjective_of_surjective`.
* `Iwasawa.ChernTwistDescent.intToZModPowLevelMap`,
  `Iwasawa.ChernTwistDescent.intToZModPowKerMap`,
  `Iwasawa.ChernTwistDescent.infinite_fiber_mittagLeffler_counterexample`.
-/

public section

open scoped TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.ChernTwistDescent

/-! ### 1. Projective Limits of Inverse Towers and Canonical `ℤ_[p]`-Module Action -/

section ProjLim

universe u v w

/-- Reinterpret `(H_n, r_n : H_{n+1} →+ H_n)` as a `TauCeti.CompactCoefficients.Tower`. -/
@[expose]
def toCompactTower (H : ℕ → Type u) [∀ n, AddCommGroup (H n)]
    (r : ∀ n, H (n + 1) →+ H n) : TauCeti.CompactCoefficients.Tower.{u} where
  obj := H
  map := r

@[simp]
theorem toCompactTower_obj (H : ℕ → Type u) [∀ n, AddCommGroup (H n)]
    (r : ∀ n, H (n + 1) →+ H n) (n : ℕ) :
    (toCompactTower H r).obj n = H n := (rfl)

@[simp]
theorem toCompactTower_map (H : ℕ → Type u) [∀ n, AddCommGroup (H n)]
    (r : ∀ n, H (n + 1) →+ H n) (n : ℕ) :
    (toCompactTower H r).map n = r n := (rfl)

/-- The additive subgroup of compatible sequences `{x : ∀ n, H n | ∀ n, r n (x (n + 1)) = x n}`
inside the direct product `∀ n, H n`. -/
@[expose]
def projLimSubgroup (H : ℕ → Type u) [∀ n, AddCommGroup (H n)]
    (r : ∀ n, H (n + 1) →+ H n) : AddSubgroup (∀ n, H n) where
  carrier := {x : ∀ n, H n | ∀ n, r n (x (n + 1)) = x n}
  zero_mem' n := map_zero (r n)
  add_mem' {x y} hx hy n := by
    rw [Pi.add_apply, map_add, hx n, hy n, Pi.add_apply]
  neg_mem' {x} hx n := by
    rw [Pi.neg_apply, map_neg, hx n, Pi.neg_apply]

/-- The projective limit `{x : ∀ n, H n // ∀ n, r n (x (n + 1)) = x n}` of an inverse tower of
additive commutative groups `(H_n, r_n : H_{n+1} →+ H_n)`, inheriting its `AddCommGroup` structure
from `projLimSubgroup H r`. -/
abbrev ProjLim (H : ℕ → Type u) [∀ n, AddCommGroup (H n)]
    (r : ∀ n, H (n + 1) →+ H n) : Type u :=
  projLimSubgroup H r

section ProjectionsAndUniversalProperty

variable {H : ℕ → Type u} [∀ n, AddCommGroup (H n)] {r : ∀ n, H (n + 1) →+ H n}

/-- Two elements of `ProjLim H r` are equal iff all their coordinates agree. -/
@[ext]
theorem ProjLim.ext {x y : ProjLim H r} (h : ∀ n, x.1 n = y.1 n) : x = y :=
  Subtype.ext (funext h)

@[simp]
theorem ProjLim.val_zero_apply (n : ℕ) : (0 : ProjLim H r).1 n = 0 := (rfl)

@[simp]
theorem ProjLim.val_add_apply (x y : ProjLim H r) (n : ℕ) :
    (x + y).1 n = x.1 n + y.1 n := (rfl)

@[simp]
theorem ProjLim.val_neg_apply (x : ProjLim H r) (n : ℕ) : (-x).1 n = -x.1 n := (rfl)

@[simp]
theorem ProjLim.val_sub_apply (x y : ProjLim H r) (n : ℕ) :
    (x - y).1 n = x.1 n - y.1 n := (rfl)

@[simp]
theorem ProjLim.val_nsmul_apply (m : ℕ) (x : ProjLim H r) (n : ℕ) :
    (m • x).1 n = m • x.1 n := (rfl)

@[simp]
theorem ProjLim.val_zsmul_apply (k : ℤ) (x : ProjLim H r) (n : ℕ) :
    (k • x).1 n = k • x.1 n := (rfl)

/-- Transition compatibility `r_n(x_{n+1}) = x_n` for `x : ProjLim H r`. -/
@[simp]
theorem ProjLim.map_val_succ (x : ProjLim H r) (n : ℕ) : r n (x.1 (n + 1)) = x.1 n :=
  x.2 n

variable (H r)

/-- The `n`-th coordinate projection homomorphism `ProjLim H r →+ H n`. -/
@[expose]
def ProjLim.proj (n : ℕ) : ProjLim H r →+ H n where
  toFun x := x.1 n
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem ProjLim.proj_apply (n : ℕ) (x : ProjLim H r) : ProjLim.proj H r n x = x.1 n :=
  (rfl)

/-- Compatibility `(r n) ∘ (proj (n + 1)) = proj n`. -/
@[simp]
theorem ProjLim.comp_proj_succ (n : ℕ) :
    (r n).comp (ProjLim.proj H r (n + 1)) = ProjLim.proj H r n := by
  ext x
  exact x.2 n

/-- Composite transition homomorphism `H n →+ H m` for `m ≤ n`. -/
@[expose]
noncomputable def ProjLim.transitionOfLE {m n : ℕ} (h : m ≤ n) : H n →+ H m :=
  (toCompactTower H r).mapOfLE h

@[simp]
theorem ProjLim.transitionOfLE_refl (n : ℕ) :
    ProjLim.transitionOfLE H r (le_refl n) = AddMonoidHom.id (H n) :=
  (toCompactTower H r).mapOfLE_refl n

@[simp]
theorem ProjLim.transitionOfLE_succ (n : ℕ) :
    ProjLim.transitionOfLE H r (Nat.le_succ n) = r n :=
  (toCompactTower H r).mapOfLE_succ n

@[simp]
theorem ProjLim.transitionOfLE_transitionOfLE {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (x : H n) :
    ProjLim.transitionOfLE H r hkm (ProjLim.transitionOfLE H r hmn x) =
      ProjLim.transitionOfLE H r (hkm.trans hmn) x :=
  (toCompactTower H r).mapOfLE_mapOfLE hkm hmn x

/-- Composite transition compatibility `r_{m, n}(x_n) = x_m` for `m ≤ n` and `x : ProjLim H r`. -/
theorem ProjLim.transitionOfLE_proj {m n : ℕ} (h : m ≤ n) (x : ProjLim H r) :
    ProjLim.transitionOfLE H r h (ProjLim.proj H r n x) = ProjLim.proj H r m x := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [← ProjLim.transitionOfLE_transitionOfLE H r hmk k.le_succ, ProjLim.transitionOfLE_succ,
      ProjLim.proj_apply, x.2 k, ← ProjLim.proj_apply, ih]

/-- Universal property of `ProjLim`: a compatible family `g_n : A →+ H_n` lifts to
`A →+ ProjLim H r`. -/
@[expose]
def ProjLim.lift {A : Type v} [AddCommGroup A] (g : ∀ n, A →+ H n)
    (hg : ∀ n, (r n).comp (g (n + 1)) = g n) : A →+ ProjLim H r where
  toFun a := ⟨fun n ↦ g n a, fun n ↦ DFunLike.congr_fun (hg n) a⟩
  map_zero' := ProjLim.ext fun n ↦ map_zero (g n)
  map_add' a b := ProjLim.ext fun n ↦ map_add (g n) a b

@[simp]
theorem ProjLim.val_lift_apply {A : Type v} [AddCommGroup A] (g : ∀ n, A →+ H n)
    (hg : ∀ n, (r n).comp (g (n + 1)) = g n) (a : A) (n : ℕ) :
    (ProjLim.lift H r g hg a).1 n = g n a := (rfl)

@[simp]
theorem ProjLim.proj_comp_lift {A : Type v} [AddCommGroup A] (g : ∀ n, A →+ H n)
    (hg : ∀ n, (r n).comp (g (n + 1)) = g n) (n : ℕ) :
    (ProjLim.proj H r n).comp (ProjLim.lift H r g hg) = g n := (rfl)

/-- Canonical additive equivalence identifying `ProjLim H r` with `(toCompactTower H r).lim`. -/
@[expose]
def projLimEquivTowerLim : ProjLim H r ≃+ (toCompactTower H r).lim where
  toFun x := ⟨x.1, (toCompactTower H r).mem_lim.mpr x.2⟩
  invFun x := ⟨x.1, (toCompactTower H r).mem_lim.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem val_projLimEquivTowerLim_apply (x : ProjLim H r) (n : ℕ) :
    (projLimEquivTowerLim H r x).1 n = x.1 n := (rfl)

@[simp]
theorem val_projLimEquivTowerLim_symm_apply (x : (toCompactTower H r).lim) (n : ℕ) :
    ((projLimEquivTowerLim H r).symm x).1 n = x.1 n := (rfl)

variable {H r}

/-- Functoriality of `ProjLim` along a compatible family of additive homomorphisms
`f_n : A_n →+ B_n` satisfying `b_n ∘ f_{n+1} = f_n ∘ a_n`. -/
@[expose]
def ProjLim.map {A : ℕ → Type u} {B : ℕ → Type v} [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] (a : ∀ n, A (n + 1) →+ A n) (b : ∀ n, B (n + 1) →+ B n)
    (f : ∀ n, A n →+ B n) (hf : ∀ n, (b n).comp (f (n + 1)) = (f n).comp (a n)) :
    ProjLim A a →+ ProjLim B b :=
  ProjLim.lift B b (fun n ↦ (f n).comp (ProjLim.proj A a n)) fun n ↦ by
    ext x
    have hcomm := DFunLike.congr_fun (hf n) (x.1 (n + 1))
    simpa [AddMonoidHom.comp_apply, x.2 n] using hcomm

@[simp]
theorem ProjLim.val_map_apply {A : ℕ → Type u} {B : ℕ → Type v} [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] (a : ∀ n, A (n + 1) →+ A n) (b : ∀ n, B (n + 1) →+ B n)
    (f : ∀ n, A n →+ B n) (hf : ∀ n, (b n).comp (f (n + 1)) = (f n).comp (a n))
    (x : ProjLim A a) (n : ℕ) :
    (ProjLim.map a b f hf x).1 n = f n (x.1 n) := (rfl)

/-- Levelwise injective compatible homomorphisms induce an injective map on `ProjLim`. -/
theorem ProjLim.map_injective {A : ℕ → Type u} {B : ℕ → Type v} [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] {a : ∀ n, A (n + 1) →+ A n} {b : ∀ n, B (n + 1) →+ B n}
    {f : ∀ n, A n →+ B n} (hf : ∀ n, (b n).comp (f (n + 1)) = (f n).comp (a n))
    (hinj : ∀ n, Function.Injective (f n)) :
    Function.Injective (ProjLim.map a b f hf) :=
  fun _ _ hxy ↦ ProjLim.ext fun n ↦ hinj n (congrArg (fun z : ProjLim B b ↦ z.1 n) hxy)

/-- Levelwise bijective compatible homomorphisms induce a bijective map on `ProjLim`. -/
theorem ProjLim.map_bijective {A : ℕ → Type u} {B : ℕ → Type v} [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] {a : ∀ n, A (n + 1) →+ A n} {b : ∀ n, B (n + 1) →+ B n}
    {f : ∀ n, A n →+ B n} (hf : ∀ n, (b n).comp (f (n + 1)) = (f n).comp (a n))
    (hbij : ∀ n, Function.Bijective (f n)) :
    Function.Bijective (ProjLim.map a b f hf) := by
  refine ⟨ProjLim.map_injective hf fun n ↦ (hbij n).1, fun y ↦ ?_⟩
  let e : ∀ n, A n ≃+ B n := fun n ↦ AddEquiv.ofBijective (f n) (hbij n)
  refine ⟨⟨fun n ↦ (e n).symm (y.1 n), fun n ↦ (hbij n).1 ?_⟩,
    ProjLim.ext fun n ↦ (e n).apply_symm_apply (y.1 n)⟩
  have hcomm := DFunLike.congr_fun (hf n) ((e (n + 1)).symm (y.1 (n + 1)))
  simp only [AddMonoidHom.comp_apply] at hcomm
  rw [← hcomm]
  change b n (e (n + 1) ((e (n + 1)).symm (y.1 (n + 1)))) = e n ((e n).symm (y.1 n))
  rw [(e (n + 1)).apply_symm_apply, (e n).apply_symm_apply, y.2 n]

end ProjectionsAndUniversalProperty

section PadicModule

/-- Every additive homomorphism from a `ZMod (p ^ k)`-module to a `ZMod (p ^ m)`-module (`m ≤ k`)
intertwines the `ℤ_[p]`-truncation actions `PadicInt.toZModPow`. -/
theorem map_toZModPow_smul_of_le {p : ℕ} [Fact p.Prime] {m k : ℕ} (hmk : m ≤ k)
    {M : Type u} {N : Type v} [AddCommGroup M] [Module (ZMod (p ^ k)) M]
    [AddCommGroup N] [Module (ZMod (p ^ m)) N] (f : M →+ N) (z : ℤ_[p]) (y : M) :
    f (PadicInt.toZModPow k z • y) = PadicInt.toZModPow m z • f y := by
  have hk : PadicInt.toZModPow k z = (z.appr k : ZMod (p ^ k)) :=
    PadicInt.toZModPow_eq_natCast_appr z k
  have hm : PadicInt.toZModPow m z = (z.appr k : ZMod (p ^ m)) := by
    rw [← PadicInt.cast_toZModPow m k hmk z, hk, ZMod.cast_natCast (pow_dvd_pow p hmk)]
  rw [hk, hm, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

/-- Canonical `ℤ_[p]`-scalar multiplication on `ProjLim H r` for an inverse tower of
`ZMod (p ^ n)`-modules, acting at level `n` through `PadicInt.toZModPow n`. -/
@[instance_reducible, expose]
noncomputable def projLimPadicSMul {p : ℕ} [Fact p.Prime] {H : ℕ → Type u}
    [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    {r : ∀ n, H (n + 1) →+ H n} : SMul ℤ_[p] (ProjLim H r) where
  smul z x := ⟨fun n ↦ PadicInt.toZModPow n z • x.1 n, fun n ↦ by
    rw [map_toZModPow_smul_of_le n.le_succ (r n) z (x.1 (n + 1)), x.2 n]⟩

attribute [local instance] projLimPadicSMul

@[simp]
theorem ProjLim.val_padicInt_smul_apply {p : ℕ} [Fact p.Prime] {H : ℕ → Type u}
    [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    {r : ∀ n, H (n + 1) →+ H n} (z : ℤ_[p]) (x : ProjLim H r) (n : ℕ) :
    (z • x).1 n = PadicInt.toZModPow n z • x.1 n := (rfl)

/-- Canonical `ℤ_[p]`-module structure on `ProjLim H r` for an inverse tower of
`ZMod (p ^ n)`-modules. -/
@[instance_reducible, expose]
noncomputable def projLimPadicModule {p : ℕ} [Fact p.Prime] {H : ℕ → Type u}
    [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    {r : ∀ n, H (n + 1) →+ H n} : Module ℤ_[p] (ProjLim H r) where
  one_smul x := ProjLim.ext fun _ ↦ by simp [map_one, one_smul]
  mul_smul z w x := ProjLim.ext fun _ ↦ by simp [map_mul, mul_smul]
  smul_zero z := ProjLim.ext fun _ ↦ by simp [smul_zero]
  smul_add z x y := ProjLim.ext fun _ ↦ by simp [smul_add]
  add_smul z w x := ProjLim.ext fun _ ↦ by simp [map_add, add_smul]
  zero_smul x := ProjLim.ext fun _ ↦ by simp [map_zero, zero_smul]

attribute [local instance] projLimPadicModule

/-- Every compatible family of additive homomorphisms between towers of `ZMod (p ^ n)`-modules
induces a `ℤ_[p]`-linear map on projective limits. -/
@[expose]
noncomputable def ProjLim.mapPadicLinear (p : ℕ) [Fact p.Prime]
    {H₁ : ℕ → Type u} {H₂ : ℕ → Type v}
    [∀ n, AddCommGroup (H₁ n)] [∀ n, Module (ZMod (p ^ n)) (H₁ n)]
    [∀ n, AddCommGroup (H₂ n)] [∀ n, Module (ZMod (p ^ n)) (H₂ n)]
    (r₁ : ∀ n, H₁ (n + 1) →+ H₁ n) (r₂ : ∀ n, H₂ (n + 1) →+ H₂ n)
    (f : ∀ n, H₁ n →+ H₂ n) (hf : ∀ n, (r₂ n).comp (f (n + 1)) = (f n).comp (r₁ n)) :
    ProjLim H₁ r₁ →ₗ[ℤ_[p]] ProjLim H₂ r₂ where
  toFun := ProjLim.map r₁ r₂ f hf
  map_add' := map_add (ProjLim.map r₁ r₂ f hf)
  map_smul' z x := ProjLim.ext fun n ↦ by
    simp only [ProjLim.val_map_apply, RingHom.id_apply, ProjLim.val_padicInt_smul_apply]
    exact map_toZModPow_smul_of_le le_rfl (f n) z (x.1 n)

@[simp]
theorem ProjLim.coe_mapPadicLinear (p : ℕ) [Fact p.Prime]
    {H₁ : ℕ → Type u} {H₂ : ℕ → Type v}
    [∀ n, AddCommGroup (H₁ n)] [∀ n, Module (ZMod (p ^ n)) (H₁ n)]
    [∀ n, AddCommGroup (H₂ n)] [∀ n, Module (ZMod (p ^ n)) (H₂ n)]
    (r₁ : ∀ n, H₁ (n + 1) →+ H₁ n) (r₂ : ∀ n, H₂ (n + 1) →+ H₂ n)
    (f : ∀ n, H₁ n →+ H₂ n) (hf : ∀ n, (r₂ n).comp (f (n + 1)) = (f n).comp (r₁ n)) :
    ⇑(ProjLim.mapPadicLinear p r₁ r₂ f hf) = ProjLim.map r₁ r₂ f hf := (rfl)

theorem ProjLim.val_mapPadicLinear_apply (p : ℕ) [Fact p.Prime]
    {H₁ : ℕ → Type u} {H₂ : ℕ → Type v}
    [∀ n, AddCommGroup (H₁ n)] [∀ n, Module (ZMod (p ^ n)) (H₁ n)]
    [∀ n, AddCommGroup (H₂ n)] [∀ n, Module (ZMod (p ^ n)) (H₂ n)]
    (r₁ : ∀ n, H₁ (n + 1) →+ H₁ n) (r₂ : ∀ n, H₂ (n + 1) →+ H₂ n)
    (f : ∀ n, H₁ n →+ H₂ n) (hf : ∀ n, (r₂ n).comp (f (n + 1)) = (f n).comp (r₁ n))
    (x : ProjLim H₁ r₁) (n : ℕ) :
    (ProjLim.mapPadicLinear p r₁ r₂ f hf x).1 n = f n (x.1 n) := (rfl)

end PadicModule

end ProjLim

/-! ### 2. Mod-`p^n` Quotients, Pro-`p` Completion, and Descended Chern and Norm Maps -/

section ModPowChernAndNorm

universe u v

attribute [local instance] projLimPadicSMul projLimPadicModule

/-- The subgroup `p^n K = {x : K | ∃ y : K, (p ^ n) • y = x}` of `p^n`-multiples in `K`. -/
@[expose]
def pPowSubgroup (p : ℕ) (K : Type v) [AddCommGroup K] (n : ℕ) : AddSubgroup K where
  carrier := {x | ∃ y : K, (p ^ n) • y = x}
  zero_mem' := ⟨0, nsmul_zero _⟩
  add_mem' := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ⟨y₁ + y₂, by rw [nsmul_add, hy₁, hy₂]⟩
  neg_mem' := fun ⟨y, hy⟩ ↦ ⟨-y, by rw [smul_neg, hy]⟩

theorem mem_pPowSubgroup_iff {p : ℕ} {K : Type v} [AddCommGroup K] {n : ℕ} {x : K} :
    x ∈ pPowSubgroup p K n ↔ ∃ y : K, (p ^ n) • y = x := Iff.rfl

theorem pPowSubgroup_antitone (p : ℕ) (K : Type v) [AddCommGroup K] :
    Antitone (pPowSubgroup p K) := by
  intro m n hmn x ⟨y, hy⟩
  refine ⟨p ^ (n - m) • y, ?_⟩
  rw [← mul_nsmul, ← pow_add, Nat.sub_add_cancel hmn, hy]

/-- The mod-`p^n` quotient `K / p^n K` of an additive commutative group `K`. -/
abbrev ModPowQuotient (p : ℕ) (K : Type v) [AddCommGroup K] (n : ℕ) : Type v :=
  K ⧸ pPowSubgroup p K n

/-- Canonical `ZMod (p ^ n)`-module structure on `ModPowQuotient p K n = K / p^n K`. -/
@[instance_reducible, expose]
noncomputable def modPowZModModule (p : ℕ) (K : Type v) [AddCommGroup K]
    (n : ℕ) : Module (ZMod (p ^ n)) (ModPowQuotient p K n) :=
  QuotientAddGroup.zmodModule (H := pPowSubgroup p K n) fun x ↦ ⟨x, rfl⟩

attribute [local instance] modPowZModModule

/-- Canonical quotient homomorphism `q_n : K →+ K / p^n K`. -/
@[expose]
noncomputable def modPowMk (p : ℕ) (K : Type v) [AddCommGroup K] (n : ℕ) :
    K →+ ModPowQuotient p K n :=
  QuotientAddGroup.mk' (pPowSubgroup p K n)

theorem modPowMk_surjective (p : ℕ) (K : Type v) [AddCommGroup K] (n : ℕ) :
    Function.Surjective (modPowMk p K n) :=
  QuotientAddGroup.mk'_surjective (pPowSubgroup p K n)

@[simp]
theorem ker_modPowMk (p : ℕ) (K : Type v) [AddCommGroup K] (n : ℕ) :
    (modPowMk p K n).ker = pPowSubgroup p K n :=
  QuotientAddGroup.ker_mk' (pPowSubgroup p K n)

theorem modPowMk_eq_zero_iff {p : ℕ} {K : Type v} [AddCommGroup K] {n : ℕ} {x : K} :
    modPowMk p K n x = 0 ↔ ∃ y : K, (p ^ n) • y = x := by
  rw [← AddMonoidHom.mem_ker, ker_modPowMk, mem_pPowSubgroup_iff]

/-- Natural reduction homomorphism `t_n : K / p^{n+1} K →+ K / p^n K`. -/
@[expose]
noncomputable def modPowTransition (p : ℕ) (K : Type v) [AddCommGroup K] (n : ℕ) :
    ModPowQuotient p K (n + 1) →+ ModPowQuotient p K n :=
  QuotientAddGroup.map (pPowSubgroup p K (n + 1)) (pPowSubgroup p K n) (AddMonoidHom.id K)
    fun _ hx ↦ pPowSubgroup_antitone p K n.le_succ hx

@[simp]
theorem modPowTransition_mk (p : ℕ) (K : Type v) [AddCommGroup K] (n : ℕ) (x : K) :
    modPowTransition p K n (modPowMk p K (n + 1) x) = modPowMk p K n x := (rfl)

@[simp]
theorem modPowTransition_comp_mk (p : ℕ) (K : Type v) [AddCommGroup K] (n : ℕ) :
    (modPowTransition p K n).comp (modPowMk p K (n + 1)) = modPowMk p K n := (rfl)

/-- The pro-`p` completion `lim_n (K / p^n K)` of an additive commutative group `K`. -/
abbrev ProPCompletion (p : ℕ) (K : Type v) [AddCommGroup K] : Type v :=
  ProjLim (ModPowQuotient p K) (modPowTransition p K)

/-- Canonical homomorphism `K →+ ProPCompletion p K` sending `x` to `(q_n(x))_n`. -/
@[expose]
noncomputable def toProPCompletion (p : ℕ) (K : Type v) [AddCommGroup K] :
    K →+ ProPCompletion p K :=
  ProjLim.lift (ModPowQuotient p K) (modPowTransition p K) (modPowMk p K)
    (modPowTransition_comp_mk p K)

@[simp]
theorem val_toProPCompletion_apply (p : ℕ) (K : Type v) [AddCommGroup K] (x : K) (n : ℕ) :
    (toProPCompletion p K x).1 n = modPowMk p K n x := (rfl)

/-- Every homomorphism `f : K →+ M` into a `ZMod (p ^ n)`-module vanishes on `p^n K`. -/
theorem apply_eq_zero_of_mem_pPowSubgroup {p n : ℕ} {K : Type v} {M : Type u}
    [AddCommGroup K] [AddCommGroup M] [Module (ZMod (p ^ n)) M] (f : K →+ M) {x : K}
    (hx : x ∈ pPowSubgroup p K n) : f x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ n)), CharP.cast_eq_zero, zero_smul]

/-- The level-`n` descended `ZMod (p ^ n)`-linear Chern map `c̄_n : K / p^n K →ₗ[ZMod (p ^ n)] H_n`
induced by `c_n : K →+ H_n`. -/
@[expose]
noncomputable def modPowChernMap (p : ℕ) {K : Type v} {H : ℕ → Type u} [AddCommGroup K]
    [∀ k, AddCommGroup (H k)] [∀ k, Module (ZMod (p ^ k)) (H k)]
    (c : ∀ k, K →+ H k) (n : ℕ) : ModPowQuotient p K n →ₗ[ZMod (p ^ n)] H n :=
  (QuotientAddGroup.lift (pPowSubgroup p K n) (c n) fun _ hx ↦
    apply_eq_zero_of_mem_pPowSubgroup (c n) hx).toZModLinearMap (p ^ n)

@[simp]
theorem modPowChernMap_mk (p : ℕ) {K : Type v} {H : ℕ → Type u} [AddCommGroup K]
    [∀ k, AddCommGroup (H k)] [∀ k, Module (ZMod (p ^ k)) (H k)]
    (c : ∀ k, K →+ H k) (n : ℕ) (x : K) :
    modPowChernMap p c n (modPowMk p K n x) = c n x := (rfl)

/-- Transition compatibility `r_n ∘ c̄_{n+1} = c̄_n ∘ t_n` of the descended mod-`p^n` Chern maps. -/
theorem comp_modPowChernMap_succ (p : ℕ) {K : Type v} {H : ℕ → Type u} [AddCommGroup K]
    [∀ k, AddCommGroup (H k)] [∀ k, Module (ZMod (p ^ k)) (H k)]
    {r : ∀ k, H (k + 1) →+ H k} (c : ∀ k, K →+ H k)
    (hc : ∀ k, (r k).comp (c (k + 1)) = c k) (n : ℕ) :
    (r n).comp (modPowChernMap p c (n + 1)).toAddMonoidHom =
      (modPowChernMap p c n).toAddMonoidHom.comp (modPowTransition p K n) := by
  apply AddMonoidHom.ext
  intro q
  obtain ⟨x, hx⟩ := modPowMk_surjective p K (n + 1) q
  rw [← hx]
  exact DFunLike.congr_fun (hc n) x

/-- The `ℤ_[p]`-linear pro-`p` Chern map `ĉ : ProPCompletion p K →ₗ[ℤ_[p]] ProjLim H r`. -/
@[expose]
noncomputable def proPChernMap (p : ℕ) [Fact p.Prime] {K : Type v} {H : ℕ → Type u}
    [AddCommGroup K] [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    {r : ∀ n, H (n + 1) →+ H n} (c : ∀ n, K →+ H n)
    (hc : ∀ n, (r n).comp (c (n + 1)) = c n) :
    ProPCompletion p K →ₗ[ℤ_[p]] ProjLim H r :=
  ProjLim.mapPadicLinear p (modPowTransition p K) r
    (fun n ↦ (modPowChernMap p c n).toAddMonoidHom) (comp_modPowChernMap_succ p c hc)

@[simp]
theorem val_proPChernMap_apply (p : ℕ) [Fact p.Prime] {K : Type v} {H : ℕ → Type u}
    [AddCommGroup K] [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    {r : ∀ n, H (n + 1) →+ H n} (c : ∀ n, K →+ H n)
    (hc : ∀ n, (r n).comp (c (n + 1)) = c n) (y : ProPCompletion p K) (n : ℕ) :
    (proPChernMap p c hc y).1 n = modPowChernMap p c n (y.1 n) := (rfl)

@[simp]
theorem proPChernMap_toProPCompletion (p : ℕ) [Fact p.Prime] {K : Type v} {H : ℕ → Type u}
    [AddCommGroup K] [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    {r : ∀ n, H (n + 1) →+ H n} (c : ∀ n, K →+ H n)
    (hc : ∀ n, (r n).comp (c (n + 1)) = c n) (x : K) :
    proPChernMap p c hc (toProPCompletion p K x) = ProjLim.lift H r c hc x :=
  ProjLim.ext fun _ ↦ rfl

/-- Mod-`p^n` homomorphism `M / p^n M →ₗ[ZMod (p ^ n)] N / p^n N` induced by `f : M →+ N`. -/
@[expose]
noncomputable def modPowNormMap (p : ℕ) {M : Type u} {N : Type v} [AddCommGroup M]
    [AddCommGroup N] (f : M →+ N) (n : ℕ) :
    ModPowQuotient p M n →ₗ[ZMod (p ^ n)] ModPowQuotient p N n :=
  (QuotientAddGroup.map (pPowSubgroup p M n) (pPowSubgroup p N n) f fun _ ⟨y, hy⟩ ↦
    ⟨f y, by rw [← map_nsmul, hy]⟩).toZModLinearMap (p ^ n)

@[simp]
theorem modPowNormMap_mk (p : ℕ) {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (n : ℕ) (x : M) :
    modPowNormMap p f n (modPowMk p M n x) = modPowMk p N n (f x) := (rfl)

/-- Compatibility of `modPowNormMap` with `modPowTransition`. -/
theorem comp_modPowNormMap_succ (p : ℕ) {M : Type u} {N : Type v}
    [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (n : ℕ) :
    (modPowTransition p N n).comp (modPowNormMap p f (n + 1)).toAddMonoidHom =
      (modPowNormMap p f n).toAddMonoidHom.comp (modPowTransition p M n) := by
  apply AddMonoidHom.ext
  intro q
  obtain ⟨x, hx⟩ := modPowMk_surjective p M (n + 1) q
  rw [← hx]
  simp

/-- Functorial `ℤ_[p]`-linear map `ProPCompletion p M →ₗ[ℤ_[p]] ProPCompletion p N` induced by
`f : M →+ N`. -/
@[expose]
noncomputable def ProPCompletion.mapLinear (p : ℕ) [Fact p.Prime] {M : Type u} {N : Type v}
    [AddCommGroup M] [AddCommGroup N] (f : M →+ N) :
    ProPCompletion p M →ₗ[ℤ_[p]] ProPCompletion p N :=
  ProjLim.mapPadicLinear p (modPowTransition p M) (modPowTransition p N)
    (fun n ↦ (modPowNormMap p f n).toAddMonoidHom) (comp_modPowNormMap_succ p f)

@[simp]
theorem ProPCompletion.val_mapLinear_apply (p : ℕ) [Fact p.Prime] {M : Type u} {N : Type v}
    [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (y : ProPCompletion p M) (n : ℕ) :
    (ProPCompletion.mapLinear p f y).1 n = modPowNormMap p f n (y.1 n) := (rfl)

@[simp]
theorem ProPCompletion.mapLinear_toProPCompletion (p : ℕ) [Fact p.Prime] {M : Type u}
    {N : Type v} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (x : M) :
    ProPCompletion.mapLinear p f (toProPCompletion p M x) = toProPCompletion p N (f x) :=
  ProjLim.ext fun _ ↦ rfl

end ModPowChernAndNorm

/-! ### 3. Finite-Fiber Mittag–Leffler Surjectivity and Finite-Limit Stabilization -/

section FiniteFiberMittagLeffler

universe u v

attribute [local instance] projLimPadicSMul projLimPadicModule modPowZModModule

/-- **Finite-fiber Mittag–Leffler surjectivity on projective limits**: if `(f_n : A_n →+ B_n)` is a
compatible family of surjective homomorphisms between inverse towers of additive commutative groups
and every fiber `(f_n).ker` is finite, then `ProjLim.map a b f hf : ProjLim A a →+ ProjLim B b` is
surjective. -/
theorem projLimMap_surjective_of_finite_ker {A : ℕ → Type u} {B : ℕ → Type u}
    [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    (a : ∀ n, A (n + 1) →+ A n) (b : ∀ n, B (n + 1) →+ B n)
    (f : ∀ n, A n →+ B n) (hf : ∀ n, (b n).comp (f (n + 1)) = (f n).comp (a n))
    (hsurj : ∀ n, Function.Surjective (f n)) [∀ n, Finite (f n).ker] :
    Function.Surjective (ProjLim.map a b f hf) := by
  let kerMap : ∀ n, (f (n + 1)).ker →+ (f n).ker := fun n ↦
    ((a n).comp (f (n + 1)).ker.subtype).codRestrict (f n).ker fun x ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply]
      have hcomm := DFunLike.congr_fun (hf n) x.1
      simp only [AddMonoidHom.comp_apply] at hcomm
      rw [← hcomm, x.2, map_zero]
  let KT : TauCeti.CompactCoefficients.Tower.{u} := toCompactTower (fun n ↦ (f n).ker) kerMap
  let AT : TauCeti.CompactCoefficients.Tower.{u} := toCompactTower A a
  let BT : TauCeti.CompactCoefficients.Tower.{u} := toCompactTower B b
  let ιHom : TauCeti.CompactCoefficients.Tower.Hom KT AT :=
    { app := fun n ↦ (f n).ker.subtype
      comm := fun _ _ ↦ rfl }
  let fHom : TauCeti.CompactCoefficients.Tower.Hom AT BT :=
    { app := f
      comm := fun n x ↦ (DFunLike.congr_fun (hf n) x).symm }
  have hι_inj : ∀ n, Function.Injective (ιHom.app n) := fun n ↦ (f n).ker.subtype_injective
  have hexact : ∀ n, Function.Exact (ιHom.app n) (fHom.app n) := fun n y ↦
    ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩
  have _ : ∀ n, Finite (KT.obj n) := ‹_›
  have hKT_ml : KT.IsMittagLeffler := KT.isMittagLeffler_of_finite
  have hKT_sub : Subsingleton KT.limOne := KT.subsingleton_limOne_of_isMittagLeffler hKT_ml
  have hex_lim := TauCeti.CompactCoefficients.Tower.exact_limMap_connecting
    ιHom fHom hι_inj hexact hsurj
  intro y
  obtain ⟨x, hx⟩ := (hex_lim (projLimEquivTowerLim B b y)).mp (hKT_sub.elim _ 0)
  refine ⟨(projLimEquivTowerLim A a).symm x, ProjLim.ext fun n ↦ ?_⟩
  have hx_coe := congrArg (fun z : BT.lim ↦ (z : ∀ k, BT.obj k) n) hx
  rw [TauCeti.CompactCoefficients.Tower.Hom.coe_limMap_apply,
    TauCeti.CompactCoefficients.Tower.Hom.onProduct_apply] at hx_coe
  exact hx_coe

/-- **Finite-fiber surjectivity of the pro-`p` Chern map**: if every `c̄_n : K / p^n K → H_n` is
surjective and has finite kernel, then `proPChernMap p c hc : ProPCompletion p K → ProjLim H r` is
surjective. -/
theorem proPChernMap_surjective_of_finite_ker (p : ℕ) [Fact p.Prime] {K : Type u}
    {H : ℕ → Type u} [AddCommGroup K] [∀ n, AddCommGroup (H n)]
    [∀ n, Module (ZMod (p ^ n)) (H n)] {r : ∀ n, H (n + 1) →+ H n}
    (c : ∀ n, K →+ H n) (hc : ∀ n, (r n).comp (c (n + 1)) = c n)
    (hsurj : ∀ n, Function.Surjective (modPowChernMap p c n))
    [∀ n, Finite (modPowChernMap p c n).toAddMonoidHom.ker] :
    Function.Surjective (proPChernMap p c hc) :=
  projLimMap_surjective_of_finite_ker (modPowTransition p K) r
    (fun n ↦ (modPowChernMap p c n).toAddMonoidHom) (comp_modPowChernMap_succ p c hc) hsurj

/-- **Bijectivity of `proPChernMap`** under levelwise bijectivity of `modPowChernMap p c n`. -/
theorem proPChernMap_bijective (p : ℕ) [Fact p.Prime] {K : Type v} {H : ℕ → Type u}
    [AddCommGroup K] [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    {r : ∀ n, H (n + 1) →+ H n} (c : ∀ n, K →+ H n)
    (hc : ∀ n, (r n).comp (c (n + 1)) = c n)
    (hbij : ∀ n, Function.Bijective (modPowChernMap p c n)) :
    Function.Bijective (proPChernMap p c hc) :=
  ProjLim.map_bijective (comp_modPowChernMap_succ p c hc) hbij

/-- **`ℤ_[p]`-linear pro-`p` Chern isomorphism** `ProPCompletion p K ≃ₗ[ℤ_[p]] ProjLim H r` under
levelwise bijectivity of `modPowChernMap p c n`. -/
@[expose]
noncomputable def proPChernEquiv (p : ℕ) [Fact p.Prime] {K : Type v} {H : ℕ → Type u}
    [AddCommGroup K] [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    {r : ∀ n, H (n + 1) →+ H n} (c : ∀ n, K →+ H n)
    (hc : ∀ n, (r n).comp (c (n + 1)) = c n)
    (hbij : ∀ n, Function.Bijective (modPowChernMap p c n)) :
    ProPCompletion p K ≃ₗ[ℤ_[p]] ProjLim H r :=
  LinearEquiv.ofBijective (proPChernMap p c hc) (proPChernMap_bijective p c hc hbij)

@[simp]
theorem proPChernEquiv_apply (p : ℕ) [Fact p.Prime] {K : Type v} {H : ℕ → Type u}
    [AddCommGroup K] [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    {r : ∀ n, H (n + 1) →+ H n} (c : ∀ n, K →+ H n)
    (hc : ∀ n, (r n).comp (c (n + 1)) = c n)
    (hbij : ∀ n, Function.Bijective (modPowChernMap p c n)) (y : ProPCompletion p K) :
    proPChernEquiv p c hc hbij y = proPChernMap p c hc y := (rfl)

/-- **Finite-limit stabilization**: if `ProjLim H r` is finite for an inverse tower of
`ZMod (p ^ n)`-modules, then there exists a finite level `N` such that `ProjLim.proj H r N` is
injective and `(p : ℤ_[p]) ^ N` annihilates `ProjLim H r`. -/
theorem exists_proj_injective_of_finite (p : ℕ) [Fact p.Prime] {H : ℕ → Type u}
    [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    (r : ∀ n, H (n + 1) →+ H n) [Finite (ProjLim H r)] :
    ∃ N : ℕ, Function.Injective (ProjLim.proj H r N) ∧
      ∀ x : ProjLim H r, (p : ℤ_[p]) ^ N • x = 0 := by
  classical
  let _ : Fintype (ProjLim H r) := Fintype.ofFinite (ProjLim H r)
  have hex (x : ProjLim H r) : ∃ n : ℕ, x ≠ 0 → x.1 n ≠ 0 := by
    by_cases hx : x = 0
    · exact ⟨0, fun h ↦ absurd hx h⟩
    · have hne : ∃ n : ℕ, x.1 n ≠ 0 := by
        by_contra! hall
        exact hx (ProjLim.ext hall)
      obtain ⟨n, hn⟩ := hne
      exact ⟨n, fun _ ↦ hn⟩
  let sepLevel (x : ProjLim H r) : ℕ := Classical.choose (hex x)
  let N : ℕ := Finset.univ.sup sepLevel
  have hinj : Function.Injective (ProjLim.proj H r N) := by
    rw [injective_iff_map_eq_zero]
    intro x hxN
    by_contra hx0
    have hle : sepLevel x ≤ N := Finset.le_sup (f := sepLevel) (Finset.mem_univ x)
    have hspec : x.1 (sepLevel x) ≠ 0 := Classical.choose_spec (hex x) hx0
    have hzero : x.1 (sepLevel x) = 0 := by
      rw [← ProjLim.proj_apply H r, ← ProjLim.transitionOfLE_proj H r hle x, hxN, map_zero]
    exact hspec hzero
  refine ⟨N, hinj, fun x ↦ hinj ?_⟩
  rw [map_zero, ProjLim.proj_apply, ProjLim.val_padicInt_smul_apply]
  have hpz : PadicInt.toZModPow N ((p : ℤ_[p]) ^ N) = 0 :=
    (PadicInt.toZModPow_eq_zero_iff_dvd N ((p : ℤ_[p]) ^ N)).mpr dvd_rfl
  rw [hpz, zero_smul]

/-- **Unconditional lift surjectivity from level-`N` stabilization**: if `ProjLim.proj H r N` is
injective and its image lies inside `(c N).range`, then `ProjLim.lift H r c hc : K →+ ProjLim H r`
is surjective without any finite-generation hypothesis on `K`. -/
theorem projLimLift_surjective_of_range_proj_le {K : Type v} {H : ℕ → Type u}
    [AddCommGroup K] [∀ n, AddCommGroup (H n)] {r : ∀ n, H (n + 1) →+ H n}
    (c : ∀ n, K →+ H n) (hc : ∀ n, (r n).comp (c (n + 1)) = c n) {N : ℕ}
    (hinj : Function.Injective (ProjLim.proj H r N))
    (hrange : (ProjLim.proj H r N).range ≤ (c N).range) :
    Function.Surjective (ProjLim.lift H r c hc) := by
  intro y
  obtain ⟨k, hk⟩ := hrange ⟨y, rfl⟩
  refine ⟨k, hinj ?_⟩
  simpa using hk

end FiniteFiberMittagLeffler

/-! ### 4. Soulé's Level-`n` Cyclotomic Twisting and Corestriction Surjectivity Diagram -/

section SouleTwistingDescent

universe u v

attribute [local instance] modPowZModModule

/-- **Mod-`p^n` transfer commutativity (Soulé 1979 §III.2)**: if
`cor_n ∘ c_{F_n, n} = c_{F, n} ∘ N_n` holds on `K_top`, then
`cor_n ∘ₗ c̄_{F_n, n} = c̄_{F, n} ∘ₗ N̄_n` holds on `K_top / p^n K_top`. -/
theorem cor_comp_modPowChernMap_eq (p n : ℕ) {K_top : Type u} {K : Type v}
    {H_top : ℕ → Type*} {H_base : ℕ → Type*} [AddCommGroup K_top] [AddCommGroup K]
    [∀ k, AddCommGroup (H_top k)] [∀ k, Module (ZMod (p ^ k)) (H_top k)]
    [∀ k, AddCommGroup (H_base k)] [∀ k, Module (ZMod (p ^ k)) (H_base k)]
    (normMap : K_top →+ K) (c_top : ∀ k, K_top →+ H_top k) (c_base : ∀ k, K →+ H_base k)
    (cor : H_top n →ₗ[ZMod (p ^ n)] H_base n)
    (hproj : cor.toAddMonoidHom.comp (c_top n) = (c_base n).comp normMap) :
    cor.comp (modPowChernMap p c_top n) =
      (modPowChernMap p c_base n).comp (modPowNormMap p normMap n) := by
  ext q
  obtain ⟨x, rfl⟩ := modPowMk_surjective p K_top n q
  exact DFunLike.congr_fun hproj x

/-- **Soulé's level-`n` cyclotomic twisting descent**: given the transfer-compatible square
`cor_n ∘ c_{F_n, n} = c_{F, n} ∘ N_n` and a twisting map
`τ_n : M_n ⊗[ZMod (p ^ n)] Mu_n →ₗ[ZMod (p ^ n)] K_n / p^n K_n`, surjectivity of
`cor_n ∘ c̄_{F_n, n} ∘ τ_n` implies surjectivity of both `c̄_{F, n} ∘ N̄_n` and `c̄_{F, n}`. -/
theorem soule_modPowChernMap_surjective_of_twisted_cor (p n : ℕ)
    {M_n Mu_n : Type*} {K_top : Type u} {K : Type v}
    {H_top : ℕ → Type*} {H_base : ℕ → Type*}
    [AddCommGroup M_n] [Module (ZMod (p ^ n)) M_n]
    [AddCommGroup Mu_n] [Module (ZMod (p ^ n)) Mu_n]
    [AddCommGroup K_top] [AddCommGroup K]
    [∀ k, AddCommGroup (H_top k)] [∀ k, Module (ZMod (p ^ k)) (H_top k)]
    [∀ k, AddCommGroup (H_base k)] [∀ k, Module (ZMod (p ^ k)) (H_base k)]
    (τ : M_n ⊗[ZMod (p ^ n)] Mu_n →ₗ[ZMod (p ^ n)] ModPowQuotient p K_top n)
    (normMap : K_top →+ K) (c_top : ∀ k, K_top →+ H_top k) (c_base : ∀ k, K →+ H_base k)
    (cor : H_top n →ₗ[ZMod (p ^ n)] H_base n)
    (hproj : cor.toAddMonoidHom.comp (c_top n) = (c_base n).comp normMap)
    (hsurj : Function.Surjective ((cor.comp (modPowChernMap p c_top n)).comp τ)) :
    Function.Surjective ((modPowChernMap p c_base n).comp (modPowNormMap p normMap n)) ∧
      Function.Surjective (modPowChernMap p c_base n) := by
  rw [cor_comp_modPowChernMap_eq p n normMap c_top c_base cor hproj] at hsurj
  have hcomp_surj :
      Function.Surjective ((modPowChernMap p c_base n).comp (modPowNormMap p normMap n)) :=
    fun y ↦ by
      obtain ⟨t, ht⟩ := hsurj y
      exact ⟨τ t, ht⟩
  refine ⟨hcomp_surj, fun y ↦ ?_⟩
  obtain ⟨q, hq⟩ := hcomp_surj y
  exact ⟨modPowNormMap p normMap n q, hq⟩

/-- **Soulé's level-`n` surjectivity from upper twisted surjectivity and corestriction
surjectivity**: when `c̄_{F_n, n} ∘ τ_n` is surjective onto `H^2_{F_n, n}` and
`cor_n : H^2_{F_n, n} → H^2_{F, n}` is surjective, `c̄_{F, n} : K / p^n K → H^2_{F, n}` is
surjective. -/
theorem soule_modPowChernMap_surjective_of_surjective (p n : ℕ)
    {M_n Mu_n : Type*} {K_top : Type u} {K : Type v}
    {H_top : ℕ → Type*} {H_base : ℕ → Type*}
    [AddCommGroup M_n] [Module (ZMod (p ^ n)) M_n]
    [AddCommGroup Mu_n] [Module (ZMod (p ^ n)) Mu_n]
    [AddCommGroup K_top] [AddCommGroup K]
    [∀ k, AddCommGroup (H_top k)] [∀ k, Module (ZMod (p ^ k)) (H_top k)]
    [∀ k, AddCommGroup (H_base k)] [∀ k, Module (ZMod (p ^ k)) (H_base k)]
    (τ : M_n ⊗[ZMod (p ^ n)] Mu_n →ₗ[ZMod (p ^ n)] ModPowQuotient p K_top n)
    (normMap : K_top →+ K) (c_top : ∀ k, K_top →+ H_top k) (c_base : ∀ k, K →+ H_base k)
    (cor : H_top n →ₗ[ZMod (p ^ n)] H_base n)
    (hproj : cor.toAddMonoidHom.comp (c_top n) = (c_base n).comp normMap)
    (htwist_surj : Function.Surjective ((modPowChernMap p c_top n).comp τ))
    (hcor_surj : Function.Surjective cor) :
    Function.Surjective (modPowChernMap p c_base n) :=
  (soule_modPowChernMap_surjective_of_twisted_cor p n τ normMap c_top c_base cor hproj
    (hcor_surj.comp htwist_surj)).2

end SouleTwistingDescent

/-! ### 5. Infinite-Fiber Mittag–Leffler Sharpness Counterexample -/

section InfiniteFiberSharpness

/-- Constant `ℤ` inverse tower `A_n = ℤ`. -/
abbrev constIntTowerObj (_ : ℕ) : Type := ℤ

/-- Modulo-`p^n` inverse tower `B_n = ZMod (p ^ n)`. -/
abbrev zmodPowTowerObj (p : ℕ) (n : ℕ) : Type := ZMod (p ^ n)

/-- Modular reduction transition `ZMod (p ^ (n + 1)) →+ ZMod (p ^ n)`. -/
@[expose]
def zmodPowTowerMap (p : ℕ) (n : ℕ) : zmodPowTowerObj p (n + 1) →+ zmodPowTowerObj p n :=
  (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))).toAddMonoidHom

/-- Levelwise surjective canonical cast `ℤ →+ ZMod (p ^ n)`. -/
@[expose]
def intToZModPowLevelMap (p : ℕ) (n : ℕ) : constIntTowerObj n →+ zmodPowTowerObj p n :=
  Int.castAddHom (ZMod (p ^ n))

theorem intToZModPowLevelMap_compat (p : ℕ) (n : ℕ) :
    (zmodPowTowerMap p n).comp (intToZModPowLevelMap p (n + 1)) =
      (intToZModPowLevelMap p n).comp (AddMonoidHom.id ℤ) := by
  apply AddMonoidHom.ext
  intro m
  exact ZMod.cast_intCast (pow_dvd_pow p n.le_succ) m

/-- Restricted transition map on the infinite fibers `ker (ℤ →+ ZMod (p ^ n)) = p^n ℤ`. -/
@[expose]
def intToZModPowKerMap (p : ℕ) (n : ℕ) :
    (intToZModPowLevelMap p (n + 1)).ker →+ (intToZModPowLevelMap p n).ker :=
  (intToZModPowLevelMap p (n + 1)).ker.subtype.codRestrict
    (intToZModPowLevelMap p n).ker fun x ↦ by
      rw [AddMonoidHom.mem_ker, AddSubgroup.subtype_apply]
      have hcomm := DFunLike.congr_fun (intToZModPowLevelMap_compat p n) x.1
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at hcomm
      rw [← hcomm, x.2, map_zero]

/-- **Sharpness of finite fibers in Mittag–Leffler inverse-limit surjectivity**: for every prime
`p`, the levelwise homomorphisms `f_n : ℤ →+ ZMod (p ^ n)` are all surjective, their kernels
`p^n ℤ` are all infinite with trivial inverse limit `ProjLim ker = 0`, yet the induced map on
projective limits `ProjLim ℤ →+ ProjLim (ZMod (p ^ n))` fails to be surjective (witnessed
constructively by `(1 + p)⁻¹ ∈ ℤ_[p] \ ℤ`). -/
theorem infinite_fiber_mittagLeffler_counterexample (p : ℕ) [hp : Fact p.Prime] :
    (∀ n, Function.Surjective (intToZModPowLevelMap p n)) ∧
      (∀ n, Infinite (intToZModPowLevelMap p n).ker) ∧
      Subsingleton (ProjLim (fun n ↦ (intToZModPowLevelMap p n).ker) (intToZModPowKerMap p)) ∧
      ¬Function.Surjective
        (ProjLim.map (fun _ ↦ AddMonoidHom.id ℤ) (zmodPowTowerMap p)
          (intToZModPowLevelMap p) (intToZModPowLevelMap_compat p)) := by
  refine ⟨fun _ ↦ ZMod.intCast_surjective, fun n ↦ ?_, ⟨fun x y ↦ ProjLim.ext fun n ↦ ?_⟩, ?_⟩
  · let mulPow : ℤ → (intToZModPowLevelMap p n).ker := fun k ↦
      ⟨k * (p : ℤ) ^ n, by
        rw [AddMonoidHom.mem_ker]
        change ((k * (p : ℤ) ^ n : ℤ) : ZMod (p ^ n)) = 0
        rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow,
          CharP.cast_eq_zero, mul_zero]⟩
    have hinj : Function.Injective mulPow := fun _ _ hk ↦
      mul_right_cancel₀ (pow_ne_zero n (Int.natCast_ne_zero.mpr hp.out.ne_zero))
        (Subtype.mk.inj hk)
    exact Infinite.of_injective mulPow hinj
  · apply Subtype.ext
    have hzero (z : ProjLim (fun k ↦ (intToZModPowLevelMap p k).ker) (intToZModPowKerMap p)) :
        (z.1 n).1 = 0 := by
      have hconst (k : ℕ) : (z.1 k).1 = (z.1 0).1 := by
        induction k with
        | zero => rfl
        | succ k ih =>
          have hzk : (z.1 (k + 1)).1 = (z.1 k).1 := congrArg Subtype.val (z.2 k)
          exact hzk.trans ih
      rw [hconst n]
      by_contra h0
      have hdvd (k : ℕ) : (p : ℤ) ^ k ∣ (z.1 0).1 := by
        rw [← hconst k]
        have hmem : ((z.1 k).1 : ZMod (p ^ k)) = 0 := (z.1 k).2
        have hd : ((p ^ k : ℕ) : ℤ) ∣ (z.1 k).1 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (z.1 k).1 (p ^ k)).mp hmem
        rwa [Nat.cast_pow] at hd
      have hlt : ((z.1 0).1.natAbs : ℤ) < (p : ℤ) ^ (z.1 0).1.natAbs := by
        exact_mod_cast Nat.lt_pow_self hp.out.one_lt
      have hpos : (0 : ℤ) < ((z.1 0).1.natAbs : ℤ) :=
        Int.natCast_pos.mpr (Int.natAbs_pos.mpr h0)
      have hle := Int.le_of_dvd hpos (Int.dvd_natAbs.mpr (hdvd (z.1 0).1.natAbs))
      omega
    exact (hzero x).trans (hzero y).symm
  · intro hsurj
    obtain ⟨u, hu⟩ := PadicInt.isUnit_one_add_of_dvd (p := p) dvd_rfl
    let target : ProjLim (zmodPowTowerObj p) (zmodPowTowerMap p) :=
      ⟨fun n ↦ PadicInt.toZModPow n (↑u⁻¹ : ℤ_[p]), fun n ↦
        PadicInt.cast_toZModPow n (n + 1) n.le_succ (↑u⁻¹ : ℤ_[p])⟩
    obtain ⟨src, hsrc⟩ := hsurj target
    let m : ℤ := src.1 0
    have hconst (n : ℕ) : src.1 n = m := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hsn : src.1 (n + 1) = src.1 n := src.2 n
        exact hsn.trans ih
    have hm_eq : (m : ℤ_[p]) = (↑u⁻¹ : ℤ_[p]) := by
      apply PadicInt.ext_of_toZModPow.mp
      intro n
      have hn := congrArg (fun w : ProjLim (zmodPowTowerObj p) (zmodPowTowerMap p) ↦ w.1 n) hsrc
      simp only [ProjLim.val_map_apply, intToZModPowLevelMap, Int.coe_castAddHom, hconst n,
        target] at hn
      rw [map_intCast]
      exact hn
    have hmul1 : (((1 + (p : ℤ)) * m : ℤ) : ℤ_[p]) = (1 : ℤ_[p]) := by
      push_cast
      rw [hm_eq, ← hu, Units.mul_inv]
    have hmul_int : (1 + (p : ℤ)) * m = 1 := Int.cast_injective hmul1
    have hdvd1 : (1 + (p : ℤ)) ∣ 1 := ⟨m, hmul_int.symm⟩
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.two_le
    have hle1 : 1 + (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
    omega

end InfiniteFiberSharpness

end PaperLib.NumberTheory.Iwasawa.ChernTwistDescent

module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist

/-!
# Soulé Cyclotomic Twisting, Tame Euler Shifts, and Ordinary `U_p`-Stabilization

Formal theory of cyclotomic norm towers, Soulé's mod-`p ^ n` cyclotomic twisting operator, tame
Euler-polynomial shifting `P_ℓ(X) ↦ P_ℓ(ℓ ^ (-j) X)` over squarefree tame levels, Coleman-ordinary
`U_p`-stabilization along wild `p`-power towers, and sharpness obstructions in the zero-slope and
trivial-zero regimes (K. Kato, *Astérisque* 295 (2004), §§5.1–5.4, §§8.1–8.4, §8.10, and C. Soulé,
*Invent. Math.* 55 (1979), 251–295).

## Main declarations

* `zmodCastLe`, `unitCastLe`, `kerUnitCastStep`, `cyclotomicPowChar`, `kerStepMulEquiv`,
  `natCard_kerUnitCastStep`: mod-`p ^ n` unit reductions, step kernels, and power characters.
* `CyclotomicNormTower`, `ModPowLayer`, `souleTwistedTower`, `isNormCompatible_modPowSeq`,
  `souleGroupRingTwistEquiv`: norm towers, kernel trace, and Soulé's mod-`p ^ n` twisting.
* `groupAlgebraTower`, `unitGroupAlgebraTower`, `padicTateTwistTower`,
  `padicTateTwistEquivNormCompatible`: concrete towers and `TauCeti.PadicTateTwist` comparison.
* `aeval_twistedFrobInv`, `souleCharProj_tameNorm_modularEuler`,
  `iteratedTameNorm_twisted_eq_listProd`, `iteratedTameNorm_perm_eq`,
  `iteratedTameNorm_finset_eq_noncommProd`: tame Euler shifts and squarefree induction.
* `IsWildHeckeNormFamily`, `pStabilizedSeq`, `isNormCompatible_pStabilizedSeq`,
  `no_unit_hecke_root_of_ap_zero_eps_zero`, `no_normCompatible_stabilization_of_norm_zero`,
  `tameNorm_twisted_eq_zero_of_trivialZero`: ordinary `U_p`-stabilization and sharpness.
-/

@[expose] public section

open Polynomial

namespace NumberTheory.IwasawaTheory.KatoZeta

/-! ### 1.1 Cyclotomic unit reductions, step kernels, and corestriction towers -/

section UnitCastAndKernel

/-- Canonical ring projection `ℤ/p^nℤ →+* ℤ/p^mℤ` for `m ≤ n`. -/
def zmodCastLe (p : ℕ) {m n : ℕ} (h : m ≤ n) : ZMod (p ^ n) →+* ZMod (p ^ m) :=
  ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))

/-- Single-step ring projection `ℤ/p^(n+1)ℤ →+* ℤ/p^nℤ`. -/
def zmodCastStep (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod (p ^ n) := zmodCastLe p n.le_succ

/-- Canonical unit-group projection `(ℤ/p^nℤ)ˣ →* (ℤ/p^mℤ)ˣ` for `m ≤ n`. -/
def unitCastLe (p : ℕ) {m n : ℕ} (h : m ≤ n) : (ZMod (p ^ n))ˣ →* (ZMod (p ^ m))ˣ :=
  Units.map (zmodCastLe p h).toMonoidHom

/-- Single-step unit-group projection `(ℤ/p^(n+1)ℤ)ˣ →* (ℤ/p^nℤ)ˣ`. -/
def unitCastStep (p n : ℕ) : (ZMod (p ^ (n + 1)))ˣ →* (ZMod (p ^ n))ˣ := unitCastLe p n.le_succ

/-- Step kernel subgroup `ker((ℤ/p^(n+1)ℤ)ˣ →* (ℤ/p^nℤ)ˣ)` modeling `1 + p^n ℤ/p^(n+1)ℤ`. -/
def kerUnitCastStep (p n : ℕ) : Subgroup (ZMod (p ^ (n + 1)))ˣ := (unitCastStep p n).ker

/-- Mod-`q` `j`-th cyclotomic power character `(ℤ/qℤ)ˣ →* (ℤ/qℤ)ˣ`, `u ↦ u ^ j` (`j : ℤ`). -/
def cyclotomicPowChar (q : ℕ) (j : ℤ) : (ZMod q)ˣ →* (ZMod q)ˣ := zpowGroupHom j

/-- Underlying residue value of `unitCastStep p n u`. -/
theorem coe_unitCastStep (p n : ℕ) (u : (ZMod (p ^ (n + 1)))ˣ) :
    ((unitCastStep p n u : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) =
      zmodCastStep p n (u : ZMod (p ^ (n + 1))) := rfl

/-- At equal levels `m ≤ m`, `unitCastLe` is the identity monoid homomorphism. -/
@[simp]
theorem unitCastLe_refl (p m : ℕ) : unitCastLe p (le_refl m) = MonoidHom.id (ZMod (p ^ m))ˣ := by
  ext u
  exact RingHom.congr_fun (Subsingleton.elim (zmodCastLe p (le_refl m)) (RingHom.id _)) u

/-- Functoriality of `unitCastLe` across `k ≤ m ≤ n`. -/
theorem unitCastLe_comp (p : ℕ) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (unitCastLe p hkm).comp (unitCastLe p hmn) = unitCastLe p (hkm.trans hmn) := by
  ext u
  exact RingHom.congr_fun (Subsingleton.elim ((zmodCastLe p hkm).comp (zmodCastLe p hmn))
    (zmodCastLe p (hkm.trans hmn))) (u : ZMod (p ^ n))

/-- At `j = 0`, `cyclotomicPowChar` is the trivial character `1`. -/
@[simp]
theorem cyclotomicPowChar_zero (q : ℕ) : cyclotomicPowChar q 0 = 1 :=
  MonoidHom.ext fun u ↦ zpow_zero u

/-- Additivity of `cyclotomicPowChar` in the integer twist exponent `j₁ + j₂`. -/
theorem cyclotomicPowChar_add (q : ℕ) (j₁ j₂ : ℤ) (u : (ZMod q)ˣ) :
    cyclotomicPowChar q (j₁ + j₂) u = cyclotomicPowChar q j₁ u * cyclotomicPowChar q j₂ u :=
  zpow_add u j₁ j₂

/-- Level projections `unitCastLe` commute with `cyclotomicPowChar`. -/
theorem unitCastLe_cyclotomicPowChar (p : ℕ) {m n : ℕ} (h : m ≤ n) (j : ℤ) (u : (ZMod (p ^ n))ˣ) :
    unitCastLe p h (cyclotomicPowChar (p ^ n) j u) =
      cyclotomicPowChar (p ^ m) j (unitCastLe p h u) := map_zpow (unitCastLe p h) u j

/-- For `n ≥ 1`, `(p ^ n)^2 = 0` in `ZMod (p ^ (n + 1))`. -/
theorem prime_pow_sq_eq_zero_mod_succ (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
  rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p (by omega)

/-- Scaling a natural number by `p ^ n` in `ZMod (p ^ (n + 1))` depends only on `k % p`. -/
theorem prime_pow_mul_mod_eq (p n k : ℕ) :
    (((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * ((k % p : ℕ) : ZMod (p ^ (n + 1)))) =
      ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * (k : ZMod (p ^ (n + 1))) := by
  conv_rhs => rw [(Nat.div_add_mod k p).symm]
  have hz : ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * ((p * (k / p) : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
    rw [← Nat.cast_mul, ← mul_assoc, ← pow_succ, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [Nat.cast_add, mul_add, hz, zero_add]

/-- Explicit unit `1 + p^n ã ∈ (ℤ/p^(n+1)ℤ)ˣ` (`n ≥ 1`) with inverse `1 - p^n ã`. -/
def kerStepUnit (p : ℕ) {n : ℕ} (hn : 1 ≤ n) (a : ZMod p) : (ZMod (p ^ (n + 1)))ˣ where
  val := 1 + ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * (a.val : ZMod (p ^ (n + 1)))
  inv := 1 - ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * (a.val : ZMod (p ^ (n + 1)))
  val_inv := by
    linear_combination -((a.val : ZMod (p ^ (n + 1))) * (a.val : ZMod (p ^ (n + 1)))) *
      prime_pow_sq_eq_zero_mod_succ p hn
  inv_val := by
    linear_combination -((a.val : ZMod (p ^ (n + 1))) * (a.val : ZMod (p ^ (n + 1)))) *
      prime_pow_sq_eq_zero_mod_succ p hn

/-- `kerStepUnit p hn a` lies in the step kernel subgroup `kerUnitCastStep p n`. -/
theorem kerStepUnit_mem_ker (p : ℕ) {n : ℕ} (hn : 1 ≤ n) (a : ZMod p) :
    kerStepUnit p hn a ∈ kerUnitCastStep p n := by
  rw [kerUnitCastStep, MonoidHom.mem_ker]
  ext
  let pn : ZMod (p ^ (n + 1)) := (p ^ n : ℕ)
  change zmodCastStep p n (1 + pn * (a.val : ZMod (p ^ (n + 1)))) = 1
  rw [map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]

/-- Group isomorphism `Multiplicative (ZMod p) ≃* kerUnitCastStep p n` for `p ≥ 1` and `n ≥ 1`. -/
def kerStepMulEquiv (p : ℕ) [NeZero p] {n : ℕ} (hn : 1 ≤ n) :
    Multiplicative (ZMod p) ≃* kerUnitCastStep p n where
  toFun a := ⟨kerStepUnit p hn (Multiplicative.toAdd a),
    kerStepUnit_mem_ker p hn (Multiplicative.toAdd a)⟩
  invFun u := Multiplicative.ofAdd (((u.1 : ZMod (p ^ (n + 1))).val / p ^ n : ℕ) : ZMod p)
  left_inv a := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd]
    let b : ZMod p := Multiplicative.toAdd a
    have hb_lt : b.val < p := ZMod.val_lt b
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)) with hp1 | hp2
    · subst hp1
      exact Subsingleton.elim _ _
    · have hpn_gt : 1 < p ^ n := one_lt_pow₀ hp2 (by omega)
      have hlt : 1 + p ^ n * b.val < p ^ (n + 1) := by
        rw [pow_succ]
        nlinarith
      have hcast : (1 : ZMod (p ^ (n + 1))) +
          ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * (b.val : ZMod (p ^ (n + 1))) =
          ((1 + p ^ n * b.val : ℕ) : ZMod (p ^ (n + 1))) := by
        push_cast
        rfl
      have hval : ((kerStepUnit p hn b : ZMod (p ^ (n + 1)))).val = 1 + p ^ n * b.val := by
        change ((1 : ZMod (p ^ (n + 1))) +
          ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * (b.val : ZMod (p ^ (n + 1)))).val = _
        rw [hcast, ZMod.val_natCast_of_lt hlt]
      rw [hval, add_comm, Nat.mul_add_div (pow_pos (by omega) n), Nat.div_eq_of_lt hpn_gt,
        add_zero, ZMod.natCast_zmod_val]
  right_inv u := by
    ext
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)) with hp1 | hp2
    · subst hp1
      have hsub : Subsingleton (ZMod (1 ^ (n + 1))) := by
        rw [one_pow]
        infer_instance
      exact Subsingleton.elim _ _
    · have hpn_pos : 0 < p ^ n := pow_pos (by omega) n
      have hpn_gt : 1 < p ^ n := one_lt_pow₀ hp2 (by omega)
      have hu_cast : zmodCastStep p n (u.1 : ZMod (p ^ (n + 1))) = 1 := congrArg Units.val u.2
      let r : ℕ := (u.1 : ZMod (p ^ (n + 1))).val
      have hr_lt : r < p ^ (n + 1) := ZMod.val_lt (u.1 : ZMod (p ^ (n + 1)))
      have hr_cast : (r : ZMod (p ^ n)) = (1 : ℕ) := by
        have h1 : zmodCastStep p n (r : ZMod (p ^ (n + 1))) = 1 := by rwa [ZMod.natCast_zmod_val]
        simpa [zmodCastStep, zmodCastLe] using h1
      have hr_mod : r % p ^ n = 1 := by
        have hmeq : r ≡ 1 [MOD p ^ n] := (ZMod.natCast_eq_natCast_iff r 1 (p ^ n)).mp hr_cast
        change r % p ^ n = 1 % p ^ n at hmeq
        rwa [Nat.mod_eq_of_lt hpn_gt] at hmeq
      have hq_lt : r / p ^ n < p := (Nat.div_lt_iff_lt_mul hpn_pos).mpr (pow_succ' p n ▸ hr_lt)
      have hq_val : ((r / p ^ n : ℕ) : ZMod p).val = r / p ^ n := ZMod.val_natCast_of_lt hq_lt
      have hcast : (1 : ZMod (p ^ (n + 1))) + ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) *
          ((((r / p ^ n : ℕ) : ZMod p).val : ℕ) : ZMod (p ^ (n + 1))) =
          ((1 + p ^ n * (r / p ^ n) : ℕ) : ZMod (p ^ (n + 1))) := by
        rw [hq_val]
        push_cast
        rfl
      change (1 : ZMod (p ^ (n + 1))) + ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) *
          ((((r / p ^ n : ℕ) : ZMod p).val : ℕ) : ZMod (p ^ (n + 1))) = (u.1 : ZMod (p ^ (n + 1)))
      have hr_eq : 1 + p ^ n * (r / p ^ n) = r := by
        have hd := Nat.div_add_mod r (p ^ n)
        omega
      rw [hcast, hr_eq, ZMod.natCast_zmod_val]
  map_mul' x y := by
    ext
    let a : ZMod p := Multiplicative.toAdd x
    let b : ZMod p := Multiplicative.toAdd y
    let pn : ZMod (p ^ (n + 1)) := (p ^ n : ℕ)
    change (kerStepUnit p hn (Multiplicative.toAdd (x * y)) : ZMod (p ^ (n + 1))) =
      (kerStepUnit p hn a : ZMod (p ^ (n + 1))) * (kerStepUnit p hn b : ZMod (p ^ (n + 1)))
    rw [toAdd_mul x y]
    change 1 + pn * ((a + b).val : ZMod (p ^ (n + 1))) =
      (1 + pn * (a.val : ZMod (p ^ (n + 1)))) * (1 + pn * (b.val : ZMod (p ^ (n + 1))))
    rw [ZMod.val_add a b, prime_pow_mul_mod_eq p n (a.val + b.val), Nat.cast_add]
    linear_combination
      -((a.val : ZMod (p ^ (n + 1))) * (b.val : ZMod (p ^ (n + 1)))) *
        prime_pow_sq_eq_zero_mod_succ p hn

/-- For `p ≥ 1` and `n ≥ 1`, the step kernel subgroup `kerUnitCastStep p n` has cardinality `p`. -/
theorem natCard_kerUnitCastStep (p : ℕ) [NeZero p] {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (kerUnitCastStep p n) = p := by
  rw [← Nat.card_congr (kerStepMulEquiv p hn).toEquiv, Nat.card_congr Multiplicative.toAdd]
  exact Nat.card_zmod p

end UnitCastAndKernel

section TowerCore

universe u v

/-- Norm-compatible cyclotomic tower over `(p, R)` on `(layer n)_{n ≥ 0}`. -/
structure CyclotomicNormTower (p : ℕ) (R : Type u) [CommRing R] (layer : ℕ → Type v)
    [∀ n, AddCommGroup (layer n)] [∀ n, Module R (layer n)] where
  /-- `R`-linear Galois action of `(ℤ/p^nℤ)ˣ` on `layer n`. -/
  galAction : ∀ n, (ZMod (p ^ n))ˣ →* Module.End R (layer n)
  /-- Single-step corestriction (norm) map from level `n + 1` to level `n`. -/
  normStep : ∀ n, layer (n + 1) →ₗ[R] layer n
  /-- Equivariance of `normStep n` with respect to `unitCastStep p n`. -/
  normStep_galAction : ∀ (n : ℕ) (u : (ZMod (p ^ (n + 1)))ˣ) (x : layer (n + 1)),
    normStep n (galAction (n + 1) u x) = galAction n (unitCastStep p n u) (normStep n x)

namespace CyclotomicNormTower

variable {p : ℕ} {R : Type u} [CommRing R] {layer : ℕ → Type v}
  [∀ n, AddCommGroup (layer n)] [∀ n, Module R (layer n)]

/-- Iterated corestriction map `layer n →ₗ[R] layer m` for `m ≤ n`. -/
def normLe (T : CyclotomicNormTower p R layer) : ∀ {m n : ℕ}, m ≤ n → (layer n →ₗ[R] layer m)
  | _, 0, h => (Nat.eq_zero_of_le_zero h) ▸ LinearMap.id
  | m, n + 1, h =>
    if hmn : m ≤ n then (T.normLe hmn).comp (T.normStep n)
    else (by omega : m = n + 1) ▸ LinearMap.id

/-- At `m ≤ m`, `normLe` is the identity `R`-linear map. -/
@[simp]
theorem normLe_refl (T : CyclotomicNormTower p R layer) : ∀ m, T.normLe (le_refl m) = LinearMap.id
  | 0 => rfl
  | _ + 1 => by simp [normLe]

/-- Right-step recursion for `normLe` along `Nat.le_succ_of_le h`. -/
theorem normLe_succ (T : CyclotomicNormTower p R layer) {m n : ℕ} (h : m ≤ n) :
    T.normLe (Nat.le_succ_of_le h) = (T.normLe h).comp (T.normStep n) := by simp [normLe, h]

/-- Functoriality `T.normLe hkm ∘ₗ T.normLe hmn = T.normLe (hkm.trans hmn)` for `k ≤ m ≤ n`. -/
theorem normLe_comp (T : CyclotomicNormTower p R layer) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (T.normLe hkm).comp (T.normLe hmn) = T.normLe (hkm.trans hmn) := by
  induction n with
  | zero =>
    rcases Nat.eq_zero_of_le_zero hmn with rfl
    rcases Nat.eq_zero_of_le_zero hkm with rfl
    simp
  | succ n ih =>
    by_cases hmn' : m ≤ n
    · rw [Subsingleton.elim hmn (Nat.le_succ_of_le hmn'),
        Subsingleton.elim (hkm.trans hmn) (Nat.le_succ_of_le (hkm.trans hmn')),
        T.normLe_succ hmn', T.normLe_succ (hkm.trans hmn'), ← LinearMap.comp_assoc, ih hmn']
    · obtain rfl : m = n + 1 := by omega
      rw [Subsingleton.elim hmn (le_refl (n + 1)), T.normLe_refl, LinearMap.comp_id]

/-- Multi-step Galois equivariance of `normLe` under `unitCastLe`. -/
theorem normLe_galAction (T : CyclotomicNormTower p R layer) {m n : ℕ} (h : m ≤ n)
    (u : (ZMod (p ^ n))ˣ) (x : layer n) :
    T.normLe h (T.galAction n u x) = T.galAction m (unitCastLe p h u) (T.normLe h x) := by
  induction n with
  | zero =>
    rcases Nat.eq_zero_of_le_zero h with rfl
    rw [Subsingleton.elim h (le_refl 0), T.normLe_refl, unitCastLe_refl]
    rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [Subsingleton.elim h (Nat.le_succ_of_le hmn), T.normLe_succ hmn, LinearMap.comp_apply,
        LinearMap.comp_apply, T.normStep_galAction n u x, ih hmn (unitCastStep p n u)]
      have hcast := DFunLike.congr_fun (unitCastLe_comp p hmn n.le_succ) u
      rw [MonoidHom.comp_apply] at hcast
      rw [unitCastStep, hcast]
    · obtain rfl : m = n + 1 := by omega
      rw [Subsingleton.elim h (le_refl (n + 1)), T.normLe_refl, unitCastLe_refl]
      rfl

/-- Predicate that a family `z : ∀ n, layer n` is compatible along all `T.normStep n`. -/
def IsNormCompatible (T : CyclotomicNormTower p R layer) (z : ∀ n, layer n) : Prop :=
  ∀ n, T.normStep n (z (n + 1)) = z n

/-- Multi-step compatibility `T.normLe h (z n) = z m` for any `T.IsNormCompatible z`. -/
theorem IsNormCompatible.normLe {T : CyclotomicNormTower p R layer} {z : ∀ n, layer n}
    (hz : T.IsNormCompatible z) {m n : ℕ} (h : m ≤ n) : T.normLe h (z n) = z m := by
  induction n with
  | zero =>
    rcases Nat.eq_zero_of_le_zero h with rfl
    rw [Subsingleton.elim h (le_refl 0), T.normLe_refl]
    rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [Subsingleton.elim h (Nat.le_succ_of_le hmn), T.normLe_succ hmn, LinearMap.comp_apply,
        hz n, ih hmn]
    · obtain rfl : m = n + 1 := by omega
      rw [Subsingleton.elim h (le_refl (n + 1)), T.normLe_refl]
      rfl

/-- The `R`-submodule of norm-compatible sequences inside `∀ n, layer n`. -/
def normCompatibleSubmodule (T : CyclotomicNormTower p R layer) : Submodule R (∀ n, layer n) where
  carrier := {z | T.IsNormCompatible z}
  zero_mem' n := map_zero (T.normStep n)
  add_mem' {x y} hx hy n := by
    change T.normStep n (x (n + 1) + y (n + 1)) = x n + y n
    rw [map_add, hx n, hy n]
  smul_mem' r {x} hx n := by
    change T.normStep n (r • x (n + 1)) = r • x n
    rw [map_smul, hx n]

/-- Kernel-subgroup trace identity under `T.normStep n` (`p ≥ 1`, `n ≥ 1`). -/
theorem normStep_sum_kerUnitCastStep (T : CyclotomicNormTower p R layer) [NeZero p]
    {n : ℕ} (hn : 1 ≤ n) [Fintype (kerUnitCastStep p n)] (x : layer (n + 1)) :
    T.normStep n (∑ u : kerUnitCastStep p n, T.galAction (n + 1) u.1 x) =
      p • T.normStep n x := by
  rw [map_sum]
  have hterm : ∀ u : kerUnitCastStep p n,
      T.normStep n (T.galAction (n + 1) u.1 x) = T.normStep n x := fun u ↦ by
    rw [T.normStep_galAction, u.2, map_one, one_apply_eq_self]
  rw [Finset.sum_congr rfl (fun u _ ↦ hterm u), Finset.sum_const, Finset.card_univ,
    Fintype.card_eq_nat_card, natCard_kerUnitCastStep p hn]

/-- Summing `galAction` over `kerUnitCastStep p n` on fixed elements multiplies by `p`. -/
theorem sum_kerUnitCastStep_of_fixed (T : CyclotomicNormTower p R layer) [NeZero p]
    {n : ℕ} (hn : 1 ≤ n) [Fintype (kerUnitCastStep p n)] {x : layer (n + 1)}
    (hfix : ∀ u : kerUnitCastStep p n, T.galAction (n + 1) u.1 x = x) :
    (∑ u : kerUnitCastStep p n, T.galAction (n + 1) u.1 x) = p • x := by
  rw [Finset.sum_congr rfl (fun u _ ↦ hfix u), Finset.sum_const, Finset.card_univ,
    Fintype.card_eq_nat_card, natCard_kerUnitCastStep p hn]

end CyclotomicNormTower

end TowerCore

/-! ### 1.2 Mod-`p^n` Soulé twisting, group-ring realizations, and `p`-adic Tate twists -/

section ModPowSouleTwist
universe u v
section ModPowLayerDefs
variable (p : ℕ) (R : Type u) [CommRing R] (layer : ℕ → Type v)
  [∀ n, AddCommGroup (layer n)] [∀ n, Module R (layer n)]

/-- The `p ^ n`-multiple submodule `p ^ n • M_n` inside `layer n`. -/
def modPowSubmodule (n : ℕ) : Submodule R (layer n) :=
  LinearMap.range (((p ^ n : ℕ) : R) • (LinearMap.id : layer n →ₗ[R] layer n))

/-- The mod-`p ^ n` quotient `R`-module `layer n ⧸ (p ^ n • layer n)`. -/
abbrev ModPowLayer (n : ℕ) : Type v := layer n ⧸ modPowSubmodule p R layer n

/-- Canonical `R`-linear quotient projection `layer n →ₗ[R] ModPowLayer p R layer n`. -/
def modPowQuotientMk (n : ℕ) : layer n →ₗ[R] ModPowLayer p R layer n :=
  (modPowSubmodule p R layer n).mkQ

/-- The ideal `(p ^ n)` in `ℤ` annihilates `ModPowLayer p R layer n`. -/
theorem int_ideal_le_ker_modPow (n : ℕ) :
    Ideal.span {((p ^ n : ℕ) : ℤ)} ≤
      RingHom.ker
        ((algebraMap R (Module.End R (ModPowLayer p R layer n))).comp (Int.castRingHom R)) := by
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  ext x
  simp only [RingHom.comp_apply, Int.coe_castRingHom, Int.cast_natCast,
    Algebra.algebraMap_eq_smul_one, LinearMap.comp_apply, LinearMap.smul_apply,
    one_apply_eq_self, LinearMap.zero_apply]
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨x, rfl⟩

/-- Canonical ring homomorphism `ZMod (p ^ n) →+* End_R(ModPowLayer p R layer n)`. -/
def modPowZModEnd (n : ℕ) : ZMod (p ^ n) →+* Module.End R (ModPowLayer p R layer n) :=
  (Ideal.Quotient.lift (Ideal.span {((p ^ n : ℕ) : ℤ)})
    ((algebraMap R (Module.End R (ModPowLayer p R layer n))).comp (Int.castRingHom R))
    (fun _ hk ↦ int_ideal_le_ker_modPow p R layer n hk)).comp
    (Int.quotientSpanNatEquivZMod (p ^ n)).symm.toRingHom

/-- On integer casts `(c : ZMod (p ^ n))`, `modPowZModEnd` acts as `(c : R) • 1`. -/
theorem modPowZModEnd_intCast (n : ℕ) (c : ℤ) :
    modPowZModEnd p R layer n (c : ZMod (p ^ n)) =
      (c : R) • (1 : Module.End R (ModPowLayer p R layer n)) := by
  rw [map_intCast, ← map_intCast (algebraMap R (Module.End R (ModPowLayer p R layer n))),
    Algebra.algebraMap_eq_smul_one]

private lemma zmod_intCast_surjective : ∀ m (a : ZMod m), ∃ c : ℤ, (c : ZMod m) = a
  | 0, a => ⟨a, rfl⟩
  | _ + 1, a => ⟨(a.val : ℤ), by simp⟩

/-- Every scalar endomorphism in the image of `modPowZModEnd` is central in `End_R(Q_n(T))`. -/
theorem modPowZModEnd_commute_end (n : ℕ) (a : ZMod (p ^ n))
    (f : Module.End R (ModPowLayer p R layer n)) :
    Commute (modPowZModEnd p R layer n a) f := by
  obtain ⟨c, rfl⟩ := zmod_intCast_surjective (p ^ n) a
  rw [modPowZModEnd_intCast]
  exact (Commute.one_left f).smul_left (c : R)

/-- Reduction of a tower sequence `z : ∀ n, layer n` into `∀ n, ModPowLayer p R layer n`. -/
def modPowSeq (z : ∀ n, layer n) (n : ℕ) : ModPowLayer p R layer n :=
  modPowQuotientMk p R layer n (z n)

end ModPowLayerDefs

variable {p : ℕ} {R : Type u} [CommRing R] {layer : ℕ → Type v}
  [∀ n, AddCommGroup (layer n)] [∀ n, Module R (layer n)]

section ModPowTowerOps

variable (T : CyclotomicNormTower p R layer)

/-- Descended corestriction map `ModPowLayer p R layer (n + 1) →ₗ[R] ModPowLayer p R layer n`. -/
def modPowNormStep (n : ℕ) :
    ModPowLayer p R layer (n + 1) →ₗ[R] ModPowLayer p R layer n :=
  Submodule.mapQ (modPowSubmodule p R layer (n + 1)) (modPowSubmodule p R layer n) (T.normStep n)
    fun _ ⟨x, hx⟩ ↦ ⟨(p : R) • T.normStep n x, by
      rw [← hx]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, pow_succ', Nat.cast_mul,
        mul_smul]⟩

/-- Descended `(ℤ/p^nℤ)ˣ` Galois action on `ModPowLayer p R layer n`. -/
def modPowGalAction (n : ℕ) : (ZMod (p ^ n))ˣ →* Module.End R (ModPowLayer p R layer n) where
  toFun u := Submodule.mapQ (modPowSubmodule p R layer n) (modPowSubmodule p R layer n)
    (T.galAction n u) fun _ ⟨x, hx⟩ ↦ ⟨T.galAction n u x, hx ▸ by simp⟩
  map_one' := by
    ext x
    change modPowQuotientMk p R layer n (T.galAction n 1 x) = modPowQuotientMk p R layer n x
    rw [map_one, one_apply_eq_self]
  map_mul' u v := by
    ext x
    change modPowQuotientMk p R layer n (T.galAction n (u * v) x) =
      modPowQuotientMk p R layer n (T.galAction n u (T.galAction n v x))
    rw [map_mul, mul_apply_eq_comp]

/-- Soulé's `j`-th twisted `(ℤ/p^nℤ)ˣ`-action on `ModPowLayer p R layer n`. -/
def souleTwistedAction (j : ℤ) (n : ℕ) :
    (ZMod (p ^ n))ˣ →* Module.End R (ModPowLayer p R layer n) where
  toFun u :=
    modPowZModEnd p R layer n ((cyclotomicPowChar (p ^ n) j u : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) *
      modPowGalAction T n u
  map_one' := by simp only [map_one, Units.val_one, mul_one]
  map_mul' u v := by
    simp only [map_mul, Units.val_mul]
    let eu := modPowZModEnd p R layer n ((cyclotomicPowChar (p ^ n) j u : _) : ZMod (p ^ n))
    let ev := modPowZModEnd p R layer n ((cyclotomicPowChar (p ^ n) j v : _) : ZMod (p ^ n))
    let gu := modPowGalAction T n u
    let gv := modPowGalAction T n v
    have hc : ev * gu = gu * ev := modPowZModEnd_commute_end p R layer n _ gu
    calc
      (eu * ev) * (gu * gv) = eu * (ev * gu) * gv := by simp only [mul_assoc]
      _ = eu * (gu * ev) * gv := by rw [hc]
      _ = (eu * gu) * (ev * gv) := by simp only [mul_assoc]

/-- Identity law for `souleTwistedAction` at `j = 0`. -/
@[simp]
theorem souleTwistedAction_zero (n : ℕ) : souleTwistedAction T 0 n = modPowGalAction T n := by
  ext u x
  change (modPowZModEnd p R layer n ((cyclotomicPowChar (p ^ n) 0 u : _) : ZMod (p ^ n)) *
      modPowGalAction T n u) (modPowQuotientMk p R layer n x) =
    modPowGalAction T n u (modPowQuotientMk p R layer n x)
  rw [cyclotomicPowChar_zero, MonoidHom.one_apply, Units.val_one, map_one, one_mul]

/-- Additivity of `souleTwistedAction` in the integer twist exponent `j₁ + j₂`. -/
theorem souleTwistedAction_add (j₁ j₂ : ℤ) (n : ℕ) (u : (ZMod (p ^ n))ˣ) :
    modPowZModEnd p R layer n ((cyclotomicPowChar (p ^ n) j₁ u : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) *
        souleTwistedAction T j₂ n u = souleTwistedAction T (j₁ + j₂) n u := by
  change modPowZModEnd p R layer n _ * (modPowZModEnd p R layer n _ * modPowGalAction T n u) =
    modPowZModEnd p R layer n ((cyclotomicPowChar (p ^ n) (j₁ + j₂) u : _) : ZMod (p ^ n)) *
      modPowGalAction T n u
  rw [← mul_assoc, cyclotomicPowChar_add, Units.val_mul, map_mul]

/-- **Soulé's mod-`p ^ n` corestriction equivariance** for `souleTwistedAction`. -/
theorem modPowNormStep_souleTwistedAction (j : ℤ) (n : ℕ) (u : (ZMod (p ^ (n + 1)))ˣ)
    (q : ModPowLayer p R layer (n + 1)) :
    modPowNormStep T n (souleTwistedAction T j (n + 1) u q) =
      souleTwistedAction T j n (unitCastStep p n u) (modPowNormStep T n q) := by
  obtain ⟨c, hc⟩ := zmod_intCast_surjective (p ^ (n + 1))
    ((cyclotomicPowChar (p ^ (n + 1)) j u : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1)))
  have hc_red : (c : ZMod (p ^ n)) =
      ((cyclotomicPowChar (p ^ n) j (unitCastStep p n u) : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) := by
    have hmap := congrArg (zmodCastStep p n) hc
    rw [map_intCast] at hmap
    rw [hmap, ← coe_unitCastStep, unitCastStep, unitCastLe_cyclotomicPowChar p n.le_succ j u]
  refine Submodule.Quotient.induction_on (modPowSubmodule p R layer (n + 1)) q fun x ↦ ?_
  change modPowNormStep T n (modPowZModEnd p R layer (n + 1) _
      (modPowGalAction T (n + 1) u (modPowQuotientMk p R layer (n + 1) x))) =
    modPowZModEnd p R layer n _ (modPowGalAction T n (unitCastStep p n u)
      (modPowNormStep T n (modPowQuotientMk p R layer (n + 1) x)))
  rw [← hc, ← hc_red, modPowZModEnd_intCast, modPowZModEnd_intCast]
  simp only [LinearMap.smul_apply, one_apply_eq_self, map_smul]
  exact congrArg (fun y ↦ (c : R) • modPowQuotientMk p R layer n y) (T.normStep_galAction n u x)

/-- The `j`-th Soulé-twisted mod-`p ^ n` quotient tower over `(p, R)`. -/
def souleTwistedTower (j : ℤ) : CyclotomicNormTower p R (ModPowLayer p R layer) where
  galAction n := souleTwistedAction T j n
  normStep n := modPowNormStep T n
  normStep_galAction n u q := modPowNormStep_souleTwistedAction T j n u q

/-- **Soulé's mod-`p ^ n` norm compatibility theorem** in `souleTwistedTower T j`. -/
theorem isNormCompatible_modPowSeq (j : ℤ) {z : ∀ n, layer n} (hz : T.IsNormCompatible z) :
    (souleTwistedTower T j).IsNormCompatible (modPowSeq p R layer z) :=
  fun n ↦ congrArg (modPowQuotientMk p R layer n) (hz n)

end ModPowTowerOps

/-- Multiplicative hom `(ZMod q)ˣ →* (ZMod q)[(ZMod q)ˣ]` sending `u ↦ u^j [u]`. -/
noncomputable def souleGroupRingBasisHom (q : ℕ) (j : ℤ) :
    (ZMod q)ˣ →* MonoidAlgebra (ZMod q) (ZMod q)ˣ where
  toFun u := MonoidAlgebra.single u ((cyclotomicPowChar q j u : (ZMod q)ˣ) : ZMod q)
  map_one' := by
    change MonoidAlgebra.single 1 (((1 : (ZMod q)ˣ) ^ j : (ZMod q)ˣ) : ZMod q) = 1
    rw [one_zpow, Units.val_one]
    rfl
  map_mul' u v := by rw [MonoidAlgebra.single_mul_single, ← Units.val_mul, ← map_mul]

/-- Soulé's `j`-th group-ring twist ring endomorphism on `(ℤ/p^nℤ)[(ℤ/p^nℤ)ˣ]`. -/
noncomputable def souleGroupRingTwist (p n : ℕ) (j : ℤ) :
    MonoidAlgebra (ZMod (p ^ n)) (ZMod (p ^ n))ˣ →+*
      MonoidAlgebra (ZMod (p ^ n)) (ZMod (p ^ n))ˣ :=
  (MonoidAlgebra.liftNCAlgHom (Algebra.ofId (ZMod (p ^ n)) _)
    (souleGroupRingBasisHom (p ^ n) j) (fun r _ ↦ Algebra.commutes r _)).toRingHom

/-- Action of `souleGroupRingTwist` on a group-ring monomial `c • [u]`. -/
theorem souleGroupRingTwist_single (p n : ℕ) (j : ℤ) (u : (ZMod (p ^ n))ˣ) (c : ZMod (p ^ n)) :
    souleGroupRingTwist p n j (MonoidAlgebra.single u c) =
      MonoidAlgebra.single u
        (c * ((cyclotomicPowChar (p ^ n) j u : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) := by
  simp [souleGroupRingTwist, souleGroupRingBasisHom, Algebra.algebraMap_eq_smul_one]

/-- At `j = 0`, `souleGroupRingTwist` is the identity ring homomorphism. -/
@[simp]
theorem souleGroupRingTwist_zero (p n : ℕ) :
    souleGroupRingTwist p n 0 = RingHom.id (MonoidAlgebra (ZMod (p ^ n)) (ZMod (p ^ n))ˣ) := by
  apply MonoidAlgebra.ringHom_ext'
  · ext c
    simp [souleGroupRingTwist_single]
  · ext u : 1
    simp [souleGroupRingTwist_single]

/-- Composition law `Tw^(j₁) ∘ Tw^(j₂) = Tw^(j₁ + j₂)` for `souleGroupRingTwist`. -/
theorem souleGroupRingTwist_add (p n : ℕ) (j₁ j₂ : ℤ) :
    (souleGroupRingTwist p n j₁).comp (souleGroupRingTwist p n j₂) =
      souleGroupRingTwist p n (j₁ + j₂) := by
  apply MonoidAlgebra.ringHom_ext'
  · ext c
    simp [souleGroupRingTwist_single]
  · ext u : 1
    change souleGroupRingTwist p n j₁ (souleGroupRingTwist p n j₂ (MonoidAlgebra.single u 1)) =
      souleGroupRingTwist p n (j₁ + j₂) (MonoidAlgebra.single u 1)
    rw [souleGroupRingTwist_single, souleGroupRingTwist_single, souleGroupRingTwist_single,
      one_mul, one_mul, mul_comm ((cyclotomicPowChar (p ^ n) j₂ u : _) : ZMod (p ^ n)),
      ← Units.val_mul, ← cyclotomicPowChar_add]

/-- Ring automorphism `(ℤ/p^nℤ)[(ℤ/p^nℤ)ˣ] ≃+* (ℤ/p^nℤ)[(ℤ/p^nℤ)ˣ]` given by `j`-th Soulé twist. -/
noncomputable def souleGroupRingTwistEquiv (p n : ℕ) (j : ℤ) :
    MonoidAlgebra (ZMod (p ^ n)) (ZMod (p ^ n))ˣ ≃+*
      MonoidAlgebra (ZMod (p ^ n)) (ZMod (p ^ n))ˣ :=
  { souleGroupRingTwist p n j with
    invFun := souleGroupRingTwist p n (-j)
    left_inv := fun x ↦ by
      have h := RingHom.congr_fun (souleGroupRingTwist_add p n (-j) j) x
      rwa [neg_add_cancel, souleGroupRingTwist_zero, RingHom.id_apply] at h
    right_inv := fun x ↦ by
      have h := RingHom.congr_fun (souleGroupRingTwist_add p n j (-j)) x
      rwa [add_neg_cancel, souleGroupRingTwist_zero, RingHom.id_apply] at h }

/-- Canonical level-reduction ring hom `(ℤ/p^(n+1)ℤ)[(ℤ/p^(n+1)ℤ)ˣ] →+* (ℤ/p^nℤ)[(ℤ/p^nℤ)ˣ]`. -/
noncomputable def unitGroupAlgebraModPowStep (p n : ℕ) :
    MonoidAlgebra (ZMod (p ^ (n + 1))) (ZMod (p ^ (n + 1)))ˣ →+*
      MonoidAlgebra (ZMod (p ^ n)) (ZMod (p ^ n))ˣ :=
  (MonoidAlgebra.mapRingHom (ZMod (p ^ n))ˣ (zmodCastStep p n)).comp
    (MonoidAlgebra.mapDomainRingHom (ZMod (p ^ (n + 1))) (unitCastStep p n))

/-- `souleGroupRingTwist` commutes with level projection `unitGroupAlgebraModPowStep`. -/
theorem unitGroupAlgebraNormStep_souleGroupRingTwist (p n : ℕ) (j : ℤ)
    (x : MonoidAlgebra (ZMod (p ^ (n + 1))) (ZMod (p ^ (n + 1)))ˣ) :
    unitGroupAlgebraModPowStep p n (souleGroupRingTwist p (n + 1) j x) =
      souleGroupRingTwist p n j (unitGroupAlgebraModPowStep p n x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single u c =>
    simp only [souleGroupRingTwist_single, unitGroupAlgebraModPowStep, RingHom.comp_apply,
      MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.mapRingHom_single, map_mul]
    rw [← coe_unitCastStep, unitCastStep, unitCastLe_cyclotomicPowChar p n.le_succ j u]

end ModPowSouleTwist

section ConcreteTowersAndPadicTate

/-- Multiplicative map on `Multiplicative (ZMod m)` given by scaling by a unit `u : (ZMod m)ˣ`. -/
def mulZModScaleHom {m : ℕ} (u : (ZMod m)ˣ) :
    Multiplicative (ZMod m) →* Multiplicative (ZMod m) where
  toFun a := Multiplicative.ofAdd ((u : ZMod m) * Multiplicative.toAdd a)
  map_one' := by simp
  map_mul' a b := by rw [toAdd_mul, mul_add, ofAdd_add]

/-- Multiplicative map induced on `Multiplicative` by `zmodCastStep p n`. -/
def mulZModCastStepHom (p n : ℕ) :
    Multiplicative (ZMod (p ^ (n + 1))) →* Multiplicative (ZMod (p ^ n)) where
  toFun a := Multiplicative.ofAdd (zmodCastStep p n (Multiplicative.toAdd a))
  map_one' := by simp
  map_mul' a b := by rw [toAdd_mul, map_add, ofAdd_add]

/-- Concrete additive cyclotomic group-algebra tower `R[ℤ/p^nℤ]` over `(p, R)`. -/
noncomputable def groupAlgebraTower (p : ℕ) (R : Type*) [CommRing R] :
    CyclotomicNormTower p R (fun n ↦ MonoidAlgebra R (Multiplicative (ZMod (p ^ n)))) where
  galAction n :=
    { toFun := fun u ↦ (MonoidAlgebra.mapDomainAlgHom R R (mulZModScaleHom u)).toLinearMap
      map_one' := by
        ext a
        simp [mulZModScaleHom]
      map_mul' := fun u v ↦ by
        ext a
        simp [mulZModScaleHom, mul_assoc] }
  normStep n := (MonoidAlgebra.mapDomainAlgHom R R (mulZModCastStepHom p n)).toLinearMap
  normStep_galAction n u x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | single a r => simp [mulZModScaleHom, mulZModCastStepHom, coe_unitCastStep]

/-- The zero-residue basis sequence `[0]_{p^n} ∈ R[ℤ/p^nℤ]`. -/
noncomputable def groupAlgebraZeroBasis (p : ℕ) (R : Type*) [CommRing R] (n : ℕ) :
    MonoidAlgebra R (Multiplicative (ZMod (p ^ n))) :=
  MonoidAlgebra.single (Multiplicative.ofAdd (0 : ZMod (p ^ n))) (1 : R)

/-- Norm compatibility of `groupAlgebraZeroBasis`, non-zero at level `0` if `Nontrivial R`. -/
theorem isNormCompatible_groupAlgebraZeroBasis (p : ℕ) (R : Type*) [CommRing R] :
    (groupAlgebraTower p R).IsNormCompatible (groupAlgebraZeroBasis p R) ∧
      (Nontrivial R → groupAlgebraZeroBasis p R 0 ≠ 0) :=
  ⟨fun _ ↦ by simp [groupAlgebraTower, groupAlgebraZeroBasis, mulZModCastStepHom],
    fun ⟨x, y, hxy⟩ hzero ↦ hxy (by
      linear_combination (x - y) * MonoidAlgebra.single_eq_zero.mp hzero)⟩

/-- Concrete unit group-algebra tower `R[(ℤ/p^nℤ)ˣ]` over `(p, R)`. -/
noncomputable def unitGroupAlgebraTower (p : ℕ) (R : Type*) [CommRing R] :
    CyclotomicNormTower p R (fun n ↦ MonoidAlgebra R (ZMod (p ^ n))ˣ) where
  galAction n :=
    { toFun := fun u ↦ MonoidAlgebra.mapDomainLinearMap R R (fun v : (ZMod (p ^ n))ˣ ↦ u * v)
      map_one' := by
        ext v
        simp
      map_mul' := fun u w ↦ by
        ext v
        simp [mul_assoc] }
  normStep n := (MonoidAlgebra.mapDomainAlgHom R R (unitCastStep p n)).toLinearMap
  normStep_galAction n u x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | single v r => simp

/-- Unconditional norm compatibility of `[1]_{p^n} ∈ R[(ℤ/p^nℤ)ˣ]`. -/
theorem isNormCompatible_unitGroupAlgebraOne (p : ℕ) (R : Type*) [CommRing R] :
    (unitGroupAlgebraTower p R).IsNormCompatible (fun _ ↦ 1) :=
  fun _ ↦ by simp [unitGroupAlgebraTower]

/-- Finite `p^n`-torsion roots-of-unity tower realizing `TauCeti.PadicTateTwist p K` layers. -/
noncomputable def padicTateTwistTower (p : ℕ) (K : Type*) [CommMonoid K] :
    CyclotomicNormTower p ℤ (fun n ↦ TauCeti.TateModuleLevel p (Additive Kˣ) n) where
  galAction n :=
    { toFun := fun u ↦
        { toFun := fun x ↦ (u : ZMod (p ^ n)) • x
          map_add' := fun x y ↦ smul_add (u : ZMod (p ^ n)) x y
          map_smul' := fun c x ↦ (smul_comm c (u : ZMod (p ^ n)) x).symm }
      map_one' := LinearMap.ext fun x ↦ one_smul (ZMod (p ^ n)) x
      map_mul' := fun u v ↦ LinearMap.ext fun x ↦ by
        change ((u * v : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) • x =
          (u : ZMod (p ^ n)) • ((v : ZMod (p ^ n)) • x)
        rw [Units.val_mul, mul_smul] }
  normStep n := (TauCeti.tateModuleTransition p (Additive Kˣ) n).toIntLinearMap
  normStep_galAction n u x := by
    change TauCeti.tateModuleTransition p (Additive Kˣ) n ((u : ZMod (p ^ (n + 1))) • x) =
      ((unitCastStep p n u : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) •
        TauCeti.tateModuleTransition p (Additive Kˣ) n x
    let a : ZMod (p ^ (n + 1)) := (u : ZMod (p ^ (n + 1)))
    have ha : (u : ZMod (p ^ (n + 1))) = ((a.cast : ℤ) : ZMod (p ^ (n + 1))) :=
      a.intCast_zmod_cast.symm
    have hred : ((unitCastStep p n u : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) =
        ((a.cast : ℤ) : ZMod (p ^ n)) := by rw [coe_unitCastStep, ha, map_intCast]
    rw [ha, Int.cast_smul_eq_zsmul, map_zsmul, hred, Int.cast_smul_eq_zsmul]

/-- Finite-level projection sequence of an element of `TauCeti.PadicTateTwist p K`. -/
noncomputable def padicTateTwistToSeq {p : ℕ} {K : Type*} [CommMonoid K]
    (x : TauCeti.PadicTateTwist p K) (n : ℕ) : TauCeti.TateModuleLevel p (Additive Kˣ) n :=
  TauCeti.TateModule.proj n x

/-- Additive isomorphism `PadicTateTwist p K ≃+ normCompatibleSubmodule`. -/
noncomputable def padicTateTwistEquivNormCompatible (p : ℕ) (K : Type*) [CommMonoid K] :
    TauCeti.PadicTateTwist p K ≃+ (padicTateTwistTower p K).normCompatibleSubmodule where
  toFun x := ⟨padicTateTwistToSeq x, fun n ↦ by simp [padicTateTwistTower, padicTateTwistToSeq]⟩
  invFun z := TauCeti.TateModule.mk z.1 fun n ↦ by simpa [padicTateTwistTower] using z.2 n
  left_inv x := TauCeti.TateModule.ext fun n ↦ by simp [padicTateTwistToSeq]
  right_inv z := Subtype.ext <| funext fun n ↦ by simp [padicTateTwistToSeq]
  map_add' x y := Subtype.ext <| funext fun n ↦ map_add (TauCeti.TateModule.proj n) x y

/-- Galois compatibility between `PadicTateTwist.galoisRepresentation` and `padicTateTwistTower`. -/
theorem padicTateTwistToSeq_galoisRepresentation (p : ℕ) [Fact p.Prime] (F K : Type*)
    [Field F] [Field K] [Algebra F K]
    (σ : K ≃ₐ[F] K) (x : TauCeti.PadicTateTwist p K) (n : ℕ) :
    padicTateTwistToSeq (TauCeti.PadicTateTwist.galoisRepresentation (p := p) (F := F) σ x) n =
      (padicTateTwistTower p K).galAction n
        (Units.map (PadicInt.toZModPow n).toMonoidHom (cyclotomicCharacter K p σ.toRingEquiv))
        (padicTateTwistToSeq x n) := by
  simp [TauCeti.PadicTateTwist.galoisRepresentation_apply_eq_smul, padicTateTwistToSeq,
    padicTateTwistTower, TauCeti.TateModule.proj_smul]

end ConcreteTowersAndPadicTate

/-! ### 2. Tame prime-level Euler polynomial twist formula and squarefree induction -/

section TameEulerTwist

variable {R M G : Type*} [CommRing R] [AddCommGroup M] [Module R M] [CommGroup G]

/-- The `j`-th cyclotomic twist `ℓ_u ^ (-j) • φ` of `φ : Module.End R M`. -/
def twistedFrobInv (ℓu : Rˣ) (j : ℤ) (φ : Module.End R M) : Module.End R M :=
  ((ℓu ^ (-j) : Rˣ) : R) • φ

/-- Polynomial argument scaling `(scalePoly c P)(X) = P(c X)` in `R[X]`. -/
noncomputable def scalePoly (c : R) (P : R[X]) : R[X] := P.comp (Polynomial.C c * Polynomial.X)

/-- Untwisted quadratic modular Hecke Euler polynomial `1 - a_ℓ X + ε_ℓ ℓ_u^(k - 1) X^2`. -/
noncomputable def modularEulerPoly (aℓ εℓ : R) (ℓu : Rˣ) (k : ℕ) : R[X] :=
  1 - Polynomial.C aℓ * Polynomial.X +
    Polynomial.C (εℓ * ((ℓu ^ ((k : ℤ) - 1) : Rˣ) : R)) * Polynomial.X ^ 2

/-- `j`-twisted quadratic modular Hecke Euler polynomial in `R[X]`. -/
noncomputable def twistedModularEulerPoly (aℓ εℓ : R) (ℓu : Rˣ) (k : ℕ) (j : ℤ) : R[X] :=
  1 - Polynomial.C (aℓ * ((ℓu ^ (-j) : Rˣ) : R)) * Polynomial.X +
    Polynomial.C (εℓ * ((ℓu ^ ((k : ℤ) - 1 - 2 * j) : Rˣ) : R)) * Polynomial.X ^ 2

/-- Evaluated `j`-twisted quadratic modular Euler endomorphism `P_ℓ(ℓ_u^(-j) φ) ∈ End_R(M)`. -/
noncomputable def twistedEulerEnd (aℓ εℓ : R) (ℓu : Rˣ) (k : ℕ) (j : ℤ) (φ : Module.End R M) :
    Module.End R M := Polynomial.aeval (twistedFrobInv ℓu j φ) (modularEulerPoly aℓ εℓ ℓu k)

/-- Identity law for `twistedFrobInv` at `j = 0`. -/
@[simp]
theorem twistedFrobInv_zero (ℓu : Rˣ) (φ : Module.End R M) : twistedFrobInv ℓu 0 φ = φ := by
  simp [twistedFrobInv]

/-- Additivity of `twistedFrobInv` across successive twists `j₁` and `j₂`. -/
theorem twistedFrobInv_add (ℓu : Rˣ) (j₁ j₂ : ℤ) (φ : Module.End R M) :
    twistedFrobInv ℓu j₁ (twistedFrobInv ℓu j₂ φ) = twistedFrobInv ℓu (j₁ + j₂) φ := by
  simp only [twistedFrobInv, smul_smul, ← Units.val_mul, ← zpow_add]
  congr 3
  omega

/-- **General Euler polynomial twist evaluation identity** `P(ℓ_u^(-j) φ) = (S_{ℓ_u^(-j)} P)(φ)`. -/
theorem aeval_twistedFrobInv (ℓu : Rˣ) (j : ℤ) (φ : Module.End R M) (P : R[X]) :
    Polynomial.aeval (twistedFrobInv ℓu j φ) P =
      Polynomial.aeval φ (scalePoly ((ℓu ^ (-j) : Rˣ) : R) P) := by
  rw [scalePoly, Polynomial.aeval_comp]
  congr 1
  simp [twistedFrobInv, Algebra.algebraMap_eq_smul_one]

/-- Argument-scaling `modularEulerPoly` by `ℓ_u ^ (-j)` yields `twistedModularEulerPoly`. -/
theorem scalePoly_modularEulerPoly (aℓ εℓ : R) (ℓu : Rˣ) (k : ℕ) (j : ℤ) :
    scalePoly ((ℓu ^ (-j) : Rˣ) : R) (modularEulerPoly aℓ εℓ ℓu k) =
      twistedModularEulerPoly aℓ εℓ ℓu k j := by
  rw [scalePoly, modularEulerPoly, twistedModularEulerPoly]
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp]
  have hexp : ((ℓu ^ ((k : ℤ) - 1) : Rˣ) : R) * (((ℓu ^ (-j) : Rˣ) : R) ^ 2) =
      ((ℓu ^ ((k : ℤ) - 1 - 2 * j) : Rˣ) : R) := by
    rw [sq, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 2
    omega
  ext d
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one]
  congr 1
  · congr 1
    rw [← mul_assoc, ← Polynomial.C_mul]
  · rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, mul_assoc εℓ, hexp]

/-- Explicit operator evaluation of `modularEulerPoly` on `twistedFrobInv ℓu j φ`. -/
theorem aeval_twistedFrobInv_modularEulerPoly (aℓ εℓ : R) (ℓu : Rˣ) (k : ℕ) (j : ℤ)
    (φ : Module.End R M) :
    Polynomial.aeval (twistedFrobInv ℓu j φ) (modularEulerPoly aℓ εℓ ℓu k) =
      (1 : Module.End R M) - (aℓ * ((ℓu ^ (-j) : Rˣ) : R)) • φ +
        (εℓ * ((ℓu ^ ((k : ℤ) - 1 - 2 * j) : Rˣ) : R)) • (φ ^ 2) := by
  rw [aeval_twistedFrobInv, scalePoly_modularEulerPoly, twistedModularEulerPoly]
  simp only [map_add, map_sub, map_one, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]

/-- Critical-strip specialization (`1 ≤ j ≤ k - 1`) with critical duality `1 ≤ k - j ≤ k - 1`. -/
theorem aeval_twistedFrobInv_modularEulerPoly_of_mem_critical (aℓ εℓ : R) (ℓu : Rˣ) {k : ℕ} {j : ℤ}
    (hj_lo : 1 ≤ j) (hj_hi : j ≤ (k : ℤ) - 1) (φ : Module.End R M) :
    (1 ≤ (k : ℤ) - j ∧ (k : ℤ) - j ≤ (k : ℤ) - 1) ∧
      Polynomial.aeval (twistedFrobInv ℓu j φ) (modularEulerPoly aℓ εℓ ℓu k) =
        (1 : Module.End R M) - (aℓ * ((ℓu ^ (-j) : Rˣ) : R)) • φ +
          (εℓ * ((ℓu ^ ((k : ℤ) - 1 - 2 * j) : Rˣ) : R)) • (φ ^ 2) :=
  ⟨⟨by omega, by omega⟩, aeval_twistedFrobInv_modularEulerPoly aℓ εℓ ℓu k j φ⟩

/-- For positive weight `1 ≤ k`, `modularEulerPoly` agrees with natural-power `ℓ_u ^ (k - 1)`. -/
theorem modularEulerPoly_eq_natPow (aℓ εℓ : R) (ℓu : Rˣ) {k : ℕ} (hk : 1 ≤ k) :
    modularEulerPoly aℓ εℓ ℓu k = 1 - Polynomial.C aℓ * Polynomial.X +
      Polynomial.C (εℓ * (((ℓu ^ (k - 1) : Rˣ)) : R)) * Polynomial.X ^ 2 := by
  rw [modularEulerPoly, (by omega : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ)), zpow_natCast]

/-- Soulé's `j`-th character projection `Π_{χ, j} : (G →₀ M) →ₗ[R] M`. -/
noncomputable def souleCharProj (χ : G →* Rˣ) (j : ℤ) : (G →₀ M) →ₗ[R] M :=
  Finsupp.lsum R (fun g ↦ ((χ g ^ j : Rˣ) : R) • (LinearMap.id : M →ₗ[R] M))

/-- Combined wild-tame inverse Frobenius on `G →₀ M` translating indices by `γ_ℓ⁻¹`. -/
noncomputable def wildTameFrobInv (γℓ : G) (φ : Module.End R M) : Module.End R (G →₀ M) :=
  (Finsupp.lmapDomain M R (fun g : G ↦ γℓ⁻¹ * g)).comp (Finsupp.mapRange.linearMap φ)

/-- `souleCharProj χ j` intertwines `wildTameFrobInv γℓ φ` with `twistedFrobInv (χ γℓ) j φ`. -/
theorem souleCharProj_wildTameFrobInv (χ : G →* Rˣ) (j : ℤ) (γℓ : G) (φ : Module.End R M)
    (v : G →₀ M) :
    souleCharProj χ j (wildTameFrobInv γℓ φ v) =
      twistedFrobInv (χ γℓ) j φ (souleCharProj χ j v) := by
  have hlin : (souleCharProj χ j).comp (wildTameFrobInv γℓ φ) =
      (twistedFrobInv (χ γℓ) j φ).comp (souleCharProj χ j) := by
    ext g m
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, wildTameFrobInv,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, souleCharProj, Finsupp.lsum_single, LinearMap.smul_apply,
      LinearMap.id_apply, twistedFrobInv, map_smul]
    rw [map_mul, map_inv, mul_zpow, inv_zpow, zpow_neg, Units.val_mul, smul_smul, mul_comm]
  exact DFunLike.congr_fun hlin v

/-- `souleCharProj χ j` intertwines polynomial evaluation of `wildTameFrobInv`. -/
theorem souleCharProj_aeval_wildTameFrobInv (χ : G →* Rˣ) (j : ℤ) (γℓ : G) (φ : Module.End R M)
    (Q : R[X]) (v : G →₀ M) :
    souleCharProj χ j (Polynomial.aeval (wildTameFrobInv γℓ φ) Q v) =
      Polynomial.aeval (twistedFrobInv (χ γℓ) j φ) Q (souleCharProj χ j v) := by
  induction Q using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ih₁, ih₂]
  | monomial d c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, LinearMap.smul_apply, map_smul]
    congr 1
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        souleCharProj_wildTameFrobInv, ih]

/-- Predicate that `z : ℕ → M` satisfies the `j`-twisted tame Euler norm relation outside `B`. -/
def IsTameEulerNormFamily (B : ℕ) (tameNorm : ℕ → ℕ → (M →ₗ[R] M)) (φ : ℕ → Module.End R M)
    (aℓ εℓ : ℕ → R) (ℓu : ℕ → Rˣ) (k : ℕ) (j : ℤ) (z : ℕ → M) : Prop :=
  ∀ ⦃m ℓ : ℕ⦄, Squarefree m → m.Coprime B → ℓ.Prime → ℓ.Coprime B → ¬ (ℓ ∣ m) →
    tameNorm m ℓ (z (m * ℓ)) =
      ((1 : Module.End R M) - (aℓ ℓ * ((ℓu ℓ ^ (-j) : Rˣ) : R)) • φ ℓ +
        (εℓ ℓ * ((ℓu ℓ ^ ((k : ℤ) - 1 - 2 * j) : Rˣ) : R)) • (φ ℓ ^ 2)) (z m)

/-- **Kato's tame Euler polynomial twist formula** (`j ∈ ℤ`) under `souleCharProj χ j`. -/
theorem souleCharProj_tameNorm_modularEuler (χ : G →* Rˣ) (j : ℤ) (N : M →ₗ[R] M)
    (φ : Module.End R M) (γℓ : G) (aℓ εℓ : R) (k : ℕ) {Z_mℓ Z_m : G →₀ M}
    (hrel : Finsupp.mapRange.linearMap N Z_mℓ =
      Polynomial.aeval (wildTameFrobInv γℓ φ) (modularEulerPoly aℓ εℓ (χ γℓ) k) Z_m) :
    N (souleCharProj χ j Z_mℓ) =
      ((1 : Module.End R M) - (aℓ * ((χ γℓ ^ (-j) : Rˣ) : R)) • φ +
        (εℓ * ((χ γℓ ^ ((k : ℤ) - 1 - 2 * j) : Rˣ) : R)) • (φ ^ 2))
        (souleCharProj χ j Z_m) := by
  have hcommN : (souleCharProj χ j).comp (Finsupp.mapRange.linearMap N) =
      N.comp (souleCharProj χ j) := by
    ext g m
    simp [souleCharProj]
  rw [← LinearMap.comp_apply, ← hcommN, LinearMap.comp_apply, hrel,
    souleCharProj_aeval_wildTameFrobInv, aeval_twistedFrobInv_modularEulerPoly]

/-- Untwisted (`j = 0`) specialization of `souleCharProj_tameNorm_modularEuler`. -/
theorem untwisted_tameNorm_modularEuler (χ : G →* Rˣ) (N : M →ₗ[R] M) (φ : Module.End R M)
    (γℓ : G) (aℓ εℓ : R) (k : ℕ) {Z_mℓ Z_m : G →₀ M}
    (hrel : Finsupp.mapRange.linearMap N Z_mℓ =
      Polynomial.aeval (wildTameFrobInv γℓ φ) (modularEulerPoly aℓ εℓ (χ γℓ) k) Z_m) :
    N (souleCharProj χ 0 Z_mℓ) =
      ((1 : Module.End R M) - aℓ • φ + (εℓ * ((χ γℓ ^ ((k : ℤ) - 1) : Rˣ) : R)) • (φ ^ 2))
        (souleCharProj χ 0 Z_m) := by
  simpa using souleCharProj_tameNorm_modularEuler χ 0 N φ γℓ aℓ εℓ k hrel

/-- Projecting a wild-equivariant tame family via `souleCharProj` yields `IsTameEulerNormFamily`. -/
theorem isTameEulerNormFamily_souleCharProj (B : ℕ) (χ : G →* Rˣ)
    (tameNorm : ℕ → ℕ → (M →ₗ[R] M)) (φ : ℕ → Module.End R M) (γ : ℕ → G) (aℓ εℓ : ℕ → R)
    (k : ℕ) (j : ℤ) (Z : ℕ → (G →₀ M))
    (hZ : ∀ ⦃m ℓ : ℕ⦄, Squarefree m → m.Coprime B → ℓ.Prime → ℓ.Coprime B → ¬ (ℓ ∣ m) →
      Finsupp.mapRange.linearMap (tameNorm m ℓ) (Z (m * ℓ)) =
        Polynomial.aeval (wildTameFrobInv (γ ℓ) (φ ℓ))
          (modularEulerPoly (aℓ ℓ) (εℓ ℓ) (χ (γ ℓ)) k) (Z m)) :
    IsTameEulerNormFamily B tameNorm φ aℓ εℓ (fun ℓ ↦ χ (γ ℓ)) k j
      (fun m ↦ souleCharProj χ j (Z m)) :=
  fun _ _ hsq hmB hℓp hℓB hndvd ↦
    souleCharProj_tameNorm_modularEuler χ j _ _ _ _ _ k (hZ hsq hmB hℓp hℓB hndvd)

/-- Polynomial evaluations of commuting endomorphisms in `Module.End R M` commute. -/
theorem commute_aeval_of_commute {f₁ f₂ : Module.End R M} (hc : Commute f₁ f₂) (P₁ P₂ : R[X]) :
    Commute (Polynomial.aeval f₁ P₁) (Polynomial.aeval f₂ P₂) := by
  induction P₁ using Polynomial.induction_on' with
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [map_add]
    exact ih₁.add_left ih₂
  | monomial d₁ c₁ =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    refine Commute.smul_left ?_ c₁
    induction P₂ using Polynomial.induction_on' with
    | add R₁ R₂ jh₁ jh₂ =>
      rw [map_add]
      exact jh₁.add_right jh₂
    | monomial d₂ c₂ =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact (hc.pow_pow d₁ d₂).smul_right c₂

/-- Twisted modular Euler endomorphisms attached to commuting Frobenii commute. -/
theorem commute_twistedEulerEnd {φ₁ φ₂ : Module.End R M} (hc : Commute φ₁ φ₂)
    (a₁ ε₁ a₂ ε₂ : R) (u₁ u₂ : Rˣ) (k : ℕ) (j : ℤ) :
    Commute (twistedEulerEnd a₁ ε₁ u₁ k j φ₁) (twistedEulerEnd a₂ ε₂ u₂ k j φ₂) :=
  commute_aeval_of_commute ((hc.smul_left _).smul_right _) _ _

/-- Concrete Euler-product family `m ↦ (∏_{q ∈ m.primeFactors} P_{q, j}(φ_q))(v₀)` (`0` at `0`). -/
noncomputable def eulerProdFamily (φ : ℕ → Module.End R M)
    (hcomm : ∀ ℓ₁ ℓ₂, Commute (φ ℓ₁) (φ ℓ₂)) (aℓ εℓ : ℕ → R) (ℓu : ℕ → Rˣ) (k : ℕ) (j : ℤ)
    (v₀ : M) (m : ℕ) : M :=
  if m = 0 then 0
  else (m.primeFactors.noncommProd (fun q ↦ twistedEulerEnd (aℓ q) (εℓ q) (ℓu q) k j (φ q))
    (fun q₁ _ q₂ _ _ ↦ commute_twistedEulerEnd (hcomm q₁ q₂) _ _ _ _ _ _ k j)) v₀

/-- Unconditional concrete producer for `IsTameEulerNormFamily` evaluating to `v₀` at `m = 1`. -/
theorem isTameEulerNormFamily_eulerProdFamily (B : ℕ) (φ : ℕ → Module.End R M)
    (hcomm : ∀ ℓ₁ ℓ₂, Commute (φ ℓ₁) (φ ℓ₂)) (aℓ εℓ : ℕ → R) (ℓu : ℕ → Rˣ) (k : ℕ) (j : ℤ)
    (v₀ : M) :
    IsTameEulerNormFamily B (fun _ _ ↦ LinearMap.id) φ aℓ εℓ ℓu k j
      (eulerProdFamily φ hcomm aℓ εℓ ℓu k j v₀) ∧
      eulerProdFamily φ hcomm aℓ εℓ ℓu k j v₀ 1 = v₀ := by
  refine ⟨fun m ℓ hsq _ hℓp _ hndvd ↦ ?_, by simp [eulerProdFamily]⟩
  have hm0 : m ≠ 0 := hsq.ne_zero
  have hmℓ0 : m * ℓ ≠ 0 := mul_ne_zero hm0 hℓp.ne_zero
  have hmem : ℓ ∉ m.primeFactors := fun h ↦ hndvd (Nat.mem_primeFactors.mp h).2.1
  have hpf : (m * ℓ).primeFactors = insert ℓ m.primeFactors := by
    rw [Nat.primeFactors_mul hm0 hℓp.ne_zero, hℓp.primeFactors, Finset.union_comm,
      Finset.singleton_union]
  simp only [eulerProdFamily, hm0, hmℓ0, ↓reduceIte, LinearMap.id_apply]
  let F : ℕ → Module.End R M := fun q ↦ twistedEulerEnd (aℓ q) (εℓ q) (ℓu q) k j (φ q)
  have hc : ∀ q₁ q₂, Commute (F q₁) (F q₂) :=
    fun q₁ q₂ ↦ commute_twistedEulerEnd (hcomm q₁ q₂) _ _ _ _ _ _ k j
  rw [(Finset.noncommProd_congr hpf (fun q _ ↦ (rfl : F q = F q)) fun q₁ _ q₂ _ _ ↦ hc q₁ q₂).trans
    (Finset.noncommProd_insert_of_notMem m.primeFactors ℓ F (fun q₁ _ q₂ _ _ ↦ hc q₁ q₂) hmem),
    mul_apply_eq_comp]
  exact DFunLike.congr_fun (aeval_twistedFrobInv_modularEulerPoly _ _ _ k j (φ ℓ)) _

/-- Iterated tame norm composition along a list of primes `L : List ℕ`. -/
def iteratedTameNorm (tameNorm : ℕ → ℕ → (M →ₗ[R] M)) : List ℕ → Module.End R M
  | [] => 1
  | ℓ :: L => (iteratedTameNorm tameNorm L).comp (tameNorm L.prod ℓ)

private lemma squarefree_and_coprime_list_prod {B : ℕ} :
    ∀ {L : List ℕ}, L.Nodup → (∀ q ∈ L, q.Prime ∧ q.Coprime B) →
      Squarefree L.prod ∧ L.prod.Coprime B
  | [], _, _ => ⟨squarefree_one, Nat.coprime_one_left B⟩
  | ℓ :: L, hnodup, hall => by
    obtain ⟨hnotmem, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hℓ : ℓ.Prime ∧ ℓ.Coprime B := hall ℓ List.mem_cons_self
    have hall' : ∀ q ∈ L, q.Prime ∧ q.Coprime B := fun q hq ↦ hall q (List.mem_cons_of_mem ℓ hq)
    obtain ⟨hsqL, hcopL⟩ := squarefree_and_coprime_list_prod hnodup' hall'
    have hcop_ℓL : ℓ.Coprime L.prod := Nat.coprime_list_prod_right_iff.mpr fun q hq ↦
      (Nat.coprime_primes hℓ.1 (hall' q hq).1).mpr fun heq ↦ hnotmem (heq ▸ hq)
    rw [List.prod_cons]
    exact ⟨(Nat.squarefree_mul hcop_ℓL).mpr ⟨hℓ.1.squarefree, hsqL⟩, hℓ.2.mul_left hcopL⟩

private lemma iteratedTameNorm_commute_end (tameNorm : ℕ → ℕ → (M →ₗ[R] M)) (f : Module.End R M)
    (hcomm : ∀ m q, Commute (tameNorm m q) f) : ∀ L, Commute (iteratedTameNorm tameNorm L) f
  | [] => Commute.one_left f
  | ℓ :: L => (iteratedTameNorm_commute_end tameNorm f hcomm L).mul_left (hcomm L.prod ℓ)

section SquarefreeInduction

variable {B : ℕ} {tameNorm : ℕ → ℕ → (M →ₗ[R] M)} {φ : ℕ → Module.End R M}
  {aℓ εℓ : ℕ → R} {ℓu : ℕ → Rˣ} {k : ℕ} {j : ℤ} {z : ℕ → M}

/-- **Multi-prime squarefree tame norm induction** along any duplicate-free tame prime list `L`. -/
theorem iteratedTameNorm_twisted_eq_listProd
    (hz : IsTameEulerNormFamily B tameNorm φ aℓ εℓ ℓu k j z)
    (hcomm_norm : ∀ m q ℓ, Commute (tameNorm m q) (φ ℓ))
    {L : List ℕ} (hnodup : L.Nodup) (htame : ∀ q ∈ L, q.Prime ∧ q.Coprime B) :
    iteratedTameNorm tameNorm L (z L.prod) =
      (L.map (fun ℓ ↦ twistedEulerEnd (aℓ ℓ) (εℓ ℓ) (ℓu ℓ) k j (φ ℓ))).prod (z 1) := by
  induction L with
  | nil => simp [iteratedTameNorm]
  | cons ℓ L ih =>
    obtain ⟨hnotmem, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hℓ : ℓ.Prime ∧ ℓ.Coprime B := htame ℓ List.mem_cons_self
    have htame' : ∀ q ∈ L, q.Prime ∧ q.Coprime B := fun q hq ↦ htame q (List.mem_cons_of_mem ℓ hq)
    obtain ⟨hsqL, hcopL⟩ := squarefree_and_coprime_list_prod hnodup' htame'
    have hcop : ℓ.Coprime L.prod := Nat.coprime_list_prod_right_iff.mpr fun q hq ↦
      (Nat.coprime_primes hℓ.1 (htame' q hq).1).mpr fun heq ↦ hnotmem (heq ▸ hq)
    have hndvd : ¬ (ℓ ∣ L.prod) := fun hdvd ↦
      hℓ.1.not_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hdvd))
    rw [List.prod_cons, mul_comm ℓ L.prod, iteratedTameNorm, LinearMap.comp_apply,
      hz hsqL hcopL hℓ.1 hℓ.2 hndvd, ← aeval_twistedFrobInv_modularEulerPoly]
    change iteratedTameNorm tameNorm L
      (twistedEulerEnd (aℓ ℓ) (εℓ ℓ) (ℓu ℓ) k j (φ ℓ) (z L.prod)) = _
    have hc1 : Commute (iteratedTameNorm tameNorm L) (twistedFrobInv (ℓu ℓ) j (φ ℓ)) :=
      (iteratedTameNorm_commute_end tameNorm (φ ℓ) (fun m q ↦ hcomm_norm m q ℓ) L).smul_right _
    have hcommP : Commute (iteratedTameNorm tameNorm L)
        (twistedEulerEnd (aℓ ℓ) (εℓ ℓ) (ℓu ℓ) k j (φ ℓ)) := by
      simpa [twistedEulerEnd] using
        commute_aeval_of_commute hc1 Polynomial.X (modularEulerPoly (aℓ ℓ) (εℓ ℓ) (ℓu ℓ) k)
    have happ := LinearMap.congr_fun hcommP.eq (z L.prod)
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at happ
    rw [happ, ih hnodup' htame', List.map_cons, List.prod_cons, mul_apply_eq_comp]

/-- **Order independence of squarefree tame norm reduction** under list permutations. -/
theorem iteratedTameNorm_perm_eq (hz : IsTameEulerNormFamily B tameNorm φ aℓ εℓ ℓu k j z)
    (hcomm_norm : ∀ m q ℓ, Commute (tameNorm m q) (φ ℓ)) (hcomm_φ : ∀ ℓ₁ ℓ₂, Commute (φ ℓ₁) (φ ℓ₂))
    {L₁ L₂ : List ℕ} (hperm : L₁.Perm L₂) (hnodup₁ : L₁.Nodup)
    (htame₁ : ∀ q ∈ L₁, q.Prime ∧ q.Coprime B) :
    iteratedTameNorm tameNorm L₁ (z L₁.prod) = iteratedTameNorm tameNorm L₂ (z L₂.prod) := by
  have hnodup₂ : L₂.Nodup := hperm.nodup_iff.mp hnodup₁
  have htame₂ : ∀ q ∈ L₂, q.Prime ∧ q.Coprime B := fun q hq ↦ htame₁ q (hperm.mem_iff.mpr hq)
  rw [iteratedTameNorm_twisted_eq_listProd hz hcomm_norm hnodup₁ htame₁,
    iteratedTameNorm_twisted_eq_listProd hz hcomm_norm hnodup₂ htame₂]
  let F : ℕ → Module.End R M := fun ℓ ↦ twistedEulerEnd (aℓ ℓ) (εℓ ℓ) (ℓu ℓ) k j (φ ℓ)
  have hcommF : ∀ q₁ q₂, Commute (F q₁) (F q₂) :=
    fun q₁ q₂ ↦ commute_twistedEulerEnd (hcomm_φ q₁ q₂) _ _ _ _ _ _ k j
  have hfin_eq : L₁.toFinset = L₂.toFinset := by
    ext q
    simp [hperm.mem_iff]
  rw [← Finset.noncommProd_toFinset L₁ F (fun q₁ _ q₂ _ _ ↦ hcommF q₁ q₂) hnodup₁,
    ← Finset.noncommProd_toFinset L₂ F (fun q₁ _ q₂ _ _ ↦ hcommF q₁ q₂) hnodup₂]
  exact congrArg (fun op : Module.End R M ↦ op (z 1))
    (Finset.noncommProd_congr hfin_eq (fun _ _ ↦ rfl) _)

/-- **Finset formulation of multi-prime squarefree tame norm induction** over `S : Finset ℕ`. -/
theorem iteratedTameNorm_finset_eq_noncommProd
    (hz : IsTameEulerNormFamily B tameNorm φ aℓ εℓ ℓu k j z)
    (hcomm_norm : ∀ m q ℓ, Commute (tameNorm m q) (φ ℓ)) (hcomm_φ : ∀ ℓ₁ ℓ₂, Commute (φ ℓ₁) (φ ℓ₂))
    (S : Finset ℕ) (htame : ∀ q ∈ S, q.Prime ∧ q.Coprime B)
    {L : List ℕ} (hnodup : L.Nodup) (hS : L.toFinset = S) :
    iteratedTameNorm tameNorm L (z (∏ ℓ ∈ S, ℓ)) =
      (S.noncommProd (fun ℓ ↦ twistedEulerEnd (aℓ ℓ) (εℓ ℓ) (ℓu ℓ) k j (φ ℓ))
        (fun q₁ _ q₂ _ _ ↦ commute_twistedEulerEnd (hcomm_φ q₁ q₂) _ _ _ _ _ _ k j)) (z 1) := by
  have hprod_S : (∏ ℓ ∈ S, ℓ) = L.prod := by
    rw [← hS, List.prod_toFinset _ hnodup]
    simp
  rw [hprod_S, iteratedTameNorm_twisted_eq_listProd hz hcomm_norm hnodup
    (fun q hq ↦ htame q (hS ▸ List.mem_toFinset.mpr hq)), ← Finset.noncommProd_toFinset L _
    (fun q₁ _ q₂ _ _ ↦ commute_twistedEulerEnd (hcomm_φ q₁ q₂) _ _ _ _ _ _ k j) hnodup]
  exact congrArg (fun op : Module.End R M ↦ op (z 1))
    (Finset.noncommProd_congr hS (fun _ _ ↦ rfl) _)

end SquarefreeInduction

end TameEulerTwist

/-! ### 3. Wild `p`-level `U_p`-stabilization and norm-compatible Iwasawa classes -/

section WildUpStabilization
universe u v
variable {p : ℕ} {R : Type u} [CommRing R] {layer : ℕ → Type v}
  [∀ n, AddCommGroup (layer n)] [∀ n, Module R (layer n)]

/-- Three-term wild Hecke recurrence `N_{n+1}(z_{n+2}) = a_p • z_{n+1} - δ_p • ι_n(z_n)`. -/
def IsWildHeckeNormFamily (T : CyclotomicNormTower p R layer)
    (incStep : ∀ n, layer n →ₗ[R] layer (n + 1)) (ap δp : R) (z : ∀ n, layer n) : Prop :=
  ∀ n, T.normStep (n + 1) (z (n + 2)) = ap • z (n + 1) - δp • incStep n (z n)

/-- Companion Hecke root `β_p := a_p - α_p` of `X^2 - a_p X + δ_p`. -/
def companionHeckeRoot (ap : R) (αp : Rˣ) : R := ap - (αp : R)

/-- Unscaled `p`-stabilized difference `w_{n+1} := z_{n+1} - β_p • incStep n (z n)`. -/
def unscaledStabilizedStep (incStep : ∀ n, layer n →ₗ[R] layer (n + 1)) (ap : R) (αp : Rˣ)
    (z : ∀ n, layer n) (n : ℕ) : layer (n + 1) :=
  z (n + 1) - companionHeckeRoot ap αp • incStep n (z n)

/-- Coleman-ordinary `α_p`-stabilized sequence `z̃_n ∈ layer n` (`n ≥ 0`). -/
def pStabilizedSeq (T : CyclotomicNormTower p R layer)
    (incStep : ∀ n, layer n →ₗ[R] layer (n + 1)) (ap : R) (αp : Rˣ)
    (z : ∀ n, layer n) : ∀ n, layer n
  | 0 => ((αp⁻¹ : Rˣ) : R) • (T.normStep 0 (z 1) - companionHeckeRoot ap αp • z 0)
  | n + 1 => ((αp ^ (-((n : ℤ) + 1)) : Rˣ) : R) • unscaledStabilizedStep incStep ap αp z n

/-- Sum Vieta identity `α_p + β_p = a_p` for `companionHeckeRoot`. -/
theorem companionHeckeRoot_add (ap : R) (αp : Rˣ) : (αp : R) + companionHeckeRoot ap αp = ap :=
  add_sub_cancel _ _

/-- Product Vieta identity `α_p * β_p = δ_p` whenever `α_p^2 - a_p α_p + δ_p = 0`. -/
theorem mul_companionHeckeRoot {ap δp : R} {αp : Rˣ}
    (hroot : (αp : R) ^ 2 - ap * (αp : R) + δp = 0) :
    (αp : R) * companionHeckeRoot ap αp = δp := by
  rw [companionHeckeRoot]
  linear_combination -hroot

/-- `companionHeckeRoot ap αp` satisfies the quadratic equation `β_p^2 - a_p β_p + δ_p = 0`. -/
theorem companionHeckeRoot_quadratic {ap δp : R} {αp : Rˣ}
    (hroot : (αp : R) ^ 2 - ap * (αp : R) + δp = 0) :
    companionHeckeRoot ap αp ^ 2 - ap * companionHeckeRoot ap αp + δp = 0 := by
  rw [companionHeckeRoot]
  linear_combination hroot

section StabilizationTheorems

variable (T : CyclotomicNormTower p R layer) (incStep : ∀ n, layer n →ₗ[R] layer (n + 1))

/-- Exact `U_p`-eigenvalue corestriction step `N_{n+1}(w_{n+2}) = α_p • w_{n+1}`. -/
theorem normStep_unscaledStabilizedStep (hsec : ∀ n x, T.normStep n (incStep n x) = x)
    {ap δp : R} {αp : Rˣ} (hroot : (αp : R) ^ 2 - ap * (αp : R) + δp = 0)
    {z : ∀ n, layer n} (hz : IsWildHeckeNormFamily T incStep ap δp z) (n : ℕ) :
    T.normStep (n + 1) (unscaledStabilizedStep incStep ap αp z (n + 1)) =
      (αp : R) • unscaledStabilizedStep incStep ap αp z n := by
  have h1 : (ap • z (n + 1) - δp • incStep n (z n)) - companionHeckeRoot ap αp • z (n + 1) =
      (ap - companionHeckeRoot ap αp) • z (n + 1) -
        ((αp : R) * companionHeckeRoot ap αp) • incStep n (z n) := by
    rw [mul_companionHeckeRoot hroot, sub_smul]
    abel
  have hdiff : ap - companionHeckeRoot ap αp = (αp : R) := sub_sub_cancel ap (αp : R)
  rw [unscaledStabilizedStep, unscaledStabilizedStep, map_sub, map_smul, hsec (n + 1) (z (n + 1)),
    hz n, h1, hdiff, mul_smul, ← smul_sub]

/-- Weighted inclusion variant when `N_n(ι_n(x)) = c • x` and `α_p^2 - a_p α_p + c * δ_p = 0`. -/
theorem normStep_weightedStabilizedStep (c : R) (hsec : ∀ n x, T.normStep n (incStep n x) = c • x)
    {ap δp : R} {αp : Rˣ} (hroot : (αp : R) ^ 2 - ap * (αp : R) + c * δp = 0)
    {z : ∀ n, layer n} (hz : IsWildHeckeNormFamily T incStep ap δp z) (n : ℕ) :
    let γ : R := ((αp⁻¹ : Rˣ) : R) * δp
    T.normStep (n + 1) (z (n + 2) - γ • incStep (n + 1) (z (n + 1))) =
      (αp : R) • (z (n + 1) - γ • incStep n (z n)) := by
  intro γ
  have hcγ : ap - c * γ = (αp : R) := by
    change ap - c * (((αp⁻¹ : Rˣ) : R) * δp) = (αp : R)
    linear_combination -((αp⁻¹ : Rˣ) : R) * hroot - (ap - (αp : R)) * Units.mul_inv αp
  have hαγ : (αp : R) * γ = δp := by
    change (αp : R) * (((αp⁻¹ : Rˣ) : R) * δp) = δp
    linear_combination δp * Units.mul_inv αp
  have h1 : (ap • z (n + 1) - δp • incStep n (z n)) - (γ * c) • z (n + 1) =
      (ap - c * γ) • z (n + 1) - ((αp : R) * γ) • incStep n (z n) := by
    rw [mul_comm γ c, hαγ, sub_smul]
    abel
  rw [map_sub, map_smul, hsec (n + 1) (z (n + 1)), hz n, smul_smul, h1, hcγ, mul_smul, ← smul_sub]

/-- **Coleman-ordinary `U_p`-stabilization theorem** yielding `T.IsNormCompatible`. -/
theorem isNormCompatible_pStabilizedSeq (hsec : ∀ n x, T.normStep n (incStep n x) = x)
    {ap δp : R} {αp : Rˣ} (hroot : (αp : R) ^ 2 - ap * (αp : R) + δp = 0)
    {z : ∀ n, layer n} (hz : IsWildHeckeNormFamily T incStep ap δp z) :
    T.IsNormCompatible (pStabilizedSeq T incStep ap αp z) := by
  rintro (_ | m)
  · simp only [pStabilizedSeq, Nat.cast_zero, zero_add, zpow_neg_one, unscaledStabilizedStep,
      map_smul, map_sub, hsec 0 (z 0)]
  · simp only [pStabilizedSeq, map_smul]
    rw [normStep_unscaledStabilizedStep T incStep hsec hroot hz m, smul_smul]
    congr 1
    have h1 : (αp : R) = ((αp ^ (1 : ℤ) : Rˣ) : R) := by rw [zpow_one]
    have hexp_eq : -(((m + 1 : ℕ) : ℤ) + 1) + 1 = -((m : ℤ) + 1) := by
      push_cast
      omega
    conv_lhs => rw [h1]
    rw [← Units.val_mul, ← zpow_add, hexp_eq]

/-- Base-level Euler multiplier formula `pStabilizedSeq ... 0 = z_0 - β_p • f_0(z_0)`. -/
theorem pStabilizedSeq_zero_of_goodEuler
    {ap δp : R} {αp : Rˣ} (hroot : (αp : R) ^ 2 - ap * (αp : R) + δp = 0)
    (f₀ : layer 0 →ₗ[R] layer 0) {z : ∀ n, layer n}
    (hz0 : T.normStep 0 (z 1) = ap • z 0 - δp • f₀ (z 0)) :
    pStabilizedSeq T incStep ap αp z 0 = z 0 - companionHeckeRoot ap αp • f₀ (z 0) := by
  have h1 : (ap • z 0 - δp • f₀ (z 0)) - companionHeckeRoot ap αp • z 0 =
      (ap - companionHeckeRoot ap αp) • z 0 -
        ((αp : R) * companionHeckeRoot ap αp) • f₀ (z 0) := by
    rw [mul_companionHeckeRoot hroot, sub_smul]
    abel
  have hdiff : ap - companionHeckeRoot ap αp = (αp : R) := sub_sub_cancel ap (αp : R)
  simp only [pStabilizedSeq, hz0]
  rw [h1, hdiff, mul_smul, ← smul_sub, smul_smul, Units.inv_mul, one_smul]

/-- Galois equivariance of `pStabilizedSeq` at positive levels when `incStep` is equivariant. -/
theorem galAction_pStabilizedSeq
    (hinc_gal : ∀ n (u : (ZMod (p ^ (n + 1)))ˣ) x,
      T.galAction (n + 1) u (incStep n x) = incStep n (T.galAction n (unitCastStep p n u) x))
    (ap : R) (αp : Rˣ) (z : ∀ n, layer n) (n : ℕ) (u : (ZMod (p ^ (n + 1)))ˣ) :
    T.galAction (n + 1) u (pStabilizedSeq T incStep ap αp z (n + 1)) =
      ((αp ^ (-((n : ℤ) + 1)) : Rˣ) : R) •
        (T.galAction (n + 1) u (z (n + 1)) -
          companionHeckeRoot ap αp • incStep n (T.galAction n (unitCastStep p n u) (z n))) := by
  simp only [pStabilizedSeq, unscaledStabilizedStep, map_smul, map_sub, hinc_gal]

end StabilizationTheorems

end WildUpStabilization

section WildUpGroupAlgebra

variable (p : ℕ) (R : Type*) [CommRing R]

/-- Canonical zero-representative `R`-linear section `R[ℤ/p^nℤ] →ₗ[R] R[ℤ/p^(n+1)ℤ]` (`p ≥ 1`). -/
noncomputable def groupAlgebraIncStep (n : ℕ) :
    MonoidAlgebra R (Multiplicative (ZMod (p ^ n))) →ₗ[R]
      MonoidAlgebra R (Multiplicative (ZMod (p ^ (n + 1)))) :=
  MonoidAlgebra.mapDomainLinearMap R R (fun b : Multiplicative (ZMod (p ^ n)) ↦
    Multiplicative.ofAdd (((Multiplicative.toAdd b).val : ℕ) : ZMod (p ^ (n + 1))))

/-- `groupAlgebraIncStep` is a right inverse to `(groupAlgebraTower p R).normStep` (`p ≥ 1`). -/
theorem normStep_groupAlgebraIncStep [NeZero p] (n : ℕ)
    (x : MonoidAlgebra R (Multiplicative (ZMod (p ^ n)))) :
    (groupAlgebraTower p R).normStep n (groupAlgebraIncStep p R n x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single b r =>
    simp only [groupAlgebraTower, groupAlgebraIncStep, MonoidAlgebra.mapDomainLinearMap_single,
      AlgHom.toLinearMap_apply, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single, mulZModCastStepHom, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd]
    rw [map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]

/-- Concrete inductively defined three-term Hecke family in `groupAlgebraTower p R`. -/
noncomputable def groupAlgebraHeckeFamily (αp : Rˣ) (βp : R) :
    ∀ n, MonoidAlgebra R (Multiplicative (ZMod (p ^ n)))
  | 0 => groupAlgebraZeroBasis p R 0
  | n + 1 => (((αp : R) ^ (n + 1)) • groupAlgebraZeroBasis p R (n + 1)) +
      βp • groupAlgebraIncStep p R n (groupAlgebraHeckeFamily αp βp n)

/-- Concrete unconditional producer for `IsWildHeckeNormFamily` on `groupAlgebraTower p R`. -/
theorem isWildHeckeNormFamily_groupAlgebra [NeZero p] (αp : Rˣ) (βp : R) :
    IsWildHeckeNormFamily (groupAlgebraTower p R) (groupAlgebraIncStep p R)
      ((αp : R) + βp) ((αp : R) * βp) (groupAlgebraHeckeFamily p R αp βp) := fun n ↦ by
  have hnorm0 := (isNormCompatible_groupAlgebraZeroBasis p R).1 (n + 1)
  have hstep : groupAlgebraHeckeFamily p R αp βp (n + 1) -
      βp • groupAlgebraIncStep p R n (groupAlgebraHeckeFamily p R αp βp n) =
      ((αp : R) ^ (n + 1)) • groupAlgebraZeroBasis p R (n + 1) := by simp [groupAlgebraHeckeFamily]
  have hpow : (αp : R) ^ (n + 2) = (αp : R) * (αp : R) ^ (n + 1) := pow_succ' (αp : R) (n + 1)
  calc
    (groupAlgebraTower p R).normStep (n + 1) (groupAlgebraHeckeFamily p R αp βp (n + 2)) =
        (((αp : R) ^ (n + 2)) • groupAlgebraZeroBasis p R (n + 1)) +
          βp • groupAlgebraHeckeFamily p R αp βp (n + 1) := by
      simp [groupAlgebraHeckeFamily, map_add, map_smul, hnorm0, normStep_groupAlgebraIncStep]
    _ = (αp : R) • (((αp : R) ^ (n + 1)) • groupAlgebraZeroBasis p R (n + 1)) +
          βp • groupAlgebraHeckeFamily p R αp βp (n + 1) := by rw [hpow, mul_smul]
    _ = ((αp : R) + βp) • groupAlgebraHeckeFamily p R αp βp (n + 1) -
          ((αp : R) * βp) • groupAlgebraIncStep p R n (groupAlgebraHeckeFamily p R αp βp n) := by
      rw [← hstep, smul_sub, add_smul, mul_smul]
      abel

/-- `pStabilizedSeq` applied to `groupAlgebraHeckeFamily` recovers `groupAlgebraZeroBasis`. -/
theorem pStabilizedSeq_groupAlgebraHeckeFamily [NeZero p] (αp : Rˣ) (βp : R) :
    ∀ n, pStabilizedSeq (groupAlgebraTower p R) (groupAlgebraIncStep p R)
      ((αp : R) + βp) αp (groupAlgebraHeckeFamily p R αp βp) n = groupAlgebraZeroBasis p R n
  | 0 => by
    have hnorm0 := (isNormCompatible_groupAlgebraZeroBasis p R).1 0
    simp only [pStabilizedSeq, companionHeckeRoot, add_sub_cancel_left, groupAlgebraHeckeFamily,
      zero_add, pow_one, map_add, map_smul, hnorm0, normStep_groupAlgebraIncStep,
      add_sub_cancel_right, smul_smul, Units.inv_mul, one_smul]
  | m + 1 => by
    simp only [pStabilizedSeq, unscaledStabilizedStep, companionHeckeRoot, add_sub_cancel_left,
      groupAlgebraHeckeFamily, add_sub_cancel_right, smul_smul]
    have hcast : ((αp : R) ^ (m + 1)) = ((αp ^ (((m + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    have hz : -((m : ℤ) + 1) + ((m + 1 : ℕ) : ℤ) = 0 := by
      push_cast
      omega
    rw [hcast, ← Units.val_mul, ← zpow_add, hz, zpow_zero, Units.val_one, one_smul]

end WildUpGroupAlgebra

/-! ### 4. Sharpness of ordinary slope and non-exceptional Euler hypotheses -/

section SharpnessObstructions

universe u v

/-- **Supercuspidal / zero-slope root obstruction**: no invertible root at `a_p = 0, δ_p = 0`. -/
theorem no_unit_hecke_root_of_ap_zero_eps_zero {R : Type*} [CommRing R] [Nontrivial R]
    [IsReduced R] (αp : Rˣ) :
    (αp : R) ^ 2 - (0 : R) * (αp : R) + (0 : R) ≠ 0 := by
  intro h
  have hsq : (αp : R) ^ 2 = 0 := by linear_combination h
  exact Units.ne_zero αp (IsNilpotent.eq_zero ⟨2, hsq⟩)

/-- **Non-existence of norm-compatible linear stabilization when `N_0(z_1) = N_1(z_2) = 0`**. -/
theorem no_normCompatible_stabilization_of_norm_zero {p : ℕ} {R : Type u} [CommRing R]
    {layer : ℕ → Type v} [∀ n, AddCommGroup (layer n)] [∀ n, Module R (layer n)]
    (T : CyclotomicNormTower p R layer) (incStep : ∀ n, layer n →ₗ[R] layer (n + 1))
    (hsec : ∀ n x, T.normStep n (incStep n x) = x) {z : ∀ n, layer n} (hz0 : z 0 ≠ 0)
    (hN0 : T.normStep 0 (z 1) = 0) (hN1 : T.normStep 1 (z 2) = 0)
    (s : ℕ → R) (β : R) (w : ∀ n, layer n) (hw0 : w 0 = z 0)
    (hw : ∀ n, w (n + 1) = s n • (z (n + 1) - β • incStep n (z n))) :
    ¬ T.IsNormCompatible w := by
  intro hcompat
  have hstep1 : T.normStep 1 (w 2) = -(s 1 * β) • z 1 := by
    rw [hw 1, map_smul, map_sub, hN1, map_smul, hsec 1 (z 1), zero_sub, smul_neg, smul_smul,
      neg_smul]
  have hstep0 : w 0 = 0 := by
    calc
      w 0 = T.normStep 0 (T.normStep 1 (w 2)) := by rw [hcompat 1, hcompat 0]
      _ = -(s 1 * β) • T.normStep 0 (z 1) := by rw [hstep1, map_smul]
      _ = 0 := by rw [hN0, smul_zero]
  exact hz0 (hw0 ▸ hstep0)

/-- Concrete unconditional supercuspidal obstruction witness in `groupAlgebraTower p R`. -/
theorem exists_zero_slope_obstruction_groupAlgebra (p : ℕ) [NeZero p] (R : Type*) [CommRing R]
    [Nontrivial R] :
    ∃ z : ∀ n, MonoidAlgebra R (Multiplicative (ZMod (p ^ n))),
      z 0 ≠ 0 ∧ (groupAlgebraTower p R).normStep 0 (z 1) = 0 ∧
      IsWildHeckeNormFamily (groupAlgebraTower p R) (groupAlgebraIncStep p R) 0 0 z ∧
      ∀ (α : Rˣ) (β : R) (w : ∀ n, MonoidAlgebra R (Multiplicative (ZMod (p ^ n)))),
        w 0 = z 0 →
        (∀ n, w (n + 1) =
          ((α ^ (-((n : ℤ) + 1)) : Rˣ) : R) • (z (n + 1) - β • groupAlgebraIncStep p R n (z n))) →
        ¬ (groupAlgebraTower p R).IsNormCompatible w := by
  let z : ∀ n, MonoidAlgebra R (Multiplicative (ZMod (p ^ n))) := fun n ↦
    match n with | 0 => groupAlgebraZeroBasis p R 0 | _ + 1 => 0
  have hz0 : z 0 ≠ 0 := (isNormCompatible_groupAlgebraZeroBasis p R).2 inferInstance
  refine ⟨z, hz0, map_zero _, fun _ ↦ by simp [z], fun α β w hw0 hwn ↦ ?_⟩
  exact no_normCompatible_stabilization_of_norm_zero (groupAlgebraTower p R)
    (groupAlgebraIncStep p R) (normStep_groupAlgebraIncStep p R) (z := z) hz0
    (map_zero _) (map_zero _) (fun n ↦ ((α ^ (-((n : ℤ) + 1)) : Rˣ) : R)) β w hw0 hwn

/-- **Trivial-zero vanishing at a tame prime `ℓ`** when `φ_ℓ` fixes `z_1^(j)` and `P_{ℓ,j}(1)=0`. -/
theorem tameNorm_twisted_eq_zero_of_trivialZero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (N : M →ₗ[R] M) (φℓ : Module.End R M) (aℓ εℓ : R) (ℓu : Rˣ) (k : ℕ) (j : ℤ)
    {zℓ z₁ : M} (hrel : N zℓ = ((1 : Module.End R M) - (aℓ * ((ℓu ^ (-j) : Rˣ) : R)) • φℓ +
      (εℓ * ((ℓu ^ ((k : ℤ) - 1 - 2 * j) : Rˣ) : R)) • (φℓ ^ 2)) z₁)
    (hfix : φℓ z₁ = z₁) (htriv : 1 - aℓ * ((ℓu ^ (-j) : Rˣ) : R) +
      εℓ * ((ℓu ^ ((k : ℤ) - 1 - 2 * j) : Rˣ) : R) = 0) : N zℓ = 0 := by
  have hfix2 : (φℓ ^ 2) z₁ = z₁ := by rw [sq, mul_apply_eq_comp, hfix, hfix]
  rw [hrel]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
    hfix, hfix2]
  have hcomb : z₁ - (aℓ * ((ℓu ^ (-j) : Rˣ) : R)) • z₁ +
      (εℓ * ((ℓu ^ ((k : ℤ) - 1 - 2 * j) : Rˣ) : R)) • z₁ =
      (1 - aℓ * ((ℓu ^ (-j) : Rˣ) : R) +
        εℓ * ((ℓu ^ ((k : ℤ) - 1 - 2 * j) : Rˣ) : R)) • z₁ := by rw [add_smul, sub_smul, one_smul]
  rw [hcomb, htriv, zero_smul]

/-- Split-multiplicative trivial-zero witness (`k = 2, j = 1, ε_ℓ = 1, a_ℓ = ℓ_u + 1`). -/
theorem exists_nonzero_base_tameNorm_zero_at_trivialZero (R : Type*) [CommRing R] [Nontrivial R]
    (ℓu : Rˣ) :
    let aℓ : R := (ℓu : R) + 1
    let εℓ : R := 1
    1 - aℓ * ((ℓu ^ (-(1 : ℤ)) : Rˣ) : R) +
        εℓ * ((ℓu ^ (((2 : ℕ) : ℤ) - 1 - 2 * (1 : ℤ)) : Rˣ) : R) = 0 ∧
      ∃ z₁ zℓ : R, z₁ ≠ 0 ∧ (LinearMap.id : R →ₗ[R] R) zℓ =
        ((1 : Module.End R R) -
          (aℓ * ((ℓu ^ (-(1 : ℤ)) : Rˣ) : R)) • (LinearMap.id : Module.End R R) +
          (εℓ * ((ℓu ^ (((2 : ℕ) : ℤ) - 1 - 2 * (1 : ℤ)) : Rˣ) : R)) •
            ((LinearMap.id : Module.End R R) ^ 2)) z₁ ∧ (LinearMap.id : R →ₗ[R] R) zℓ = 0 := by
  intro aℓ εℓ
  have htriv : 1 - aℓ * ((ℓu ^ (-(1 : ℤ)) : Rˣ) : R) +
      εℓ * ((ℓu ^ (((2 : ℕ) : ℤ) - 1 - 2 * (1 : ℤ)) : Rˣ) : R) = 0 := by
    rw [(by norm_num : (((2 : ℕ) : ℤ) - 1 - 2 * (1 : ℤ)) = -(1 : ℤ)), zpow_neg_one]
    change 1 - ((ℓu : R) + 1) * ((ℓu⁻¹ : Rˣ) : R) + 1 * ((ℓu⁻¹ : Rˣ) : R) = 0
    linear_combination -(Units.mul_inv ℓu)
  refine ⟨htriv, 1, 0, one_ne_zero, ?_, rfl⟩
  have hid2 : ((LinearMap.id : Module.End R R) ^ 2) 1 = 1 := rfl
  simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self,
    LinearMap.smul_apply, hid2, smul_eq_mul, mul_one]
  exact htriv.symm

end SharpnessObstructions

end NumberTheory.IwasawaTheory.KatoZeta

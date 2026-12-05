module

public import PaperLib.NumberTheory.CyclotomicSouleNormDescent.TateTwistCohomology
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.FieldTheory.GaloisCohomology.Kummer

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational

/-!
# Norm-Compatible Soulé Classes in Continuous $p$-adic Galois Cohomology

This module constructs Soulé's twisting-and-corestriction classes in
$H^1_{\mathrm{cont}}(G_K, \mathbb{Z}_p(i))$ from norm-compatible systems of units in the
cyclotomic $\mathbb{Z}_p$-tower and proves their exact inverse-system compatibility.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Results

* **Compatible root towers and cyclotomic layers**:
  `CyclotomicRootTower`, `CyclotomicRootTower.exists`, `cyclotomicLayer`,
  `cyclotomicFixingSubgroup`, `tateTwistGen`, and `kummerCoeffToTateTwistOne`.
* **Norm-compatible unit systems and Soulé elements**:
  `NormCompatibleUnitTower`, `kummerTateClass`, `kummerTwistClass`, `souleClassLevel`,
  the exact inverse-system compatibility theorem `reduce_souleClassLevel_succ`, the assembled
  inverse-limit element `souleElement`, and the concrete witness `witness_souleNormClasses_rat_p5`.
-/

public section

open TauCeti TauCeti.ContCohomology

namespace NumberField.CyclotomicSoule

/-! ## Section 1: Compatible Root-of-Unity Towers and Cyclotomic Layers -/

section CyclotomicTower

/-- A compatible system of primitive `p^n`-th roots of unity in `SeparableClosure K`, satisfying
`zeta (n + 1) ^ p = zeta n` for all `n : ℕ`. -/
structure CyclotomicRootTower (K : Type*) [Field K] (p : ℕ) where
  /-- The chosen primitive `p^n`-th root of unity in `(SeparableClosure K)ˣ`. -/
  zeta : ℕ → (SeparableClosure K)ˣ
  /-- Each `zeta n` is a primitive `p^n`-th root of unity. -/
  isPrimitiveRoot : ∀ n : ℕ, IsPrimitiveRoot (zeta n) (p ^ n)
  /-- Compatibility along the `p`-th power map: `zeta (n + 1) ^ p = zeta n`. -/
  pow_eq : ∀ n : ℕ, zeta (n + 1) ^ p = zeta n

namespace CyclotomicRootTower

section Basic

variable {K : Type*} [Field K] {p : ℕ}

/-- The level-`0` root of unity in a `CyclotomicRootTower` is `1`. -/
@[simp] theorem zeta_zero (rs : CyclotomicRootTower K p) : rs.zeta 0 = 1 := by
  simpa using (rs.isPrimitiveRoot 0).pow_eq_one

/-- For `m ≤ n`, raising `rs.zeta n` to the power `p ^ (n - m)` yields `rs.zeta m`. -/
theorem zeta_pow_sub (rs : CyclotomicRootTower K p) {m n : ℕ} (h : m ≤ n) :
    rs.zeta n ^ (p ^ (n - m)) = rs.zeta m := by
  induction h with
  | refl => simp
  | @step k hmk ih => rw [Nat.succ_sub hmk, pow_succ', pow_mul, rs.pow_eq, ih]

/-- For `m ≤ n` with `p` prime, raising `rs.zeta n` to `p ^ n / p ^ m` yields `rs.zeta m`. -/
theorem zeta_pow_div [Fact p.Prime] (rs : CyclotomicRootTower K p) {m n : ℕ} (h : m ≤ n) :
    rs.zeta n ^ (p ^ n / p ^ m) = rs.zeta m := by
  rw [Nat.pow_div h (Fact.out : p.Prime).pos]; exact rs.zeta_pow_sub h

end Basic

private theorem exists_pow_eq_in_separableClosure (K : Type*) [Field K] [CharZero K]
    (p : ℕ) [Fact p.Prime] (a : (SeparableClosure K)ˣ) :
    ∃ b : (SeparableClosure K)ˣ, b ^ p = a := by
  have : CharZero (SeparableClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root
    (Polynomial.X ^ p - Polynomial.C (a : SeparableClosure K))
    (by rw [Polynomial.degree_X_pow_sub_C (Fact.out : p.Prime).pos]
        exact_mod_cast (Fact.out : p.Prime).ne_zero)
    (Polynomial.separable_X_pow_sub_C _
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) a.ne_zero)
  have hxpow : x ^ p = (a : SeparableClosure K) := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using hx
  refine ⟨Units.mk0 x fun h0 => a.ne_zero ?_, Units.ext (by simpa using hxpow)⟩
  rw [h0, zero_pow (Fact.out : p.Prime).ne_zero] at hxpow
  exact hxpow.symm

private theorem isPrimitiveRoot_of_pow_prime {p : ℕ} [Fact p.Prime] {M : Type*} [CommMonoid M]
    {ζ ξ : M} {n : ℕ} (hn : 1 ≤ n) (hζ : IsPrimitiveRoot ζ (p ^ n)) (hpow : ξ ^ p = ζ) :
    IsPrimitiveRoot ξ (p ^ (n + 1)) := by
  have hp : p.Prime := Fact.out
  have hξ : ξ ^ (p ^ (n + 1)) = 1 := by rw [pow_succ', pow_mul, hpow, hζ.pow_eq_one]
  refine ⟨hξ, fun l hl => ?_⟩
  obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hξ)
  have hr : r = n + 1 := by
    by_contra hne
    have h1 : ξ ^ (p ^ n) = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (hr_eq ▸ pow_dvd_pow p (Nat.lt_succ_iff.mp (lt_of_le_of_ne hr_le hne)))
    have h2 : ζ ^ (p ^ (n - 1)) = 1 := by
      rw [← hpow, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hn, h1]
    exact not_lt_of_ge (Nat.le_of_dvd (pow_pos hp.pos _) (hζ.dvd_of_pow_eq_one _ h2))
      (Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hn Nat.one_pos))
  have hord : orderOf ξ = p ^ (n + 1) := hr ▸ hr_eq
  rw [← hord]; exact orderOf_dvd_iff_pow_eq_one.mpr hl

private noncomputable def buildRootTower (K : Type*) [Field K] [CharZero K]
    (p : ℕ) [Fact p.Prime] (u₁ : (SeparableClosure K)ˣ) (hu₁ : IsPrimitiveRoot u₁ p) :
    ∀ n : ℕ, { u : (SeparableClosure K)ˣ // IsPrimitiveRoot u (p ^ n) }
  | 0 => ⟨1, by simp⟩
  | 1 => ⟨u₁, by simpa using hu₁⟩
  | n + 2 =>
    let prev := buildRootTower K p u₁ hu₁ (n + 1)
    ⟨Classical.choose (exists_pow_eq_in_separableClosure K p prev.1),
      isPrimitiveRoot_of_pow_prime (Nat.succ_pos n) prev.2
        (Classical.choose_spec (exists_pow_eq_in_separableClosure K p prev.1))⟩

/-- Every characteristic-zero field admits a compatible system of `p^n`-th roots of unity. -/
theorem «exists» (K : Type*) [Field K] [CharZero K] (p : ℕ) [Fact p.Prime] :
    Nonempty (CyclotomicRootTower K p) := by
  have hp : p.Prime := Fact.out
  have : CharZero (SeparableClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective
  have : NeZero (p : SeparableClosure K) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have hsep : (Polynomial.X ^ p - (1 : Polynomial (SeparableClosure K))).Separable := by
    simpa only [map_one] using Polynomial.separable_X_pow_sub_C (1 : SeparableClosure K)
      (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero
  obtain ⟨ξ₁, hξ₁_root⟩ := IsSepClosed.exists_root (Polynomial.cyclotomic p (SeparableClosure K))
    (by rw [Polynomial.degree_eq_natDegree (Polynomial.cyclotomic_ne_zero p _),
          Polynomial.natDegree_cyclotomic]; exact_mod_cast (Nat.totient_pos.mpr hp.pos).ne')
    (hsep.of_dvd (Polynomial.cyclotomic.dvd_X_pow_sub_one p (SeparableClosure K)))
  have hξ₁ : IsPrimitiveRoot ξ₁ p := (Polynomial.isRoot_cyclotomic_iff).mp hξ₁_root
  let u₁ : (SeparableClosure K)ˣ := Units.mk0 ξ₁ (hξ₁.ne_zero hp.ne_zero)
  have hu₁ : IsPrimitiveRoot u₁ p := by rwa [← IsPrimitiveRoot.coe_units_iff]
  refine ⟨⟨fun n => (buildRootTower K p u₁ hu₁ n).1, fun n => (buildRootTower K p u₁ hu₁ n).2,
    fun n => ?_⟩⟩
  cases n with
  | zero => exact hu₁.pow_eq_one
  | succ m =>
    exact Classical.choose_spec
      (exists_pow_eq_in_separableClosure K p (buildRootTower K p u₁ hu₁ (m + 1)).1)

end CyclotomicRootTower

variable {K : Type*} [Field K] {p : ℕ}

/-- The `n`-th cyclotomic layer `K(ζ_{p^n})` inside `SeparableClosure K`. -/
noncomputable def cyclotomicLayer (rs : CyclotomicRootTower K p) (n : ℕ) :
    IntermediateField K (SeparableClosure K) :=
  IntermediateField.adjoin K {(rs.zeta n : SeparableClosure K)}

/-- Unfolding lemma for `cyclotomicLayer`. -/
theorem cyclotomicLayer_def (rs : CyclotomicRootTower K p) (n : ℕ) :
    cyclotomicLayer rs n = IntermediateField.adjoin K {(rs.zeta n : SeparableClosure K)} := by
  rfl

/-- The `0`-th cyclotomic layer is the base field `⊥`. -/
@[simp] theorem cyclotomicLayer_zero (rs : CyclotomicRootTower K p) :
    cyclotomicLayer rs 0 = ⊥ := by
  rw [cyclotomicLayer, rs.zeta_zero, Units.val_one]
  exact le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr (one_mem ⊥)) bot_le

/-- The primitive root `rs.zeta n` belongs to `cyclotomicLayer rs n`. -/
theorem zeta_mem_cyclotomicLayer (rs : CyclotomicRootTower K p) (n : ℕ) :
    (rs.zeta n : SeparableClosure K) ∈ cyclotomicLayer rs n :=
  IntermediateField.mem_adjoin_simple_self K (rs.zeta n : SeparableClosure K)

/-- Consecutive cyclotomic layers satisfy `K(ζ_{p^n}) ≤ K(ζ_{p^{n+1}})`. -/
theorem cyclotomicLayer_le_succ (rs : CyclotomicRootTower K p) (n : ℕ) :
    cyclotomicLayer rs n ≤ cyclotomicLayer rs (n + 1) := by
  rw [cyclotomicLayer, IntermediateField.adjoin_simple_le_iff,
    show (rs.zeta n : SeparableClosure K) = (rs.zeta (n + 1) : SeparableClosure K) ^ p by
      rw [← Units.val_pow_eq_pow_val, rs.pow_eq]]
  exact pow_mem (zeta_mem_cyclotomicLayer rs (n + 1)) p

/-- Cyclotomic layers are monotone in the level `n`. -/
theorem cyclotomicLayer_mono (rs : CyclotomicRootTower K p) {m n : ℕ} (h : m ≤ n) :
    cyclotomicLayer rs m ≤ cyclotomicLayer rs n :=
  monotone_nat_of_le_succ (cyclotomicLayer_le_succ rs) h

/-- Each cyclotomic layer `K(ζ_{p^n})` is finite-dimensional over `K`. -/
noncomputable instance finiteDimensional_cyclotomicLayer (rs : CyclotomicRootTower K p) (n : ℕ) :
    FiniteDimensional K (cyclotomicLayer rs n) :=
  IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (rs.zeta n : SeparableClosure K))

/-- Each cyclotomic layer `K(ζ_{p^n})` is a normal extension of `K`. -/
instance normal_cyclotomicLayer [Fact p.Prime] (rs : CyclotomicRootTower K p) (n : ℕ) :
    Normal K (cyclotomicLayer rs n) := by
  rw [IntermediateField.normal_iff_forall_map_le' (L := SeparableClosure K)]; intro σ
  rw [cyclotomicLayer, IntermediateField.adjoin_map, Set.image_singleton,
    IntermediateField.adjoin_simple_le_iff]
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  have hprim : IsPrimitiveRoot (rs.zeta n : SeparableClosure K) (p ^ n) :=
    (IsPrimitiveRoot.coe_units_iff).mpr (rs.isPrimitiveRoot n)
  obtain ⟨k, _, hk⟩ := hprim.eq_pow_of_pow_eq_one
    (by rw [← map_pow (σ : SeparableClosure K →+* SeparableClosure K), hprim.pow_eq_one, map_one])
  change (σ : SeparableClosure K →+* SeparableClosure K) (rs.zeta n : SeparableClosure K) ∈
    cyclotomicLayer rs n
  rw [← hk]; exact pow_mem (zeta_mem_cyclotomicLayer rs n) k

/-- The open normal subgroup `Gal(Kˢ / K(ζ_{p^n}))` of `AbsoluteGaloisGroup K`. -/
noncomputable abbrev cyclotomicFixingSubgroup (rs : CyclotomicRootTower K p) (n : ℕ) :
    Subgroup (AbsoluteGaloisGroup K) := (cyclotomicLayer rs n).fixingSubgroup

/-- `cyclotomicFixingSubgroup rs n` is open in `AbsoluteGaloisGroup K`. -/
theorem isOpen_cyclotomicFixingSubgroup (rs : CyclotomicRootTower K p) (n : ℕ) :
    IsOpen (cyclotomicFixingSubgroup rs n : Set (AbsoluteGaloisGroup K)) := by
  simpa only [IntermediateField.fieldRange_val] using
    isOpen_fixingSubgroup_fieldRange K (cyclotomicLayer rs n) (cyclotomicLayer rs n).val

/-- `cyclotomicFixingSubgroup rs n` has finite index in `AbsoluteGaloisGroup K`. -/
instance finiteIndex_cyclotomicFixingSubgroup (rs : CyclotomicRootTower K p) (n : ℕ) :
    (cyclotomicFixingSubgroup rs n).FiniteIndex := by
  simpa only [IntermediateField.fieldRange_val] using
    finiteIndex_fixingSubgroup_fieldRange K (cyclotomicLayer rs n) (cyclotomicLayer rs n).val

/-- `cyclotomicFixingSubgroup rs n` is a normal subgroup of `AbsoluteGaloisGroup K`. -/
instance normal_cyclotomicFixingSubgroup [Fact p.Prime] (rs : CyclotomicRootTower K p) (n : ℕ) :
    (cyclotomicFixingSubgroup rs n).Normal := by
  simpa only [galoisSubgroup_toSubgroup, IntermediateField.fieldRange_val] using
    normal_galoisSubgroup K (cyclotomicLayer rs n) (cyclotomicLayer rs n).val

/-- The fixing subgroups form an antitone chain `U (n + 1) ≤ U n`. -/
theorem cyclotomicFixingSubgroup_succ_le (rs : CyclotomicRootTower K p) (n : ℕ) :
    cyclotomicFixingSubgroup rs (n + 1) ≤ cyclotomicFixingSubgroup rs n :=
  IntermediateField.fixingSubgroup_antitone (cyclotomicLayer_le_succ rs n)

/-- The subgroup `U (n + 1)` viewed inside `U n` is open. -/
theorem isOpen_cyclotomicFixingSubgroup_subgroupOf (rs : CyclotomicRootTower K p) (n : ℕ) :
    IsOpen (((cyclotomicFixingSubgroup rs (n + 1)).subgroupOf
      (cyclotomicFixingSubgroup rs n) : Subgroup (cyclotomicFixingSubgroup rs n)) :
        Set (cyclotomicFixingSubgroup rs n)) :=
  Subgroup.subgroupOf_isOpen _ _ (isOpen_cyclotomicFixingSubgroup rs (n + 1))

/-- The subgroup `U (n + 1)` viewed inside `U n` has finite index. -/
instance finiteIndex_cyclotomicFixingSubgroup_subgroupOf (rs : CyclotomicRootTower K p) (n : ℕ) :
    ((cyclotomicFixingSubgroup rs (n + 1)).subgroupOf
      (cyclotomicFixingSubgroup rs n)).FiniteIndex :=
  ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero
    (Subgroup.relIndex_dvd_index_of_le (cyclotomicFixingSubgroup_succ_le rs n))⟩

/-- Every element of `cyclotomicFixingSubgroup rs n` fixes `rs.zeta n`. -/
theorem smul_zeta_of_mem_cyclotomicFixingSubgroup (rs : CyclotomicRootTower K p) (n : ℕ)
    (u : cyclotomicFixingSubgroup rs n) :
    (u : AbsoluteGaloisGroup K) (rs.zeta n : SeparableClosure K) =
      (rs.zeta n : SeparableClosure K) :=
  u.2 ⟨(rs.zeta n : SeparableClosure K), zeta_mem_cyclotomicLayer rs n⟩

/-- The `p`-adic cyclotomic character mod `p ^ n` is trivial on `cyclotomicFixingSubgroup rs n`. -/
theorem charScalar_absCyclotomicChar_eq_one_of_mem_cyclotomicFixingSubgroup
    [Fact p.Prime] (rs : CyclotomicRootTower K p) (n : ℕ)
    (u : cyclotomicFixingSubgroup rs n) :
    charScalar (absCyclotomicChar K p) n (u : AbsoluteGaloisGroup K) = 1 := by
  cases n with
  | zero =>
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ m =>
    have hp : p.Prime := Fact.out
    let x : KummerCoeff K (p ^ (m + 1)) := Additive.ofMul
      ⟨rs.zeta (m + 1), (mem_rootsOfUnity _ _).mpr (rs.isPrimitiveRoot (m + 1)).pow_eq_one⟩
    have hact := smul_kummerCoeff_eq_nsmul_localCyclotomicCharacter (p := p) (K := K) (j := m + 1)
      (u : AbsoluteGaloisGroup K) x
    rw [show (u : AbsoluteGaloisGroup K) • x = x from Additive.toMul.injective (Subtype.ext
      (Units.ext (by simpa [x, Additive.toMul_smul, rootsOfUnity.coe_smul, AlgEquiv.smul_units_def]
        using smul_zeta_of_mem_cyclotomicFixingSubgroup rs (m + 1) u)))] at hact
    have hval := (rs.isPrimitiveRoot (m + 1)).pow_inj (ZMod.val_lt _)
      (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)) (show rs.zeta (m + 1) ^ (charScalar
        (absCyclotomicChar K p) (m + 1) (u : AbsoluteGaloisGroup K)).val = rs.zeta (m + 1) ^ 1 by
        simpa [x, charScalar_apply, absCyclotomicChar_apply, toMul_nsmul] using
          (congrArg (fun z : KummerCoeff K (p ^ (m + 1)) => (z.toMul : (SeparableClosure K)ˣ))
            hact).symm)
    rw [← ZMod.natCast_zmod_val (charScalar (absCyclotomicChar K p) (m + 1) _), hval, Nat.cast_one]

/-- Every power `tateTwistChar (absCyclotomicChar K p) j` is trivial mod `p ^ n` on `U_n`. -/
theorem charScalar_tateTwistChar_eq_one_of_mem_cyclotomicFixingSubgroup
    [Fact p.Prime] (rs : CyclotomicRootTower K p) (j : ℤ) (n : ℕ)
    (u : cyclotomicFixingSubgroup rs n) :
    charScalar (tateTwistChar (absCyclotomicChar K p) j) n (u : AbsoluteGaloisGroup K) = 1 := by
  let φ : ℤ_[p]ˣ →* (ZMod (p ^ n))ˣ := Units.map (PadicInt.toZModPow n).toMonoidHom
  have h1 : φ (absCyclotomicChar K p (u : AbsoluteGaloisGroup K)) = 1 := Units.ext (by
    simpa [φ, charScalar_apply] using
      charScalar_absCyclotomicChar_eq_one_of_mem_cyclotomicFixingSubgroup rs n u)
  have h2 : φ (tateTwistChar (absCyclotomicChar K p) j (u : AbsoluteGaloisGroup K)) = 1 := by
    rw [tateTwistChar_apply, map_zpow, h1, one_zpow]
  rw [charScalar_apply]
  exact congrArg Units.val h2

/-- The canonical invariant generator `1 ∈ H⁰(Gal(Kˢ / K(ζ_{p^n})), (ℤ / p^n ℤ)(j))`. -/
noncomputable def tateTwistGen [Fact p.Prime]
    (rs : CyclotomicRootTower K p) (j : ℤ) (n : ℕ) :
    H0 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) j n) :=
  ⟨⟨1⟩, fun u => ZModTwist.ext (by
    change charScalar (tateTwistChar (absCyclotomicChar K p) j) n
      (u : AbsoluteGaloisGroup K) * 1 = 1
    rw [charScalar_tateTwistChar_eq_one_of_mem_cyclotomicFixingSubgroup rs j n u, one_mul])⟩

@[simp] theorem coe_tateTwistGen [Fact p.Prime]
    (rs : CyclotomicRootTower K p) (j : ℤ) (n : ℕ) :
    (tateTwistGen rs j n : TateTwist (absCyclotomicChar K p) j n) = ⟨1⟩ := by rfl

/-- Reduction from level `n + 1` to level `n` carries `tateTwistGen rs j (n + 1)` to the
restriction of `tateTwistGen rs j n` to `cyclotomicFixingSubgroup rs (n + 1)`. -/
theorem explicitCoeff0_reduce_tateTwistGen_succ [Fact p.Prime]
    (rs : CyclotomicRootTower K p) (j : ℤ) (n : ℕ) :
    explicitCoeff0 (cyclotomicFixingSubgroup rs (n + 1))
        (TateTwist (absCyclotomicChar K p) j (n + 1))
        (restrictDistribMulActionHom (cyclotomicFixingSubgroup rs (n + 1))
          (ZModTwist.reduce (tateTwistChar (absCyclotomicChar K p) j) (Nat.le_succ n)))
        (tateTwistGen rs j (n + 1)) =
      explicitMap0 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) j n)
        (Subgroup.inclusion (cyclotomicFixingSubgroup_succ_le rs n))
        (AddMonoidHom.id _) (smul_subgroupInclusion_eq (cyclotomicFixingSubgroup_succ_le rs n))
        (tateTwistGen rs j n) :=
  Subtype.ext (ZModTwist.ext (by
    rw [coe_explicitCoeff0, coe_explicitMap0, AddMonoidHom.id_apply, coe_tateTwistGen,
      coe_tateTwistGen, restrictDistribMulActionHom_apply, ZModTwist.val_reduce, map_one]))

/-- Canonical isomorphism `KummerCoeff K (p ^ n) ≃+ TateTwist (absCyclotomicChar K p) 1 n`. -/
noncomputable def kummerCoeffEquivTateTwistOne [Fact p.Prime] (rs : CyclotomicRootTower K p)
    (n : ℕ) : KummerCoeff K (p ^ n) ≃+ TateTwist (absCyclotomicChar K p) 1 n :=
  ((zModTwistEquivKummerCoeff p K (rs.isPrimitiveRoot n)).symm.trans (ZModTwist.equiv _ n)).trans
    (ZModTwist.equiv (tateTwistChar (absCyclotomicChar K p) 1) n).symm

/-- The inverse of `kummerCoeffEquivTateTwistOne rs n` sends `x` to `rs.zeta n ^ x.val.val`. -/
@[simp] theorem coe_toMul_kummerCoeffEquivTateTwistOne_symm [Fact p.Prime]
    (rs : CyclotomicRootTower K p) (n : ℕ) (x : TateTwist (absCyclotomicChar K p) 1 n) :
    (((kummerCoeffEquivTateTwistOne rs n).symm x).toMul : (SeparableClosure K)ˣ) =
      rs.zeta n ^ x.val.val := by
  unfold kummerCoeffEquivTateTwistOne
  simp only [AddEquiv.symm_trans_apply, AddEquiv.symm_symm, ZModTwist.equiv_apply,
    ZModTwist.equiv_symm_apply, coe_toMul_zModTwistEquivKummerCoeff]

/-- `kummerCoeffEquivTateTwistOne rs n` is `AbsoluteGaloisGroup K`-equivariant. -/
theorem kummerCoeffEquivTateTwistOne_smul [Fact p.Prime]
    (rs : CyclotomicRootTower K p) (n : ℕ) (τ : AbsoluteGaloisGroup K)
    (x : KummerCoeff K (p ^ n)) :
    kummerCoeffEquivTateTwistOne rs n (τ • x) = τ • kummerCoeffEquivTateTwistOne rs n x := by
  set y := kummerCoeffEquivTateTwistOne rs n x
  rw [show x = (kummerCoeffEquivTateTwistOne rs n).symm y by simp [y],
    show τ • (kummerCoeffEquivTateTwistOne rs n).symm y =
      (kummerCoeffEquivTateTwistOne rs n).symm (τ • y) by
      unfold kummerCoeffEquivTateTwistOne
      simp only [AddEquiv.symm_trans_apply, AddEquiv.symm_symm, ZModTwist.equiv_apply,
        ZModTwist.equiv_symm_apply]
      rw [← zModTwistEquivKummerCoeff_smul]; congr 1
      exact ZModTwist.ext (by simp [ZModTwist.val_smul, charScalar_apply, absCyclotomicChar_apply,
        continuousLocalCyclotomicCharacter_apply]), AddEquiv.apply_symm_apply]

/-- `kummerCoeffEquivTateTwistOne rs n` as an `AbsoluteGaloisGroup K`-equivariant homomorphism. -/
noncomputable def kummerCoeffToTateTwistOne [Fact p.Prime]
    (rs : CyclotomicRootTower K p) (n : ℕ) :
    KummerCoeff K (p ^ n) →+[AbsoluteGaloisGroup K] TateTwist (absCyclotomicChar K p) 1 n where
  toAddMonoidHom := (kummerCoeffEquivTateTwistOne rs n).toAddMonoidHom
  map_smul' τ x := kummerCoeffEquivTateTwistOne_smul rs n τ x

@[simp] theorem kummerCoeffToTateTwistOne_apply [Fact p.Prime]
    (rs : CyclotomicRootTower K p) (n : ℕ) (x : KummerCoeff K (p ^ n)) :
    kummerCoeffToTateTwistOne rs n x = kummerCoeffEquivTateTwistOne rs n x := by rfl

/-- `kummerCoeffToTateTwistOne` intertwines `kummerCoeffPow` with `ZModTwist.reduce`. -/
theorem reduce_kummerCoeffToTateTwistOne [Fact p.Prime]
    (rs : CyclotomicRootTower K p) {m n : ℕ} (h : m ≤ n) (x : KummerCoeff K (p ^ n)) :
    ZModTwist.reduce (tateTwistChar (absCyclotomicChar K p) 1) h
        (kummerCoeffToTateTwistOne rs n x) =
      kummerCoeffToTateTwistOne rs m (kummerCoeffPow K (pow_dvd_pow p h) x) := by
  set y := kummerCoeffEquivTateTwistOne rs n x
  rw [show x = (kummerCoeffEquivTateTwistOne rs n).symm y by simp [y],
    kummerCoeffToTateTwistOne_apply, AddEquiv.apply_symm_apply, kummerCoeffToTateTwistOne_apply]
  refine ((kummerCoeffEquivTateTwistOne rs m).symm.injective ?_).symm
  rw [AddEquiv.symm_apply_apply]; refine Additive.toMul.injective (Subtype.ext ?_)
  rw [coe_toMul_kummerCoeffEquivTateTwistOne_symm, coe_toMul_kummerCoeffPow,
    coe_toMul_kummerCoeffEquivTateTwistOne_symm, ← pow_mul, mul_comm, pow_mul, rs.zeta_pow_div h,
    ZModTwist.val_reduce, ← ZMod.natCast_zmod_val y.val, map_natCast, ZMod.val_natCast,
    ZMod.val_natCast, ← Nat.mod_mod_of_dvd _ (pow_dvd_pow p h),
    (rs.isPrimitiveRoot m).eq_orderOf, pow_mod_orderOf]

end CyclotomicTower

/-! ## Section 2: Norm-Compatible Unit Systems and Soulé's Inverse-Limit Element -/

section SouleElement

variable {K : Type*} [Field K] {p : ℕ}

/-- The unit norm map `N_{K(ζ_{p^{n+1}})/K(ζ_{p^n})} : K(ζ_{p^{n+1}})ˣ →* K(ζ_{p^n})ˣ`. -/
noncomputable def cyclotomicLayerNormUnits (rs : CyclotomicRootTower K p) (n : ℕ) :
    (cyclotomicLayer rs (n + 1))ˣ →* (cyclotomicLayer rs n)ˣ :=
  let _ : Algebra (cyclotomicLayer rs n) (cyclotomicLayer rs (n + 1)) :=
    (IntermediateField.inclusion (cyclotomicLayer_le_succ rs n)).toRingHom.toAlgebra
  Algebra.normUnits (cyclotomicLayer rs n)

/-- `cyclotomicLayerNormUnits rs n` coincides with `Algebra.normUnits` for any compatible
`Algebra` instance between consecutive cyclotomic layers. -/
theorem cyclotomicLayerNormUnits_eq_algebraNormUnits (rs : CyclotomicRootTower K p) (n : ℕ)
    [inst : Algebra (cyclotomicLayer rs n) (cyclotomicLayer rs (n + 1))]
    (hcompat : ∀ r : cyclotomicLayer rs n,
      ((algebraMap (cyclotomicLayer rs n) (cyclotomicLayer rs (n + 1)) r :
        cyclotomicLayer rs (n + 1)) : SeparableClosure K) = (r : SeparableClosure K))
    (u : (cyclotomicLayer rs (n + 1))ˣ) :
    cyclotomicLayerNormUnits rs n u = Algebra.normUnits (cyclotomicLayer rs n) u := by
  unfold cyclotomicLayerNormUnits
  cases Algebra.algebra_ext
    (IntermediateField.inclusion (cyclotomicLayer_le_succ rs n)).toRingHom.toAlgebra inst
    fun r => Subtype.ext (by simpa [RingHom.algebraMap_toAlgebra] using (hcompat r).symm)
  rfl

/-- A norm-compatible system of units `ε_n ∈ K(ζ_{p^n})ˣ` (`n ≥ 1`) in the cyclotomic tower. -/
structure NormCompatibleUnitTower (rs : CyclotomicRootTower K p) where
  /-- The unit at level `n ≥ 1`. -/
  unit : ∀ n : ℕ, 1 ≤ n → (cyclotomicLayer rs n)ˣ
  /-- Norm compatibility between consecutive cyclotomic layers. -/
  norm_compat : ∀ (n : ℕ) (hn : 1 ≤ n),
    cyclotomicLayerNormUnits rs n (unit (n + 1) (Nat.le_succ_of_le hn)) = unit n hn

namespace NormCompatibleUnitTower

variable {rs : CyclotomicRootTower K p}

@[ext] theorem ext {ε₁ ε₂ : NormCompatibleUnitTower rs}
    (h : ∀ n (hn : 1 ≤ n), ε₁.unit n hn = ε₂.unit n hn) : ε₁ = ε₂ := by
  cases ε₁; cases ε₂; congr; funext n hn; exact h n hn

noncomputable instance instOne : One (NormCompatibleUnitTower rs) :=
  ⟨⟨fun _ _ => 1, fun _ _ => map_one _⟩⟩

noncomputable instance instMul : Mul (NormCompatibleUnitTower rs) :=
  ⟨fun ε₁ ε₂ => ⟨fun n hn => ε₁.unit n hn * ε₂.unit n hn,
    fun n hn => by rw [map_mul, ε₁.norm_compat n hn, ε₂.norm_compat n hn]⟩⟩

@[simp] theorem unit_one (n : ℕ) (hn : 1 ≤ n) :
    (1 : NormCompatibleUnitTower rs).unit n hn = 1 := by rfl

@[simp] theorem unit_mul (ε₁ ε₂ : NormCompatibleUnitTower rs) (n : ℕ) (hn : 1 ≤ n) :
    (ε₁ * ε₂).unit n hn = ε₁.unit n hn * ε₂.unit n hn := by rfl

end NormCompatibleUnitTower

private def subgroupEqContinuousMulEquiv {G : Type*} [Group G] [TopologicalSpace G]
    {U V : Subgroup G} (h : U = V) : U ≃ₜ* V where
  toFun x := ⟨x.1, h ▸ x.2⟩; invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

section EmbKummer

variable {E F : Type*} [Field E] [Field F] [Algebra K E] [Algebra K F]

private noncomputable def embGaloisEquiv (σE : E →ₐ[K] SeparableClosure K)
    {U : Subgroup (AbsoluteGaloisGroup K)} (hU : σE.fieldRange.fixingSubgroup = U) :
    AbsoluteGaloisGroup E ≃ₜ* U :=
  (absoluteGaloisGroupEquivFixingSubgroup K E σE).trans (subgroupEqContinuousMulEquiv hU)

private theorem kummerCoeffMapSymm_emb_smul (σE : E →ₐ[K] SeparableClosure K)
    {U : Subgroup (AbsoluteGaloisGroup K)} (hU : σE.fieldRange.fixingSubgroup = U) (m : ℕ)
    (h : U) (y : KummerCoeff E m) :
    kummerCoeffMapSymm K m E σE
        (((embGaloisEquiv σE hU).symm : U →ₜ* AbsoluteGaloisGroup E) h • y) =
      h • kummerCoeffMapSymm K m E σE y :=
  kummerCoeffMapSymm_smul K m E σE ⟨h.1, hU.symm ▸ h.2⟩ y

private theorem isUnit_pow_field [NeZero (p : K)] (m : ℕ) : IsUnit ((p ^ m : ℕ) : E) := by
  simpa only [Nat.cast_pow, map_natCast] using
    ((isUnit_iff_ne_zero.mpr (NeZero.ne (p : K))).map (algebraMap K E)).pow m

private noncomputable def embKummerClass (σE : E →ₐ[K] SeparableClosure K)
    {U : Subgroup (AbsoluteGaloisGroup K)} (hU : σE.fieldRange.fixingSubgroup = U)
    (m : ℕ) (hm : IsUnit (m : E)) (u : Eˣ) : H1 U (KummerCoeff K m) :=
  explicitMap1 (AbsoluteGaloisGroup E) (KummerCoeff E m) U (KummerCoeff K m)
    ((embGaloisEquiv σE hU).symm : U →ₜ* AbsoluteGaloisGroup E) (kummerCoeffMapSymm K m E σE)
    continuous_of_discreteTopology (kummerCoeffMapSymm_emb_smul σE hU m)
    (Multiplicative.toAdd (kummerMap E m hm u))

private theorem embKummerClass_mul (σE : E →ₐ[K] SeparableClosure K)
    {U : Subgroup (AbsoluteGaloisGroup K)} (hU : σE.fieldRange.fixingSubgroup = U)
    (m : ℕ) (hm : IsUnit (m : E)) (u v : Eˣ) :
    embKummerClass σE hU m hm (u * v) = embKummerClass σE hU m hm u + embKummerClass σE hU m hm v :=
  (congrArg _ (congrArg Multiplicative.toAdd ((kummerMap E m hm).map_mul u v))).trans
    (AddMonoidHom.map_add _ _ _)

private theorem embKummerClass_one (σE : E →ₐ[K] SeparableClosure K)
    {U : Subgroup (AbsoluteGaloisGroup K)} (hU : σE.fieldRange.fixingSubgroup = U)
    (m : ℕ) (hm : IsUnit (m : E)) : embKummerClass σE hU m hm 1 = 0 :=
  (congrArg _ (congrArg Multiplicative.toAdd (kummerMap E m hm).map_one)).trans
    (AddMonoidHom.map_zero _)

private theorem explicitCoeff1_kummerCoeffPow_embKummerClass (σE : E →ₐ[K] SeparableClosure K)
    {U : Subgroup (AbsoluteGaloisGroup K)} (hU : σE.fieldRange.fixingSubgroup = U)
    {m n : ℕ} (hmn : m ∣ n) (hn : IsUnit (n : E)) (hm : IsUnit (m : E)) (u : Eˣ) :
    explicitCoeff1 U (KummerCoeff K n) (restrictDistribMulActionHom U (kummerCoeffPow K hmn))
        continuous_of_discreteTopology (embKummerClass σE hU n hn u) =
      embKummerClass σE hU m hm u :=
  (explicitCoeff1_explicitMap1_comm ((embGaloisEquiv σE hU).symm : U →ₜ* AbsoluteGaloisGroup E)
    (kummerCoeffMapSymm K n E σE) continuous_of_discreteTopology
    (kummerCoeffMapSymm_emb_smul σE hU n) (kummerCoeffMapSymm K m E σE)
    continuous_of_discreteTopology (kummerCoeffMapSymm_emb_smul σE hU m)
    (kummerCoeffPow E hmn) continuous_of_discreteTopology
    (restrictDistribMulActionHom U (kummerCoeffPow K hmn)) continuous_of_discreteTopology
    (fun y => Additive.toMul.injective (Subtype.ext (Units.ext (by
      simp [coe_toMul_kummerCoeffPow, toMul_kummerCoeffMapSymm, map_pow]))))
    (Multiplicative.toAdd (kummerMap E n hn u))).trans
    (congrArg _ (explicitCoeff1_kummerCoeffPow_kummerMap (K := E) _ _ u))

private theorem explicitMap1_injective_of_equiv {G₁ G₂ M₁ M₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    [AddCommGroup M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁]
    [DistribMulAction G₁ M₁] [ContinuousSMul G₁ M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [IsTopologicalAddGroup M₂]
    [DistribMulAction G₂ M₂] [ContinuousSMul G₂ M₂]
    (e : G₁ ≃ₜ* G₂) (f : M₁ ≃+ M₂) (hf : Continuous f) (hfinv : Continuous f.symm)
    (heq : ∀ (g : G₂) (m : M₁), f ((e.symm : G₂ →ₜ* G₁) g • m) = g • f m) :
    Function.Injective (explicitMap1 G₁ M₁ G₂ M₂ (e.symm : G₂ →ₜ* G₁)
      f.toAddMonoidHom hf heq) := by
  have heqInv : ∀ (g : G₁) (m : M₂), f.symm ((e : G₁ →ₜ* G₂) g • m) = g • f.symm m := by
    intro g m; apply f.injective; rw [AddEquiv.apply_symm_apply]
    have h := heq (e g) (f.symm m); rw [AddEquiv.apply_symm_apply] at h
    change e g • m = f (g • f.symm m); rw [← h]
    exact congrArg (fun x => f (x • f.symm m)) (e.symm_apply_apply g)
  have hcomp := explicitMap1_comp G₁ M₁ G₂ M₂ (e.symm : G₂ →ₜ* G₁) f.toAddMonoidHom hf heq
    G₁ M₁ (e : G₁ →ₜ* G₂) f.symm.toAddMonoidHom hfinv heqInv
  have hcongr := explicitMap1_congr_of_eq G₁ M₁ G₁ M₁
    ((e.symm : G₂ →ₜ* G₁).comp (e : G₁ →ₜ* G₂)) (ContinuousMonoidHom.id G₁)
    (f.symm.toAddMonoidHom.comp f.toAddMonoidHom) (AddMonoidHom.id M₁)
    (hf := hfinv.comp hf) (hq := continuous_id)
    (hφ := fun g m => by
      change f.symm (f (e.symm (e g) • m)) = g • f.symm (f m)
      simp only [ContinuousMulEquiv.symm_apply_apply, AddEquiv.symm_apply_apply])
    (hψ := fun _ _ => rfl)
    (ContinuousMonoidHom.ext fun g => e.symm_apply_apply g)
    (AddMonoidHom.ext fun m => f.symm_apply_apply m)
  intro a b hab
  have hleft : ∀ z : H1 G₁ M₁, explicitMap1 G₂ M₂ G₁ M₁ (e : G₁ →ₜ* G₂) f.symm.toAddMonoidHom
      hfinv heqInv (explicitMap1 G₁ M₁ G₂ M₂ (e.symm : G₂ →ₜ* G₁) f.toAddMonoidHom hf heq z) = z :=
    fun z => by
      have h1 := (DFunLike.congr_fun hcomp z).symm
      rw [AddMonoidHom.comp_apply] at h1
      exact h1.trans ((DFunLike.congr_fun hcongr z).trans (by rw [explicitMap1_id G₁ M₁]; rfl))
  rw [← hleft a, ← hleft b, hab]

private theorem explicitCoeff1_injective_of_addEquiv {G M₁ M₂ : Type*}
    [Group G] [TopologicalSpace G]
    [AddCommGroup M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁]
    [DistribMulAction G M₁] [ContinuousSMul G M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [IsTopologicalAddGroup M₂]
    [DistribMulAction G M₂] [ContinuousSMul G M₂]
    (f : M₁ →+[G] M₂) (e : M₁ ≃+ M₂) (hfe : ∀ m, f m = e m)
    (hf : Continuous f) (heinv : Continuous e.symm) :
    Function.Injective (explicitCoeff1 G M₁ f hf) := by
  rw [explicitCoeff1_eq_explicitMap1]
  have h1 := explicitMap1_injective_of_equiv (ContinuousMulEquiv.refl G) e
    (hf.congr fun m => hfe m) heinv
    (fun g m => by change e (g • m) = g • e m; rw [← hfe, ← hfe]; exact f.map_smul g m)
  intro a b hab
  apply h1
  have hcongr := explicitMap1_congr_of_eq G M₁ G M₂ (ContinuousMonoidHom.id G)
    ((ContinuousMulEquiv.refl G).symm : G →ₜ* G) (f : M₁ →+ M₂) e.toAddMonoidHom
    (hf := hf) (hq := hf.congr fun m => hfe m)
    (hφ := fun g m => f.map_smul g m)
    (hψ := fun g m => by change e (g • m) = g • e m; rw [← hfe, ← hfe]; exact f.map_smul g m)
    (ContinuousMonoidHom.ext fun _ => rfl) (AddMonoidHom.ext hfe)
  rw [← DFunLike.congr_fun hcongr a, ← DFunLike.congr_fun hcongr b, hab]

private theorem embKummerClass_eq_zero_iff (σE : E →ₐ[K] SeparableClosure K)
    {U : Subgroup (AbsoluteGaloisGroup K)} (hU : σE.fieldRange.fixingSubgroup = U)
    (m : ℕ) (hm : IsUnit (m : E)) (u : Eˣ) :
    embKummerClass σE hU m hm u = 0 ↔ ∃ v : Eˣ, v ^ m = u := by
  let eK : KummerCoeff E m ≃+ KummerCoeff K m :=
    { toFun := kummerCoeffMapSymm K m E σE
      invFun := kummerCoeffMap K m E σE
      left_inv := kummerCoeffMap_kummerCoeffMapSymm K m E σE
      right_inv := kummerCoeffMapSymm_kummerCoeffMap K m E σE
      map_add' := map_add _ }
  have hinj := explicitMap1_injective_of_equiv (embGaloisEquiv σE hU) eK
    continuous_of_discreteTopology continuous_of_discreteTopology
    (kummerCoeffMapSymm_emb_smul σE hU m)
  have heK : eK.toAddMonoidHom = kummerCoeffMapSymm K m E σE := AddMonoidHom.ext fun _ => rfl
  rw [explicitMap1_congr_of_eq (AbsoluteGaloisGroup E) (KummerCoeff E m) U (KummerCoeff K m)
    ((embGaloisEquiv σE hU).symm : U →ₜ* AbsoluteGaloisGroup E)
    ((embGaloisEquiv σE hU).symm : U →ₜ* AbsoluteGaloisGroup E)
    eK.toAddMonoidHom (kummerCoeffMapSymm K m E σE)
    (hf := continuous_of_discreteTopology) (hq := continuous_of_discreteTopology)
    (hφ := kummerCoeffMapSymm_emb_smul σE hU m) (hψ := kummerCoeffMapSymm_emb_smul σE hU m)
    rfl heK] at hinj
  unfold embKummerClass
  rw [← map_zero (explicitMap1 (AbsoluteGaloisGroup E) (KummerCoeff E m) U (KummerCoeff K m)
      ((embGaloisEquiv σE hU).symm : U →ₜ* AbsoluteGaloisGroup E) (kummerCoeffMapSymm K m E σE)
      continuous_of_discreteTopology (kummerCoeffMapSymm_emb_smul σE hU m)),
    hinj.eq_iff]
  rw [← kummerMap_eq_one_iff (K := E) (n := m) hm u]
  exact ⟨fun h => Multiplicative.toAdd.injective (h.trans toAdd_one.symm),
    fun h => by rw [h, toAdd_one]⟩

private theorem embKummerClass_eq_cocycle (σE : E →ₐ[K] SeparableClosure K)
    {U : Subgroup (AbsoluteGaloisGroup K)} (hU : σE.fieldRange.fixingSubgroup = U)
    (m : ℕ) (hm : IsUnit (m : E)) (u : Eˣ) {α : (SeparableClosure K)ˣ}
    (hα : (α : SeparableClosure K) ^ m = σE u) :
    ∃ c : Z1 U (KummerCoeff K m), (c : H1 _ _) = embKummerClass σE hU m hm u ∧
      ∀ h : U, (((c : U → KummerCoeff K m) h).toMul : (SeparableClosure K)ˣ) =
        Units.map (h : AbsoluteGaloisGroup K).toRingHom.toMonoidHom α * α⁻¹ := by
  let Φ := separableClosureRingEquiv K E σE
  let α₀ : (SeparableClosure E)ˣ := Units.map Φ.symm.toMonoidHom α
  have hα₀ : α₀ ^ m = Units.map (algebraMap E (SeparableClosure E)).toMonoidHom u := by
    apply Units.ext; apply Φ.injective
    change Φ (((α₀ ^ m : (SeparableClosure E)ˣ) : SeparableClosure E)) =
      Φ (algebraMap E (SeparableClosure E) u)
    rw [separableClosureRingEquiv_algebraMap, Units.val_pow_eq_pow_val, map_pow]
    simpa [α₀, Φ] using hα
  let c₀ : Z1 (AbsoluteGaloisGroup E) (KummerCoeff E m) :=
    ⟨kummerCocycle hα₀, kummerCocycle_mem_Z1 hα₀⟩
  let c₁ := cocyclesMap1 (AbsoluteGaloisGroup E) (KummerCoeff E m) U (KummerCoeff K m)
    ((embGaloisEquiv σE hU).symm : U →ₜ* AbsoluteGaloisGroup E) (kummerCoeffMapSymm K m E σE)
    continuous_of_discreteTopology (kummerCoeffMapSymm_emb_smul σE hU m) c₀
  refine ⟨c₁, ?_, fun h => ?_⟩
  · unfold embKummerClass
    rw [kummerMap_eq_kummerCocycleClass hm hα₀, kummerCocycleClass_def hα₀,
      show H1pi _ _ _ = (c₀ : H1 _ _) from rfl, explicitMap1_mk]
  · rw [show (c₁ : U → KummerCoeff K m) h =
        kummerCoeffMapSymm K m E σE (kummerCocycle hα₀ ((embGaloisEquiv σE hU).symm h)) from
      cocyclesMap1_apply _ _ _ _ _ _ _ _ c₀ h]
    rw [toMul_kummerCoeffMapSymm, toMul_kummerCocycle]
    apply Units.ext
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul, Units.val_inv_eq_inv_val,
      AlgEquiv.smul_units_def, map_mul]
    change Φ ((embGaloisEquiv σE hU).symm h (Φ.symm (α : SeparableClosure K))) *
        Φ ((Φ.symm (α : SeparableClosure K))⁻¹) =
      (h : AbsoluteGaloisGroup K) (α : SeparableClosure K) * ((α : SeparableClosure K))⁻¹
    have hact : Φ ((embGaloisEquiv σE hU).symm h (Φ.symm (α : SeparableClosure K))) =
        (h : AbsoluteGaloisGroup K) (α : SeparableClosure K) := by
      simp only [embGaloisEquiv, subgroupEqContinuousMulEquiv,
        ContinuousMulEquiv.symm_trans_apply, absoluteGaloisGroupEquivFixingSubgroup_symm_apply,
        RingEquiv.apply_symm_apply, Φ]
      rfl
    rw [hact, map_inv₀, Φ.apply_symm_apply]

end EmbKummer

private theorem explicitMap1_explicitCor1_of_mulEquiv {G₁ G₂ M₁ M₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [SeparatelyContinuousMul G₁] [Group G₂] [TopologicalSpace G₂]
    [SeparatelyContinuousMul G₂] [AddCommGroup M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁]
    [DistribMulAction G₁ M₁] [ContinuousSMul G₁ M₁] [AddCommGroup M₂] [TopologicalSpace M₂]
    [IsTopologicalAddGroup M₂] [DistribMulAction G₂ M₂] [ContinuousSMul G₂ M₂]
    (e : G₁ ≃ₜ* G₂) (U₁ : Subgroup G₁) [U₁.FiniteIndex] (hU₁ : IsOpen (U₁ : Set G₁))
    (U₂ : Subgroup G₂) [U₂.FiniteIndex] (hU₂ : IsOpen (U₂ : Set G₂))
    (hmem : ∀ g : G₁, g ∈ U₁ ↔ e g ∈ U₂) (eU : U₁ ≃ₜ* U₂) (heU : ∀ u : U₁, (eU u : G₂) = e u)
    (f : M₁ →+ M₂) (hf : Continuous f)
    (hequiv : ∀ (g₂ : G₂) (m : M₁), f ((e.symm : G₂ →ₜ* G₁) g₂ • m) = g₂ • f m)
    (hequivU : ∀ (u₂ : U₂) (m : M₁), f ((eU.symm : U₂ →ₜ* U₁) u₂ • m) = u₂ • f m) (x : H1 U₁ M₁) :
    explicitMap1 G₁ M₁ G₂ M₂ (e.symm : G₂ →ₜ* G₁) f hf hequiv (explicitCor1 G₁ M₁ U₁ hU₁ x) =
      explicitCor1 G₂ M₂ U₂ hU₂
        (explicitMap1 U₁ M₁ U₂ M₂ (eU.symm : U₂ →ₜ* U₁) f hf hequivU x) := by
  have heq : ∀ g₁ m, f (g₁ • m) = e g₁ • f m := fun g₁ m => by
    simpa [ContinuousMulEquiv.symm_apply_apply] using hequiv (e g₁) m
  let qEquiv : G₁ ⧸ U₁ ≃ G₂ ⧸ U₂ :=
    { toFun := Quotient.lift (fun g => (QuotientGroup.mk (e g) : G₂ ⧸ U₂)) fun a b hab =>
        QuotientGroup.eq.mpr (by
          simpa [map_mul, map_inv] using (hmem (a⁻¹ * b)).mp (QuotientGroup.leftRel_apply.mp hab))
      invFun := Quotient.lift (fun g => (QuotientGroup.mk (e.symm g) : G₁ ⧸ U₁)) fun a b hab =>
        QuotientGroup.eq.mpr (by
          have : e (e.symm (a⁻¹ * b)) ∈ U₂ := by simpa using QuotientGroup.leftRel_apply.mp hab
          simpa [map_mul, map_inv] using (hmem _).mpr this)
      left_inv := fun q => Quotient.inductionOn' q fun g => by
        change (QuotientGroup.mk (e.symm (e g)) : G₁ ⧸ U₁) = QuotientGroup.mk g; simp
      right_inv := fun q => Quotient.inductionOn' q fun g => by
        change (QuotientGroup.mk (e (e.symm g)) : G₂ ⧸ U₂) = QuotientGroup.mk g; simp }
  let t₂ : G₂ ⧸ U₂ → G₂ := fun q => e (Quotient.out (qEquiv.symm q))
  have ht₂ : ∀ q, (QuotientGroup.mk (t₂ q) : G₂ ⧸ U₂) = q := fun q => by
    have h := congrArg qEquiv (Quotient.out_eq (qEquiv.symm q))
    rwa [show qEquiv (QuotientGroup.mk _) = QuotientGroup.mk (e _) from rfl,
      Equiv.apply_symm_apply] at h
  rw [explicitCor1_eq_transversal G₂ M₂ U₂ t₂ ht₂ hU₂]
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitCor1_mk, explicitMap1_mk, explicitMap1_mk, explicitCor1Transversal_mk]
    apply congrArg (fun z : Z1 G₂ M₂ => (z : H1 G₂ M₂)); apply Subtype.ext; ext γ₂
    rw [cocyclesMap1_apply, coe_cocyclesCor1, coe_cocyclesCor1, cochainsCor1_apply,
      cochainsCor1_apply, map_sum]
    refine Finset.sum_equiv qEquiv (fun _ => by simp) fun u₁ _ => ?_
    rw [heq, cocyclesMap1_apply]
    have ht_eq : ∀ u, t₂ (qEquiv u) = e (Quotient.out u) := fun u => by simp [t₂]
    have hword : lWord U₂ t₂ (qEquiv u₁) γ₂ = e (lWord U₁ Quotient.out u₁ (e.symm γ₂)) := by
      simpa using lWord_map U₁ Quotient.out U₂ t₂ e.toMonoidHom qEquiv (fun _ => rfl) ht_eq u₁
        (e.symm γ₂)
    rw [ht_eq u₁, show (eU.symm : U₂ →ₜ* U₁) ⟨lWord U₂ t₂ (qEquiv u₁) γ₂,
      lWord_mem U₂ t₂ ht₂ (qEquiv u₁) γ₂⟩ = ⟨lWord U₁ Quotient.out u₁ (e.symm γ₂),
        lWord_mem U₁ Quotient.out Quotient.out_eq u₁ (e.symm γ₂)⟩ from Subtype.ext (e.injective (by
          rw [← heU]; simpa [ContinuousMulEquiv.apply_symm_apply] using hword))]; rfl

private theorem explicitMap1_kummerCocycleClass_eq_of_ringEquiv
    {F H : Type*} [Field F] [Algebra K F] (σ : F →ₐ[K] SeparableClosure K) {m : ℕ}
    [Group H] [TopologicalSpace H] [DistribMulAction H (KummerCoeff K m)]
    [ContinuousSMul H (KummerCoeff K m)] (ιH : H →* AbsoluteGaloisGroup K)
    (hact : ∀ (h : H) (y : KummerCoeff K m), h • y = ιH h • y) {b : Fˣ} {α : (SeparableClosure F)ˣ}
    (hα : α ^ m = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom b)
    (Φ₁ Φ₂ : SeparableClosure F ≃+* SeparableClosure K)
    (hΦ₁ : ∀ x : F, Φ₁ (algebraMap F (SeparableClosure F) x) = σ x)
    (hΦ₂ : ∀ x : F, Φ₂ (algebraMap F (SeparableClosure F) x) = σ x)
    (φ₁ φ₂ : H →ₜ* AbsoluteGaloisGroup F)
    (hφ₁ : ∀ (h : H) (x : SeparableClosure F), Φ₁ (φ₁ h x) = ιH h (Φ₁ x))
    (hφ₂ : ∀ (h : H) (x : SeparableClosure F), Φ₂ (φ₂ h x) = ιH h (Φ₂ x))
    (f₁ f₂ : KummerCoeff F m →+ KummerCoeff K m)
    (hf₁ : ∀ y, ((f₁ y).toMul : (SeparableClosure K)ˣ) = Units.map Φ₁.toMonoidHom y.toMul)
    (hf₂ : ∀ y, ((f₂ y).toMul : (SeparableClosure K)ˣ) = Units.map Φ₂.toMonoidHom y.toMul)
    (heq₁ : ∀ (h : H) (y : KummerCoeff F m), f₁ (φ₁ h • y) = h • f₁ y)
    (heq₂ : ∀ (h : H) (y : KummerCoeff F m), f₂ (φ₂ h • y) = h • f₂ y) :
    explicitMap1 (AbsoluteGaloisGroup F) (KummerCoeff F m) H (KummerCoeff K m)
        φ₁ f₁ continuous_of_discreteTopology heq₁ (kummerCocycleClass hα) =
      explicitMap1 (AbsoluteGaloisGroup F) (KummerCoeff F m) H (KummerCoeff K m)
        φ₂ f₂ continuous_of_discreteTopology heq₂ (kummerCocycleClass hα) := by
  let cα : Z1 (AbsoluteGaloisGroup F) (KummerCoeff F m) :=
    ⟨kummerCocycle hα, kummerCocycle_mem_Z1 hα⟩
  rw [kummerCocycleClass_def hα, show H1pi _ _ _ = (cα : H1 _ _) from rfl,
    explicitMap1_mk, explicitMap1_mk, ← sub_eq_zero, ← QuotientAddGroup.mk_sub]
  let β₁ := Units.map Φ₁.toMonoidHom α; let β₂ := Units.map Φ₂.toMonoidHom α
  have hβ : (β₁ * β₂⁻¹) ^ m = 1 := by
    rw [mul_pow, inv_pow, mul_inv_eq_one]; apply Units.ext
    change (Φ₁.toMonoidHom : SeparableClosure F →* SeparableClosure K) α ^ m =
      (Φ₂.toMonoidHom : SeparableClosure F →* SeparableClosure K) α ^ m
    rw [← map_pow, ← map_pow]
    change Φ₁ ((α ^ m : (SeparableClosure F)ˣ) : SeparableClosure F) =
      Φ₂ ((α ^ m : (SeparableClosure F)ˣ) : SeparableClosure F)
    rw [hα]; exact (hΦ₁ b).trans (hΦ₂ b).symm
  let ξ : KummerCoeff K m := Additive.ofMul ⟨β₁ * β₂⁻¹, (mem_rootsOfUnity m _).mpr hβ⟩
  refine H1pi_eq_zero_iff.mpr (by
    rw [show ((cocyclesMap1 _ _ _ _ φ₁ f₁ continuous_of_discreteTopology heq₁ cα -
        cocyclesMap1 _ _ _ _ φ₂ f₂ continuous_of_discreteTopology heq₂ cα :
        Z1 H (KummerCoeff K m)) : H → KummerCoeff K m) = d0 H (KummerCoeff K m) ξ by
      funext h; refine Additive.toMul.injective (Subtype.ext ?_)
      have hv : ∀ (Φ : SeparableClosure F ≃+* SeparableClosure K) (φ : H →ₜ* AbsoluteGaloisGroup F)
          (f : KummerCoeff F m →+ KummerCoeff K m), (∀ x, Φ (φ h x) = ιH h (Φ x)) →
          (∀ y, ((f y).toMul : (SeparableClosure K)ˣ) = Units.map Φ.toMonoidHom y.toMul) →
          ((f (kummerCocycle hα (φ h))).toMul : (SeparableClosure K)ˣ) =
            ιH h • Units.map Φ.toMonoidHom α * (Units.map Φ.toMonoidHom α)⁻¹ :=
        fun Φ φ f hφ hf => by
          rw [hf, toMul_kummerCocycle]; apply Units.ext
          simpa [AlgEquiv.smul_units_def, map_mul, map_inv₀] using hφ (α : SeparableClosure F)
      rw [AddSubgroup.coe_sub, Pi.sub_apply, cocyclesMap1_apply, cocyclesMap1_apply, d0_apply, hact]
      simp only [cα, toMul_sub, div_eq_mul_inv, Subgroup.coe_mul, Subgroup.coe_inv,
        hv Φ₁ φ₁ f₁ (hφ₁ h) hf₁, hv Φ₂ φ₂ f₂ (hφ₂ h) hf₂, ξ, Additive.toMul_smul, toMul_ofMul]
      change ιH h • β₁ * β₁⁻¹ * (ιH h • β₂ * β₂⁻¹)⁻¹ = ιH h • (β₁ * β₂⁻¹) * (β₁ * β₂⁻¹)⁻¹
      rw [smul_mul', smul_inv', mul_inv_rev, mul_inv_rev, inv_inv]
      exact Units.ext (by simp only [Units.val_mul]; ring)]
    exact d0_mem_B1 ξ)

section EmbCor

variable {E F : Type*} [Field E] [Field F] [Algebra K E] [Algebra K F] [Algebra E F]

private theorem explicitMap1_embKummerClass_compat (σE : E →ₐ[K] SeparableClosure K)
    (σF : F →ₐ[K] SeparableClosure K) {UE UF : Subgroup (AbsoluteGaloisGroup K)}
    (hUE : σE.fieldRange.fixingSubgroup = UE) (hUF : σF.fieldRange.fixingSubgroup = UF)
    (hVU : UF ≤ UE) (m : ℕ) (hmF : IsUnit (m : F)) (u : Fˣ) (σ : F →ₐ[E] SeparableClosure E)
    (hσ : ∀ x, separableClosureRingEquiv K E σE (σ x) = σF x)
    (eU : σ.fieldRange.fixingSubgroup ≃ₜ* UF.subgroupOf UE)
    (heU : ∀ y : UF.subgroupOf UE,
      (eU.symm y : AbsoluteGaloisGroup E) = (embGaloisEquiv σE hUE).symm y.1)
    (heR : ∀ (h : UF.subgroupOf UE) (y : KummerCoeff E m), kummerCoeffMapSymm K m E σE
      ((eU.symm : UF.subgroupOf UE →ₜ* σ.fieldRange.fixingSubgroup) h • y) =
      h • kummerCoeffMapSymm K m E σE y) :
    explicitMap1 UF (KummerCoeff K m) (UF.subgroupOf UE) (KummerCoeff K m)
        (Subgroup.subgroupOfContinuousMulEquivOfLe hVU : UF.subgroupOf UE →ₜ* UF)
        (AddMonoidHom.id _) continuous_id (smul_subgroupOf_eq hVU)
        (embKummerClass σF hUF m hmF u) =
      explicitMap1 σ.fieldRange.fixingSubgroup (KummerCoeff E m) (UF.subgroupOf UE)
        (KummerCoeff K m) (eU.symm : UF.subgroupOf UE →ₜ* σ.fieldRange.fixingSubgroup)
        (kummerCoeffMapSymm K m E σE) continuous_of_discreteTopology heR
        (explicitMap1 (AbsoluteGaloisGroup F) (KummerCoeff F m) σ.fieldRange.fixingSubgroup
          (KummerCoeff E m) ((absoluteGaloisGroupEquivFixingSubgroup E F σ).symm :
            σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup F)
          (kummerCoeffMapSymm E m F σ) continuous_of_discreteTopology
          (kummerCoeffMapSymm_smul E m F σ) (Multiplicative.toAdd (kummerMap F m hmF u))) := by
  obtain ⟨α, hα⟩ := exists_pow_eq_units_map hmF u
  unfold embKummerClass; rw [kummerMap_eq_kummerCocycleClass hmF hα]
  let ΦE := separableClosureRingEquiv K E σE
  let φF : UF →ₜ* AbsoluteGaloisGroup F := (embGaloisEquiv σF hUF).symm
  let ψ1 : UF.subgroupOf UE →ₜ* UF := Subgroup.subgroupOfContinuousMulEquivOfLe hVU
  let φσ : σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup F :=
    (absoluteGaloisGroupEquivFixingSubgroup E F σ).symm
  let ψ2 : UF.subgroupOf UE →ₜ* σ.fieldRange.fixingSubgroup := eU.symm
  have hL := (DFunLike.congr_fun (explicitMap1_comp (AbsoluteGaloisGroup F) (KummerCoeff F m) UF
    (KummerCoeff K m) φF (kummerCoeffMapSymm K m F σF) continuous_of_discreteTopology
    (kummerCoeffMapSymm_emb_smul σF hUF m) (UF.subgroupOf UE) (KummerCoeff K m) ψ1
    (AddMonoidHom.id _) continuous_id (smul_subgroupOf_eq hVU)) (kummerCocycleClass hα)).symm
  have hR := (DFunLike.congr_fun (explicitMap1_comp (AbsoluteGaloisGroup F) (KummerCoeff F m)
    σ.fieldRange.fixingSubgroup (KummerCoeff E m) φσ (kummerCoeffMapSymm E m F σ)
    continuous_of_discreteTopology (kummerCoeffMapSymm_smul E m F σ) (UF.subgroupOf UE)
    (KummerCoeff K m) ψ2 (kummerCoeffMapSymm K m E σE) continuous_of_discreteTopology heR)
    (kummerCocycleClass hα)).symm
  rw [AddMonoidHom.comp_apply] at hL hR
  refine hL.trans ((explicitMap1_kummerCocycleClass_eq_of_ringEquiv σF
    (UE.subtype.comp (UF.subgroupOf UE).subtype) (fun _ _ => rfl) hα
    (separableClosureRingEquiv K F σF) ((separableClosureRingEquiv E F σ).trans ΦE)
    (fun x => separableClosureRingEquiv_algebraMap K F σF x)
    (fun x => by rw [RingEquiv.trans_apply, separableClosureRingEquiv_algebraMap]; exact hσ x)
    (φF.comp ψ1) (φσ.comp ψ2)
    (fun h x => by
      change separableClosureRingEquiv K F σF ((embGaloisEquiv σF hUF).symm ⟨(h : UE).1, h.2⟩ x) =
        (h : UE).1 _
      simp only [embGaloisEquiv, subgroupEqContinuousMulEquiv, ContinuousMulEquiv.symm_trans_apply,
        absoluteGaloisGroupEquivFixingSubgroup_symm_apply, RingEquiv.apply_symm_apply]; rfl)
    (fun h x => by
      change ΦE (separableClosureRingEquiv E F σ
        ((absoluteGaloisGroupEquivFixingSubgroup E F σ).symm (eU.symm h) x)) = (h : UE).1 _
      rw [absoluteGaloisGroupEquivFixingSubgroup_symm_apply, RingEquiv.apply_symm_apply, heU h]
      simp only [embGaloisEquiv, subgroupEqContinuousMulEquiv, ContinuousMulEquiv.symm_trans_apply,
        absoluteGaloisGroupEquivFixingSubgroup_symm_apply, RingEquiv.apply_symm_apply,
        RingEquiv.trans_apply, ΦE]; rfl)
    ((AddMonoidHom.id _).comp (kummerCoeffMapSymm K m F σF))
    ((kummerCoeffMapSymm K m E σE).comp (kummerCoeffMapSymm E m F σ))
    (fun y => toMul_kummerCoeffMapSymm K m F σF y)
    (fun y => Units.ext (by
      simp only [AddMonoidHom.comp_apply, toMul_kummerCoeffMapSymm, ΦE, Units.coe_map]; rfl))
    _ _).trans hR.symm)

private theorem explicitCor1Le_embKummerClass [FiniteDimensional E F]
    (σE : E →ₐ[K] SeparableClosure K) (σF : F →ₐ[K] SeparableClosure K)
    (hcompat : ∀ r : E, σF (algebraMap E F r) = σE r) {UE UF : Subgroup (AbsoluteGaloisGroup K)}
    (hUE : σE.fieldRange.fixingSubgroup = UE) (hUF : σF.fieldRange.fixingSubgroup = UF)
    (hVU : UF ≤ UE) [(UF.subgroupOf UE).FiniteIndex]
    (hV : IsOpen ((UF.subgroupOf UE : Subgroup UE) : Set UE))
    (m : ℕ) (hmF : IsUnit (m : F)) (hmE : IsUnit (m : E)) (u : Fˣ) :
    explicitCor1Le (AbsoluteGaloisGroup K) (KummerCoeff K m) UE UF hVU hV
        (embKummerClass σF hUF m hmF u) =
      embKummerClass σE hUE m hmE (Algebra.normUnits E u) := by
  let ΦE := separableClosureRingEquiv K E σE
  let σ : F →ₐ[E] SeparableClosure E :=
    { toRingHom := ΦE.symm.toRingHom.comp σF.toRingHom
      commutes' := fun x => by
        change ΦE.symm (σF (algebraMap E F x)) = algebraMap E (SeparableClosure E) x
        rw [hcompat x]; exact separableClosureRingEquiv_symm_apply_eq_algebraMap K E σE x }
  have hσ : ∀ x, ΦE (σ x) = σF x := fun x => ΦE.apply_symm_apply (σF x)
  have hcor := congrArg Multiplicative.toAdd (kummerCor_kummerMap E m F σ hmF u)
  rw [toAdd_kummerCor] at hcor
  have htrans := congrArg (explicitMap1 (AbsoluteGaloisGroup E) (KummerCoeff E m) UE
    (KummerCoeff K m) ((embGaloisEquiv σE hUE).symm : UE →ₜ* AbsoluteGaloisGroup E)
    (kummerCoeffMapSymm K m E σE) continuous_of_discreteTopology
    (kummerCoeffMapSymm_emb_smul σE hUE m)) hcor
  have hact : ∀ (g : AbsoluteGaloisGroup E) (y : SeparableClosure K),
      (embGaloisEquiv σE hUE g : AbsoluteGaloisGroup K) y = ΦE (g (ΦE.symm y)) := fun g y =>
    absoluteGaloisGroupEquivFixingSubgroup_apply K E σE g y
  have hmem : ∀ g : AbsoluteGaloisGroup E,
      g ∈ σ.fieldRange.fixingSubgroup ↔ embGaloisEquiv σE hUE g ∈ UF.subgroupOf UE := by
    intro g; rw [Subgroup.mem_subgroupOf, ← hUF]; constructor
    · rintro hg ⟨_, ⟨x, rfl⟩⟩
      change (embGaloisEquiv σE hUE g : AbsoluteGaloisGroup K) (σF x) = σF x
      rw [hact, ← hσ x, ΦE.symm_apply_apply]; exact congrArg ΦE (hg ⟨σ x, ⟨x, rfl⟩⟩)
    · rintro hg ⟨_, ⟨x, rfl⟩⟩
      apply ΦE.injective; change ΦE (g (σ x)) = ΦE (σ x)
      have h2 : (embGaloisEquiv σE hUE g : AbsoluteGaloisGroup K) (σF x) = σF x :=
        hg ⟨σF x, ⟨x, rfl⟩⟩
      rw [hσ x, ← h2, hact, ← hσ x, ΦE.symm_apply_apply]
  let eU : σ.fieldRange.fixingSubgroup ≃ₜ* UF.subgroupOf UE :=
    { toFun := fun x => ⟨embGaloisEquiv σE hUE x.1, (hmem x.1).mp x.2⟩
      invFun := fun y => ⟨(embGaloisEquiv σE hUE).symm y.1,
        (hmem _).mpr (by simpa only [ContinuousMulEquiv.apply_symm_apply] using y.2)⟩
      left_inv := fun x => Subtype.ext ((embGaloisEquiv σE hUE).symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext ((embGaloisEquiv σE hUE).apply_symm_apply y.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      continuous_toFun :=
        ((embGaloisEquiv σE hUE).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((embGaloisEquiv σE hUE).continuous_invFun.comp continuous_subtype_val).subtype_mk _ }
  have heR : ∀ (h : UF.subgroupOf UE) (y : KummerCoeff E m), kummerCoeffMapSymm K m E σE
      ((eU.symm : UF.subgroupOf UE →ₜ* σ.fieldRange.fixingSubgroup) h • y) =
      h • kummerCoeffMapSymm K m E σE y := fun h y => kummerCoeffMapSymm_emb_smul σE hUE m h.1 y
  have hmapcor := explicitMap1_explicitCor1_of_mulEquiv (embGaloisEquiv σE hUE)
    σ.fieldRange.fixingSubgroup (isOpen_fixingSubgroup_fieldRange E F σ) (UF.subgroupOf UE) hV
    hmem eU (fun _ => rfl) (kummerCoeffMapSymm K m E σE) continuous_of_discreteTopology
    (kummerCoeffMapSymm_emb_smul σE hUE m) heR
    (explicitMap1 (AbsoluteGaloisGroup F) (KummerCoeff F m) σ.fieldRange.fixingSubgroup
      (KummerCoeff E m) ((absoluteGaloisGroupEquivFixingSubgroup E F σ).symm :
        σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup F)
      (kummerCoeffMapSymm E m F σ) continuous_of_discreteTopology
      (kummerCoeffMapSymm_smul E m F σ) (Multiplicative.toAdd (kummerMap F m hmF u)))
  exact ((explicitCor1Le_eq_explicitCor1_explicitMap1 UE UF hVU hV
    (embKummerClass σF hUF m hmF u)).trans (congrArg _ (explicitMap1_embKummerClass_compat σE σF
    hUE hUF hVU m hmF u σ hσ eU (fun _ => rfl) heR))).trans (hmapcor.symm.trans htrans)

end EmbCor

private theorem fieldRange_val_fixingSubgroup (E : IntermediateField K (SeparableClosure K)) :
    E.val.fieldRange.fixingSubgroup = E.fixingSubgroup :=
  congrArg IntermediateField.fixingSubgroup (IntermediateField.fieldRange_val (S := E))

private theorem explicitCor1Le_intermediate_norm [NeZero (p : K)]
    {E F : IntermediateField K (SeparableClosure K)} (hEF : E ≤ F)
    [FiniteDimensional K F]
    [(F.fixingSubgroup.subgroupOf E.fixingSubgroup).FiniteIndex]
    (hV : IsOpen ((F.fixingSubgroup.subgroupOf E.fixingSubgroup : Subgroup E.fixingSubgroup) :
      Set E.fixingSubgroup)) (m : ℕ) (u : Fˣ) :
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    explicitCor1Le (AbsoluteGaloisGroup K) (KummerCoeff K (p ^ m)) E.fixingSubgroup
        F.fixingSubgroup (IntermediateField.fixingSubgroup_antitone hEF) hV
        (embKummerClass F.val (fieldRange_val_fixingSubgroup F) (p ^ m)
          (isUnit_pow_field (K := K) m) u) =
      embKummerClass E.val (fieldRange_val_fixingSubgroup E) (p ^ m)
        (isUnit_pow_field (K := K) m) (Algebra.normUnits E u) := by
  intro _
  have _ : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have _ : FiniteDimensional E F := FiniteDimensional.right K E F
  exact explicitCor1Le_embKummerClass E.val F.val (fun _ => rfl) (fieldRange_val_fixingSubgroup E)
    (fieldRange_val_fixingSubgroup F) (IntermediateField.fixingSubgroup_antitone hEF) hV (p ^ m)
    _ _ u

/-- Kummer class of `u ∈ K(ζ_{p^n})ˣ` at modulus `p ^ m` in `H¹(U_n, (ℤ / p^m ℤ)(1))`. -/
noncomputable def kummerTateClassMod [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (n m : ℕ) (u : (cyclotomicLayer rs n)ˣ) :
    H1 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) 1 m) :=
  explicitCoeff1 (cyclotomicFixingSubgroup rs n) (KummerCoeff K (p ^ m))
    (restrictDistribMulActionHom (cyclotomicFixingSubgroup rs n) (kummerCoeffToTateTwistOne rs m))
    continuous_of_discreteTopology (embKummerClass (cyclotomicLayer rs n).val
      (fieldRange_val_fixingSubgroup _) (p ^ m) (isUnit_pow_field (K := K) m) u)

/-- Kummer class of `u ∈ K(ζ_{p^n})ˣ` in `H¹(Gal(Kˢ / K(ζ_{p^n})), (ℤ / p^n ℤ)(1))`. -/
noncomputable def kummerTateClass [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (n : ℕ) (u : (cyclotomicLayer rs n)ˣ) :
    H1 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) 1 n) :=
  kummerTateClassMod rs n n u

/-- `kummerTateClass` converts unit multiplication into cohomology addition. -/
theorem kummerTateClass_mul [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (n : ℕ) (u v : (cyclotomicLayer rs n)ˣ) :
    kummerTateClass rs n (u * v) = kummerTateClass rs n u + kummerTateClass rs n v := by
  unfold kummerTateClass kummerTateClassMod
  rw [embKummerClass_mul, map_add]

/-- `kummerTateClass` sends `1` to `0`. -/
@[simp] theorem kummerTateClass_one [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (n : ℕ) :
    kummerTateClass rs n 1 = 0 := by
  unfold kummerTateClass kummerTateClassMod
  rw [embKummerClass_one, map_zero]

/-- Exact Kummer kernel criterion for `kummerTateClass`: the class of `u` vanishes in
`H¹(U_n, (ℤ / p^n ℤ)(1))` if and only if `u` is a `p ^ n`-th power in `K(ζ_{p^n})ˣ`. -/
theorem kummerTateClass_eq_zero_iff [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (n : ℕ) (u : (cyclotomicLayer rs n)ˣ) :
    kummerTateClass rs n u = 0 ↔ ∃ v : (cyclotomicLayer rs n)ˣ, v ^ (p ^ n) = u := by
  have hcoeff_inj : Function.Injective (explicitCoeff1 (cyclotomicFixingSubgroup rs n)
      (KummerCoeff K (p ^ n))
      (restrictDistribMulActionHom (cyclotomicFixingSubgroup rs n) (kummerCoeffToTateTwistOne rs n))
      continuous_of_discreteTopology) :=
    explicitCoeff1_injective_of_addEquiv _ (kummerCoeffEquivTateTwistOne rs n)
      (fun m => restrictDistribMulActionHom_apply _ _ m)
      continuous_of_discreteTopology continuous_of_discreteTopology
  unfold kummerTateClass kummerTateClassMod
  rw [← map_zero (explicitCoeff1 (cyclotomicFixingSubgroup rs n) (KummerCoeff K (p ^ n))
      (restrictDistribMulActionHom (cyclotomicFixingSubgroup rs n) (kummerCoeffToTateTwistOne rs n))
      continuous_of_discreteTopology), hcoeff_inj.eq_iff]
  exact embKummerClass_eq_zero_iff (cyclotomicLayer rs n).val
    (fieldRange_val_fixingSubgroup (cyclotomicLayer rs n)) (p ^ n)
    (isUnit_pow_field (K := K) n) u

/-- Explicit cocycle representative for `kummerTateClass rs n u` attached to any `p ^ n`-th root
`α ∈ (SeparableClosure K)ˣ` of `u`. -/
theorem kummerTateClass_eq_cocycle [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (n : ℕ) (u : (cyclotomicLayer rs n)ˣ)
    {α : (SeparableClosure K)ˣ}
    (hα : (α : SeparableClosure K) ^ (p ^ n) = ((u : cyclotomicLayer rs n) : SeparableClosure K)) :
    ∃ c : Z1 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) 1 n),
      (c : H1 _ _) = kummerTateClass rs n u ∧
      ∀ h : cyclotomicFixingSubgroup rs n,
        (((kummerCoeffEquivTateTwistOne rs n).symm ((c : _ → _) h)).toMul :
          (SeparableClosure K)ˣ) =
          Units.map (h : AbsoluteGaloisGroup K).toRingHom.toMonoidHom α * α⁻¹ := by
  obtain ⟨c₁, hc₁_eq, hc₁_val⟩ := embKummerClass_eq_cocycle (cyclotomicLayer rs n).val
    (fieldRange_val_fixingSubgroup (cyclotomicLayer rs n)) (p ^ n)
    (isUnit_pow_field (K := K) n) u hα
  let f := restrictDistribMulActionHom (cyclotomicFixingSubgroup rs n)
    (kummerCoeffToTateTwistOne rs n)
  let c₂ := cocyclesMap1 (cyclotomicFixingSubgroup rs n) (KummerCoeff K (p ^ n))
    (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) 1 n)
    (ContinuousMonoidHom.id _) (f : _ →+ _) continuous_of_discreteTopology
    (fun g m => f.map_smul g m) c₁
  refine ⟨c₂, ?_, fun h => ?_⟩
  · unfold kummerTateClass kummerTateClassMod
    rw [← hc₁_eq, explicitCoeff1_mk]
  · rw [show (c₂ : cyclotomicFixingSubgroup rs n → TateTwist (absCyclotomicChar K p) 1 n) h =
        f ((c₁ : cyclotomicFixingSubgroup rs n → KummerCoeff K (p ^ n)) h) from
      cocyclesMap1_apply _ _ _ _ _ _ _ _ c₁ h]
    rw [show f ((c₁ : cyclotomicFixingSubgroup rs n → KummerCoeff K (p ^ n)) h) =
        kummerCoeffEquivTateTwistOne rs n
          ((c₁ : cyclotomicFixingSubgroup rs n → KummerCoeff K (p ^ n)) h) from
        restrictDistribMulActionHom_apply _ _ _, AddEquiv.symm_apply_apply]
    exact hc₁_val h

/-- Twisted Kummer class in `H¹(Gal(Kˢ / K(ζ_{p^n})), (ℤ / p^n ℤ)(i))`. -/
noncomputable def kummerTwistClass [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) (u : (cyclotomicLayer rs n)ˣ) :
    H1 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) i n) :=
  explicitCup10 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) 1 n)
    (TateTwist (absCyclotomicChar K p) (i - 1) n) (TateTwist (absCyclotomicChar K p) i n)
    (tateTwistPairingOneSub (absCyclotomicChar K p) i n)
    (continuous_tateTwistPairingOneSub (absCyclotomicChar K p) i n)
    (fun g => tateTwistPairingOneSub_smul (absCyclotomicChar K p) i n g)
    (kummerTateClass rs n u) (tateTwistGen rs (i - 1) n)

/-- Unfolding lemma for `kummerTwistClass`. -/
theorem kummerTwistClass_def [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) (u : (cyclotomicLayer rs n)ˣ) :
    kummerTwistClass rs i n u =
      explicitCup10 (cyclotomicFixingSubgroup rs n) (TateTwist (absCyclotomicChar K p) 1 n)
        (TateTwist (absCyclotomicChar K p) (i - 1) n) (TateTwist (absCyclotomicChar K p) i n)
        (tateTwistPairingOneSub (absCyclotomicChar K p) i n)
        (continuous_tateTwistPairingOneSub (absCyclotomicChar K p) i n)
        (fun g => tateTwistPairingOneSub_smul (absCyclotomicChar K p) i n g)
        (kummerTateClass rs n u) (tateTwistGen rs (i - 1) n) := by
  rfl

/-- Level-`n` Soulé cohomology class in `H¹(G_K, (ℤ / p^n ℤ)(i))` for `u ∈ K(ζ_{p^n})ˣ`. -/
noncomputable def souleClassLevel [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) (u : (cyclotomicLayer rs n)ˣ) :
    H1 (AbsoluteGaloisGroup K) (TateTwist (absCyclotomicChar K p) i n) :=
  explicitCor1 (AbsoluteGaloisGroup K) (TateTwist (absCyclotomicChar K p) i n)
    (cyclotomicFixingSubgroup rs n) (isOpen_cyclotomicFixingSubgroup rs n)
    (kummerTwistClass rs i n u)

/-- Unfolding lemma for `souleClassLevel`. -/
theorem souleClassLevel_def [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) (u : (cyclotomicLayer rs n)ˣ) :
    souleClassLevel rs i n u =
      explicitCor1 (AbsoluteGaloisGroup K) (TateTwist (absCyclotomicChar K p) i n)
        (cyclotomicFixingSubgroup rs n) (isOpen_cyclotomicFixingSubgroup rs n)
        (kummerTwistClass rs i n u) := by
  rfl

private theorem reduce_kummerTateClass_succ [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (n : ℕ) (u : (cyclotomicLayer rs (n + 1))ˣ) :
    explicitCoeff1 (cyclotomicFixingSubgroup rs (n + 1))
        (TateTwist (absCyclotomicChar K p) 1 (n + 1))
        (restrictDistribMulActionHom (cyclotomicFixingSubgroup rs (n + 1))
          (ZModTwist.reduce (tateTwistChar (absCyclotomicChar K p) 1) (Nat.le_succ n)))
        continuous_of_discreteTopology (kummerTateClass rs (n + 1) u) =
      kummerTateClassMod rs (n + 1) n u := by
  unfold kummerTateClass kummerTateClassMod
  let V := cyclotomicFixingSubgroup rs (n + 1)
  let x := embKummerClass (cyclotomicLayer rs (n + 1)).val (fieldRange_val_fixingSubgroup _)
    (p ^ (n + 1)) (isUnit_pow_field (K := K) (n + 1)) u
  have hcomp : (restrictDistribMulActionHom V
      (ZModTwist.reduce (tateTwistChar (absCyclotomicChar K p) 1) (Nat.le_succ n))).comp
      (restrictDistribMulActionHom V (kummerCoeffToTateTwistOne rs (n + 1))) =
      (restrictDistribMulActionHom V (kummerCoeffToTateTwistOne rs n)).comp
      (restrictDistribMulActionHom V (kummerCoeffPow K (pow_dvd_pow p (Nat.le_succ n)))) :=
    DistribMulActionHom.ext fun z => by
      simp only [DistribMulActionHom.comp_apply, restrictDistribMulActionHom_apply]
      exact reduce_kummerCoeffToTateTwistOne rs (Nat.le_succ n) z
  have h1 := DFunLike.congr_fun (explicitCoeff1_comp V (KummerCoeff K (p ^ (n + 1)))
    (restrictDistribMulActionHom V (kummerCoeffToTateTwistOne rs (n + 1)))
    (restrictDistribMulActionHom V
      (ZModTwist.reduce (tateTwistChar (absCyclotomicChar K p) 1) (Nat.le_succ n)))
    continuous_of_discreteTopology continuous_of_discreteTopology).symm x
  have h2 := DFunLike.congr_fun (explicitCoeff1_comp V (KummerCoeff K (p ^ (n + 1)))
    (restrictDistribMulActionHom V (kummerCoeffPow K (pow_dvd_pow p (Nat.le_succ n))))
    (restrictDistribMulActionHom V (kummerCoeffToTateTwistOne rs n))
    continuous_of_discreteTopology continuous_of_discreteTopology) x
  rw [AddMonoidHom.comp_apply] at h1 h2
  exact h1.trans ((explicitCoeff1_congr hcomp _ _ _).trans (h2.trans (congrArg _
    (explicitCoeff1_kummerCoeffPow_embKummerClass (cyclotomicLayer rs (n + 1)).val
      (fieldRange_val_fixingSubgroup _) (pow_dvd_pow p (Nat.le_succ n)) _ _ u))))

private theorem explicitCor1Le_kummerTateClassMod_succ [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (n : ℕ) (u : (cyclotomicLayer rs (n + 1))ˣ) :
    explicitCor1Le (AbsoluteGaloisGroup K) (TateTwist (absCyclotomicChar K p) 1 n)
        (cyclotomicFixingSubgroup rs n) (cyclotomicFixingSubgroup rs (n + 1))
        (cyclotomicFixingSubgroup_succ_le rs n) (isOpen_cyclotomicFixingSubgroup_subgroupOf rs n)
        (kummerTateClassMod rs (n + 1) n u) =
      kummerTateClass rs n (cyclotomicLayerNormUnits rs n u) := by
  unfold kummerTateClass kummerTateClassMod cyclotomicLayerNormUnits
  rw [explicitCoeff1_congr (DistribMulActionHom.ext fun _ => by
        simp only [restrictDistribMulActionHom_apply, restrictSubgroupDistribMulActionHom_apply] :
      restrictDistribMulActionHom (cyclotomicFixingSubgroup rs (n + 1))
        (kummerCoeffToTateTwistOne rs n) =
      restrictSubgroupDistribMulActionHom (cyclotomicFixingSubgroup_succ_le rs n)
        (restrictDistribMulActionHom (cyclotomicFixingSubgroup rs n)
          (kummerCoeffToTateTwistOne rs n))) _
    (continuous_restrictSubgroupDistribMulActionHom _ _ continuous_of_discreteTopology),
    explicitCor1Le_explicitCoeff1]
  exact congrArg _ (explicitCor1Le_intermediate_norm (cyclotomicLayer_le_succ rs n)
    (isOpen_cyclotomicFixingSubgroup_subgroupOf rs n) n u)

/-- **Exact inverse-system compatibility of Soulé classes**: reducing the level-`(n + 1)` Soulé
class of `u ∈ K(ζ_{p^{n+1}})ˣ` mod `p ^ n` yields the level-`n` class of the norm. -/
theorem reduce_souleClassLevel_succ [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) (u : (cyclotomicLayer rs (n + 1))ˣ) :
    explicitCoeff1 (AbsoluteGaloisGroup K) (TateTwist (absCyclotomicChar K p) i (n + 1))
        (ZModTwist.reduce (tateTwistChar (absCyclotomicChar K p) i) (Nat.le_succ n))
        continuous_of_discreteTopology (souleClassLevel rs i (n + 1) u) =
      souleClassLevel rs i n (cyclotomicLayerNormUnits rs n u) := by
  let χ := absCyclotomicChar K p
  let U := cyclotomicFixingSubgroup rs n; let V := cyclotomicFixingSubgroup rs (n + 1)
  let μ := tateTwistPairingOneSub χ i n
  unfold souleClassLevel kummerTwistClass
  rw [← explicitCor1_explicitCoeff1 V (isOpen_cyclotomicFixingSubgroup rs (n + 1)),
    explicitCoeff1_explicitCup10 (G := V) (M' := TateTwist χ 1 n) (N' := TateTwist χ (i - 1) n)
      (P' := TateTwist χ i n) (μ' := μ) (hμ' := continuous_tateTwistPairingOneSub χ i n)
      (hequiv' := fun g => tateTwistPairingOneSub_smul χ i n g)
      (fM := restrictDistribMulActionHom V (ZModTwist.reduce (tateTwistChar χ 1) (Nat.le_succ n)))
      (hcM := continuous_of_discreteTopology)
      (fN := restrictDistribMulActionHom V
        (ZModTwist.reduce (tateTwistChar χ (i - 1)) (Nat.le_succ n)))
      (hpair := fun x y => by
        simp only [restrictDistribMulActionHom_apply]
        exact reduce_tateTwistPairingOneSub χ i (Nat.le_succ n) x y),
    reduce_kummerTateClass_succ rs n u, explicitCoeff0_reduce_tateTwistGen_succ rs (i - 1) n]
  have htr := DFunLike.congr_fun (explicitCor1_trans (G := AbsoluteGaloisGroup K)
    (M := TateTwist χ i n) (U := U) (V := V) (hVU := cyclotomicFixingSubgroup_succ_le rs n)
    (isOpen_cyclotomicFixingSubgroup rs n) (isOpen_cyclotomicFixingSubgroup rs (n + 1)))
    (explicitCup10 V (TateTwist χ 1 n) (TateTwist χ (i - 1) n) (TateTwist χ i n) μ
      (continuous_tateTwistPairingOneSub χ i n) (fun g => tateTwistPairingOneSub_smul χ i n g)
      (kummerTateClassMod rs (n + 1) n u) (explicitMap0 U (TateTwist χ (i - 1) n)
        (Subgroup.inclusion (cyclotomicFixingSubgroup_succ_le rs n)) (AddMonoidHom.id _)
        (smul_subgroupInclusion_eq (cyclotomicFixingSubgroup_succ_le rs n))
        (tateTwistGen rs (i - 1) n)))
  rw [AddMonoidHom.comp_apply] at htr
  exact htr.trans (congrArg _ ((explicitCor1Le_explicitCup10_explicitRes0Le
    (G := AbsoluteGaloisGroup K) (M := TateTwist χ 1 n) (N := TateTwist χ (i - 1) n)
    (P := TateTwist χ i n) U V (cyclotomicFixingSubgroup_succ_le rs n)
    (isOpen_cyclotomicFixingSubgroup_subgroupOf rs n) μ (continuous_tateTwistPairingOneSub χ i n)
    (tateTwistPairingOneSub_smul χ i n) (kummerTateClassMod rs (n + 1) n u)
    (tateTwistGen rs (i - 1) n)).trans (congrArg (fun x => explicitCup10 U (TateTwist χ 1 n)
      (TateTwist χ (i - 1) n) (TateTwist χ i n) μ (continuous_tateTwistPairingOneSub χ i n)
      (fun g => tateTwistPairingOneSub_smul χ i n g) x (tateTwistGen rs (i - 1) n))
      (explicitCor1Le_kummerTateClassMod_succ rs n u))))

private noncomputable def cor1Cup10Coeff1Hom {G A M N P : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G))
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction U A]
    [ContinuousSMul U A] [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] [AddCommGroup N] [TopologicalSpace N]
    [DistribMulAction G N] [AddCommGroup P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [DistribMulAction G P] [ContinuousSMul G P]
    (f : A →+[U] M) (hf : Continuous f) (μ : M →+ N →+ P)
    (hμ : Continuous (fun q : M × N => μ q.1 q.2))
    (hequiv : ∀ (g : U) (m : M) (n : N), μ (g • m) (g • n) = g • μ m n) (y : H0 U N) :
    H1 U A →+ H1 G P :=
  (explicitCor1 G P U hU).comp
    ((AddMonoidHom.flip (explicitCup10 U M N P μ hμ hequiv) y).comp (explicitCoeff1 U A f hf))

/-- The level-`n` Soulé class turns unit multiplication into cohomology addition. -/
theorem souleClassLevel_mul [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) (u v : (cyclotomicLayer rs n)ˣ) :
    souleClassLevel rs i n (u * v) = souleClassLevel rs i n u + souleClassLevel rs i n v := by
  unfold souleClassLevel kummerTwistClass kummerTateClass kummerTateClassMod
  rw [embKummerClass_mul]
  exact map_add (cor1Cup10Coeff1Hom (cyclotomicFixingSubgroup rs n)
    (isOpen_cyclotomicFixingSubgroup rs n) _ _ _ _ _ _) _ _

/-- The level-`n` Soulé class of `1` vanishes. -/
@[simp] theorem souleClassLevel_one [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (n : ℕ) : souleClassLevel rs i n 1 = 0 := by
  unfold souleClassLevel kummerTwistClass kummerTateClass kummerTateClassMod
  rw [embKummerClass_one]
  exact map_zero (cor1Cup10Coeff1Hom (cyclotomicFixingSubgroup rs n)
    (isOpen_cyclotomicFixingSubgroup rs n) _ _ _ _ _ _)

private theorem h1_zero_eq [Fact p.Prime] {i : ℤ}
    (x y : H1 (AbsoluteGaloisGroup K) (TateTwist (absCyclotomicChar K p) i 0)) : x = y := by
  induction x using QuotientAddGroup.induction_on with | H cx =>
  induction y using QuotientAddGroup.induction_on with | H cy =>
  congr 1; apply Subtype.ext; funext g; exact Subsingleton.elim _ _

/-- **Soulé's inverse-limit element** in `H¹_cont(G_K, ℤ_p(i))` for a norm-compatible system `ε`. -/
noncomputable def souleElement [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (ε : NormCompatibleUnitTower rs) :
    ContinuousH1ZpTwist (AbsoluteGaloisGroup K) (absCyclotomicChar K p) i :=
  ContinuousH1ZpTwist.ofStepCompat
    (fun n => if hn : 1 ≤ n then souleClassLevel rs i n (ε.unit n hn) else 0) fun n => by
    cases n with
    | zero => exact h1_zero_eq _ _
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hm2 : 1 ≤ m + 1 + 1 := Nat.succ_le_succ (Nat.zero_le (m + 1))
      simp only [hm1, hm2, ↓reduceDIte]
      rw [reduce_souleClassLevel_succ rs i (m + 1) (ε.unit (m + 2) hm2),
        ε.norm_compat (m + 1) hm1]

/-- Level-`n` projection of `souleElement` (`n ≥ 1`) equals `souleClassLevel`. -/
@[simp] theorem souleElement_level [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (ε : NormCompatibleUnitTower rs)
    (n : ℕ) (hn : 1 ≤ n) :
    (souleElement rs i ε).level n = souleClassLevel rs i n (ε.unit n hn) := by
  simp [souleElement, hn]

/-- `souleElement` sends products of norm-compatible unit systems to sums. -/
theorem souleElement_mul [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) (ε₁ ε₂ : NormCompatibleUnitTower rs) :
    souleElement rs i (ε₁ * ε₂) = souleElement rs i ε₁ + souleElement rs i ε₂ := by
  apply ContinuousH1ZpTwist.ext; intro n
  cases n with
  | zero => exact h1_zero_eq _ _
  | succ m =>
    rw [ContinuousH1ZpTwist.level_add, souleElement_level rs i (ε₁ * ε₂) (m + 1) (Nat.succ_pos m),
      souleElement_level rs i ε₁ (m + 1) (Nat.succ_pos m),
      souleElement_level rs i ε₂ (m + 1) (Nat.succ_pos m),
      NormCompatibleUnitTower.unit_mul, souleClassLevel_mul]

/-- `souleElement` sends the trivial norm-compatible unit system `1` to `0`. -/
@[simp] theorem souleElement_one [Fact p.Prime] [NeZero (p : K)]
    (rs : CyclotomicRootTower K p) (i : ℤ) : souleElement rs i 1 = 0 := by
  apply ContinuousH1ZpTwist.ext; intro n
  cases n with
  | zero => exact h1_zero_eq _ _
  | succ m =>
    rw [ContinuousH1ZpTwist.level_zero, souleElement_level rs i 1 (m + 1) (Nat.succ_pos m),
      NormCompatibleUnitTower.unit_one, souleClassLevel_one]

/-- Non-vacuity witness over `ℚ` at `p = 5`, twist `i = 3`: compatible root system exists,
`H⁰(G_ℚ, (ℤ/5ℤ)(3)) = 0`, and `H¹_cont(G_ℚ, ℤ_5(3))` is `ℤ_5`-torsion-free. -/
theorem witness_souleNormClasses_rat_p5 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    Nonempty (CyclotomicRootTower ℚ 5) ∧
      Subsingleton (H0 (AbsoluteGaloisGroup ℚ) (TateTwist (absCyclotomicChar ℚ 5) 3 1)) ∧
      NoZeroSMulDivisors ℤ_[5]
        (ContinuousH1ZpTwist (AbsoluteGaloisGroup ℚ) (absCyclotomicChar ℚ 5) 3) := by
  have hne5 : (-1 : ZMod 5) ≠ 1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hH0 : Subsingleton (H0 (AbsoluteGaloisGroup ℚ) (TateTwist (absCyclotomicChar ℚ 5) 3 1)) := by
    apply subsingleton_H0_tateTwist_one_of_exists_ne_one
    obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat 5 (-1 : ℤ_[5]ˣ)
    refine ⟨absoluteGaloisGroupRestrictEquiv ℚ σ, ?_⟩
    rw [tateTwistChar_apply, absCyclotomicChar_apply, ContinuousMulEquiv.symm_apply_apply, hσ,
      show ((-1 : ℤ_[5]ˣ) ^ (3 : ℤ) : ℤ_[5]ˣ) = -1 from by
        change (-1 : ℤ_[5]ˣ) ^ (3 : ℕ) = -1; simp [pow_succ],
      Units.val_neg, Units.val_one, map_neg, map_one]
    exact fun h => hne5 (by
      simpa [map_neg, map_one] using congrArg (ZMod.ringEquivCongr (pow_one 5)) h)
  exact ⟨CyclotomicRootTower.exists ℚ 5, hH0,
    noZeroSMulDivisors_continuousH1ZpTwist_of_subsingleton_H0 (absCyclotomicChar ℚ 5) 3⟩

end SouleElement

end NumberField.CyclotomicSoule

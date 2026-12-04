module

public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import TauCeti.Algebra.AddCircle
public import TauCeti.NumberTheory.Padics.Division
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
public import TauCeti.Topology.Circle.AddCircle

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.NumberTheory.Padics.ContinuousHom

/-!
# Pontryagin Dual of the $p$-Adic Integers and Haar Scaling on Finite-Index Levels

For every prime $p$, the compact Hausdorff abelian additive group `Multiplicative ℤ_[p]` has
Pontryagin dual continuously isomorphic to the discrete Prüfer $p$-group
`Multiplicative (Rat.PruferGroup p)` (equivalently, the $p$-primary torsion subgroup of
$\mathbb{Q}/\mathbb{Z}$). Explicitly, every $\gamma \in \mathrm{Rat.PruferGroup}\,p$ pairs with
$x \in \mathbb{Z}_p$ via the continuous $p$-adic scaling action
$(x, \gamma) \mapsto (x \bmod p^k)\cdot \gamma$ (independent of $k$ with $p^k \gamma = 0$), followed
by the canonical embedding $\mathrm{Rat.PruferGroup}\,p \hookrightarrow \mathbb{Q}/\mathbb{Z}
\hookrightarrow \mathbb{T}$.

We also establish the general finite-index open-subgroup Haar probability decomposition on compact
groups, the exact pushforward and quasi-measure-preserving scaling laws for multiplication by $p$
and units on `Multiplicative ℤ_[p]`, and explicit preimage fibers for the Prüfer $p$-scaling action.

## Main declarations

- `Rat.addCircleRatToReal`, `Rat.ratAddCircleToCircle`, `Rat.pruferToAddCircle`:
  injective homomorphisms `AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ)`,
  `Multiplicative (AddCircle (1 : ℚ)) →* Circle`, and `Rat.PruferGroup p →+ AddCircle (1 : ℚ)`.
- `PadicInt.pruferSMul`, `PadicInt.pruferMulHom`, `PadicInt.bijective_pruferSMul_of_isUnit`,
  `PadicInt.mem_preimage_pruferSMul_pow_mul_unit_iff`:
  well-defined continuous $\mathbb{Z}_p$-module action on `Rat.PruferGroup p`, unit bijectivity,
  and explicit $p^k$-element fibers under scaling by $p^k u$.
- `PontryaginDual.padicIntChar`, `PontryaginDual.surjective_padicIntChar`,
  `PontryaginDual.padicIntEquivPrufer`:
  explicit character realization and topological group isomorphism
  `Multiplicative (Rat.PruferGroup p) ≃ₜ* PontryaginDual (Multiplicative ℤ_[p])`.
- `OpenSubgroup.haarProb_coe`, `PadicInt.mulPContinuousMulHom`, `PadicInt.haarProb_map_mulP`,
  `PadicInt.quasiMeasurePreserving_mulP`, `PadicInt.measurePreserving_mulUnit`,
  `PadicInt.integral_comp_mulP`, `PadicInt.compMulPLp`:
  open-subgroup Haar index formula, $p$-dilation pushforward, unit-scaling invariance, Haar
  scaling integrals, and the bounded $L^2$ composition operator on `Multiplicative ℤ_[p]`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Real

/-! ### 1. Embedding `Rat.PruferGroup p` and `AddCircle (1 : ℚ)` into `Circle` -/

section RatAddCircle

namespace Rat

/-- Canonical embedding of `AddCircle (1 : ℚ)` into `AddCircle (1 : ℝ)` via `(↑· : ℚ → ℝ)`. -/
noncomputable def addCircleRatToReal : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (Rat.castHom ℝ).toAddMonoidHom)
    (fun q hq ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff]
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩)

theorem addCircleRatToReal_def :
    addCircleRatToReal =
      QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
        ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
          (Rat.castHom ℝ).toAddMonoidHom)
        (fun q hq ↦ by
          rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq_zero_iff]
          obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
          exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩) := rfl

@[simp, grind =]
theorem addCircleRatToReal_coe (q : ℚ) :
    addCircleRatToReal (q : AddCircle (1 : ℚ)) = ((q : ℝ) : AddCircle (1 : ℝ)) := rfl

theorem addCircleRatToReal_injective : Function.Injective addCircleRatToReal := by
  refine (injective_iff_map_eq_zero addCircleRatToReal).mpr fun u hu ↦ ?_
  induction u using QuotientAddGroup.induction_on with
  | _ q =>
    rw [AddCircle.coe_eq_zero_iff_mem_one, Submodule.mem_one]
    change addCircleRatToReal (q : AddCircle (1 : ℚ)) = 0 at hu
    rw [addCircleRatToReal_coe, QuotientAddGroup.eq_zero_iff] at hu
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
    exact ⟨k, Rat.cast_injective (by simpa [zsmul_one] using hk)⟩

/-- Canonical injective circle homomorphism `e(r) = exp(2πi r)` on
`Multiplicative (AddCircle (1 : ℚ))`. -/
noncomputable def ratAddCircleToCircle : Multiplicative (AddCircle (1 : ℚ)) →* Circle where
  toFun u := AddCircle.toCircle (addCircleRatToReal u.toAdd)
  map_one' := by simp
  map_mul' u v := by simp [AddCircle.toCircle_add]

theorem ratAddCircleToCircle_def (u : Multiplicative (AddCircle (1 : ℚ))) :
    ratAddCircleToCircle u = AddCircle.toCircle (addCircleRatToReal u.toAdd) := rfl

@[simp, grind =]
theorem ratAddCircleToCircle_ofAdd_coe (q : ℚ) :
    ratAddCircleToCircle (Multiplicative.ofAdd (q : AddCircle (1 : ℚ))) =
      Circle.exp (2 * Real.pi * (q : ℝ)) := by
  rw [ratAddCircleToCircle_def, toAdd_ofAdd, addCircleRatToReal_coe, AddCircle.toCircle_apply_mk,
    div_one]

theorem ratAddCircleToCircle_injective : Function.Injective ratAddCircleToCircle := by
  refine (injective_iff_map_eq_one ratAddCircleToCircle).mpr fun u hu ↦ ?_
  change AddCircle.toCircle (addCircleRatToReal u.toAdd) = 1 at hu
  have hzero : addCircleRatToReal u.toAdd =
      addCircleRatToReal (1 : Multiplicative (AddCircle (1 : ℚ))).toAdd := by
    rw [toAdd_one, map_zero]
    exact AddCircle.injective_toCircle one_ne_zero (hu.trans AddCircle.toCircle_zero.symm)
  exact Multiplicative.toAdd.injective (addCircleRatToReal_injective hzero)

/-- Canonical embedding of `Rat.PruferGroup p` into `AddCircle (1 : ℚ)`. -/
def pruferToAddCircle (p : ℕ) : PruferGroup p →+ AddCircle (1 : ℚ) :=
  QuotientAddGroup.lift (intSubgroupInInvPrimes {p})
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp
      (addSubgroupInvPrime p).subtype)
    (fun _ hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr (mem_intSubgroupInInvPrimes.mp hx))

theorem pruferToAddCircle_def (p : ℕ) :
    pruferToAddCircle p =
      QuotientAddGroup.lift (intSubgroupInInvPrimes {p})
        ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp
          (addSubgroupInvPrime p).subtype)
        (fun _ hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr (mem_intSubgroupInInvPrimes.mp hx)) :=
  rfl

@[simp, grind =]
theorem pruferToAddCircle_pruferQuotientMk (p : ℕ) (x : addSubgroupInvPrime p) :
    pruferToAddCircle p (pruferQuotientMk p x) = ((x : ℚ) : AddCircle (1 : ℚ)) := rfl

theorem pruferToAddCircle_injective (p : ℕ) : Function.Injective (pruferToAddCircle p) := by
  refine (injective_iff_map_eq_zero (pruferToAddCircle p)).mpr fun z hz ↦ ?_
  obtain ⟨x, rfl⟩ := pruferQuotientMk_surjective p z
  rw [pruferToAddCircle_pruferQuotientMk, QuotientAddGroup.eq_zero_iff] at hz
  rw [pruferQuotientMk_eq_zero_iff, mem_intSubgroupInInvPrimes]
  exact hz

/-- Canonical element `[a / p ^ k] ∈ Rat.PruferGroup p` for `a : ℤ`, `k : ℕ`. -/
def pruferDivPow (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) : PruferGroup p :=
  pruferQuotientMk p ⟨(a : ℚ) / (p : ℚ) ^ k,
    (mem_addSubgroupInvPrime_iff_exists_div_pow Fact.out).mpr ⟨a, k, rfl⟩⟩

theorem pruferDivPow_def (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) :
    pruferDivPow p a k = pruferQuotientMk p ⟨(a : ℚ) / (p : ℚ) ^ k,
      (mem_addSubgroupInvPrime_iff_exists_div_pow Fact.out).mpr ⟨a, k, rfl⟩⟩ := rfl

@[simp, grind =]
theorem pruferToAddCircle_pruferDivPow (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) :
    pruferToAddCircle p (pruferDivPow p a k) =
      (((a : ℚ) / (p : ℚ) ^ k : ℚ) : AddCircle (1 : ℚ)) :=
  rfl

@[simp]
theorem pruferDivPow_zero_left (p : ℕ) [Fact p.Prime] (k : ℕ) : pruferDivPow p 0 k = 0 := by
  apply pruferToAddCircle_injective p
  simp

theorem pruferDivPow_add (p : ℕ) [Fact p.Prime] (a b : ℤ) (k : ℕ) :
    pruferDivPow p (a + b) k = pruferDivPow p a k + pruferDivPow p b k := by
  apply pruferToAddCircle_injective p
  simp [add_div]

theorem pruferDivPow_zsmul (p : ℕ) [Fact p.Prime] (c a : ℤ) (k : ℕ) :
    c • pruferDivPow p a k = pruferDivPow p (c * a) k := by
  apply pruferToAddCircle_injective p
  rw [map_zsmul, pruferToAddCircle_pruferDivPow, pruferToAddCircle_pruferDivPow,
    ← AddCircle.coe_zsmul, zsmul_eq_mul, ← mul_div_assoc]
  push_cast
  rfl

theorem pow_smul_pruferDivPow (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) :
    (p ^ k) • pruferDivPow p a k = 0 := by
  apply pruferToAddCircle_injective p
  have hpk0 : (p : ℚ) ^ k ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  simp only [map_nsmul, pruferToAddCircle_pruferDivPow, map_zero]
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel₀ _ hpk0,
    AddCircle.coe_eq_zero_iff]
  exact ⟨a, by simp⟩

theorem pruferDivPow_eq_iff_modeq (p : ℕ) [Fact p.Prime] {a b : ℤ} {k : ℕ} :
    pruferDivPow p a k = pruferDivPow p b k ↔ (a : ZMod (p ^ k)) = (b : ZMod (p ^ k)) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  rw [← (pruferToAddCircle_injective p).eq_iff, pruferToAddCircle_pruferDivPow,
    pruferToAddCircle_pruferDivPow, ← Nat.cast_pow,
    ← ZMod.toRatAddCircle_intCast (p ^ k) a, ← ZMod.toRatAddCircle_intCast (p ^ k) b,
    (ZMod.toRatAddCircle_injective (p ^ k)).eq_iff]

theorem exists_unique_fin_eq_pruferDivPow_of_pow_smul_eq_zero {p : ℕ} [Fact p.Prime]
    {γ : PruferGroup p} {k : ℕ} (hγ : (p ^ k) • γ = 0) :
    ∃! i : Fin (p ^ k), γ = pruferDivPow p (i : ℤ) k := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  have hadd : (p ^ k) • pruferToAddCircle p γ = 0 := by rw [← map_nsmul, hγ, map_zero]
  obtain ⟨a, ha⟩ := ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero (p ^ k) hadd
  have hγ_eq : γ = pruferDivPow p (a.val : ℤ) k := by
    apply pruferToAddCircle_injective p
    rw [← ha, pruferToAddCircle_pruferDivPow, ZMod.toRatAddCircle_apply, Int.cast_natCast,
      Nat.cast_pow]
  refine ⟨⟨a.val, ZMod.val_lt a⟩, hγ_eq, fun j hj ↦ ?_⟩
  have hmod : ((j.1 : ℤ) : ZMod (p ^ k)) = ((a.val : ℤ) : ZMod (p ^ k)) :=
    (pruferDivPow_eq_iff_modeq p).mp (hj.symm.trans hγ_eq)
  have hja : (j.1 : ZMod (p ^ k)) = (a.val : ZMod (p ^ k)) := by simpa using hmod
  have hval := congrArg ZMod.val hja
  rw [ZMod.val_natCast_of_lt j.2, ZMod.val_natCast_of_lt (ZMod.val_lt a)] at hval
  exact Fin.ext hval

theorem pruferDivPow_neg (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) :
    pruferDivPow p (-a) k = -pruferDivPow p a k := by
  apply pruferToAddCircle_injective p
  simp [neg_div]

theorem pruferDivPow_sub (p : ℕ) [Fact p.Prime] (a b : ℤ) (k : ℕ) :
    pruferDivPow p (a - b) k = pruferDivPow p a k - pruferDivPow p b k := by
  rw [sub_eq_add_neg, pruferDivPow_add, pruferDivPow_neg, sub_eq_add_neg]

theorem pruferDivPow_nsmul (p : ℕ) [Fact p.Prime] (c : ℕ) (a : ℤ) (k : ℕ) :
    c • pruferDivPow p a k = pruferDivPow p ((c : ℤ) * a) k := by
  rw [← natCast_zsmul, pruferDivPow_zsmul]

theorem pow_smul_pruferDivPow_add (p : ℕ) [Fact p.Prime] (γ : PruferGroup p) (a : ℤ) (k : ℕ) :
    (p ^ k) • (γ + pruferDivPow p a k) = (p ^ k) • γ := by
  rw [smul_add, pow_smul_pruferDivPow, add_zero]

end Rat

end RatAddCircle

/-! ### 2. Continuous `ℤ_[p]`-Action on `Rat.PruferGroup p` -/

namespace PadicInt

section PruferAction

/-- Multiplication action of `x : ℤ_[p]` on `γ : Rat.PruferGroup p`, defined by
`(PadicInt.toZModPow k x).val • γ` for any `k` satisfying `(p ^ k) • γ = 0`. -/
noncomputable def pruferSMul (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (γ : Rat.PruferGroup p) :
    Rat.PruferGroup p :=
  let k := (Rat.PruferGroup.exists_pow_smul_eq_zero Fact.out γ).choose
  (toZModPow k x).val • γ

section

variable {p : ℕ} [Fact p.Prime]

private theorem pow_smul_pruferSMul_aux (x : ℤ_[p]) {γ : Rat.PruferGroup p}
    {k m : ℕ} (hk : (p ^ k) • γ = 0) (hm : (p ^ m) • γ = 0) :
    (toZModPow k x).val • γ = (toZModPow m x).val • γ := by
  suffices hle : ∀ ⦃a b : ℕ⦄, a ≤ b → (p ^ a) • γ = 0 →
      (toZModPow a x).val • γ = (toZModPow b x).val • γ from by
    rcases le_total k m with hkm | hmk
    · exact hle hkm hk
    · exact (hle hmk hm).symm
  intro a b hab ha
  have ha_mod : (toZModPow a x).val = (toZModPow b x).val % (p ^ a) := by
    rw [val_toZModPow_eq_appr, val_toZModPow_eq_appr, appr_mod_pow x hab]
  have hdiv : p ^ a * ((toZModPow b x).val / p ^ a) + (toZModPow a x).val =
      (toZModPow b x).val := by
    rw [ha_mod, Nat.div_add_mod]
  conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, ha, smul_zero, zero_add]

theorem pruferSMul_eq_of_pow_smul_eq_zero (x : ℤ_[p])
    {γ : Rat.PruferGroup p} {k : ℕ} (hk : (p ^ k) • γ = 0) :
    pruferSMul p x γ = (toZModPow k x).val • γ := by
  rw [pruferSMul]
  exact pow_smul_pruferSMul_aux x
    (Rat.PruferGroup.exists_pow_smul_eq_zero Fact.out γ).choose_spec hk

end

variable (p : ℕ) [Fact p.Prime]

@[simp]
theorem pruferSMul_zero_left (γ : Rat.PruferGroup p) : pruferSMul p 0 γ = 0 := by
  obtain ⟨k, hk⟩ := Rat.PruferGroup.exists_pow_smul_eq_zero Fact.out γ
  rw [pruferSMul_eq_of_pow_smul_eq_zero 0 hk, map_zero, ZMod.val_zero, zero_nsmul]

@[simp]
theorem pruferSMul_one_left (γ : Rat.PruferGroup p) : pruferSMul p 1 γ = γ := by
  obtain ⟨k, hk⟩ := Rat.PruferGroup.exists_pow_smul_eq_zero Fact.out γ
  rcases eq_zero_or_pos k with rfl | hkpos
  · have hγ0 : γ = 0 := by simpa using hk
    subst hγ0
    rw [pruferSMul_eq_of_pow_smul_eq_zero 1 hk, smul_zero]
  · have : NeZero (p ^ k) := ⟨(pow_pos (Fact.out : p.Prime).pos k).ne'⟩
    have hgt : 1 < p ^ k := one_lt_pow₀ (Fact.out : p.Prime).one_lt hkpos.ne'
    have hval1 : (1 : ZMod (p ^ k)).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt hgt]
    rw [pruferSMul_eq_of_pow_smul_eq_zero 1 hk, map_one, hval1, one_nsmul]

@[simp]
theorem pruferSMul_zero_right (x : ℤ_[p]) : pruferSMul p x 0 = 0 := by
  rw [pruferSMul_eq_of_pow_smul_eq_zero x (k := 0) (by simp), nsmul_zero]

theorem pruferSMul_natCast (n : ℕ) (γ : Rat.PruferGroup p) :
    pruferSMul p n γ = n • γ := by
  obtain ⟨k, hk⟩ := Rat.PruferGroup.exists_pow_smul_eq_zero Fact.out γ
  rw [pruferSMul_eq_of_pow_smul_eq_zero (n : ℤ_[p]) hk, map_natCast]
  have hmod : (n : ZMod (p ^ k)).val = n % p ^ k := ZMod.val_natCast (n := p ^ k) n
  have hdiv : p ^ k * (n / p ^ k) + n % p ^ k = n := Nat.div_add_mod n (p ^ k)
  rw [hmod]
  conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, hk, smul_zero, zero_add]

theorem pruferSMul_add_left (x y : ℤ_[p]) (γ : Rat.PruferGroup p) :
    pruferSMul p (x + y) γ = pruferSMul p x γ + pruferSMul p y γ := by
  obtain ⟨k, hk⟩ := Rat.PruferGroup.exists_pow_smul_eq_zero Fact.out γ
  rw [pruferSMul_eq_of_pow_smul_eq_zero (x + y) hk, pruferSMul_eq_of_pow_smul_eq_zero x hk,
    pruferSMul_eq_of_pow_smul_eq_zero y hk]
  let a := (toZModPow k x).val
  let b := (toZModPow k y).val
  have hcast : toZModPow k (x + y) = ((a + b : ℕ) : ZMod (p ^ k)) := by
    rw [map_add, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast]
  have hdiv : p ^ k * ((a + b) / p ^ k) + (a + b) % p ^ k = a + b := Nat.div_add_mod (a + b) (p ^ k)
  calc
    ((a + b) % p ^ k) • γ = (p ^ k * ((a + b) / p ^ k)) • γ + ((a + b) % p ^ k) • γ := by
      rw [mul_nsmul, hk, smul_zero, zero_add]
    _ = (a + b) • γ := by rw [← add_nsmul, hdiv]
    _ = a • γ + b • γ := add_nsmul γ a b

theorem pruferSMul_add_right (x : ℤ_[p]) (γ₁ γ₂ : Rat.PruferGroup p) :
    pruferSMul p x (γ₁ + γ₂) = pruferSMul p x γ₁ + pruferSMul p x γ₂ := by
  obtain ⟨k₁, hk₁⟩ := Rat.PruferGroup.exists_pow_smul_eq_zero Fact.out γ₁
  obtain ⟨k₂, hk₂⟩ := Rat.PruferGroup.exists_pow_smul_eq_zero Fact.out γ₂
  let k := max k₁ k₂
  have hm₁ : (p ^ k) • γ₁ = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left k₁ k₂)
    rw [show k = k₁ + d by omega, pow_add, mul_nsmul, hk₁, smul_zero]
  have hm₂ : (p ^ k) • γ₂ = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right k₁ k₂)
    rw [show k = k₂ + d by omega, pow_add, mul_nsmul, hk₂, smul_zero]
  have hm : (p ^ k) • (γ₁ + γ₂) = 0 := by rw [smul_add, hm₁, hm₂, add_zero]
  rw [pruferSMul_eq_of_pow_smul_eq_zero x hm, pruferSMul_eq_of_pow_smul_eq_zero x hm₁,
    pruferSMul_eq_of_pow_smul_eq_zero x hm₂, smul_add]

theorem pruferSMul_mul (x y : ℤ_[p]) (γ : Rat.PruferGroup p) :
    pruferSMul p (x * y) γ = pruferSMul p x (pruferSMul p y γ) := by
  obtain ⟨k, hk⟩ := Rat.PruferGroup.exists_pow_smul_eq_zero Fact.out γ
  have hky : (p ^ k) • (pruferSMul p y γ) = 0 := by
    rw [pruferSMul_eq_of_pow_smul_eq_zero y hk, smul_comm, hk, smul_zero]
  rw [pruferSMul_eq_of_pow_smul_eq_zero (x * y) hk, pruferSMul_eq_of_pow_smul_eq_zero x hky,
    pruferSMul_eq_of_pow_smul_eq_zero y hk]
  let a := (toZModPow k x).val
  let b := (toZModPow k y).val
  have hcast : toZModPow k (x * y) = ((a * b : ℕ) : ZMod (p ^ k)) := by
    rw [map_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast]
  have hdiv : p ^ k * ((a * b) / p ^ k) + (a * b) % p ^ k = a * b := Nat.div_add_mod (a * b) (p ^ k)
  calc
    ((a * b) % p ^ k) • γ = (p ^ k * ((a * b) / p ^ k)) • γ + ((a * b) % p ^ k) • γ := by
      rw [mul_nsmul, hk, smul_zero, zero_add]
    _ = (a * b) • γ := by rw [← add_nsmul, hdiv]
    _ = a • (b • γ) := mul_nsmul' γ a b

/-- Bundled additive endomorphism `γ ↦ pruferSMul p x γ` on `Rat.PruferGroup p`. -/
noncomputable def pruferMulHom (x : ℤ_[p]) : Rat.PruferGroup p →+ Rat.PruferGroup p where
  toFun := pruferSMul p x
  map_zero' := pruferSMul_zero_right p x
  map_add' := pruferSMul_add_right p x

theorem pruferMulHom_def (x : ℤ_[p]) :
    (pruferMulHom p x : Rat.PruferGroup p → Rat.PruferGroup p) = pruferSMul p x := rfl

@[simp, grind =]
theorem pruferMulHom_apply (x : ℤ_[p]) (γ : Rat.PruferGroup p) :
    pruferMulHom p x γ = pruferSMul p x γ := rfl

theorem pruferMulHom_mul (x y : ℤ_[p]) :
    pruferMulHom p (x * y) = (pruferMulHom p x).comp (pruferMulHom p y) := by
  ext γ
  exact pruferSMul_mul p x y γ

theorem continuous_pruferSMul_left [TopologicalSpace (Rat.PruferGroup p)]
    (γ : Rat.PruferGroup p) :
    Continuous fun x : ℤ_[p] ↦ pruferSMul p x γ := by
  obtain ⟨k, hk⟩ := Rat.PruferGroup.exists_pow_smul_eq_zero Fact.out γ
  have heq : (fun x : ℤ_[p] ↦ pruferSMul p x γ) =
      (fun z : ZMod (p ^ k) ↦ z.val • γ) ∘ toZModPow k := by
    funext x
    exact pruferSMul_eq_of_pow_smul_eq_zero x hk
  rw [heq]
  exact continuous_of_discreteTopology.comp (continuous_toZModPow k)

@[simp]
theorem pruferSMul_neg_left (x : ℤ_[p]) (γ : Rat.PruferGroup p) :
    pruferSMul p (-x) γ = -pruferSMul p x γ := by
  apply eq_neg_of_add_eq_zero_left
  rw [← pruferSMul_add_left, neg_add_cancel, pruferSMul_zero_left]

theorem pruferSMul_intCast (a : ℤ) (γ : Rat.PruferGroup p) :
    pruferSMul p (a : ℤ_[p]) γ = a • γ := by
  obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, a = (n : ℤ) ∨ a = -(n : ℤ) := ⟨a.natAbs, Int.natAbs_eq a⟩
  · rw [Int.cast_natCast, pruferSMul_natCast, natCast_zsmul]
  · rw [Int.cast_neg, Int.cast_natCast, pruferSMul_neg_left, pruferSMul_natCast, neg_zsmul,
      natCast_zsmul]

theorem pruferSMul_pruferDivPow (x : ℤ_[p]) (a : ℤ) (k : ℕ) :
    pruferSMul p x (Rat.pruferDivPow p a k) =
      Rat.pruferDivPow p ((toZModPow k x).val * a) k := by
  rw [pruferSMul_eq_of_pow_smul_eq_zero x (Rat.pow_smul_pruferDivPow p a k),
    ← natCast_zsmul, Rat.pruferDivPow_zsmul]

theorem pruferSMul_p_pow (k : ℕ) (γ : Rat.PruferGroup p) :
    pruferSMul p ((p : ℤ_[p]) ^ k) γ = (p ^ k) • γ := by
  have hcast : ((p : ℤ_[p]) ^ k) = ((p ^ k : ℕ) : ℤ_[p]) := by push_cast; rfl
  rw [hcast, pruferSMul_natCast]

theorem bijective_pruferSMul_of_isUnit {u : ℤ_[p]} (hu : IsUnit u) :
    Function.Bijective (pruferSMul p u) := by
  obtain ⟨u', rfl⟩ := hu
  refine Function.bijective_iff_has_inverse.mpr ⟨pruferSMul p (u'⁻¹ : ℤ_[p]ˣ), ?_, ?_⟩
  · intro γ
    rw [← pruferSMul_mul, Units.inv_mul, pruferSMul_one_left]
  · intro γ
    rw [← pruferSMul_mul, Units.mul_inv, pruferSMul_one_left]

theorem mem_preimage_pruferSMul_pow_mul_unit_iff {u : ℤ_[p]} (hu : IsUnit u) (k : ℕ)
    (η₀ η : Rat.PruferGroup p) :
    pruferSMul p ((p : ℤ_[p]) ^ k * u) η = pruferSMul p ((p : ℤ_[p]) ^ k * u) η₀ ↔
      ∃! i : Fin (p ^ k), η = η₀ + Rat.pruferDivPow p (i : ℤ) k := by
  have hmul : ∀ x : Rat.PruferGroup p,
      pruferSMul p ((p : ℤ_[p]) ^ k * u) x = (p ^ k) • pruferSMul p u x := fun x ↦ by
    rw [pruferSMul_mul, pruferSMul_p_pow]
  rw [hmul η, hmul η₀, ← sub_eq_zero, ← smul_sub, ← pruferMulHom_apply p u η,
    ← pruferMulHom_apply p u η₀, ← map_sub, ← map_nsmul]
  constructor
  · intro hkill
    have hkill' : (p ^ k) • (η - η₀) = 0 := by
      apply (bijective_pruferSMul_of_isUnit p hu).1
      change pruferMulHom p u ((p ^ k) • (η - η₀)) = pruferMulHom p u 0
      rw [map_zero]
      exact hkill
    obtain ⟨i, hi, huniq⟩ := Rat.exists_unique_fin_eq_pruferDivPow_of_pow_smul_eq_zero hkill'
    refine ⟨i, eq_add_of_sub_eq' hi, fun j hj ↦ huniq j ?_⟩
    exact sub_eq_iff_eq_add'.mpr hj
  · rintro ⟨i, rfl, -⟩
    rw [add_sub_cancel_left, Rat.pow_smul_pruferDivPow, map_zero]

theorem pruferSMul_sub_left (x y : ℤ_[p]) (γ : Rat.PruferGroup p) :
    pruferSMul p (x - y) γ = pruferSMul p x γ - pruferSMul p y γ := by
  rw [sub_eq_add_neg, pruferSMul_add_left, pruferSMul_neg_left, sub_eq_add_neg]

@[simp]
theorem pruferSMul_neg_right (x : ℤ_[p]) (γ : Rat.PruferGroup p) :
    pruferSMul p x (-γ) = -pruferSMul p x γ :=
  map_neg (pruferMulHom p x) γ

theorem pruferSMul_sub_right (x : ℤ_[p]) (γ₁ γ₂ : Rat.PruferGroup p) :
    pruferSMul p x (γ₁ - γ₂) = pruferSMul p x γ₁ - pruferSMul p x γ₂ :=
  map_sub (pruferMulHom p x) γ₁ γ₂

theorem pruferSMul_nsmul_right (x : ℤ_[p]) (n : ℕ) (γ : Rat.PruferGroup p) :
    pruferSMul p x (n • γ) = n • pruferSMul p x γ :=
  map_nsmul (pruferMulHom p x) n γ

theorem pruferSMul_zsmul_right (x : ℤ_[p]) (n : ℤ) (γ : Rat.PruferGroup p) :
    pruferSMul p x (n • γ) = n • pruferSMul p x γ :=
  map_zsmul (pruferMulHom p x) n γ

theorem pruferSMul_pow_left (x : ℤ_[p]) (k : ℕ) (γ : Rat.PruferGroup p) :
    pruferSMul p (x ^ k) γ = (pruferMulHom p x)^[k] γ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Function.iterate_succ_apply', pruferSMul_mul, pruferMulHom_apply, ih]

theorem surjective_pruferSMul_pow_mul_unit {u : ℤ_[p]} (hu : IsUnit u) (k : ℕ) :
    Function.Surjective (pruferSMul p ((p : ℤ_[p]) ^ k * u)) := by
  intro s
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k (Fact.out : p.Prime).ne_zero
  obtain ⟨η', hη'⟩ := Rat.PruferGroup.divisibleBy_nat Fact.out (p ^ k) hpk0 s
  obtain ⟨η, rfl⟩ := (bijective_pruferSMul_of_isUnit p hu).2 η'
  refine ⟨η, ?_⟩
  rw [pruferSMul_mul, pruferSMul_p_pow, hη']

/-- Chosen preimage of `s : Rat.PruferGroup p` under scaling by `(p : ℤ_[p]) ^ k * u`. -/
noncomputable def pruferSMulPowUnitSection {u : ℤ_[p]} (hu : IsUnit u) (k : ℕ)
    (s : Rat.PruferGroup p) : Rat.PruferGroup p :=
  (surjective_pruferSMul_pow_mul_unit p hu k s).choose

theorem pruferSMulPowUnitSection_spec {u : ℤ_[p]} (hu : IsUnit u) (k : ℕ)
    (s : Rat.PruferGroup p) :
    pruferSMul p ((p : ℤ_[p]) ^ k * u) (pruferSMulPowUnitSection p hu k s) = s :=
  (surjective_pruferSMul_pow_mul_unit p hu k s).choose_spec

/-- Explicit `Fin (p ^ k)`-parametrization of the fiber over `s` under scaling by
`(p : ℤ_[p]) ^ k * u` relative to a basepoint `η₀` in the fiber. -/
noncomputable def pruferSMulPowUnitFiberEquivOf {u : ℤ_[p]} (hu : IsUnit u) (k : ℕ)
    {s η₀ : Rat.PruferGroup p} (hη₀ : pruferSMul p ((p : ℤ_[p]) ^ k * u) η₀ = s) :
    Fin (p ^ k) ≃ {η : Rat.PruferGroup p // pruferSMul p ((p : ℤ_[p]) ^ k * u) η = s} where
  toFun i := ⟨η₀ + Rat.pruferDivPow p (i : ℤ) k, by
    rw [← hη₀, pruferSMul_add_right, pruferSMul_mul, pruferSMul_p_pow, pruferSMul_mul,
      pruferSMul_p_pow, ← pruferMulHom_apply p u (Rat.pruferDivPow p (i : ℤ) k), ← map_nsmul,
      Rat.pow_smul_pruferDivPow, map_zero, add_zero]⟩
  invFun η := ((mem_preimage_pruferSMul_pow_mul_unit_iff p hu k η₀ η.1).mp
    (η.2.trans hη₀.symm)).choose
  left_inv i := by
    dsimp only
    have huniq := ((mem_preimage_pruferSMul_pow_mul_unit_iff p hu k η₀
      (η₀ + Rat.pruferDivPow p (i : ℤ) k)).mp (by
        rw [pruferSMul_add_right, pruferSMul_mul, pruferSMul_p_pow, pruferSMul_mul,
          pruferSMul_p_pow, ← pruferMulHom_apply p u (Rat.pruferDivPow p (i : ℤ) k),
          ← map_nsmul, Rat.pow_smul_pruferDivPow, map_zero, add_zero])).choose_spec.2
    exact (huniq i rfl).symm
  right_inv η := by
    apply Subtype.ext
    dsimp only
    exact ((mem_preimage_pruferSMul_pow_mul_unit_iff p hu k η₀ η.1).mp
      (η.2.trans hη₀.symm)).choose_spec.1.symm

@[simp]
theorem pruferSMulPowUnitFiberEquivOf_apply {u : ℤ_[p]} (hu : IsUnit u) (k : ℕ)
    {s η₀ : Rat.PruferGroup p} (hη₀ : pruferSMul p ((p : ℤ_[p]) ^ k * u) η₀ = s)
    (i : Fin (p ^ k)) :
    (pruferSMulPowUnitFiberEquivOf p hu k hη₀ i).1 = η₀ + Rat.pruferDivPow p (i : ℤ) k :=
  rfl

/-- Canonical `Fin (p ^ k)`-parametrization of the fiber over `s` under scaling by
`(p : ℤ_[p]) ^ k * u`. -/
noncomputable def pruferSMulPowUnitFiberEquiv {u : ℤ_[p]} (hu : IsUnit u) (k : ℕ)
    (s : Rat.PruferGroup p) :
    Fin (p ^ k) ≃ {η : Rat.PruferGroup p // pruferSMul p ((p : ℤ_[p]) ^ k * u) η = s} :=
  pruferSMulPowUnitFiberEquivOf p hu k (pruferSMulPowUnitSection_spec p hu k s)

@[simp]
theorem pruferSMulPowUnitFiberEquiv_apply {u : ℤ_[p]} (hu : IsUnit u) (k : ℕ)
    (s : Rat.PruferGroup p) (i : Fin (p ^ k)) :
    (pruferSMulPowUnitFiberEquiv p hu k s i).1 =
      pruferSMulPowUnitSection p hu k s + Rat.pruferDivPow p (i : ℤ) k :=
  rfl

theorem sum_fiber_pruferSMul_pow_mul_unit_of {M : Type*} [AddCommMonoid M]
    {u : ℤ_[p]} (hu : IsUnit u) (k : ℕ) {s η₀ : Rat.PruferGroup p}
    (hη₀ : pruferSMul p ((p : ℤ_[p]) ^ k * u) η₀ = s)
    [Fintype {η : Rat.PruferGroup p // pruferSMul p ((p : ℤ_[p]) ^ k * u) η = s}]
    (f : Rat.PruferGroup p → M) :
    ∑ η : {η : Rat.PruferGroup p // pruferSMul p ((p : ℤ_[p]) ^ k * u) η = s}, f η.1 =
      ∑ i : Fin (p ^ k), f (η₀ + Rat.pruferDivPow p (i : ℤ) k) := by
  symm
  exact Fintype.sum_equiv (pruferSMulPowUnitFiberEquivOf p hu k hη₀) _ _ fun _ ↦ rfl

theorem sum_fiber_pruferSMul_pow_mul_unit {M : Type*} [AddCommMonoid M]
    {u : ℤ_[p]} (hu : IsUnit u) (k : ℕ) (s : Rat.PruferGroup p)
    [Fintype {η : Rat.PruferGroup p // pruferSMul p ((p : ℤ_[p]) ^ k * u) η = s}]
    (f : Rat.PruferGroup p → M) :
    ∑ η : {η : Rat.PruferGroup p // pruferSMul p ((p : ℤ_[p]) ^ k * u) η = s}, f η.1 =
      ∑ i : Fin (p ^ k), f (pruferSMulPowUnitSection p hu k s + Rat.pruferDivPow p (i : ℤ) k) :=
  sum_fiber_pruferSMul_pow_mul_unit_of p hu k (pruferSMulPowUnitSection_spec p hu k s) f

theorem tsum_fiber_pruferSMul_pow_mul_unit_of {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {u : ℤ_[p]} (hu : IsUnit u) (k : ℕ) {s η₀ : Rat.PruferGroup p}
    (hη₀ : pruferSMul p ((p : ℤ_[p]) ^ k * u) η₀ = s) (f : Rat.PruferGroup p → M) :
    ∑' η : {η : Rat.PruferGroup p // pruferSMul p ((p : ℤ_[p]) ^ k * u) η = s}, f η.1 =
      ∑ i : Fin (p ^ k), f (η₀ + Rat.pruferDivPow p (i : ℤ) k) := by
  rw [← (pruferSMulPowUnitFiberEquivOf p hu k hη₀).tsum_eq]
  exact tsum_fintype _

theorem tsum_fiber_pruferSMul_pow_mul_unit {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {u : ℤ_[p]} (hu : IsUnit u) (k : ℕ) (s : Rat.PruferGroup p) (f : Rat.PruferGroup p → M) :
    ∑' η : {η : Rat.PruferGroup p // pruferSMul p ((p : ℤ_[p]) ^ k * u) η = s}, f η.1 =
      ∑ i : Fin (p ^ k), f (pruferSMulPowUnitSection p hu k s + Rat.pruferDivPow p (i : ℤ) k) :=
  tsum_fiber_pruferSMul_pow_mul_unit_of p hu k (pruferSMulPowUnitSection_spec p hu k s) f

theorem tsum_pruferSMul_pow_mul_unit_eq_tsum_subtype {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]
    {u : ℤ_[p]} (hu : IsUnit u) (k : ℕ) {f : Rat.PruferGroup p → M} (hf : Summable f) :
    ∑' s : Rat.PruferGroup p,
        ∑' η : {η : Rat.PruferGroup p // pruferSMul p ((p : ℤ_[p]) ^ k * u) η = s}, f η.1 =
      ∑' η : Rat.PruferGroup p, f η := by
  let e := Equiv.sigmaFiberEquiv (pruferSMul p ((p : ℤ_[p]) ^ k * u))
  have hs : Summable (fun p_1 : (s : Rat.PruferGroup p) ×
      {η : Rat.PruferGroup p // pruferSMul p ((p : ℤ_[p]) ^ k * u) η = s} ↦ f (e p_1)) :=
    e.summable_iff.mpr hf
  refine (Summable.tsum_sigma' (fun s ↦ ?_) hs).symm.trans (e.tsum_eq f)
  have : Finite {η : Rat.PruferGroup p // pruferSMul p ((p : ℤ_[p]) ^ k * u) η = s} :=
    Finite.of_equiv (Fin (p ^ k)) (pruferSMulPowUnitFiberEquiv p hu k s)
  exact Summable.of_finite

theorem tsum_pruferSMul_pow_mul_unit_eq_tsum_sum {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]
    {u : ℤ_[p]} (hu : IsUnit u) (k : ℕ) {f : Rat.PruferGroup p → M} (hf : Summable f) :
    ∑' s : Rat.PruferGroup p,
        ∑ i : Fin (p ^ k), f (pruferSMulPowUnitSection p hu k s + Rat.pruferDivPow p (i : ℤ) k) =
      ∑' η : Rat.PruferGroup p, f η := by
  simp_rw [← tsum_fiber_pruferSMul_pow_mul_unit p hu k]
  exact tsum_pruferSMul_pow_mul_unit_eq_tsum_subtype p hu k hf

end PruferAction

end PadicInt

/-! ### 3. Explicit Pontryagin Dual of `Multiplicative ℤ_[p]` -/

namespace PontryaginDual

section PadicIntDual

variable (p : ℕ) [Fact p.Prime]

/-- Explicit continuous character on `Multiplicative ℤ_[p]` associated with
`γ : Rat.PruferGroup p`. -/
noncomputable def padicIntChar (γ : Rat.PruferGroup p) :
    PontryaginDual (Multiplicative ℤ_[p]) where
  toFun x := Rat.ratAddCircleToCircle (Multiplicative.ofAdd
    (Rat.pruferToAddCircle p (PadicInt.pruferSMul p x.toAdd γ)))
  map_one' := by simp
  map_mul' x y := by
    rw [toAdd_mul, PadicInt.pruferSMul_add_left, map_add, ofAdd_add, _root_.map_mul]
  continuous_toFun := by
    obtain ⟨k, hk⟩ := Rat.PruferGroup.exists_pow_smul_eq_zero Fact.out γ
    have heq : (fun x : Multiplicative ℤ_[p] ↦ Rat.ratAddCircleToCircle (Multiplicative.ofAdd
          (Rat.pruferToAddCircle p (PadicInt.pruferSMul p x.toAdd γ)))) =
        (fun z : ZMod (p ^ k) ↦ Rat.ratAddCircleToCircle (Multiplicative.ofAdd
          (Rat.pruferToAddCircle p (z.val • γ)))) ∘
          (PadicInt.toZModPow k ∘ Multiplicative.toAdd) := by
      funext x
      simp [PadicInt.pruferSMul_eq_of_pow_smul_eq_zero x.toAdd hk]
    rw [heq]
    exact continuous_of_discreteTopology.comp
      ((PadicInt.continuous_toZModPow k).comp continuous_toAdd)

theorem padicIntChar_def (γ : Rat.PruferGroup p) (x : Multiplicative ℤ_[p]) :
    padicIntChar p γ x = Rat.ratAddCircleToCircle (Multiplicative.ofAdd
      (Rat.pruferToAddCircle p (PadicInt.pruferSMul p x.toAdd γ))) := rfl

@[simp]
theorem padicIntChar_zero : padicIntChar p 0 = 1 := by
  ext x
  simp [padicIntChar_def]

@[simp]
theorem padicIntChar_add (γ₁ γ₂ : Rat.PruferGroup p) :
    padicIntChar p (γ₁ + γ₂) = padicIntChar p γ₁ * padicIntChar p γ₂ := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [mul_apply, padicIntChar_def, padicIntChar_def, padicIntChar_def,
    PadicInt.pruferSMul_add_right, map_add, ofAdd_add, _root_.map_mul]

theorem padicIntChar_mul_padicInt (γ : Rat.PruferGroup p) (x y : ℤ_[p]) :
    padicIntChar p γ (Multiplicative.ofAdd (x * y)) =
      padicIntChar p (PadicInt.pruferSMul p x γ) (Multiplicative.ofAdd y) := by
  rw [padicIntChar_def, padicIntChar_def, toAdd_ofAdd, toAdd_ofAdd, mul_comm x y,
    PadicInt.pruferSMul_mul]

@[simp]
theorem padicIntChar_neg (γ : Rat.PruferGroup p) :
    padicIntChar p (-γ) = (padicIntChar p γ)⁻¹ := by
  refine PontryaginDual.ext fun x ↦ ?_
  rw [inv_apply, padicIntChar_def, padicIntChar_def, PadicInt.pruferSMul_neg_right, map_neg,
    ofAdd_neg, _root_.map_inv]

theorem padicIntChar_sub (γ₁ γ₂ : Rat.PruferGroup p) :
    padicIntChar p (γ₁ - γ₂) = padicIntChar p γ₁ / padicIntChar p γ₂ := by
  rw [sub_eq_add_neg, padicIntChar_add, padicIntChar_neg, div_eq_mul_inv]

theorem padicIntChar_nsmul (n : ℕ) (γ : Rat.PruferGroup p) :
    padicIntChar p (n • γ) = (padicIntChar p γ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [add_nsmul, one_nsmul, padicIntChar_add, ih, pow_succ]

theorem padicIntChar_zsmul (n : ℤ) (γ : Rat.PruferGroup p) :
    padicIntChar p (n • γ) = (padicIntChar p γ) ^ n := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [natCast_zsmul, padicIntChar_nsmul, zpow_natCast]
  · rw [neg_zsmul, padicIntChar_neg, natCast_zsmul, padicIntChar_nsmul, zpow_neg, zpow_natCast]

theorem padicIntChar_injective : Function.Injective (padicIntChar p) := by
  intro γ₁ γ₂ h
  have h1 := congrArg (fun χ : PontryaginDual (Multiplicative ℤ_[p]) ↦
    χ (Multiplicative.ofAdd 1)) h
  simp only [padicIntChar_def, toAdd_ofAdd, PadicInt.pruferSMul_one_left] at h1
  exact Rat.pruferToAddCircle_injective p
    (Multiplicative.ofAdd.injective (Rat.ratAddCircleToCircle_injective h1))

/-- Every continuous character of `Multiplicative ℤ_[p]` arises as `padicIntChar p γ` for some
`γ : Rat.PruferGroup p`. -/
theorem surjective_padicIntChar : Function.Surjective (padicIntChar p) := by
  intro χ
  have hnhds : χ ⁻¹' Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (1 : Multiplicative ℤ_[p]) :=
    (map_continuous χ).continuousAt.preimage_mem_nhds <|
      (Circle.isOpen_centeredArc (Real.pi / 2)).mem_nhds <| by
        rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]; simp [Real.pi_pos]
  have hnhds' : χ ⁻¹' Circle.centeredArc (Real.pi / 2) ∈
      𝓝 (Multiplicative.ofAdd (0 : ℤ_[p])) := hnhds
  have hnhds_add : (fun x : ℤ_[p] ↦ χ (Multiplicative.ofAdd x)) ⁻¹'
      Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (0 : ℤ_[p]) :=
    continuous_ofAdd.continuousAt.preimage_mem_nhds hnhds'
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hnhds_add
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
  have hkill : ∀ y : ℤ_[p], χ (Multiplicative.ofAdd ((p : ℤ_[p]) ^ m * y)) = 1 := by
    intro y
    refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
    have hmul_z : (χ (Multiplicative.ofAdd ((p : ℤ_[p]) ^ m * y))) ^ n =
        χ (Multiplicative.ofAdd ((p : ℤ_[p]) ^ m * (n * y))) := by
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
      congr 2
      ring
    rw [hmul_z]
    refine hεU ?_
    rw [Metric.mem_ball, dist_zero_right]
    have hmem : (p : ℤ_[p]) ^ m * ((n : ℤ_[p]) * y) ∈ Ideal.span {(p : ℤ_[p]) ^ m} :=
      Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).mpr hmem).trans_lt hm
  have hpow1 : (χ (Multiplicative.ofAdd 1)) ^ (p ^ m) = 1 := by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, show ((p ^ m : ℕ) : ℤ_[p]) =
      (p : ℤ_[p]) ^ m * 1 by push_cast; ring]
    exact hkill 1
  have hw_pow : ((χ (Multiplicative.ofAdd 1) : ℂ) ^ (p ^ m)) = 1 := by
    have := congrArg Subtype.val hpow1
    simpa [Circle.coe_pow] using this
  let w : ℂ := χ (Multiplicative.ofAdd 1)
  let N : ℕ := p ^ m
  have hN : 0 < N := pow_pos (Fact.out : p.Prime).pos m
  have harg : ∃ a : ℤ, w = Complex.exp (2 * Real.pi * ((a : ℚ) / (N : ℚ) : ℚ) * Complex.I) := by
    have hmod : Complex.exp ((Complex.arg w : ℝ) * Complex.I) = w := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      dsimp only [w] at h
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
      exact h
    have hargpow : Complex.exp ((N : ℝ) * (Complex.arg w : ℝ) * Complex.I) = 1 := by
      calc Complex.exp ((N : ℝ) * (Complex.arg w : ℝ) * Complex.I)
          = (Complex.exp ((Complex.arg w : ℝ) * Complex.I)) ^ N := by
            rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        _ = w ^ N := by rw [hmod]
        _ = 1 := hw_pow
    obtain ⟨a, ha⟩ := Complex.exp_eq_one_iff.mp hargpow
    refine ⟨a, ?_⟩
    have hreal : (N : ℝ) * Complex.arg w = a * (2 * Real.pi) := by
      apply Complex.ofReal_injective
      refine mul_right_cancel₀ Complex.I_ne_zero ?_
      push_cast at ha ⊢
      calc ((N : ℂ) * (Complex.arg w : ℂ)) * Complex.I
          = (N : ℂ) * (Complex.arg w : ℂ) * Complex.I := by ring
        _ = (a : ℂ) * (2 * Real.pi * Complex.I) := ha
        _ = ((a : ℂ) * (2 * Real.pi)) * Complex.I := by ring
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hdiv : Complex.arg w = 2 * Real.pi * ((a : ℚ) / (N : ℚ) : ℝ) := by
      push_cast; field_simp [hN0]; linarith
    rw [← hmod, hdiv]
    push_cast
    rfl
  obtain ⟨a, ha⟩ := harg
  have hmem_inv : (a : ℚ) / (p : ℚ) ^ m ∈ Rat.addSubgroupInvPrime p := by
    simpa only [Rat.mem_addSubgroupInvPrime_iff_exists_div_pow Fact.out] using ⟨a, m, rfl⟩
  let γ : Rat.PruferGroup p := Rat.pruferQuotientMk p ⟨(a : ℚ) / (p : ℚ) ^ m, hmem_inv⟩
  refine ⟨γ, PontryaginDual.ext fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  have heq : (fun y : ℤ_[p] ↦ padicIntChar p γ (Multiplicative.ofAdd y)) =
      fun y : ℤ_[p] ↦ χ (Multiplicative.ofAdd y) := by
    refine PadicInt.denseRange_intCast.equalizer
      ((map_continuous (padicIntChar p γ)).comp continuous_ofAdd)
      ((map_continuous χ).comp continuous_ofAdd) (funext fun n : ℤ ↦ ?_)
    have hchar_int : ∀ ψ : PontryaginDual (Multiplicative ℤ_[p]),
        ψ (Multiplicative.ofAdd (n : ℤ_[p])) = (ψ (Multiplicative.ofAdd 1)) ^ n := fun ψ ↦ by
      rw [← map_zpow, ← ofAdd_zsmul, zsmul_one]
    dsimp only [Function.comp_apply]
    rw [hchar_int (padicIntChar p γ), hchar_int χ]
    congr 1
    apply Circle.ext
    rw [padicIntChar_def, toAdd_ofAdd, PadicInt.pruferSMul_one_left,
      Rat.pruferToAddCircle_pruferQuotientMk, Rat.ratAddCircleToCircle_ofAdd_coe]
    change (Circle.exp (2 * Real.pi * ((a : ℚ) / (p : ℚ) ^ m : ℚ)) : ℂ) = w
    dsimp only [N] at ha
    rw [Circle.coe_exp, ha]
    push_cast
    rfl
  exact congrFun heq x

/-- Canonical topological group isomorphism identifying the discrete Prüfer group
`Multiplicative (Rat.PruferGroup p)` with the Pontryagin dual of `Multiplicative ℤ_[p]`. -/
noncomputable def padicIntEquivPrufer
    [TopologicalSpace (Multiplicative (Rat.PruferGroup p))]
    [DiscreteTopology (Multiplicative (Rat.PruferGroup p))] :
    Multiplicative (Rat.PruferGroup p) ≃ₜ* PontryaginDual (Multiplicative ℤ_[p]) :=
  let φ : Multiplicative (Rat.PruferGroup p) →* PontryaginDual (Multiplicative ℤ_[p]) :=
    { toFun := fun γ ↦ padicIntChar p γ.toAdd
      map_one' := padicIntChar_zero p
      map_mul' := fun γ₁ γ₂ ↦ padicIntChar_add p γ₁.toAdd γ₂.toAdd }
  { toMulEquiv := MulEquiv.ofBijective φ
      ⟨fun _ _ h ↦ Multiplicative.toAdd.injective (padicIntChar_injective p h),
       fun χ ↦ let ⟨γ, hγ⟩ := surjective_padicIntChar p χ; ⟨Multiplicative.ofAdd γ, hγ⟩⟩
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

@[simp, grind =]
theorem padicIntEquivPrufer_apply
    [TopologicalSpace (Multiplicative (Rat.PruferGroup p))]
    [DiscreteTopology (Multiplicative (Rat.PruferGroup p))]
    (γ : Multiplicative (Rat.PruferGroup p)) (x : Multiplicative ℤ_[p]) :
    padicIntEquivPrufer p γ x = padicIntChar p γ.toAdd x := rfl

end PadicIntDual

end PontryaginDual

/-! ### 4. Haar Probability Scaling on Finite-Index Open Subgroups and `ℤ_[p]` -/

section HaarScaling

namespace OpenSubgroup

/-- For a compact commutative topological group `G` and an open subgroup `H`,
`TauCeti.haarProb G H` equals `(H.index : ℝ≥0∞)⁻¹`. -/
theorem haarProb_coe {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (H : OpenSubgroup G) :
    TauCeti.haarProb G (H : Set G) = ((H.toSubgroup.index : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hH_closed : IsClosed (H : Set G) := H.isClosed
  let _ : Fintype (G ⧸ H.toSubgroup) := Fintype.ofFinite _
  let q := QuotientGroup.mk (s := H.toSubgroup)
  have huniv : (Set.univ : Set G) = ⋃ c : G ⧸ H.toSubgroup, (c.out * ·) '' (H : Set G) := by
    ext g
    refine ⟨fun _ ↦ Set.mem_iUnion.mpr ⟨q g, ?_⟩, fun _ ↦ Set.mem_univ _⟩
    have hmem : (q g).out⁻¹ * g ∈ (H : Set G) :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (q g))
    exact ⟨(q g).out⁻¹ * g, hmem, by simp⟩
  have himg_eq : ∀ c : G ⧸ H.toSubgroup,
      (c.out * ·) '' (H : Set G) = (c.out⁻¹ * ·) ⁻¹' (H : Set G) := fun c ↦ by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨c.out⁻¹ * y, hy, by simp⟩
  have hdisj : Pairwise (Function.onFun Disjoint
      fun c : G ⧸ H.toSubgroup ↦ (c.out * ·) '' (H : Set G)) := by
    intro c₁ c₂ hc
    rw [Function.onFun, Set.disjoint_left]
    rintro g ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, hheq⟩
    apply hc
    have hq1 : q (c₁.out * h₁) = c₁ := by
      change QuotientGroup.mk (c₁.out * h₁) = c₁
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hh₁, mul_one,
        QuotientGroup.out_eq']
    have hq2 : q (c₂.out * h₂) = c₂ := by
      change QuotientGroup.mk (c₂.out * h₂) = c₂
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hh₂, mul_one,
        QuotientGroup.out_eq']
    rw [← hq1, ← hq2]
    exact congrArg q hheq.symm
  have hsum : (1 : ℝ≥0∞) = ∑ _c : G ⧸ H.toSubgroup, TauCeti.haarProb G (H : Set G) := by
    calc (1 : ℝ≥0∞) = TauCeti.haarProb G Set.univ := measure_univ.symm
      _ = TauCeti.haarProb G (⋃ c : G ⧸ H.toSubgroup, (c.out * ·) '' (H : Set G)) := by rw [huniv]
      _ = ∑ c : G ⧸ H.toSubgroup, TauCeti.haarProb G ((c.out * ·) '' (H : Set G)) := by
            rw [measure_iUnion hdisj fun c ↦ by
              rw [himg_eq c]
              exact (hH_closed.preimage (continuous_const_mul c.out⁻¹)).measurableSet,
              tsum_fintype]
      _ = ∑ _c : G ⧸ H.toSubgroup, TauCeti.haarProb G (H : Set G) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [himg_eq c, measure_preimage_mul]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card,
    nsmul_eq_mul] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum.symm)

end OpenSubgroup

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- Continuous additive-to-multiplicative endomorphism `x ↦ p • x` on `Multiplicative ℤ_[p]`. -/
noncomputable def mulPContinuousMulHom : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] where
  toFun x := Multiplicative.ofAdd ((p : ℤ_[p]) * x.toAdd)
  map_one' := by simp
  map_mul' x y := by
    change Multiplicative.ofAdd ((p : ℤ_[p]) * (x.toAdd + y.toAdd)) = _
    rw [mul_add, ofAdd_add]
  continuous_toFun :=
    continuous_ofAdd.comp ((continuous_const.mul continuous_id).comp continuous_toAdd)

theorem mulPContinuousMulHom_def (x : Multiplicative ℤ_[p]) :
    mulPContinuousMulHom p x = Multiplicative.ofAdd ((p : ℤ_[p]) * x.toAdd) := rfl

@[simp, grind =]
theorem mulPContinuousMulHom_ofAdd (x : ℤ_[p]) :
    mulPContinuousMulHom p (Multiplicative.ofAdd x) = Multiplicative.ofAdd ((p : ℤ_[p]) * x) :=
  rfl

private theorem haarProb_map_mulP_eq_of_mem
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])]
    {s : Set (Multiplicative ℤ_[p])} (hs : MeasurableSet s) :
    (Measure.map (mulPContinuousMulHom p) (TauCeti.haarProb (Multiplicative ℤ_[p]))) s =
      (p : ℝ≥0∞) * TauCeti.haarProb (Multiplicative ℤ_[p])
        (s ∩ (TauCeti.padicIntLevel p 1 : Set (Multiplicative ℤ_[p]))) := by
  classical
  let H := TauCeti.padicIntLevel p 1
  have hH_closed : IsClosed (H : Set (Multiplicative ℤ_[p])) := H.isClosed
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH_closed.isCompact
  have hH_meas : MeasurableSet (H : Set (Multiplicative ℤ_[p])) := hH_closed.measurableSet
  let toH : Multiplicative ℤ_[p] →ₜ* H :=
    { toFun := fun x ↦ ⟨mulPContinuousMulHom p x, (TauCeti.mem_padicIntLevel_iff p 1).mpr
        ⟨x.toAdd, by simp [mulPContinuousMulHom_def]⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
      continuous_toFun := (map_continuous (mulPContinuousMulHom p)).subtype_mk _ }
  have htoH_bij : Function.Bijective toH := by
    refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
    · have hval := congrArg (fun z : H ↦ z.1.toAdd) h
      change (p : ℤ_[p]) * x.toAdd = (p : ℤ_[p]) * y.toAdd at hval
      exact Multiplicative.toAdd.injective (mul_left_cancel₀ (NeZero.ne (p : ℤ_[p])) hval)
    · obtain ⟨a, ha⟩ := (TauCeti.mem_padicIntLevel_iff p 1).mp y.2
      refine ⟨Multiplicative.ofAdd a, Subtype.ext (Multiplicative.toAdd.injective ?_)⟩
      change (mulPContinuousMulHom p (Multiplicative.ofAdd a)).toAdd = y.1.toAdd
      rw [mulPContinuousMulHom_ofAdd, toAdd_ofAdd, ha, pow_one]
  let e : Multiplicative ℤ_[p] ≃ₜ* H :=
    { toMulEquiv := MulEquiv.ofBijective toH htoH_bij
      continuous_toFun := toH.continuous
      continuous_invFun := toH.continuous.continuous_symm_of_equiv_compact_to_t2
        (f := (MulEquiv.ofBijective toH htoH_bij).toEquiv) }
  let μ := TauCeti.haarProb (Multiplicative ℤ_[p])
  let μH : Measure H := Measure.map e μ
  have : IsProbabilityMeasure μH := inferInstance
  have : μH.IsHaarMeasure := e.isHaarMeasure_map μ
  let νH : Measure H := (p : ℝ≥0∞) • μ.comap H.subtype
  have hcomap_apply : ∀ u : Set H, MeasurableSet u →
      μ.comap H.subtype u = μ ((H.subtype : H → Multiplicative ℤ_[p]) '' u) :=
    fun u hu ↦ Measure.comap_apply H.subtype Subtype.coe_injective
      (fun t ht ↦ hH_meas.subtype_image ht) μ hu
  have hνH_prob : IsProbabilityMeasure νH := by
    refine ⟨?_⟩
    rw [smul_apply, hcomap_apply Set.univ MeasurableSet.univ, Set.image_univ,
      Subgroup.coe_subtype, Subtype.range_coe, smul_eq_mul]
    change (p : ℝ≥0∞) * TauCeti.haarProb (Multiplicative ℤ_[p])
      ((TauCeti.padicIntLevel p 1).toOpenSubgroup : Set (Multiplicative ℤ_[p])) = 1
    rw [OpenSubgroup.haarProb_coe]
    have hidx : (TauCeti.padicIntLevel p 1).toOpenSubgroup.toSubgroup.index = p := by
      simp [TauCeti.index_padicIntLevel]
    rw [hidx]
    have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact ENNReal.mul_inv_cancel hp0 (ENNReal.natCast_ne_top p)
  have hνH_inv : νH.IsMulLeftInvariant := by
    rw [← MeasureTheory.forall_measure_preimage_mul_iff νH]
    intro h u hu
    rw [smul_apply, smul_apply,
      hcomap_apply _ (hu.preimage (continuous_const_mul h).measurable), hcomap_apply _ hu]
    have himg : (H.subtype : H → Multiplicative ℤ_[p]) '' ((h * ·) ⁻¹' u) =
        (h.1 * ·) ⁻¹' ((H.subtype : H → Multiplicative ℤ_[p]) '' u) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Subgroup.coe_subtype]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨h * x, hx, by simp⟩
      · rintro ⟨x, hx, heqx⟩
        refine ⟨h⁻¹ * x, by simpa using hx, ?_⟩
        calc (h⁻¹ * x : ↥H).1 = h.1⁻¹ * x.1 := rfl
          _ = y := by rw [heqx, inv_mul_cancel_left]
    congr 1
    exact (congrArg μ himg).trans (measure_preimage_mul _ _ _)
  have hνH_eq : νH = μH :=
    Measure.isMulLeftInvariant_eq_of_measure_univ_eq νH μH (by rw [measure_univ, measure_univ])
  let u : Set H := H.subtype ⁻¹' s
  have hu : MeasurableSet u := hs.preimage continuous_subtype_val.measurable
  have hmap_u : μH u = (Measure.map (mulPContinuousMulHom p) μ) s := by
    have he_meas : Measurable (e : Multiplicative ℤ_[p] → H) := e.continuous.measurable
    dsimp only [μH]
    rw [Measure.map_apply he_meas hu,
      Measure.map_apply (map_continuous (mulPContinuousMulHom p)).measurable hs]
    rfl
  have hν_u : νH u = (p : ℝ≥0∞) * μ (s ∩ (H : Set (Multiplicative ℤ_[p]))) := by
    rw [smul_apply, hcomap_apply u hu, smul_eq_mul]
    change (p : ℝ≥0∞) * μ ((Subtype.val '' (Subtype.val ⁻¹' s))) = _
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    rfl
  exact hmap_u.symm.trans ((congrArg (· u) hνH_eq).symm.trans hν_u)

/-- Pushing `TauCeti.haarProb (Multiplicative ℤ_[p])` forward by `x ↦ p • x` equals
`p • (TauCeti.haarProb (Multiplicative ℤ_[p])).restrict (TauCeti.padicIntLevel p 1)`. -/
theorem haarProb_map_mulP
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])] :
    Measure.map (mulPContinuousMulHom p) (TauCeti.haarProb (Multiplicative ℤ_[p])) =
      (p : ℝ≥0∞) • (TauCeti.haarProb (Multiplicative ℤ_[p])).restrict
        (TauCeti.padicIntLevel p 1 : Set (Multiplicative ℤ_[p])) := by
  ext s hs
  rw [haarProb_map_mulP_eq_of_mem p hs, smul_apply, Measure.restrict_apply hs, smul_eq_mul]

/-- The pushforward of `TauCeti.haarProb (Multiplicative ℤ_[p])` by `x ↦ p • x` is bounded above
by `p • TauCeti.haarProb (Multiplicative ℤ_[p])`. -/
theorem haarProb_map_mulP_le
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])] :
    Measure.map (mulPContinuousMulHom p) (TauCeti.haarProb (Multiplicative ℤ_[p])) ≤
      (p : ℝ≥0∞) • TauCeti.haarProb (Multiplicative ℤ_[p]) := by
  rw [haarProb_map_mulP]
  refine Measure.le_iff.mpr fun s _ ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  gcongr
  exact Measure.restrict_le_self

/-- `mulPContinuousMulHom p` is quasi-measure-preserving for `TauCeti.haarProb`. -/
theorem quasiMeasurePreserving_mulP
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])] :
    QuasiMeasurePreserving (mulPContinuousMulHom p)
      (TauCeti.haarProb (Multiplicative ℤ_[p])) (TauCeti.haarProb (Multiplicative ℤ_[p])) :=
  ⟨(map_continuous (mulPContinuousMulHom p)).measurable.aemeasurable,
    Measure.absolutelyContinuous_of_le_smul (haarProb_map_mulP_le p)⟩

/-- Topological group automorphism `x ↦ u • x` of `Multiplicative ℤ_[p]` for a unit
`u : ℤ_[p]ˣ`. -/
noncomputable def mulUnitContinuousMulEquiv (u : ℤ_[p]ˣ) :
    Multiplicative ℤ_[p] ≃ₜ* Multiplicative ℤ_[p] where
  toFun x := Multiplicative.ofAdd ((u : ℤ_[p]) * x.toAdd)
  invFun x := Multiplicative.ofAdd ((u⁻¹ : ℤ_[p]ˣ) * x.toAdd)
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_mul' x y := by
    change Multiplicative.ofAdd ((u : ℤ_[p]) * (x.toAdd + y.toAdd)) = _
    rw [mul_add, ofAdd_add]
  continuous_toFun :=
    continuous_ofAdd.comp ((continuous_const.mul continuous_id).comp continuous_toAdd)
  continuous_invFun :=
    continuous_ofAdd.comp ((continuous_const.mul continuous_id).comp continuous_toAdd)

theorem mulUnitContinuousMulEquiv_def (u : ℤ_[p]ˣ) (x : Multiplicative ℤ_[p]) :
    mulUnitContinuousMulEquiv p u x = Multiplicative.ofAdd ((u : ℤ_[p]) * x.toAdd) := rfl

@[simp, grind =]
theorem mulUnitContinuousMulEquiv_ofAdd (u : ℤ_[p]ˣ) (x : ℤ_[p]) :
    mulUnitContinuousMulEquiv p u (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd ((u : ℤ_[p]) * x) := rfl

/-- Unit scaling `x ↦ u • x` preserves `TauCeti.haarProb (Multiplicative ℤ_[p])`. -/
theorem measurePreserving_mulUnit
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])]
    (u : ℤ_[p]ˣ) :
    MeasurePreserving (mulUnitContinuousMulEquiv p u)
      (TauCeti.haarProb (Multiplicative ℤ_[p])) (TauCeti.haarProb (Multiplicative ℤ_[p])) := by
  refine ⟨(mulUnitContinuousMulEquiv p u).continuous.measurable, ?_⟩
  let μ := TauCeti.haarProb (Multiplicative ℤ_[p])
  have : (μ.map (mulUnitContinuousMulEquiv p u)).IsHaarMeasure :=
    (mulUnitContinuousMulEquiv p u).isHaarMeasure_map μ
  have huniv : μ.map (mulUnitContinuousMulEquiv p u) Set.univ = μ Set.univ := by
    have hm_meas : Measurable
        (mulUnitContinuousMulEquiv p u : Multiplicative ℤ_[p] → Multiplicative ℤ_[p]) :=
      (mulUnitContinuousMulEquiv p u).continuous.measurable
    rw [Measure.map_apply hm_meas MeasurableSet.univ, Set.preimage_univ]
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ huniv

/-- Haar integral change-of-variables formula for multiplication by `p` on
`Multiplicative ℤ_[p]`. -/
theorem integral_comp_mulP
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Multiplicative ℤ_[p] → E}
    (hf : AEStronglyMeasurable f (TauCeti.haarProb (Multiplicative ℤ_[p]))) :
    ∫ x, f (mulPContinuousMulHom p x) ∂TauCeti.haarProb (Multiplicative ℤ_[p]) =
      (p : ℝ) • ∫ x in (TauCeti.padicIntLevel p 1 : Set (Multiplicative ℤ_[p])),
        f x ∂TauCeti.haarProb (Multiplicative ℤ_[p]) := by
  have hmeas : AEStronglyMeasurable f
      (Measure.map (mulPContinuousMulHom p) (TauCeti.haarProb (Multiplicative ℤ_[p]))) :=
    hf.mono_ac (quasiMeasurePreserving_mulP p).absolutelyContinuous
  rw [← integral_map (map_continuous (mulPContinuousMulHom p)).measurable.aemeasurable hmeas,
    haarProb_map_mulP, integral_smul_measure]
  simp

/-- Composition with `mulPContinuousMulHom p` preserves membership in `L²(Multiplicative ℤ_[p])`. -/
theorem memLp_comp_mulP
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])]
    {E : Type*} [NormedAddCommGroup E]
    (f : Lp E 2 (TauCeti.haarProb (Multiplicative ℤ_[p]))) :
    MemLp (f ∘ mulPContinuousMulHom p) 2 (TauCeti.haarProb (Multiplicative ℤ_[p])) := by
  let μ := TauCeti.haarProb (Multiplicative ℤ_[p])
  let hφ := (map_continuous (mulPContinuousMulHom p)).measurable
  let hqmp := quasiMeasurePreserving_mulP p
  have hf_map : MemLp f 2 (Measure.map (mulPContinuousMulHom p) μ) :=
    (Lp.memLp f).of_measure_le_smul (ENNReal.natCast_ne_top p) (haarProb_map_mulP_le p)
  have heq : eLpNorm (f ∘ mulPContinuousMulHom p) 2 μ =
      eLpNorm f 2 (Measure.map (mulPContinuousMulHom p) μ) :=
    (eLpNorm_map_measure ((Lp.aestronglyMeasurable f).mono_ac hqmp.absolutelyContinuous)
      hφ.aemeasurable).symm
  rw [memLp_iff, heq]
  exact hf_map.eLpNorm_lt_top

/-- Composition with `mulPContinuousMulHom p` defines a bounded `ℂ`-linear operator on
`Lp E 2 (TauCeti.haarProb (Multiplicative ℤ_[p]))` with operator norm at most `√p`. -/
noncomputable def compMulPLp
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Lp E 2 (TauCeti.haarProb (Multiplicative ℤ_[p])) →L[ℂ]
      Lp E 2 (TauCeti.haarProb (Multiplicative ℤ_[p])) :=
  let μ := TauCeti.haarProb (Multiplicative ℤ_[p])
  let hφ := (map_continuous (mulPContinuousMulHom p)).measurable
  let hqmp := quasiMeasurePreserving_mulP p
  let toFun : Lp E 2 μ → Lp E 2 μ := fun f ↦ (memLp_comp_mulP p f).toLp _
  have hcoe : ∀ f : Lp E 2 μ, (toFun f : Multiplicative ℤ_[p] → E) =ᵐ[μ]
      fun x ↦ f (mulPContinuousMulHom p x) := fun f ↦ MemLp.coeFn_toLp (memLp_comp_mulP p f)
  let lin : Lp E 2 μ →ₗ[ℂ] Lp E 2 μ :=
    { toFun := toFun
      map_add' := fun f g ↦ by
        ext1
        filter_upwards [hcoe (f + g), Lp.coeFn_add (toFun f) (toFun g), hcoe f, hcoe g,
          hqmp.ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5]
      map_smul' := fun c f ↦ by
        ext1
        filter_upwards [hcoe (c • f), Lp.coeFn_smul c (toFun f), hcoe f,
          hqmp.ae (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
        simp only [Pi.smul_apply, RingHom.id_apply] at h2 h4 ⊢
        rw [h1, h2, h3, h4] }
  LinearMap.mkContinuous lin (Real.sqrt p) fun f ↦ by
    have hnorm : eLpNorm (lin f) 2 μ ≤
        ((p : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal)) * eLpNorm f 2 μ := by
      have hlin : (lin f : Multiplicative ℤ_[p] → E) =ᵐ[μ] fun x ↦ f (mulPContinuousMulHom p x) :=
        hcoe f
      rw [eLpNorm_congr_ae hlin]
      have heq : eLpNorm (fun x ↦ f (mulPContinuousMulHom p x)) 2 μ =
          eLpNorm f 2 (Measure.map (mulPContinuousMulHom p) μ) :=
        (eLpNorm_map_measure ((Lp.aestronglyMeasurable f).mono_ac hqmp.absolutelyContinuous)
          hφ.aemeasurable).symm
      rw [heq]
      dsimp only [μ]
      exact (eLpNorm_le_of_measure_le_smul (haarProb_map_mulP_le p)).trans_eq (by
        simp [smul_eq_mul])
    have hle : ‖lin f‖ ≤ Real.sqrt p * ‖f‖ := by
      simp only [Lp.norm_def]
      rw [show (1 / (2 : ℝ≥0∞).toReal : ℝ) = 1 / 2 by norm_num] at hnorm
      have hreal : (eLpNorm (lin f) 2 μ).toReal ≤ Real.sqrt p * (eLpNorm f 2 μ).toReal := by
        calc (eLpNorm (lin f) 2 μ).toReal
            ≤ (((p : ℝ≥0∞) ^ (1 / 2 : ℝ)) * eLpNorm f 2 μ).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
                (ENNReal.natCast_ne_top p)) (Lp.eLpNorm_ne_top f)) hnorm
          _ = ((p : ℝ≥0∞) ^ (1 / 2 : ℝ)).toReal * (eLpNorm f 2 μ).toReal := ENNReal.toReal_mul
          _ = Real.sqrt p * (eLpNorm f 2 μ).toReal := by
              rw [← ENNReal.toReal_rpow, ENNReal.toReal_natCast, Real.sqrt_eq_rpow]
      exact hreal
    exact hle

theorem coeFn_compMulPLp
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Lp E 2 (TauCeti.haarProb (Multiplicative ℤ_[p]))) :
    (compMulPLp p E f : Multiplicative ℤ_[p] → E) =ᵐ[TauCeti.haarProb (Multiplicative ℤ_[p])]
      fun x ↦ f (mulPContinuousMulHom p x) :=
  MemLp.coeFn_toLp (memLp_comp_mulP p f)

theorem norm_compMulPLp_apply_le
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Lp E 2 (TauCeti.haarProb (Multiplicative ℤ_[p]))) :
    ‖compMulPLp p E f‖ ≤ Real.sqrt p * ‖f‖ := by
  let μ := TauCeti.haarProb (Multiplicative ℤ_[p])
  let hφ := (map_continuous (mulPContinuousMulHom p)).measurable
  let hqmp := quasiMeasurePreserving_mulP p
  have hnorm : eLpNorm (compMulPLp p E f) 2 μ ≤
      ((p : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal)) * eLpNorm f 2 μ := by
    rw [eLpNorm_congr_ae (coeFn_compMulPLp p f)]
    have heq : eLpNorm (fun x ↦ f (mulPContinuousMulHom p x)) 2 μ =
        eLpNorm f 2 (Measure.map (mulPContinuousMulHom p) μ) :=
      (eLpNorm_map_measure ((Lp.aestronglyMeasurable f).mono_ac hqmp.absolutelyContinuous)
        hφ.aemeasurable).symm
    rw [heq]
    dsimp only [μ]
    exact (eLpNorm_le_of_measure_le_smul (haarProb_map_mulP_le p)).trans_eq (by
      simp [smul_eq_mul])
  simp only [Lp.norm_def]
  rw [show (1 / (2 : ℝ≥0∞).toReal : ℝ) = 1 / 2 by norm_num] at hnorm
  calc (eLpNorm (compMulPLp p E f) 2 μ).toReal
      ≤ (((p : ℝ≥0∞) ^ (1 / 2 : ℝ)) * eLpNorm f 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
          (ENNReal.natCast_ne_top p)) (Lp.eLpNorm_ne_top f)) hnorm
    _ = ((p : ℝ≥0∞) ^ (1 / 2 : ℝ)).toReal * (eLpNorm f 2 μ).toReal := ENNReal.toReal_mul
    _ = Real.sqrt p * (eLpNorm f 2 μ).toReal := by
        rw [← ENNReal.toReal_rpow, ENNReal.toReal_natCast, Real.sqrt_eq_rpow]

theorem norm_compMulPLp_le
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ‖compMulPLp p E‖ ≤ Real.sqrt p :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (norm_compMulPLp_apply_le p E)

/-- Haar integral invariance under unit scaling `x ↦ u • x` on `Multiplicative ℤ_[p]`. -/
theorem integral_comp_mulUnit
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℤ_[p]ˣ) (f : Multiplicative ℤ_[p] → E) :
    ∫ x, f (mulUnitContinuousMulEquiv p u x) ∂TauCeti.haarProb (Multiplicative ℤ_[p]) =
      ∫ x, f x ∂TauCeti.haarProb (Multiplicative ℤ_[p]) := by
  let e : Multiplicative ℤ_[p] ≃ᵐ Multiplicative ℤ_[p] :=
    (mulUnitContinuousMulEquiv p u).toHomeomorph.toMeasurableEquiv
  have hm : MeasurePreserving e
      (TauCeti.haarProb (Multiplicative ℤ_[p])) (TauCeti.haarProb (Multiplicative ℤ_[p])) :=
    measurePreserving_mulUnit p u
  exact hm.integral_comp' f

end PadicInt

namespace PontryaginDual

theorem padicIntChar_comp_mulP (p : ℕ) [Fact p.Prime] (γ : Rat.PruferGroup p)
    (x : Multiplicative ℤ_[p]) :
    padicIntChar p γ (PadicInt.mulPContinuousMulHom p x) = padicIntChar p (p • γ) x := by
  rw [PadicInt.mulPContinuousMulHom_def, ← PadicInt.pruferSMul_natCast p p γ]
  simpa using padicIntChar_mul_padicInt p γ p x.toAdd

theorem padicIntChar_comp_mulUnit (p : ℕ) [Fact p.Prime] (γ : Rat.PruferGroup p) (u : ℤ_[p]ˣ)
    (x : Multiplicative ℤ_[p]) :
    padicIntChar p γ (PadicInt.mulUnitContinuousMulEquiv p u x) =
      padicIntChar p (PadicInt.pruferSMul p (u : ℤ_[p]) γ) x := by
  rw [PadicInt.mulUnitContinuousMulEquiv_def]
  simpa using padicIntChar_mul_padicInt p γ (u : ℤ_[p]) x.toAdd

/-- Pulling back a character `toLp χ` on a compact Hausdorff commutative topological group `G`
by left translation `x ↦ a * x` scales `toLp χ` by `(χ a : ℂ)`. -/
theorem compMeasurePreserving_mul_left_toLp {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (a : G) (χ : PontryaginDual G) :
    Lp.compMeasurePreserving (a * ·) (measurePreserving_mul_left (TauCeti.haarProb G) a)
        (toLp χ) =
      (χ a : ℂ) • toLp χ := by
  ext1
  have hmp := measurePreserving_mul_left (TauCeti.haarProb G) a
  filter_upwards [Lp.coeFn_compMeasurePreserving (toLp χ) hmp,
    hmp.quasiMeasurePreserving.ae (coeFn_toLp χ),
    Lp.coeFn_smul (χ a : ℂ) (toLp χ), coeFn_toLp χ] with x h1 h2 h3 h4
  rw [h1, Function.comp_apply, h2, h3, Pi.smul_apply, h4, smul_eq_mul,
    MulHomClass.map_mul χ a x, Circle.coe_mul]

theorem compMeasurePreservingₗᵢ_mul_left_toLp {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (a : G) (χ : PontryaginDual G) :
    Lp.compMeasurePreservingₗᵢ ℂ (a * ·) (measurePreserving_mul_left (TauCeti.haarProb G) a)
        (toLp χ) =
      (χ a : ℂ) • toLp χ := by
  rw [Lp.compMeasurePreservingₗᵢ_apply]
  exact compMeasurePreserving_mul_left_toLp a χ

end PontryaginDual

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- Action of `compMulPLp p ℂ` on the `L²` character `toLp (padicIntChar p γ)`:
pulling back by `x ↦ p • x` sends `χ_γ` to `χ_{p • γ}`. -/
theorem compMulPLp_toLp
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])]
    (γ : Rat.PruferGroup p) :
    compMulPLp p ℂ (PontryaginDual.toLp (PontryaginDual.padicIntChar p γ)) =
      PontryaginDual.toLp (PontryaginDual.padicIntChar p (p • γ)) := by
  ext1
  have hqmp := quasiMeasurePreserving_mulP p
  filter_upwards [coeFn_compMulPLp p (PontryaginDual.toLp (PontryaginDual.padicIntChar p γ)),
    hqmp.ae (PontryaginDual.coeFn_toLp (PontryaginDual.padicIntChar p γ)),
    PontryaginDual.coeFn_toLp (PontryaginDual.padicIntChar p (p • γ))] with x h1 h2 h3
  rw [h1, h2, h3, PontryaginDual.padicIntChar_comp_mulP]

/-- Action of unit pullback `Lp.compMeasurePreserving (mulUnitContinuousMulEquiv p u)` on
`toLp (padicIntChar p γ)`. -/
theorem compMeasurePreserving_mulUnit_toLp
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])]
    (u : ℤ_[p]ˣ) (γ : Rat.PruferGroup p) :
    Lp.compMeasurePreserving (mulUnitContinuousMulEquiv p u) (measurePreserving_mulUnit p u)
        (PontryaginDual.toLp (PontryaginDual.padicIntChar p γ)) =
      PontryaginDual.toLp (PontryaginDual.padicIntChar p (pruferSMul p (u : ℤ_[p]) γ)) := by
  ext1
  have hmp := measurePreserving_mulUnit p u
  filter_upwards
    [Lp.coeFn_compMeasurePreserving (PontryaginDual.toLp (PontryaginDual.padicIntChar p γ)) hmp,
    hmp.quasiMeasurePreserving.ae (PontryaginDual.coeFn_toLp (PontryaginDual.padicIntChar p γ)),
    PontryaginDual.coeFn_toLp (PontryaginDual.padicIntChar p (pruferSMul p (u : ℤ_[p]) γ))]
    with x h1 h2 h3
  rw [h1, Function.comp_apply, h2, h3, PontryaginDual.padicIntChar_comp_mulUnit]

theorem compMeasurePreservingₗᵢ_mulUnit_toLp
    [MeasurableSpace (Multiplicative ℤ_[p])] [BorelSpace (Multiplicative ℤ_[p])]
    (u : ℤ_[p]ˣ) (γ : Rat.PruferGroup p) :
    Lp.compMeasurePreservingₗᵢ ℂ (mulUnitContinuousMulEquiv p u) (measurePreserving_mulUnit p u)
        (PontryaginDual.toLp (PontryaginDual.padicIntChar p γ)) =
      PontryaginDual.toLp (PontryaginDual.padicIntChar p (pruferSMul p (u : ℤ_[p]) γ)) := by
  rw [Lp.compMeasurePreservingₗᵢ_apply]
  exact compMeasurePreserving_mulUnit_toLp p u γ

end PadicInt

end HaarScaling

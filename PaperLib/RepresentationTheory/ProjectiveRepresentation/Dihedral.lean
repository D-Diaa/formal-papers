module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.PGL.Lifting

import Mathlib.FieldTheory.Finite.Basic

/-!
# Schur Multipliers, Central Covers, and Projective Lifting for Odd Dihedral Groups

Building on `TauCeti.RepresentationTheory.ProjectiveRepresentation.SchurMultiplier`,
`TauCeti.RepresentationTheory.ProjectiveRepresentation.PGL.Lifting`, and `DihedralGroup`, this
module develops the explicit cohomology, central lifting covers, and representation degree bounds
for dihedral groups of odd index:

1. **Standard dihedral $2$-cocycles (`TauCeti.dihedralCocycle`)**: for any `n : ℕ` and commutative
   group `M` under trivial `DihedralGroup n`-action, the normalized factor set sending
   `(sr _, sr _) ↦ u` and all other pairs to `1`, with evaluation, product, and pushforward APIs.
2. **Exact Schur multiplier for odd `n` (`TauCeti.dihedralSchurMultiplierEquiv`,
   `TauCeti.natCard_schurMultiplier_dihedral_of_odd_card`,
   `TauCeti.dihedralSchurMultiplierEquivZModTwo`,
   `TauCeti.subsingleton_schurMultiplier_dihedral_of_forall_isSquare`)**: for every odd `n` and
   every commutative semiring `k`, `Multiplicative (schurMultiplier k (DihedralGroup n)) ≃*
   kˣ ⧸ (powMonoidHom 2).range`, yielding `schurMultiplier Fq (DihedralGroup n) ≃+ ZMod 2` over any
   odd finite field `Fq` and triviality whenever every unit of `k` is a square (including
   algebraically closed fields and finite fields of characteristic `2`).
3. **Central cover `TauCeti.DihedralCentralExt n r` and universal $\mathrm{PGL}$ lifting**: the
   central extension `1 → C_{2^r} → DihedralCentralExt n r → DihedralGroup n → 1` of order
   `n * 2 ^ (r + 1)` with index-`2` abelian normal rotation subgroup `rotSubgroup`; when
   `2 ^ r ∥ |Fq| - 1` for an odd finite field `Fq` and odd `n`, character transgression is
   surjective, lifting every `DihedralGroup n →* PGL(ι, Fq)` to `DihedralCentralExt n r →*
   GL ι Fq`.
4. **Index-`2` abelian subgroup degree bound and explicit representations**: every irreducible
   representation admitting a nonzero `H`-eigenvector for an index-`2` subgroup `H` (automatic over
   an algebraically closed field when `H` is abelian and `V` is finite-dimensional) has
   `Module.finrank k V ≤ 2`; specialized to `DihedralCentralExt n r` alongside its `1`-dimensional
   characters and explicit `2`-dimensional `GL (Fin 2) k` representations.
5. **Non-vacuity witnesses**: `DihedralGroup 5` over `ZMod 11` (`r = 1`, cover order `20`,
   explicit nontrivial cocycle class) and over `ZMod 2` (`Subsingleton`).

## Main declarations

* `TauCeti.dihedralCocycle`, `TauCeti.dihedralCocycle_def`, `TauCeti.dihedralCocycle_one`,
  `TauCeti.dihedralCocycle_mul`, `TauCeti.dihedralCocycle_map`.
* `TauCeti.dihedralCocycle_cohomologyClass_eq_iff`,
  `TauCeti.exists_dihedralCocycle_cohomologyClass_eq`, `TauCeti.dihedralSchurMultiplierEquiv`,
  `TauCeti.natCard_schurMultiplier_dihedral_of_odd_card`,
  `TauCeti.dihedralSchurMultiplierEquivZModTwo`,
  `TauCeti.subsingleton_schurMultiplier_dihedral_of_forall_isSquare`,
  `TauCeti.subsingleton_schurMultiplier_dihedral_of_isAlgClosed`,
  `TauCeti.subsingleton_schurMultiplier_dihedral_of_char_two`.
* `TauCeti.dihedralCentralCocycle`, `TauCeti.DihedralCentralExt`,
  `TauCeti.DihedralCentralExt.rotGen`, `TauCeti.DihedralCentralExt.refGen`,
  `TauCeti.DihedralCentralExt.centralGen`, `TauCeti.natCard_dihedralCentralExt`,
  `TauCeti.DihedralCentralExt.orderOf_rotGen`, `TauCeti.DihedralCentralExt.orderOf_refGen`,
  `TauCeti.DihedralCentralExt.rotSubgroup`, `TauCeti.DihedralCentralExt.rotSubgroupEquiv`,
  `TauCeti.surjective_characterTransgression_dihedralCentralCocycle`,
  `TauCeti.exists_lift_pgl_dihedralCentralExt`.
* `TauCeti.indexTwoSpanSubrep`,
  `TauCeti.finrank_le_two_of_isIrreducible_of_exists_eigenvector`,
  `TauCeti.finrank_le_two_of_isIrreducible_of_index_two`,
  `TauCeti.DihedralCentralExt.map_rotGen_eq_one_of_odd`,
  `TauCeti.DihedralCentralExt.charOfRoot`, `TauCeti.DihedralCentralExt.twoDimGLHom`.
* `TauCeti.natCard_schurMultiplier_dihedralFive_zmodEleven`,
  `TauCeti.natCard_dihedralCentralExt_five_one`,
  `TauCeti.dihedralCocycle_five_zmodEleven_two_ne_zero`,
  `TauCeti.subsingleton_schurMultiplier_dihedralFive_zmodTwo`.
-/

public section

namespace TauCeti

open groupCohomology
open scoped MatrixGroups

/-! ### Section 1: Standard Dihedral 2-Cocycles -/

section DihedralCocycle

attribute [local instance] trivialMulDistribMulAction

variable {M : Type*} [CommGroup M]

/-- The **standard dihedral normalized $2$-cocycle** on `DihedralGroup n` with values in a
commutative group `M` (under trivial `DihedralGroup n`-action), sending `(sr _, sr _) ↦ u` and
every other pair to `1`. -/
def dihedralCocycle (n : ℕ) (u : M) : FactorSet (DihedralGroup n) M where
  toFun p := match p with | (.sr _, .sr _) => u | _ => 1
  isMulCocycle₂' g h j := by
    cases g <;> cases h <;> cases j <;> simp [trivialMulDistribMulAction_smul]
  map_one_one' := rfl

/-- Definitional formula for `TauCeti.dihedralCocycle`. -/
theorem dihedralCocycle_def (n : ℕ) (u : M) (p : DihedralGroup n × DihedralGroup n) :
    dihedralCocycle n u p = match p with | (.sr _, .sr _) => u | _ => 1 := (rfl)

@[simp, grind =] theorem dihedralCocycle_r_r (n : ℕ) (u : M) (i j : ZMod n) :
    dihedralCocycle n u (.r i, .r j) = 1 := (rfl)

@[simp, grind =] theorem dihedralCocycle_r_sr (n : ℕ) (u : M) (i j : ZMod n) :
    dihedralCocycle n u (.r i, .sr j) = 1 := (rfl)

@[simp, grind =] theorem dihedralCocycle_sr_r (n : ℕ) (u : M) (i j : ZMod n) :
    dihedralCocycle n u (.sr i, .r j) = 1 := (rfl)

@[simp, grind =] theorem dihedralCocycle_sr_sr (n : ℕ) (u : M) (i j : ZMod n) :
    dihedralCocycle n u (.sr i, .sr j) = u := (rfl)

/-- The standard dihedral cocycle at `1 : M` is the trivial factor set. -/
@[simp] theorem dihedralCocycle_one (n : ℕ) :
    dihedralCocycle n (1 : M) = FactorSet.trivial (DihedralGroup n) M := by
  ext ⟨g, h⟩; cases g <;> cases h <;> simp

/-- Pointwise multiplicativity of `dihedralCocycle n` in the parameter `u : M`. -/
theorem dihedralCocycle_mul (n : ℕ) (u v : M) (p : DihedralGroup n × DihedralGroup n) :
    dihedralCocycle n (u * v) p = dihedralCocycle n u p * dihedralCocycle n v p := by
  rcases p with ⟨g, h⟩; cases g <;> cases h <;> simp

/-- Pushing forward `dihedralCocycle n u` along an equivariant coefficient homomorphism `χ` yields
`dihedralCocycle n (χ u)`. -/
@[simp] theorem dihedralCocycle_map {N : Type*} [CommGroup N] (n : ℕ) (u : M)
    (χ : M →*[DihedralGroup n] N) :
    (dihedralCocycle n u).map χ = dihedralCocycle n (χ u) := by
  ext ⟨g, h⟩; cases g <;> cases h <;> simp

end DihedralCocycle

/-! ### Section 2: Exact Schur Multiplier of Odd-Order Dihedral Groups -/

section DihedralCohomology

attribute [local instance] trivialMulDistribMulAction

section DihedralCohomologyBasic

variable {M : Type} [CommGroup M]

/-- Additivity of the cohomology class of `dihedralCocycle n` in its parameter `u : M`. -/
theorem dihedralCocycle_cohomologyClass_mul (n : ℕ) (u v : M) :
    (dihedralCocycle n (u * v)).cohomologyClass =
      (dihedralCocycle n u).cohomologyClass + (dihedralCocycle n v).cohomologyClass := by
  rw [FactorSet.cohomologyClass_def, FactorSet.cohomologyClass_def, FactorSet.cohomologyClass_def,
    ← map_add]
  congr 1; apply cocycles₂_ext; intro g h
  have hadd : ((dihedralCocycle n u).toCocycles₂ + (dihedralCocycle n v).toCocycles₂) (g, h) =
      (dihedralCocycle n u).toCocycles₂ (g, h) + (dihedralCocycle n v).toCocycles₂ (g, h) := rfl
  rw [hadd, FactorSet.coe_toCocycles₂, FactorSet.coe_toCocycles₂, FactorSet.coe_toCocycles₂]
  simp only [dihedralCocycle_mul, ofMul_mul]; rfl

/-- The cohomology class of `dihedralCocycle n 1` is `0`. -/
theorem dihedralCocycle_cohomologyClass_one (n : ℕ) :
    (dihedralCocycle n (1 : M)).cohomologyClass = 0 := by
  rw [dihedralCocycle_one, FactorSet.cohomologyClass_trivial]

/-- **Cohomology equality criterion for standard dihedral cocycles.** For every `n : ℕ` and
commutative group `M`, `dihedralCocycle n u` and `dihedralCocycle n v` represent the same class in
`H²(DihedralGroup n, M)` if and only if `u` and `v` differ by a square in `M`. -/
theorem dihedralCocycle_cohomologyClass_eq_iff (n : ℕ) (u v : M) :
    (dihedralCocycle n u).cohomologyClass = (dihedralCocycle n v).cohomologyClass ↔
      ∃ y : M, u = y ^ 2 * v := by
  rw [FactorSet.cohomologyClass_eq_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hc1 : c 1 = 1 := by
      have h := hc 1 1
      simp only [trivialMulDistribMulAction_smul, ← DihedralGroup.r_zero,
        dihedralCocycle_r_r, div_self'] at h
      simpa using h
    have hsr := hc (.sr 0) (.sr 0)
    simp only [trivialMulDistribMulAction_smul, DihedralGroup.sr_mul_sr, sub_self,
      DihedralGroup.r_zero, hc1, div_one, dihedralCocycle_sr_sr] at hsr
    exact ⟨c (.sr 0), by rw [sq, hsr, div_mul_cancel]⟩
  · rintro ⟨y, rfl⟩
    refine ⟨fun g ↦ match g with | .r _ => 1 | .sr _ => y, fun g h ↦ ?_⟩
    cases g <;> cases h <;> simp [trivialMulDistribMulAction_smul, sq, mul_div_cancel_right]

/-- **Normalization of dihedral $2$-cocycles for odd `n`.** For every odd `n` and every commutative
group `M`, every normalized factor set `α : FactorSet (DihedralGroup n) M` is cohomologous to
`dihedralCocycle n b` for some `b : M`. -/
theorem exists_dihedralCocycle_cohomologyClass_eq {n : ℕ} (hn : Odd n)
    (α : FactorSet (DihedralGroup n) M) :
    ∃ b : M, α.cohomologyClass = (dihedralCocycle n b).cohomologyClass := by
  obtain ⟨m, rfl⟩ := hn
  have : NeZero (2 * m + 1) := ⟨Nat.succ_ne_zero _⟩
  let R : α.Extension := α.canonicalSection (.r 1)
  let S : α.Extension := α.canonicalSection (.sr 0)
  have hcent (x : α.Extension) (z : M) : x * FactorSet.inl α z = FactorSet.inl α z * x := by
    rw [FactorSet.mul_inl, trivialMulDistribMulAction_smul]
  have hRn_right : (R ^ (2 * m + 1)).right = 1 := by
    have h := map_pow (FactorSet.rightHom α) R (2 * m + 1)
    rw [FactorSet.rightHom_apply, FactorSet.rightHom_apply] at h; simpa [R] using h
  let a : M := (R ^ (2 * m + 1)).left
  have hRn : R ^ (2 * m + 1) = FactorSet.inl α a := by ext <;> simp [a, hRn_right]
  have hS2_right : (S ^ 2).right = 1 := by simp [S, sq]
  let b : M := (S ^ 2).left
  have hS2 : S ^ 2 = FactorSet.inl α b := by ext <;> simp [b, hS2_right]
  let c : M := (S * R * S⁻¹ * R).left
  have hSRS : S * R * S⁻¹ = FactorSet.inl α c * R⁻¹ :=
    eq_mul_inv_of_mul_eq (by ext <;> simp [c, R, S])
  have ha2 : a ^ 2 = c ^ (2 * m + 1) := by
    have hconj : S * R ^ (2 * m + 1) * S⁻¹ = (S * R * S⁻¹) ^ (2 * m + 1) := by rw [conj_pow]
    rw [hRn, hSRS, hcent S a, mul_assoc, mul_inv_cancel, mul_one,
      Commute.mul_pow (hcent R⁻¹ c).symm, ← map_pow, inv_pow, hRn, ← map_inv, ← map_mul] at hconj
    rw [sq, ← eq_mul_inv_iff_mul_eq.mp (FactorSet.inl_injective α hconj)]
  let x : M := a⁻¹ * c ^ m
  let R' : α.Extension := FactorSet.inl α x * R
  have hR'_n : R' ^ (2 * m + 1) = 1 := by
    rw [Commute.mul_pow (hcent R x).symm, ← map_pow, hRn, ← map_mul]
    suffices h1 : x ^ (2 * m + 1) * a = 1 by rw [h1, map_one]
    have hcalc : x ^ (2 * m + 1) * a = ((a ^ 2)⁻¹ * c ^ (2 * m + 1)) ^ m := by
      dsimp only [x]
      rw [mul_pow, pow_succ (a⁻¹), mul_assoc (a⁻¹ ^ (2 * m)), mul_comm a⁻¹, mul_assoc,
        mul_assoc ((c ^ m) ^ (2 * m + 1)), inv_mul_cancel, mul_one, ← pow_mul,
        mul_comm m (2 * m + 1), pow_mul, pow_mul c, inv_pow, ← mul_pow]
    rw [hcalc, ha2, inv_mul_cancel, one_pow]
  have hSR'S : S * R' * S⁻¹ = R'⁻¹ := by
    have hxc : x * c = x⁻¹ := by
      rw [← mul_inv_eq_one, inv_inv]; dsimp only [x]
      calc a⁻¹ * c ^ m * c * (a⁻¹ * c ^ m)
          = (a ^ 2)⁻¹ * c ^ (2 * m + 1) := by rw [sq, mul_inv, pow_succ, two_mul, pow_add]; ac_rfl
        _ = 1 := by rw [ha2, inv_mul_cancel]
    calc S * R' * S⁻¹ = (S * FactorSet.inl α x) * R * S⁻¹ := by simp only [R', mul_assoc]
      _ = FactorSet.inl α x * (S * R * S⁻¹) := by rw [hcent S x]; simp only [mul_assoc]
      _ = FactorSet.inl α (x * c) * R⁻¹ := by rw [hSRS, ← mul_assoc, ← map_mul]
      _ = FactorSet.inl α x⁻¹ * R⁻¹ := by rw [hxc]
      _ = R'⁻¹ := by
          symm; change (FactorSet.inl α x * R)⁻¹ = FactorSet.inl α x⁻¹ * R⁻¹
          rw [mul_inv_rev, ← (FactorSet.inl α).map_inv, hcent R⁻¹ x⁻¹]
  have hSR' : S * R' = R'⁻¹ * S := eq_mul_of_mul_inv_eq hSR'S
  have hR'_mod (k : ℕ) : R' ^ k = R' ^ (k % (2 * m + 1)) := by
    conv_lhs => rw [← Nat.div_add_mod k (2 * m + 1), pow_add, pow_mul, hR'_n, one_pow, one_mul]
  let rPow (i : ZMod (2 * m + 1)) : α.Extension := R' ^ i.val
  have hrPow_add (i j : ZMod (2 * m + 1)) : rPow (i + j) = rPow i * rPow j := by
    dsimp only [rPow]; rw [ZMod.val_add, ← hR'_mod, pow_add]
  have hrPow_neg (i : ZMod (2 * m + 1)) : rPow (-i) = (rPow i)⁻¹ :=
    eq_inv_of_mul_eq_one_left <| by rw [← hrPow_add, neg_add_cancel]; simp [rPow]
  have hS_rPow (i : ZMod (2 * m + 1)) : S * rPow i = rPow (-i) * S := by
    rw [hrPow_neg]; dsimp only [rPow]
    induction i.val with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hSR', ← mul_assoc, ← mul_inv_rev, ← pow_succ',
        ← pow_succ]
  have hrPow_S (i : ZMod (2 * m + 1)) : rPow i * S = S * rPow (-i) := by rw [hS_rPow, neg_neg]
  let σ : DihedralGroup (2 * m + 1) → α.Extension
    | .r i => rPow i | .sr i => S * rPow i
  have hσ_right (g : DihedralGroup (2 * m + 1)) : (σ g).right = g := by
    have hrPow_right (i : ZMod (2 * m + 1)) : (rPow i).right = .r i := by
      have h := map_pow (FactorSet.rightHom α) R' i.val
      rw [FactorSet.rightHom_apply, FactorSet.rightHom_apply,
        show R'.right = .r 1 by simp [R', R], DihedralGroup.r_one_pow, ZMod.natCast_zmod_val] at h
      exact h
    cases g with
    | r i => exact hrPow_right i
    | sr i => simp [σ, S, hrPow_right]
  have hσ_mul (g h : DihedralGroup (2 * m + 1)) :
      σ g * σ h = FactorSet.inl α (dihedralCocycle (2 * m + 1) b (g, h)) * σ (g * h) := by
    cases g with
    | r i =>
      cases h with
      | r j => simp [σ, hrPow_add]
      | sr j =>
        simp only [σ, DihedralGroup.r_mul_sr, dihedralCocycle_r_sr, map_one, one_mul]
        rw [← mul_assoc, hrPow_S, mul_assoc, ← hrPow_add, neg_add_eq_sub]
    | sr i =>
      cases h with
      | r j =>
        simp only [σ, DihedralGroup.sr_mul_r, dihedralCocycle_sr_r, map_one, one_mul]
        rw [mul_assoc, ← hrPow_add]
      | sr j =>
        simp only [σ, DihedralGroup.sr_mul_sr, dihedralCocycle_sr_sr]
        rw [mul_assoc S, ← mul_assoc (rPow i), hrPow_S, ← mul_assoc S, ← mul_assoc S S, ← sq, hS2,
          mul_assoc, ← hrPow_add, neg_add_eq_sub]
  refine ⟨b, (FactorSet.cohomologyClass_eq_iff α (dihedralCocycle (2 * m + 1) b)).mpr ?_⟩
  refine ⟨fun g ↦ (σ g).left⁻¹, fun g h ↦ ?_⟩
  have hleft := congrArg FactorSet.Extension.left (hσ_mul g h)
  rw [FactorSet.Extension.mul_left, FactorSet.Extension.mul_left, hσ_right, hσ_right,
    FactorSet.inl_left, FactorSet.inl_right, trivialMulDistribMulAction_smul,
    trivialMulDistribMulAction_smul, FactorSet.map_one_fst, mul_one] at hleft
  have hleft' := Additive.ofMul.congr_arg hleft
  apply Additive.ofMul.injective
  simp only [trivialMulDistribMulAction_smul, ofMul_mul, ofMul_div, ofMul_inv] at hleft' ⊢
  abel_nf at hleft' ⊢
  have hsub := congrArg (fun t ↦ t - Additive.ofMul (σ g).left - Additive.ofMul (σ h).left -
    Additive.ofMul (dihedralCocycle (2 * m + 1) b (g, h))) hleft'
  abel_nf at hsub ⊢; exact hsub.symm

end DihedralCohomologyBasic

/-- The group homomorphism sending `u : M` to the class of `dihedralCocycle n u` in
`Multiplicative (H²(DihedralGroup n, M))`. -/
noncomputable def dihedralCocycleHom (n : ℕ) (M : Type) [CommGroup M] :
    M →* Multiplicative (H2 (Rep.ofMulDistribMulAction (DihedralGroup n) M)) where
  toFun u := Multiplicative.ofAdd (dihedralCocycle n u).cohomologyClass
  map_one' := by simp
  map_mul' u v := by simp [dihedralCocycle_cohomologyClass_mul]

@[simp] theorem dihedralCocycleHom_apply (n : ℕ) (M : Type) [CommGroup M] (u : M) :
    dihedralCocycleHom n M u = Multiplicative.ofAdd (dihedralCocycle n u).cohomologyClass := (rfl)

/-- The kernel of `dihedralCocycleHom n M` is the subgroup of squares `(powMonoidHom 2).range`. -/
theorem ker_dihedralCocycleHom (n : ℕ) (M : Type) [CommGroup M] :
    (dihedralCocycleHom n M).ker = (powMonoidHom (α := M) 2).range := by
  ext u
  rw [MonoidHom.mem_ker, dihedralCocycleHom_apply, MonoidHom.mem_range]
  change Multiplicative.ofAdd (dihedralCocycle n u).cohomologyClass = Multiplicative.ofAdd 0 ↔ _
  rw [Multiplicative.ofAdd.injective.eq_iff, ← dihedralCocycle_cohomologyClass_one (M := M) n,
    dihedralCocycle_cohomologyClass_eq_iff]
  simp [powMonoidHom_apply, eq_comm]

/-- For odd `n`, `dihedralCocycleHom n M` is surjective onto
`Multiplicative (H²(DihedralGroup n, M))`. -/
theorem surjective_dihedralCocycleHom {n : ℕ} (hn : Odd n) (M : Type) [CommGroup M] :
    Function.Surjective (dihedralCocycleHom n M) := fun ξ ↦ by
  obtain ⟨α, hα⟩ := FactorSet.exists_cohomologyClass_eq (G := DihedralGroup n) (M := M) ξ.toAdd
  obtain ⟨b, hb⟩ := exists_dihedralCocycle_cohomologyClass_eq hn α
  exact ⟨b, by rw [dihedralCocycleHom_apply, ← hb, hα, ofAdd_toAdd]⟩

/-- **Exact Schur multiplier of odd-order dihedral groups.** For every commutative semiring `k` and
every odd natural number `n`, the Schur multiplier `H²(D_n, kˣ)` (written multiplicatively) is
canonically isomorphic to `kˣ ⧸ (kˣ)²`. -/
noncomputable def dihedralSchurMultiplierEquiv (k : Type) [CommSemiring k] {n : ℕ} (hn : Odd n) :
    Multiplicative (schurMultiplier k (DihedralGroup n)) ≃*
      kˣ ⧸ (powMonoidHom (α := kˣ) 2).range :=
  ((QuotientGroup.quotientMulEquivOfEq (ker_dihedralCocycleHom n kˣ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (dihedralCocycleHom n kˣ)
      (surjective_dihedralCocycleHom hn kˣ))).symm

@[simp] theorem dihedralSchurMultiplierEquiv_symm_mk (k : Type) [CommSemiring k] {n : ℕ}
    (hn : Odd n) (u : kˣ) :
    (dihedralSchurMultiplierEquiv k hn).symm (QuotientGroup.mk u) =
      Multiplicative.ofAdd ((dihedralCocycle n u).cohomologyClass :
        schurMultiplier k (DihedralGroup n)) := (rfl)

@[simp] theorem dihedralSchurMultiplierEquiv_dihedralCocycle (k : Type) [CommSemiring k] {n : ℕ}
    (hn : Odd n) (u : kˣ) :
    dihedralSchurMultiplierEquiv k hn
      (Multiplicative.ofAdd ((dihedralCocycle n u).cohomologyClass :
        schurMultiplier k (DihedralGroup n))) = QuotientGroup.mk u :=
  (dihedralSchurMultiplierEquiv k hn).apply_symm_apply (QuotientGroup.mk u)

/-- If every unit of a commutative semiring `k` is a square, then `schurMultiplier k
(DihedralGroup n)` is a subsingleton for every odd `n`. -/
theorem subsingleton_schurMultiplier_dihedral_of_forall_isSquare (k : Type) [CommSemiring k]
    (hsq : ∀ u : kˣ, ∃ y : kˣ, y ^ 2 = u) {n : ℕ} (hn : Odd n) :
    Subsingleton (schurMultiplier k (DihedralGroup n)) := by
  have htop : (powMonoidHom (α := kˣ) 2).range = ⊤ := eq_top_iff.mpr fun u _ ↦ hsq u
  have : Subsingleton (kˣ ⧸ (powMonoidHom (α := kˣ) 2).range) :=
    ⟨fun x y ↦ QuotientGroup.induction_on x fun _ ↦ QuotientGroup.induction_on y fun _ ↦
      QuotientGroup.eq.mpr (htop ▸ Subgroup.mem_top _)⟩
  exact ⟨fun ξ₁ ξ₂ ↦ Multiplicative.ofAdd.injective
    ((dihedralSchurMultiplierEquiv k hn).injective (Subsingleton.elim _ _))⟩

/-- Over an algebraically closed field `k`, `schurMultiplier k (DihedralGroup n)` is trivial for
every odd `n`. -/
theorem subsingleton_schurMultiplier_dihedral_of_isAlgClosed (k : Type) [Field k] [IsAlgClosed k]
    {n : ℕ} (hn : Odd n) :
    Subsingleton (schurMultiplier k (DihedralGroup n)) := by
  refine subsingleton_schurMultiplier_dihedral_of_forall_isSquare k (fun u ↦ ?_) hn
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (u : k) (by decide : 0 < 2)
  exact ⟨Units.mk0 r fun hz ↦ u.ne_zero (by simpa [hz] using hr.symm),
    Units.ext (by simpa using hr)⟩

/-- Over a finite field `k` of characteristic `2`, `schurMultiplier k (DihedralGroup n)` is trivial
for every odd `n`. -/
theorem subsingleton_schurMultiplier_dihedral_of_char_two (k : Type) [Field k] [Finite k]
    [CharP k 2] {n : ℕ} (hn : Odd n) :
    Subsingleton (schurMultiplier k (DihedralGroup n)) := by
  refine subsingleton_schurMultiplier_dihedral_of_forall_isSquare k (fun u ↦ ?_) hn
  have hinj : Function.Injective (powMonoidHom (α := kˣ) 2) := fun a b hab ↦ by
    have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
    have hsq : (a : k) ^ 2 = (b : k) ^ 2 := by
      simpa [powMonoidHom_apply] using congrArg Units.val hab
    have h0 : ((a : k) - (b : k)) ^ 2 = 0 := by
      calc ((a : k) - (b : k)) ^ 2
          = (a : k) ^ 2 - (2 : k) * ((a : k) * (b : k)) + (b : k) ^ 2 := by ring
        _ = (b : k) ^ 2 + (b : k) ^ 2 := by rw [h2, zero_mul, sub_zero, hsq]
        _ = (2 : k) * (b : k) ^ 2 := by ring
        _ = 0 := by rw [h2, zero_mul]
    exact Units.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0))
  exact Finite.surjective_of_injective hinj u

private theorem two_ne_zero_of_odd_card (Fq : Type) [Field Fq] [Fintype Fq]
    (hq : Odd (Fintype.card Fq)) : (2 : Fq) ≠ 0 := fun h2 ↦ by
  have hord : addOrderOf (1 : Fq) = 2 :=
    addOrderOf_eq_prime (by simpa [two_nsmul, one_add_one_eq_two] using h2) one_ne_zero
  exact Nat.not_even_iff_odd.mpr hq (even_iff_two_dvd.mpr (hord ▸ addOrderOf_dvd_card))

private theorem natCard_units_quotient_squares_eq_two (Fq : Type) [Field Fq] [Fintype Fq]
    (hq : Odd (Fintype.card Fq)) :
    Nat.card (Fqˣ ⧸ (powMonoidHom (α := Fqˣ) 2).range) = 2 := by
  classical
  let sqHom : Fqˣ →* Fqˣ := powMonoidHom 2
  have hneg_ne : (-1 : Fqˣ) ≠ 1 := fun h ↦ two_ne_zero_of_odd_card Fq hq <| by
    have hv : (-1 : Fq) = 1 := congrArg Units.val h
    have : (1 : Fq) + 1 = 0 := calc (1 : Fq) + 1 = 1 + -1 := by rw [hv]
      _ = 0 := add_neg_cancel (1 : Fq)
    simpa [one_add_one_eq_two] using this
  have hker_set : (sqHom.ker : Set Fqˣ) = {1, -1} := by
    ext u
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff,
      sqHom, powMonoidHom_apply]
    refine ⟨fun hu ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
    rcases sq_eq_one_iff.mp (by simpa using congrArg Units.val hu : (u : Fq) ^ 2 = 1) with h1 | h1
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext h1)
  have hker_card : Nat.card sqHom.ker = 2 := by
    change Nat.card (sqHom.ker : Set Fqˣ) = 2
    rw [hker_set, Nat.card_coe_set_eq, Set.ncard_pair hneg_ne.symm]
  have heq : Nat.card sqHom.range * 2 = Nat.card sqHom.range * Nat.card (Fqˣ ⧸ sqHom.range) :=
    calc Nat.card sqHom.range * 2 = Nat.card (Fqˣ ⧸ sqHom.ker) * Nat.card sqHom.ker := by
          rw [hker_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv]
      _ = Nat.card Fqˣ := Subgroup.index_mul_card sqHom.ker
      _ = Nat.card sqHom.range * Nat.card (Fqˣ ⧸ sqHom.range) := by
          rw [mul_comm]; exact (Subgroup.index_mul_card sqHom.range).symm
  exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos heq).symm

/-- **Cardinality of the Schur multiplier of an odd dihedral group over an odd finite field.**
For every finite field `Fq` of odd cardinality and every odd `n`, `H²(D_n, Fqˣ)` has cardinality
`2`. -/
theorem natCard_schurMultiplier_dihedral_of_odd_card (Fq : Type) [Field Fq] [Fintype Fq]
    (hq : Odd (Fintype.card Fq)) {n : ℕ} (hn : Odd n) :
    Nat.card (schurMultiplier Fq (DihedralGroup n)) = 2 :=
  (Nat.card_congr
    (Multiplicative.ofAdd.trans (dihedralSchurMultiplierEquiv Fq hn).toEquiv)).trans
      (natCard_units_quotient_squares_eq_two Fq hq)

/-- **Explicit identification `H²(D_n, Fqˣ) ≃+ ZMod 2`** for every finite field `Fq` of odd
cardinality and every odd `n`. -/
noncomputable def dihedralSchurMultiplierEquivZModTwo (Fq : Type) [Field Fq] [Fintype Fq]
    (hq : Odd (Fintype.card Fq)) {n : ℕ} (hn : Odd n) :
    schurMultiplier Fq (DihedralGroup n) ≃+ ZMod 2 := by
  classical
  have hex : ∃ a : schurMultiplier Fq (DihedralGroup n), a ≠ 0 ∧
      ∀ x : schurMultiplier Fq (DihedralGroup n), x = 0 ∨ x = a := by
    obtain ⟨a, ha0, ha⟩ := (Nat.card_eq_two_iff' (0 : schurMultiplier Fq (DihedralGroup n))).mp
      (natCard_schurMultiplier_dihedral_of_odd_card Fq hq hn)
    exact ⟨a, ha0, fun x ↦ if hx : x = 0 then Or.inl hx else Or.inr (ha x hx)⟩
  let a := hex.choose
  have ha0 : a ≠ 0 := hex.choose_spec.1
  have hall : ∀ x : schurMultiplier Fq (DihedralGroup n), x = 0 ∨ x = a := hex.choose_spec.2
  have haa : a + a = 0 := (hall (a + a)).resolve_right fun h ↦
    ha0 (by simpa using congrArg (· - a) h)
  refine
    { toFun x := if x = 0 then 0 else 1
      invFun z := if z = 0 then 0 else a
      left_inv x := by rcases hall x with rfl | rfl <;> [simp; simp [ha0]]
      right_inv z := by
        have h2 : z = 0 ∨ z = 1 := by revert z; decide
        rcases h2 with rfl | rfl <;> [simp; simp [ha0]]
      map_add' x y := by
        rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
        · simp
        · simp [ha0]
        · simp [ha0]
        · simp only [haa, ↓reduceIte, ha0]; decide }

end DihedralCohomology

/-! ### Section 3: The Central Extension `DihedralCentralExt n r` and Universal PGL Lifting -/

section DihedralCentralExtension

attribute [local instance] trivialMulDistribMulAction

/-- The canonical central $2$-cocycle of `DihedralGroup n` valued in `Multiplicative (ZMod (2 ^ r))`
whose extension is $\widetilde{D_n}^r = \langle a, b \mid a^n = 1, b^{2^{r+1}} = 1,
b a b^{-1} = a^{-1} \rangle$. -/
def dihedralCentralCocycle (n r : ℕ) :
    FactorSet (DihedralGroup n) (Multiplicative (ZMod (2 ^ r))) :=
  dihedralCocycle n (Multiplicative.ofAdd (1 : ZMod (2 ^ r)))

/-- Definitional unfolding of `TauCeti.dihedralCentralCocycle`. -/
theorem dihedralCentralCocycle_def (n r : ℕ) :
    dihedralCentralCocycle n r =
      dihedralCocycle n (Multiplicative.ofAdd (1 : ZMod (2 ^ r))) := (rfl)

/-- The **central dihedral cover** $\widetilde{D_n}^r$ of `DihedralGroup n` by
`Multiplicative (ZMod (2 ^ r))`, constructed as `(dihedralCentralCocycle n r).Extension`. -/
abbrev DihedralCentralExt (n r : ℕ) : Type := (dihedralCentralCocycle n r).Extension

/-- Cardinality of `DihedralCentralExt n r` is `n * 2 ^ (r + 1)` (with `0` when `n = 0`). -/
theorem natCard_dihedralCentralExt (n r : ℕ) :
    Nat.card (DihedralCentralExt n r) = n * 2 ^ (r + 1) := by
  rw [Nat.card_congr (FactorSet.Extension.equivProd (dihedralCentralCocycle n r)),
    Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, DihedralGroup.nat_card]
  ring

namespace DihedralCentralExt

/-- The canonical rotation generator `a = ⟨1, r 1⟩` of `DihedralCentralExt n r`. -/
def rotGen (n r : ℕ) : DihedralCentralExt n r :=
  (dihedralCentralCocycle n r).canonicalSection (.r 1)

theorem rotGen_def (n r : ℕ) :
    rotGen n r = (dihedralCentralCocycle n r).canonicalSection (.r 1) := (rfl)

@[simp, grind =] theorem rotGen_left (n r : ℕ) : (rotGen n r).left = 1 := by simp [rotGen_def]

@[simp, grind =] theorem rotGen_right (n r : ℕ) : (rotGen n r).right = .r 1 := by simp [rotGen_def]

/-- The canonical reflection generator `b = ⟨1, sr 0⟩` of `DihedralCentralExt n r`. -/
def refGen (n r : ℕ) : DihedralCentralExt n r :=
  (dihedralCentralCocycle n r).canonicalSection (.sr 0)

theorem refGen_def (n r : ℕ) :
    refGen n r = (dihedralCentralCocycle n r).canonicalSection (.sr 0) := (rfl)

@[simp, grind =] theorem refGen_left (n r : ℕ) : (refGen n r).left = 1 := by simp [refGen_def]

@[simp, grind =] theorem refGen_right (n r : ℕ) : (refGen n r).right = .sr 0 := by simp [refGen_def]

/-- The canonical central kernel generator `z = inl (ofAdd 1)` of `DihedralCentralExt n r`. -/
def centralGen (n r : ℕ) : DihedralCentralExt n r :=
  FactorSet.inl (dihedralCentralCocycle n r) (Multiplicative.ofAdd (1 : ZMod (2 ^ r)))

theorem centralGen_def (n r : ℕ) :
    centralGen n r =
      FactorSet.inl (dihedralCentralCocycle n r) (Multiplicative.ofAdd (1 : ZMod (2 ^ r))) := (rfl)

@[simp, grind =] theorem centralGen_left (n r : ℕ) :
    (centralGen n r).left = Multiplicative.ofAdd (1 : ZMod (2 ^ r)) := by simp [centralGen_def]

@[simp, grind =] theorem centralGen_right (n r : ℕ) : (centralGen n r).right = 1 := by
  simp [centralGen_def]

/-- Powers of the rotation generator `rotGen n r` are `⟨1, r k⟩`. -/
theorem rotGen_pow (n r k : ℕ) : rotGen n r ^ k = ⟨1, .r (k : ZMod n)⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]; ext
    · simp [rotGen_def, dihedralCentralCocycle_def, trivialMulDistribMulAction_smul]
    · simp [rotGen_def]

/-- The rotation generator satisfies `(rotGen n r) ^ n = 1`. -/
@[simp] theorem rotGen_pow_eq_one (n r : ℕ) : rotGen n r ^ n = 1 := by
  rw [rotGen_pow]; ext <;> simp

/-- The square of the reflection generator is the central generator: `refGen ^ 2 = centralGen`. -/
@[simp] theorem refGen_sq (n r : ℕ) : refGen n r ^ 2 = centralGen n r := by
  rw [sq]; ext
  · simp [refGen_def, centralGen_def, dihedralCentralCocycle_def, trivialMulDistribMulAction_smul]
  · simp [refGen_def, centralGen_def]

/-- Powers of `centralGen n r` equal `inl (ofAdd k)`. -/
theorem centralGen_pow (n r k : ℕ) :
    centralGen n r ^ k =
      FactorSet.inl (dihedralCentralCocycle n r) (Multiplicative.ofAdd (k : ZMod (2 ^ r))) := by
  rw [centralGen_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

/-- The central generator has `(centralGen n r) ^ (2 ^ r) = 1`. -/
@[simp] theorem centralGen_pow_eq_one (n r : ℕ) : centralGen n r ^ (2 ^ r) = 1 := by
  rw [centralGen_pow]; simp

/-- The reflection generator satisfies `(refGen n r) ^ (2 ^ (r + 1)) = 1`. -/
@[simp] theorem refGen_pow_eq_one (n r : ℕ) : refGen n r ^ (2 ^ (r + 1)) = 1 := by
  rw [pow_succ', pow_mul, refGen_sq, centralGen_pow_eq_one]

/-- Dihedral conjugation relation in `DihedralCentralExt n r`: `b a b⁻¹ = a⁻¹`. -/
@[simp] theorem refGen_mul_rotGen_mul_refGen_inv (n r : ℕ) :
    refGen n r * rotGen n r * (refGen n r)⁻¹ = (rotGen n r)⁻¹ := by
  ext
  · simp [refGen_def, rotGen_def, dihedralCentralCocycle_def, trivialMulDistribMulAction_smul]
  · simp [refGen_def, rotGen_def]

/-- The order of `rotGen n r` is `n`. -/
@[simp] theorem orderOf_rotGen (n r : ℕ) : orderOf (rotGen n r) = n := by
  have hiff (k : ℕ) : rotGen n r ^ k = 1 ↔ (.r 1 : DihedralGroup n) ^ k = 1 := by
    rw [rotGen_pow, DihedralGroup.r_one_pow, FactorSet.Extension.ext_iff]; simp
  by_cases hn : n = 0
  · subst hn; rw [orderOf_eq_zero_iff']; intro k hk hpow
    have h := (hiff k).mp hpow
    rw [DihedralGroup.r_one_pow, DihedralGroup.one_def] at h
    injection h with hz; exact hk.ne' (by simpa using hz)
  · apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (rotGen_pow_eq_one n r))
    have hdvd := orderOf_dvd_of_pow_eq_one ((hiff _).mp (pow_orderOf_eq_one (rotGen n r)))
    rwa [DihedralGroup.orderOf_r_one] at hdvd

/-- The order of `centralGen n r` is `2 ^ r`. -/
@[simp] theorem orderOf_centralGen (n r : ℕ) : orderOf (centralGen n r) = 2 ^ r := by
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (centralGen_pow_eq_one n r))
  have hpow : centralGen n r ^ orderOf (centralGen n r) = 1 := pow_orderOf_eq_one _
  rw [centralGen_pow, ← map_one (FactorSet.inl (dihedralCentralCocycle n r))] at hpow
  exact (ZMod.natCast_eq_zero_iff _ _).mp
    (Multiplicative.ofAdd.injective (FactorSet.inl_injective _ hpow))

/-- The order of `refGen n r` is `2 ^ (r + 1)`. -/
@[simp] theorem orderOf_refGen (n r : ℕ) : orderOf (refGen n r) = 2 ^ (r + 1) := by
  have hdvd : orderOf (refGen n r) ∣ 2 ^ (r + 1) :=
    orderOf_dvd_of_pow_eq_one (refGen_pow_eq_one n r)
  have hne1 : orderOf (refGen n r) ≠ 1 := fun h1 ↦ by
    have hr := congrArg FactorSet.Extension.right (orderOf_eq_one_iff.mp h1)
    rw [refGen_right, FactorSet.Extension.one_right, DihedralGroup.one_def] at hr; cases hr
  obtain ⟨k, hk, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ hne1 (by simpa [h0] using hord)
  have hcent_pow : centralGen n r ^ (2 ^ (k - 1)) = 1 := by
    rw [← refGen_sq, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hk_pos, ← hord, pow_orderOf_eq_one]
  have hdvd_cent : 2 ^ r ∣ 2 ^ (k - 1) := by
    rw [← orderOf_centralGen n r]; exact orderOf_dvd_of_pow_eq_one hcent_pow
  have hle : r ≤ k - 1 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd_cent
  rw [hord, show k = r + 1 by omega]

/-- The orientation sign homomorphism `DihedralCentralExt n r →* Multiplicative (ZMod 2)` sending
rotations to `1` and reflections to `ofAdd 1`. -/
def signHom (n r : ℕ) : DihedralCentralExt n r →* Multiplicative (ZMod 2) where
  toFun x := match x.right with | .r _ => 1 | .sr _ => Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := rfl
  map_mul' x y := by
    rcases x with ⟨a, g⟩; rcases y with ⟨b, h⟩; cases g <;> cases h <;> simp +decide

@[simp] theorem signHom_apply_r (n r : ℕ) (z : Multiplicative (ZMod (2 ^ r))) (i : ZMod n) :
    signHom n r ⟨z, .r i⟩ = 1 := (rfl)

@[simp] theorem signHom_apply_sr (n r : ℕ) (z : Multiplicative (ZMod (2 ^ r))) (i : ZMod n) :
    signHom n r ⟨z, .sr i⟩ = Multiplicative.ofAdd (1 : ZMod 2) := (rfl)

/-- The **index-`2` abelian normal rotation subgroup** of `DihedralCentralExt n r`, consisting of
all elements whose projection to `DihedralGroup n` is a rotation. -/
def rotSubgroup (n r : ℕ) : Subgroup (DihedralCentralExt n r) := (signHom n r).ker

theorem rotSubgroup_def (n r : ℕ) : rotSubgroup n r = (signHom n r).ker := (rfl)

instance instNormalRotSubgroup (n r : ℕ) : (rotSubgroup n r).Normal := (signHom n r).normal_ker

/-- Membership in `rotSubgroup n r` holds iff the dihedral projection is a rotation `r i`. -/
theorem mem_rotSubgroup_iff (n r : ℕ) (x : DihedralCentralExt n r) :
    x ∈ rotSubgroup n r ↔ ∃ i : ZMod n, x.right = .r i := by
  rcases x with ⟨z, g⟩
  cases g with
  | r i => simp [rotSubgroup_def, MonoidHom.mem_ker]
  | sr i =>
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    simp [rotSubgroup_def, MonoidHom.mem_ker, hne]

/-- The rotation subgroup `rotSubgroup n r` is commutative. -/
instance instIsMulCommutativeRotSubgroup (n r : ℕ) : IsMulCommutative (rotSubgroup n r) := by
  refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
  obtain ⟨i, hi⟩ := (mem_rotSubgroup_iff n r x.1).mp x.2
  obtain ⟨j, hj⟩ := (mem_rotSubgroup_iff n r y.1).mp y.2
  rcases x with ⟨⟨a, g⟩, hx⟩; rcases y with ⟨⟨b, h⟩, hy⟩
  dsimp only at hi hj; subst hi; subst hj
  ext
  · simp [dihedralCentralCocycle_def, trivialMulDistribMulAction_smul, mul_comm]
  · simp [add_comm]

/-- The rotation subgroup `rotSubgroup n r` has index `2` in `DihedralCentralExt n r`. -/
@[simp] theorem index_rotSubgroup (n r : ℕ) : (rotSubgroup n r).index = 2 := by
  have hsurj : Function.Surjective (signHom n r) := fun y ↦ by
    have hz : y.toAdd = 0 ∨ y.toAdd = 1 := by revert y; decide
    rcases hz with h | h
    · exact ⟨1, by rw [map_one]; exact (Multiplicative.toAdd.injective h).symm⟩
    · refine ⟨refGen n r, ?_⟩
      have hy : y = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h
      have href : refGen n r = ⟨1, .sr 0⟩ := by ext <;> simp
      rw [hy, href, signHom_apply_sr]
  rw [Subgroup.index, rotSubgroup_def,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (signHom n r) hsurj).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Canonical isomorphism `rotSubgroup n r ≃* Multiplicative (ZMod n) × Multiplicative
(ZMod (2 ^ r))`. -/
def rotSubgroupEquiv (n r : ℕ) :
    rotSubgroup n r ≃* Multiplicative (ZMod n) × Multiplicative (ZMod (2 ^ r)) where
  toFun x := (Multiplicative.ofAdd (match x.1.right with | .r i => i | .sr i => i), x.1.left)
  invFun p := ⟨⟨p.2, .r p.1.toAdd⟩, (mem_rotSubgroup_iff n r _).mpr ⟨p.1.toAdd, rfl⟩⟩
  left_inv x := by
    obtain ⟨i, hi⟩ := (mem_rotSubgroup_iff n r x.1).mp x.2
    rcases x with ⟨⟨z, g⟩, hx⟩; dsimp only at hi; subst hi; rfl
  right_inv _ := rfl
  map_mul' x y := by
    obtain ⟨i, hi⟩ := (mem_rotSubgroup_iff n r x.1).mp x.2
    obtain ⟨j, hj⟩ := (mem_rotSubgroup_iff n r y.1).mp y.2
    rcases x with ⟨⟨z₁, g₁⟩, hx⟩; rcases y with ⟨⟨z₂, g₂⟩, hy⟩
    dsimp only at hi hj; subst hi; subst hj
    ext <;> simp [dihedralCentralCocycle_def, trivialMulDistribMulAction_smul]

@[simp] theorem rotSubgroupEquiv_symm_apply (n r : ℕ) (i : Multiplicative (ZMod n))
    (z : Multiplicative (ZMod (2 ^ r))) :
    ((rotSubgroupEquiv n r).symm (i, z) : DihedralCentralExt n r) = ⟨z, .r i.toAdd⟩ := (rfl)

end DihedralCentralExt

private def zmodPowHom {M : Type*} [CommGroup M] (m : ℕ) [NeZero m] (w : M) (hw : w ^ m = 1) :
    Multiplicative (ZMod m) →* M where
  toFun z := w ^ z.toAdd.val
  map_one' := by simp
  map_mul' z₁ z₂ := by
    have hmod (k : ℕ) : w ^ k = w ^ (k % m) := by
      conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, hw, one_pow, one_mul]
    simp only [toAdd_mul, ZMod.val_add, ← hmod, pow_add]

private theorem zmodPowHom_ofAdd_one {M : Type*} [CommGroup M] (m : ℕ) [NeZero m] (w : M)
    (hw : w ^ m = 1) :
    zmodPowHom m w hw (Multiplicative.ofAdd (1 : ZMod m)) = w := by
  dsimp only [zmodPowHom, MonoidHom.coe_mk, OneHom.coe_mk]
  by_cases hm : m = 1
  · subst hm; have hw1 : w = 1 := by simpa using hw
    rw [toAdd_ofAdd, hw1, one_pow]
  · have : Fact (1 < m) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne m, hm⟩⟩
    rw [toAdd_ofAdd, ZMod.val_one, pow_one]

/-- **General unit criterion for surjective character transgression of `dihedralCentralCocycle`.**
For any commutative semiring `k` and odd `n`, if every unit `u : kˣ` is congruent modulo squares
to a `2 ^ r`-th root of unity in `kˣ`, then the character transgression of
`dihedralCentralCocycle n r` onto `schurMultiplier k (DihedralGroup n)` is surjective. -/
theorem surjective_characterTransgression_dihedralCentralCocycle_of_exists_root
    (k : Type) [CommSemiring k] {n r : ℕ} (hn : Odd n)
    (hroot : ∀ u : kˣ, ∃ w : kˣ, w ^ (2 ^ r) = 1 ∧ ∃ y : kˣ, u = y ^ 2 * w) :
    Function.Surjective ((dihedralCentralCocycle n r).characterTransgression (A := kˣ)) := by
  intro ξ
  obtain ⟨α, hα⟩ := FactorSet.exists_cohomologyClass_eq (G := DihedralGroup n) (M := kˣ) ξ
  obtain ⟨u, hu⟩ := exists_dihedralCocycle_cohomologyClass_eq hn α
  obtain ⟨w, hw, y, hy⟩ := hroot u
  let χ : Multiplicative (ZMod (2 ^ r)) →* kˣ := zmodPowHom (2 ^ r) w hw
  have hχ_mem : χ ∈ equivariantCharacterSubgroup (DihedralGroup n)
      (Multiplicative (ZMod (2 ^ r))) kˣ := by
    rw [mem_equivariantCharacterSubgroup]; intro g a; simp [trivialMulDistribMulAction_smul]
  refine ⟨Additive.ofMul ⟨χ, hχ_mem⟩, ?_⟩
  rw [FactorSet.characterTransgression_apply, toMul_ofMul, dihedralCentralCocycle_def,
    dihedralCocycle_map, equivariantCharacterEquiv_apply]
  change (dihedralCocycle n (χ (Multiplicative.ofAdd 1))).cohomologyClass = ξ
  rw [zmodPowHom_ofAdd_one, ← hα, hu]
  exact ((dihedralCocycle_cohomologyClass_eq_iff n u w).mpr ⟨y, hy⟩).symm

/-- **Surjective character transgression over odd finite fields.** For any finite field `Fq` of odd
cardinality, odd `n`, and `r : ℕ` with `2 ^ r ∥ |Fq| - 1` (`2 ^ r ∣ |Fq| - 1` and
`¬ 2 ^ (r + 1) ∣ |Fq| - 1`), the character transgression of `dihedralCentralCocycle n r` onto
`schurMultiplier Fq (DihedralGroup n)` is surjective. -/
theorem surjective_characterTransgression_dihedralCentralCocycle
    (Fq : Type) [Field Fq] [Fintype Fq] (hq : Odd (Fintype.card Fq))
    {n r : ℕ} (hn : Odd n)
    (hdvd : 2 ^ r ∣ Fintype.card Fq - 1) (hndvd : ¬ 2 ^ (r + 1) ∣ Fintype.card Fq - 1) :
    Function.Surjective ((dihedralCentralCocycle n r).characterTransgression (A := Fqˣ)) := by
  classical
  refine surjective_characterTransgression_dihedralCentralCocycle_of_exists_root Fq hn fun u ↦ ?_
  have hcard_units : Fintype.card Fqˣ = Fintype.card Fq - 1 := Fintype.card_units Fq
  obtain ⟨m, hm⟩ := hdvd
  have hm_odd : Odd m := Nat.not_even_iff_odd.mp fun hev ↦ by
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hev; exact hndvd ⟨t, by rw [hm, ht, pow_succ]; ring⟩
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by
    obtain ⟨k, hk⟩ := hq; exact hndvd ⟨k, by subst h0; omega⟩
  obtain ⟨g, hg_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fqˣ)
  have hg_ord' : orderOf g = 2 ^ r * m := by
    rw [hg_ord, Nat.card_eq_fintype_card, hcard_units, hm]
  let w : Fqˣ := g ^ m
  have hw_pow : w ^ (2 ^ r) = 1 := by
    dsimp only [w]; rw [← pow_mul, mul_comm m, ← hg_ord', pow_orderOf_eq_one]
  have hw_nonsq : w ∉ (powMonoidHom (α := Fqˣ) 2).range := by
    rintro ⟨y, hy⟩; rw [powMonoidHom_apply] at hy
    have hhalf : 2 * (2 ^ (r - 1) * m) = 2 ^ r * m := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr_pos]
    have hg1 : g ^ (m * (2 ^ (r - 1) * m)) = 1 := by
      have : w ^ (2 ^ (r - 1) * m) = 1 := by
        rw [← hy, ← pow_mul, hhalf, ← hm, ← hcard_units, pow_card_eq_one]
      simpa [w, pow_mul] using this
    have hdvd_ord : 2 ^ r * m ∣ m * (2 ^ (r - 1) * m) := hg_ord' ▸ orderOf_dvd_of_pow_eq_one hg1
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ Nat.not_odd_zero (h0 ▸ hm_odd)
    have hpos_fac : 0 < 2 ^ (r - 1) * m := by positivity
    rw [← hhalf, show m * (2 ^ (r - 1) * m) = (2 ^ (r - 1) * m) * m by ring, mul_comm 2] at hdvd_ord
    exact Nat.not_even_iff_odd.mpr hm_odd
      (even_iff_two_dvd.mpr ((Nat.mul_dvd_mul_iff_left hpos_fac).mp hdvd_ord))
  have hmk_ne : (QuotientGroup.mk w : Fqˣ ⧸ (powMonoidHom (α := Fqˣ) 2).range) ≠ 1 :=
    fun h1 ↦ hw_nonsq ((QuotientGroup.eq_one_iff w).mp h1)
  obtain ⟨_, _, hauniq⟩ :=
    (Nat.card_eq_two_iff' (1 : Fqˣ ⧸ (powMonoidHom (α := Fqˣ) 2).range)).mp
      (natCard_units_quotient_squares_eq_two Fq hq)
  by_cases hu1 : (QuotientGroup.mk u : Fqˣ ⧸ (powMonoidHom (α := Fqˣ) 2).range) = 1
  · obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff u).mp hu1
    exact ⟨1, one_pow _, y, by simpa [powMonoidHom_apply] using hy.symm⟩
  · have huw : (QuotientGroup.mk u : Fqˣ ⧸ (powMonoidHom (α := Fqˣ) 2).range) =
        QuotientGroup.mk w := (hauniq _ hu1).trans (hauniq _ hmk_ne).symm
    obtain ⟨y, hy⟩ := QuotientGroup.eq.mp huw.symm
    rw [powMonoidHom_apply] at hy
    exact ⟨w, hw_pow, y, by rw [hy, mul_comm, mul_inv_cancel_left]⟩

/-- **Universal $\mathrm{PGL}$ lifting for odd dihedral groups over odd finite fields.** Every
projective matrix representation `q : DihedralGroup n →* PGL(ι, Fq)` over an odd finite field `Fq`
with `2 ^ r ∥ |Fq| - 1` lifts to an ordinary linear representation `ρ : DihedralCentralExt n r →*
GL ι Fq` commuting with projectivization. -/
theorem exists_lift_pgl_dihedralCentralExt
    (Fq : Type) [Field Fq] [Fintype Fq] (hq : Odd (Fintype.card Fq))
    {n r : ℕ} (hn : Odd n)
    (hdvd : 2 ^ r ∣ Fintype.card Fq - 1) (hndvd : ¬ 2 ^ (r + 1) ∣ Fintype.card Fq - 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : DihedralGroup n →* PGL(ι, Fq)) :
    ∃ ρ : DihedralCentralExt n r →* GL ι Fq,
      Matrix.ProjGenLinGroup.mk.comp ρ =
        q.comp (FactorSet.rightHom (dihedralCentralCocycle n r)) :=
  q.exists_lift_pgl_of_characterTransgression_surjective (dihedralCentralCocycle n r)
    (surjective_characterTransgression_dihedralCentralCocycle Fq hq hn hdvd hndvd)

end DihedralCentralExtension

/-! ### Section 4: Index-2 Degree Bound and Representations of `DihedralCentralExt` -/

section IndexTwoDegreeBound

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

private theorem index_two_coset_dichotomy {H : Subgroup G} (hH : H.index = 2) {g : G} (hg : g ∉ H) :
    ∀ x : G, x ∈ H ∨ g⁻¹ * x ∈ H := by
  obtain ⟨a, _, ha_dich⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.mp hH
  have hga : g⁻¹ * a⁻¹ ∈ H := by
    simpa [mul_inv_rev] using H.inv_mem ((ha_dich g).resolve_right hg)
  intro x
  rcases ha_dich x with hax | hx
  · exact Or.inr (by simpa [mul_assoc] using H.mul_mem hga hax)
  · exact Or.inl hx

/-- Given a subgroup `H` of index `2`, an element `g ∉ H`, and an `H`-eigenvector `v` of a
representation `ρ : Representation k G V`, the span of `{v, ρ g v}` is a `G`-invariant
subrepresentation of `ρ` of dimension at most `2`. -/
def indexTwoSpanSubrep (ρ : Representation k G V) {H : Subgroup G} (hH : H.index = 2) {g : G}
    (hg : g ∉ H) {v : V} {χ : H → k} (hv : ∀ h : H, ρ h v = χ h • v) :
    Subrepresentation ρ where
  toSubmodule := Submodule.span k ({v, ρ g v} : Set V)
  apply_mem_toSubmodule x w hw := by
    have hdich := index_two_coset_dichotomy hH hg
    have hv_mem : v ∈ Submodule.span k ({v, ρ g v} : Set V) :=
      Submodule.subset_span (Set.mem_insert v _)
    have hgv_mem : ρ g v ∈ Submodule.span k ({v, ρ g v} : Set V) :=
      Submodule.subset_span (Set.mem_insert_of_mem v (Set.mem_singleton _))
    have hmap_v (y : G) : ρ y v ∈ Submodule.span k ({v, ρ g v} : Set V) := by
      rcases hdich y with hy | hgy
      · rw [hv ⟨y, hy⟩]; exact Submodule.smul_mem _ _ hv_mem
      · rw [show y = g * (g⁻¹ * y) from (mul_inv_cancel_left g y).symm, map_mul,
          mul_apply_eq_comp, hv ⟨g⁻¹ * y, hgy⟩, map_smul]
        exact Submodule.smul_mem _ _ hgv_mem
    have hle : Submodule.span k ({v, ρ g v} : Set V) ≤
        (Submodule.span k ({v, ρ g v} : Set V)).comap (ρ x) := by
      rw [Submodule.span_le]
      rintro u (rfl | rfl)
      · exact Submodule.mem_comap.mpr (hmap_v x)
      · rw [SetLike.mem_coe, Submodule.mem_comap, ← mul_apply_eq_comp, ← map_mul]
        exact hmap_v (x * g)
    exact hle hw

@[simp] theorem indexTwoSpanSubrep_toSubmodule (ρ : Representation k G V) {H : Subgroup G}
    (hH : H.index = 2) {g : G} (hg : g ∉ H) {v : V} {χ : H → k} (hv : ∀ h : H, ρ h v = χ h • v) :
    (indexTwoSpanSubrep ρ hH hg hv).toSubmodule = Submodule.span k ({v, ρ g v} : Set V) := (rfl)

/-- The subrepresentation `indexTwoSpanSubrep` has `Module.finrank` at most `2`. -/
theorem finrank_indexTwoSpanSubrep_le_two (ρ : Representation k G V) {H : Subgroup G}
    (hH : H.index = 2) {g : G} (hg : g ∉ H) {v : V} {χ : H → k}
    (hv : ∀ h : H, ρ h v = χ h • v) :
    Module.finrank k (indexTwoSpanSubrep ρ hH hg hv).toSubmodule ≤ 2 := by
  classical
  rw [indexTwoSpanSubrep_toSubmodule]
  exact (finrank_span_le_card (R := k) ({v, ρ g v} : Set V)).trans
    (by simpa using Finset.card_le_two (a := v) (b := ρ g v))

/-- **Index-`2` representation degree bound (eigenvector form).** Over any field `k`, if `H ≤ G` has
index `2` and an irreducible representation `ρ : Representation k G V` possesses a nonzero
`H`-eigenvector, then `Module.finrank k V ≤ 2`. -/
theorem finrank_le_two_of_isIrreducible_of_exists_eigenvector (ρ : Representation k G V)
    [ρ.IsIrreducible] {H : Subgroup G} (hH : H.index = 2)
    (heig : ∃ (v : V) (χ : H → k), v ≠ 0 ∧ ∀ h : H, ρ h v = χ h • v) :
    Module.finrank k V ≤ 2 := by
  obtain ⟨g, hg, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.mp hH
  obtain ⟨v, χ, hv0, hv⟩ := heig
  let W : Subrepresentation ρ := indexTwoSpanSubrep ρ hH hg hv
  have hW_ne_bot : W ≠ ⊥ := fun hbot ↦ by
    have hv_bot : v ∈ (⊥ : Subrepresentation ρ).toSubmodule :=
      hbot ▸ Submodule.subset_span (Set.mem_insert v _)
    exact hv0 ((Submodule.mem_bot k).mp hv_bot)
  have hsub_top : W.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule
      ((IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hW_ne_bot)
  rw [show Module.finrank k V = Module.finrank k W.toSubmodule by rw [hsub_top, finrank_top]]
  exact finrank_indexTwoSpanSubrep_le_two ρ hH hg hv

/-- **Index-`2` abelian subgroup degree bound over algebraically closed fields.** If `H ≤ G` is an
abelian subgroup of index `2` and `k` is algebraically closed, then every finite-dimensional
irreducible representation `ρ : Representation k G V` has `Module.finrank k V ≤ 2`. -/
theorem finrank_le_two_of_isIrreducible_of_index_two [IsAlgClosed k] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] {H : Subgroup G} [IsMulCommutative H]
    (hH : H.index = 2) :
    Module.finrank k V ≤ 2 := by
  classical
  let ρH : Representation k H V := ρ.comp H.subtype
  have hntV : Nontrivial V := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact (top_ne_bot : (⊤ : Subrepresentation ρ) ≠ ⊥) (by ext v; simp [Subsingleton.elim v 0])
  have htopH : (⊤ : Subrepresentation ρH) ≠ ⊥ := fun hbt ↦ by
    obtain ⟨v, hv0⟩ := exists_ne (0 : V)
    have hmem : v ∈ (⊥ : Subrepresentation ρH).toSubmodule := hbt ▸ trivial
    exact hv0 ((Submodule.mem_bot k).mp hmem)
  have hex_pos : ∃ d : ℕ, ∃ S : Subrepresentation ρH, S ≠ ⊥ ∧ Module.finrank k S.toSubmodule = d :=
    ⟨Module.finrank k (⊤ : Subrepresentation ρH).toSubmodule, ⊤, htopH, rfl⟩
  obtain ⟨S, hS_ne, hS_dim⟩ := Nat.find_spec hex_pos
  have hmin (T : Subrepresentation ρH) (hT : T ≠ ⊥) :
      Nat.find hex_pos ≤ Module.finrank k T.toSubmodule :=
    Nat.find_min' hex_pos ⟨T, hT, rfl⟩
  have hS_simple : IsSimpleOrder (Subrepresentation S.toRepresentation) := by
    have hbot_lt : (⊥ : Subrepresentation S.toRepresentation) ≠ ⊤ := fun hbt ↦ hS_ne <| by
      ext v
      refine ⟨fun hv ↦ ?_,
        fun hv ↦ by rw [(Submodule.mem_bot k).mp hv]; exact S.toSubmodule.zero_mem⟩
      have hmem : (⟨v, hv⟩ : S.toSubmodule) ∈
          (⊥ : Subrepresentation S.toRepresentation).toSubmodule := hbt.symm ▸ trivial
      exact (Submodule.mem_bot k).mpr (congrArg Subtype.val ((Submodule.mem_bot k).mp hmem))
    have : Nontrivial (Subrepresentation S.toRepresentation) := ⟨⊥, ⊤, hbot_lt⟩
    refine ⟨fun U ↦ ?_⟩
    by_cases hU : U = ⊥
    · exact Or.inl hU
    · right
      let U' : Subrepresentation ρH :=
        { toSubmodule := U.toSubmodule.map S.toSubmodule.subtype
          apply_mem_toSubmodule h w hw := by
            obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
            exact Submodule.mem_map.mpr
              ⟨S.toRepresentation h u, U.apply_mem_toSubmodule h hu, rfl⟩ }
      have hU'_ne : U' ≠ ⊥ := fun hbot ↦ hU <| by
        ext u
        refine ⟨fun hu ↦ ?_,
          fun hu ↦ by rw [(Submodule.mem_bot k).mp hu]; exact U.toSubmodule.zero_mem⟩
        have hm : (u : V) ∈ U'.toSubmodule := Submodule.mem_map.mpr ⟨u, hu, rfl⟩
        rw [hbot] at hm; exact (Submodule.mem_bot k).mpr (Subtype.ext ((Submodule.mem_bot k).mp hm))
      have hle : U'.toSubmodule ≤ S.toSubmodule := by rintro _ ⟨u, _, rfl⟩; exact u.2
      have hsub_eq : U'.toSubmodule = S.toSubmodule :=
        Submodule.eq_of_le_of_finrank_eq hle
          (le_antisymm (Submodule.finrank_mono hle) (hS_dim ▸ hmin U' hU'_ne))
      ext u; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hm : (u : V) ∈ U'.toSubmodule := by rw [hsub_eq]; exact u.2
      obtain ⟨u', hu', heq⟩ := Submodule.mem_map.mp hm
      exact (Subtype.ext heq : u' = u) ▸ hu'
  have : S.toRepresentation.IsIrreducible := hS_simple
  have hdim1 : Module.finrank k S.toSubmodule = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative S.toRepresentation
  have : Nontrivial S.toSubmodule := Module.nontrivial_of_finrank_eq_succ hdim1
  obtain ⟨u, hu0⟩ := exists_ne (0 : S.toSubmodule)
  have hspan : Submodule.span k ({u} : Set S.toSubmodule) = ⊤ :=
    Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_top, hdim1, finrank_span_singleton hu0])
  have heig : ∀ h : H, ∃ c : k, ρ h (u : V) = c • (u : V) := fun h ↦ by
    have hmem : S.toRepresentation h u ∈ Submodule.span k ({u} : Set S.toSubmodule) := by
      rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  choose χ hχ using heig
  exact finrank_le_two_of_isIrreducible_of_exists_eigenvector ρ hH
    ⟨u.1, χ, Subtype.coe_ne_coe.mpr hu0, hχ⟩

end IndexTwoDegreeBound

section DihedralCentralExtReps

attribute [local instance] trivialMulDistribMulAction

namespace DihedralCentralExt

/-- Over any field `k`, every irreducible representation of `DihedralCentralExt n r` admitting a
nonzero `rotSubgroup n r`-eigenvector has dimension at most `2`. -/
theorem finrank_le_two_of_isIrreducible_of_exists_eigenvector {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] {n r : ℕ}
    (ρ : Representation k (DihedralCentralExt n r) V) [ρ.IsIrreducible]
    (heig : ∃ (v : V) (χ : rotSubgroup n r → k), v ≠ 0 ∧ ∀ h : rotSubgroup n r, ρ h v = χ h • v) :
    Module.finrank k V ≤ 2 :=
  TauCeti.finrank_le_two_of_isIrreducible_of_exists_eigenvector ρ (index_rotSubgroup n r) heig

/-- Over an algebraically closed field `k`, every irreducible representation of
`DihedralCentralExt n r` (for `[NeZero n]`) has dimension at most `2`. -/
theorem finrank_le_two_of_isIrreducible_of_isAlgClosed {k V : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] {n r : ℕ} [NeZero n]
    (ρ : Representation k (DihedralCentralExt n r) V) [ρ.IsIrreducible] :
    Module.finrank k V ≤ 2 := by
  have : FiniteDimensional k V := (inferInstance : FiniteDimensional k ρ.asModule)
  exact TauCeti.finrank_le_two_of_isIrreducible_of_index_two ρ (index_rotSubgroup n r)

/-- **1-dimensional characters of `DihedralCentralExt n r` for odd `n`.** Every homomorphism
`φ : DihedralCentralExt n r →* M` into a commutative group `M` annihilates `rotGen n r` and sends
`refGen n r` to a `2 ^ (r + 1)`-th root of unity. -/
theorem map_rotGen_eq_one_of_odd {M : Type*} [CommGroup M] {n r : ℕ} (hn : Odd n)
    (φ : DihedralCentralExt n r →* M) :
    φ (rotGen n r) = 1 ∧ φ (refGen n r) ^ (2 ^ (r + 1)) = 1 := by
  have hsq : φ (rotGen n r) ^ 2 = 1 := by
    have hconj := congrArg φ (refGen_mul_rotGen_mul_refGen_inv n r)
    simp only [map_mul, map_inv] at hconj
    rw [mul_comm (φ (refGen n r)), mul_assoc, mul_inv_cancel, mul_one] at hconj
    rw [sq, mul_eq_one_iff_eq_inv.mpr hconj]
  have hpow : φ (rotGen n r) ^ n = 1 := by rw [← map_pow, rotGen_pow_eq_one, map_one]
  obtain ⟨m, rfl⟩ := hn
  rw [pow_succ, pow_mul, hsq, one_pow, one_mul] at hpow
  exact ⟨hpow, by rw [← map_pow, refGen_pow_eq_one, map_one]⟩

/-- Explicit `1`-dimensional character of `DihedralCentralExt n r` valued in a commutative group
`M`, parameterized by a `2 ^ (r + 1)`-th root of unity `μ : M`, sending `rotGen ↦ 1`,
`refGen ↦ μ`, and `centralGen ↦ μ ^ 2`. -/
def charOfRoot {M : Type*} [CommGroup M] (n r : ℕ) (μ : M) (hμ : μ ^ (2 ^ (r + 1)) = 1) :
    DihedralCentralExt n r →* M where
  toFun x := (μ ^ 2) ^ x.left.toAdd.val * match x.right with | .r _ => 1 | .sr _ => μ
  map_one' := by
    change (μ ^ 2) ^ (1 : Multiplicative (ZMod (2 ^ r))).toAdd.val * 1 = 1; simp
  map_mul' x y := by
    have hμ2 : (μ ^ 2) ^ (2 ^ r) = 1 := by rwa [← pow_mul, ← pow_succ']
    have hmod (k : ℕ) : (μ ^ 2) ^ k = (μ ^ 2) ^ (k % 2 ^ r) := by
      conv_lhs => rw [← Nat.div_add_mod k (2 ^ r), pow_add, pow_mul, hμ2, one_pow, one_mul]
    have hadd (a b : ZMod (2 ^ r)) : (μ ^ 2) ^ (a + b).val = (μ ^ 2) ^ a.val * (μ ^ 2) ^ b.val := by
      rw [ZMod.val_add, ← hmod, pow_add]
    have h1 : (μ ^ 2) ^ (1 : ZMod (2 ^ r)).val = μ ^ 2 := by
      by_cases hr : r = 0
      · subst hr; have hsq1 : μ ^ 2 = 1 := by simpa using hμ2
        rw [hsq1, one_pow]
      · have : Fact (1 < 2 ^ r) := ⟨Nat.one_lt_pow hr (by decide)⟩
        rw [ZMod.val_one, pow_one]
    rcases x with ⟨a, g⟩; rcases y with ⟨b, h⟩
    cases g <;> cases h <;>
      simp only [FactorSet.Extension.mul_left, FactorSet.Extension.mul_right,
        trivialMulDistribMulAction_smul, dihedralCentralCocycle_def, dihedralCocycle_r_r,
        dihedralCocycle_r_sr, dihedralCocycle_sr_r, dihedralCocycle_sr_sr,
        DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, mul_one, toAdd_mul, toAdd_ofAdd, hadd, h1] <;>
      rw [sq] <;> ac_rfl

@[simp] theorem charOfRoot_rotGen {M : Type*} [CommGroup M] (n r : ℕ) (μ : M)
    (hμ : μ ^ (2 ^ (r + 1)) = 1) : charOfRoot n r μ hμ (rotGen n r) = 1 := by
  simp [charOfRoot, rotGen_def]

@[simp] theorem charOfRoot_refGen {M : Type*} [CommGroup M] (n r : ℕ) (μ : M)
    (hμ : μ ^ (2 ^ (r + 1)) = 1) : charOfRoot n r μ hμ (refGen n r) = μ := by
  simp [charOfRoot, refGen_def]

@[simp] theorem charOfRoot_centralGen {M : Type*} [CommGroup M] (n r : ℕ) (μ : M)
    (hμ : μ ^ (2 ^ (r + 1)) = 1) : charOfRoot n r μ hμ (centralGen n r) = μ ^ 2 := by
  rw [← refGen_sq, map_pow, charOfRoot_refGen]

private def twoDimMatrixHom {k : Type*} [CommRing k] (n r : ℕ) [NeZero n]
    (ζ : kˣ) (hζ : ζ ^ n = 1) (ω : kˣ) (hω : ω ^ (2 ^ r) = 1) :
    DihedralCentralExt n r →* Matrix (Fin 2) (Fin 2) k where
  toFun x :=
    let s : k := (ω ^ x.left.toAdd.val : kˣ)
    match x.right with
    | .r i => Matrix.of fun a b : Fin 2 ↦
        if a = 0 ∧ b = 0 then s * (ζ ^ i.val : kˣ)
        else if a = 1 ∧ b = 1 then s * ((ζ⁻¹) ^ i.val : kˣ) else 0
    | .sr i => Matrix.of fun a b : Fin 2 ↦
        if a = 0 ∧ b = 1 then s * (ω : k) * ((ζ⁻¹) ^ i.val : kˣ)
        else if a = 1 ∧ b = 0 then s * (ζ ^ i.val : kˣ) else 0
  map_one' := by
    ext a b
    rw [FactorSet.Extension.one_left, FactorSet.Extension.one_right, DihedralGroup.one_def]
    fin_cases a <;> fin_cases b <;> simp
  map_mul' x y := by
    have hmod_n (u : kˣ) (hu : u ^ n = 1) (m : ℕ) : u ^ m = u ^ (m % n) := by
      conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hu, one_pow, one_mul]
    have hζ_inv : (ζ⁻¹) ^ n = 1 := by rw [inv_pow, hζ, inv_one]
    have hζ_add (i j : ZMod n) : (ζ ^ (i + j).val : kˣ) = ζ ^ i.val * ζ ^ j.val := by
      rw [ZMod.val_add, ← hmod_n ζ hζ, pow_add]
    have hζi_add (i j : ZMod n) : ((ζ⁻¹) ^ (i + j).val : kˣ) = (ζ⁻¹) ^ i.val * (ζ⁻¹) ^ j.val := by
      rw [ZMod.val_add, ← hmod_n ζ⁻¹ hζ_inv, pow_add]
    have hζ_sub (i j : ZMod n) : (ζ ^ (j - i).val : kˣ) = (ζ⁻¹) ^ i.val * ζ ^ j.val := by
      have hmul : ζ ^ i.val * ζ ^ (j - i).val = ζ ^ j.val := by rw [← hζ_add, add_sub_cancel]
      rw [inv_pow, eq_inv_mul_iff_mul_eq.mpr hmul]
    have hζi_sub (i j : ZMod n) : ((ζ⁻¹) ^ (j - i).val : kˣ) = ζ ^ i.val * (ζ⁻¹) ^ j.val := by
      have hmul : (ζ⁻¹) ^ i.val * (ζ⁻¹) ^ (j - i).val = (ζ⁻¹) ^ j.val := by
        rw [← hζi_add, add_sub_cancel]
      rw [show ζ ^ i.val = ((ζ⁻¹) ^ i.val)⁻¹ by rw [inv_pow, inv_inv],
        eq_inv_mul_iff_mul_eq.mpr hmul]
    have hmod_r (m : ℕ) : ω ^ m = ω ^ (m % 2 ^ r) := by
      conv_lhs => rw [← Nat.div_add_mod m (2 ^ r), pow_add, pow_mul, hω, one_pow, one_mul]
    have hω_add (a b : ZMod (2 ^ r)) : (ω ^ (a + b).val : kˣ) = ω ^ a.val * ω ^ b.val := by
      rw [ZMod.val_add, ← hmod_r, pow_add]
    have hω_one : (ω ^ (1 : ZMod (2 ^ r)).val : kˣ) = ω := by
      by_cases hr : r = 0
      · subst hr; have h1 : ω = 1 := by simpa using hω
        rw [h1, one_pow]
      · have : Fact (1 < 2 ^ r) := ⟨Nat.one_lt_pow hr (by decide)⟩
        rw [ZMod.val_one, pow_one]
    rcases x with ⟨a, g⟩; rcases y with ⟨b, h⟩
    cases g <;> cases h <;>
      (ext p q; fin_cases p <;> fin_cases q <;>
        simp [Matrix.mul_apply, dihedralCentralCocycle_def, trivialMulDistribMulAction_smul,
          hω_add, hω_one, hζ_add, hζi_add, hζ_sub, hζi_sub] <;> ring)

/-- **Explicit `2`-dimensional matrix representations of `DihedralCentralExt n r`.** Given a
commutative ring `k`, an `n`-th root of unity `ζ : kˣ`, and a `2 ^ r`-th root of unity `ω : kˣ`,
`twoDimGLHom n r ζ hζ ω hω : DihedralCentralExt n r →* GL (Fin 2) k` sends `rotGen n r` to
`diag(ζ, ζ⁻¹)`, `refGen n r` to the antidiagonal matrix with entries `(0, 1) ↦ ω` and `(1, 0) ↦ 1`,
and `centralGen n r` to `ω • I₂`. -/
def twoDimGLHom {k : Type*} [CommRing k] (n r : ℕ) [NeZero n]
    (ζ : kˣ) (hζ : ζ ^ n = 1) (ω : kˣ) (hω : ω ^ (2 ^ r) = 1) :
    DihedralCentralExt n r →* GL (Fin 2) k :=
  MonoidHom.toHomUnits (twoDimMatrixHom n r ζ hζ ω hω)

@[simp] theorem twoDimGLHom_rotGen_entry {k : Type*} [CommRing k] (n r : ℕ) [NeZero n]
    (ζ : kˣ) (hζ : ζ ^ n = 1) (ω : kˣ) (hω : ω ^ (2 ^ r) = 1) (a b : Fin 2) :
    ((twoDimGLHom n r ζ hζ ω hω (rotGen n r) : Matrix (Fin 2) (Fin 2) k) a b) =
      if a = 0 ∧ b = 0 then ((ζ ^ (1 : ZMod n).val : kˣ) : k)
      else if a = 1 ∧ b = 1 then (((ζ⁻¹) ^ (1 : ZMod n).val : kˣ) : k) else 0 := by
  simp [twoDimGLHom, twoDimMatrixHom, rotGen_def]

@[simp] theorem twoDimGLHom_refGen_entry {k : Type*} [CommRing k] (n r : ℕ) [NeZero n]
    (ζ : kˣ) (hζ : ζ ^ n = 1) (ω : kˣ) (hω : ω ^ (2 ^ r) = 1) (a b : Fin 2) :
    ((twoDimGLHom n r ζ hζ ω hω (refGen n r) : Matrix (Fin 2) (Fin 2) k) a b) =
      if a = 0 ∧ b = 1 then (ω : k) else if a = 1 ∧ b = 0 then 1 else 0 := by
  simp [twoDimGLHom, twoDimMatrixHom, refGen_def]

@[simp] theorem twoDimGLHom_centralGen_entry {k : Type*} [CommRing k] (n r : ℕ) [NeZero n]
    (ζ : kˣ) (hζ : ζ ^ n = 1) (ω : kˣ) (hω : ω ^ (2 ^ r) = 1) (a b : Fin 2) :
    ((twoDimGLHom n r ζ hζ ω hω (centralGen n r) : Matrix (Fin 2) (Fin 2) k) a b) =
      if a = b then (ω : k) else 0 := by
  have hsq := congrArg (twoDimGLHom n r ζ hζ ω hω) (refGen_sq n r).symm
  rw [map_pow] at hsq
  have hval := congrArg (fun M : GL (Fin 2) k ↦ (M : Matrix (Fin 2) (Fin 2) k) a b) hsq
  rw [Units.val_pow_eq_pow_val, sq, Matrix.mul_apply, Fin.sum_univ_two] at hval
  rw [hval]; fin_cases a <;> fin_cases b <;> simp

end DihedralCentralExt

end DihedralCentralExtReps

/-! ### Section 5: Non-Vacuity Witnesses (`D_5` over `ZMod 11` and `ZMod 2`) -/

section Witnesses

attribute [local instance] trivialMulDistribMulAction

/-- Concrete odd-field witness: `H²(D_5, (ZMod 11)ˣ)` has cardinality `2`. -/
theorem natCard_schurMultiplier_dihedralFive_zmodEleven :
    Nat.card (schurMultiplier (ZMod 11) (DihedralGroup 5)) = 2 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact natCard_schurMultiplier_dihedral_of_odd_card (ZMod 11)
    (by rw [ZMod.card]; exact ⟨5, rfl⟩) ⟨2, rfl⟩

/-- Concrete cover cardinality witness: `|DihedralCentralExt 5 1| = 20`. -/
theorem natCard_dihedralCentralExt_five_one : Nat.card (DihedralCentralExt 5 1) = 20 := by
  rw [natCard_dihedralCentralExt]; rfl

/-- Concrete nontrivial cocycle witness: `2 ∈ (ZMod 11)ˣ` is a non-square, so
`dihedralCocycle 5 2` represents the unique nonzero class in `H²(D_5, (ZMod 11)ˣ)`. -/
theorem dihedralCocycle_five_zmodEleven_two_ne_zero :
    (dihedralCocycle 5 (⟨2, 6, by decide, by decide⟩ : (ZMod 11)ˣ)).cohomologyClass ≠ 0 := by
  intro h0
  rw [← dihedralCocycle_cohomologyClass_one (M := (ZMod 11)ˣ) 5,
    dihedralCocycle_cohomologyClass_eq_iff] at h0
  obtain ⟨y, hy⟩ := h0
  have hv : (2 : ZMod 11) = (y : ZMod 11) ^ 2 := by simpa [mul_one] using congrArg Units.val hy
  have hnsq : ∀ z : ZMod 11, (2 : ZMod 11) ≠ z ^ 2 := by decide
  exact hnsq y hv

/-- Concrete characteristic-`2` witness: `H²(D_5, (ZMod 2)ˣ)` is a subsingleton. -/
theorem subsingleton_schurMultiplier_dihedralFive_zmodTwo :
    Subsingleton (schurMultiplier (ZMod 2) (DihedralGroup 5)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact subsingleton_schurMultiplier_dihedral_of_char_two (ZMod 2) ⟨2, rfl⟩

end Witnesses

end TauCeti

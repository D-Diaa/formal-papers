/-
Matsumoto presentation of Milnor K_2(F), mod-m quotients K_2(F)/m K_2(F), Steinberg symbol
calculus, divisibility over algebraically closed fields, real Hilbert sign isomorphism, and
rational non-vanishing and sharpness witnesses.
References:
  J. Tate (1976), Relations between K_2 and Galois cohomology, Invent. Math. 36, 257-274, §2.
  J. Milnor (1971), Introduction to Algebraic K-Theory, Annals of Mathematics Studies 72, §11.
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Matsumoto Presentation of Milnor $K_2$ and Mod-$m$ Quotients

This module develops the Matsumoto presentation of the Milnor group $K_2(F)$ of a field $F$, its
mod-$m$ quotients $K_2(F)/m K_2(F)$, the complete Steinberg symbol calculus, covariant
functoriality, divisibility over algebraically closed fields, the real Hilbert sign isomorphism
$K_2(\mathbb{R})/2 K_2(\mathbb{R}) \simeq \mathbb{Z}/2\mathbb{Z}$, concrete symbol evaluations over
$\mathbb{R}$ and $\mathbb{Q}$, and sharpness counterexamples, following J. Tate (1976), *Relations
between $K_2$ and Galois cohomology*, Invent. Math. 36, 257--274, and J. Milnor (1971),
*Introduction to Algebraic $K$-Theory*, Annals of Mathematics Studies 72.

## Main declarations

- `steinbergRelSet`, `steinbergRelSubmodule`, `MilnorK2`, `milnorK2Mk`, `milnorSymb`,
  `milnorSymbHom`, `MilnorK2.liftSymb`, `MilnorK2.induction_on`, `MilnorK2.hom_ext`: Matsumoto
  presentation of $K_2(F)$, universal symbol `{a, b}`, and universal descent property.
- `milnorSymb_mul_left`, `milnorSymb_mul_right`, `milnorSymb_one_left`, `milnorSymb_one_right`,
  `milnorSymb_inv_left`, `milnorSymb_inv_right`, `milnorSymb_zpow_left`, `milnorSymb_zpow_right`,
  `milnorSymb_eq_zero_of_add_eq_one`, `milnorSymb_neg_self`, `milnorSymb_self`,
  `two_nsmul_milnorSymb_self`, `milnorSymb_add_swap`, `milnorSymb_swap`: Steinberg symbol calculus.
- `MilnorK2Mod`, `milnorK2ToMod`, `milnorSymbMod`, `nsmul_milnorK2Mod_eq_zero`, `MilnorK2Mod.lift`,
  `MilnorK2Mod.liftSymb`, `MilnorK2Mod.hom_ext`, `milnorK2ModTransition`: mod-$m$ quotients
  $K_2(F)/m K_2(F)$, `ZMod m`-module structure, universal mod-$m$ lift, and divisibility tower.
- `MilnorK2.map`, `MilnorK2Mod.map`, `exists_units_pow_eq_of_isAlgClosed`,
  `milnorSymbMod_eq_zero_of_isAlgClosed`, `subsingleton_milnorK2Mod_of_isAlgClosed`: covariant
  functoriality and mod-$m$ vanishing over algebraically closed fields.
- `realSignHom`, `realSignSymb`, `realHilbertSign`, `realHilbertSignMod2`,
  `realHilbertSignMod2Equiv`, `milnorSymb_real_neg_one_ne_zero`, `milnorSymb_rat_neg_one_ne_zero`:
  real Hilbert sign pairing, $K_2(\mathbb{R})/2 \simeq \mathbb{Z}/2\mathbb{Z}$, and non-vanishing
  witnesses over $\mathbb{R}$ and $\mathbb{Q}$.
- `ratTwoAdicValHom`, `ratSignHom`, `ratValSignTensorMap`, `ratValSignProj`,
  `tmul_rat_two_neg_one_ne_zero`, `steinbergRelSubmodule_rat_ne_bot`,
  `nontrivial_milnorK2Mod_rat_two_and_subsingleton_complex`: sharpness counterexamples.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol

open scoped TensorProduct

/-! ### 1. Steinberg Relations, `MilnorK2`, and the Universal Property -/

/-- Generating set of Steinberg relations `Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b` in
`Additive Fˣ ⊗[ℤ] Additive Fˣ` for units `a, b : Fˣ` satisfying `(a : F) + (b : F) = 1`. -/
@[expose]
def steinbergRelSet (F : Type*) [Field F] : Set (Additive Fˣ ⊗[ℤ] Additive Fˣ) :=
  {x | ∃ a b : Fˣ, (a : F) + (b : F) = 1 ∧ x = Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b}

/-- Membership characterization for `steinbergRelSet`. -/
theorem mem_steinbergRelSet_iff {F : Type*} [Field F]
    {x : Additive Fˣ ⊗[ℤ] Additive Fˣ} :
    x ∈ steinbergRelSet F ↔
      ∃ a b : Fˣ, (a : F) + (b : F) = 1 ∧ x = Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b := Iff.rfl

/-- Any pure tensor `a ⊗ b` with `(a : F) + (b : F) = 1` belongs to `steinbergRelSet F`. -/
theorem tmul_mem_steinbergRelSet {F : Type*} [Field F] {a b : Fˣ} (h : (a : F) + (b : F) = 1) :
    Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b ∈ steinbergRelSet F := ⟨a, b, h, rfl⟩

/-- The `ℤ`-submodule of `Additive Fˣ ⊗[ℤ] Additive Fˣ` spanned by `steinbergRelSet F`. -/
@[expose]
def steinbergRelSubmodule (F : Type*) [Field F] : Submodule ℤ (Additive Fˣ ⊗[ℤ] Additive Fˣ) :=
  Submodule.span ℤ (steinbergRelSet F)

/-- Any pure tensor `a ⊗ b` with `(a : F) + (b : F) = 1` lies in `steinbergRelSubmodule F`. -/
theorem tmul_mem_steinbergRelSubmodule {F : Type*} [Field F] {a b : Fˣ}
    (h : (a : F) + (b : F) = 1) :
    Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b ∈ steinbergRelSubmodule F :=
  Submodule.subset_span (tmul_mem_steinbergRelSet h)

/-- Matsumoto's presentation of Milnor $K_2(F)$ modulo `steinbergRelSubmodule F`. -/
@[expose]
def MilnorK2 (F : Type*) [Field F] : Type _ :=
  (Additive Fˣ ⊗[ℤ] Additive Fˣ) ⧸ steinbergRelSubmodule F

/-- Abelian group structure on `MilnorK2 F` inherited from the quotient `ℤ`-module. -/
scoped instance instAddCommGroupMilnorK2 (F : Type*) [Field F] : AddCommGroup (MilnorK2 F) :=
  Submodule.Quotient.addCommGroup (steinbergRelSubmodule F)

/-- `ℤ`-module structure on `MilnorK2 F` inherited from the quotient `ℤ`-module. -/
scoped instance instModuleIntMilnorK2 (F : Type*) [Field F] : Module ℤ (MilnorK2 F) :=
  Submodule.Quotient.module (steinbergRelSubmodule F)

/-- Canonical additive quotient projection from `Additive Fˣ ⊗[ℤ] Additive Fˣ` to `MilnorK2 F`. -/
@[expose]
def milnorK2Mk (F : Type*) [Field F] : (Additive Fˣ ⊗[ℤ] Additive Fˣ) →+ MilnorK2 F :=
  (steinbergRelSubmodule F).mkQ.toAddMonoidHom

/-- The quotient projection `milnorK2Mk F` is surjective. -/
theorem milnorK2Mk_surjective (F : Type*) [Field F] : Function.Surjective (milnorK2Mk F) :=
  Submodule.Quotient.mk_surjective (steinbergRelSubmodule F)

/-- Kernel characterization of `milnorK2Mk F`. -/
theorem milnorK2Mk_eq_zero_iff {F : Type*} [Field F] (x : Additive Fˣ ⊗[ℤ] Additive Fˣ) :
    milnorK2Mk F x = 0 ↔ x ∈ steinbergRelSubmodule F :=
  Submodule.Quotient.mk_eq_zero (steinbergRelSubmodule F)

/-- The universal Milnor symbol `{a, b}` in `MilnorK2 F` associated to two units `a, b : Fˣ`. -/
@[expose]
def milnorSymb (F : Type*) [Field F] (a b : Fˣ) : MilnorK2 F :=
  milnorK2Mk F (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b)

/-- Evaluation of `milnorK2Mk F` on a pure tensor of units yields `milnorSymb F`. -/
@[simp] theorem milnorK2Mk_tmul_ofMul (F : Type*) [Field F] (a b : Fˣ) :
    milnorK2Mk F (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b) = milnorSymb F a b := rfl

/-- Biadditive homomorphism `Additive Fˣ →+ Additive Fˣ →+ MilnorK2 F` sending
`(Additive.ofMul a, Additive.ofMul b)` to `milnorSymb F a b`. -/
@[expose]
def milnorSymbHom (F : Type*) [Field F] : Additive Fˣ →+ Additive Fˣ →+ MilnorK2 F where
  toFun x :=
    { toFun := fun y ↦ milnorK2Mk F (x ⊗ₜ[ℤ] y)
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
      map_add' := fun y₁ y₂ ↦ by rw [TensorProduct.tmul_add, map_add] }
  map_zero' := AddMonoidHom.ext fun y ↦ by
    change milnorK2Mk F (0 ⊗ₜ[ℤ] y) = 0
    rw [TensorProduct.zero_tmul, map_zero]
  map_add' x₁ x₂ := AddMonoidHom.ext fun y ↦ by
    change milnorK2Mk F ((x₁ + x₂) ⊗ₜ[ℤ] y) =
      milnorK2Mk F (x₁ ⊗ₜ[ℤ] y) + milnorK2Mk F (x₂ ⊗ₜ[ℤ] y)
    rw [TensorProduct.add_tmul, map_add]

/-- Evaluating `milnorSymbHom F` on `Additive.ofMul a` and `Additive.ofMul b` gives
`milnorSymb F a b`. -/
@[simp] theorem milnorSymbHom_ofMul (F : Type*) [Field F] (a b : Fˣ) :
    milnorSymbHom F (Additive.ofMul a) (Additive.ofMul b) = milnorSymb F a b := rfl

/-- Evaluating `milnorSymbHom F` agrees with `milnorK2Mk F` on the corresponding pure tensor. -/
theorem milnorSymbHom_apply (F : Type*) [Field F] (x y : Additive Fˣ) :
    milnorSymbHom F x y = milnorK2Mk F (x ⊗ₜ[ℤ] y) := rfl

/-- Universal descent of a biadditive map `φ : Additive Fˣ →+ Additive Fˣ →+ A` vanishing on all
Steinberg pairs `(a : F) + (b : F) = 1` to `MilnorK2 F →+ A`. -/
@[expose]
def MilnorK2.liftSymb {F : Type*} [Field F] {A : Type*} [AddCommGroup A]
    (φ : Additive Fˣ →+ Additive Fˣ →+ A)
    (hφ : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → φ (Additive.ofMul a) (Additive.ofMul b) = 0) :
    MilnorK2 F →+ A :=
  let φLin : Additive Fˣ →ₗ[ℤ] Additive Fˣ →ₗ[ℤ] A :=
    { toFun := fun x ↦ (φ x).toIntLinearMap
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        change φ (x₁ + x₂) y = φ x₁ y + φ x₂ y
        rw [map_add, AddMonoidHom.add_apply]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        change φ (r • x) y = r • φ x y
        rw [map_zsmul, AddMonoidHom.zsmul_apply] }
  let ψ : (Additive Fˣ ⊗[ℤ] Additive Fˣ) →ₗ[ℤ] A := TensorProduct.lift φLin
  have hker : steinbergRelSubmodule F ≤ LinearMap.ker ψ := by
    rw [steinbergRelSubmodule, Submodule.span_le]
    rintro x ⟨a, b, hab, rfl⟩
    change (TensorProduct.lift φLin) (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b) = 0
    rw [TensorProduct.lift.tmul]
    exact hφ a b hab
  ((steinbergRelSubmodule F).liftQ ψ hker).toAddMonoidHom

/-- `MilnorK2.liftSymb` evaluates on `milnorSymb F a b` to `φ` on the corresponding units. -/
@[simp] theorem MilnorK2.liftSymb_milnorSymb {F : Type*} [Field F] {A : Type*} [AddCommGroup A]
    (φ : Additive Fˣ →+ Additive Fˣ →+ A)
    (hφ : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → φ (Additive.ofMul a) (Additive.ofMul b) = 0)
    (a b : Fˣ) :
    MilnorK2.liftSymb φ hφ (milnorSymb F a b) = φ (Additive.ofMul a) (Additive.ofMul b) := rfl

/-- Induction principle for `MilnorK2 F`: a predicate containing all symbols `milnorSymb F a b` and
closed under addition holds on all of `MilnorK2 F`. -/
theorem MilnorK2.induction_on {F : Type*} [Field F] {P : MilnorK2 F → Prop} (x : MilnorK2 F)
    (hsymb : ∀ a b : Fˣ, P (milnorSymb F a b))
    (hadd : ∀ y z : MilnorK2 F, P y → P z → P (y + z)) : P x := by
  obtain ⟨t, rfl⟩ := milnorK2Mk_surjective F x
  refine TensorProduct.inductionOn (motive := fun s ↦ P (milnorK2Mk F s)) t ?_ ?_
  · exact fun u v ↦ hsymb (Additive.toMul u) (Additive.toMul v)
  · intro y z hy hz
    rw [map_add]
    exact hadd (milnorK2Mk F y) (milnorK2Mk F z) hy hz

/-- Two additive homomorphisms out of `MilnorK2 F` agree iff they agree on all symbols. -/
theorem MilnorK2.hom_ext {F : Type*} [Field F] {A : Type*} [AddCommGroup A]
    {f g : MilnorK2 F →+ A} :
    f = g ↔ ∀ a b : Fˣ, f (milnorSymb F a b) = g (milnorSymb F a b) := by
  refine ⟨fun h a b ↦ by rw [h], fun h ↦ AddMonoidHom.ext fun x ↦ ?_⟩
  refine MilnorK2.induction_on (P := fun z ↦ f z = g z) x (fun a b ↦ h a b) fun y z hy hz ↦ ?_
  rw [map_add, map_add, hy, hz]

/-- Uniqueness part of the universal property of `MilnorK2 F`. -/
theorem MilnorK2.liftSymb_unique {F : Type*} [Field F] {A : Type*} [AddCommGroup A]
    (φ : Additive Fˣ →+ Additive Fˣ →+ A)
    (hφ : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → φ (Additive.ofMul a) (Additive.ofMul b) = 0)
    (f : MilnorK2 F →+ A)
    (hf : ∀ a b : Fˣ, f (milnorSymb F a b) = φ (Additive.ofMul a) (Additive.ofMul b)) :
    f = MilnorK2.liftSymb φ hφ :=
  MilnorK2.hom_ext.mpr fun a b ↦ by rw [hf a b, MilnorK2.liftSymb_milnorSymb]

/-! ### 2. Steinberg Symbol Calculus -/

/-- Left multiplicativity of the Milnor symbol: `{a₁ * a₂, b} = {a₁, b} + {a₂, b}`. -/
theorem milnorSymb_mul_left (F : Type*) [Field F] (a₁ a₂ b : Fˣ) :
    milnorSymb F (a₁ * a₂) b = milnorSymb F a₁ b + milnorSymb F a₂ b := by
  rw [← milnorSymbHom_ofMul, ofMul_mul, map_add, AddMonoidHom.add_apply,
    milnorSymbHom_ofMul, milnorSymbHom_ofMul]

/-- Right multiplicativity of the Milnor symbol: `{a, b₁ * b₂} = {a, b₁} + {a, b₂}`. -/
theorem milnorSymb_mul_right (F : Type*) [Field F] (a b₁ b₂ : Fˣ) :
    milnorSymb F a (b₁ * b₂) = milnorSymb F a b₁ + milnorSymb F a b₂ := by
  rw [← milnorSymbHom_ofMul, ofMul_mul, map_add, milnorSymbHom_ofMul, milnorSymbHom_ofMul]

/-- Left unit annihilation of the Milnor symbol: `{1, b} = 0`. -/
@[simp] theorem milnorSymb_one_left (F : Type*) [Field F] (b : Fˣ) : milnorSymb F 1 b = 0 := by
  rw [← milnorSymbHom_ofMul, ofMul_one, map_zero, AddMonoidHom.zero_apply]

/-- Right unit annihilation of the Milnor symbol: `{a, 1} = 0`. -/
@[simp] theorem milnorSymb_one_right (F : Type*) [Field F] (a : Fˣ) : milnorSymb F a 1 = 0 := by
  rw [← milnorSymbHom_ofMul, ofMul_one, map_zero]

/-- Left inversion rule for the Milnor symbol: `{a⁻¹, b} = -{a, b}`. -/
theorem milnorSymb_inv_left (F : Type*) [Field F] (a b : Fˣ) :
    milnorSymb F a⁻¹ b = -milnorSymb F a b := by
  rw [← milnorSymbHom_ofMul, ofMul_inv, map_neg, AddMonoidHom.neg_apply, milnorSymbHom_ofMul]

/-- Right inversion rule for the Milnor symbol: `{a, b⁻¹} = -{a, b}`. -/
theorem milnorSymb_inv_right (F : Type*) [Field F] (a b : Fˣ) :
    milnorSymb F a b⁻¹ = -milnorSymb F a b := by
  rw [← milnorSymbHom_ofMul, ofMul_inv, map_neg, milnorSymbHom_ofMul]

/-- Left division rule for the Milnor symbol: `{a₁ / a₂, b} = {a₁, b} - {a₂, b}`. -/
theorem milnorSymb_div_left (F : Type*) [Field F] (a₁ a₂ b : Fˣ) :
    milnorSymb F (a₁ / a₂) b = milnorSymb F a₁ b - milnorSymb F a₂ b := by
  rw [div_eq_mul_inv, milnorSymb_mul_left, milnorSymb_inv_left, sub_eq_add_neg]

/-- Right division rule for the Milnor symbol: `{a, b₁ / b₂} = {a, b₁} - {a, b₂}`. -/
theorem milnorSymb_div_right (F : Type*) [Field F] (a b₁ b₂ : Fˣ) :
    milnorSymb F a (b₁ / b₂) = milnorSymb F a b₁ - milnorSymb F a b₂ := by
  rw [div_eq_mul_inv, milnorSymb_mul_right, milnorSymb_inv_right, sub_eq_add_neg]

/-- Left natural-power rule for the Milnor symbol: `{a ^ n, b} = n • {a, b}`. -/
theorem milnorSymb_pow_left (F : Type*) [Field F] (a b : Fˣ) (n : ℕ) :
    milnorSymb F (a ^ n) b = n • milnorSymb F a b := by
  rw [← milnorSymbHom_ofMul, ofMul_pow, map_nsmul, AddMonoidHom.nsmul_apply, milnorSymbHom_ofMul]

/-- Right natural-power rule for the Milnor symbol: `{a, b ^ n} = n • {a, b}`. -/
theorem milnorSymb_pow_right (F : Type*) [Field F] (a b : Fˣ) (n : ℕ) :
    milnorSymb F a (b ^ n) = n • milnorSymb F a b := by
  rw [← milnorSymbHom_ofMul, ofMul_pow, map_nsmul, milnorSymbHom_ofMul]

/-- Left integer-power rule for the Milnor symbol: `{a ^ n, b} = n • {a, b}`. -/
theorem milnorSymb_zpow_left (F : Type*) [Field F] (a b : Fˣ) (n : ℤ) :
    milnorSymb F (a ^ n) b = n • milnorSymb F a b := by
  rw [← milnorSymbHom_ofMul, ofMul_zpow, map_zsmul, AddMonoidHom.zsmul_apply, milnorSymbHom_ofMul]

/-- Right integer-power rule for the Milnor symbol: `{a, b ^ n} = n • {a, b}`. -/
theorem milnorSymb_zpow_right (F : Type*) [Field F] (a b : Fˣ) (n : ℤ) :
    milnorSymb F a (b ^ n) = n • milnorSymb F a b := by
  rw [← milnorSymbHom_ofMul, ofMul_zpow, map_zsmul, milnorSymbHom_ofMul]

/-- Defining Steinberg identity: if `(a : F) + (b : F) = 1`, then `{a, b} = 0` in `MilnorK2 F`. -/
theorem milnorSymb_eq_zero_of_add_eq_one {F : Type*} [Field F] {a b : Fˣ}
    (h : (a : F) + (b : F) = 1) : milnorSymb F a b = 0 :=
  (milnorK2Mk_eq_zero_iff _).mpr (tmul_mem_steinbergRelSubmodule h)

/-- Explicit Steinberg relation `{a, 1 - a} = 0` for any unit `a : Fˣ` with `(a : F) ≠ 1`. -/
theorem milnorSymb_mk0_one_sub {F : Type*} [Field F] (a : Fˣ) (ha : (a : F) ≠ 1) :
    milnorSymb F a (Units.mk0 (1 - (a : F)) (sub_ne_zero.mpr ha.symm)) = 0 := by
  apply milnorSymb_eq_zero_of_add_eq_one
  simp only [Units.val_mk0, add_sub_cancel]

/-- Tate--Matsumoto anti-self-annihilation identity: `{a, -a} = 0` for every `a : Fˣ`. -/
@[simp] theorem milnorSymb_neg_self (F : Type*) [Field F] (a : Fˣ) : milnorSymb F a (-a) = 0 := by
  by_cases ha1 : a = 1
  · subst ha1
    exact milnorSymb_one_left F (-1)
  · have ha_val : (a : F) ≠ 1 := fun hval ↦ ha1 (Units.ext hval)
    have hainv_val : ((a⁻¹ : Fˣ) : F) ≠ 1 :=
      fun hval ↦ (inv_ne_one.mpr ha1) (Units.ext hval)
    let u : Fˣ := Units.mk0 (1 - (a : F)) (sub_ne_zero.mpr ha_val.symm)
    let v : Fˣ := Units.mk0 (1 - ((a⁻¹ : Fˣ) : F)) (sub_ne_zero.mpr hainv_val.symm)
    have hu : milnorSymb F a u = 0 := milnorSymb_mk0_one_sub a ha_val
    have hv_inv : milnorSymb F a⁻¹ v = 0 := milnorSymb_mk0_one_sub a⁻¹ hainv_val
    have hv : milnorSymb F a v = 0 := by
      rw [milnorSymb_inv_left] at hv_inv
      exact neg_eq_zero.mp hv_inv
    have hneg_eq : -a = u / v := by
      apply Units.ext
      have hden : 1 - (a : F)⁻¹ ≠ 0 := by
        simpa only [Units.val_inv_eq_inv_val] using sub_ne_zero.mpr hainv_val.symm
      rw [Units.val_neg, Units.val_div_eq_div_val]
      change -(a : F) = (1 - (a : F)) / (1 - ((a⁻¹ : Fˣ) : F))
      rw [Units.val_inv_eq_inv_val, eq_div_iff hden]
      calc
        -(a : F) * (1 - (a : F)⁻¹) = -(a : F) + (a : F) * (a : F)⁻¹ := by ring
        _ = -(a : F) + 1 := by rw [mul_inv_cancel₀ a.ne_zero]
        _ = 1 - (a : F) := by ring
    rw [hneg_eq, milnorSymb_div_right, hu, hv, sub_zero]

/-- Left anti-self-annihilation identity: `{-a, a} = 0` for every `a : Fˣ`. -/
@[simp] theorem milnorSymb_neg_self_left (F : Type*) [Field F] (a : Fˣ) :
    milnorSymb F (-a) a = 0 := by
  have h : milnorSymb F (-a) (-(-a)) = 0 := milnorSymb_neg_self F (-a)
  rwa [neg_neg] at h

private lemma milnor_neg_milnorSymb_neg_one_right (F : Type*) [Field F] (a : Fˣ) :
    -milnorSymb F a (-1) = milnorSymb F a (-1) := by
  have hinv : (-1 : Fˣ)⁻¹ = (-1 : Fˣ) := Units.ext (by norm_num)
  rw [← milnorSymb_inv_right, hinv]

/-- Diagonal identity for Milnor symbols: `{a, a} = {a, -1}` for every `a : Fˣ`. -/
theorem milnorSymb_self (F : Type*) [Field F] (a : Fˣ) :
    milnorSymb F a a = milnorSymb F a (-1) := by
  have h0 : milnorSymb F a (-a) = 0 := milnorSymb_neg_self F a
  have hdecomp : (-a : Fˣ) = (-1 : Fˣ) * a := (neg_one_mul a).symm
  rw [hdecomp, milnorSymb_mul_right] at h0
  have hneg : milnorSymb F a a = -milnorSymb F a (-1) := eq_neg_of_add_eq_zero_right h0
  rwa [milnor_neg_milnorSymb_neg_one_right] at hneg

/-- Every diagonal Milnor symbol `{a, a}` is 2-torsion: `2 • {a, a} = 0`. -/
theorem two_nsmul_milnorSymb_self (F : Type*) [Field F] (a : Fˣ) :
    2 • milnorSymb F a a = 0 := by
  have hsq : (-1 : Fˣ) * (-1 : Fˣ) = 1 := Units.ext (by norm_num)
  rw [milnorSymb_self, two_nsmul, ← milnorSymb_mul_right, hsq, milnorSymb_one_right]

/-- Additive form of skew-symmetry of Milnor symbols: `{a, b} + {b, a} = 0`. -/
theorem milnorSymb_add_swap (F : Type*) [Field F] (a b : Fˣ) :
    milnorSymb F a b + milnorSymb F b a = 0 := by
  have h0 : milnorSymb F (a * b) (-(a * b)) = 0 := milnorSymb_neg_self F (a * b)
  rw [milnorSymb_mul_left] at h0
  have hleft : milnorSymb F a (-(a * b)) = milnorSymb F a b := by
    have hmul : -(a * b) = (-a) * b := (neg_mul a b).symm
    rw [hmul, milnorSymb_mul_right, milnorSymb_neg_self, zero_add]
  have hright : milnorSymb F b (-(a * b)) = milnorSymb F b a := by
    have hmul : -(a * b) = a * (-b) := (mul_neg a b).symm
    rw [hmul, milnorSymb_mul_right, milnorSymb_neg_self, add_zero]
  rwa [hleft, hright] at h0

/-- Skew-symmetry (graded-commutativity) of Milnor symbols: `{b, a} = -{a, b}`. -/
theorem milnorSymb_swap (F : Type*) [Field F] (a b : Fˣ) :
    milnorSymb F b a = -milnorSymb F a b :=
  eq_neg_of_add_eq_zero_right (milnorSymb_add_swap F a b)

/-- Left diagonal variant: `{a, a} = {-1, a}` for every `a : Fˣ`. -/
theorem milnorSymb_self_left (F : Type*) [Field F] (a : Fˣ) :
    milnorSymb F a a = milnorSymb F (-1) a := by
  have hinv : (-1 : Fˣ)⁻¹ = (-1 : Fˣ) := Units.ext (by norm_num)
  rw [milnorSymb_self, milnorSymb_swap F (-1) a, ← milnorSymb_inv_left, hinv]

/-! ### 3. Mod-$m$ Quotients `MilnorK2Mod F m` and the Divisibility Tower -/

/-- Mod-$m$ quotient $K_2(F)/m K_2(F)$, defined as the quotient of `MilnorK2 F` by `m • id`. -/
@[expose]
def MilnorK2Mod (F : Type*) [Field F] (m : ℕ) : Type _ :=
  MilnorK2 F ⧸ LinearMap.range (m • LinearMap.id : MilnorK2 F →ₗ[ℤ] MilnorK2 F)

/-- Abelian group structure on `MilnorK2Mod F m`. -/
scoped instance instAddCommGroupMilnorK2Mod (F : Type*) [Field F] (m : ℕ) :
    AddCommGroup (MilnorK2Mod F m) :=
  Submodule.Quotient.addCommGroup
    (LinearMap.range (m • LinearMap.id : MilnorK2 F →ₗ[ℤ] MilnorK2 F))

/-- Canonical quotient homomorphism `MilnorK2 F →+ MilnorK2Mod F m`. -/
@[expose]
def milnorK2ToMod (F : Type*) [Field F] (m : ℕ) : MilnorK2 F →+ MilnorK2Mod F m :=
  (LinearMap.range (m • LinearMap.id : MilnorK2 F →ₗ[ℤ] MilnorK2 F)).mkQ.toAddMonoidHom

/-- The mod-$m$ quotient homomorphism `milnorK2ToMod F m` is surjective. -/
theorem milnorK2ToMod_surjective (F : Type*) [Field F] (m : ℕ) :
    Function.Surjective (milnorK2ToMod F m) :=
  Submodule.Quotient.mk_surjective
    (LinearMap.range (m • LinearMap.id : MilnorK2 F →ₗ[ℤ] MilnorK2 F))

/-- Kernel characterization of `milnorK2ToMod F m`: an element vanishes modulo `m` iff it is an
`m`-multiple in `MilnorK2 F`. -/
theorem milnorK2ToMod_eq_zero_iff (F : Type*) [Field F] (m : ℕ) (x : MilnorK2 F) :
    milnorK2ToMod F m x = 0 ↔ ∃ y : MilnorK2 F, m • y = x := by
  let p : Submodule ℤ (MilnorK2 F) :=
    LinearMap.range (m • LinearMap.id : MilnorK2 F →ₗ[ℤ] MilnorK2 F)
  change Submodule.Quotient.mk (p := p) x = (0 : MilnorK2 F ⧸ p) ↔ ∃ y : MilnorK2 F, m • y = x
  rw [Submodule.Quotient.mk_eq_zero]
  change x ∈ LinearMap.range (m • LinearMap.id : MilnorK2 F →ₗ[ℤ] MilnorK2 F) ↔ _
  rw [LinearMap.mem_range]
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq]

/-- Every element of `MilnorK2Mod F m` is annihilated by scalar multiplication by `m`. -/
@[simp] theorem nsmul_milnorK2Mod_eq_zero (F : Type*) [Field F] (m : ℕ) (x : MilnorK2Mod F m) :
    m • x = 0 := by
  obtain ⟨y, rfl⟩ := milnorK2ToMod_surjective F m x
  exact (milnorK2ToMod_eq_zero_iff F m (m • y)).mpr ⟨y, rfl⟩

/-- `ZMod m`-module structure on `MilnorK2Mod F m` induced by `m`-torsion annihilation. -/
scoped instance instModuleZModMilnorK2Mod (F : Type*) [Field F] (m : ℕ) :
    Module (ZMod m) (MilnorK2Mod F m) :=
  AddCommGroup.zmodModule (nsmul_milnorK2Mod_eq_zero F m)

/-- The mod-$m$ Milnor symbol `{a, b}_m` in `MilnorK2Mod F m`. -/
@[expose]
def milnorSymbMod (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) : MilnorK2Mod F m :=
  milnorK2ToMod F m (milnorSymb F a b)

/-- Applying `milnorK2ToMod F m` to `milnorSymb F a b` gives `milnorSymbMod F m a b`. -/
@[simp] theorem milnorK2ToMod_milnorSymb (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) :
    milnorK2ToMod F m (milnorSymb F a b) = milnorSymbMod F m a b := rfl

/-- Left multiplicativity of the mod-$m$ Milnor symbol. -/
theorem milnorSymbMod_mul_left (F : Type*) [Field F] (m : ℕ) (a₁ a₂ b : Fˣ) :
    milnorSymbMod F m (a₁ * a₂) b = milnorSymbMod F m a₁ b + milnorSymbMod F m a₂ b := by
  rw [milnorSymbMod, milnorSymb_mul_left, map_add, milnorK2ToMod_milnorSymb,
    milnorK2ToMod_milnorSymb]

/-- Right multiplicativity of the mod-$m$ Milnor symbol. -/
theorem milnorSymbMod_mul_right (F : Type*) [Field F] (m : ℕ) (a b₁ b₂ : Fˣ) :
    milnorSymbMod F m a (b₁ * b₂) = milnorSymbMod F m a b₁ + milnorSymbMod F m a b₂ := by
  rw [milnorSymbMod, milnorSymb_mul_right, map_add, milnorK2ToMod_milnorSymb,
    milnorK2ToMod_milnorSymb]

/-- Left unit annihilation of the mod-$m$ Milnor symbol. -/
@[simp] theorem milnorSymbMod_one_left (F : Type*) [Field F] (m : ℕ) (b : Fˣ) :
    milnorSymbMod F m 1 b = 0 := by rw [milnorSymbMod, milnorSymb_one_left, map_zero]

/-- Right unit annihilation of the mod-$m$ Milnor symbol. -/
@[simp] theorem milnorSymbMod_one_right (F : Type*) [Field F] (m : ℕ) (a : Fˣ) :
    milnorSymbMod F m a 1 = 0 := by rw [milnorSymbMod, milnorSymb_one_right, map_zero]

/-- Left inversion rule in `MilnorK2Mod F m`: `{a⁻¹, b}_m = -{a, b}_m`. -/
theorem milnorSymbMod_inv_left (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) :
    milnorSymbMod F m a⁻¹ b = -milnorSymbMod F m a b := by
  rw [milnorSymbMod, milnorSymb_inv_left, map_neg, milnorK2ToMod_milnorSymb]

/-- Right inversion rule in `MilnorK2Mod F m`: `{a, b⁻¹}_m = -{a, b}_m`. -/
theorem milnorSymbMod_inv_right (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) :
    milnorSymbMod F m a b⁻¹ = -milnorSymbMod F m a b := by
  rw [milnorSymbMod, milnorSymb_inv_right, map_neg, milnorK2ToMod_milnorSymb]

/-- Left natural-power rule in `MilnorK2Mod F m`: `{a ^ n, b}_m = n • {a, b}_m`. -/
theorem milnorSymbMod_pow_left (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) (n : ℕ) :
    milnorSymbMod F m (a ^ n) b = n • milnorSymbMod F m a b := by
  rw [milnorSymbMod, milnorSymb_pow_left, map_nsmul, milnorK2ToMod_milnorSymb]

/-- Right natural-power rule in `MilnorK2Mod F m`: `{a, b ^ n}_m = n • {a, b}_m`. -/
theorem milnorSymbMod_pow_right (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) (n : ℕ) :
    milnorSymbMod F m a (b ^ n) = n • milnorSymbMod F m a b := by
  rw [milnorSymbMod, milnorSymb_pow_right, map_nsmul, milnorK2ToMod_milnorSymb]

/-- Left `m`-th power annihilation in `MilnorK2Mod F m`: `{a ^ m, b}_m = 0`. -/
@[simp] theorem milnorSymbMod_pow_self_left (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) :
    milnorSymbMod F m (a ^ m) b = 0 := by rw [milnorSymbMod_pow_left, nsmul_milnorK2Mod_eq_zero]

/-- Right `m`-th power annihilation in `MilnorK2Mod F m`: `{a, b ^ m}_m = 0`. -/
@[simp] theorem milnorSymbMod_pow_self_right (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) :
    milnorSymbMod F m a (b ^ m) = 0 := by rw [milnorSymbMod_pow_right, nsmul_milnorK2Mod_eq_zero]

/-- Steinberg vanishing in `MilnorK2Mod F m`: `(a : F) + (b : F) = 1` implies `{a, b}_m = 0`. -/
theorem milnorSymbMod_eq_zero_of_add_eq_one {F : Type*} [Field F] (m : ℕ) {a b : Fˣ}
    (h : (a : F) + (b : F) = 1) : milnorSymbMod F m a b = 0 := by
  rw [milnorSymbMod, milnorSymb_eq_zero_of_add_eq_one h, map_zero]

/-- Anti-self-annihilation in `MilnorK2Mod F m`: `{a, -a}_m = 0`. -/
@[simp] theorem milnorSymbMod_neg_self (F : Type*) [Field F] (m : ℕ) (a : Fˣ) :
    milnorSymbMod F m a (-a) = 0 := by rw [milnorSymbMod, milnorSymb_neg_self, map_zero]

/-- Diagonal identity in `MilnorK2Mod F m`: `{a, a}_m = {a, -1}_m`. -/
theorem milnorSymbMod_self (F : Type*) [Field F] (m : ℕ) (a : Fˣ) :
    milnorSymbMod F m a a = milnorSymbMod F m a (-1) := by
  rw [milnorSymbMod, milnorSymb_self, milnorK2ToMod_milnorSymb]

/-- Skew-symmetry in `MilnorK2Mod F m`: `{b, a}_m = -{a, b}_m`. -/
theorem milnorSymbMod_swap (F : Type*) [Field F] (m : ℕ) (a b : Fˣ) :
    milnorSymbMod F m b a = -milnorSymbMod F m a b := by
  rw [milnorSymbMod, milnorSymb_swap, map_neg, milnorK2ToMod_milnorSymb]

/-- Descent of `f : MilnorK2 F →+ A` into an `m`-torsion abelian group `A` to
`MilnorK2Mod F m →+ A`. -/
@[expose]
def MilnorK2Mod.lift {F : Type*} [Field F] {m : ℕ} {A : Type*} [AddCommGroup A]
    (f : MilnorK2 F →+ A) (hm : ∀ x : A, m • x = 0) : MilnorK2Mod F m →+ A :=
  let p : Submodule ℤ (MilnorK2 F) :=
    LinearMap.range (m • LinearMap.id : MilnorK2 F →ₗ[ℤ] MilnorK2 F)
  have hker : p ≤ LinearMap.ker f.toIntLinearMap := by
    rintro x ⟨y, rfl⟩
    change f (m • y) = 0
    rw [map_nsmul]
    exact hm (f y)
  (p.liftQ f.toIntLinearMap hker).toAddMonoidHom

/-- Evaluation of `MilnorK2Mod.lift` on `milnorK2ToMod F m x`. -/
@[simp] theorem MilnorK2Mod.lift_milnorK2ToMod {F : Type*} [Field F] {m : ℕ} {A : Type*}
    [AddCommGroup A] (f : MilnorK2 F →+ A) (hm : ∀ x : A, m • x = 0) (x : MilnorK2 F) :
    MilnorK2Mod.lift f hm (milnorK2ToMod F m x) = f x := rfl

/-- Universal mod-$m$ symbol descent into an `m`-torsion abelian group `A`. -/
@[expose]
def MilnorK2Mod.liftSymb {F : Type*} [Field F] {m : ℕ} {A : Type*} [AddCommGroup A]
    (φ : Additive Fˣ →+ Additive Fˣ →+ A)
    (hφ : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → φ (Additive.ofMul a) (Additive.ofMul b) = 0)
    (hm : ∀ x : A, m • x = 0) : MilnorK2Mod F m →+ A :=
  MilnorK2Mod.lift (MilnorK2.liftSymb φ hφ) hm

/-- `MilnorK2Mod.liftSymb` evaluates on `milnorSymbMod F m a b` to `φ` on the units. -/
@[simp] theorem MilnorK2Mod.liftSymb_milnorSymbMod {F : Type*} [Field F] {m : ℕ} {A : Type*}
    [AddCommGroup A] (φ : Additive Fˣ →+ Additive Fˣ →+ A)
    (hφ : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → φ (Additive.ofMul a) (Additive.ofMul b) = 0)
    (hm : ∀ x : A, m • x = 0) (a b : Fˣ) :
    MilnorK2Mod.liftSymb φ hφ hm (milnorSymbMod F m a b) =
      φ (Additive.ofMul a) (Additive.ofMul b) := rfl

/-- Induction principle for `MilnorK2Mod F m`. -/
theorem MilnorK2Mod.induction_on {F : Type*} [Field F] {m : ℕ} {P : MilnorK2Mod F m → Prop}
    (x : MilnorK2Mod F m) (hsymb : ∀ a b : Fˣ, P (milnorSymbMod F m a b))
    (hadd : ∀ y z : MilnorK2Mod F m, P y → P z → P (y + z)) : P x := by
  obtain ⟨u, rfl⟩ := milnorK2ToMod_surjective F m x
  refine MilnorK2.induction_on (P := fun s ↦ P (milnorK2ToMod F m s)) u (fun a b ↦ hsymb a b) ?_
  intro y z hy hz
  rw [map_add]
  exact hadd (milnorK2ToMod F m y) (milnorK2ToMod F m z) hy hz

/-- Two additive homomorphisms out of `MilnorK2Mod F m` agree iff they agree on all symbols. -/
theorem MilnorK2Mod.hom_ext {F : Type*} [Field F] {m : ℕ} {A : Type*} [AddCommGroup A]
    {f g : MilnorK2Mod F m →+ A} :
    f = g ↔ ∀ a b : Fˣ, f (milnorSymbMod F m a b) = g (milnorSymbMod F m a b) := by
  refine ⟨fun h a b ↦ by rw [h], fun h ↦ AddMonoidHom.ext fun x ↦ ?_⟩
  refine MilnorK2Mod.induction_on (P := fun z ↦ f z = g z) x (fun a b ↦ h a b) fun y z hy hz ↦ ?_
  rw [map_add, map_add, hy, hz]

/-- Transition homomorphism `MilnorK2Mod F m →+ MilnorK2Mod F d` associated to `d ∣ m`. -/
@[expose]
def milnorK2ModTransition (F : Type*) [Field F] {d m : ℕ} (h : d ∣ m) :
    MilnorK2Mod F m →+ MilnorK2Mod F d :=
  MilnorK2Mod.lift (milnorK2ToMod F d) fun x ↦ by
    obtain ⟨k, rfl⟩ := h
    rw [mul_comm, mul_nsmul, nsmul_milnorK2Mod_eq_zero]

/-- Compatibility of `milnorK2ModTransition` with the projections from `MilnorK2 F`. -/
@[simp] theorem milnorK2ModTransition_milnorK2ToMod (F : Type*) [Field F] {d m : ℕ} (h : d ∣ m)
    (x : MilnorK2 F) :
    milnorK2ModTransition F h (milnorK2ToMod F m x) = milnorK2ToMod F d x := rfl

/-- Compatibility of `milnorK2ModTransition` with mod-$m$ symbols. -/
@[simp] theorem milnorK2ModTransition_milnorSymbMod (F : Type*) [Field F] {d m : ℕ} (h : d ∣ m)
    (a b : Fˣ) :
    milnorK2ModTransition F h (milnorSymbMod F m a b) = milnorSymbMod F d a b := rfl

/-- Every divisibility transition map `milnorK2ModTransition F h` is surjective. -/
theorem milnorK2ModTransition_surjective (F : Type*) [Field F] {d m : ℕ} (h : d ∣ m) :
    Function.Surjective (milnorK2ModTransition F h) := fun y ↦ by
  obtain ⟨x, rfl⟩ := milnorK2ToMod_surjective F d y
  exact ⟨milnorK2ToMod F m x, rfl⟩

/-- Reflexivity of the divisibility transition system. -/
@[simp] theorem milnorK2ModTransition_refl (F : Type*) [Field F] (m : ℕ) :
    milnorK2ModTransition F (dvd_refl m) = AddMonoidHom.id (MilnorK2Mod F m) :=
  MilnorK2Mod.hom_ext.mpr fun _ _ ↦ rfl

/-- Coherent composition of transition homomorphisms along `c ∣ d` and `d ∣ m`. -/
theorem milnorK2ModTransition_comp (F : Type*) [Field F] {c d m : ℕ} (hcd : c ∣ d) (hdm : d ∣ m) :
    (milnorK2ModTransition F hcd).comp (milnorK2ModTransition F hdm) =
      milnorK2ModTransition F (dvd_trans hcd hdm) :=
  MilnorK2Mod.hom_ext.mpr fun _ _ ↦ rfl

/-- Pointwise coherence of `milnorK2ModTransition` along `c ∣ d` and `d ∣ m`. -/
@[simp] theorem milnorK2ModTransition_apply_transition (F : Type*) [Field F] {c d m : ℕ}
    (hcd : c ∣ d) (hdm : d ∣ m) (x : MilnorK2Mod F m) :
    milnorK2ModTransition F hcd (milnorK2ModTransition F hdm x) =
      milnorK2ModTransition F (dvd_trans hcd hdm) x :=
  DFunLike.congr_fun (milnorK2ModTransition_comp F hcd hdm) x

/-! ### 4. Covariant Functoriality and Divisibility over Algebraically Closed Fields -/

/-- Covariant functoriality of `MilnorK2` along a field homomorphism `i : F →+* E`. -/
@[expose]
def MilnorK2.map {F E : Type*} [Field F] [Field E] (i : F →+* E) : MilnorK2 F →+ MilnorK2 E :=
  let uMap : Additive Fˣ →+ Additive Eˣ :=
    { toFun := fun x ↦ Additive.ofMul (Units.map i.toMonoidHom (Additive.toMul x))
      map_zero' := by rw [toMul_zero, map_one, ofMul_one]
      map_add' := fun x y ↦ by rw [toMul_add, map_mul, ofMul_mul] }
  let φ : Additive Fˣ →+ Additive Fˣ →+ MilnorK2 E :=
    { toFun := fun x ↦ (milnorSymbHom E (uMap x)).comp uMap
      map_zero' := AddMonoidHom.ext fun y ↦ by
        simp only [map_zero, AddMonoidHom.zero_comp, AddMonoidHom.zero_apply]
      map_add' := fun x₁ x₂ ↦ AddMonoidHom.ext fun y ↦ by
        simp only [map_add, AddMonoidHom.add_comp, AddMonoidHom.add_apply] }
  MilnorK2.liftSymb φ fun a b h ↦ by
    change milnorSymb E (Units.map i.toMonoidHom a) (Units.map i.toMonoidHom b) = 0
    apply milnorSymb_eq_zero_of_add_eq_one
    change i (a : F) + i (b : F) = 1
    rw [← map_add, h, map_one]

/-- `MilnorK2.map i` sends `{a, b}` in `MilnorK2 F` to `{i a, i b}` in `MilnorK2 E`. -/
@[simp] theorem MilnorK2.map_milnorSymb {F E : Type*} [Field F] [Field E] (i : F →+* E)
    (a b : Fˣ) :
    MilnorK2.map i (milnorSymb F a b) =
      milnorSymb E (Units.map i.toMonoidHom a) (Units.map i.toMonoidHom b) := rfl

/-- Identity functoriality law for `MilnorK2.map`. -/
@[simp] theorem MilnorK2.map_id (F : Type*) [Field F] :
    MilnorK2.map (RingHom.id F) = AddMonoidHom.id (MilnorK2 F) :=
  MilnorK2.hom_ext.mpr fun _ _ ↦ rfl

/-- Composition functoriality law for `MilnorK2.map`. -/
theorem MilnorK2.map_comp {F E L : Type*} [Field F] [Field E] [Field L]
    (j : E →+* L) (i : F →+* E) :
    MilnorK2.map (j.comp i) = (MilnorK2.map j).comp (MilnorK2.map i) :=
  MilnorK2.hom_ext.mpr fun _ _ ↦ rfl

/-- Covariant functoriality of `MilnorK2Mod` along a field homomorphism `i : F →+* E`. -/
@[expose]
def MilnorK2Mod.map {F E : Type*} [Field F] [Field E] (i : F →+* E) (m : ℕ) :
    MilnorK2Mod F m →+ MilnorK2Mod E m :=
  MilnorK2Mod.lift ((milnorK2ToMod E m).comp (MilnorK2.map i)) (nsmul_milnorK2Mod_eq_zero E m)

/-- Compatibility of `MilnorK2Mod.map` with `milnorK2ToMod`. -/
@[simp] theorem MilnorK2Mod.map_milnorK2ToMod {F E : Type*} [Field F] [Field E]
    (i : F →+* E) (m : ℕ) (x : MilnorK2 F) :
    MilnorK2Mod.map i m (milnorK2ToMod F m x) = milnorK2ToMod E m (MilnorK2.map i x) := rfl

/-- `MilnorK2Mod.map i m` sends `{a, b}_m` to `{i a, i b}_m`. -/
@[simp] theorem MilnorK2Mod.map_milnorSymbMod {F E : Type*} [Field F] [Field E]
    (i : F →+* E) (m : ℕ) (a b : Fˣ) :
    MilnorK2Mod.map i m (milnorSymbMod F m a b) =
      milnorSymbMod E m (Units.map i.toMonoidHom a) (Units.map i.toMonoidHom b) := rfl

/-- Identity functoriality law for `MilnorK2Mod.map`. -/
@[simp] theorem MilnorK2Mod.map_id (F : Type*) [Field F] (m : ℕ) :
    MilnorK2Mod.map (RingHom.id F) m = AddMonoidHom.id (MilnorK2Mod F m) :=
  MilnorK2Mod.hom_ext.mpr fun _ _ ↦ rfl

/-- Composition functoriality law for `MilnorK2Mod.map`. -/
theorem MilnorK2Mod.map_comp {F E L : Type*} [Field F] [Field E] [Field L]
    (j : E →+* L) (i : F →+* E) (m : ℕ) :
    MilnorK2Mod.map (j.comp i) m = (MilnorK2Mod.map j m).comp (MilnorK2Mod.map i m) :=
  MilnorK2Mod.hom_ext.mpr fun _ _ ↦ rfl

/-- Naturality of `milnorK2ModTransition` with respect to `MilnorK2Mod.map`. -/
theorem milnorK2ModTransition_map {F E : Type*} [Field F] [Field E]
    (i : F →+* E) {d m : ℕ} (h : d ∣ m) (x : MilnorK2Mod F m) :
    milnorK2ModTransition E h (MilnorK2Mod.map i m x) =
      MilnorK2Mod.map i d (milnorK2ModTransition F h x) := by
  obtain ⟨y, rfl⟩ := milnorK2ToMod_surjective F m x
  rfl

/-- Over an algebraically closed field `F`, every unit `a : Fˣ` admits an `m`-th root in `Fˣ` for
any `m ≥ 1` (`[NeZero m]`). -/
theorem exists_units_pow_eq_of_isAlgClosed (F : Type*) [Field F] [IsAlgClosed F]
    (m : ℕ) [NeZero m] (a : Fˣ) : ∃ u : Fˣ, u ^ m = a := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : F) (Nat.pos_of_ne_zero (NeZero.ne m))
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne m)] at hz
    exact a.ne_zero hz.symm
  refine ⟨Units.mk0 z hz0, Units.ext ?_⟩
  simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using hz

/-- Divisibility of `MilnorK2 F` over an algebraically closed field `F`. -/
theorem exists_nsmul_eq_of_isAlgClosed (F : Type*) [Field F] [IsAlgClosed F]
    (m : ℕ) [NeZero m] (x : MilnorK2 F) : ∃ y : MilnorK2 F, m • y = x := by
  refine MilnorK2.induction_on (P := fun z ↦ ∃ y : MilnorK2 F, m • y = z) x ?_ ?_
  · intro a b
    obtain ⟨u, rfl⟩ := exists_units_pow_eq_of_isAlgClosed F m a
    exact ⟨milnorSymb F u b, (milnorSymb_pow_left F u b m).symm⟩
  · rintro y z ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, smul_add m u v⟩

/-- Over an algebraically closed field `F` with `[NeZero m]`, every mod-$m$ Milnor symbol is `0`. -/
@[simp] theorem milnorSymbMod_eq_zero_of_isAlgClosed (F : Type*) [Field F] [IsAlgClosed F]
    (m : ℕ) [NeZero m] (a b : Fˣ) : milnorSymbMod F m a b = 0 := by
  obtain ⟨u, rfl⟩ := exists_units_pow_eq_of_isAlgClosed F m a
  exact milnorSymbMod_pow_self_left F m u b

/-- Over an algebraically closed field `F` and `m ≥ 1`, `MilnorK2Mod F m` is a subsingleton. -/
theorem subsingleton_milnorK2Mod_of_isAlgClosed (F : Type*) [Field F] [IsAlgClosed F]
    (m : ℕ) [NeZero m] : Subsingleton (MilnorK2Mod F m) := by
  refine Subsingleton.intro fun x y ↦ ?_
  have hzero : ∀ z : MilnorK2Mod F m, z = 0 := fun z ↦
    MilnorK2Mod.induction_on (P := fun w ↦ w = 0) z
      (fun a b ↦ milnorSymbMod_eq_zero_of_isAlgClosed F m a b)
      (fun u v hu hv ↦ by rw [hu, hv, add_zero])
  rw [hzero x, hzero y]

/-- Scoped `Subsingleton` instance on `MilnorK2Mod F m` when `[IsAlgClosed F]` and `[NeZero m]`. -/
scoped instance instSubsingletonMilnorK2ModOfIsAlgClosed (F : Type*) [Field F] [IsAlgClosed F]
    (m : ℕ) [NeZero m] : Subsingleton (MilnorK2Mod F m) :=
  subsingleton_milnorK2Mod_of_isAlgClosed F m

/-! ### 5. Real Hilbert Sign Isomorphism and Non-Vanishing Witnesses over `ℝ` and `ℚ` -/

/-- Sign-character additivity on units of any linearly ordered field. -/
theorem milnor_ordered_sign_mul_add {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableRel (· < · : K → K → Prop)] (a b : Kˣ) :
    (if ((a * b : Kˣ) : K) < 0 then (1 : ZMod 2) else 0) =
      (if (a : K) < 0 then (1 : ZMod 2) else 0) + (if (b : K) < 0 then (1 : ZMod 2) else 0) := by
  rw [Units.val_mul]
  rcases lt_trichotomy (a : K) 0 with ha | ha | ha
  · rcases lt_trichotomy (b : K) 0 with hb | hb | hb
    · have hab : ¬(a : K) * (b : K) < 0 := not_lt.mpr (le_of_lt (mul_pos_of_neg_of_neg ha hb))
      simp only [ha, hb, hab, ↓reduceIte]
      decide
    · exact absurd hb b.ne_zero
    · have hab : (a : K) * (b : K) < 0 := mul_neg_of_neg_of_pos ha hb
      simp only [ha, hab, not_lt.mpr (le_of_lt hb), ↓reduceIte, add_zero]
  · exact absurd ha a.ne_zero
  · rcases lt_trichotomy (b : K) 0 with hb | hb | hb
    · have hab : (a : K) * (b : K) < 0 := mul_neg_of_pos_of_neg ha hb
      simp only [hb, hab, not_lt.mpr (le_of_lt ha), ↓reduceIte, zero_add]
    · exact absurd hb b.ne_zero
    · have hab : ¬(a : K) * (b : K) < 0 := not_lt.mpr (le_of_lt (mul_pos ha hb))
      simp only [not_lt.mpr (le_of_lt ha), not_lt.mpr (le_of_lt hb), hab, ↓reduceIte, add_zero]

/-- Sign homomorphism `Additive ℝˣ →+ ZMod 2` sending positive real units to `0` and negative real
units to `1`. -/
@[expose]
noncomputable def realSignHom : Additive ℝˣ →+ ZMod 2 where
  toFun x := by classical exact if ((Additive.toMul x : ℝˣ) : ℝ) < 0 then 1 else 0
  map_zero' := by
    classical
    change (if ((1 : ℝˣ) : ℝ) < 0 then (1 : ZMod 2) else 0) = 0
    norm_num
  map_add' x y := by
    classical
    exact milnor_ordered_sign_mul_add (Additive.toMul x) (Additive.toMul y)

/-- Evaluation of `realSignHom` on `Additive.ofMul a`. -/
theorem realSignHom_ofMul (a : ℝˣ) :
    realSignHom (Additive.ofMul a) = (by classical exact if (a : ℝ) < 0 then 1 else 0) := rfl

/-- Real Hilbert sign biadditive pairing `Additive ℝˣ →+ Additive ℝˣ →+ ZMod 2`. -/
@[expose]
noncomputable def realSignSymb : Additive ℝˣ →+ Additive ℝˣ →+ ZMod 2 where
  toFun x :=
    { toFun := fun y ↦ realSignHom x * realSignHom y
      map_zero' := by rw [map_zero, mul_zero]
      map_add' := fun y₁ y₂ ↦ by rw [map_add, left_distrib] }
  map_zero' := AddMonoidHom.ext fun y ↦ by
    change realSignHom 0 * realSignHom y = 0
    rw [map_zero, zero_mul]
  map_add' x₁ x₂ := AddMonoidHom.ext fun y ↦ by
    change realSignHom (x₁ + x₂) * realSignHom y =
      realSignHom x₁ * realSignHom y + realSignHom x₂ * realSignHom y
    rw [map_add, right_distrib]

/-- Explicit evaluation of `realSignSymb` as `if (a : ℝ) < 0 ∧ (b : ℝ) < 0 then 1 else 0`. -/
theorem realSignSymb_ofMul (a b : ℝˣ) :
    realSignSymb (Additive.ofMul a) (Additive.ofMul b) =
      (by classical exact if (a : ℝ) < 0 ∧ (b : ℝ) < 0 then 1 else 0) := by
  classical
  change realSignHom (Additive.ofMul a) * realSignHom (Additive.ofMul b) =
    if (a : ℝ) < 0 ∧ (b : ℝ) < 0 then 1 else 0
  rw [realSignHom_ofMul, realSignHom_ofMul]
  by_cases ha : (a : ℝ) < 0
  · by_cases hb : (b : ℝ) < 0
    · simp only [ha, hb, and_self, ↓reduceIte, mul_one]
    · simp only [ha, hb, and_false, ↓reduceIte, mul_zero]
  · simp only [ha, false_and, ↓reduceIte, zero_mul]

/-- The real Hilbert sign pairing vanishes on every Steinberg pair `(a : ℝ) + (b : ℝ) = 1`. -/
theorem realSignSymb_eq_zero_of_add_eq_one (a b : ℝˣ) (h : (a : ℝ) + (b : ℝ) = 1) :
    realSignSymb (Additive.ofMul a) (Additive.ofMul b) = 0 := by
  classical
  rw [realSignSymb_ofMul, ite_eq_right_iff]
  rintro ⟨ha, hb⟩
  linarith

/-- Real Hilbert sign homomorphism `MilnorK2 ℝ →+ ZMod 2`. -/
@[expose]
noncomputable def realHilbertSign : MilnorK2 ℝ →+ ZMod 2 :=
  MilnorK2.liftSymb realSignSymb realSignSymb_eq_zero_of_add_eq_one

/-- Evaluation of `realHilbertSign` on `milnorSymb ℝ a b`. -/
@[simp] theorem realHilbertSign_milnorSymb (a b : ℝˣ) :
    realHilbertSign (milnorSymb ℝ a b) = realSignSymb (Additive.ofMul a) (Additive.ofMul b) := rfl

/-- Mod-2 real Hilbert sign homomorphism `MilnorK2Mod ℝ 2 →+ ZMod 2`. -/
@[expose]
noncomputable def realHilbertSignMod2 : MilnorK2Mod ℝ 2 →+ ZMod 2 :=
  MilnorK2Mod.liftSymb realSignSymb realSignSymb_eq_zero_of_add_eq_one fun x ↦ by
    fin_cases x
    · rfl
    · rfl

/-- Evaluation of `realHilbertSignMod2` on `milnorSymbMod ℝ 2 a b`. -/
@[simp] theorem realHilbertSignMod2_milnorSymbMod (a b : ℝˣ) :
    realHilbertSignMod2 (milnorSymbMod ℝ 2 a b) =
      realSignSymb (Additive.ofMul a) (Additive.ofMul b) := rfl

/-- `realHilbertSign` evaluates to `1` on `milnorSymb ℝ (-1) (-1)`. -/
theorem realHilbertSign_neg_one_neg_one : realHilbertSign (milnorSymb ℝ (-1) (-1)) = 1 := by
  classical
  rw [realHilbertSign_milnorSymb, realSignSymb_ofMul]
  have hneg : ((-1 : ℝˣ) : ℝ) < 0 := by norm_num
  simp only [hneg, and_self, ↓reduceIte]

/-- `realHilbertSignMod2` evaluates to `1` on `milnorSymbMod ℝ 2 (-1) (-1)`. -/
theorem realHilbertSignMod2_neg_one_neg_one :
    realHilbertSignMod2 (milnorSymbMod ℝ 2 (-1) (-1)) = 1 := by
  classical
  rw [realHilbertSignMod2_milnorSymbMod, realSignSymb_ofMul]
  have hneg : ((-1 : ℝˣ) : ℝ) < 0 := by norm_num
  simp only [hneg, and_self, ↓reduceIte]

private lemma milnor_exists_real_sq_of_pos {a : ℝˣ} (ha : 0 < (a : ℝ)) : ∃ u : ℝˣ, u ^ 2 = a := by
  have hs : 0 < √(a : ℝ) := Real.sqrt_pos.mpr ha
  refine ⟨Units.mk0 (√(a : ℝ)) hs.ne', Units.ext ?_⟩
  simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using Real.sq_sqrt ha.le

private lemma milnor_milnorSymbMod_real_two_eq_smul (a b : ℝˣ) :
    milnorSymbMod ℝ 2 a b =
      realHilbertSignMod2 (milnorSymbMod ℝ 2 a b) • milnorSymbMod ℝ 2 (-1) (-1) := by
  classical
  rcases lt_trichotomy (a : ℝ) 0 with ha | ha | ha
  · rcases lt_trichotomy (b : ℝ) 0 with hb | hb | hb
    · have hna : 0 < ((-a : ℝˣ) : ℝ) := by
        rw [Units.val_neg]
        linarith
      have hnb : 0 < ((-b : ℝˣ) : ℝ) := by
        rw [Units.val_neg]
        linarith
      obtain ⟨u, hu⟩ := milnor_exists_real_sq_of_pos hna
      obtain ⟨v, hv⟩ := milnor_exists_real_sq_of_pos hnb
      have ha_eq : a = (-1 : ℝˣ) * u ^ 2 := by rw [hu, neg_one_mul, neg_neg]
      have hb_eq : b = (-1 : ℝˣ) * v ^ 2 := by rw [hv, neg_one_mul, neg_neg]
      have hval : realHilbertSignMod2 (milnorSymbMod ℝ 2 a b) = 1 := by
        rw [realHilbertSignMod2_milnorSymbMod, realSignSymb_ofMul]
        simp only [ha, hb, and_self, ↓reduceIte]
      rw [hval, one_smul]
      conv_lhs => rw [ha_eq, hb_eq]
      rw [milnorSymbMod_mul_left, milnorSymbMod_pow_self_left, add_zero,
        milnorSymbMod_mul_right, milnorSymbMod_pow_self_right, add_zero]
    · exact absurd hb b.ne_zero
    · obtain ⟨v, rfl⟩ := milnor_exists_real_sq_of_pos hb
      have hval : realHilbertSignMod2 (milnorSymbMod ℝ 2 a (v ^ 2)) = 0 := by
        rw [realHilbertSignMod2_milnorSymbMod, realSignSymb_ofMul]
        simp only [not_lt.mpr (le_of_lt hb), and_false, ↓reduceIte]
      rw [hval, zero_smul, milnorSymbMod_pow_self_right]
  · exact absurd ha a.ne_zero
  · obtain ⟨u, rfl⟩ := milnor_exists_real_sq_of_pos ha
    have hval : realHilbertSignMod2 (milnorSymbMod ℝ 2 (u ^ 2) b) = 0 := by
      rw [realHilbertSignMod2_milnorSymbMod, realSignSymb_ofMul]
      simp only [not_lt.mpr (le_of_lt ha), false_and, ↓reduceIte]
    rw [hval, zero_smul, milnorSymbMod_pow_self_left]

/-- Bijectivity of the mod-2 real Hilbert sign homomorphism `realHilbertSignMod2`. -/
theorem milnor_realHilbertSignMod2_bijective : Function.Bijective realHilbertSignMod2 := by
  constructor
  · intro x y hxy
    have hgen : ∀ z : MilnorK2Mod ℝ 2,
        z = realHilbertSignMod2 z • milnorSymbMod ℝ 2 (-1) (-1) := fun z ↦
      MilnorK2Mod.induction_on
        (P := fun w ↦ w = realHilbertSignMod2 w • milnorSymbMod ℝ 2 (-1) (-1)) z
        milnor_milnorSymbMod_real_two_eq_smul
        (fun u v hu hv ↦ by rw [map_add, add_smul, ← hu, ← hv])
    rw [hgen x, hgen y, hxy]
  · intro r
    refine ⟨r • milnorSymbMod ℝ 2 (-1) (-1), ?_⟩
    fin_cases r
    · change realHilbertSignMod2 ((0 : ZMod 2) • milnorSymbMod ℝ 2 (-1) (-1)) = 0
      rw [zero_smul, map_zero]
    · change realHilbertSignMod2 ((1 : ZMod 2) • milnorSymbMod ℝ 2 (-1) (-1)) = 1
      rw [one_smul, realHilbertSignMod2_neg_one_neg_one]

/-- Canonical additive equivalence `MilnorK2Mod ℝ 2 ≃+ ZMod 2` induced by `realHilbertSignMod2`. -/
@[expose]
noncomputable def realHilbertSignMod2Equiv : MilnorK2Mod ℝ 2 ≃+ ZMod 2 :=
  AddEquiv.ofBijective realHilbertSignMod2 milnor_realHilbertSignMod2_bijective

/-- Applying `realHilbertSignMod2Equiv` agrees with `realHilbertSignMod2`. -/
@[simp] theorem realHilbertSignMod2Equiv_apply (x : MilnorK2Mod ℝ 2) :
    realHilbertSignMod2Equiv x = realHilbertSignMod2 x := rfl

/-- Concrete non-vanishing of `milnorSymb ℝ (-1) (-1)` in `MilnorK2 ℝ`. -/
theorem milnorSymb_real_neg_one_ne_zero : milnorSymb ℝ (-1) (-1) ≠ 0 := fun h ↦ by
  have h1 : realHilbertSign (milnorSymb ℝ (-1) (-1)) = 1 := realHilbertSign_neg_one_neg_one
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- Concrete non-vanishing of `milnorSymbMod ℝ 2 (-1) (-1)` in `MilnorK2Mod ℝ 2`. -/
theorem milnorSymbMod_real_two_neg_one_ne_zero : milnorSymbMod ℝ 2 (-1) (-1) ≠ 0 := fun h ↦ by
  have h1 : realHilbertSignMod2 (milnorSymbMod ℝ 2 (-1) (-1)) = 1 :=
    realHilbertSignMod2_neg_one_neg_one
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- Second concrete non-vanishing real symbol: `milnorSymb ℝ (-2) (-3) ≠ 0`. -/
theorem milnorSymb_real_neg_two_neg_three_ne_zero :
    milnorSymb ℝ (Units.mk0 (-2 : ℝ) (by norm_num)) (Units.mk0 (-3 : ℝ) (by norm_num)) ≠ 0 := by
  intro h
  have h1 : realHilbertSign (milnorSymb ℝ (Units.mk0 (-2 : ℝ) (by norm_num))
      (Units.mk0 (-3 : ℝ) (by norm_num))) = 1 := by
    classical
    rw [realHilbertSign_milnorSymb, realSignSymb_ofMul]
    have h2 : ((Units.mk0 (-2 : ℝ) (by norm_num) : ℝˣ) : ℝ) < 0 := by norm_num
    have h3 : ((Units.mk0 (-3 : ℝ) (by norm_num) : ℝˣ) : ℝ) < 0 := by norm_num
    simp only [h2, h3, and_self, ↓reduceIte]
  rw [h, map_zero] at h1
  exact zero_ne_one h1

private lemma milnor_units_map_rat_real_neg_one :
    Units.map (algebraMap ℚ ℝ).toMonoidHom (-1 : ℚˣ) = (-1 : ℝˣ) := Units.ext <| by
  change algebraMap ℚ ℝ ((-1 : ℚˣ) : ℚ) = ((-1 : ℝˣ) : ℝ)
  rw [Units.val_neg, Units.val_one, map_neg, map_one, Units.val_neg, Units.val_one]

/-- Concrete non-vanishing of `milnorSymb ℚ (-1) (-1)` in `MilnorK2 ℚ`, deduced by base-change
along `algebraMap ℚ ℝ : ℚ →+* ℝ`. -/
theorem milnorSymb_rat_neg_one_ne_zero : milnorSymb ℚ (-1) (-1) ≠ 0 := fun h ↦ by
  have hmap : MilnorK2.map (algebraMap ℚ ℝ) (milnorSymb ℚ (-1) (-1)) = milnorSymb ℝ (-1) (-1) := by
    rw [MilnorK2.map_milnorSymb, milnor_units_map_rat_real_neg_one]
  rw [h, map_zero] at hmap
  exact milnorSymb_real_neg_one_ne_zero hmap.symm

/-- Concrete non-vanishing of `milnorSymbMod ℚ 2 (-1) (-1)` in `MilnorK2Mod ℚ 2`. -/
theorem milnorSymbMod_rat_two_neg_one_ne_zero : milnorSymbMod ℚ 2 (-1) (-1) ≠ 0 := fun h ↦ by
  have hmap : MilnorK2Mod.map (algebraMap ℚ ℝ) 2 (milnorSymbMod ℚ 2 (-1) (-1)) =
      milnorSymbMod ℝ 2 (-1) (-1) := by
    rw [MilnorK2Mod.map_milnorSymbMod, milnor_units_map_rat_real_neg_one]
  rw [h, map_zero] at hmap
  exact milnorSymbMod_real_two_neg_one_ne_zero hmap.symm

/-- Concrete non-vanishing of `milnorSymbMod ℚ 4 (-1) (-1)` in `MilnorK2Mod ℚ 4`. -/
theorem milnorSymbMod_rat_four_neg_one_ne_zero : milnorSymbMod ℚ 4 (-1) (-1) ≠ 0 := fun h ↦ by
  have hdvd : (2 : ℕ) ∣ 4 := ⟨2, rfl⟩
  have htr := milnorK2ModTransition_milnorSymbMod ℚ hdvd (-1) (-1)
  rw [h, map_zero] at htr
  exact milnorSymbMod_rat_two_neg_one_ne_zero htr.symm

/-- Concrete Steinberg vanishing over `ℚ`: `{2, -1} = 0` since `2 + (-1) = 1`. -/
theorem milnorSymb_rat_two_neg_one :
    milnorSymb ℚ (Units.mk0 (2 : ℚ) two_ne_zero) (-1) = 0 :=
  milnorSymb_eq_zero_of_add_eq_one (by norm_num)

/-- Concrete Steinberg vanishing over `ℚ`: `{3, -2} = 0` since `3 + (-2) = 1`. -/
theorem milnorSymb_rat_three_neg_two :
    milnorSymb ℚ (Units.mk0 (3 : ℚ) (by norm_num)) (Units.mk0 (-2 : ℚ) (by norm_num)) = 0 :=
  milnorSymb_eq_zero_of_add_eq_one (by norm_num)

/-- Concrete Steinberg vanishing over `ℚ`: `{1/2, 1/2} = 0` since `1/2 + 1/2 = 1`. -/
theorem milnorSymb_rat_half_self :
    milnorSymb ℚ (Units.mk0 (1 / 2 : ℚ) (by norm_num))
      (Units.mk0 (1 / 2 : ℚ) (by norm_num)) = 0 :=
  milnorSymb_eq_zero_of_add_eq_one (by norm_num)

/-- Second concrete non-vanishing rational symbol: `{-2, -1} = {-1, -1} ≠ 0` in `MilnorK2 ℚ`. -/
theorem milnorSymb_rat_neg_two_neg_one_ne_zero :
    milnorSymb ℚ (Units.mk0 (-2 : ℚ) (by norm_num)) (-1) ≠ 0 := by
  have hdecomp : Units.mk0 (-2 : ℚ) (by norm_num) =
      (-1 : ℚˣ) * Units.mk0 (2 : ℚ) two_ne_zero := Units.ext (by norm_num)
  rw [hdecomp, milnorSymb_mul_left, milnorSymb_rat_two_neg_one, add_zero]
  exact milnorSymb_rat_neg_one_ne_zero

/-! ### 6. Sharpness Counterexamples -/

/-- Additive 2-adic valuation homomorphism `Additive ℚˣ →+ ℤ`. -/
@[expose]
noncomputable def ratTwoAdicValHom : Additive ℚˣ →+ ℤ where
  toFun x := padicValRat 2 ((Additive.toMul x : ℚˣ) : ℚ)
  map_zero' := by
    change padicValRat 2 ((1 : ℚˣ) : ℚ) = 0
    rw [Units.val_one, padicValRat.one]
  map_add' x y := by
    have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    change padicValRat 2 (((Additive.toMul x * Additive.toMul y : ℚˣ) : ℚ)) = _
    rw [Units.val_mul]
    exact padicValRat.mul (Additive.toMul x).ne_zero (Additive.toMul y).ne_zero

/-- The 2-adic valuation homomorphism sends `2 ∈ ℚˣ` to `1 : ℤ`. -/
@[simp] theorem ratTwoAdicValHom_two :
    ratTwoAdicValHom (Additive.ofMul (Units.mk0 (2 : ℚ) two_ne_zero)) = 1 :=
  padicValRat.self (p := 2) one_lt_two

/-- The 2-adic valuation homomorphism sends `-1 ∈ ℚˣ` to `0 : ℤ`. -/
@[simp] theorem ratTwoAdicValHom_neg_one : ratTwoAdicValHom (Additive.ofMul (-1 : ℚˣ)) = 0 := by
  change padicValRat 2 (-1 : ℚ) = 0
  rw [padicValRat.neg, padicValRat.one]

/-- Rational sign homomorphism `Additive ℚˣ →+ ZMod 2`. -/
@[expose]
def ratSignHom : Additive ℚˣ →+ ZMod 2 where
  toFun x := if ((Additive.toMul x : ℚˣ) : ℚ) < 0 then 1 else 0
  map_zero' := by
    change (if ((1 : ℚˣ) : ℚ) < 0 then (1 : ZMod 2) else 0) = 0
    norm_num
  map_add' x y := milnor_ordered_sign_mul_add (Additive.toMul x) (Additive.toMul y)

/-- `ratSignHom` sends `-1 ∈ ℚˣ` to `1 : ZMod 2`. -/
@[simp] theorem ratSignHom_neg_one : ratSignHom (Additive.ofMul (-1 : ℚˣ)) = 1 := by
  change (if (-1 : ℚ) < 0 then (1 : ZMod 2) else 0) = 1
  norm_num

/-- `ratSignHom` sends `2 ∈ ℚˣ` to `0 : ZMod 2`. -/
@[simp] theorem ratSignHom_two :
    ratSignHom (Additive.ofMul (Units.mk0 (2 : ℚ) two_ne_zero)) = 0 := by
  change (if (2 : ℚ) < 0 then (1 : ZMod 2) else 0) = 0
  norm_num

/-- Tensor-product `ℤ`-linear projection `(Additive ℚˣ ⊗[ℤ] Additive ℚˣ) →ₗ[ℤ] (ℤ ⊗[ℤ] ZMod 2)`. -/
@[expose]
noncomputable def ratValSignTensorMap : (Additive ℚˣ ⊗[ℤ] Additive ℚˣ) →ₗ[ℤ] (ℤ ⊗[ℤ] ZMod 2) :=
  TensorProduct.map ratTwoAdicValHom.toIntLinearMap ratSignHom.toIntLinearMap

/-- Evaluation of `ratValSignTensorMap` on a pure tensor of rational units. -/
@[simp] theorem ratValSignTensorMap_tmul (a b : ℚˣ) :
    ratValSignTensorMap (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b) =
      ratTwoAdicValHom (Additive.ofMul a) ⊗ₜ[ℤ] ratSignHom (Additive.ofMul b) := rfl

/-- Composite additive homomorphism `(Additive ℚˣ ⊗[ℤ] Additive ℚˣ) →+ ZMod 2`. -/
@[expose]
noncomputable def ratValSignProj : (Additive ℚˣ ⊗[ℤ] Additive ℚˣ) →+ ZMod 2 :=
  (TensorProduct.lid ℤ (ZMod 2)).toAddEquiv.toAddMonoidHom.comp ratValSignTensorMap.toAddMonoidHom

/-- Evaluation of `ratValSignProj` on a pure tensor of rational units. -/
@[simp] theorem ratValSignProj_tmul (a b : ℚˣ) :
    ratValSignProj (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b) =
      ratTwoAdicValHom (Additive.ofMul a) • ratSignHom (Additive.ofMul b) :=
  TensorProduct.lid_tmul (ratSignHom (Additive.ofMul b)) (ratTwoAdicValHom (Additive.ofMul a))

/-- `ratValSignProj` evaluates to `1` on `Additive.ofMul 2 ⊗ₜ[ℤ] Additive.ofMul (-1)`. -/
theorem ratValSignProj_two_neg_one :
    ratValSignProj
      (Additive.ofMul (Units.mk0 (2 : ℚ) two_ne_zero) ⊗ₜ[ℤ] Additive.ofMul (-1 : ℚˣ)) = 1 := by
  rw [ratValSignProj_tmul, ratTwoAdicValHom_two, ratSignHom_neg_one, one_smul]

/-- `ratValSignProj` evaluates to `0` on `Additive.ofMul (-1) ⊗ₜ[ℤ] Additive.ofMul (-1)`. -/
theorem ratValSignProj_neg_one_neg_one :
    ratValSignProj (Additive.ofMul (-1 : ℚˣ) ⊗ₜ[ℤ] Additive.ofMul (-1 : ℚˣ)) = 0 := by
  rw [ratValSignProj_tmul, ratTwoAdicValHom_neg_one, zero_smul]

/-- Sharpness witness 1a: in `Additive ℚˣ ⊗[ℤ] Additive ℚˣ`, the Steinberg generator
`Additive.ofMul 2 ⊗ₜ[ℤ] Additive.ofMul (-1)` is non-zero, while `milnorSymb ℚ 2 (-1) = 0`. -/
theorem tmul_rat_two_neg_one_ne_zero :
    (Additive.ofMul (Units.mk0 (2 : ℚ) two_ne_zero) ⊗ₜ[ℤ] Additive.ofMul (-1 : ℚˣ)) ≠ 0 :=
  fun h ↦ by
    have h1 := ratValSignProj_two_neg_one
    rw [h, map_zero] at h1
    exact zero_ne_one h1

/-- Sharpness witness 1b: `steinbergRelSubmodule ℚ` is strictly non-trivial (`≠ ⊥`). -/
theorem steinbergRelSubmodule_rat_ne_bot : steinbergRelSubmodule ℚ ≠ ⊥ := fun hbot ↦ by
  have hmem : Additive.ofMul (Units.mk0 (2 : ℚ) two_ne_zero) ⊗ₜ[ℤ] Additive.ofMul (-1 : ℚˣ) ∈
      steinbergRelSubmodule ℚ := tmul_mem_steinbergRelSubmodule (by norm_num)
  rw [hbot, Submodule.mem_bot] at hmem
  exact tmul_rat_two_neg_one_ne_zero hmem

/-- Sharpness witness 1c: `ratValSignProj` does not factor through `MilnorK2 ℚ`, showing the
Steinberg hypothesis in `MilnorK2.liftSymb` is essential. -/
theorem not_exists_factor_ratValSignProj :
    ¬∃ f : MilnorK2 ℚ →+ ZMod 2, f.comp (milnorK2Mk ℚ) = ratValSignProj := by
  rintro ⟨f, hf⟩
  have hcomp := DFunLike.congr_fun hf
    (Additive.ofMul (Units.mk0 (2 : ℚ) two_ne_zero) ⊗ₜ[ℤ] Additive.ofMul (-1 : ℚˣ))
  rw [AddMonoidHom.comp_apply, ratValSignProj_two_neg_one, milnorK2Mk_tmul_ofMul,
    milnorSymb_rat_two_neg_one, map_zero] at hcomp
  exact zero_ne_one hcomp

/-- Concrete non-triviality of `MilnorK2 ℝ` and `MilnorK2 ℚ`. -/
theorem nontrivial_milnorK2_real_and_rat : Nontrivial (MilnorK2 ℝ) ∧ Nontrivial (MilnorK2 ℚ) :=
  ⟨⟨milnorSymb ℝ (-1) (-1), 0, milnorSymb_real_neg_one_ne_zero⟩,
   ⟨milnorSymb ℚ (-1) (-1), 0, milnorSymb_rat_neg_one_ne_zero⟩⟩

/-- Concrete membership witness in `steinbergRelSubmodule ℝ` from `1/2 + 1/2 = 1`. -/
theorem tmul_real_half_self_mem_steinbergRelSubmodule :
    (Additive.ofMul (Units.mk0 (1 / 2 : ℝ) (by norm_num)) ⊗ₜ[ℤ]
      Additive.ofMul (Units.mk0 (1 / 2 : ℝ) (by norm_num))) ∈ steinbergRelSubmodule ℝ :=
  tmul_mem_steinbergRelSubmodule (by norm_num)

/-- Base-change along `algebraMap ℝ ℂ : ℝ →+* ℂ` is not injective on `MilnorK2Mod · 2`, since
`milnorSymbMod ℝ 2 (-1) (-1) ≠ 0` maps to `0` in `MilnorK2Mod ℂ 2`. -/
theorem milnorK2Mod_map_real_complex_two_not_injective :
    ¬Function.Injective (MilnorK2Mod.map (algebraMap ℝ ℂ) 2) := fun hinj ↦
  milnorSymbMod_real_two_neg_one_ne_zero
    (hinj ((subsingleton_milnorK2Mod_of_isAlgClosed ℂ 2).elim _ _))

/-- Sharpness witness 2: `MilnorK2Mod ℚ 2` is `Nontrivial`, whereas `MilnorK2Mod ℂ 2` is a
`Subsingleton`, showing necessity of non-algebraic-closure for non-vanishing mod-$m$ $K_2$. -/
theorem nontrivial_milnorK2Mod_rat_two_and_subsingleton_complex :
    Nontrivial (MilnorK2Mod ℚ 2) ∧ Subsingleton (MilnorK2Mod ℂ 2) :=
  ⟨⟨milnorSymbMod ℚ 2 (-1) (-1), 0, milnorSymbMod_rat_two_neg_one_ne_zero⟩,
   subsingleton_milnorK2Mod_of_isAlgClosed ℂ 2⟩

end PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol

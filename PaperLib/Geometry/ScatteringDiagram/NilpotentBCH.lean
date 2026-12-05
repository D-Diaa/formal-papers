module

public import PaperLib.Geometry.ScatteringDiagram.BakerCampbellHausdorff
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import TauCeti.Algebra.Lie.Rat

/-!
# Nilpotent Baker--Campbell--Hausdorff Groups, Low-Class Formulas, and Realizations

Given a nilpotent Lie ring $L$ equipped with a $\mathbb{Q}$-module structure, this module equips
the formal exponential carrier `TauCeti.NilpotentBCHGroup` ($\mathrm{Exp}(L)$) with its BCH group
multiplication `TauCeti.bchMul`, proves functoriality across Lie homomorphisms, characterizes
commutation and the group center, derives the commuting, abelian, class-two, and five-factor
pentagon identities, constructs the associative unit group realization into any unital associative
$\mathbb{Q}$-algebra with a two-sided nilpotent ideal, and records `[Nontrivial]` non-abelian
witnesses on the three-dimensional rational Heisenberg Lie algebra.

## Main declarations

* `TauCeti.NilpotentBCHGroup`, `TauCeti.NilpotentBCHGroup.exp`, `TauCeti.NilpotentBCHGroup.log`,
  `TauCeti.NilpotentBCHGroup.expEquiv`, `TauCeti.NilpotentBCHGroup.instGroup`: the nilpotent BCH
  group $\mathrm{Exp}(L)$ and its exponential/logarithm bijection.
* `TauCeti.NilpotentBCHGroup.map`, `TauCeti.NilpotentBCHGroup.mapEquiv`,
  `TauCeti.NilpotentBCHGroup.commute_exp_iff`, `TauCeti.NilpotentBCHGroup.mem_center_iff`:
  functorial group homomorphisms, commutation equivalence, and center characterization.
* `TauCeti.bchMul_of_commute`, `TauCeti.NilpotentBCHGroup.expMulEquiv`,
  `TauCeti.bchMul_of_classTwo`, `TauCeti.bchMul_of_lowerCentralSeries_two_eq_bot`,
  `TauCeti.NilpotentBCHGroup.commutatorElement_exp_of_classTwo`,
  `TauCeti.NilpotentBCHGroup.exp_mul_exp_of_classTwo`,
  `TauCeti.NilpotentBCHGroup.pentagon_of_classTwo`,
  `TauCeti.NilpotentBCHGroup.pentagon_conjugate_of_classTwo`: commuting, abelian, class-two, and
  five-factor pentagon laws.
* `TauCeti.NilpotentBCHGroup.liftAssocUnits`,
  `TauCeti.NilpotentBCHGroup.exp_apply_bchMul_of_mapsTo_ideal`: associative nilpotent unit
  realizations, together with `TauCeti.heisenberg` witnesses.
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- The nilpotent Baker--Campbell--Hausdorff group $\mathrm{Exp}(L)$ associated to a Lie ring `L`,
wrapped via a single-field exponential constructor so additive and group notations never collide. -/
@[ext]
structure NilpotentBCHGroup (L : Type v) : Type v where
  /-- Formal logarithm extracting the underlying Lie algebra element. -/
  log : L

namespace NilpotentBCHGroup

/-- Formal exponential map $\exp \colon L \to \mathrm{Exp}(L)$. -/
def exp {L : Type v} (x : L) : NilpotentBCHGroup L := ⟨x⟩

/-- Definitional expansion of `TauCeti.NilpotentBCHGroup.exp`. -/
theorem exp_def {L : Type v} (x : L) : exp x = ⟨x⟩ := rfl

/-- Left inverse: `log (exp x) = x` in `NilpotentBCHGroup L`. -/
@[simp, grind =] theorem log_exp {L : Type v} (x : L) : (exp x).log = x := rfl

/-- Right inverse: `exp (log g) = g` in `NilpotentBCHGroup L`. -/
@[simp, grind =] theorem exp_log {L : Type v} (g : NilpotentBCHGroup L) : exp g.log = g := rfl

/-- The bijection `exp : L ≃ NilpotentBCHGroup L` with inverse `log`. -/
def expEquiv (L : Type v) : L ≃ NilpotentBCHGroup L := ⟨exp, log, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional expansion of `TauCeti.NilpotentBCHGroup.expEquiv`. -/
theorem expEquiv_def (L : Type v) :
    expEquiv L = ⟨exp, log, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Forward action of `NilpotentBCHGroup.expEquiv` is `exp`. -/
@[simp, grind =] theorem expEquiv_apply {L : Type v} (x : L) : expEquiv L x = exp x := rfl

/-- Inverse action of `NilpotentBCHGroup.expEquiv` is `log`. -/
@[simp, grind =] theorem expEquiv_symm_apply {L : Type v} (g : NilpotentBCHGroup L) :
    (expEquiv L).symm g = g.log := rfl

/-- `NilpotentBCHGroup L` is nontrivial whenever `L` is nontrivial. -/
instance instNontrivial {L : Type v} [Nontrivial L] : Nontrivial (NilpotentBCHGroup L) :=
  (expEquiv L).symm.nontrivial

section GroupStructure

private theorem exp_bchMul_in_trunc {L : Type v} [LieRing L] [LieAlgebra ℚ L]
    [LieRing.IsNilpotent L] (N : ℕ) (x y : L) :
    IsNilpotent.exp (truncatedEnvelopingLieHom ℚ L N (bchMul x y)) =
      IsNilpotent.exp (truncatedEnvelopingLieHom ℚ L N x) *
        IsNilpotent.exp (truncatedEnvelopingLieHom ℚ L N y) := by
  rw [truncatedEnvelopingLieHom_rat_bchMul,
    IsNilpotent.exp_log (isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom ℚ L N x y)]

variable {L : Type v} [LieRing L] [Module ℚ L] [LieRing.IsNilpotent L]

/-- Left identity law `bchMul 0 x = x` for Baker--Campbell--Hausdorff multiplication. -/
@[simp, grind =]
theorem _root_.TauCeti.bchMul_zero_left (x : L) : bchMul 0 x = x := by
  let _ : LieAlgebra ℚ L := lieAlgebraRatOfModule L
  obtain ⟨N, hN, hL⟩ := exists_nilpotency_cutoff_rat L
  apply truncatedEnvelopingLieHom_injective ℚ L hN hL
  rw [truncatedEnvelopingLieHom_rat_bchMul, map_zero, IsNilpotent.exp_zero, one_mul,
    IsNilpotent.log_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L N x)]

/-- Right identity law `bchMul x 0 = x` for Baker--Campbell--Hausdorff multiplication. -/
@[simp, grind =]
theorem _root_.TauCeti.bchMul_zero_right (x : L) : bchMul x 0 = x := by
  let _ : LieAlgebra ℚ L := lieAlgebraRatOfModule L
  obtain ⟨N, hN, hL⟩ := exists_nilpotency_cutoff_rat L
  apply truncatedEnvelopingLieHom_injective ℚ L hN hL
  rw [truncatedEnvelopingLieHom_rat_bchMul, map_zero, IsNilpotent.exp_zero, mul_one,
    IsNilpotent.log_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L N x)]

/-- Left inverse law `bchMul (-x) x = 0` for Baker--Campbell--Hausdorff multiplication. -/
@[simp, grind =]
theorem _root_.TauCeti.bchMul_neg_left (x : L) : bchMul (-x) x = 0 := by
  let _ : LieAlgebra ℚ L := lieAlgebraRatOfModule L
  obtain ⟨N, hN, hL⟩ := exists_nilpotency_cutoff_rat L
  apply truncatedEnvelopingLieHom_injective ℚ L hN hL
  rw [truncatedEnvelopingLieHom_rat_bchMul, map_neg,
    IsNilpotent.exp_neg_mul_exp_self (isNilpotent_truncatedEnvelopingLieHom ℚ L N x),
    IsNilpotent.log_one, map_zero]

/-- Right inverse law `bchMul x (-x) = 0` for Baker--Campbell--Hausdorff multiplication. -/
@[simp, grind =]
theorem _root_.TauCeti.bchMul_neg_right (x : L) : bchMul x (-x) = 0 := by
  let _ : LieAlgebra ℚ L := lieAlgebraRatOfModule L
  obtain ⟨N, hN, hL⟩ := exists_nilpotency_cutoff_rat L
  apply truncatedEnvelopingLieHom_injective ℚ L hN hL
  rw [truncatedEnvelopingLieHom_rat_bchMul, map_neg,
    IsNilpotent.exp_mul_exp_neg_self (isNilpotent_truncatedEnvelopingLieHom ℚ L N x),
    IsNilpotent.log_one, map_zero]

/-- Associativity of Baker--Campbell--Hausdorff multiplication `TauCeti.bchMul`. -/
theorem _root_.TauCeti.bchMul_assoc (x y z : L) :
    bchMul (bchMul x y) z = bchMul x (bchMul y z) := by
  let _ : LieAlgebra ℚ L := lieAlgebraRatOfModule L
  obtain ⟨N, hN, hL⟩ := exists_nilpotency_cutoff_rat L
  apply truncatedEnvelopingLieHom_injective ℚ L hN hL
  rw [← IsNilpotent.log_exp
        (isNilpotent_truncatedEnvelopingLieHom ℚ L N (bchMul (bchMul x y) z)),
      ← IsNilpotent.log_exp
        (isNilpotent_truncatedEnvelopingLieHom ℚ L N (bchMul x (bchMul y z))),
      exp_bchMul_in_trunc, exp_bchMul_in_trunc, exp_bchMul_in_trunc, exp_bchMul_in_trunc,
      mul_assoc]

/-- Baker--Campbell--Hausdorff group structure on `TauCeti.NilpotentBCHGroup L`. -/
noncomputable instance instGroup : Group (NilpotentBCHGroup L) where
  one := exp 0
  mul g h := exp (bchMul g.log h.log)
  inv g := exp (-g.log)
  mul_assoc a b c := NilpotentBCHGroup.ext (bchMul_assoc a.log b.log c.log)
  one_mul a := NilpotentBCHGroup.ext (bchMul_zero_left a.log)
  mul_one a := NilpotentBCHGroup.ext (bchMul_zero_right a.log)
  inv_mul_cancel a := NilpotentBCHGroup.ext (bchMul_neg_left a.log)

/-- Default identity element `1 = exp 0` of `TauCeti.NilpotentBCHGroup L`. -/
noncomputable instance instInhabited : Inhabited (NilpotentBCHGroup L) := ⟨1⟩

/-- Formal exponential of `0` is the group identity `1`. -/
@[simp, grind =] theorem exp_zero : exp (0 : L) = 1 := rfl

/-- Formal logarithm of `1` is `0`. -/
@[simp, grind =] theorem log_one : (1 : NilpotentBCHGroup L).log = 0 := rfl

/-- Product of exponentials in `NilpotentBCHGroup L` is `exp (bchMul x y)`. -/
@[simp, grind =] theorem exp_mul_exp (x y : L) : exp x * exp y = exp (bchMul x y) := rfl

/-- Logarithm of a product in `NilpotentBCHGroup L` is `bchMul g.log h.log`. -/
@[simp, grind =] theorem log_mul (g h : NilpotentBCHGroup L) :
    (g * h).log = bchMul g.log h.log := rfl

/-- Group inverse of `exp x` in `NilpotentBCHGroup L` is `exp (-x)`. -/
@[simp, grind =] theorem inv_exp (x : L) : (exp x)⁻¹ = exp (-x) := rfl

/-- Formal exponential of `-x` equals `(exp x)⁻¹` in `NilpotentBCHGroup L`. -/
theorem exp_neg (x : L) : exp (-x) = (exp x)⁻¹ := rfl

/-- Logarithm of a group inverse in `NilpotentBCHGroup L` is `-g.log`. -/
@[simp, grind =] theorem log_inv (g : NilpotentBCHGroup L) : g⁻¹.log = -g.log := rfl

/-- `exp x = 1` in `NilpotentBCHGroup L` if and only if `x = 0`. -/
@[simp, grind =]
theorem exp_eq_one_iff {x : L} : exp x = 1 ↔ x = 0 :=
  ⟨fun h ↦ by simpa using congrArg log h, fun h ↦ by rw [h, exp_zero]⟩

end GroupStructure

section Functoriality

/-- Functorial group homomorphism $\mathrm{Exp}(f) \colon \mathrm{Exp}(L_1) \to \mathrm{Exp}(L_2)$
induced by a Lie homomorphism `f : L₁ →ₗ⁅R⁆ L₂`. -/
noncomputable def map {R : Type u} [CommRing R] {L₁ : Type v} {L₂ : Type w}
    [LieRing L₁] [Module ℚ L₁] [LieRing.IsNilpotent L₁] [LieAlgebra R L₁]
    [LieRing L₂] [Module ℚ L₂] [LieRing.IsNilpotent L₂] [LieAlgebra R L₂]
    (f : L₁ →ₗ⁅R⁆ L₂) : NilpotentBCHGroup L₁ →* NilpotentBCHGroup L₂ where
  toFun g := exp (f g.log)
  map_one' := by simp
  map_mul' g h := NilpotentBCHGroup.ext (map_bchMul f g.log h.log)

/-- Definitional expansion of `TauCeti.NilpotentBCHGroup.map`. -/
theorem map_def {R : Type u} [CommRing R] {L₁ : Type v} {L₂ : Type w}
    [LieRing L₁] [Module ℚ L₁] [LieRing.IsNilpotent L₁] [LieAlgebra R L₁]
    [LieRing L₂] [Module ℚ L₂] [LieRing.IsNilpotent L₂] [LieAlgebra R L₂]
    (f : L₁ →ₗ⁅R⁆ L₂) (g : NilpotentBCHGroup L₁) :
    map f g = exp (f g.log) := rfl

/-- Functorial action of `NilpotentBCHGroup.map f` on `exp x`. -/
@[simp, grind =]
theorem map_exp {R : Type u} [CommRing R] {L₁ : Type v} {L₂ : Type w}
    [LieRing L₁] [Module ℚ L₁] [LieRing.IsNilpotent L₁] [LieAlgebra R L₁]
    [LieRing L₂] [Module ℚ L₂] [LieRing.IsNilpotent L₂] [LieAlgebra R L₂]
    (f : L₁ →ₗ⁅R⁆ L₂) (x : L₁) : map f (exp x) = exp (f x) := rfl

/-- Logarithm commutes with `NilpotentBCHGroup.map f`. -/
@[simp, grind =]
theorem log_map {R : Type u} [CommRing R] {L₁ : Type v} {L₂ : Type w}
    [LieRing L₁] [Module ℚ L₁] [LieRing.IsNilpotent L₁] [LieAlgebra R L₁]
    [LieRing L₂] [Module ℚ L₂] [LieRing.IsNilpotent L₂] [LieAlgebra R L₂]
    (f : L₁ →ₗ⁅R⁆ L₂) (g : NilpotentBCHGroup L₁) : (map f g).log = f g.log := rfl

/-- `NilpotentBCHGroup.map` sends the identity Lie homomorphism to `MonoidHom.id`. -/
@[simp, grind =]
theorem map_id {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [Module ℚ L] [LieRing.IsNilpotent L] [LieAlgebra R L] :
    map (LieHom.id : L →ₗ⁅R⁆ L) = MonoidHom.id (NilpotentBCHGroup L) := by ext; rfl

/-- `NilpotentBCHGroup.map` preserves composition of Lie homomorphisms. -/
@[simp, grind =]
theorem map_comp {R : Type u} [CommRing R] {L₁ L₂ L₃ : Type*}
    [LieRing L₁] [Module ℚ L₁] [LieRing.IsNilpotent L₁] [LieAlgebra R L₁]
    [LieRing L₂] [Module ℚ L₂] [LieRing.IsNilpotent L₂] [LieAlgebra R L₂]
    [LieRing L₃] [Module ℚ L₃] [LieRing.IsNilpotent L₃] [LieAlgebra R L₃]
    (g : L₂ →ₗ⁅R⁆ L₃) (f : L₁ →ₗ⁅R⁆ L₂) :
    map (g.comp f) = (map g).comp (map f) := by ext; rfl

/-- `NilpotentBCHGroup.map` preserves surjectivity of Lie homomorphisms. -/
theorem map_surjective {R : Type u} [CommRing R] {L₁ : Type v} {L₂ : Type w}
    [LieRing L₁] [Module ℚ L₁] [LieRing.IsNilpotent L₁] [LieAlgebra R L₁]
    [LieRing L₂] [Module ℚ L₂] [LieRing.IsNilpotent L₂] [LieAlgebra R L₂]
    {f : L₁ →ₗ⁅R⁆ L₂} (hf : Function.Surjective f) : Function.Surjective (map f) := fun h ↦ by
  obtain ⟨x, hx⟩ := hf h.log
  exact ⟨exp x, NilpotentBCHGroup.ext hx⟩

/-- `NilpotentBCHGroup.map` preserves injectivity of Lie homomorphisms. -/
theorem map_injective {R : Type u} [CommRing R] {L₁ : Type v} {L₂ : Type w}
    [LieRing L₁] [Module ℚ L₁] [LieRing.IsNilpotent L₁] [LieAlgebra R L₁]
    [LieRing L₂] [Module ℚ L₂] [LieRing.IsNilpotent L₂] [LieAlgebra R L₂]
    {f : L₁ →ₗ⁅R⁆ L₂} (hf : Function.Injective f) : Function.Injective (map f) :=
  fun _ _ h ↦ NilpotentBCHGroup.ext (hf (congrArg log h))

/-- `NilpotentBCHGroup.map f g = 1` if and only if `f g.log = 0`. -/
@[simp, grind =]
theorem map_eq_one_iff {R : Type u} [CommRing R] {L₁ : Type v} {L₂ : Type w}
    [LieRing L₁] [Module ℚ L₁] [LieRing.IsNilpotent L₁] [LieAlgebra R L₁]
    [LieRing L₂] [Module ℚ L₂] [LieRing.IsNilpotent L₂] [LieAlgebra R L₂]
    (f : L₁ →ₗ⁅R⁆ L₂) (g : NilpotentBCHGroup L₁) :
    map f g = 1 ↔ f g.log = 0 := by
  rw [NilpotentBCHGroup.ext_iff, log_map, log_one]

/-- Kernel membership for `NilpotentBCHGroup.map f` corresponds to `g.log ∈ f.ker`. -/
@[grind =]
theorem mem_ker_map_iff {R : Type u} [CommRing R] {L₁ : Type v} {L₂ : Type w}
    [LieRing L₁] [Module ℚ L₁] [LieRing.IsNilpotent L₁] [LieAlgebra R L₁]
    [LieRing L₂] [Module ℚ L₂] [LieRing.IsNilpotent L₂] [LieAlgebra R L₂]
    (f : L₁ →ₗ⁅R⁆ L₂) (g : NilpotentBCHGroup L₁) :
    g ∈ (map f).ker ↔ g.log ∈ f.ker := by
  rw [MonoidHom.mem_ker, LieHom.mem_ker, map_eq_one_iff]

/-- Group isomorphism $\mathrm{Exp}(L_1) \simeq^\ast \mathrm{Exp}(L_2)$ induced by a Lie
isomorphism `e : L₁ ≃ₗ⁅R⁆ L₂`. -/
noncomputable def mapEquiv {R : Type u} [CommRing R] {L₁ : Type v} {L₂ : Type w}
    [LieRing L₁] [Module ℚ L₁] [LieRing.IsNilpotent L₁] [LieAlgebra R L₁]
    [LieRing L₂] [Module ℚ L₂] [LieRing.IsNilpotent L₂] [LieAlgebra R L₂]
    (e : L₁ ≃ₗ⁅R⁆ L₂) : NilpotentBCHGroup L₁ ≃* NilpotentBCHGroup L₂ :=
  MonoidHom.toMulEquiv (map (e : L₁ →ₗ⁅R⁆ L₂)) (map (e.symm : L₂ →ₗ⁅R⁆ L₁))
    (by ext g; exact e.symm_apply_apply g.log)
    (by ext g; exact e.apply_symm_apply g.log)

end Functoriality

end NilpotentBCHGroup

/-! ### 4. Commuting, abelian, class-two, pentagon, and associative realization laws -/

section CommutingAndLowClass

variable {L : Type v} [LieRing L] [Module ℚ L] [LieRing.IsNilpotent L]

/-- If `⁅x, y⁆ = 0` in `L`, then `bchMul x y = x + y`. -/
theorem bchMul_of_commute {x y : L} (hxy : ⁅x, y⁆ = 0) : bchMul x y = x + y := by
  let _ : LieAlgebra ℚ L := lieAlgebraRatOfModule L
  obtain ⟨N, hN, hL⟩ := exists_nilpotency_cutoff_rat L
  apply truncatedEnvelopingLieHom_injective ℚ L hN hL
  have hcomm : Commute (truncatedEnvelopingLieHom ℚ L N x)
      (truncatedEnvelopingLieHom ℚ L N y) := by
    rw [Commute, SemiconjBy, ← sub_eq_zero, ← LieRing.of_associative_ring_bracket,
      ← LieHom.map_lie, hxy, map_zero]
  rw [truncatedEnvelopingLieHom_rat_bchMul,
    ← IsNilpotent.exp_add_of_commute hcomm (isNilpotent_truncatedEnvelopingLieHom ℚ L N x)
      (isNilpotent_truncatedEnvelopingLieHom ℚ L N y),
    ← map_add, IsNilpotent.log_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L N (x + y))]

/-- Two elements in a nilpotent `ℚ`-Lie ring commute under `bchMul` if and only if their Lie
bracket vanishes. -/
theorem bchMul_comm_iff {x y : L} : bchMul x y = bchMul y x ↔ ⁅x, y⁆ = 0 := by
  refine ⟨fun h ↦ ?_, fun hxy ↦ ?_⟩
  · let _ : LieAlgebra ℚ L := lieAlgebraRatOfModule L
    obtain ⟨N, hN, hL⟩ := exists_nilpotency_cutoff_rat L
    let f := truncatedEnvelopingLieHom ℚ L N
    have hexp : Commute (IsNilpotent.exp (f x)) (IsNilpotent.exp (f y)) := by
      rw [Commute, SemiconjBy,
        ← IsNilpotent.exp_log
          (isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom ℚ L N x y),
        ← IsNilpotent.exp_log
          (isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom ℚ L N y x),
        ← truncatedEnvelopingLieHom_rat_bchMul, ← truncatedEnvelopingLieHom_rat_bchMul, h]
    have hlog := hexp.nilpotentLog
    rw [IsNilpotent.log_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L N x),
        IsNilpotent.log_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L N y),
        Commute, SemiconjBy, ← sub_eq_zero, ← LieRing.of_associative_ring_bracket,
        ← LieHom.map_lie] at hlog
    exact truncatedEnvelopingLieHom_injective ℚ L hN hL (hlog.trans (map_zero f).symm)
  · have hyx : ⁅y, x⁆ = 0 := by rw [← lie_skew, hxy, neg_zero]
    rw [bchMul_of_commute hxy, bchMul_of_commute hyx, add_comm]

/-- Two formal exponentials commute in `NilpotentBCHGroup L` iff their Lie bracket vanishes. -/
@[simp, grind =]
theorem NilpotentBCHGroup.commute_exp_iff {x y : L} :
    Commute (NilpotentBCHGroup.exp x) (NilpotentBCHGroup.exp y) ↔ ⁅x, y⁆ = 0 := by
  rw [Commute, SemiconjBy, NilpotentBCHGroup.exp_mul_exp, NilpotentBCHGroup.exp_mul_exp,
    NilpotentBCHGroup.ext_iff, NilpotentBCHGroup.log_exp, NilpotentBCHGroup.log_exp,
    bchMul_comm_iff]

/-- Formal exponentials of commuting Lie elements commute in `NilpotentBCHGroup L`. -/
theorem NilpotentBCHGroup.commute_exp_of_lie_eq_zero {x y : L} (hxy : ⁅x, y⁆ = 0) :
    Commute (NilpotentBCHGroup.exp x) (NilpotentBCHGroup.exp y) :=
  NilpotentBCHGroup.commute_exp_iff.mpr hxy

/-- An element of `NilpotentBCHGroup L` lies in `Subgroup.center` if and only if its logarithm
lies in `LieAlgebra.center R L`. -/
theorem NilpotentBCHGroup.mem_center_iff (R : Type u) [CommRing R] [LieAlgebra R L]
    {g : NilpotentBCHGroup L} :
    g ∈ Subgroup.center (NilpotentBCHGroup L) ↔ g.log ∈ LieAlgebra.center R L := by
  rw [Subgroup.mem_center_iff, LieModule.mem_maxTrivSubmodule]
  refine ⟨fun hg y ↦ NilpotentBCHGroup.commute_exp_iff.mp ?_, fun hg h ↦ ?_⟩
  · simpa [Commute, SemiconjBy] using hg (NilpotentBCHGroup.exp y)
  · simpa [Commute, SemiconjBy] using NilpotentBCHGroup.commute_exp_iff.mpr (hg h.log)

/-- Natural powers of `NilpotentBCHGroup.exp x` equal `exp (n • x)`. -/
@[simp, grind =]
theorem NilpotentBCHGroup.exp_pow (x : L) (n : ℕ) :
    (NilpotentBCHGroup.exp x) ^ n = NilpotentBCHGroup.exp (n • x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, NilpotentBCHGroup.exp_mul_exp,
      bchMul_of_commute (by rw [nsmul_lie, lie_self, smul_zero]), succ_nsmul]

/-- Integer powers in `NilpotentBCHGroup L` satisfy `(exp x) ^ k = exp (k • x)`. -/
@[simp, grind =]
theorem NilpotentBCHGroup.exp_zpow (x : L) (k : ℤ) :
    (NilpotentBCHGroup.exp x) ^ k = NilpotentBCHGroup.exp (k • x) := by
  cases k with
  | ofNat n => simp [NilpotentBCHGroup.exp_pow]
  | negSucc n =>
    rw [zpow_negSucc, NilpotentBCHGroup.exp_pow, NilpotentBCHGroup.inv_exp, negSucc_zsmul]

/-- In an abelian Lie ring, `bchMul x y` reduces to addition `x + y`. -/
@[simp, grind =]
theorem bchMul_of_isLieAbelian [IsLieAbelian L] (x y : L) : bchMul x y = x + y :=
  bchMul_of_commute (LieModule.IsTrivial.trivial x y)

private theorem assoc_exp_classTwo {A : Type*} [Ring A] [Algebra ℚ A] (J : Ideal A)
    [J.IsTwoSided] (hJ3 : J ^ 3 = ⊥) {a b : A} (ha : a ∈ J) (hb : b ∈ J) :
    IsNilpotent.exp (a + b + (2 : ℚ)⁻¹ • (a * b - b * a)) =
      IsNilpotent.exp a * IsNilpotent.exp b := by
  have hmem3_zero : ∀ {u : A}, u ∈ J ^ 3 → u = 0 := fun hu ↦ by rwa [hJ3, Ideal.mem_bot] at hu
  have hmul3 : ∀ {x y z : A}, x ∈ J → y ∈ J → z ∈ J → x * y * z = 0 := fun hx hy hz ↦
    hmem3_zero (by
      rw [Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_one]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hx hy) hz)
  let c : A := (2 : ℚ)⁻¹ • (a * b - b * a)
  have hc_mem2 : c ∈ J ^ 2 := by
    dsimp only [c]; rw [Algebra.smul_def]
    refine (J ^ 2).mul_mem_left _ ?_
    rw [Submodule.pow_succ, Submodule.pow_one]
    exact sub_mem (Ideal.mul_mem_mul ha hb) (Ideal.mul_mem_mul hb ha)
  have hc_memJ : c ∈ J := Ideal.pow_le_self (by decide : 2 ≠ 0) hc_mem2
  have hmul_c_right : ∀ {u : A}, u ∈ J → u * c = 0 := fun hu ↦
    hmem3_zero (by rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hu hc_mem2)
  have hmul_c_left : ∀ {u : A}, u ∈ J → c * u = 0 := fun hu ↦
    hmem3_zero (by rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hc_mem2 hu)
  have ha3 : a ^ 3 = 0 := by rw [pow_succ, pow_two]; exact hmul3 ha ha ha
  have hb3 : b ^ 3 = 0 := by rw [pow_succ, pow_two]; exact hmul3 hb hb hb
  have habc_mem : a + b + c ∈ J := J.add_mem (J.add_mem ha hb) hc_memJ
  have habc3 : (a + b + c) ^ 3 = 0 := by
    rw [pow_succ, pow_two]; exact hmul3 habc_mem habc_mem habc_mem
  have habc2 : (a + b + c) ^ 2 = (a + b) ^ 2 := by
    rw [show (a + b + c) ^ 2 = (a + b) ^ 2 + (a + b) * c + c * (a + b) + c * c by noncomm_ring,
      hmul_c_right (J.add_mem ha hb), hmul_c_left (J.add_mem ha hb), hmul_c_left hc_memJ]
    simp
  rw [IsNilpotent.exp_eq_sum habc3, IsNilpotent.exp_eq_sum ha3, IsNilpotent.exp_eq_sum hb3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_one, inv_one,
    one_smul, pow_zero, pow_one, habc2]
  have ha2b : a ^ 2 * b = 0 := by rw [pow_two]; exact hmul3 ha ha hb
  have hab2 : a * b ^ 2 = 0 := by rw [pow_two, ← mul_assoc]; exact hmul3 ha hb hb
  have ha2b2 : a ^ 2 * b ^ 2 = 0 := by
    rw [pow_two a, pow_two b]; exact hmul3 ha ha (J.mul_mem_left _ hb)
  dsimp only [c]
  rw [show ((2 : ℕ) : ℚ) = 2 by norm_num]
  have h1 : (2 : ℚ)⁻¹ • (a * b - b * a) + (2 : ℚ)⁻¹ • (a + b) ^ 2 =
      (2 : ℚ)⁻¹ • a ^ 2 + a * b + (2 : ℚ)⁻¹ • b ^ 2 := by
    rw [← smul_add, show (a + b) ^ 2 = a ^ 2 + (a * b + b * a) + b ^ 2 by noncomm_ring,
      show (a * b - b * a) + (a ^ 2 + (a * b + b * a) + b ^ 2) =
        a ^ 2 + (2 : ℚ) • (a * b) + b ^ 2 by rw [two_smul]; noncomm_ring,
      smul_add, smul_add, smul_smul]
    norm_num
  have h2 : (1 + a + (2 : ℚ)⁻¹ • a ^ 2) * (1 + b + (2 : ℚ)⁻¹ • b ^ 2) =
      1 + a + b + (2 : ℚ)⁻¹ • a ^ 2 + a * b + (2 : ℚ)⁻¹ • b ^ 2 := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      ha2b, hab2, ha2b2, smul_zero, add_zero]
    abel
  rw [h2]
  calc
    1 + (a + b + (2 : ℚ)⁻¹ • (a * b - b * a)) + (2 : ℚ)⁻¹ • (a + b) ^ 2
      = 1 + a + b + ((2 : ℚ)⁻¹ • (a * b - b * a) + (2 : ℚ)⁻¹ • (a + b) ^ 2) := by abel
    _ = 1 + a + b + (2 : ℚ)⁻¹ • a ^ 2 + a * b + (2 : ℚ)⁻¹ • b ^ 2 := by rw [h1]; abel

/-- **Two-step Baker--Campbell--Hausdorff formula**: if all triple brackets vanish in `L`, then
$x \ast_{\mathrm{BCH}} y = x + y + \frac{1}{2}[x, y]$. -/
theorem bchMul_of_classTwo (hL : ∀ a b c : L, ⁅a, ⁅b, c⁆⁆ = 0) (x y : L) :
    bchMul x y = x + y + (2 : ℚ)⁻¹ • ⁅x, y⁆ := by
  let _ : LieAlgebra ℚ L := lieAlgebraRatOfModule L
  have hlcs2 : LieModule.lowerCentralSeries ℚ L L 2 = ⊥ := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
    intro a _ b hb
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hb
    refine Submodule.span_induction (by rintro _ ⟨u, -, v, -, rfl⟩; exact hL a u v) (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [lie_add, hu, hv, add_zero])
      (fun _ _ _ hu ↦ by rw [lie_smul, hu, smul_zero]) hb
  apply truncatedEnvelopingLieHom_injective ℚ L (by decide : 1 ≤ 3) hlcs2
  let f := truncatedEnvelopingLieHom ℚ L 3
  have hexp := assoc_exp_classTwo (truncatedAugIdeal ℚ L 3) (truncatedAugIdeal_pow_eq_bot ℚ L 3)
    (truncatedEnvelopingLieHom_mem_truncatedAugIdeal ℚ L 3 x)
    (truncatedEnvelopingLieHom_mem_truncatedAugIdeal ℚ L 3 y)
  have hmap : f (x + y + (2 : ℚ)⁻¹ • ⁅x, y⁆) =
      f x + f y + (2 : ℚ)⁻¹ • (f x * f y - f y * f x) := by
    rw [map_add, map_add, map_smul, LieHom.map_lie, LieRing.of_associative_ring_bracket]
  rw [truncatedEnvelopingLieHom_rat_bchMul 3 x y, ← hexp, ← hmap,
    IsNilpotent.log_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L 3 _)]

/-- Two-step Baker--Campbell--Hausdorff formula under `LieModule.lowerCentralSeries R L L 2 = ⊥`. -/
theorem bchMul_of_lowerCentralSeries_two_eq_bot {R : Type u} [CommRing R] [LieAlgebra R L]
    (hL : LieModule.lowerCentralSeries R L L 2 = ⊥) (x y : L) :
    bchMul x y = x + y + (2 : ℚ)⁻¹ • ⁅x, y⁆ := by
  refine bchMul_of_classTwo (fun a b c ↦ ?_) x y
  have hbc : ⁅b, c⁆ ∈ LieModule.lowerCentralSeries R L L 1 := by
    rw [LieModule.lowerCentralSeries_succ]; exact LieSubmodule.lie_mem_lie trivial trivial
  have habc : ⁅a, ⁅b, c⁆⁆ ∈ LieModule.lowerCentralSeries R L L 2 := by
    rw [LieModule.lowerCentralSeries_succ]; exact LieSubmodule.lie_mem_lie trivial hbc
  rwa [hL, LieSubmodule.mem_bot] at habc

/-- Group commutator identity $\exp(x)\exp(y)\exp(x)^{-1}\exp(y)^{-1} = \exp([x, y])$ in a
two-step nilpotent `ℚ`-Lie ring. -/
theorem NilpotentBCHGroup.commutatorElement_exp_of_classTwo (hL : ∀ a b c : L, ⁅a, ⁅b, c⁆⁆ = 0)
    (x y : L) :
    ⁅NilpotentBCHGroup.exp x, NilpotentBCHGroup.exp y⁆ = NilpotentBCHGroup.exp ⁅x, y⁆ := by
  rw [commutatorElement_def, NilpotentBCHGroup.inv_exp, NilpotentBCHGroup.inv_exp,
    NilpotentBCHGroup.exp_mul_exp, NilpotentBCHGroup.exp_mul_exp, NilpotentBCHGroup.exp_mul_exp]
  apply NilpotentBCHGroup.ext
  rw [NilpotentBCHGroup.log_exp, NilpotentBCHGroup.log_exp, bchMul_of_classTwo hL,
    bchMul_of_classTwo hL, bchMul_of_classTwo hL]
  have h3 : ∀ a : L, ⁅(2 : ℚ)⁻¹ • ⁅x, y⁆, a⁆ = 0 := fun a ↦ by
    rw [rat_smul_lie, ← lie_skew, hL, neg_zero, smul_zero]
  simp only [add_lie, lie_neg, neg_lie, lie_self, add_zero, zero_add, h3]
  rw [← lie_skew y x, neg_neg, add_neg_cancel, h3, add_zero, neg_zero, smul_zero, add_zero]
  have hhalf : (2 : ℚ)⁻¹ • ⁅x, y⁆ + (2 : ℚ)⁻¹ • ⁅x, y⁆ = ⁅x, y⁆ := by
    rw [← add_smul]; norm_num
  calc
    x + y + (2 : ℚ)⁻¹ • ⁅x, y⁆ + -x + (2 : ℚ)⁻¹ • ⁅x, y⁆ + -y
      = (x + -x) + (y + -y) + ((2 : ℚ)⁻¹ • ⁅x, y⁆ + (2 : ℚ)⁻¹ • ⁅x, y⁆) := by abel
    _ = ⁅x, y⁆ := by rw [add_neg_cancel, add_neg_cancel, hhalf, zero_add, zero_add]

/-- Explicit product form of `NilpotentBCHGroup.commutatorElement_exp_of_classTwo`. -/
theorem NilpotentBCHGroup.exp_mul_exp_mul_inv_mul_inv_of_classTwo
    (hL : ∀ a b c : L, ⁅a, ⁅b, c⁆⁆ = 0) (x y : L) :
    NilpotentBCHGroup.exp x * NilpotentBCHGroup.exp y *
        (NilpotentBCHGroup.exp x)⁻¹ * (NilpotentBCHGroup.exp y)⁻¹ =
      NilpotentBCHGroup.exp ⁅x, y⁆ := by
  rw [← commutatorElement_def, NilpotentBCHGroup.commutatorElement_exp_of_classTwo hL]

/-- Reordering identity $\exp(x)\exp(y) = \exp(y)\exp([x, y])\exp(x)$ in class two. -/
theorem NilpotentBCHGroup.exp_mul_exp_of_classTwo (hL : ∀ a b c : L, ⁅a, ⁅b, c⁆⁆ = 0) (x y : L) :
    NilpotentBCHGroup.exp x * NilpotentBCHGroup.exp y =
      NilpotentBCHGroup.exp y * NilpotentBCHGroup.exp ⁅x, y⁆ * NilpotentBCHGroup.exp x := by
  have hcomm := NilpotentBCHGroup.exp_mul_exp_mul_inv_mul_inv_of_classTwo hL x y
  have hcent : Commute (NilpotentBCHGroup.exp y) (NilpotentBCHGroup.exp ⁅x, y⁆) :=
    NilpotentBCHGroup.commute_exp_of_lie_eq_zero (hL y x y)
  calc
    NilpotentBCHGroup.exp x * NilpotentBCHGroup.exp y
      = (NilpotentBCHGroup.exp x * NilpotentBCHGroup.exp y *
          (NilpotentBCHGroup.exp x)⁻¹ * (NilpotentBCHGroup.exp y)⁻¹) *
          NilpotentBCHGroup.exp y * NilpotentBCHGroup.exp x := by group
    _ = NilpotentBCHGroup.exp ⁅x, y⁆ * NilpotentBCHGroup.exp y * NilpotentBCHGroup.exp x := by
          rw [hcomm]
    _ = NilpotentBCHGroup.exp y * NilpotentBCHGroup.exp ⁅x, y⁆ * NilpotentBCHGroup.exp x := by
          rw [hcent.eq]

/-- Five-factor pentagon identity $\exp(x)\exp(y)\exp(-x)\exp(-[x, y])\exp(-y) = 1$ in class two. -/
theorem NilpotentBCHGroup.pentagon_of_classTwo (hL : ∀ a b c : L, ⁅a, ⁅b, c⁆⁆ = 0) (x y : L) :
    NilpotentBCHGroup.exp x * NilpotentBCHGroup.exp y * NilpotentBCHGroup.exp (-x) *
        NilpotentBCHGroup.exp (-⁅x, y⁆) * NilpotentBCHGroup.exp (-y) = 1 := by
  rw [NilpotentBCHGroup.exp_mul_exp_of_classTwo hL x y, ← NilpotentBCHGroup.inv_exp x,
    ← NilpotentBCHGroup.inv_exp ⁅x, y⁆, ← NilpotentBCHGroup.inv_exp y]
  group

/-- Conjugated five-factor pentagon identity
$\exp(-y)\exp(x)\exp([y, x])\exp(y)\exp(-x) = 1$ in class two. -/
theorem NilpotentBCHGroup.pentagon_conjugate_of_classTwo (hL : ∀ a b c : L, ⁅a, ⁅b, c⁆⁆ = 0)
    (x y : L) :
    NilpotentBCHGroup.exp (-y) * NilpotentBCHGroup.exp x * NilpotentBCHGroup.exp ⁅y, x⁆ *
        NilpotentBCHGroup.exp y * NilpotentBCHGroup.exp (-x) = 1 := by
  have h := NilpotentBCHGroup.exp_mul_exp_of_classTwo hL x y
  have hcx : Commute (NilpotentBCHGroup.exp ⁅x, y⁆)⁻¹ (NilpotentBCHGroup.exp x) :=
    (NilpotentBCHGroup.commute_exp_of_lie_eq_zero (by rw [← lie_skew, hL, neg_zero])).inv_left
  have hcy : Commute (NilpotentBCHGroup.exp ⁅x, y⁆)⁻¹ (NilpotentBCHGroup.exp y) :=
    (NilpotentBCHGroup.commute_exp_of_lie_eq_zero (by rw [← lie_skew, hL, neg_zero])).inv_left
  rw [← lie_skew y x, ← NilpotentBCHGroup.inv_exp ⁅x, y⁆, ← NilpotentBCHGroup.inv_exp y,
    ← NilpotentBCHGroup.inv_exp x]
  calc
    (NilpotentBCHGroup.exp y)⁻¹ * NilpotentBCHGroup.exp x * (NilpotentBCHGroup.exp ⁅x, y⁆)⁻¹ *
        NilpotentBCHGroup.exp y * (NilpotentBCHGroup.exp x)⁻¹
      = (NilpotentBCHGroup.exp y)⁻¹ * (NilpotentBCHGroup.exp ⁅x, y⁆)⁻¹ *
          (NilpotentBCHGroup.exp x * NilpotentBCHGroup.exp y) * (NilpotentBCHGroup.exp x)⁻¹ := by
        rw [mul_assoc ((NilpotentBCHGroup.exp y)⁻¹), hcx.symm.eq]; group
    _ = (NilpotentBCHGroup.exp y)⁻¹ * ((NilpotentBCHGroup.exp ⁅x, y⁆)⁻¹ * NilpotentBCHGroup.exp y) *
          NilpotentBCHGroup.exp ⁅x, y⁆ * NilpotentBCHGroup.exp x * (NilpotentBCHGroup.exp x)⁻¹ := by
        rw [h]; group
    _ = 1 := by rw [hcy.eq]; group

end CommutingAndLowClass

/-- Over `ℚ`, `exp x` lies in `Subgroup.center (NilpotentBCHGroup L)` iff `x` is central. -/
@[simp, grind =]
theorem NilpotentBCHGroup.exp_mem_center_rat_iff {L : Type v} [LieRing L] [LieAlgebra ℚ L]
    [LieRing.IsNilpotent L] {x : L} :
    NilpotentBCHGroup.exp x ∈ Subgroup.center (NilpotentBCHGroup L) ↔
      x ∈ LieAlgebra.center ℚ L :=
  NilpotentBCHGroup.mem_center_iff ℚ

/-- For an abelian `ℚ`-Lie ring `L`, `exp` is a group isomorphism `Multiplicative L ≃* Exp(L)`. -/
noncomputable def NilpotentBCHGroup.expMulEquiv (L : Type v) [LieRing L] [Module ℚ L]
    [IsLieAbelian L] : Multiplicative L ≃* NilpotentBCHGroup L where
  toFun x := NilpotentBCHGroup.exp (Multiplicative.toAdd x)
  invFun g := Multiplicative.ofAdd g.log
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by rw [toAdd_mul, NilpotentBCHGroup.exp_mul_exp, bchMul_of_isLieAbelian]

section AssociativeRealization

/-- If `α : L →ₗ⁅R⁆ A` maps into a nilpotent ideal `J`, every `α x` is nilpotent. -/
theorem isNilpotent_apply_of_mapsTo_ideal {R : Type u} [CommRing R]
    {L : Type v} [LieRing L] [LieAlgebra R L] {A : Type w} [Ring A] [Algebra R A]
    (J : Ideal A) (hJ : ∃ M : ℕ, J ^ M = ⊥) (α : L →ₗ⁅R⁆ A) (hα : ∀ x : L, α x ∈ J) (x : L) :
    IsNilpotent (α x) := by
  obtain ⟨M, hM⟩ := hJ
  refine ⟨M, ?_⟩
  have hpow := Ideal.pow_mem_pow (hα x) M
  rwa [hM, Ideal.mem_bot] at hpow

/-- **Associative nilpotent unit realization**: if `J` is a two-sided nilpotent ideal of an
associative `ℚ`-algebra `A` and `α : L →ₗ⁅R⁆ A` maps `L` into `J`, then `g ↦ exp (α g.log)` is a
group homomorphism `NilpotentBCHGroup L →* Aˣ`. -/
noncomputable def NilpotentBCHGroup.liftAssocUnits {R : Type u} [CommRing R]
    {L : Type v} [LieRing L] [Module ℚ L] [LieRing.IsNilpotent L] [LieAlgebra R L]
    {A : Type w} [Ring A] [Algebra ℚ A] [Algebra R A]
    (J : Ideal A) [J.IsTwoSided] (hJ : ∃ M : ℕ, J ^ M = ⊥)
    (α : L →ₗ⁅R⁆ A) (hα : ∀ x : L, α x ∈ J) :
    NilpotentBCHGroup L →* Aˣ where
  toFun g := nilpotentExpUnit (isNilpotent_apply_of_mapsTo_ideal J hJ α hα g.log)
  map_one' := by apply Units.ext; simp
  map_mul' g h := by
    apply Units.ext
    rw [Units.val_mul, coe_nilpotentExpUnit, coe_nilpotentExpUnit, coe_nilpotentExpUnit,
      NilpotentBCHGroup.log_mul]
    let _ : LieAlgebra ℚ L := lieAlgebraRatOfModule L
    obtain ⟨N₁, _, hN₁⟩ := exists_nilpotency_cutoff_rat L
    obtain ⟨M, hM⟩ := hJ
    let N := max N₁ M
    have hJN : J ^ N = ⊥ := eq_bot_iff.mpr ((Ideal.pow_le_pow_right (le_max_right _ _)).trans hM.le)
    let αℚ : L →ₗ⁅ℚ⁆ A :=
      { toFun := α
        map_add' := map_add α
        map_smul' := fun q z ↦ by rw [RingHom.id_apply]; exact map_rat_smul α.toAddMonoidHom q z
        map_lie' := fun {a b} ↦ α.map_lie a b }
    let Φ_top : UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] A := UniversalEnvelopingAlgebra.lift ℚ αℚ
    have hpow_J : ∀ (m : ℕ) (z : Fin m → L), (List.ofFn fun i ↦ α (z i)).prod ∈ J ^ m := by
      intro m
      induction m with
      | zero => intro _; simp [Submodule.pow_zero, Ideal.one_eq_top]
      | succ m ih =>
        intro z
        rw [List.ofFn_succ, List.prod_cons, Ideal.IsTwoSided.pow_succ]
        exact Ideal.mul_mem_mul (hα (z 0)) (ih fun i ↦ z i.succ)
    have hker : (envelopingAugIdeal ℚ L) ^ N ≤ RingHom.ker Φ_top.toRingHom := by
      rw [envelopingAugIdeal_def,
        UniversalEnvelopingAlgebra.augmentation_toIdeal_pow_eq_span_range_ι_pow, Ideal.span_le]
      intro u hu
      obtain ⟨f, rfl⟩ := Set.mem_pow.mp hu
      choose z hz using fun i : Fin N ↦ (f i).property
      have hprod : Φ_top ((List.ofFn fun i : Fin N ↦ (f i : UniversalEnvelopingAlgebra ℚ L)).prod) =
          (List.ofFn fun i : Fin N ↦ α (z i)).prod := by
        rw [map_list_prod, List.map_ofFn]
        refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
        change Φ_top (f i : UniversalEnvelopingAlgebra ℚ L) = α (z i)
        rw [← hz i]; exact UniversalEnvelopingAlgebra.lift_ι_apply ℚ αℚ (z i)
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hprod]
      have hm := hpow_J N z
      rwa [hJN, Ideal.mem_bot] at hm
    let Φ : TruncatedEnveloping ℚ L N →ₐ[ℚ] A :=
      truncatedEnvelopingLift ℚ L Φ_top hker
    have hΦ_lie : ∀ z : L, Φ (truncatedEnvelopingLieHom ℚ L N z) = α z := fun z ↦ by
      rw [truncatedEnvelopingLift_lieHom]
      exact UniversalEnvelopingAlgebra.lift_ι_apply ℚ αℚ z
    have hexp_eq :
        IsNilpotent.exp (truncatedEnvelopingLieHom ℚ L N (bchMul g.log h.log)) =
          IsNilpotent.exp (truncatedEnvelopingLieHom ℚ L N g.log) *
            IsNilpotent.exp (truncatedEnvelopingLieHom ℚ L N h.log) := by
      rw [truncatedEnvelopingLieHom_rat_bchMul,
        IsNilpotent.exp_log
          (isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom ℚ L N g.log h.log)]
    have hmap := congrArg Φ hexp_eq
    rwa [IsNilpotent.map_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L N _), hΦ_lie, map_mul,
      IsNilpotent.map_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L N _), hΦ_lie,
      IsNilpotent.map_exp (isNilpotent_truncatedEnvelopingLieHom ℚ L N _), hΦ_lie] at hmap

/-- Coercion of `NilpotentBCHGroup.liftAssocUnits` to `A` is `IsNilpotent.exp (α g.log)`. -/
@[simp, grind =]
theorem NilpotentBCHGroup.coe_liftAssocUnits {R : Type u} [CommRing R]
    {L : Type v} [LieRing L] [Module ℚ L] [LieRing.IsNilpotent L] [LieAlgebra R L]
    {A : Type w} [Ring A] [Algebra ℚ A] [Algebra R A]
    (J : Ideal A) [J.IsTwoSided] (hJ : ∃ M : ℕ, J ^ M = ⊥)
    (α : L →ₗ⁅R⁆ A) (hα : ∀ x : L, α x ∈ J) (g : NilpotentBCHGroup L) :
    (NilpotentBCHGroup.liftAssocUnits J hJ α hα g : A) = IsNilpotent.exp (α g.log) :=
  coe_nilpotentExpUnit (isNilpotent_apply_of_mapsTo_ideal J hJ α hα g.log)

/-- Evaluating `NilpotentBCHGroup.liftAssocUnits` on `exp x` yields `IsNilpotent.exp (α x)`. -/
@[grind =]
theorem NilpotentBCHGroup.coe_liftAssocUnits_exp {R : Type u} [CommRing R]
    {L : Type v} [LieRing L] [Module ℚ L] [LieRing.IsNilpotent L] [LieAlgebra R L]
    {A : Type w} [Ring A] [Algebra ℚ A] [Algebra R A]
    (J : Ideal A) [J.IsTwoSided] (hJ : ∃ M : ℕ, J ^ M = ⊥)
    (α : L →ₗ⁅R⁆ A) (hα : ∀ x : L, α x ∈ J) (x : L) :
    (NilpotentBCHGroup.liftAssocUnits J hJ α hα (NilpotentBCHGroup.exp x) : A) =
      IsNilpotent.exp (α x) :=
  coe_nilpotentExpUnit (isNilpotent_apply_of_mapsTo_ideal J hJ α hα x)

/-- Associative exponential product identity $\exp_A(\alpha(x \ast_{\mathrm{BCH}} y)) =
\exp_A(\alpha(x))\exp_A(\alpha(y))$ for any Lie homomorphism into a nilpotent two-sided ideal. -/
theorem NilpotentBCHGroup.exp_apply_bchMul_of_mapsTo_ideal {R : Type u} [CommRing R]
    {L : Type v} [LieRing L] [Module ℚ L] [LieRing.IsNilpotent L] [LieAlgebra R L]
    {A : Type w} [Ring A] [Algebra ℚ A] [Algebra R A]
    (J : Ideal A) [J.IsTwoSided] (hJ : ∃ M : ℕ, J ^ M = ⊥)
    (α : L →ₗ⁅R⁆ A) (hα : ∀ x : L, α x ∈ J) (x y : L) :
    IsNilpotent.exp (α (bchMul x y)) = IsNilpotent.exp (α x) * IsNilpotent.exp (α y) := by
  have h := (NilpotentBCHGroup.liftAssocUnits J hJ α hα).map_mul
    (NilpotentBCHGroup.exp x) (NilpotentBCHGroup.exp y)
  simpa only [NilpotentBCHGroup.exp_mul_exp, Units.ext_iff, Units.val_mul,
    NilpotentBCHGroup.coe_liftAssocUnits_exp] using h

end AssociativeRealization

/-! ### 5. Non-vacuity and non-commutativity witnesses on the rational Heisenberg algebra -/

section HeisenbergWitnesses

/-- Non-vacuous `[Nontrivial]` instance on the rational Heisenberg BCH group. -/
scoped instance instNontrivialHeisenbergBCHGroup :
    Nontrivial (NilpotentBCHGroup (heisenberg ℚ)) := by
  have : Nontrivial (heisenberg ℚ) := ⟨⟨heisenbergZ ℚ, 0, heisenbergZ_ne_zero⟩⟩
  infer_instance

/-- Explicit Baker--Campbell--Hausdorff formula on the canonical generators `X, Y` of the
3D rational Heisenberg Lie algebra `heisenberg ℚ`. -/
theorem bchMul_heisenbergX_heisenbergY :
    bchMul (heisenbergX ℚ) (heisenbergY ℚ) =
      heisenbergX ℚ + heisenbergY ℚ + (2 : ℚ)⁻¹ • heisenbergZ ℚ := by
  rw [bchMul_of_classTwo lie_lie_heisenberg_eq_zero', lie_heisenbergX_heisenbergY]

/-- Non-abelian witness: `bchMul X Y ≠ X + Y` in `heisenberg ℚ`. -/
theorem bchMul_heisenbergX_heisenbergY_ne_add :
    bchMul (heisenbergX ℚ) (heisenbergY ℚ) ≠ heisenbergX ℚ + heisenbergY ℚ := by
  rw [bchMul_heisenbergX_heisenbergY]
  intro h
  have hz : (2 : ℚ)⁻¹ • heisenbergZ ℚ = 0 := by
    have hsub := congrArg (fun v ↦ v - (heisenbergX ℚ + heisenbergY ℚ)) h
    simpa [add_sub_cancel_left] using hsub
  rw [smul_heisenbergZ_eq_zero_iff] at hz
  norm_num at hz

/-- Non-commutativity witness in `NilpotentBCHGroup (heisenberg ℚ)`:
`exp X * exp Y ≠ exp Y * exp X`. -/
theorem NilpotentBCHGroup.exp_heisenbergX_mul_exp_heisenbergY_ne_comm :
    NilpotentBCHGroup.exp (heisenbergX ℚ) * NilpotentBCHGroup.exp (heisenbergY ℚ) ≠
      NilpotentBCHGroup.exp (heisenbergY ℚ) * NilpotentBCHGroup.exp (heisenbergX ℚ) := by
  intro h
  have hc : Commute (NilpotentBCHGroup.exp (heisenbergX ℚ))
      (NilpotentBCHGroup.exp (heisenbergY ℚ)) := h
  rw [NilpotentBCHGroup.commute_exp_iff, lie_heisenbergX_heisenbergY] at hc
  exact heisenbergZ_ne_zero hc

end HeisenbergWitnesses

end TauCeti

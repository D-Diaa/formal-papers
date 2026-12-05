module

public import TauCeti.Algebra.Group.LabuteComm
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.ZMod
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Cup

import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Heisenberg
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Character

/-!
# Continuous Character Evaluation and Higher Massey Products in `cohomFp`

For a topological group `G` and modulus `p : ℕ`, continuous cohomology `cohomFp p G n` with trivial
`ZMod p` coefficients admits in degree `1` an identification `cohomFpLinearEquivContinuousZModDual`
with the continuous `ZMod p`-dual of `G`, and in degree `2` (for locally compact `G`) an
identification `cohomFpLinearEquivH2` with `ContCohomology.H2 G (ZMod p)`.

This module builds two foundational layers on those identifications:

1. **Continuous character evaluation (`cohomFpEval`)**:
   Unwrapping the `Additive`/`Multiplicative` type tags of `continuousZModDual p G` yields a direct
   evaluation `cohomFpEval p G : cohomFp p G 1 → G → ZMod p` that is `ZMod p`-linear in the class,
   a continuous homomorphism from `G` to the additive group `ZMod p` in the group variable (killing
   commutators and `labuteComm`), injective on `cohomFp p G 1`, natural under `cohomFpMap`, and
   explicitly bridged to `cohomFpAddEquivH1`, `cohomFpLinearEquivH1`, and `cupFp`.

2. **Higher Massey cochains and Massey products (`MasseyCochains`, `masseyProduct`)**:
   Following Dwyer (*Homology, Massey products and maps between groups*, J. Pure Appl. Algebra 6
   (1975), 177–190) and May (*Matric Massey products*, J. Algebra 12 (1969), 533–568), an `n`-fold
   Massey defining system `MasseyCochains p G α` for `α : Fin n → cohomFp p G 1` assigns to each
   pair `(i, j)` in `Fin (n + 1)` continuous cochains `entry i j : G → ZMod p` vanishing on and
   below the diagonal and at `(0, n)`, matching `α` on non-corner superdiagonal entries, and
   satisfying the unipotent multiplication law on proper upper-triangular pairs. We establish unit
   normalization `entry i j 1 = 0`, the cochain-differential characterization `entry_mul_iff_d1`,
   the `2`-cocycle identity for `masseyCocycleFun`, the class `masseyValue : cohomFp p G 2` and its
   vanishing criterion `masseyValue_eq_zero_iff`, the Massey product set `masseyProduct p G α`,
   agreement with the cup product `masseyProduct p G ![α₀, α₁] = {cupFp p G α₀ α₁}` at `n = 2`,
   triple Massey definedness at `n = 3`, consecutive cup-product vanishing for `n ≥ 3`, and
   contravariant functoriality along continuous homomorphisms `φ : H →ₜ* G`.

## Main declarations

* `ProfiniteMassey.cohomFpEval`, `ProfiniteMassey.cohomFpContinuousHom`,
  `ProfiniteMassey.cohomFpOfContinuousHom`, `ProfiniteMassey.continuousAddCharSubmodule`,
  `ProfiniteMassey.cohomFpMkOne`, `ProfiniteMassey.cohomFpEvalLinearEquiv`
* `ProfiniteMassey.cohomFpEval_injective`, `ProfiniteMassey.eq_of_cohomFpEval_eq`,
  `ProfiniteMassey.cohomFpEval_cohomFpMap`, `ProfiniteMassey.cohomFpEval_labuteComm`
* `ProfiniteMassey.cohomFpCocycle1`, `ProfiniteMassey.cohomFpAddEquivH1_trivialZModAction_apply`,
  `ProfiniteMassey.cohomFpAddEquivH1_apply_of_smul_eq_self`,
  `ProfiniteMassey.cohomFpLinearEquivH1`, `ProfiniteMassey.cohomFpAddEquivH2_cupFp_eq_mk`,
  `ProfiniteMassey.cupFp_eq_zero_iff_exists_heisenberg`
* `ProfiniteMassey.MasseyCochains`, `ProfiniteMassey.MasseyCochains.entry_one_eq_zero`,
  `ProfiniteMassey.MasseyCochains.entry_mul_iff_d1`,
  `ProfiniteMassey.MasseyCochains.d1_entry_apply`
* `ProfiniteMassey.MasseyCochains.masseyCocycleFun`,
  `ProfiniteMassey.MasseyCochains.continuous_masseyCocycleFun`,
  `ProfiniteMassey.MasseyCochains.isCocycle₂_masseyCocycleFun`,
  `ProfiniteMassey.MasseyCochains.d2_masseyCocycleFun`,
  `ProfiniteMassey.MasseyCochains.masseyCocycle`
* `ProfiniteMassey.MasseyCochains.masseyValue`,
  `ProfiniteMassey.MasseyCochains.cohomFpAddEquivH2_masseyValue`,
  `ProfiniteMassey.MasseyCochains.masseyValue_eq_zero_iff`
* `ProfiniteMassey.masseyProduct`, `ProfiniteMassey.mem_masseyProduct_iff`,
  `ProfiniteMassey.masseyProduct_nonempty_iff_nonempty`,
  `ProfiniteMassey.zero_mem_masseyProduct_iff`, `ProfiniteMassey.masseyProduct_two`,
  `ProfiniteMassey.masseyProduct_three_nonempty_iff`,
  `ProfiniteMassey.cupFp_eq_zero_of_masseyProduct_nonempty`
* `ProfiniteMassey.MasseyCochains.comap`, `ProfiniteMassey.MasseyCochains.masseyValue_comap`,
  `ProfiniteMassey.cohomFpMap_mem_masseyProduct`, `ProfiniteMassey.zero_mem_masseyProduct_comap`,
  `ProfiniteMassey.masseyProduct_nonempty_congr`, `ProfiniteMassey.zero_mem_masseyProduct_congr`
-/

@[expose] public section

namespace ProfiniteMassey

open TauCeti CategoryTheory TauCeti.ContCohomology
open scoped commutatorElement

universe u

-- Preferring the ring path keeps a single additive structure on `ZMod p`.
attribute [local instance 2000] Ring.toAddCommGroup

/-! ### 1. Continuous character evaluation of `cohomFp p G 1` -/

section AddCharSubmodule

variable (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G]

/-- The `ZMod p`-submodule of `G → ZMod p` consisting of continuous maps sending multiplication in
`G` to addition in `ZMod p`. -/
def continuousAddCharSubmodule : Submodule (ZMod p) (G → ZMod p) where
  carrier := { f : G → ZMod p | Continuous f ∧ ∀ g₁ g₂ : G, f (g₁ * g₂) = f g₁ + f g₂ }
  zero_mem' := ⟨continuous_const, fun _ _ ↦ (add_zero 0).symm⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := ⟨hf₁.1.add hf₂.1, fun g₁ g₂ ↦ by
    simp only [Pi.add_apply, hf₁.2 g₁ g₂, hf₂.2 g₁ g₂]; abel⟩
  smul_mem' c {f} hf := ⟨continuous_const.mul hf.1, fun g₁ g₂ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hf.2 g₁ g₂, mul_add]⟩

@[simp, grind =] theorem mem_continuousAddCharSubmodule_iff {f : G → ZMod p} :
    f ∈ continuousAddCharSubmodule p G ↔
      Continuous f ∧ ∀ g₁ g₂ : G, f (g₁ * g₂) = f g₁ + f g₂ := Iff.rfl

end AddCharSubmodule

section CohomFpEval

variable (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Evaluation of a degree-one trivial-coefficient cohomology class `α : cohomFp p G 1` on `g : G`
as an element of the additive group `ZMod p`, via `TauCeti.cohomFpLinearEquivContinuousZModDual`. -/
noncomputable def cohomFpEval (α : cohomFp p G 1) (g : G) : ZMod p :=
  Multiplicative.toAdd (Additive.toMul (cohomFpLinearEquivContinuousZModDual p G α) g)

/-- Defining equation for `ProfiniteMassey.cohomFpEval`. -/
theorem cohomFpEval_def (α : cohomFp p G 1) (g : G) :
    cohomFpEval p G α g =
      Multiplicative.toAdd (Additive.toMul (cohomFpLinearEquivContinuousZModDual p G α) g) := rfl

/-- The bundled continuous homomorphism `G →ₜ* Multiplicative (ZMod p)` attached to
`α : cohomFp p G 1`. -/
noncomputable def cohomFpContinuousHom (α : cohomFp p G 1) : G →ₜ* Multiplicative (ZMod p) :=
  Additive.toMul (cohomFpLinearEquivContinuousZModDual p G α)

/-- Defining equation for `ProfiniteMassey.cohomFpContinuousHom`. -/
theorem cohomFpContinuousHom_def (α : cohomFp p G 1) :
    cohomFpContinuousHom p G α = Additive.toMul (cohomFpLinearEquivContinuousZModDual p G α) := rfl

@[simp, grind =] theorem cohomFpContinuousHom_apply (α : cohomFp p G 1) (g : G) :
    cohomFpContinuousHom p G α g = Multiplicative.ofAdd (cohomFpEval p G α g) := rfl

/-- The degree-one cohomology class in `cohomFp p G 1` attached to a continuous homomorphism
`χ : G →ₜ* Multiplicative (ZMod p)`. -/
noncomputable def cohomFpOfContinuousHom (χ : G →ₜ* Multiplicative (ZMod p)) : cohomFp p G 1 :=
  (cohomFpLinearEquivContinuousZModDual p G).symm (Additive.ofMul χ)

/-- Defining equation for `ProfiniteMassey.cohomFpOfContinuousHom`. -/
theorem cohomFpOfContinuousHom_def (χ : G →ₜ* Multiplicative (ZMod p)) :
    cohomFpOfContinuousHom p G χ =
      (cohomFpLinearEquivContinuousZModDual p G).symm (Additive.ofMul χ) := rfl

@[simp, grind =] theorem cohomFpEval_cohomFpOfContinuousHom
    (χ : G →ₜ* Multiplicative (ZMod p)) (g : G) :
    cohomFpEval p G (cohomFpOfContinuousHom p G χ) g = Multiplicative.toAdd (χ g) := by
  rw [cohomFpEval_def, cohomFpOfContinuousHom_def, LinearEquiv.apply_symm_apply, toMul_ofMul]

@[simp, grind =] theorem cohomFpContinuousHom_cohomFpOfContinuousHom
    (χ : G →ₜ* Multiplicative (ZMod p)) :
    cohomFpContinuousHom p G (cohomFpOfContinuousHom p G χ) = χ := by
  rw [cohomFpContinuousHom_def, cohomFpOfContinuousHom_def, LinearEquiv.apply_symm_apply,
    toMul_ofMul]

@[simp, grind =] theorem cohomFpOfContinuousHom_cohomFpContinuousHom (α : cohomFp p G 1) :
    cohomFpOfContinuousHom p G (cohomFpContinuousHom p G α) = α := by
  rw [cohomFpOfContinuousHom_def, cohomFpContinuousHom_def, ofMul_toMul,
    LinearEquiv.symm_apply_apply]

@[simp, grind =] theorem cohomFpEval_zero (g : G) : cohomFpEval p G 0 g = 0 := by
  rw [cohomFpEval_def, map_zero, toMul_zero]; simp

@[simp, grind =] theorem cohomFpEval_add (α β : cohomFp p G 1) (g : G) :
    cohomFpEval p G (α + β) g = cohomFpEval p G α g + cohomFpEval p G β g := by
  rw [cohomFpEval_def, map_add, toMul_add, ContinuousMonoidHom.mul_apply, toAdd_mul,
    cohomFpEval_def, cohomFpEval_def]

@[simp, grind =] theorem cohomFpEval_neg (α : cohomFp p G 1) (g : G) :
    cohomFpEval p G (-α) g = -cohomFpEval p G α g := by
  rw [eq_neg_iff_add_eq_zero, ← cohomFpEval_add, neg_add_cancel, cohomFpEval_zero]

@[simp, grind =] theorem cohomFpEval_sub (α β : cohomFp p G 1) (g : G) :
    cohomFpEval p G (α - β) g = cohomFpEval p G α g - cohomFpEval p G β g := by
  rw [sub_eq_add_neg, cohomFpEval_add, cohomFpEval_neg, ← sub_eq_add_neg]

@[simp, grind =] theorem cohomFpEval_smul (c : ZMod p) (α : cohomFp p G 1) (g : G) :
    cohomFpEval p G (c • α) g = c * cohomFpEval p G α g := by
  have hev : ∀ x : cohomFp p G 1, cohomFpEval p G x g =
      continuousZModDual.evalₗ g (cohomFpLinearEquivContinuousZModDual p G x) := fun x ↦
    (continuousZModDual.evalₗ_apply g (cohomFpLinearEquivContinuousZModDual p G x)).symm
  rw [hev, map_smul, map_smul, smul_eq_mul, ← hev]

@[simp, grind =] theorem cohomFpEval_sum {ι : Type*} (s : Finset ι) (f : ι → cohomFp p G 1)
    (g : G) : cohomFpEval p G (∑ i ∈ s, f i) g = ∑ i ∈ s, cohomFpEval p G (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] theorem cohomFpEval_one (α : cohomFp p G 1) : cohomFpEval p G α 1 = 0 := by
  rw [cohomFpEval_def, map_one, toAdd_one]

@[simp, grind =] theorem cohomFpEval_mul (α : cohomFp p G 1) (g h : G) :
    cohomFpEval p G α (g * h) = cohomFpEval p G α g + cohomFpEval p G α h := by
  rw [cohomFpEval_def, map_mul, toAdd_mul, cohomFpEval_def, cohomFpEval_def]

@[simp, grind =] theorem cohomFpEval_inv (α : cohomFp p G 1) (g : G) :
    cohomFpEval p G α g⁻¹ = -cohomFpEval p G α g := by
  rw [cohomFpEval_def, map_inv, toAdd_inv, cohomFpEval_def]

@[simp, grind =] theorem cohomFpEval_div (α : cohomFp p G 1) (g h : G) :
    cohomFpEval p G α (g / h) = cohomFpEval p G α g - cohomFpEval p G α h := by
  rw [div_eq_mul_inv, cohomFpEval_mul, cohomFpEval_inv, ← sub_eq_add_neg]

@[simp, grind =] theorem cohomFpEval_pow (α : cohomFp p G 1) (g : G) (n : ℕ) :
    cohomFpEval p G α (g ^ n) = n • cohomFpEval p G α g := by
  rw [cohomFpEval_def, map_pow, toAdd_pow, cohomFpEval_def]

@[simp, grind =] theorem cohomFpEval_zpow (α : cohomFp p G 1) (g : G) (n : ℤ) :
    cohomFpEval p G α (g ^ n) = n • cohomFpEval p G α g := by
  rw [cohomFpEval_def, map_zpow, toAdd_zpow, cohomFpEval_def]

@[simp, grind =] theorem cohomFpEval_commutatorElement (α : cohomFp p G 1) (x y : G) :
    cohomFpEval p G α ⁅x, y⁆ = 0 := by
  rw [commutatorElement_def, cohomFpEval_mul, cohomFpEval_mul, cohomFpEval_mul, cohomFpEval_inv,
    cohomFpEval_inv]; abel

/-- Every degree-one class `α : cohomFp p G 1` vanishes on Labute's commutator
`labuteComm x y = x⁻¹ * y⁻¹ * x * y`. -/
@[simp, grind =] theorem cohomFpEval_labuteComm (α : cohomFp p G 1) (x y : G) :
    cohomFpEval p G α (labuteComm x y) = 0 := by
  rw [labuteComm_def, cohomFpEval_mul, cohomFpEval_mul, cohomFpEval_mul, cohomFpEval_inv,
    cohomFpEval_inv]; abel

/-- For every `α : cohomFp p G 1`, `cohomFpEval p G α : G → ZMod p` is continuous. -/
theorem continuous_cohomFpEval (α : cohomFp p G 1) : Continuous (cohomFpEval p G α) :=
  continuous_toAdd.comp (Additive.toMul (cohomFpLinearEquivContinuousZModDual p G α)).continuous

/-- Evaluation on `G` separates classes in `cohomFp p G 1`. -/
theorem cohomFpEval_injective : Function.Injective (cohomFpEval p G) := by
  intro α β h
  apply (cohomFpLinearEquivContinuousZModDual p G).injective
  apply Additive.toMul.injective
  ext g
  exact Multiplicative.toAdd.injective (congrFun h g)

/-- Extensionality for `cohomFp p G 1` via character evaluation on `G`. -/
theorem eq_of_cohomFpEval_eq {α β : cohomFp p G 1}
    (h : ∀ g : G, cohomFpEval p G α g = cohomFpEval p G β g) : α = β :=
  cohomFpEval_injective p G (funext h)

/-- Construct a class in `cohomFp p G 1` directly from a continuous additive-target homomorphism
`f : G → ZMod p`. -/
noncomputable def cohomFpMkOne (f : G → ZMod p) (hf : Continuous f)
    (hmul : ∀ g₁ g₂ : G, f (g₁ * g₂) = f g₁ + f g₂) : cohomFp p G 1 :=
  cohomFpOfContinuousHom p G
    { toMonoidHom := MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (f g)) fun g₁ g₂ ↦ by
        rw [hmul g₁ g₂, ofAdd_add]
      continuous_toFun := continuous_ofAdd.comp hf }

@[simp, grind =] theorem cohomFpEval_cohomFpMkOne (f : G → ZMod p) (hf : Continuous f)
    (hmul : ∀ g₁ g₂ : G, f (g₁ * g₂) = f g₁ + f g₂) (g : G) :
    cohomFpEval p G (cohomFpMkOne p G f hf hmul) g = f g := by
  rw [cohomFpMkOne, cohomFpEval_cohomFpOfContinuousHom]; rfl

/-- `ZMod p`-linear equivalence identifying `cohomFp p G 1` directly with the submodule
`continuousAddCharSubmodule p G` of continuous characters `G → ZMod p`. -/
noncomputable def cohomFpEvalLinearEquiv :
    cohomFp p G 1 ≃ₗ[ZMod p] continuousAddCharSubmodule p G where
  toFun α := ⟨cohomFpEval p G α, continuous_cohomFpEval p G α, cohomFpEval_mul p G α⟩
  invFun f := cohomFpMkOne p G f.1 f.2.1 f.2.2
  left_inv α := eq_of_cohomFpEval_eq p G fun g ↦
    cohomFpEval_cohomFpMkOne p G (cohomFpEval p G α) (continuous_cohomFpEval p G α)
      (cohomFpEval_mul p G α) g
  right_inv f := Subtype.ext (funext fun g ↦ cohomFpEval_cohomFpMkOne p G f.1 f.2.1 f.2.2 g)
  map_add' α β := Subtype.ext (funext fun g ↦ cohomFpEval_add p G α β g)
  map_smul' c α := Subtype.ext (funext fun g ↦ cohomFpEval_smul p G c α g)

@[simp, grind =] theorem coe_cohomFpEvalLinearEquiv_apply (α : cohomFp p G 1) :
    (cohomFpEvalLinearEquiv p G α : G → ZMod p) = cohomFpEval p G α := rfl

@[simp, grind =] theorem cohomFpEvalLinearEquiv_symm_apply (f : continuousAddCharSubmodule p G) :
    (cohomFpEvalLinearEquiv p G).symm f = cohomFpMkOne p G f.1 f.2.1 f.2.2 := rfl

end CohomFpEval

section CohomFpEvalMap

variable (p : ℕ) {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Naturality of `cohomFpEval` along `φ : H →ₜ* G`: pullback in `cohomFp` corresponds to
precomposition with `φ`. -/
@[simp, grind =] theorem cohomFpEval_cohomFpMap (φ : H →ₜ* G) (α : cohomFp p G 1) (h : H) :
    cohomFpEval p H (cohomFpMap p φ 1 α) h = cohomFpEval p G α (φ h) := by
  rw [cohomFpEval_def, cohomFpEval_def, cohomFpLinearEquivContinuousZModDual_cohomFpMap,
    ContinuousMonoidHom.toMul_continuousZModDualMap_apply]

@[simp, grind =] theorem cohomFpContinuousHom_cohomFpMap (φ : H →ₜ* G) (α : cohomFp p G 1) :
    cohomFpContinuousHom p H (cohomFpMap p φ 1 α) = (cohomFpContinuousHom p G α).comp φ := by
  ext h; exact congrArg Multiplicative.ofAdd (cohomFpEval_cohomFpMap p φ α h)

@[simp, grind =] theorem cohomFpEval_trivialFpResMap (S : Subgroup G) (α : cohomFp p G 1)
    (s : S) : cohomFpEval p S (trivialFpResMap p G S 1 α) s = cohomFpEval p G α s := by
  rw [← cohomFpMap_subgroupSubtype, cohomFpEval_cohomFpMap]; rfl

/-- Evaluation of a class transported along `cohomFpLinearEquiv p e 1`. -/
@[grind =] theorem cohomFpEval_cohomFpLinearEquiv (e : H ≃ₜ* G) (α : cohomFp p H 1)
    (g : G) :
    cohomFpEval p G (cohomFpLinearEquiv p e 1 α) g = cohomFpEval p H α (e.symm g) := by
  rw [cohomFpLinearEquiv_apply, cohomFpEval_cohomFpMap]; rfl

/-- Evaluation of a class transported along `(cohomFpLinearEquiv p e 1).symm`. -/
@[grind =] theorem cohomFpEval_cohomFpLinearEquiv_symm (e : H ≃ₜ* G)
    (α : cohomFp p G 1) (h : H) :
    cohomFpEval p H ((cohomFpLinearEquiv p e 1).symm α) h = cohomFpEval p G α (e h) := by
  rw [cohomFpLinearEquiv_symm_apply, cohomFpEval_cohomFpMap]; rfl

end CohomFpEvalMap

section CohomFpEvalExplicitBridge

variable (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Under any trivial action of `G` on `ZMod p`, `cohomFpEval p G α` is a continuous `1`-cocycle in
`ContCohomology.Z1 G (ZMod p)`. -/
theorem cohomFpEval_mem_Z1 [DistribMulAction G (ZMod p)]
    (htriv : ∀ (g : G) (m : ZMod p), g • m = m) (α : cohomFp p G 1) :
    cohomFpEval p G α ∈ Z1 G (ZMod p) :=
  mem_Z1_iff.2 ⟨continuous_cohomFpEval p G α, fun g₁ g₂ ↦ by
    rw [htriv, cohomFpEval_mul, add_comm]⟩

/-- The explicit continuous `1`-cocycle in `ContCohomology.Z1 G (ZMod p)` attached to
`α : cohomFp p G 1` for a trivial `G`-action on `ZMod p`. -/
noncomputable def cohomFpCocycle1 [DistribMulAction G (ZMod p)]
    (htriv : ∀ (g : G) (m : ZMod p), g • m = m) (α : cohomFp p G 1) : Z1 G (ZMod p) :=
  ⟨cohomFpEval p G α, cohomFpEval_mem_Z1 p G htriv α⟩

@[simp, grind =] theorem coe_cohomFpCocycle1 [DistribMulAction G (ZMod p)]
    (htriv : ∀ (g : G) (m : ZMod p), g • m = m) (α : cohomFp p G 1) :
    (cohomFpCocycle1 p G htriv α : G → ZMod p) = cohomFpEval p G α := rfl

/-- **Explicit `H¹` bridge for `cohomFpEval`**: under `trivialZModAction p G`, the explicit image
`cohomFpAddEquivH1 p G (fun _ _ ↦ rfl) α` in `ContCohomology.H1 G (ZMod p)` is the class of the
continuous `1`-cocycle `g ↦ cohomFpEval p G α g`. -/
theorem cohomFpAddEquivH1_trivialZModAction_apply (α : cohomFp p G 1) :
    let _ := trivialZModAction p G
    have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
    cohomFpAddEquivH1 p G (fun _ _ ↦ rfl) α =
      ((⟨cohomFpEval p G α, cohomFpEval_mem_Z1 p G (fun _ _ ↦ rfl) α⟩ : Z1 G (ZMod p)) :
        H1 G (ZMod p)) := by
  let _ := trivialZModAction p G
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  apply (H1EquivOfSmulEqSelf (G := G) (M := ZMod p) (fun _ _ ↦ rfl)).injective
  rw [← cohomFpLinearEquivContinuousZModDual_apply, H1EquivOfSmulEqSelf_mk]
  apply Additive.toMul.injective
  ext g
  rw [Z1EquivOfSmulEqSelf_apply, toAdd_ofAdd]
  exact (cohomFpEval_def p G α g).symm

/-- Under any trivial continuous action of `G` on `ZMod p`, `cohomFpAddEquivH1 p G htriv α` is the
cohomology class of `cohomFpCocycle1 p G htriv α`. -/
theorem cohomFpAddEquivH1_apply_of_smul_eq_self [DistribMulAction G (ZMod p)]
    [ContinuousSMul G (ZMod p)] (htriv : ∀ (g : G) (m : ZMod p), g • m = m)
    (α : cohomFp p G 1) :
    cohomFpAddEquivH1 p G htriv α = (cohomFpCocycle1 p G htriv α : H1 G (ZMod p)) := by
  obtain rfl : ‹DistribMulAction G (ZMod p)› = trivialZModAction p G :=
    DistribMulAction.ext (funext fun g ↦ funext fun m ↦ htriv g m)
  let _ := trivialZModAction p G
  exact cohomFpAddEquivH1_trivialZModAction_apply p G α

/-- `ZMod p`-linear equivalence between `cohomFp p G 1` and `ContCohomology.H1 G (ZMod p)` for any
trivial continuous action of `G` on `ZMod p`, matching `cohomFpLinearEquivH2` in degree `2`. -/
noncomputable def cohomFpLinearEquivH1 [DistribMulAction G (ZMod p)]
    [ContinuousSMul G (ZMod p)] (htriv : ∀ (g : G) (m : ZMod p), g • m = m) :
    cohomFp p G 1 ≃ₗ[ZMod p] H1 G (ZMod p) :=
  LinearEquiv.ofBijective ((cohomFpAddEquivH1 p G htriv).toAddMonoidHom.toZModLinearMap p)
    (cohomFpAddEquivH1 p G htriv).bijective

@[simp, grind =] theorem cohomFpLinearEquivH1_apply [DistribMulAction G (ZMod p)]
    [ContinuousSMul G (ZMod p)] (htriv : ∀ (g : G) (m : ZMod p), g • m = m)
    (α : cohomFp p G 1) :
    cohomFpLinearEquivH1 p G htriv α = cohomFpAddEquivH1 p G htriv α := rfl

/-- Under `cohomFpAddEquivH2`, the cup product `cupFp p G α β` is represented by the explicit
product `2`-cocycle `(g₁, g₂) ↦ cohomFpEval p G α g₁ * cohomFpEval p G β g₂`. -/
theorem cohomFpAddEquivH2_cupFp_eq_mk [LocallyCompactSpace G] [DistribMulAction G (ZMod p)]
    [ContinuousSMul G (ZMod p)] (htriv : ∀ (g : G) (m : ZMod p), g • m = m)
    (α β : cohomFp p G 1) :
    cohomFpAddEquivH2 p G htriv (cupFp p G α β) =
      ((⟨fun q : G × G ↦ cohomFpEval p G α q.1 * cohomFpEval p G β q.2, by
          simpa only [AddMonoidHom.mul_apply, htriv] using
            cup11_mem_Z2 G (ZMod p) (ZMod p) (ZMod p) AddMonoidHom.mul continuous_mul
              (smul_mul_smul_of_smul_eq_self htriv) (cohomFpEval_mem_Z1 p G htriv α)
              (cohomFpEval_mem_Z1 p G htriv β)⟩ : Z2 G (ZMod p)) : H2 G (ZMod p)) := by
  rw [cohomFpAddEquivH2_cupFp, cohomFpAddEquivH1_apply_of_smul_eq_self,
    cohomFpAddEquivH1_apply_of_smul_eq_self]
  refine (explicitCup11_mk G (ZMod p) (ZMod p) (ZMod p) AddMonoidHom.mul continuous_mul
    (smul_mul_smul_of_smul_eq_self htriv) (cohomFpCocycle1 p G htriv α)
    (cohomFpCocycle1 p G htriv β)).trans ?_
  exact congrArg (fun z : Z2 G (ZMod p) ↦ (z : H2 G (ZMod p)))
    (Subtype.ext (funext fun q ↦ by simp [htriv]))

/-- **Heisenberg primitive criterion for cup-product vanishing**: for locally compact `G`,
`cupFp p G α β = 0` in `cohomFp p G 2` if and only if there exists a continuous map
`f : G → ZMod p` satisfying
`f (g₁ * g₂) = f g₁ + f g₂ + cohomFpEval p G α g₁ * cohomFpEval p G β g₂` for all `g₁, g₂ : G`. -/
theorem cupFp_eq_zero_iff_exists_heisenberg [LocallyCompactSpace G] (α β : cohomFp p G 1) :
    cupFp p G α β = 0 ↔
      ∃ f : G → ZMod p, Continuous f ∧
        ∀ g₁ g₂ : G, f (g₁ * g₂) = f g₁ + f g₂ + cohomFpEval p G α g₁ * cohomFpEval p G β g₂ := by
  let _ := trivialZModAction p G
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := fun _ _ ↦ rfl
  rw [cupFp_eq_zero_iff p G htriv, cohomFpAddEquivH1_apply_of_smul_eq_self,
    cohomFpAddEquivH1_apply_of_smul_eq_self]
  refine (explicitCup11_eq_zero_iff (μ := AddMonoidHom.mul) continuous_mul
    (smul_mul_smul_of_smul_eq_self htriv) (cohomFpCocycle1 p G htriv α)
    (cohomFpCocycle1 p G htriv β)).trans ?_
  exact exists_congr fun f ↦
    ⟨fun hf ↦ ⟨hf.continuous, fun g₁ g₂ ↦ hf.apply_mul g₁ g₂⟩,
      fun ⟨hcont, hmul⟩ ↦ ⟨hcont, fun g₁ g₂ ↦ hmul g₁ g₂⟩⟩

end CohomFpEvalExplicitBridge

/-! ### 2. Higher Massey cochains and Massey products in `cohomFp` -/

/-- A defining system of upper-triangular cochains for the `n`-fold Massey product of
`α : Fin n → cohomFp p G 1` with trivial `ZMod p` coefficients.

The entries `entry i j : G → ZMod p` (`0 ≤ i, j ≤ n`) vanish on and below the diagonal as well as
in the `(0, n)` corner, are continuous on `G`, match `cohomFpEval p G (α h)` along every non-corner
superdiagonal `(h, h + 1)`, and satisfy the unipotent matrix multiplication law on every proper
upper-triangular pair `(i, j) ≠ (0, n)`. -/
@[ext]
structure MasseyCochains (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {n : ℕ} (α : Fin n → cohomFp p G 1) where
  /-- Matrix entries `entry i j : G → ZMod p` for `0 ≤ i, j ≤ n`. -/
  entry : Fin (n + 1) → Fin (n + 1) → G → ZMod p
  /-- All diagonal and subdiagonal entries vanish. -/
  entry_eq_zero_of_le : ∀ i j : Fin (n + 1), j ≤ i → entry i j = 0
  /-- The top-right `(0, n)` corner entry is normalized to zero. -/
  entry_corner_eq_zero : entry 0 (Fin.last n) = 0
  /-- Every matrix entry is continuous. -/
  continuous_entry : ∀ i j : Fin (n + 1), Continuous (entry i j)
  /-- Every non-corner superdiagonal entry `(h, h + 1)` evaluates `α h`. -/
  entry_superdiag :
    ∀ h : Fin n, (h.castSucc, h.succ) ≠ (0, Fin.last n) →
      ∀ g : G, entry h.castSucc h.succ g = cohomFpEval p G (α h) g
  /-- Unipotent multiplication law on all proper strictly upper-triangular pairs `(i, j)`. -/
  entry_mul :
    ∀ i j : Fin (n + 1), i < j → (i, j) ≠ (0, Fin.last n) → ∀ g₁ g₂ : G,
      entry i j (g₁ * g₂) =
        entry i j g₁ + entry i j g₂ + ∑ k ∈ Finset.Ioo i j, entry i k g₁ * entry k j g₂

namespace MasseyCochains

section Basic

variable {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {n : ℕ} {α : Fin n → cohomFp p G 1}

@[simp, grind =] theorem entry_corner_apply (C : MasseyCochains p G α) (g : G) :
    C.entry 0 (Fin.last n) g = 0 := by rw [C.entry_corner_eq_zero, Pi.zero_apply]

/-- Diagonal and subdiagonal entries vanish at every `g : G`. -/
theorem entry_apply_eq_zero_of_le (C : MasseyCochains p G α) {i j : Fin (n + 1)} (hij : j ≤ i)
    (g : G) : C.entry i j g = 0 := by rw [C.entry_eq_zero_of_le i j hij, Pi.zero_apply]

@[simp, grind =] theorem entry_self (C : MasseyCochains p G α) (i : Fin (n + 1)) :
    C.entry i i = 0 := C.entry_eq_zero_of_le i i le_rfl

/-- For `2 ≤ n`, no superdiagonal pair `(h.castSucc, h.succ)` coincides with `(0, Fin.last n)`. -/
theorem superdiag_ne_corner_of_two_le (hn : 2 ≤ n) (h : Fin n) :
    (h.castSucc, h.succ) ≠ (0, Fin.last n) := by
  intro heq
  have h0 : h.1 = 0 := by simpa [Fin.ext_iff] using congrArg Prod.fst heq
  have h1 : h.1 + 1 = n := by simpa [Fin.ext_iff] using congrArg Prod.snd heq
  omega

/-- For `2 ≤ n`, every superdiagonal entry `(h, h + 1)` equals `cohomFpEval p G (α h)`. -/
theorem entry_superdiag_of_two_le (C : MasseyCochains p G α) (hn : 2 ≤ n) (h : Fin n) (g : G) :
    C.entry h.castSucc h.succ g = cohomFpEval p G (α h) g :=
  C.entry_superdiag h (superdiag_ne_corner_of_two_le hn h) g

private lemma entry_one_eq_zero_aux (C : MasseyCochains p G α) :
    ∀ (m : ℕ) (i j : Fin (n + 1)), j.1 - i.1 = m → C.entry i j 1 = 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i j hm
    subst hm
    rcases le_or_gt j i with hij | hij
    · exact C.entry_apply_eq_zero_of_le hij 1
    · by_cases hne : (i, j) = (0, Fin.last n)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
        exact C.entry_corner_apply 1
      · have hmul := C.entry_mul i j hij hne 1 1
        have hsum : ∑ k ∈ Finset.Ioo i j, C.entry i k 1 * C.entry k j 1 = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          obtain ⟨hik, hkj⟩ := Finset.mem_Ioo.mp hk
          have hik' : i.1 < k.1 := hik
          have hkj' : k.1 < j.1 := hkj
          rw [ih (k.1 - i.1) (by omega) i k rfl, zero_mul]
        rw [mul_one, hsum, add_zero] at hmul
        linear_combination -hmul

/-- Every entry of a `MasseyCochains` system vanishes at `1 : G`. -/
@[simp, grind =] theorem entry_one_eq_zero (C : MasseyCochains p G α) (i j : Fin (n + 1)) :
    C.entry i j 1 = 0 :=
  entry_one_eq_zero_aux C (j.1 - i.1) i j rfl

/-- Pointwise equivalence between the unipotent multiplication identity on `C.entry i j` and the
inhomogeneous `1`-cochain differential formula under a trivial `G`-action on `ZMod p`. -/
theorem entry_mul_apply_iff_d1_apply [DistribMulAction G (ZMod p)]
    (htriv : ∀ (g : G) (m : ZMod p), g • m = m) (C : MasseyCochains p G α)
    (i j : Fin (n + 1)) (g₁ g₂ : G) :
    (C.entry i j (g₁ * g₂) =
        C.entry i j g₁ + C.entry i j g₂ + ∑ k ∈ Finset.Ioo i j, C.entry i k g₁ * C.entry k j g₂) ↔
      d1 G (ZMod p) (C.entry i j) (g₁, g₂) =
        -∑ k ∈ Finset.Ioo i j, C.entry i k g₁ * C.entry k j g₂ := by
  rw [d1_apply, htriv]
  exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by linear_combination -h⟩

/-- **Cochain-differential characterization of `entry_mul`**: under a trivial `G`-action on
`ZMod p`, the unipotent multiplication formula for `(i, j)` holds for all `g₁, g₂ : G` if and only
if `d¹(C.entry i j)(g₁, g₂) = -∑ k ∈ Ioo i j, C.entry i k g₁ * C.entry k j g₂` for all `g₁, g₂`. -/
theorem entry_mul_iff_d1 [DistribMulAction G (ZMod p)]
    (htriv : ∀ (g : G) (m : ZMod p), g • m = m) (C : MasseyCochains p G α)
    (i j : Fin (n + 1)) :
    (∀ g₁ g₂ : G,
      C.entry i j (g₁ * g₂) =
        C.entry i j g₁ + C.entry i j g₂ +
          ∑ k ∈ Finset.Ioo i j, C.entry i k g₁ * C.entry k j g₂) ↔
      ∀ g₁ g₂ : G,
        d1 G (ZMod p) (C.entry i j) (g₁, g₂) =
          -∑ k ∈ Finset.Ioo i j, C.entry i k g₁ * C.entry k j g₂ :=
  forall₂_congr fun g₁ g₂ ↦ C.entry_mul_apply_iff_d1_apply htriv i j g₁ g₂

/-- On every proper strictly upper-triangular pair `(i, j) ≠ (0, Fin.last n)`, the differential
`d¹(C.entry i j)` equals `-∑ k ∈ Ioo i j, C.entry i k g₁ * C.entry k j g₂`. -/
theorem d1_entry_apply [DistribMulAction G (ZMod p)]
    (htriv : ∀ (g : G) (m : ZMod p), g • m = m) (C : MasseyCochains p G α)
    {i j : Fin (n + 1)} (hij : i < j) (hne : (i, j) ≠ (0, Fin.last n)) (g₁ g₂ : G) :
    d1 G (ZMod p) (C.entry i j) (g₁, g₂) =
      -∑ k ∈ Finset.Ioo i j, C.entry i k g₁ * C.entry k j g₂ :=
  (C.entry_mul_apply_iff_d1_apply htriv i j g₁ g₂).mp (C.entry_mul i j hij hne g₁ g₂)

/-! #### The defining 2-cocycle of a Massey cochain system -/

/-- The inhomogeneous `2`-cochain `G × G → ZMod p` defined by `C : MasseyCochains p G α`:
`(g₁, g₂) ↦ ∑ k ∈ Ioo 0 (Fin.last n), C.entry 0 k g₁ * C.entry k (Fin.last n) g₂`. -/
def masseyCocycleFun (C : MasseyCochains p G α) (q : G × G) : ZMod p :=
  ∑ k ∈ Finset.Ioo 0 (Fin.last n), C.entry 0 k q.1 * C.entry k (Fin.last n) q.2

/-- Defining equation for `ProfiniteMassey.MasseyCochains.masseyCocycleFun`. -/
theorem masseyCocycleFun_def (C : MasseyCochains p G α) (q : G × G) :
    C.masseyCocycleFun q =
      ∑ k ∈ Finset.Ioo 0 (Fin.last n), C.entry 0 k q.1 * C.entry k (Fin.last n) q.2 := rfl

@[simp, grind =] theorem masseyCocycleFun_apply (C : MasseyCochains p G α) (g₁ g₂ : G) :
    C.masseyCocycleFun (g₁, g₂) =
      ∑ k ∈ Finset.Ioo 0 (Fin.last n), C.entry 0 k g₁ * C.entry k (Fin.last n) g₂ := rfl

/-- `masseyCocycleFun` vanishes when its left argument is `1`. -/
@[grind =] theorem masseyCocycleFun_one_left (C : MasseyCochains p G α) (g : G) :
    C.masseyCocycleFun (1, g) = 0 := by simp

/-- `masseyCocycleFun` vanishes when its right argument is `1`. -/
@[grind =] theorem masseyCocycleFun_one_right (C : MasseyCochains p G α) (g : G) :
    C.masseyCocycleFun (g, 1) = 0 := by simp

/-- The Massey `2`-cochain `C.masseyCocycleFun : G × G → ZMod p` is continuous. -/
theorem continuous_masseyCocycleFun (C : MasseyCochains p G α) :
    Continuous C.masseyCocycleFun := by
  classical
  have hsum : ∀ s : Finset (Fin (n + 1)),
      Continuous (fun q : G × G ↦ ∑ k ∈ s, C.entry 0 k q.1 * C.entry k (Fin.last n) q.2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (((C.continuous_entry 0 k).comp continuous_fst).mul
        ((C.continuous_entry k (Fin.last n)).comp continuous_snd)).add ih
  exact hsum (Finset.Ioo 0 (Fin.last n))

private lemma sum_Ioo_reassoc (C : MasseyCochains p G α) (g₁ g₂ g₃ : G) :
    ∑ k ∈ Finset.Ioo 0 (Fin.last n),
        ∑ r ∈ Finset.Ioo 0 k, C.entry 0 r g₁ * C.entry r k g₂ * C.entry k (Fin.last n) g₃ =
      ∑ r ∈ Finset.Ioo 0 (Fin.last n),
        ∑ k ∈ Finset.Ioo r (Fin.last n),
          C.entry 0 r g₁ * (C.entry r k g₂ * C.entry k (Fin.last n) g₃) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun x ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ fun _ _ ↦ mul_assoc _ _ _
  · intro ⟨k, r⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Ioo] at hx ⊢
    exact ⟨⟨hx.2.1, lt_trans hx.2.2 hx.1.2⟩, ⟨hx.2.2, hx.1.2⟩⟩
  · intro ⟨k₁, r₁⟩ _ ⟨k₂, r₂⟩ _ h
    cases h; rfl
  · intro ⟨r, k⟩ hy
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioo] at hy
    refine ⟨⟨k, r⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioo]
    exact ⟨⟨lt_trans hy.1.1 hy.2.1, hy.2.2⟩, ⟨hy.1.1, hy.2.1⟩⟩

/-- **The Massey `2`-cocycle theorem**: under any trivial action of `G` on `ZMod p`,
`C.masseyCocycleFun` satisfies `groupCohomology.IsCocycle₂`. -/
theorem isCocycle₂_masseyCocycleFun [DistribMulAction G (ZMod p)]
    (htriv : ∀ (g : G) (m : ZMod p), g • m = m) (C : MasseyCochains p G α) :
    groupCohomology.IsCocycle₂ C.masseyCocycleFun := by
  intro g₁ g₂ g₃
  rw [htriv]
  have hleft : C.masseyCocycleFun (g₁ * g₂, g₃) = C.masseyCocycleFun (g₁, g₃) +
      C.masseyCocycleFun (g₂, g₃) + ∑ k ∈ Finset.Ioo 0 (Fin.last n),
        ∑ r ∈ Finset.Ioo 0 k, C.entry 0 r g₁ * C.entry r k g₂ * C.entry k (Fin.last n) g₃ := by
    rw [masseyCocycleFun_apply, masseyCocycleFun_apply, masseyCocycleFun_apply,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨h0k, hkn⟩ := Finset.mem_Ioo.mp hk
    rw [C.entry_mul 0 k h0k (fun h ↦ hkn.ne (congrArg Prod.snd h)) g₁ g₂, add_mul, add_mul,
      Finset.sum_mul]
  have hright : C.masseyCocycleFun (g₁, g₂ * g₃) = C.masseyCocycleFun (g₁, g₂) +
      C.masseyCocycleFun (g₁, g₃) + ∑ r ∈ Finset.Ioo 0 (Fin.last n),
        ∑ k ∈ Finset.Ioo r (Fin.last n),
          C.entry 0 r g₁ * (C.entry r k g₂ * C.entry k (Fin.last n) g₃) := by
    rw [masseyCocycleFun_apply, masseyCocycleFun_apply, masseyCocycleFun_apply,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨h0r, hrn⟩ := Finset.mem_Ioo.mp hr
    rw [C.entry_mul r (Fin.last n) hrn (fun h ↦ h0r.ne' (congrArg Prod.fst h)) g₂ g₃, mul_add,
      mul_add, Finset.mul_sum]
  rw [hleft, hright, sum_Ioo_reassoc]; abel

/-- Under any trivial action of `G` on `ZMod p`, `d²` kills `C.masseyCocycleFun`. -/
theorem d2_masseyCocycleFun [DistribMulAction G (ZMod p)]
    (htriv : ∀ (g : G) (m : ZMod p), g • m = m) (C : MasseyCochains p G α) :
    d2 G (ZMod p) C.masseyCocycleFun = 0 :=
  d2_apply_eq_zero_iff.2 (C.isCocycle₂_masseyCocycleFun htriv)

/-- Under any trivial action of `G` on `ZMod p`, `C.masseyCocycleFun` lies in
`ContCohomology.Z2 G (ZMod p)`. -/
theorem masseyCocycleFun_mem_Z2 [DistribMulAction G (ZMod p)]
    (htriv : ∀ (g : G) (m : ZMod p), g • m = m) (C : MasseyCochains p G α) :
    C.masseyCocycleFun ∈ Z2 G (ZMod p) :=
  mem_Z2_iff.2 ⟨C.continuous_masseyCocycleFun, C.isCocycle₂_masseyCocycleFun htriv⟩

/-- The bundled continuous `2`-cocycle in `ContCohomology.Z2 G (ZMod p)` defined by `C`. -/
def masseyCocycle [DistribMulAction G (ZMod p)]
    (htriv : ∀ (g : G) (m : ZMod p), g • m = m) (C : MasseyCochains p G α) : Z2 G (ZMod p) :=
  ⟨C.masseyCocycleFun, C.masseyCocycleFun_mem_Z2 htriv⟩

@[simp, grind =] theorem coe_masseyCocycle [DistribMulAction G (ZMod p)]
    (htriv : ∀ (g : G) (m : ZMod p), g • m = m) (C : MasseyCochains p G α) :
    (C.masseyCocycle htriv : G × G → ZMod p) = C.masseyCocycleFun := rfl

@[simp, grind =] theorem masseyCocycle_apply [DistribMulAction G (ZMod p)]
    (htriv : ∀ (g : G) (m : ZMod p), g • m = m) (C : MasseyCochains p G α) (q : G × G) :
    (C.masseyCocycle htriv : G × G → ZMod p) q = C.masseyCocycleFun q := rfl

/-! #### Cohomology value `masseyValue` and vanishing criterion -/

/-- The degree-two cohomology class in `cohomFp p G 2` represented by `C.masseyCocycle` (for
locally compact `G`). -/
noncomputable def masseyValue [LocallyCompactSpace G] (C : MasseyCochains p G α) :
    cohomFp p G 2 :=
  let _ := trivialZModAction p G
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  (cohomFpLinearEquivH2 p G (fun _ _ ↦ rfl)).symm
    (C.masseyCocycle (fun _ _ ↦ rfl) : H2 G (ZMod p))

/-- Defining equation for `ProfiniteMassey.MasseyCochains.masseyValue`. -/
theorem masseyValue_def [LocallyCompactSpace G] (C : MasseyCochains p G α) :
    let _ := trivialZModAction p G
    have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
    C.masseyValue =
      (cohomFpLinearEquivH2 p G (fun _ _ ↦ rfl)).symm
        (C.masseyCocycle (fun _ _ ↦ rfl) : H2 G (ZMod p)) := rfl

/-- Under `cohomFpLinearEquivH2`, `C.masseyValue` corresponds to the cohomology class of
`C.masseyCocycle htriv` in `ContCohomology.H2 G (ZMod p)` for any trivial continuous action. -/
theorem cohomFpLinearEquivH2_masseyValue [LocallyCompactSpace G]
    [DistribMulAction G (ZMod p)] [ContinuousSMul G (ZMod p)]
    (htriv : ∀ (g : G) (m : ZMod p), g • m = m) (C : MasseyCochains p G α) :
    cohomFpLinearEquivH2 p G htriv C.masseyValue = (C.masseyCocycle htriv : H2 G (ZMod p)) := by
  obtain rfl : ‹DistribMulAction G (ZMod p)› = trivialZModAction p G :=
    DistribMulAction.ext (funext fun g ↦ funext fun m ↦ htriv g m)
  let _ := trivialZModAction p G
  exact (cohomFpLinearEquivH2 p G (fun _ _ ↦ rfl)).apply_symm_apply _

/-- Under `cohomFpAddEquivH2`, `C.masseyValue` corresponds to the cohomology class of
`C.masseyCocycle htriv` in `ContCohomology.H2 G (ZMod p)` for any trivial continuous action. -/
theorem cohomFpAddEquivH2_masseyValue [LocallyCompactSpace G]
    [DistribMulAction G (ZMod p)] [ContinuousSMul G (ZMod p)]
    (htriv : ∀ (g : G) (m : ZMod p), g • m = m) (C : MasseyCochains p G α) :
    cohomFpAddEquivH2 p G htriv C.masseyValue = (C.masseyCocycle htriv : H2 G (ZMod p)) := by
  rw [← cohomFpLinearEquivH2_apply]
  exact C.cohomFpLinearEquivH2_masseyValue htriv

/-- Any map `f : G → ZMod p` satisfying the corner unipotent multiplication equation for `C`
automatically vanishes at `1 : G`. -/
theorem apply_one_eq_zero_of_mul_eq_add_masseyCocycleFun (C : MasseyCochains p G α)
    {f : G → ZMod p}
    (hf : ∀ g₁ g₂ : G,
      f (g₁ * g₂) = f g₁ + f g₂ +
        ∑ k ∈ Finset.Ioo 0 (Fin.last n), C.entry 0 k g₁ * C.entry k (Fin.last n) g₂) :
    f 1 = 0 := by
  have h1 := hf 1 1
  simp only [mul_one, entry_one_eq_zero, zero_mul, Finset.sum_const_zero, add_zero] at h1
  linear_combination -h1

/-- **Vanishing criterion for `masseyValue`**: for locally compact `G`, `C.masseyValue = 0` in
`cohomFp p G 2` if and only if there exists a continuous corner primitive `f : G → ZMod p` with
`f (g₁ * g₂) = f g₁ + f g₂ + ∑ k ∈ Ioo 0 (Fin.last n), C.entry 0 k g₁ * C.entry k (Fin.last n) g₂`
for all `g₁, g₂ : G`. -/
theorem masseyValue_eq_zero_iff [LocallyCompactSpace G] (C : MasseyCochains p G α) :
    C.masseyValue = 0 ↔
      ∃ f : G → ZMod p, Continuous f ∧ ∀ g₁ g₂ : G,
        f (g₁ * g₂) = f g₁ + f g₂ +
          ∑ k ∈ Finset.Ioo 0 (Fin.last n), C.entry 0 k g₁ * C.entry k (Fin.last n) g₂ := by
  let _ := trivialZModAction p G
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := fun _ _ ↦ rfl
  rw [← (cohomFpAddEquivH2 p G htriv).map_eq_zero_iff, C.cohomFpAddEquivH2_masseyValue htriv,
    H2pi_eq_zero_iff, coe_masseyCocycle, mem_B2_iff']
  constructor
  · rintro ⟨c, hc, hd⟩
    refine ⟨fun g ↦ -c g, hc.neg, fun g₁ g₂ ↦ ?_⟩
    have h := hd g₁ g₂
    rw [htriv, masseyCocycleFun_apply] at h
    linear_combination h
  · rintro ⟨f, hf, hmul⟩
    refine ⟨fun g ↦ -f g, hf.neg, fun g₁ g₂ ↦ ?_⟩
    rw [htriv, masseyCocycleFun_apply]
    linear_combination hmul g₁ g₂

private lemma fin_Ioo_empty_of_le {m : ℕ} {i j : Fin m} (h : j.1 ≤ i.1 + 1) :
    Finset.Ioo i j = ∅ := by
  ext r; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, Fin.lt_def]; omega

private lemma fin_Ioo_singleton {m : ℕ} {i r₀ j : Fin m} (hr₀ : r₀.1 = i.1 + 1)
    (hj : j.1 = i.1 + 2) : Finset.Ioo i j = {r₀} := by
  ext r; simp only [Finset.mem_Ioo, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def]; omega

/-- For `3 ≤ n`, the existence of a `MasseyCochains` system forces every consecutive cup product
`cupFp p G (α ⟨k, _⟩) (α ⟨k + 1, _⟩)` to vanish. -/
theorem cupFp_eq_zero_of_succ [LocallyCompactSpace G] (C : MasseyCochains p G α) (hn : 3 ≤ n)
    (k : ℕ) (hk : k + 1 < n) :
    cupFp p G (α ⟨k, by omega⟩) (α ⟨k + 1, hk⟩) = 0 := by
  let i : Fin (n + 1) := ⟨k, by omega⟩
  let m : Fin (n + 1) := ⟨k + 1, by omega⟩
  let j : Fin (n + 1) := ⟨k + 2, by omega⟩
  have hne : (i, j) ≠ (0, Fin.last n) := fun h ↦ by
    have h1 : k = 0 := by simpa [i, Fin.ext_iff] using congrArg Prod.fst h
    have h2 : k + 2 = n := by simpa [j, Fin.ext_iff] using congrArg Prod.snd h
    omega
  have h1 : C.entry i m = cohomFpEval p G (α ⟨k, by omega⟩) :=
    funext (C.entry_superdiag_of_two_le (by omega) ⟨k, by omega⟩)
  have h2 : C.entry m j = cohomFpEval p G (α ⟨k + 1, hk⟩) :=
    funext (C.entry_superdiag_of_two_le (by omega) ⟨k + 1, hk⟩)
  refine (cupFp_eq_zero_iff_exists_heisenberg p G _ _).2 ⟨C.entry i j, C.continuous_entry i j, ?_⟩
  intro g₁ g₂
  have hmul := C.entry_mul i j (by change k < k + 2; omega) hne g₁ g₂
  rwa [fin_Ioo_singleton (r₀ := m) rfl rfl, Finset.sum_singleton, h1, h2] at hmul

/-! #### Contravariant pullback of Massey cochains -/

/-- Pullback of a `MasseyCochains` system along a continuous group homomorphism `φ : H →ₜ* G`. -/
def comap {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : H →ₜ* G) (C : MasseyCochains p G α) :
    MasseyCochains p H (fun m ↦ cohomFpMap p φ 1 (α m)) where
  entry i j h := C.entry i j (φ h)
  entry_eq_zero_of_le i j hij := funext fun h ↦ C.entry_apply_eq_zero_of_le hij (φ h)
  entry_corner_eq_zero := funext fun h ↦ C.entry_corner_apply (φ h)
  continuous_entry i j := (C.continuous_entry i j).comp φ.continuous
  entry_superdiag m hne h := by
    rw [cohomFpEval_cohomFpMap, C.entry_superdiag m hne (φ h)]
  entry_mul i j hij hne h₁ h₂ := by
    rw [map_mul φ, C.entry_mul i j hij hne (φ h₁) (φ h₂)]

@[simp, grind =] theorem comap_entry {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) (C : MasseyCochains p G α) (i j : Fin (n + 1)) (h : H) :
    (C.comap φ).entry i j h = C.entry i j (φ h) := rfl

@[simp, grind =] theorem masseyCocycleFun_comap {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) (C : MasseyCochains p G α) (q : H × H) :
    (C.comap φ).masseyCocycleFun q = C.masseyCocycleFun (φ q.1, φ q.2) := rfl

/-- **Naturality of `masseyValue`**: pulling back a `MasseyCochains` system along `φ : H →ₜ* G`
maps its cohomology value by `cohomFpMap p φ 2`. -/
@[simp, grind =] theorem masseyValue_comap [LocallyCompactSpace G] {H : Type u} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    (φ : H →ₜ* G) (C : MasseyCochains p G α) :
    (C.comap φ).masseyValue = cohomFpMap p φ 2 C.masseyValue := by
  let _ := trivialZModAction p G
  let _ := trivialZModAction p H
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  have : ContinuousSMul H (ZMod p) := ⟨continuous_snd⟩
  apply (cohomFpAddEquivH2 p H (fun _ _ ↦ rfl)).injective
  rw [cohomFpAddEquivH2_masseyValue, cohomFpAddEquivH2_cohomFpMap p G (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) φ,
    cohomFpAddEquivH2_masseyValue, explicitMap2_mk]
  refine congrArg (fun z : Z2 H (ZMod p) ↦ (z : H2 H (ZMod p)))
    (Subtype.ext (funext fun ⟨h₁, h₂⟩ ↦ ?_))
  exact (cocyclesMap2_apply G (ZMod p) H (ZMod p) φ (AddMonoidHom.id (ZMod p)) continuous_id
    (fun _ _ ↦ rfl) (C.masseyCocycle (fun _ _ ↦ rfl)) h₁ h₂).symm

end Basic

/-! #### Explicit constructors (`zero`, `ofPair`, `ofTriple`) -/

section Constructors

variable (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The identically zero `MasseyCochains` system for `0 : Fin n → cohomFp p G 1`. -/
def zero (n : ℕ) : MasseyCochains p G (0 : Fin n → cohomFp p G 1) where
  entry _ _ _ := 0
  entry_eq_zero_of_le _ _ _ := rfl
  entry_corner_eq_zero := rfl
  continuous_entry _ _ := continuous_const
  entry_superdiag _ _ _ := by simp
  entry_mul _ _ _ _ _ _ := by simp

@[simp, grind =] theorem zero_entry (n : ℕ) (i j : Fin (n + 1)) (g : G) :
    (zero p G n).entry i j g = 0 := rfl

@[simp, grind =] theorem masseyValue_zero [LocallyCompactSpace G] (n : ℕ) :
    (zero p G n).masseyValue = 0 :=
  (masseyValue_eq_zero_iff (zero p G n)).2 ⟨0, continuous_const, fun _ _ ↦ by simp⟩

/-- The canonical `2`-fold `MasseyCochains` system for `![α₀, α₁]`, with `α₀` at `(0, 1)`, `α₁`
at `(1, 2)`, and `0` elsewhere. -/
noncomputable def ofPair (α₀ α₁ : cohomFp p G 1) : MasseyCochains p G ![α₀, α₁] where
  entry i j :=
    if (i, j) = (0, 1) then cohomFpEval p G α₀
    else if (i, j) = (1, 2) then cohomFpEval p G α₁
    else 0
  entry_eq_zero_of_le i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  entry_corner_eq_zero := rfl
  continuous_entry i j := by
    fin_cases i <;> fin_cases j <;>
      first | exact continuous_const | exact continuous_cohomFpEval p G _
  entry_superdiag h _ g := by fin_cases h <;> simp
  entry_mul i j hij hne g₁ g₂ := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact absurd rfl hne
      | (rw [fin_Ioo_empty_of_le (by decide)]; simp)

/-- A `2`-fold `MasseyCochains` system for `![α₀, α₁]` is uniquely determined by the axioms. -/
noncomputable instance instUniqueOfPair (α₀ α₁ : cohomFp p G 1) :
    Unique (MasseyCochains p G ![α₀, α₁]) where
  default := ofPair p G α₀ α₁
  uniq C := by
    ext i j g
    fin_cases i <;> fin_cases j <;>
      first
      | exact C.entry_apply_eq_zero_of_le (by decide) g
      | exact C.entry_corner_apply g
      | simpa [ofPair] using C.entry_superdiag 0 (by decide) g
      | simpa [ofPair] using C.entry_superdiag 1 (by decide) g

/-- At length `2`, `masseyCocycleFun` of `ofPair p G α₀ α₁` evaluates to the pointwise product of
character evaluations. -/
@[grind =] theorem masseyCocycleFun_ofPair (α₀ α₁ : cohomFp p G 1) (g₁ g₂ : G) :
    (ofPair p G α₀ α₁).masseyCocycleFun (g₁, g₂) =
      cohomFpEval p G α₀ g₁ * cohomFpEval p G α₁ g₂ := by
  rw [masseyCocycleFun_apply, fin_Ioo_singleton (r₀ := (1 : Fin 3)) rfl rfl, Finset.sum_singleton]
  rfl

/-- The cohomology value of `ofPair p G α₀ α₁` is the cup product `cupFp p G α₀ α₁`. -/
@[simp, grind =] theorem masseyValue_ofPair [LocallyCompactSpace G] (α₀ α₁ : cohomFp p G 1) :
    (ofPair p G α₀ α₁).masseyValue = cupFp p G α₀ α₁ := by
  let _ := trivialZModAction p G
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  apply (cohomFpAddEquivH2 p G (fun _ _ ↦ rfl)).injective
  rw [cohomFpAddEquivH2_masseyValue, cohomFpAddEquivH2_cupFp_eq_mk]
  exact congrArg (fun z : Z2 G (ZMod p) ↦ (z : H2 G (ZMod p)))
    (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ masseyCocycleFun_ofPair p G α₀ α₁ g₁ g₂))

/-- Construct a `3`-fold `MasseyCochains` system for `![α₀, α₁, α₂]` from continuous Heisenberg
primitives `f₀₂, f₁₃ : G → ZMod p` trivializing `cupFp p G α₀ α₁` and `cupFp p G α₁ α₂`. -/
noncomputable def ofTriple (α₀ α₁ α₂ : cohomFp p G 1)
    (f₀₂ f₁₃ : G → ZMod p) (hf₀₂ : Continuous f₀₂) (hf₁₃ : Continuous f₁₃)
    (hm₀₂ : ∀ g₁ g₂ : G, f₀₂ (g₁ * g₂) =
      f₀₂ g₁ + f₀₂ g₂ + cohomFpEval p G α₀ g₁ * cohomFpEval p G α₁ g₂)
    (hm₁₃ : ∀ g₁ g₂ : G, f₁₃ (g₁ * g₂) =
      f₁₃ g₁ + f₁₃ g₂ + cohomFpEval p G α₁ g₁ * cohomFpEval p G α₂ g₂) :
    MasseyCochains p G ![α₀, α₁, α₂] where
  entry i j :=
    if (i, j) = (0, 1) then cohomFpEval p G α₀
    else if (i, j) = (1, 2) then cohomFpEval p G α₁
    else if (i, j) = (2, 3) then cohomFpEval p G α₂
    else if (i, j) = (0, 2) then f₀₂
    else if (i, j) = (1, 3) then f₁₃
    else 0
  entry_eq_zero_of_le i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  entry_corner_eq_zero := rfl
  continuous_entry i j := by
    fin_cases i <;> fin_cases j <;>
      first | exact continuous_const | exact continuous_cohomFpEval p G _ | exact hf₀₂ | exact hf₁₃
  entry_superdiag h _ g := by fin_cases h <;> simp
  entry_mul i j hij hne g₁ g₂ := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact absurd rfl hne
      | (rw [fin_Ioo_singleton (r₀ := (1 : Fin 4)) rfl rfl]; simpa using hm₀₂ g₁ g₂)
      | (rw [fin_Ioo_singleton (r₀ := (2 : Fin 4)) rfl rfl]; simpa using hm₁₃ g₁ g₂)
      | (rw [fin_Ioo_empty_of_le (by decide)]; simp)

end Constructors

end MasseyCochains

/-! ### 3. The `n`-fold Massey product set `masseyProduct` -/

section MasseyProduct

variable (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- The `n`-fold Massey product `⟨α₀, …, α_{n-1}⟩ ⊆ cohomFp p G 2` of `α : Fin n → cohomFp p G 1`
with trivial `ZMod p` coefficients, defined as the range of `MasseyCochains.masseyValue`. -/
noncomputable def masseyProduct {n : ℕ} (α : Fin n → cohomFp p G 1) : Set (cohomFp p G 2) :=
  Set.range (MasseyCochains.masseyValue (p := p) (G := G) (α := α))

/-- Defining equation for `ProfiniteMassey.masseyProduct`. -/
theorem masseyProduct_def {n : ℕ} (α : Fin n → cohomFp p G 1) :
    masseyProduct p G α = Set.range (MasseyCochains.masseyValue (p := p) (G := G) (α := α)) := rfl

variable {p G}

@[simp, grind =] theorem mem_masseyProduct_iff {n : ℕ} {α : Fin n → cohomFp p G 1}
    {ω : cohomFp p G 2} :
    ω ∈ masseyProduct p G α ↔ ∃ C : MasseyCochains p G α, C.masseyValue = ω := Set.mem_range

/-- For any defining system `C : MasseyCochains p G α`, `C.masseyValue` lies in
`masseyProduct p G α`. -/
theorem MasseyCochains.masseyValue_mem_masseyProduct {n : ℕ} {α : Fin n → cohomFp p G 1}
    (C : MasseyCochains p G α) : C.masseyValue ∈ masseyProduct p G α := ⟨C, rfl⟩

@[simp, grind =] theorem masseyProduct_nonempty_iff_nonempty {n : ℕ} (α : Fin n → cohomFp p G 1) :
    (masseyProduct p G α).Nonempty ↔ Nonempty (MasseyCochains p G α) :=
  Set.range_nonempty_iff_nonempty

/-- **Vanishing of the `n`-fold Massey product**: `0 ∈ masseyProduct p G α` holds if and only if
some `C : MasseyCochains p G α` admits a continuous corner primitive `f : G → ZMod p` completing
the `(0, n)` unipotent multiplication law. -/
theorem zero_mem_masseyProduct_iff {n : ℕ} (α : Fin n → cohomFp p G 1) :
    0 ∈ masseyProduct p G α ↔
      ∃ (C : MasseyCochains p G α) (f : G → ZMod p), Continuous f ∧ ∀ g₁ g₂ : G,
        f (g₁ * g₂) = f g₁ + f g₂ +
          ∑ k ∈ Finset.Ioo 0 (Fin.last n), C.entry 0 k g₁ * C.entry k (Fin.last n) g₂ := by
  rw [mem_masseyProduct_iff]
  exact exists_congr fun C ↦ C.masseyValue_eq_zero_iff

/-- The Massey product of `0 : Fin n → cohomFp p G 1` always contains `0`. -/
theorem zero_mem_masseyProduct_zero (n : ℕ) :
    (0 : cohomFp p G 2) ∈ masseyProduct p G (0 : Fin n → cohomFp p G 1) :=
  ⟨MasseyCochains.zero p G n, MasseyCochains.masseyValue_zero p G n⟩

/-- At `n = 0`, the Massey product is `{0}`. -/
@[simp, grind =] theorem masseyProduct_zero (α : Fin 0 → cohomFp p G 1) :
    masseyProduct p G α = {0} := by
  obtain rfl : α = 0 := Subsingleton.elim _ _
  refine Set.eq_singleton_iff_unique_mem.2 ⟨zero_mem_masseyProduct_zero 0, ?_⟩
  rintro _ ⟨C, rfl⟩
  have hC : C = MasseyCochains.zero p G 0 := by
    ext i j g; fin_cases i; fin_cases j; exact C.entry_apply_eq_zero_of_le le_rfl g
  rw [hC, MasseyCochains.masseyValue_zero]

/-- At `n = 1`, the Massey product is `{0}` because `(0, 1)` is the corner entry. -/
@[simp, grind =] theorem masseyProduct_one (α : Fin 1 → cohomFp p G 1) :
    masseyProduct p G α = {0} := by
  let C₀ : MasseyCochains p G α :=
    { entry := fun _ _ _ ↦ 0, entry_eq_zero_of_le := fun _ _ _ ↦ rfl
      entry_corner_eq_zero := rfl, continuous_entry := fun _ _ ↦ continuous_const
      entry_superdiag := fun h hne _ ↦ by fin_cases h; exact absurd rfl hne
      entry_mul := fun i j hij hne _ _ ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (by decide) | exact absurd rfl hne }
  have hC₀ : C₀.masseyValue = 0 :=
    (MasseyCochains.masseyValue_eq_zero_iff C₀).2 ⟨0, continuous_const, fun _ _ ↦ by simp [C₀]⟩
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨C₀, hC₀⟩, ?_⟩
  rintro _ ⟨C, rfl⟩
  have hC : C = C₀ := by
    ext i j g; fin_cases i <;> fin_cases j <;>
      first | exact C.entry_apply_eq_zero_of_le (by decide) g | exact C.entry_corner_apply g
  rw [hC, hC₀]

/-- **Two-fold Massey products are cup products**: `masseyProduct p G ![α₀, α₁]` is the singleton
`{cupFp p G α₀ α₁}`. -/
@[simp, grind =] theorem masseyProduct_two (α₀ α₁ : cohomFp p G 1) :
    masseyProduct p G ![α₀, α₁] = {cupFp p G α₀ α₁} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨⟨MasseyCochains.ofPair p G α₀ α₁, MasseyCochains.masseyValue_ofPair p G α₀ α₁⟩, ?_⟩
  rintro _ ⟨C, rfl⟩
  rw [Unique.eq_default C]
  exact MasseyCochains.masseyValue_ofPair p G α₀ α₁

/-- **Definedness of triple Massey products**: for locally compact `G`,
`masseyProduct p G ![α₀, α₁, α₂]` is nonempty if and only if both consecutive cup products
`cupFp p G α₀ α₁` and `cupFp p G α₁ α₂` vanish. -/
theorem masseyProduct_three_nonempty_iff (α₀ α₁ α₂ : cohomFp p G 1) :
    (masseyProduct p G ![α₀, α₁, α₂]).Nonempty ↔
      cupFp p G α₀ α₁ = 0 ∧ cupFp p G α₁ α₂ = 0 := by
  rw [masseyProduct_nonempty_iff_nonempty]
  constructor
  · rintro ⟨C⟩
    exact ⟨by simpa using C.cupFp_eq_zero_of_succ (by decide) 0 (by decide),
      by simpa using C.cupFp_eq_zero_of_succ (by decide) 1 (by decide)⟩
  · rintro ⟨h01, h12⟩
    obtain ⟨f₀₂, hf₀₂, hm₀₂⟩ := (cupFp_eq_zero_iff_exists_heisenberg p G α₀ α₁).1 h01
    obtain ⟨f₁₃, hf₁₃, hm₁₃⟩ := (cupFp_eq_zero_iff_exists_heisenberg p G α₁ α₂).1 h12
    exact ⟨MasseyCochains.ofTriple p G α₀ α₁ α₂ f₀₂ f₁₃ hf₀₂ hf₁₃ hm₀₂ hm₁₃⟩

/-- If `3 ≤ n` and `masseyProduct p G α` is nonempty, then every consecutive cup product
`cupFp p G (α ⟨k, _⟩) (α ⟨k + 1, _⟩)` vanishes. -/
theorem cupFp_eq_zero_of_masseyProduct_nonempty {n : ℕ} {α : Fin n → cohomFp p G 1}
    (hne : (masseyProduct p G α).Nonempty) (hn : 3 ≤ n) (k : ℕ) (hk : k + 1 < n) :
    cupFp p G (α ⟨k, by omega⟩) (α ⟨k + 1, hk⟩) = 0 := by
  obtain ⟨C⟩ := (masseyProduct_nonempty_iff_nonempty α).1 hne
  exact C.cupFp_eq_zero_of_succ hn k hk

/-! #### Functoriality of `masseyProduct` along continuous homomorphisms -/

section Functoriality

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H]

/-- **Contravariant functoriality of Massey products**: if `ω ∈ masseyProduct p G α` and
`φ : H →ₜ* G`, then `cohomFpMap p φ 2 ω` lies in
`masseyProduct p H (fun m ↦ cohomFpMap p φ 1 (α m))`. -/
theorem cohomFpMap_mem_masseyProduct (φ : H →ₜ* G) {n : ℕ} {α : Fin n → cohomFp p G 1}
    {ω : cohomFp p G 2} (hω : ω ∈ masseyProduct p G α) :
    cohomFpMap p φ 2 ω ∈ masseyProduct p H (fun m ↦ cohomFpMap p φ 1 (α m)) := by
  obtain ⟨C, rfl⟩ := mem_masseyProduct_iff.1 hω
  exact ⟨C.comap φ, C.masseyValue_comap φ⟩

/-- Image-inclusion form of contravariant functoriality for `masseyProduct`. -/
theorem image_cohomFpMap_masseyProduct_subset (φ : H →ₜ* G) {n : ℕ}
    (α : Fin n → cohomFp p G 1) :
    cohomFpMap p φ 2 '' masseyProduct p G α ⊆
      masseyProduct p H (fun m ↦ cohomFpMap p φ 1 (α m)) := by
  rintro _ ⟨ω, hω, rfl⟩
  exact cohomFpMap_mem_masseyProduct φ hω

/-- **Pullback preserves Massey-product vanishing**: if `0 ∈ masseyProduct p G α`, then
`0 ∈ masseyProduct p H (fun m ↦ cohomFpMap p φ 1 (α m))` for every `φ : H →ₜ* G`. -/
theorem zero_mem_masseyProduct_comap (φ : H →ₜ* G) {n : ℕ} {α : Fin n → cohomFp p G 1}
    (h0 : 0 ∈ masseyProduct p G α) :
    0 ∈ masseyProduct p H (fun m ↦ cohomFpMap p φ 1 (α m)) := by
  simpa only [map_zero] using cohomFpMap_mem_masseyProduct φ h0

/-- Restriction to a locally compact subgroup `S ≤ G` sends elements of `masseyProduct p G α` into
`masseyProduct p S (fun m ↦ trivialFpResMap p G S 1 (α m))`. -/
theorem trivialFpResMap_mem_masseyProduct (S : Subgroup G) [LocallyCompactSpace S] {n : ℕ}
    {α : Fin n → cohomFp p G 1} {ω : cohomFp p G 2} (hω : ω ∈ masseyProduct p G α) :
    trivialFpResMap p G S 2 ω ∈
      masseyProduct p S (fun m ↦ trivialFpResMap p G S 1 (α m)) := by
  simpa only [cohomFpMap_subgroupSubtype] using
    cohomFpMap_mem_masseyProduct (ContinuousMonoidHom.subgroupSubtype S) hω

/-- Restriction to a locally compact subgroup `S ≤ G` preserves Massey-product vanishing. -/
theorem zero_mem_masseyProduct_subgroup (S : Subgroup G) [LocallyCompactSpace S] {n : ℕ}
    {α : Fin n → cohomFp p G 1} (h0 : 0 ∈ masseyProduct p G α) :
    0 ∈ masseyProduct p S (fun m ↦ trivialFpResMap p G S 1 (α m)) := by
  simpa only [map_zero] using trivialFpResMap_mem_masseyProduct S h0

/-- Transport along a topological group isomorphism preserves Massey-product definability. -/
theorem masseyProduct_nonempty_congr (e : H ≃ₜ* G) {n : ℕ} (α : Fin n → cohomFp p H 1) :
    (masseyProduct p G (fun m ↦ cohomFpLinearEquiv p e 1 (α m))).Nonempty ↔
      (masseyProduct p H α).Nonempty := by
  constructor
  · rintro ⟨ω, hω⟩
    have hinv := cohomFpMap_mem_masseyProduct (ContinuousMonoidHom.toContinuousMonoidHom e) hω
    have hfun : (fun m ↦ cohomFpMap p (ContinuousMonoidHom.toContinuousMonoidHom e) 1
        (cohomFpLinearEquiv p e 1 (α m))) = α := by
      funext m
      rw [← cohomFpLinearEquiv_symm_apply, LinearEquiv.symm_apply_apply]
    rw [hfun] at hinv
    exact ⟨_, hinv⟩
  · rintro ⟨ω, hω⟩
    refine ⟨cohomFpLinearEquiv p e 2 ω, ?_⟩
    simp only [cohomFpLinearEquiv_apply]
    exact cohomFpMap_mem_masseyProduct (ContinuousMonoidHom.toContinuousMonoidHom e.symm) hω

/-- Transport along a topological group isomorphism preserves Massey-product vanishing. -/
theorem zero_mem_masseyProduct_congr (e : H ≃ₜ* G) {n : ℕ} (α : Fin n → cohomFp p H 1) :
    0 ∈ masseyProduct p G (fun m ↦ cohomFpLinearEquiv p e 1 (α m)) ↔
      0 ∈ masseyProduct p H α := by
  constructor
  · intro h0
    have hinv := zero_mem_masseyProduct_comap (ContinuousMonoidHom.toContinuousMonoidHom e) h0
    have hfun : (fun m ↦ cohomFpMap p (ContinuousMonoidHom.toContinuousMonoidHom e) 1
        (cohomFpLinearEquiv p e 1 (α m))) = α := by
      funext m
      rw [← cohomFpLinearEquiv_symm_apply, LinearEquiv.symm_apply_apply]
    rwa [hfun] at hinv
  · intro h0
    simp only [cohomFpLinearEquiv_apply]
    exact zero_mem_masseyProduct_comap (ContinuousMonoidHom.toContinuousMonoidHom e.symm) h0

end Functoriality

end MasseyProduct

end ProfiniteMassey

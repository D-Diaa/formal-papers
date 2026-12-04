module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RepresentationTheory.Intertwining

import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.Data.ZMod.Two

/-!
# Weil Group Averaging and Quantitative Local Rigidity of Finite-Group Representations

Given a finite group `F` and homomorphisms `ρ₀ π : F →* Aˣ` into the units of a unital `K`-algebra
`A`, averaging `(ρ₀ f : A) * (((π f)⁻¹ : Aˣ) : A)` against `Ring.inverse (#F : K)` produces an
unconditional intertwiner `MonoidHom.unitsAveragingIntertwiner K ρ₀ π` satisfying
`(ρ₀ g : A) * S = S * (π g : A)` for all `g : F`. When `(#F : K)` is invertible in `K`, the
self-intertwiner equals `1` and `S - 1` admits a perturbation expansion in `ρ₀ f - π f`; for module
representations `ρ₀ π : Representation K F V`, `Representation.averagingIntertwiner ρ₀ π` provides
the bundled `F`-equivariant counterpart.

Over a normed field `K` of characteristic zero and a complete normed `K`-algebra `A`, uniform
`δ`-closeness bounds `‖S - 1‖` by `π.weilRigidityConst K * δ`, where `π.invNormSup` maximizes
`‖(((π f)⁻¹ : Aˣ) : A)‖` over `f : F`. Whenever `π.weilRigidityConst K * δ < 1`, Neumann-series
inversion (`Units.ofNormSubOneLt`, `exists_units_of_norm_sub_one_lt`) lifts `S` to an explicit unit
`MonoidHom.weilConjugatingUnit` conjugating `π` to `ρ₀` within norm distance
`π.weilRigidityConst K * δ < 1` of `1`, with Banach-space (`V ≃L[K] V`) specializations and active
positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `MonoidHom.unitsAveragingIntertwiner`, `MonoidHom.unitsAveragingIntertwiner_self`,
  `MonoidHom.unitsAveragingIntertwiner_self_charZero`, `MonoidHom.mul_unitsAveragingIntertwiner`,
  `MonoidHom.units_conj_of_val_eq_unitsAveragingIntertwiner`,
  `MonoidHom.unitsAveragingIntertwiner_sub_one`,
  `MonoidHom.unitsAveragingIntertwiner_sub_one_charZero`.
- `Representation.averagingIntertwiner`, `Representation.toLinearMap_averagingIntertwiner`,
  `Representation.averagingIntertwiner_apply`, `Representation.averagingIntertwiner_self`,
  `Representation.averagingIntertwiner_self_charZero`,
  `Representation.toLinearMap_averagingIntertwiner_sub_id`.
- `MonoidHom.invNormSup`, `MonoidHom.norm_inv_le_invNormSup`, `MonoidHom.invNormSup_le_iff`,
  `MonoidHom.invNormSup_nonneg`, `MonoidHom.invNormSup_one`, `Units.ofNormSubOneLt`,
  `exists_units_of_norm_sub_one_lt`.
- `MonoidHom.weilRigidityConst`, `MonoidHom.weilRigidityConst_eq_invNormSup`,
  `MonoidHom.norm_unitsAveragingIntertwiner_sub_one_le`, `MonoidHom.weilConjugatingUnit`,
  `MonoidHom.weilConjugatingUnit_conj`, `MonoidHom.norm_weilConjugatingUnit_sub_one_le`,
  `MonoidHom.exists_units_conj_of_norm_sub_le`, `MonoidHom.weilConjugatingCLMEquiv`,
  `MonoidHom.exists_continuousLinearEquiv_conj_of_norm_sub_le`,
  `MonoidHom.exists_nontrivial_weilConjugatingUnit_zmodTwo`,
  `MonoidHom.exists_not_isUnit_unitsAveragingIntertwiner_zmodTwo`.
-/

@[expose] public section

/-! ### Weil Group-Averaging Intertwiner in Unital Algebras -/

namespace MonoidHom

section CommRing

variable (K : Type*) [CommRing K] {F A : Type*} [Group F] [Fintype F] [Ring A] [Algebra K A]

/-- The Weil group-averaging intertwiner `Ring.inverse (#F : K) • ∑ f : F, ρ₀(f) π(f)⁻¹` in a
unital `K`-algebra `A` associated to two group homomorphisms `ρ₀ π : F →* Aˣ`. -/
noncomputable def unitsAveragingIntertwiner (ρ₀ π : F →* Aˣ) : A :=
  Ring.inverse (Fintype.card F : K) • ∑ f : F, (ρ₀ f : A) * (((π f)⁻¹ : Aˣ) : A)

/-- Definitional expansion of `MonoidHom.unitsAveragingIntertwiner`. -/
theorem unitsAveragingIntertwiner_def (ρ₀ π : F →* Aˣ) :
    unitsAveragingIntertwiner K ρ₀ π =
      Ring.inverse (Fintype.card F : K) • ∑ f : F, (ρ₀ f : A) * (((π f)⁻¹ : Aˣ) : A) := rfl

variable {K} in
/-- When `(#F : K)` is not a unit in `K`, `MonoidHom.unitsAveragingIntertwiner` vanishes. -/
theorem unitsAveragingIntertwiner_of_not_isUnit (hF : ¬ IsUnit (Fintype.card F : K))
    (ρ₀ π : F →* Aˣ) : unitsAveragingIntertwiner K ρ₀ π = 0 := by
  rw [unitsAveragingIntertwiner_def, Ring.inverse_non_unit _ hF, zero_smul]

variable {K} in
/-- Normalization of `MonoidHom.unitsAveragingIntertwiner`: when `(#F : K)` is invertible in `K`,
averaging `ρ₀` against itself yields `1`. -/
theorem unitsAveragingIntertwiner_self (hF : IsUnit (Fintype.card F : K)) (ρ₀ : F →* Aˣ) :
    unitsAveragingIntertwiner K ρ₀ ρ₀ = 1 := by
  rw [unitsAveragingIntertwiner_def]
  have hterm : ∀ f : F, (ρ₀ f : A) * (((ρ₀ f)⁻¹ : Aˣ) : A) = 1 := fun f ↦ Units.mul_inv (ρ₀ f)
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    Ring.inverse_mul_cancel _ hF, one_smul]

/-- Exact intertwining identity `(ρ₀ g : A) * S = S * (π g : A)` for
`MonoidHom.unitsAveragingIntertwiner`, holding unconditionally for every `g : F`. -/
theorem mul_unitsAveragingIntertwiner (ρ₀ π : F →* Aˣ) (g : F) :
    (ρ₀ g : A) * unitsAveragingIntertwiner K ρ₀ π =
      unitsAveragingIntertwiner K ρ₀ π * (π g : A) := by
  rw [unitsAveragingIntertwiner_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Finset.mul_sum, Finset.sum_mul]
  congr 1; refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun f ↦ ?_
  simp only [Equiv.coe_mulLeft]
  have hρ : (ρ₀ g : A) * (ρ₀ f : A) = (ρ₀ (g * f) : A) := by rw [← Units.val_mul, ← map_mul]
  have hπ : (((π (g * f))⁻¹ : Aˣ) : A) * (π g : A) = (((π f)⁻¹ : Aˣ) : A) := by
    rw [← Units.val_mul, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [← mul_assoc, hρ, ← hπ, mul_assoc]

variable {K} in
/-- Any unit `u : Aˣ` whose underlying algebra element equals
`MonoidHom.unitsAveragingIntertwiner K ρ₀ π` conjugates `π` to `ρ₀` (`u * π g * u⁻¹ = ρ₀ g`). -/
theorem units_conj_of_val_eq_unitsAveragingIntertwiner {ρ₀ π : F →* Aˣ} {u : Aˣ}
    (hu : (u : A) = unitsAveragingIntertwiner K ρ₀ π) (g : F) : u * π g * u⁻¹ = ρ₀ g := by
  have hmul : ρ₀ g * u = u * π g :=
    Units.ext (by simpa only [Units.val_mul, hu] using mul_unitsAveragingIntertwiner K ρ₀ π g)
  rw [← hmul, mul_assoc, mul_inv_cancel, mul_one]

variable {K} in
/-- Perturbation identity expanding `MonoidHom.unitsAveragingIntertwiner K ρ₀ π - 1` in terms of
`(ρ₀ f : A) - (π f : A)` whenever `(#F : K)` is a unit in `K`. -/
theorem unitsAveragingIntertwiner_sub_one (hF : IsUnit (Fintype.card F : K)) (ρ₀ π : F →* Aˣ) :
    unitsAveragingIntertwiner K ρ₀ π - 1 =
      Ring.inverse (Fintype.card F : K) •
        ∑ f : F, ((ρ₀ f : A) - (π f : A)) * (((π f)⁻¹ : Aˣ) : A) := by
  conv_lhs => rw [← unitsAveragingIntertwiner_self hF π]
  simp only [unitsAveragingIntertwiner_def, ← smul_sub, ← Finset.sum_sub_distrib, sub_mul]

end CommRing

section Field

variable (K : Type*) [Field K] {F A : Type*} [Group F] [Fintype F] [Ring A] [Algebra K A]

/-- Over a field `K`, `MonoidHom.unitsAveragingIntertwiner` scales the group sum by `(#F : K)⁻¹`. -/
theorem unitsAveragingIntertwiner_eq_inv_smul (ρ₀ π : F →* Aˣ) :
    unitsAveragingIntertwiner K ρ₀ π =
      (Fintype.card F : K)⁻¹ • ∑ f : F, (ρ₀ f : A) * (((π f)⁻¹ : Aˣ) : A) := by
  rw [unitsAveragingIntertwiner_def, Ring.inverse_eq_inv']

/-- Over a field `K` of characteristic zero, averaging `ρ₀` against itself yields `1`. -/
@[simp, grind =]
theorem unitsAveragingIntertwiner_self_charZero [CharZero K] (ρ₀ : F →* Aˣ) :
    unitsAveragingIntertwiner K ρ₀ ρ₀ = 1 :=
  unitsAveragingIntertwiner_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero).isUnit ρ₀

/-- Over a field `K` of characteristic zero, `MonoidHom.unitsAveragingIntertwiner K ρ₀ π - 1`
equals `(#F : K)⁻¹ • ∑ f : F, ((ρ₀ f : A) - (π f : A)) * (((π f)⁻¹ : Aˣ) : A)`. -/
theorem unitsAveragingIntertwiner_sub_one_charZero [CharZero K] (ρ₀ π : F →* Aˣ) :
    unitsAveragingIntertwiner K ρ₀ π - 1 =
      (Fintype.card F : K)⁻¹ • ∑ f : F, ((ρ₀ f : A) - (π f : A)) * (((π f)⁻¹ : Aˣ) : A) := by
  rw [unitsAveragingIntertwiner_sub_one (Nat.cast_ne_zero.mpr Fintype.card_ne_zero).isUnit,
    Ring.inverse_eq_inv']

end Field

end MonoidHom

/-! ### Module-Representation Group-Averaging Intertwiner -/

namespace Representation

section AddCommMonoid

variable {K F V : Type*} [CommRing K] [Group F] [Fintype F] [AddCommMonoid V] [Module K V]

/-- The bundled `F`-equivariant Weil group-averaging intertwiner
`Ring.inverse (#F : K) • ∑ f : F, ρ₀ f ∘ₗ π f⁻¹` from `π` to `ρ₀` on a `K`-module `V`. -/
noncomputable def averagingIntertwiner (ρ₀ π : Representation K F V) : π.IntertwiningMap ρ₀ where
  toLinearMap := Ring.inverse (Fintype.card F : K) • ∑ f : F, ρ₀ f ∘ₗ π f⁻¹
  isIntertwining' g := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1; symm
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun f ↦ ?_
    simp only [Equiv.coe_mulLeft]
    have hρ : ρ₀ g (ρ₀ f (π f⁻¹ v)) = ρ₀ (g * f) (π f⁻¹ v) := by
      change (ρ₀ g * ρ₀ f) (π f⁻¹ v) = _; rw [← map_mul]
    have hπ : π (g * f)⁻¹ (π g v) = π f⁻¹ v := by
      change (π (g * f)⁻¹ * π g) v = _; rw [← map_mul, mul_inv_rev, inv_mul_cancel_right]
    rw [hρ, ← hπ]

/-- Definitional expansion of `Representation.averagingIntertwiner`. -/
theorem averagingIntertwiner_def (ρ₀ π : Representation K F V) :
    averagingIntertwiner ρ₀ π =
      { toLinearMap := Ring.inverse (Fintype.card F : K) • ∑ f : F, ρ₀ f ∘ₗ π f⁻¹
        isIntertwining' := (averagingIntertwiner ρ₀ π).isIntertwining' } := rfl

/-- Underlying `K`-linear map of `Representation.averagingIntertwiner ρ₀ π`. -/
@[simp, grind =]
theorem toLinearMap_averagingIntertwiner (ρ₀ π : Representation K F V) :
    (averagingIntertwiner ρ₀ π).toLinearMap =
      Ring.inverse (Fintype.card F : K) • ∑ f : F, ρ₀ f ∘ₗ π f⁻¹ := rfl

/-- Evaluation formula for `Representation.averagingIntertwiner ρ₀ π`. -/
@[simp, grind =]
theorem averagingIntertwiner_apply (ρ₀ π : Representation K F V) (v : V) :
    averagingIntertwiner ρ₀ π v =
      Ring.inverse (Fintype.card F : K) • ∑ f : F, ρ₀ f (π f⁻¹ v) := by
  change (averagingIntertwiner ρ₀ π).toLinearMap v = _; simp [LinearMap.sum_apply]

/-- When `(#F : K)` is not a unit in `K`, `Representation.averagingIntertwiner` vanishes. -/
theorem averagingIntertwiner_of_not_isUnit (hF : ¬ IsUnit (Fintype.card F : K))
    (ρ₀ π : Representation K F V) : averagingIntertwiner ρ₀ π = 0 := by
  ext v; simp [Ring.inverse_non_unit _ hF]

/-- Operator-level intertwining identity `ρ₀ g ∘ₗ S = S ∘ₗ π g` for
`Representation.averagingIntertwiner`. -/
theorem comp_toLinearMap_averagingIntertwiner (ρ₀ π : Representation K F V) (g : F) :
    ρ₀ g ∘ₗ (averagingIntertwiner ρ₀ π).toLinearMap =
      (averagingIntertwiner ρ₀ π).toLinearMap ∘ₗ π g :=
  ((averagingIntertwiner ρ₀ π).isIntertwining' g).symm

/-- Pointwise intertwining identity `ρ₀ g (S v) = S (π g v)` for
`Representation.averagingIntertwiner`. -/
theorem averagingIntertwiner_intertwining (ρ₀ π : Representation K F V) (g : F) (v : V) :
    ρ₀ g (averagingIntertwiner ρ₀ π v) = averagingIntertwiner ρ₀ π (π g v) :=
  (IntertwiningMap.isIntertwining π ρ₀ (averagingIntertwiner ρ₀ π) g v).symm

/-- Normalization of `Representation.averagingIntertwiner`: when `(#F : K)` is invertible in `K`,
averaging `ρ₀` against itself yields `IntertwiningMap.id ρ₀`. -/
theorem averagingIntertwiner_self (hF : IsUnit (Fintype.card F : K))
    (ρ₀ : Representation K F V) : averagingIntertwiner ρ₀ ρ₀ = IntertwiningMap.id ρ₀ := by
  ext v
  have hterm : ∀ f : F, ρ₀ f (ρ₀ f⁻¹ v) = v := fun f ↦ by
    change (ρ₀ f * ρ₀ f⁻¹) v = v; rw [← map_mul, mul_inv_cancel, map_one]; rfl
  simp [hterm, ← Nat.cast_smul_eq_nsmul K, smul_smul, Ring.inverse_mul_cancel _ hF]

end AddCommMonoid

section AddCommGroup

variable {K F V : Type*} [CommRing K] [Group F] [Fintype F] [AddCommGroup V] [Module K V]

/-- Perturbation identity for `Representation.averagingIntertwiner` on `V` when `(#F : K)` is
invertible in `K`. -/
theorem toLinearMap_averagingIntertwiner_sub_id (hF : IsUnit (Fintype.card F : K))
    (ρ₀ π : Representation K F V) :
    (averagingIntertwiner ρ₀ π).toLinearMap - LinearMap.id =
      Ring.inverse (Fintype.card F : K) • ∑ f : F, (ρ₀ f - π f) ∘ₗ π f⁻¹ := by
  have hid : (LinearMap.id : V →ₗ[K] V) = (averagingIntertwiner π π).toLinearMap := by
    rw [averagingIntertwiner_self hF π, IntertwiningMap.toLinearMap_id]
  conv_lhs => rw [hid]
  simp only [toLinearMap_averagingIntertwiner, ← smul_sub, ← Finset.sum_sub_distrib,
    LinearMap.sub_comp]

end AddCommGroup

section Field

variable {K F V : Type*} [Field K] [Group F] [Fintype F] [AddCommMonoid V] [Module K V]

/-- Over a field `K`, `Representation.averagingIntertwiner` acts by
`(#F : K)⁻¹ • ∑ f : F, ρ₀ f (π f⁻¹ v)`. -/
theorem averagingIntertwiner_apply_eq_inv_smul (ρ₀ π : Representation K F V) (v : V) :
    averagingIntertwiner ρ₀ π v = (Fintype.card F : K)⁻¹ • ∑ f : F, ρ₀ f (π f⁻¹ v) := by
  rw [averagingIntertwiner_apply, Ring.inverse_eq_inv']

/-- Over a field `K` of characteristic zero, `Representation.averagingIntertwiner ρ₀ ρ₀` equals
`IntertwiningMap.id ρ₀`. -/
@[simp, grind =]
theorem averagingIntertwiner_self_charZero [CharZero K] (ρ₀ : Representation K F V) :
    averagingIntertwiner ρ₀ ρ₀ = IntertwiningMap.id ρ₀ :=
  averagingIntertwiner_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero).isUnit ρ₀

end Field

section FieldGroup

variable {K F V : Type*} [Field K] [CharZero K] [Group F] [Fintype F] [AddCommGroup V] [Module K V]

/-- Over a field `K` of characteristic zero, `(averagingIntertwiner ρ₀ π).toLinearMap - id`
expands as `(#F : K)⁻¹ • ∑ f : F, (ρ₀ f - π f) ∘ₗ π f⁻¹`. -/
theorem toLinearMap_averagingIntertwiner_sub_id_charZero (ρ₀ π : Representation K F V) :
    (averagingIntertwiner ρ₀ π).toLinearMap - LinearMap.id =
      (Fintype.card F : K)⁻¹ • ∑ f : F, (ρ₀ f - π f) ∘ₗ π f⁻¹ := by
  rw [toLinearMap_averagingIntertwiner_sub_id (Nat.cast_ne_zero.mpr Fintype.card_ne_zero).isUnit,
    Ring.inverse_eq_inv']

end FieldGroup

end Representation

/-! ### Inverse-Norm Supremum and Neumann-Series Unit Lifting -/

namespace MonoidHom

section SeminormedRing

variable {F A : Type*} [Group F] [Fintype F] [SeminormedRing A]

/-- The inverse-norm supremum `max_{f ∈ F} ‖π(f)⁻¹‖` of a finite-group representation
`π : F →* Aˣ` into the units of a seminormed ring `A`, defined totalization-safely over the
nonempty finite set `Finset.univ : Finset F`. -/
noncomputable def invNormSup (π : F →* Aˣ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun f : F ↦ ‖(((π f)⁻¹ : Aˣ) : A)‖

/-- Definitional expansion of `MonoidHom.invNormSup`. -/
theorem invNormSup_def (π : F →* Aˣ) :
    π.invNormSup = Finset.univ.sup' Finset.univ_nonempty fun f : F ↦ ‖(((π f)⁻¹ : Aˣ) : A)‖ := rfl

/-- Every inverse value `‖π(f)⁻¹‖` is bounded above by `π.invNormSup`. -/
theorem norm_inv_le_invNormSup (π : F →* Aˣ) (f : F) :
    ‖(((π f)⁻¹ : Aˣ) : A)‖ ≤ π.invNormSup :=
  Finset.le_sup' (fun g : F ↦ ‖(((π g)⁻¹ : Aˣ) : A)‖) (Finset.mem_univ f)

/-- Every representation value `‖π(f)‖` is bounded above by `π.invNormSup`. -/
theorem norm_apply_le_invNormSup (π : F →* Aˣ) (f : F) : ‖((π f : Aˣ) : A)‖ ≤ π.invNormSup := by
  have h := norm_inv_le_invNormSup π f⁻¹; rwa [map_inv, inv_inv] at h

/-- Upper bounds on `π.invNormSup` correspond to uniform upper bounds on `‖π(f)⁻¹‖`. -/
theorem invNormSup_le_iff (π : F →* Aˣ) {c : ℝ} :
    π.invNormSup ≤ c ↔ ∀ f : F, ‖(((π f)⁻¹ : Aˣ) : A)‖ ≤ c := by
  rw [invNormSup_def, Finset.sup'_le_iff]; simp

/-- The supremum `π.invNormSup` is attained at some element `f : F`. -/
theorem exists_norm_inv_eq_invNormSup (π : F →* Aˣ) :
    ∃ f : F, ‖(((π f)⁻¹ : Aˣ) : A)‖ = π.invNormSup := by
  obtain ⟨f, _, hf⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun g : F ↦ ‖(((π g)⁻¹ : Aˣ) : A)‖
  exact ⟨f, hf.symm⟩

/-- The inverse-norm supremum `π.invNormSup` is nonnegative. -/
theorem invNormSup_nonneg (π : F →* Aˣ) : 0 ≤ π.invNormSup :=
  (norm_nonneg (((π 1)⁻¹ : Aˣ) : A)).trans (norm_inv_le_invNormSup π 1)

/-- If every inverse norm `‖π(f)⁻¹‖` equals `c`, then `π.invNormSup = c`. -/
theorem invNormSup_eq_of_forall_norm_inv_eq {π : F →* Aˣ} {c : ℝ}
    (hc : ∀ f : F, ‖(((π f)⁻¹ : Aˣ) : A)‖ = c) : π.invNormSup = c := by
  obtain ⟨f, hf⟩ := exists_norm_inv_eq_invNormSup π; rw [← hf, hc f]

/-- The inverse-norm supremum of the trivial homomorphism `1 : F →* Aˣ` is `‖(1 : A)‖`. -/
@[simp, grind =]
theorem invNormSup_one : (1 : F →* Aˣ).invNormSup = ‖(1 : A)‖ :=
  invNormSup_eq_of_forall_norm_inv_eq fun _ ↦ by simp

end SeminormedRing

end MonoidHom

section NeumannSeries

/-- Neumann-series unit in a complete normed ring `A` lifting any element `s : A` satisfying
`‖s - 1‖ < 1`, constructed via `Units.oneSub (1 - s)`. -/
noncomputable def Units.ofNormSubOneLt {A : Type*} [NormedRing A] [CompleteSpace A] (s : A)
    (hs : ‖s - 1‖ < 1) : Aˣ :=
  (Units.oneSub (1 - s) (by rwa [norm_sub_rev])).copy s (by simp) _ rfl

/-- Definitional expansion of `Units.ofNormSubOneLt`. -/
theorem Units.ofNormSubOneLt_def {A : Type*} [NormedRing A] [CompleteSpace A] (s : A)
    (hs : ‖s - 1‖ < 1) :
    Units.ofNormSubOneLt s hs =
      (Units.oneSub (1 - s) (by rwa [norm_sub_rev])).copy s (by simp) _ rfl := rfl

/-- Coercion of `Units.ofNormSubOneLt s hs` to `A` is `s`. -/
@[simp, grind =]
theorem Units.val_ofNormSubOneLt {A : Type*} [NormedRing A] [CompleteSpace A] (s : A)
    (hs : ‖s - 1‖ < 1) : ((Units.ofNormSubOneLt s hs : Aˣ) : A) = s := rfl

/-- Every element `s` of a complete normed ring `A` within norm distance `1` of `1` lifts to a
unit `u : Aˣ` with `(u : A) = s` and `‖(u : A) - 1‖ < 1`. -/
theorem exists_units_of_norm_sub_one_lt {A : Type*} [NormedRing A] [CompleteSpace A] {s : A}
    (hs : ‖s - 1‖ < 1) : ∃ u : Aˣ, (u : A) = s ∧ ‖(u : A) - 1‖ < 1 :=
  ⟨Units.ofNormSubOneLt s hs, rfl, hs⟩

end NeumannSeries

/-! ### Quantitative Weil Local Rigidity -/

namespace MonoidHom

section Const

variable {F A : Type*} [Group F] [Fintype F] [SeminormedRing A]

/-- Quantitative Weil local-rigidity constant
`C(F, K, π) = ‖(#F : K)⁻¹‖ * (#F : ℝ) * π.invNormSup` governing perturbations of `π : F →* Aˣ`
over a normed field `K`. -/
noncomputable def weilRigidityConst (K : Type*) [NormedField K] (π : F →* Aˣ) : ℝ :=
  ‖((Fintype.card F : K))⁻¹‖ * (Fintype.card F : ℝ) * π.invNormSup

/-- Definitional expansion of `MonoidHom.weilRigidityConst`. -/
theorem weilRigidityConst_def (K : Type*) [NormedField K] (π : F →* Aˣ) :
    π.weilRigidityConst K = ‖((Fintype.card F : K))⁻¹‖ * (Fintype.card F : ℝ) * π.invNormSup :=
  rfl

/-- The quantitative constant `π.weilRigidityConst K` is nonnegative. -/
theorem weilRigidityConst_nonneg (K : Type*) [NormedField K] (π : F →* Aˣ) :
    0 ≤ π.weilRigidityConst K := by
  rw [weilRigidityConst_def]; have := π.invNormSup_nonneg; positivity

/-- Over an `RCLike` scalar field (`ℝ` or `ℂ`), `‖(#F : K)⁻¹‖ * (#F : ℝ) = 1`, so
`π.weilRigidityConst K` simplifies to `π.invNormSup`. -/
@[simp, grind =]
theorem weilRigidityConst_eq_invNormSup (K : Type*) [RCLike K] (π : F →* Aˣ) :
    π.weilRigidityConst K = π.invNormSup := by
  have hcard : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [weilRigidityConst_def, norm_inv, RCLike.norm_natCast, inv_mul_cancel₀ hcard, one_mul]

/-- Quantitative perturbation bound for `MonoidHom.unitsAveragingIntertwiner`: if
`‖(ρ₀ f : A) - (π f : A)‖ ≤ δ` for all `f : F`, then
`‖unitsAveragingIntertwiner K ρ₀ π - 1‖ ≤ π.weilRigidityConst K * δ`. -/
theorem norm_unitsAveragingIntertwiner_sub_one_le (K : Type*) [NormedField K] [CharZero K]
    [NormedAlgebra K A] {ρ₀ π : F →* Aˣ} {δ : ℝ} (hδ : ∀ f : F, ‖(ρ₀ f : A) - (π f : A)‖ ≤ δ) :
    ‖unitsAveragingIntertwiner K ρ₀ π - 1‖ ≤ π.weilRigidityConst K * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg ((ρ₀ 1 : A) - (π 1 : A))).trans (hδ 1)
  rw [unitsAveragingIntertwiner_sub_one_charZero K ρ₀ π, norm_smul]
  have hsum : ‖∑ f : F, ((ρ₀ f : A) - (π f : A)) * (((π f)⁻¹ : Aˣ) : A)‖ ≤
      (Fintype.card F : ℝ) * (δ * π.invNormSup) :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun f _ ↦
      (norm_mul_le _ _).trans (mul_le_mul (hδ f) (π.norm_inv_le_invNormSup f)
        (norm_nonneg _) hδ0)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  calc
    ‖(Fintype.card F : K)⁻¹‖ * ‖∑ f : F, ((ρ₀ f : A) - (π f : A)) * (((π f)⁻¹ : Aˣ) : A)‖
        ≤ ‖(Fintype.card F : K)⁻¹‖ * ((Fintype.card F : ℝ) * (δ * π.invNormSup)) := by gcongr
    _ = π.weilRigidityConst K * δ := by rw [weilRigidityConst_def]; ring

/-- Over an `RCLike` field `K`, uniform `δ`-closeness of `ρ₀` and `π` implies
`‖unitsAveragingIntertwiner K ρ₀ π - 1‖ ≤ π.invNormSup * δ`. -/
theorem norm_unitsAveragingIntertwiner_sub_one_le_of_rclike (K : Type*) [RCLike K]
    [NormedAlgebra K A] {ρ₀ π : F →* Aˣ} {δ : ℝ} (hδ : ∀ f : F, ‖(ρ₀ f : A) - (π f : A)‖ ≤ δ) :
    ‖unitsAveragingIntertwiner K ρ₀ π - 1‖ ≤ π.invNormSup * δ := by
  simpa only [weilRigidityConst_eq_invNormSup] using norm_unitsAveragingIntertwiner_sub_one_le K hδ

end Const

section LocalRigidity

variable {K F A : Type*} [NormedField K] [CharZero K] [Group F] [Fintype F]
  [NormedRing A] [NormedAlgebra K A] [CompleteSpace A]

/-- Explicit unit in `Aˣ` lifting `MonoidHom.unitsAveragingIntertwiner K ρ₀ π` when `ρ₀` and `π`
are pointwise within `δ` and `π.weilRigidityConst K * δ < 1`. -/
noncomputable def weilConjugatingUnit {ρ₀ π : F →* Aˣ} {δ : ℝ}
    (hδ : ∀ f : F, ‖(ρ₀ f : A) - (π f : A)‖ ≤ δ) (hbound : π.weilRigidityConst K * δ < 1) : Aˣ :=
  Units.ofNormSubOneLt (unitsAveragingIntertwiner K ρ₀ π)
    ((norm_unitsAveragingIntertwiner_sub_one_le K hδ).trans_lt hbound)

/-- Definitional expansion of `MonoidHom.weilConjugatingUnit`. -/
theorem weilConjugatingUnit_def {ρ₀ π : F →* Aˣ} {δ : ℝ}
    (hδ : ∀ f : F, ‖(ρ₀ f : A) - (π f : A)‖ ≤ δ) (hbound : π.weilRigidityConst K * δ < 1) :
    weilConjugatingUnit hδ hbound = Units.ofNormSubOneLt (unitsAveragingIntertwiner K ρ₀ π)
      ((norm_unitsAveragingIntertwiner_sub_one_le K hδ).trans_lt hbound) := rfl

/-- Underlying algebra element of `MonoidHom.weilConjugatingUnit` is the averaging intertwiner. -/
@[simp, grind =]
theorem val_weilConjugatingUnit {ρ₀ π : F →* Aˣ} {δ : ℝ}
    (hδ : ∀ f : F, ‖(ρ₀ f : A) - (π f : A)‖ ≤ δ) (hbound : π.weilRigidityConst K * δ < 1) :
    ((weilConjugatingUnit hδ hbound : Aˣ) : A) = unitsAveragingIntertwiner K ρ₀ π := rfl

/-- `MonoidHom.weilConjugatingUnit` conjugates `π` to `ρ₀` in `Aˣ`. -/
theorem weilConjugatingUnit_conj {ρ₀ π : F →* Aˣ} {δ : ℝ}
    (hδ : ∀ f : F, ‖(ρ₀ f : A) - (π f : A)‖ ≤ δ) (hbound : π.weilRigidityConst K * δ < 1)
    (g : F) : weilConjugatingUnit hδ hbound * π g * (weilConjugatingUnit hδ hbound)⁻¹ = ρ₀ g :=
  units_conj_of_val_eq_unitsAveragingIntertwiner rfl g

/-- Quantitative norm bound `‖(u : A) - 1‖ ≤ π.weilRigidityConst K * δ` for
`MonoidHom.weilConjugatingUnit`. -/
theorem norm_weilConjugatingUnit_sub_one_le {ρ₀ π : F →* Aˣ} {δ : ℝ}
    (hδ : ∀ f : F, ‖(ρ₀ f : A) - (π f : A)‖ ≤ δ) (hbound : π.weilRigidityConst K * δ < 1) :
    ‖((weilConjugatingUnit hδ hbound : Aˣ) : A) - 1‖ ≤ π.weilRigidityConst K * δ :=
  norm_unitsAveragingIntertwiner_sub_one_le K hδ

/-- `MonoidHom.weilConjugatingUnit` lies within strict norm distance `1` of `1`. -/
theorem norm_weilConjugatingUnit_sub_one_lt_one {ρ₀ π : F →* Aˣ} {δ : ℝ}
    (hδ : ∀ f : F, ‖(ρ₀ f : A) - (π f : A)‖ ≤ δ) (hbound : π.weilRigidityConst K * δ < 1) :
    ‖((weilConjugatingUnit hδ hbound : Aˣ) : A) - 1‖ < 1 :=
  (norm_weilConjugatingUnit_sub_one_le hδ hbound).trans_lt hbound

/-- Quantitative Weil local rigidity in complete normed `K`-algebras: if
`‖(ρ₀ f : A) - (π f : A)‖ ≤ δ` for all `f : F` and `π.weilRigidityConst K * δ < 1`, then
`MonoidHom.unitsAveragingIntertwiner K ρ₀ π` lifts to a unit `u : Aˣ` conjugating `π` to `ρ₀`
with `‖(u : A) - 1‖ ≤ π.weilRigidityConst K * δ < 1`. -/
theorem exists_units_conj_of_norm_sub_le {ρ₀ π : F →* Aˣ} {δ : ℝ}
    (hδ : ∀ f : F, ‖(ρ₀ f : A) - (π f : A)‖ ≤ δ) (hbound : π.weilRigidityConst K * δ < 1) :
    ∃ u : Aˣ, (u : A) = unitsAveragingIntertwiner K ρ₀ π ∧ (∀ g : F, u * π g * u⁻¹ = ρ₀ g) ∧
      ‖(u : A) - 1‖ ≤ π.weilRigidityConst K * δ ∧ ‖(u : A) - 1‖ < 1 :=
  ⟨weilConjugatingUnit hδ hbound, rfl, weilConjugatingUnit_conj hδ hbound,
    norm_weilConjugatingUnit_sub_one_le hδ hbound,
    norm_weilConjugatingUnit_sub_one_lt_one hδ hbound⟩

end LocalRigidity

section LocalRigidityRCLike

variable {F A : Type*} [Group F] [Fintype F] [NormedRing A] [CompleteSpace A]

/-- Quantitative Weil local rigidity over `RCLike` fields (`ℝ` or `ℂ`): if
`‖(ρ₀ f : A) - (π f : A)‖ ≤ δ` for all `f : F` and `π.invNormSup * δ < 1`, then
`MonoidHom.unitsAveragingIntertwiner K ρ₀ π` lifts to a conjugating unit `u : Aˣ` with
`‖(u : A) - 1‖ ≤ π.invNormSup * δ < 1`. -/
theorem exists_units_conj_of_norm_sub_le_of_rclike (K : Type*) [RCLike K] [NormedAlgebra K A]
    {ρ₀ π : F →* Aˣ} {δ : ℝ} (hδ : ∀ f : F, ‖(ρ₀ f : A) - (π f : A)‖ ≤ δ)
    (hbound : π.invNormSup * δ < 1) :
    ∃ u : Aˣ, (u : A) = unitsAveragingIntertwiner K ρ₀ π ∧
      (∀ g : F, u * π g * u⁻¹ = ρ₀ g) ∧ ‖(u : A) - 1‖ ≤ π.invNormSup * δ ∧ ‖(u : A) - 1‖ < 1 := by
  have hbound' : π.weilRigidityConst K * δ < 1 := by rwa [weilRigidityConst_eq_invNormSup]
  simpa only [weilRigidityConst_eq_invNormSup] using exists_units_conj_of_norm_sub_le hδ hbound'

end LocalRigidityRCLike

/-! ### Specialization to Continuous Linear Endomorphisms of Banach Spaces -/

section BanachSpace

variable {K F V : Type*} [NontriviallyNormedField K] [CharZero K] [Group F] [Fintype F]
  [NormedAddCommGroup V] [NormedSpace K V] [CompleteSpace V]

/-- Continuous linear automorphism `V ≃L[K] V` induced by `MonoidHom.weilConjugatingUnit` for
Banach-space representations `ρ₀ π : F →* (V →L[K] V)ˣ`. -/
noncomputable def weilConjugatingCLMEquiv {ρ₀ π : F →* (V →L[K] V)ˣ} {δ : ℝ}
    (hδ : ∀ f : F, ‖(ρ₀ f : V →L[K] V) - (π f : V →L[K] V)‖ ≤ δ)
    (hbound : π.weilRigidityConst K * δ < 1) : V ≃L[K] V :=
  ContinuousLinearEquiv.unitsEquiv K V (weilConjugatingUnit hδ hbound)

/-- Definitional expansion of `MonoidHom.weilConjugatingCLMEquiv`. -/
theorem weilConjugatingCLMEquiv_def {ρ₀ π : F →* (V →L[K] V)ˣ} {δ : ℝ}
    (hδ : ∀ f : F, ‖(ρ₀ f : V →L[K] V) - (π f : V →L[K] V)‖ ≤ δ)
    (hbound : π.weilRigidityConst K * δ < 1) :
    weilConjugatingCLMEquiv hδ hbound =
      ContinuousLinearEquiv.unitsEquiv K V (weilConjugatingUnit hδ hbound) := rfl

/-- Underlying continuous linear map of `MonoidHom.weilConjugatingCLMEquiv`. -/
@[simp, grind =]
theorem coe_weilConjugatingCLMEquiv {ρ₀ π : F →* (V →L[K] V)ˣ} {δ : ℝ}
    (hδ : ∀ f : F, ‖(ρ₀ f : V →L[K] V) - (π f : V →L[K] V)‖ ≤ δ)
    (hbound : π.weilRigidityConst K * δ < 1) :
    (weilConjugatingCLMEquiv hδ hbound : V →L[K] V) = unitsAveragingIntertwiner K ρ₀ π := by
  ext v; rfl

/-- Pointwise conjugation identity `e ((π g) (e.symm v)) = (ρ₀ g) v` on `V` for
`MonoidHom.weilConjugatingCLMEquiv`. -/
theorem weilConjugatingCLMEquiv_conj_apply {ρ₀ π : F →* (V →L[K] V)ˣ} {δ : ℝ}
    (hδ : ∀ f : F, ‖(ρ₀ f : V →L[K] V) - (π f : V →L[K] V)‖ ≤ δ)
    (hbound : π.weilRigidityConst K * δ < 1) (g : F) (v : V) :
    weilConjugatingCLMEquiv hδ hbound
        ((π g : V →L[K] V) ((weilConjugatingCLMEquiv hδ hbound).symm v)) =
      (ρ₀ g : V →L[K] V) v := by
  let u : (V →L[K] V)ˣ := weilConjugatingUnit hδ hbound
  have hsymm : (weilConjugatingCLMEquiv hδ hbound).symm =
      ContinuousLinearEquiv.unitsEquiv K V u⁻¹ :=
    ((ContinuousLinearEquiv.unitsEquiv K V).map_inv u).symm
  rw [hsymm, weilConjugatingCLMEquiv_def, ContinuousLinearEquiv.unitsEquiv_apply,
    ContinuousLinearEquiv.unitsEquiv_apply]
  exact congrArg (fun w : (V →L[K] V)ˣ ↦ (w : V →L[K] V) v) (weilConjugatingUnit_conj hδ hbound g)

/-- Operator-norm bound `‖(e : V →L[K] V) - id‖ ≤ π.weilRigidityConst K * δ` for
`MonoidHom.weilConjugatingCLMEquiv`. -/
theorem norm_weilConjugatingCLMEquiv_sub_id_le {ρ₀ π : F →* (V →L[K] V)ˣ} {δ : ℝ}
    (hδ : ∀ f : F, ‖(ρ₀ f : V →L[K] V) - (π f : V →L[K] V)‖ ≤ δ)
    (hbound : π.weilRigidityConst K * δ < 1) :
    ‖(weilConjugatingCLMEquiv hδ hbound : V →L[K] V) - ContinuousLinearMap.id K V‖ ≤
      π.weilRigidityConst K * δ := by
  rw [coe_weilConjugatingCLMEquiv]; exact norm_unitsAveragingIntertwiner_sub_one_le K hδ

/-- Quantitative Weil local rigidity for Banach-space representations `ρ₀ π : F →* (V →L[K] V)ˣ`:
small operator-norm perturbations lift `unitsAveragingIntertwiner K ρ₀ π` to a continuous linear
automorphism `e : V ≃L[K] V` conjugating `π` to `ρ₀`. -/
theorem exists_continuousLinearEquiv_conj_of_norm_sub_le {ρ₀ π : F →* (V →L[K] V)ˣ} {δ : ℝ}
    (hδ : ∀ f : F, ‖(ρ₀ f : V →L[K] V) - (π f : V →L[K] V)‖ ≤ δ)
    (hbound : π.weilRigidityConst K * δ < 1) :
    ∃ e : V ≃L[K] V, (e : V →L[K] V) = unitsAveragingIntertwiner K ρ₀ π ∧
      (∀ g : F, ∀ v : V, e ((π g : V →L[K] V) (e.symm v)) = (ρ₀ g : V →L[K] V) v) ∧
      ‖(e : V →L[K] V) - ContinuousLinearMap.id K V‖ ≤ π.weilRigidityConst K * δ ∧
      ‖(e : V →L[K] V) - ContinuousLinearMap.id K V‖ < 1 :=
  ⟨weilConjugatingCLMEquiv hδ hbound, coe_weilConjugatingCLMEquiv hδ hbound,
    weilConjugatingCLMEquiv_conj_apply hδ hbound, norm_weilConjugatingCLMEquiv_sub_id_le hδ hbound,
    (norm_weilConjugatingCLMEquiv_sub_id_le hδ hbound).trans_lt hbound⟩

end BanachSpace

/-! ### Nontrivial Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def shearInvCLM (t : ℝ) : E2 →L[ℝ] E2 :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearMap ∘ₗ
    { toFun := fun x i ↦ if i = 0 then x 0 + t * x 1 else -x 1
      map_add' := fun x y ↦ by ext i; fin_cases i <;> (simp; ring)
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp } ∘ₗ
    (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap).toContinuousLinearMap

private lemma shearInvCLM_apply (t : ℝ) (x : E2) (i : Fin 2) :
    shearInvCLM t x i = if i = 0 then x 0 + t * x 1 else -x 1 := by simp [shearInvCLM]

private lemma shearInvCLM_sq (t : ℝ) : shearInvCLM t * shearInvCLM t = 1 := by
  ext x i; simp only [mul_apply_eq_comp, one_apply_eq_self, shearInvCLM_apply]; fin_cases i <;> simp

private noncomputable def shearInvUnit (t : ℝ) : (E2 →L[ℝ] E2)ˣ :=
  ⟨shearInvCLM t, shearInvCLM t, shearInvCLM_sq t, shearInvCLM_sq t⟩

private lemma shearInvUnit_sq (t : ℝ) : shearInvUnit t ^ 2 = 1 := by
  rw [sq]; exact Units.ext (shearInvCLM_sq t)

private noncomputable def shearZModTwoRep (t : ℝ) : Multiplicative (ZMod 2) →* (E2 →L[ℝ] E2)ˣ :=
  (TauCeti.zmodMonoidHomEquiv 2 (E2 →L[ℝ] E2)ˣ).symm ⟨shearInvUnit t, shearInvUnit_sq t⟩

private lemma shearZModTwoRep_ofAdd_one (t : ℝ) :
    shearZModTwoRep t (.ofAdd 1) = shearInvUnit t :=
  TauCeti.zmodMonoidHomEquiv_symm_apply_ofAdd_one ⟨shearInvUnit t, shearInvUnit_sq t⟩

private lemma norm_shearInvCLM_zero : ‖shearInvCLM 0‖ = 1 := by
  have hiso : ∀ x : E2, ‖shearInvCLM 0 x‖ = ‖x‖ := fun x ↦ by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; simp [shearInvCLM_apply, Fin.sum_univ_two]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [hiso x]) ?_
  let e0 : E2 := EuclideanSpace.single 0 1
  simpa [hiso e0, e0] using ContinuousLinearMap.le_opNorm (shearInvCLM 0) e0

private lemma invNormSup_shearZModTwoRep_zero : (shearZModTwoRep 0).invNormSup = 1 := by
  refine invNormSup_eq_of_forall_norm_inv_eq fun f ↦ ?_
  rcases f.eq_one_or_eq_ofAdd_one with rfl | rfl
  · rw [map_one, inv_one, Units.val_one]; exact norm_one
  · rw [shearZModTwoRep_ofAdd_one]; exact norm_shearInvCLM_zero

private lemma norm_shearInvCLM_sub_zero {t : ℝ} (ht : 0 ≤ t) :
    ‖shearInvCLM t - shearInvCLM 0‖ ≤ t := by
  refine ContinuousLinearMap.opNorm_le_bound _ ht fun x ↦ ?_
  have hx1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x (1 : Fin 2)
  have hnorm : ‖(shearInvCLM t - shearInvCLM 0) x‖ = t * |x 1| := by
    rw [PiLp.norm_eq_of_L2]
    simp [shearInvCLM_apply, Fin.sum_univ_two, mul_pow, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq ht, Real.sqrt_sq_eq_abs]
  rw [hnorm]; exact mul_le_mul_of_nonneg_left hx1 ht

/-- Positive active witness on `EuclideanSpace ℝ (Fin 2)`: two distinct `Multiplicative (ZMod 2)`
representations `ρ₀ ≠ π` (an oblique shear involution vs. an orthogonal reflection) satisfy
`0 < ‖ρ₀(σ) - π(σ)‖ ≤ 1 / 2` and `π.weilRigidityConst ℝ * (1 / 2) < 1`, so
`MonoidHom.weilConjugatingUnit` actively conjugates `π` to `ρ₀`. -/
theorem exists_nontrivial_weilConjugatingUnit_zmodTwo :
    ∃ ρ₀ π : Multiplicative (ZMod 2) →*
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ,
      ρ₀ ≠ π ∧
      0 < ‖(ρ₀ (.ofAdd 1) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        (π (.ofAdd 1) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ∧
      ∃ (hδ : ∀ f : Multiplicative (ZMod 2),
          ‖(ρ₀ f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
            (π f : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2)
        (hbound : π.weilRigidityConst ℝ * (1 / 2) < 1),
        (∀ g : Multiplicative (ZMod 2),
          weilConjugatingUnit hδ hbound * π g * (weilConjugatingUnit hδ hbound)⁻¹ = ρ₀ g) ∧
        ‖((weilConjugatingUnit hδ hbound : _) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) - 1‖ ≤ 1 / 2 := by
  let ρ₀ : Multiplicative (ZMod 2) →* (E2 →L[ℝ] E2)ˣ := shearZModTwoRep (1 / 2)
  let π : Multiplicative (ZMod 2) →* (E2 →L[ℝ] E2)ˣ := shearZModTwoRep 0
  have hpos : 0 < ‖(ρ₀ (.ofAdd 1) : E2 →L[ℝ] E2) - (π (.ofAdd 1) : E2 →L[ℝ] E2)‖ := by
    rw [norm_pos_iff, sub_ne_zero]; intro heq
    rw [shearZModTwoRep_ofAdd_one, shearZModTwoRep_ofAdd_one] at heq
    let e1 : E2 := EuclideanSpace.single 1 1
    have h0 := congrArg (fun L : E2 →L[ℝ] E2 ↦ L e1 0) heq
    simp [shearInvUnit, shearInvCLM_apply, e1] at h0
  have hne : ρ₀ ≠ π := fun h ↦ by simp [h] at hpos
  have hδ : ∀ f : Multiplicative (ZMod 2),
      ‖(ρ₀ f : E2 →L[ℝ] E2) - (π f : E2 →L[ℝ] E2)‖ ≤ 1 / 2 := by
    intro f
    rcases f.eq_one_or_eq_ofAdd_one with rfl | rfl
    · rw [map_one, map_one, sub_self, norm_zero]; norm_num
    · rw [shearZModTwoRep_ofAdd_one, shearZModTwoRep_ofAdd_one]
      exact norm_shearInvCLM_sub_zero (by norm_num)
  have hbound : π.weilRigidityConst ℝ * (1 / 2) < 1 := by
    rw [weilRigidityConst_eq_invNormSup, invNormSup_shearZModTwoRep_zero]; norm_num
  exact ⟨ρ₀, π, hne, hpos, hδ, hbound, weilConjugatingUnit_conj hδ hbound,
    (norm_weilConjugatingUnit_sub_one_le hδ hbound).trans_eq
      (by rw [weilRigidityConst_eq_invNormSup, invNormSup_shearZModTwoRep_zero, one_mul])⟩

/-- Negative boundary witness on `EuclideanSpace ℝ (Fin 2)`: when the smallness hypothesis
`π.weilRigidityConst ℝ * δ < 1` is dropped, the sign and trivial `Multiplicative (ZMod 2)`
representations satisfy `unitsAveragingIntertwiner ℝ ρ₀ π = 0` (hence `¬ IsUnit`) and admit no
conjugating unit at all. -/
theorem exists_not_isUnit_unitsAveragingIntertwiner_zmodTwo :
    ∃ ρ₀ π : Multiplicative (ZMod 2) →*
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ,
      unitsAveragingIntertwiner ℝ ρ₀ π = 0 ∧
      ¬ IsUnit (unitsAveragingIntertwiner ℝ ρ₀ π) ∧
      ¬ ∃ u : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ,
        ∀ g : Multiplicative (ZMod 2), u * π g * u⁻¹ = ρ₀ g := by
  have hneg_mul : (-1 : E2 →L[ℝ] E2) * -1 = 1 := by ext x; simp
  let negUnit : (E2 →L[ℝ] E2)ˣ := ⟨-1, -1, hneg_mul, hneg_mul⟩
  have hneg_sq : negUnit ^ 2 = 1 := by rw [sq]; exact Units.ext hneg_mul
  let ρ₀ : Multiplicative (ZMod 2) →* (E2 →L[ℝ] E2)ˣ :=
    (TauCeti.zmodMonoidHomEquiv 2 (E2 →L[ℝ] E2)ˣ).symm ⟨negUnit, hneg_sq⟩
  let π : Multiplicative (ZMod 2) →* (E2 →L[ℝ] E2)ˣ := 1
  have hρ₀_one : ρ₀ (.ofAdd 1) = negUnit :=
    TauCeti.zmodMonoidHomEquiv_symm_apply_ofAdd_one ⟨negUnit, hneg_sq⟩
  have hzero : unitsAveragingIntertwiner ℝ ρ₀ π = 0 := by
    rw [unitsAveragingIntertwiner_eq_inv_smul, TauCeti.sum_cyclicTwo]
    simp [hρ₀_one, negUnit, π]
  have hnot_unit : ¬ IsUnit (unitsAveragingIntertwiner ℝ ρ₀ π) := by
    rw [hzero]; exact not_isUnit_zero
  have hnot_conj : ¬ ∃ u : (E2 →L[ℝ] E2)ˣ, ∀ g : Multiplicative (ZMod 2), u * π g * u⁻¹ = ρ₀ g := by
    rintro ⟨u, hu⟩
    have h1 := hu (.ofAdd 1)
    simp only [π, one_apply, mul_one, mul_inv_cancel, hρ₀_one] at h1
    let e0 : E2 := EuclideanSpace.single 0 1
    have heval := congrArg (fun w : (E2 →L[ℝ] E2)ˣ ↦ (w : E2 →L[ℝ] E2) e0 0) h1
    simp [negUnit, e0] at heval; linarith
  exact ⟨ρ₀, π, hzero, hnot_unit, hnot_conj⟩

end Witnesses

end MonoidHom

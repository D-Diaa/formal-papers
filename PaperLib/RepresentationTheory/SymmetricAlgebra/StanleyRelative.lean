module

public import PaperLib.RepresentationTheory.FDRep.Determinant
public import PaperLib.RepresentationTheory.SymmetricAlgebra.SemiInvariants
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Hyperplane.Jacobian

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import TauCeti.LinearAlgebra.Determinant.RankOne
import TauCeti.LinearAlgebra.SymmetricAlgebra.UniqueFactorization
import TauCeti.RepresentationTheory.SymmetricAlgebra.Degrees

/-!
# Stanley's Hyperplane-Product Theorem for Relative Invariants of Pseudoreflection Groups

For a faithful finite-dimensional representation `ρ : Representation K G V` of a finite group `G`
over a field `K`, the pointwise stabilizer `ρ.hyperplaneStabilizer H` of a reflecting hyperplane `H`
equals the inertia subgroup of `(ι ℓ_H) ⊆ Sym_K(V*)` for `ker ℓ_H = H`. When `(#G : K) ≠ 0`,
`det ∘ ρ` is injective on `ρ.hyperplaneStabilizer H` of order `e_H > 1`, every `χ : G →* Kˣ`
restricts on it to `(det ∘ ρ)⁻¹ ^ a_H(χ)` for a unique `a_H(χ) < e_H`, and `f_{χ, ℓ} =
∏_H ι(ℓ_H) ^ a_H(χ)` divides `Sym_K(V*)^χ`. In characteristic zero with pseudoreflection generation,
`q ↦ q * f_{χ, ℓ}` gives `Sym_K(V*)^G ≃ₗ[Sym_K(V*)^G] Sym_K(V*)^χ`, yielding rank-one freeness,
the twisted Hilbert–Molien identity, Steinberg's criteria, and the `-I_2` counterexample on `ℚ²`.

## Main declarations

- `Representation.hyperplaneStabilizer`, `Representation.existsUnique_hyperplaneCharExponent`,
  `Representation.hyperplaneCharExponent`: pointwise stabilizer `I_H` and unique exponent
  `a_H(χ) < |I_H|`.
- `Representation.stanleyHyperplaneProduct`,
  `Representation.stanleyHyperplaneProduct_dvd_of_mem_semiInvariants`,
  `Representation.stanleyHyperplaneProduct_mem_semiInvariants`,
  `Representation.stanleySemiInvariantEquiv`: Stanley's product, universal divisibility,
  semi-invariance, and rank-one module isomorphism.
- `Representation.mk_finrank_dual_semiInvariants_mul_prod_one_sub_X_pow`,
  `Representation.steinbergDetSemiInvariantEquiv`,
  `Representation.steinbergJacobianSemiInvariantEquiv`, `Representation.zmodTwoNegPlaneRat`,
  `Representation.not_exists_span_singleton_eq_top_zmodTwoNegPlaneRat_semiInvariantsOver`:
  twisted Hilbert–Molien identity, Steinberg's determinant criteria, and `-I_2` counterexample.
-/

public section

open SymmetricAlgebra TauCeti.SymmetricAlgebra

namespace Representation

/-! ### 1. Hyperplane Stabilizers and Orbit Action -/

section HyperplaneAction

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)

variable [Finite G]

/-- Pointwise stabilizer `I_H = { g : G | H ≤ Fix(ρ g) }` of `H ∈ ρ.reflectingHyperplanes`. -/
def hyperplaneStabilizer (H : ρ.reflectingHyperplanes) : Subgroup G where
  carrier := { g : G | H.val ≤ (ρ g).fixedSubmodule }
  one_mem' := by
    change H.val ≤ (ρ 1).fixedSubmodule
    rw [LinearMap.fixedSubmodule_eq_top_iff.mpr (map_one ρ)]; exact le_top
  mul_mem' {g h} hg hh v hv := by
    rw [LinearMap.mem_fixedSubmodule_iff, map_mul, mul_apply_eq_comp,
      LinearMap.mem_fixedSubmodule_iff.mp (hh hv), LinearMap.mem_fixedSubmodule_iff.mp (hg hv)]
  inv_mem' {g} hg := by change H.val ≤ (ρ g⁻¹).fixedSubmodule; rwa [fixedSubmodule_inv]

/-- Defining carrier of `Representation.hyperplaneStabilizer`. -/
theorem hyperplaneStabilizer_def (H : ρ.reflectingHyperplanes) :
    (ρ.hyperplaneStabilizer H : Set G) = { g : G | H.val ≤ (ρ g).fixedSubmodule } := (rfl)

/-- Membership criterion for `Representation.hyperplaneStabilizer`. -/
@[simp, grind =] theorem mem_hyperplaneStabilizer_iff (H : ρ.reflectingHyperplanes) (g : G) :
    g ∈ ρ.hyperplaneStabilizer H ↔ H.val ≤ (ρ g).fixedSubmodule := Iff.rfl

/-- For `ker ℓ = H`, `ρ.hyperplaneStabilizer H` is the inertia subgroup of `(ι ℓ)`. -/
theorem hyperplaneStabilizer_eq_dual_inertia (H : ρ.reflectingHyperplanes)
    {ℓ : Module.Dual K V} (hker : LinearMap.ker ℓ = H.val) :
    let _ := ρ.dual.symmetricAlgebraMulSemiringAction
    ρ.hyperplaneStabilizer H = (Ideal.span {ι K (Module.Dual K V) ℓ}).inertia G := by
  let _ := ρ.dual.symmetricAlgebraMulSemiringAction
  ext g; rw [mem_hyperplaneStabilizer_iff, ← hker,
    ← ρ.mem_dual_inertia_span_singleton_ι_iff_le_fixedSubmodule]

/-- Every reflecting hyperplane stabilizer has cardinality strictly greater than `1`. -/
theorem one_lt_card_hyperplaneStabilizer (H : ρ.reflectingHyperplanes) :
    1 < Nat.card (ρ.hyperplaneStabilizer H) := by
  obtain ⟨ℓ, -, hker⟩ := ρ.exists_dual_ker_eq_of_mem_reflectingHyperplanes H.property
  let _ := ρ.dual.symmetricAlgebraMulSemiringAction
  rw [ρ.hyperplaneStabilizer_eq_dual_inertia H hker]; exact ρ.one_lt_card_dual_inertia H hker

/-- Every `g : G` maps reflecting hyperplanes to reflecting hyperplanes via `H ↦ H.map (ρ g)`. -/
theorem map_mem_reflectingHyperplanes (g : G) {H : Submodule K V}
    (hH : H ∈ ρ.reflectingHyperplanes) : H.map (ρ g) ∈ ρ.reflectingHyperplanes := by
  obtain ⟨s, hs, rfl⟩ := ρ.mem_reflectingHyperplanes.mp hH
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv K V (ρ.asGroupHom g)
  rw [show (ρ s).fixedSubmodule.map (ρ g) = (ρ (g * s * g⁻¹)).fixedSubmodule from
    e.map_fixedSubmodule (by simp [e, asGroupHom_apply, ← Module.End.mul_eq_comp, ← map_mul])]
  exact ρ.fixedSubmodule_mem_reflectingHyperplanes
    ((ρ.finrank_quotient_fixedSubmodule_conj g s).trans hs)

/-- Induced `G`-action on `ρ.reflectingHyperplanes` sending `H` to `H.val.map (ρ g)`. -/
noncomputable def smulReflectingHyperplane (g : G) (H : ρ.reflectingHyperplanes) :
    ρ.reflectingHyperplanes :=
  ⟨H.val.map (ρ g), ρ.map_mem_reflectingHyperplanes g H.property⟩

/-- Underlying subspace of `ρ.smulReflectingHyperplane g H` is `H.val.map (ρ g)`. -/
@[simp, grind =] theorem val_smulReflectingHyperplane (g : G) (H : ρ.reflectingHyperplanes) :
    (ρ.smulReflectingHyperplane g H).val = H.val.map (ρ g) := (rfl)

/-- The identity element `1 : G` fixes every reflecting hyperplane. -/
@[simp, grind =] theorem smulReflectingHyperplane_one (H : ρ.reflectingHyperplanes) :
    ρ.smulReflectingHyperplane 1 H = H := Subtype.ext <| by
  rw [val_smulReflectingHyperplane, map_one, Module.End.one_eq_id, Submodule.map_id]

/-- Multiplicativity of the `G`-action `Representation.smulReflectingHyperplane`. -/
theorem smulReflectingHyperplane_mul (g h : G) (H : ρ.reflectingHyperplanes) :
    ρ.smulReflectingHyperplane (g * h) H =
      ρ.smulReflectingHyperplane g (ρ.smulReflectingHyperplane h H) := Subtype.ext <| by
  rw [val_smulReflectingHyperplane, val_smulReflectingHyperplane, val_smulReflectingHyperplane,
    map_mul, Module.End.mul_eq_comp, Submodule.map_comp]

/-- Permutation of `ρ.reflectingHyperplanes` induced by `g : G`. -/
noncomputable def smulReflectingHyperplanePerm (g : G) : Equiv.Perm ρ.reflectingHyperplanes where
  toFun := ρ.smulReflectingHyperplane g; invFun := ρ.smulReflectingHyperplane g⁻¹
  left_inv H := by
    rw [← smulReflectingHyperplane_mul, inv_mul_cancel, smulReflectingHyperplane_one]
  right_inv H := by
    rw [← smulReflectingHyperplane_mul, mul_inv_cancel, smulReflectingHyperplane_one]

/-- Forward action of `ρ.smulReflectingHyperplanePerm g` agrees with
`ρ.smulReflectingHyperplane g`. -/
@[simp, grind =] theorem smulReflectingHyperplanePerm_apply (g : G) (H : ρ.reflectingHyperplanes) :
    ρ.smulReflectingHyperplanePerm g H = ρ.smulReflectingHyperplane g H := (rfl)

/-- Inverse action of `ρ.smulReflectingHyperplanePerm g` agrees with
`ρ.smulReflectingHyperplane g⁻¹`. -/
@[simp, grind =] theorem smulReflectingHyperplanePerm_symm_apply (g : G)
    (H : ρ.reflectingHyperplanes) :
    (ρ.smulReflectingHyperplanePerm g).symm H = ρ.smulReflectingHyperplane g⁻¹ H := (rfl)

/-- Conjugation relation `I_{g · H} = g I_H g⁻¹` for hyperplane stabilizers. -/
theorem mem_hyperplaneStabilizer_smulReflectingHyperplane_iff (g : G)
    (H : ρ.reflectingHyperplanes) (h : G) :
    h ∈ ρ.hyperplaneStabilizer (ρ.smulReflectingHyperplane g H) ↔
      g⁻¹ * h * g ∈ ρ.hyperplaneStabilizer H := by
  simp only [mem_hyperplaneStabilizer_iff, val_smulReflectingHyperplane,
    Submodule.map_le_iff_le_comap]
  refine ⟨fun hh v hv ↦ ?_, fun hh v hv ↦ ?_⟩
  · have hgv : ρ h (ρ g v) = ρ g v := LinearMap.mem_fixedSubmodule_iff.mp (hh hv)
    rw [LinearMap.mem_fixedSubmodule_iff, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      hgv, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  · have hconj : ρ (g⁻¹ * h * g) v = v := LinearMap.mem_fixedSubmodule_iff.mp (hh hv)
    rw [Submodule.mem_comap, LinearMap.mem_fixedSubmodule_iff]
    calc ρ h (ρ g v) = ρ (g * (g⁻¹ * h * g)) v := by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, map_mul, mul_apply_eq_comp]
      _ = ρ g v := by rw [map_mul, mul_apply_eq_comp, hconj]

/-- Stabilizer orders are constant along `G`-orbits of reflecting hyperplanes. -/
theorem card_hyperplaneStabilizer_smulReflectingHyperplane (g : G) (H : ρ.reflectingHyperplanes) :
    Nat.card (ρ.hyperplaneStabilizer (ρ.smulReflectingHyperplane g H)) =
      Nat.card (ρ.hyperplaneStabilizer H) :=
  Nat.card_congr {
    toFun := fun h ↦ ⟨g⁻¹ * h.1 * g,
      (ρ.mem_hyperplaneStabilizer_smulReflectingHyperplane_iff g H h.1).mp h.2⟩
    invFun := fun k ↦ ⟨g * k.1 * g⁻¹, by
      rw [ρ.mem_hyperplaneStabilizer_smulReflectingHyperplane_iff]; group; exact k.2⟩
    left_inv := fun _ ↦ Subtype.ext (by group), right_inv := fun _ ↦ Subtype.ext (by group) }

/-! ### 2. Hyperplane Character Exponents, Stanley's Product, and Universal Divisibility -/

/-- Hyperplane character exponent `a_H(χ) ∈ {0, ..., |I_H| - 1}`, defined totally as the least
`a < |I_H|` with `(det(ρ g))⁻¹ ^ a = χ(g)` on `I_H` (and `0` if no such `a` exists). -/
noncomputable def hyperplaneCharExponent (χ : G →* Kˣ)
    (H : ρ.reflectingHyperplanes) : ℕ := by
  classical
  exact if h : ∃ a < Nat.card (ρ.hyperplaneStabilizer H),
      ∀ g ∈ ρ.hyperplaneStabilizer H, (LinearMap.det (ρ g))⁻¹ ^ a = (χ g : K)
    then Nat.find h else 0

/-- Defining conditional `Nat.find` characterization of `Representation.hyperplaneCharExponent`. -/
theorem hyperplaneCharExponent_def (χ : G →* Kˣ) (H : ρ.reflectingHyperplanes) :
    ρ.hyperplaneCharExponent χ H = by
      classical
      exact if h : ∃ a < Nat.card (ρ.hyperplaneStabilizer H),
        ∀ g ∈ ρ.hyperplaneStabilizer H, (LinearMap.det (ρ g))⁻¹ ^ a = (χ g : K)
      then Nat.find h else 0 := (rfl)

/-- For the trivial character `1`, every hyperplane character exponent equals `0`. -/
@[simp, grind =]
theorem hyperplaneCharExponent_one (H : ρ.reflectingHyperplanes) :
    ρ.hyperplaneCharExponent 1 H = 0 := by
  classical
  have h0 : 0 < Nat.card (ρ.hyperplaneStabilizer H) ∧ ∀ g ∈ ρ.hyperplaneStabilizer H,
      (LinearMap.det (ρ g))⁻¹ ^ 0 = ((1 : G →* Kˣ) g : K) :=
    ⟨Nat.zero_lt_of_lt (ρ.one_lt_card_hyperplaneStabilizer H), fun _ _ ↦ by simp⟩
  dsimp only [hyperplaneCharExponent]; rw [dite_eq_left ⟨0, h0⟩]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' ⟨0, h0⟩ h0)

/-- Hyperplane character exponents are `G`-invariant: `a_{g · H}(χ) = a_H(χ)`. -/
theorem hyperplaneCharExponent_smulReflectingHyperplane (g : G) (χ : G →* Kˣ)
    (H : ρ.reflectingHyperplanes) :
    ρ.hyperplaneCharExponent χ (ρ.smulReflectingHyperplane g H) =
      ρ.hyperplaneCharExponent χ H := by
  classical
  let H' := ρ.smulReflectingHyperplane g H
  have hconj (x y : G) :
      LinearMap.det (ρ (x * y * x⁻¹)) = LinearMap.det (ρ y) ∧
        χ (x * y * x⁻¹) = χ y := by
    refine ⟨?_, by rw [map_mul, map_mul, map_inv, mul_comm (χ x), mul_assoc, mul_inv_cancel,
      mul_one]⟩
    rw [← coe_detChar_apply, ← coe_detChar_apply]
    exact congrArg Units.val (by rw [map_mul, map_mul, map_inv,
      mul_comm (ρ.detChar x), mul_assoc, mul_inv_cancel, mul_one])
  have hiff {a : ℕ} :
      (a < Nat.card (ρ.hyperplaneStabilizer H') ∧
        ∀ h ∈ ρ.hyperplaneStabilizer H', (LinearMap.det (ρ h))⁻¹ ^ a = (χ h : K)) ↔
      (a < Nat.card (ρ.hyperplaneStabilizer H) ∧
        ∀ k ∈ ρ.hyperplaneStabilizer H, (LinearMap.det (ρ k))⁻¹ ^ a = (χ k : K)) := by
    rw [ρ.card_hyperplaneStabilizer_smulReflectingHyperplane g H]
    refine and_congr_right fun _ ↦ ⟨fun hh k hk ↦ ?_, fun hk h hh ↦ ?_⟩
    · have hmem : g * k * g⁻¹ ∈ ρ.hyperplaneStabilizer H' := by
        rw [ρ.mem_hyperplaneStabilizer_smulReflectingHyperplane_iff]; group; exact hk
      have hspec := hh (g * k * g⁻¹) hmem; rwa [(hconj g k).1, (hconj g k).2] at hspec
    · have hspec := hk (g⁻¹ * h * g)
        ((ρ.mem_hyperplaneStabilizer_smulReflectingHyperplane_iff g H h).mp hh)
      have hc := hconj g⁻¹ h; rw [inv_inv] at hc; rwa [hc.1, hc.2] at hspec
  dsimp only [hyperplaneCharExponent]
  by_cases hex : ∃ a < Nat.card (ρ.hyperplaneStabilizer H),
      ∀ k ∈ ρ.hyperplaneStabilizer H, (LinearMap.det (ρ k))⁻¹ ^ a = (χ k : K)
  · obtain ⟨a, ha⟩ := hex
    rw [dite_eq_left ⟨a, hiff.mpr ha⟩, dite_eq_left ⟨a, ha⟩]; exact Nat.find_congr' hiff
  · have hex' : ¬ ∃ b < Nat.card (ρ.hyperplaneStabilizer H'),
        ∀ h ∈ ρ.hyperplaneStabilizer H', (LinearMap.det (ρ h))⁻¹ ^ b = (χ h : K) :=
      fun ⟨b, hb⟩ ↦ hex ⟨b, hiff.mp hb⟩
    rw [dite_eq_right_iff.mpr fun h ↦ (hex' h).elim, dite_eq_right_iff.mpr fun h ↦ (hex h).elim]

/-- Stanley's hyperplane product `f_{χ, ℓ} = ∏_H ι(ℓ_H) ^ a_H(χ)` in `Sym_K(V*)`. -/
noncomputable def stanleyHyperplaneProduct (χ : G →* Kˣ)
    (ℓ : (H : ρ.reflectingHyperplanes) → Module.Dual K V) :
    SymmetricAlgebra K (Module.Dual K V) := by
  classical
  exact ∏ H : ρ.reflectingHyperplanes,
    ι K (Module.Dual K V) (ℓ H) ^ ρ.hyperplaneCharExponent χ H

/-- Defining product formula for `Representation.stanleyHyperplaneProduct`. -/
theorem stanleyHyperplaneProduct_def (χ : G →* Kˣ)
    (ℓ : (H : ρ.reflectingHyperplanes) → Module.Dual K V) :
    ρ.stanleyHyperplaneProduct χ ℓ = ∏ H : ρ.reflectingHyperplanes,
      ι K (Module.Dual K V) (ℓ H) ^ ρ.hyperplaneCharExponent χ H := (rfl)

/-- For the trivial character `1`, Stanley's hyperplane product equals `1`. -/
@[simp, grind =] theorem stanleyHyperplaneProduct_one
    (ℓ : (H : ρ.reflectingHyperplanes) → Module.Dual K V) :
    ρ.stanleyHyperplaneProduct 1 ℓ = 1 := by
  classical
  dsimp only [stanleyHyperplaneProduct]; simp

/-- `ρ.stanleyHyperplaneProduct χ ℓ` is homogeneous of degree `∑_H a_H(χ)`. -/
theorem stanleyHyperplaneProduct_mem_homogeneousSubmodule (χ : G →* Kˣ)
    (ℓ : (H : ρ.reflectingHyperplanes) → Module.Dual K V) :
    ρ.stanleyHyperplaneProduct χ ℓ ∈ homogeneousSubmodule K (Module.Dual K V)
      (∑ H : ρ.reflectingHyperplanes, ρ.hyperplaneCharExponent χ H) := by
  rw [ρ.stanleyHyperplaneProduct_def]
  simpa only [smul_eq_mul, mul_one] using SetLike.prod_mem_graded
    (homogeneousSubmodule K (Module.Dual K V)) (F := Finset.univ) _ _
    fun H _ ↦ SetLike.pow_mem_graded (ρ.hyperplaneCharExponent χ H)
      (ι_mem_homogeneousSubmodule K (Module.Dual K V) (ℓ H))

private lemma defining_form_ne_zero {ℓ : (H : ρ.reflectingHyperplanes) → Module.Dual K V}
    (hker : ∀ H, LinearMap.ker (ℓ H) = H.val) (H : ρ.reflectingHyperplanes) : ℓ H ≠ 0 := by
  intro hzero
  have hdim := ρ.finrank_quotient_of_mem_reflectingHyperplanes H.property
  rw [← hker H, hzero, LinearMap.ker_zero] at hdim
  simp only [Module.finrank_zero_of_subsingleton, zero_ne_one] at hdim

/-- When `ker (ℓ H) = H.val` for all `H`, Stanley's hyperplane product is nonzero. -/
theorem stanleyHyperplaneProduct_ne_zero (χ : G →* Kˣ)
    (ℓ : (H : ρ.reflectingHyperplanes) → Module.Dual K V)
    (hker : ∀ H, LinearMap.ker (ℓ H) = H.val) :
    ρ.stanleyHyperplaneProduct χ ℓ ≠ 0 := by
  classical
  dsimp only [stanleyHyperplaneProduct]
  refine Finset.prod_ne_zero_iff.mpr fun H _ ↦ pow_ne_zero _ ?_
  exact (map_ne_zero_iff _ (ι_injective K (Module.Dual K V))).mpr (ρ.defining_form_ne_zero hker H)

variable [FiniteDimensional K V]

omit [Finite G] in
private lemma sub_dual_mem_span_and_det {s : G} {ℓ : Module.Dual K V}
    (hfix : LinearMap.ker ℓ ≤ (ρ s).fixedSubmodule) :
    (∀ φ : Module.Dual K V, φ - ρ.dual s φ ∈ K ∙ ℓ) ∧
      LinearMap.det (ρ.dual s) = (LinearMap.det (ρ s))⁻¹ := by
  refine ⟨ρ.sub_dual_apply_mem_span_singleton (by
      simpa only [LinearMap.fixedSubmodule_eq_ker, Module.End.one_eq_id] using hfix), ?_⟩
  rw [dual_apply, ← LinearMap.dualMap_def, LinearMap.det_dualMap,
    ← coe_detChar_apply, ← coe_detChar_apply, map_inv,
    Units.val_inv_eq_inv_val]

/-- When `(#G : K) ≠ 0` and `ρ` is faithful, `ρ.hyperplaneStabilizer H` contains an element
whose determinant is a primitive `|I_H|`-th root of unity in `K`. -/
theorem exists_isPrimitiveRoot_det_hyperplaneStabilizer
    (hG : (Nat.card G : K) ≠ 0) (hρ : Function.Injective ρ) (H : ρ.reflectingHyperplanes) :
    ∃ g : ρ.hyperplaneStabilizer H,
      IsPrimitiveRoot (LinearMap.det (ρ g)) (Nat.card (ρ.hyperplaneStabilizer H)) := by
  obtain ⟨ℓ, hℓ, hker⟩ := ρ.exists_dual_ker_eq_of_mem_reflectingHyperplanes H.property
  let _ := ρ.dual.symmetricAlgebraMulSemiringAction
  have hI := ρ.hyperplaneStabilizer_eq_dual_inertia H hker
  obtain ⟨⟨g, hgI⟩, hp⟩ := ρ.exists_isPrimitiveRoot_det_dual_inertia_span_singleton_ι hG hρ hℓ
  exact ⟨⟨g, hI.symm ▸ hgI⟩, by rwa [congrArg (fun S : Subgroup G ↦ Nat.card S) hI]⟩

/-- **Existence and uniqueness of hyperplane character exponents:** for a faithful finite linear
group with `(#G : K) ≠ 0`, every reflecting hyperplane `H` and character `χ : G →* Kˣ` admit a
unique `a < |I_H|` such that `(det(ρ g))⁻¹ ^ a = χ(g)` for all `g ∈ I_H`. -/
theorem existsUnique_hyperplaneCharExponent (hG : (Nat.card G : K) ≠ 0)
    (hρ : Function.Injective ρ) (χ : G →* Kˣ) (H : ρ.reflectingHyperplanes) :
    ∃! a : ℕ, a < Nat.card (ρ.hyperplaneStabilizer H) ∧
      ∀ g ∈ ρ.hyperplaneStabilizer H, (LinearMap.det (ρ g))⁻¹ ^ a = (χ g : K) := by
  set I := ρ.hyperplaneStabilizer H; set e := Nat.card I
  have he1 : 1 < e := ρ.one_lt_card_hyperplaneStabilizer H; have : NeZero e := ⟨by omega⟩
  obtain ⟨ℓ, hℓ, hker⟩ := ρ.exists_dual_ker_eq_of_mem_reflectingHyperplanes H.property
  let _ := ρ.dual.symmetricAlgebraMulSemiringAction
  let J := (Ideal.span {ι K (Module.Dual K V) ℓ}).inertia G
  have hI : I = J := ρ.hyperplaneStabilizer_eq_dual_inertia H hker
  obtain ⟨s, hs⟩ := ρ.exists_isPrimitiveRoot_det_hyperplaneStabilizer hG hρ H
  have hξ : IsPrimitiveRoot (LinearMap.det (ρ s))⁻¹ e := hs.inv
  let φ : I →* K := (LinearMap.det.comp ρ).comp I.subtype
  have hinj : Function.Injective φ := fun x y hxy ↦ Subtype.ext <|
    congrArg (Subtype.val : J → G) <|
      ρ.det_injective_on_dual_inertia_span_singleton_ι hG hρ hℓ
        (a₁ := ⟨x.1, hI.le x.2⟩) (a₂ := ⟨y.1, hI.le y.2⟩) hxy
  have hs_ord : orderOf s = e := by
    rw [← orderOf_injective φ hinj s, ← IsPrimitiveRoot.iff_orderOf]; exact hs
  have hχs_pow : (χ s : K) ^ e = 1 := by
    have hse : (s : G) ^ e = 1 := congrArg Subtype.val
      (by rw [← hs_ord, pow_orderOf_eq_one] : s ^ e = 1)
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hse, map_one, Units.val_one]
  obtain ⟨a, ha_lt, ha_eq⟩ := hξ.eq_pow_of_pow_eq_one hχs_pow
  refine ⟨a, ⟨ha_lt, fun g hg ↦ ?_⟩, fun b ⟨hb_lt, hb_eq⟩ ↦ ?_⟩
  · have htop : Subgroup.zpowers s = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hs_ord])
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
      (by rw [htop]; exact Subgroup.mem_top (⟨g, hg⟩ : I))
    have hgk : g = (s : G) ^ k := (congrArg Subtype.val hk).symm
    let detInv : G →* Kˣ := ρ.detChar⁻¹
    have hdetInv (x : G) : (detInv x : K) = (LinearMap.det (ρ x))⁻¹ := by
      rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, coe_detChar_apply]
    have ha_units : detInv s ^ a = χ s :=
      Units.ext (by rw [Units.val_pow_eq_pow_val, hdetInv, ha_eq])
    have hgk_units : detInv g ^ a = χ g := by
      rw [hgk, map_zpow, map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm k (a : ℤ),
        zpow_mul, zpow_natCast, ha_units]
    rw [← hdetInv, ← Units.val_pow_eq_pow_val, hgk_units]
  · exact hξ.pow_inj hb_lt ha_lt ((hb_eq s s.2).trans ha_eq.symm)

/-- Strict upper bound `a_H(χ) < |I_H|` for hyperplane character exponents. -/
theorem hyperplaneCharExponent_lt (hG : (Nat.card G : K) ≠ 0) (hρ : Function.Injective ρ)
    (χ : G →* Kˣ) (H : ρ.reflectingHyperplanes) :
    ρ.hyperplaneCharExponent χ H < Nat.card (ρ.hyperplaneStabilizer H) := by
  classical
  have hex := (ρ.existsUnique_hyperplaneCharExponent hG hρ χ H).exists
  dsimp only [hyperplaneCharExponent]; rw [dite_eq_left hex]; exact (Nat.find_spec hex).1

/-- Character identity `(det(ρ g))⁻¹ ^ a_H(χ) = χ(g)` on `ρ.hyperplaneStabilizer H`. -/
theorem det_inv_pow_hyperplaneCharExponent (hG : (Nat.card G : K) ≠ 0)
    (hρ : Function.Injective ρ) (χ : G →* Kˣ) (H : ρ.reflectingHyperplanes)
    {g : G} (hg : H.val ≤ (ρ g).fixedSubmodule) :
    (LinearMap.det (ρ g))⁻¹ ^ ρ.hyperplaneCharExponent χ H = (χ g : K) := by
  classical
  have hex := (ρ.existsUnique_hyperplaneCharExponent hG hρ χ H).exists
  dsimp only [hyperplaneCharExponent]; rw [dite_eq_left hex]; exact (Nat.find_spec hex).2 g hg

/-- Uniqueness characterization of `ρ.hyperplaneCharExponent χ H`. -/
theorem eq_hyperplaneCharExponent_of_lt (hG : (Nat.card G : K) ≠ 0) (hρ : Function.Injective ρ)
    (χ : G →* Kˣ) (H : ρ.reflectingHyperplanes) {a : ℕ}
    (ha : a < Nat.card (ρ.hyperplaneStabilizer H))
    (hspec : ∀ g ∈ ρ.hyperplaneStabilizer H, (LinearMap.det (ρ g))⁻¹ ^ a = (χ g : K)) :
    a = ρ.hyperplaneCharExponent χ H :=
  (ρ.existsUnique_hyperplaneCharExponent hG hρ χ H).unique ⟨ha, hspec⟩
    ⟨ρ.hyperplaneCharExponent_lt hG hρ χ H,
      fun _ hg ↦ ρ.det_inv_pow_hyperplaneCharExponent hG hρ χ H hg⟩

/-- At the determinant character `det ∘ ρ`, the hyperplane character exponent is `|I_H| - 1`. -/
theorem hyperplaneCharExponent_detChar (hG : (Nat.card G : K) ≠ 0)
    (hρ : Function.Injective ρ) (H : ρ.reflectingHyperplanes) :
    ρ.hyperplaneCharExponent ρ.detChar H =
      Nat.card (ρ.hyperplaneStabilizer H) - 1 := by
  symm
  have he1 : 1 < Nat.card (ρ.hyperplaneStabilizer H) := ρ.one_lt_card_hyperplaneStabilizer H
  refine ρ.eq_hyperplaneCharExponent_of_lt hG hρ _ H (by omega) fun g hg ↦ ?_
  have hge : g ^ Nat.card (ρ.hyperplaneStabilizer H) = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨g, hg⟩ : ρ.hyperplaneStabilizer H)))
  have hdet_pow : LinearMap.det (ρ g) ^ Nat.card (ρ.hyperplaneStabilizer H) = 1 := by
    rw [← coe_detChar_apply, ← Units.val_pow_eq_pow_val, ← map_pow, hge, map_one,
      Units.val_one]
  rw [coe_detChar_apply, inv_pow]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ, Nat.sub_add_cancel (by omega), hdet_pow])

/-- At `χ = det ∘ ρ`, Stanley's hyperplane product equals `∏_H ι(ℓ_H) ^ (|I_H| - 1)`. -/
theorem stanleyHyperplaneProduct_detChar (hG : (Nat.card G : K) ≠ 0)
    (hρ : Function.Injective ρ) (ℓ : (H : ρ.reflectingHyperplanes) → Module.Dual K V) :
    ρ.stanleyHyperplaneProduct ρ.detChar ℓ = ∏ H : ρ.reflectingHyperplanes,
      ι K (Module.Dual K V) (ℓ H) ^ (Nat.card (ρ.hyperplaneStabilizer H) - 1) := by
  rw [ρ.stanleyHyperplaneProduct_def]
  exact Finset.prod_congr rfl fun H _ ↦ by
    rw [ρ.hyperplaneCharExponent_detChar hG hρ H]

/-- **Universal divisibility of relative invariants:** without assuming pseudoreflection generation,
for any faithful finite linear group with `(#G : K) ≠ 0` and defining forms `ker (ℓ H) = H.val`,
Stanley's hyperplane product `f_{χ, ℓ}` divides every `p ∈ Sym_K(V*)^χ`. -/
theorem stanleyHyperplaneProduct_dvd_of_mem_semiInvariants
    (hG : (Nat.card G : K) ≠ 0) (hρ : Function.Injective ρ)
    (χ : G →* Kˣ) (ℓ : (H : ρ.reflectingHyperplanes) → Module.Dual K V)
    (hker : ∀ H, LinearMap.ker (ℓ H) = H.val) {p : SymmetricAlgebra K (Module.Dual K V)}
    (hp : p ∈ ρ.dual.symmetricAlgebraSemiInvariants χ) :
    ρ.stanleyHyperplaneProduct χ ℓ ∣ p := by
  classical
  have hℓ := ρ.defining_form_ne_zero hker; dsimp only [stanleyHyperplaneProduct]
  apply Fintype.prod_dvd_of_isRelPrime
  · intro H H' hne; refine (isRelPrime_ι_of_ker_ne (hℓ H) (hℓ H') ?_).pow
    rw [hker H, hker H']; exact fun h ↦ hne (Subtype.ext h)
  · intro H
    obtain ⟨s, hs⟩ := ρ.exists_isPrimitiveRoot_det_hyperplaneStabilizer hG hρ H
    obtain ⟨hsub, hdet_dual⟩ :=
      ρ.sub_dual_mem_span_and_det (ℓ := ℓ H) (by rw [hker H]; exact s.2)
    apply (SymmetricAlgebra.map K (ρ.dual s)).pow_dvd_of_apply_eq_pow_smul
      (isLeftRegular_ι (hℓ H)) hs.inv (ρ.hyperplaneCharExponent_lt hG hρ χ H)
      (ι_dvd_sub_map hsub)
    · rw [map_apply_ι, (ρ.dual s).apply_eq_det_smul_of_sub_mem_span (hℓ H) hsub,
        hdet_dual, map_smul]
    · rw [← symmetricAlgebra_apply, (ρ.dual.mem_symmetricAlgebraSemiInvariants χ p).mp hp s,
        ← ρ.det_inv_pow_hyperplaneCharExponent hG hρ χ H s.2]

end HyperplaneAction

/-! ### 3. Stanley's Free Rank-One Module Theorem and Steinberg's Determinant Criterion -/

section MulSemiInvariantBridge

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)

private noncomputable def mulSemiInvariantLinearMap (χ : G →* Kˣ)
    (F : SymmetricAlgebra K (Module.Dual K V))
    (hF_mem : F ∈ ρ.dual.symmetricAlgebraSemiInvariants χ) :
    ρ.dual.symmetricAlgebraInvariants →ₗ[ρ.dual.symmetricAlgebraInvariants]
      ρ.dual.symmetricAlgebraSemiInvariantsOver χ where
  toFun q := ⟨(q : SymmetricAlgebra K (Module.Dual K V)) * F,
    (ρ.dual.mem_symmetricAlgebraSemiInvariantsOver χ _).mpr <|
      (ρ.dual.mem_symmetricAlgebraSemiInvariants χ _).mp
        (ρ.dual.mul_mem_symmetricAlgebraSemiInvariants_of_mem_invariants q.2 hF_mem)⟩
  map_add' q₁ q₂ := Subtype.ext (add_mul (q₁ : SymmetricAlgebra K _) q₂ F)
  map_smul' a q := Subtype.ext <| by
    change ((a * q : ρ.dual.symmetricAlgebraInvariants) : SymmetricAlgebra K _) * F =
      (a : SymmetricAlgebra K _) * ((q : SymmetricAlgebra K _) * F)
    exact mul_assoc (a : SymmetricAlgebra K _) q F

private theorem mulSemiInvariantLinearMap_bijective (χ : G →* Kˣ)
    {F : SymmetricAlgebra K (Module.Dual K V)} (hF_ne : F ≠ 0)
    (hF_mem : F ∈ ρ.dual.symmetricAlgebraSemiInvariants χ)
    (hF_dvd : ∀ p ∈ ρ.dual.symmetricAlgebraSemiInvariants χ, F ∣ p) :
    Function.Bijective (ρ.mulSemiInvariantLinearMap χ F hF_mem) := by
  refine ⟨fun q₁ q₂ hq ↦ Subtype.ext <| mul_right_cancel₀ hF_ne (congrArg Subtype.val hq),
    fun p ↦ ?_⟩
  have hp_mem : p.1 ∈ ρ.dual.symmetricAlgebraSemiInvariants χ :=
    (ρ.dual.mem_symmetricAlgebraSemiInvariants χ p.1).mpr
      ((ρ.dual.mem_symmetricAlgebraSemiInvariantsOver χ p.1).mp p.2)
  obtain ⟨q, hq⟩ := hF_dvd p.1 hp_mem; have hqF : q * F = p.1 := by rw [mul_comm, ← hq]
  have hq_inv : q ∈ ρ.dual.symmetricAlgebraInvariants :=
    (ρ.dual.mem_symmetricAlgebraInvariants q).mpr fun g ↦ by
      have hp_semi := (ρ.dual.mem_symmetricAlgebraSemiInvariants χ p.1).mp hp_mem g
      rw [← hqF, symmetricAlgebra_apply, map_mul, ← symmetricAlgebra_apply,
        ← symmetricAlgebra_apply, (ρ.dual.mem_symmetricAlgebraSemiInvariants χ F).mp hF_mem g,
        ← Algebra.mul_smul_comm (χ g : K) q F] at hp_semi
      exact mul_right_cancel₀ (smul_ne_zero (χ g).ne_zero hF_ne) hp_semi
  exact ⟨⟨q, hq_inv⟩, Subtype.ext hqF⟩

end MulSemiInvariantBridge

section StanleyMain

variable {K G V : Type*} [Field K] [CharZero K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V)

/-- **Stanley's semi-invariance theorem:** over a field of characteristic zero, if `G` acts
faithfully on `V` and is generated by its pseudoreflections (`ρ.pseudoreflectionSubgroup = ⊤`),
then `f_{χ, ℓ} ∈ Sym_K(V*)^χ`. -/
theorem stanleyHyperplaneProduct_mem_semiInvariants
    (hρ : Function.Injective ρ) (hgen : ρ.pseudoreflectionSubgroup = ⊤)
    (χ : G →* Kˣ) (ℓ : (H : ρ.reflectingHyperplanes) → Module.Dual K V)
    (hker : ∀ H, LinearMap.ker (ℓ H) = H.val) :
    ρ.stanleyHyperplaneProduct χ ℓ ∈ ρ.dual.symmetricAlgebraSemiInvariants χ := by
  classical
  have hG : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hℓ := ρ.defining_form_ne_zero hker
  rw [ρ.dual.mem_symmetricAlgebraSemiInvariants_iff_of_closure_eq_top
    (s := {s : G | Module.finrank K (V ⧸ (ρ s).fixedSubmodule) = 1})
    (by rw [← pseudoreflectionSubgroup_def, hgen])]
  intro s hs
  let H₀ : ρ.reflectingHyperplanes :=
    ⟨(ρ s).fixedSubmodule, ρ.fixedSubmodule_mem_reflectingHyperplanes hs⟩
  have hsH₀ : s ∈ ρ.hyperplaneStabilizer H₀ := by rw [mem_hyperplaneStabilizer_iff]
  obtain ⟨hsubH₀, hdet_dual⟩ :=
    ρ.sub_dual_mem_span_and_det (s := s) (ℓ := ℓ H₀) (by rw [hker H₀])
  have hH₀_factor :
      ρ.dual.symmetricAlgebra s (ι K _ (ℓ H₀) ^ ρ.hyperplaneCharExponent χ H₀) =
        (χ s : K) • (ι K _ (ℓ H₀) ^ ρ.hyperplaneCharExponent χ H₀) := by
    rw [symmetricAlgebra_apply, map_pow, map_apply_ι,
      (ρ.dual s).apply_eq_det_smul_of_sub_mem_span (hℓ H₀) hsubH₀, hdet_dual, map_smul,
      smul_pow, ρ.det_inv_pow_hyperplaneCharExponent hG hρ χ H₀ hsH₀]
  set S : Finset ρ.reflectingHyperplanes := Finset.univ.erase H₀
  set P := ∏ H ∈ S, ι K (Module.Dual K V) (ℓ H) ^ ρ.hyperplaneCharExponent χ H
  have hsplit : ρ.stanleyHyperplaneProduct χ ℓ =
      (ι K _ (ℓ H₀) ^ ρ.hyperplaneCharExponent χ H₀) * P := by
    dsimp only [stanleyHyperplaneProduct, P, S]
    exact (Finset.mul_prod_erase Finset.univ (fun H : ρ.reflectingHyperplanes ↦
      ι K _ (ℓ H) ^ ρ.hyperplaneCharExponent χ H) (Finset.mem_univ H₀)).symm
  let perm := ρ.smulReflectingHyperplanePerm s
  have hperm_H₀ : perm H₀ = H₀ := Subtype.ext <| le_antisymm
    (Submodule.map_le_iff_le_comap.mpr fun v hv ↦ by
      have hv' : ρ s v = v := LinearMap.mem_fixedSubmodule_iff.mp hv
      simpa [Submodule.mem_comap, hv'] using hv)
    fun v hv ↦ ⟨v, hv, LinearMap.mem_fixedSubmodule_iff.mp hv⟩
  have hperm_mem (H : ρ.reflectingHyperplanes) : H ∈ S ↔ perm H ∈ S := by
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
    exact not_congr ⟨fun h ↦ h ▸ hperm_H₀,
      fun h ↦ perm.injective (h.trans hperm_H₀.symm)⟩
  have hscale (H : ρ.reflectingHyperplanes) :
      ∃ c : K, ρ.dual s (ℓ H) = c • ℓ (perm H) := by
    have hker_le : LinearMap.ker (ℓ (perm H)) ≤ LinearMap.ker (ρ.dual s (ℓ H)) :=
      fun v hv ↦ by
        rw [hker (perm H), show (perm H).val = H.val.map (ρ s) from rfl] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        rw [LinearMap.mem_ker, dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
        have hw' : ρ s⁻¹ (ρ s w) = w := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
        rw [hw']; exact LinearMap.mem_ker.mp ((hker H).symm ▸ hw)
    have hspan : ρ.dual s (ℓ H) ∈ Submodule.span K (Set.range fun _ : Unit ↦ ℓ (perm H)) :=
      FiniteDimensional.mem_span_of_iInf_ker_le_ker (by simpa using hker_le)
    rw [Set.range_const, Submodule.mem_span_singleton] at hspan
    exact hspan.imp fun _ hc ↦ hc.symm
  choose c hc using hscale
  set C : K := ∏ H ∈ S, c H ^ ρ.hyperplaneCharExponent χ H
  have hsP_scale : ρ.dual.symmetricAlgebra s P = C • P := by
    rw [symmetricAlgebra_apply, map_prod]
    have hterm : (∏ H ∈ S, SymmetricAlgebra.map K (ρ.dual s)
          (ι K _ (ℓ H) ^ ρ.hyperplaneCharExponent χ H)) =
        ∏ H ∈ S, (c H ^ ρ.hyperplaneCharExponent χ H) •
          (ι K _ (ℓ (perm H)) ^ ρ.hyperplaneCharExponent χ (perm H)) :=
      Finset.prod_congr rfl fun H _ ↦ by
        rw [map_pow, map_apply_ι, hc H, map_smul, smul_pow,
          show ρ.hyperplaneCharExponent χ (perm H) = ρ.hyperplaneCharExponent χ H from
            ρ.hyperplaneCharExponent_smulReflectingHyperplane s χ H]
    rw [hterm, Finset.prod_smul]
    exact congrArg (C • ·) (Finset.prod_equiv perm hperm_mem fun _ _ ↦ rfl)
  have hex_v₀ : ∃ v₀ ∈ H₀.val, ∀ H : {H // H ∈ S}, ℓ H.1 v₀ ≠ 0 := by
    apply Module.Dual.exists_forall_mem_ne_zero_of_forall_exists H₀.val
      (fun H : {H // H ∈ S} ↦ ℓ H.1)
    rintro ⟨H, hHS⟩; by_contra! hall
    have hle : H₀.val ≤ LinearMap.ker (ℓ H) := fun v hv ↦ LinearMap.mem_ker.mpr (hall v hv)
    have hcoatom := LinearMap.isCoatom_ker_of_surjective
      ((ℓ H₀).surjective_or_eq_zero.resolve_right (hℓ H₀))
    rw [hker H₀] at hcoatom
    have htop : LinearMap.ker (ℓ H) ≠ ⊤ := fun ht ↦ hℓ H (LinearMap.ker_eq_top.mp ht)
    exact (Finset.mem_erase.mp hHS).1
      (Subtype.ext (((hcoatom.le_iff.mp hle).resolve_left htop).symm.trans (hker H))).symm
  obtain ⟨v₀, hv₀H₀, hv₀_ne⟩ := hex_v₀
  let ev : SymmetricAlgebra K (Module.Dual K V) →ₐ[K] K :=
    SymmetricAlgebra.lift (Module.Dual.eval K V v₀)
  have hsinv_v₀ : ρ s⁻¹ v₀ = v₀ := by
    calc ρ s⁻¹ v₀ = ρ s⁻¹ (ρ s v₀) := by rw [LinearMap.mem_fixedSubmodule_iff.mp hv₀H₀]
      _ = v₀ := by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have hev_comp : ev.comp (SymmetricAlgebra.map K (ρ.dual s)) = ev := by
    apply SymmetricAlgebra.algHom_ext; apply LinearMap.ext; intro φ
    change ev (SymmetricAlgebra.map K (ρ.dual s) (ι K _ φ)) = ev (ι K _ φ)
    rw [SymmetricAlgebra.map_apply_ι]; dsimp only [ev]
    rw [SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply, Module.Dual.eval_apply,
      Module.Dual.eval_apply, dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
      hsinv_v₀]
  have hev_P : C * ev P = 1 * ev P := by
    calc C * ev P = ev (ρ.dual.symmetricAlgebra s P) := by rw [hsP_scale, map_smul, smul_eq_mul]
      _ = 1 * ev P := by rw [symmetricAlgebra_apply, ← AlgHom.comp_apply, hev_comp, one_mul]
  have hC1 : C = 1 := mul_right_cancel₀ (by
    dsimp only [P]; rw [map_prod]; refine Finset.prod_ne_zero_iff.mpr fun H hHS ↦ ?_
    rw [map_pow]; exact pow_ne_zero _ (by simpa [ev] using hv₀_ne ⟨H, hHS⟩)) hev_P
  rw [hsplit, symmetricAlgebra_apply, map_mul, ← symmetricAlgebra_apply,
    ← symmetricAlgebra_apply, hH₀_factor, hsP_scale, hC1, one_smul, smul_mul_assoc]

/-- **Stanley's free rank-one module isomorphism:** when `[CharZero K]`, `ρ` is faithful, and
`ρ.pseudoreflectionSubgroup = ⊤`, multiplication `q ↦ q * f_{χ, ℓ}` defines a
`Sym_K(V*)^G`-linear isomorphism `Sym_K(V*)^G ≃ₗ[Sym_K(V*)^G] Sym_K(V*)^χ`. -/
noncomputable def stanleySemiInvariantEquiv
    (hρ : Function.Injective ρ) (hgen : ρ.pseudoreflectionSubgroup = ⊤)
    (χ : G →* Kˣ) (ℓ : (H : ρ.reflectingHyperplanes) → Module.Dual K V)
    (hker : ∀ H, LinearMap.ker (ℓ H) = H.val) :
    ρ.dual.symmetricAlgebraInvariants ≃ₗ[ρ.dual.symmetricAlgebraInvariants]
      ρ.dual.symmetricAlgebraSemiInvariantsOver χ :=
  LinearEquiv.ofBijective
    (ρ.mulSemiInvariantLinearMap χ (ρ.stanleyHyperplaneProduct χ ℓ)
      (ρ.stanleyHyperplaneProduct_mem_semiInvariants hρ hgen χ ℓ hker))
    (ρ.mulSemiInvariantLinearMap_bijective χ (ρ.stanleyHyperplaneProduct_ne_zero χ ℓ hker)
      (ρ.stanleyHyperplaneProduct_mem_semiInvariants hρ hgen χ ℓ hker)
      fun _ hp ↦ ρ.stanleyHyperplaneProduct_dvd_of_mem_semiInvariants
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hρ χ ℓ hker hp)

/-- Coercing `ρ.stanleySemiInvariantEquiv hρ hgen χ ℓ hker q` to
`SymmetricAlgebra K (Module.Dual K V)` multiplies `q` by `ρ.stanleyHyperplaneProduct χ ℓ`. -/
@[simp, grind =]
theorem coe_stanleySemiInvariantEquiv_apply
    (hρ : Function.Injective ρ) (hgen : ρ.pseudoreflectionSubgroup = ⊤)
    (χ : G →* Kˣ) (ℓ : (H : ρ.reflectingHyperplanes) → Module.Dual K V)
    (hker : ∀ H, LinearMap.ker (ℓ H) = H.val) (q : ρ.dual.symmetricAlgebraInvariants) :
    (ρ.stanleySemiInvariantEquiv hρ hgen χ ℓ hker q : SymmetricAlgebra K (Module.Dual K V)) =
      (q : SymmetricAlgebra K (Module.Dual K V)) * ρ.stanleyHyperplaneProduct χ ℓ := (rfl)

/-- Under Stanley's hypotheses (`[CharZero K]`, faithful `ρ`, `ρ.pseudoreflectionSubgroup = ⊤`),
every `χ`-semi-invariant module `Sym_K(V*)^χ` is free over `Sym_K(V*)^G`. -/
theorem free_symmetricAlgebraSemiInvariantsOver_dual
    (hρ : Function.Injective ρ) (hgen : ρ.pseudoreflectionSubgroup = ⊤) (χ : G →* Kˣ) :
    Module.Free ρ.dual.symmetricAlgebraInvariants
      (ρ.dual.symmetricAlgebraSemiInvariantsOver χ) := by
  classical
  choose ℓ _ hker using fun H : ρ.reflectingHyperplanes ↦
    ρ.exists_dual_ker_eq_of_mem_reflectingHyperplanes H.property
  exact Module.Free.of_equiv (ρ.stanleySemiInvariantEquiv hρ hgen χ ℓ hker)

/-- Under Stanley's hypotheses (`[CharZero K]`, faithful `ρ`, `ρ.pseudoreflectionSubgroup = ⊤`),
every `χ`-semi-invariant module `Sym_K(V*)^χ` has rank `1` over `Sym_K(V*)^G`. -/
theorem finrank_symmetricAlgebraSemiInvariantsOver_dual
    (hρ : Function.Injective ρ) (hgen : ρ.pseudoreflectionSubgroup = ⊤) (χ : G →* Kˣ) :
    Module.finrank ρ.dual.symmetricAlgebraInvariants
      (ρ.dual.symmetricAlgebraSemiInvariantsOver χ) = 1 := by
  classical
  choose ℓ _ hker using fun H : ρ.reflectingHyperplanes ↦
    ρ.exists_dual_ker_eq_of_mem_reflectingHyperplanes H.property
  exact (ρ.stanleySemiInvariantEquiv hρ hgen χ ℓ hker).symm.finrank_eq.trans
    (Module.finrank_self ρ.dual.symmetricAlgebraInvariants)

/-- **Twisted Hilbert–Molien rational formula:** for homogeneous basic invariants `u_i` of degrees
`d_i` of a faithful pseudoreflection group in characteristic zero, the Hilbert series of
`Sym_K(V*)^χ` times `∏_i (1 - X ^ d_i)` equals `X ^ (∑_H a_H(χ))` in `PowerSeries K`. -/
theorem mk_finrank_dual_semiInvariants_mul_prod_one_sub_X_pow {ι : Type*} [Fintype ι]
    (hρ : Function.Injective ρ) (hgen : ρ.pseudoreflectionSubgroup = ⊤)
    (χ : G →* Kˣ) {u : ι → ρ.dual.symmetricAlgebraInvariants} {d : ι → ℕ}
    (hu : ∀ i, (u i : SymmetricAlgebra K (Module.Dual K V)) ∈
      homogeneousSubmodule K (Module.Dual K V) (d i))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) u)) :
    PowerSeries.mk (fun m ↦ (Module.finrank K
        ↥(ρ.dual.symmetricAlgebraSemiInvariants χ ⊓
          homogeneousSubmodule K (Module.Dual K V) m) : K)) *
      ∏ i, (1 - PowerSeries.X ^ d i) =
        PowerSeries.X ^ (∑ H : ρ.reflectingHyperplanes, ρ.hyperplaneCharExponent χ H) := by
  classical
  choose ℓ _ hker using fun H : ρ.reflectingHyperplanes ↦
    ρ.exists_dual_ker_eq_of_mem_reflectingHyperplanes H.property
  let M := Module.Dual K V; let A := SymmetricAlgebra K M; let Hsub := homogeneousSubmodule K M
  let Inv := Subalgebra.toSubmodule ρ.dual.symmetricAlgebraInvariants
  let Semi := ρ.dual.symmetricAlgebraSemiInvariants χ; set F := ρ.stanleyHyperplaneProduct χ ℓ
  set D := ∑ H : ρ.reflectingHyperplanes, ρ.hyperplaneCharExponent χ H
  have hF_ne := ρ.stanleyHyperplaneProduct_ne_zero χ ℓ hker
  have hF_hom : F ∈ Hsub D := ρ.stanleyHyperplaneProduct_mem_homogeneousSubmodule χ ℓ
  have hF_mem : F ∈ Semi := ρ.stanleyHyperplaneProduct_mem_semiInvariants hρ hgen χ ℓ hker
  have hshift : PowerSeries.mk (fun m ↦ (Module.finrank K ↥(Semi ⊓ Hsub m) : K)) =
      PowerSeries.X ^ D *
        PowerSeries.mk (fun k ↦ (Module.finrank K ↥(Inv ⊓ Hsub k) : K)) := by
    ext m; rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    split_ifs with hDm
    · rw [PowerSeries.coeff_mk]; refine congrArg Nat.cast ?_
      let φ : ↥(Inv ⊓ Hsub (m - D)) →ₗ[K] ↥(Semi ⊓ Hsub m) :=
        { toFun := fun q ↦ ⟨q.1 * F,
            ⟨ρ.dual.mul_mem_symmetricAlgebraSemiInvariants_of_mem_invariants q.2.1 hF_mem, by
              have hmem := SetLike.GradedMul.mul_mem q.2.2 hF_hom
              rwa [Nat.sub_add_cancel hDm] at hmem⟩⟩
          map_add' := fun q₁ q₂ ↦ Subtype.ext (add_mul q₁.1 q₂.1 F)
          map_smul' := fun c q ↦ Subtype.ext (smul_mul_assoc c q.1 F) }
      refine (LinearEquiv.ofBijective φ ⟨fun q₁ q₂ hq ↦ Subtype.ext <|
          mul_right_cancel₀ hF_ne (congrArg Subtype.val hq), fun p ↦ ?_⟩).symm.finrank_eq
      have hp_over : p.1 ∈ ρ.dual.symmetricAlgebraSemiInvariantsOver χ :=
        (ρ.dual.mem_symmetricAlgebraSemiInvariantsOver χ p.1).mpr
          ((ρ.dual.mem_symmetricAlgebraSemiInvariants χ p.1).mp p.2.1)
      obtain ⟨q, hq⟩ :=
        (ρ.stanleySemiInvariantEquiv hρ hgen χ ℓ hker).surjective ⟨p.1, hp_over⟩
      have hqF : (q : A) * F = p.1 := by
        rw [← ρ.coe_stanleySemiInvariantEquiv_apply hρ hgen χ ℓ hker q, hq]
      have hFq_hom : F * (q : A) ∈ Hsub (D + (m - D)) := by
        rw [mul_comm, hqF, Nat.add_sub_of_le hDm]; exact p.2.2
      have hq_hom : (q : A) ∈ Hsub (m - D) :=
        TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_isLeftRegular Hsub hF_hom
          (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hF_ne) hFq_hom
      exact ⟨⟨q.1, ⟨q.2, hq_hom⟩⟩, Subtype.ext hqF⟩
    · have hzero (p : ↥(Semi ⊓ Hsub m)) : p.1 = 0 := by
        obtain ⟨q, hq⟩ :=
          ρ.stanleyHyperplaneProduct_dvd_of_mem_semiInvariants
            (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hρ χ ℓ hker p.2.1
        have hq0 : DirectSum.decomposeLinearEquiv Hsub q = 0 := by
          ext k : 1; apply Subtype.ext; change (DirectSum.decompose Hsub q k : A) = 0
          have hmc := DirectSum.coe_decompose_mul_add_of_left_mem Hsub hF_hom (b := q) (j := k)
          have hFq0 : (DirectSum.decompose Hsub (F * q) (D + k) : A) = 0 := by
            rw [← hq]; exact DirectSum.decompose_of_mem_ne Hsub p.2.2 (by omega)
          rw [hFq0] at hmc; exact (mul_eq_zero.mp hmc.symm).resolve_left hF_ne
        rw [hq, (DirectSum.decomposeLinearEquiv _).map_eq_zero_iff.mp hq0, mul_zero]
      have : Subsingleton ↥(Semi ⊓ Hsub m) :=
        ⟨fun p₁ p₂ ↦ Subtype.ext ((hzero p₁).trans (hzero p₂).symm)⟩
      rw [Module.finrank_eq_zero_of_subsingleton K _, Nat.cast_zero]
  rw [hshift, mul_assoc,
    ρ.dual.mk_finrank_symmetricAlgebraInvariants_inf_homogeneousSubmodule_mul_prod_one_sub_X_pow
      K hu hbij, mul_one]

/-- **Steinberg's determinant semi-invariant theorem (hyperplane product form):** for
`χ = det ∘ ρ`, multiplication by `∏_H ι(ℓ_H) ^ (|I_H| - 1)` is a `Sym_K(V*)^G`-linear
isomorphism `Sym_K(V*)^G ≃ₗ[Sym_K(V*)^G] Sym_K(V*)^{det ∘ ρ}`. -/
noncomputable def steinbergDetSemiInvariantEquiv
    (hρ : Function.Injective ρ) (hgen : ρ.pseudoreflectionSubgroup = ⊤)
    (ℓ : (H : ρ.reflectingHyperplanes) → Module.Dual K V)
    (hker : ∀ H, LinearMap.ker (ℓ H) = H.val) :
    ρ.dual.symmetricAlgebraInvariants ≃ₗ[ρ.dual.symmetricAlgebraInvariants]
      ρ.dual.symmetricAlgebraSemiInvariantsOver ρ.detChar :=
  ρ.stanleySemiInvariantEquiv hρ hgen ρ.detChar ℓ hker

/-- Coercing `ρ.steinbergDetSemiInvariantEquiv hρ hgen ℓ hker q` to
`SymmetricAlgebra K (Module.Dual K V)` multiplies `q` by `∏_H ι(ℓ_H) ^ (|I_H| - 1)`. -/
@[simp, grind =]
theorem coe_steinbergDetSemiInvariantEquiv_apply
    (hρ : Function.Injective ρ) (hgen : ρ.pseudoreflectionSubgroup = ⊤)
    (ℓ : (H : ρ.reflectingHyperplanes) → Module.Dual K V)
    (hker : ∀ H, LinearMap.ker (ℓ H) = H.val) (q : ρ.dual.symmetricAlgebraInvariants) :
    (ρ.steinbergDetSemiInvariantEquiv hρ hgen ℓ hker q : SymmetricAlgebra K (Module.Dual K V)) =
      (q : SymmetricAlgebra K (Module.Dual K V)) *
        ∏ H : ρ.reflectingHyperplanes,
          ι K (Module.Dual K V) (ℓ H) ^ (Nat.card (ρ.hyperplaneStabilizer H) - 1) := by
  rw [steinbergDetSemiInvariantEquiv, coe_stanleySemiInvariantEquiv_apply,
    ρ.stanleyHyperplaneProduct_detChar (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hρ ℓ]

/-- **Steinberg's determinant semi-invariant theorem (Jacobian form):** for any basis `b` of `V*`
and homogeneous basic invariants `u` of `Sym_K(V*)^G`, multiplication by
`jacobian b (fun i ↦ u i)` gives `Sym_K(V*)^G ≃ₗ[Sym_K(V*)^G] Sym_K(V*)^{det ∘ ρ}`. -/
noncomputable def steinbergJacobianSemiInvariantEquiv {n : Type*} [Fintype n] [DecidableEq n]
    (hρ : Function.Injective ρ) (b : Module.Basis n K (Module.Dual K V))
    {u : n → ρ.dual.symmetricAlgebraInvariants} {d : n → ℕ}
    (hu : ∀ i, (u i : SymmetricAlgebra K (Module.Dual K V)) ∈
      homogeneousSubmodule K (Module.Dual K V) (d i))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) u)) :
    ρ.dual.symmetricAlgebraInvariants ≃ₗ[ρ.dual.symmetricAlgebraInvariants]
      ρ.dual.symmetricAlgebraSemiInvariantsOver ρ.detChar := by
  let J := jacobian b fun i ↦ (u i : SymmetricAlgebra K (Module.Dual K V))
  have hJ_ne : J ≠ 0 := ρ.dual.jacobian_ne_zero_of_surjective_aeval b hbij.2
  have hJ_mem : J ∈ ρ.dual.symmetricAlgebraSemiInvariants ρ.detChar := by
    rw [mem_symmetricAlgebraSemiInvariants]; intro g
    rw [ρ.dual_symmetricAlgebra_apply_jacobian b (fun i ↦ (u i).2) g, Algebra.smul_def,
      coe_detChar_apply]
  have hJ_dvd :
      ∀ p ∈ ρ.dual.symmetricAlgebraSemiInvariants ρ.detChar, J ∣ p := by
    classical
    choose ℓ _ hker using fun H : ρ.reflectingHyperplanes ↦
      ρ.exists_dual_ker_eq_of_mem_reflectingHyperplanes H.property
    obtain ⟨c, hc0, hJ_eq⟩ :=
      ρ.exists_jacobian_eq_algebraMap_mul_prod_dual_inertia_sub_one hρ b ℓ hker hu hbij
    have hG : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hprod_eq : (∏ H : ρ.reflectingHyperplanes, ι K _ (ℓ H) ^
          (Nat.card ((let _ := ρ.dual.symmetricAlgebraMulSemiringAction
            (Ideal.span {ι K (Module.Dual K V) (ℓ H)}).inertia G)) - 1)) =
        ρ.stanleyHyperplaneProduct ρ.detChar ℓ := by
      rw [ρ.stanleyHyperplaneProduct_detChar hG hρ ℓ]
      refine Finset.prod_congr rfl fun H _ ↦ congrArg (ι K _ (ℓ H) ^ ·) ?_
      let _ := ρ.dual.symmetricAlgebraMulSemiringAction
      rw [ρ.hyperplaneStabilizer_eq_dual_inertia H (hker H)]
    intro p hp
    obtain ⟨q, hq⟩ :=
      ρ.stanleyHyperplaneProduct_dvd_of_mem_semiInvariants hG hρ ρ.detChar ℓ hker hp
    refine ⟨algebraMap K _ c⁻¹ * q, ?_⟩
    rw [hq, show J = algebraMap K _ c * ρ.stanleyHyperplaneProduct ρ.detChar ℓ by
        simpa only [J, hprod_eq] using hJ_eq, mul_assoc,
      mul_left_comm (ρ.stanleyHyperplaneProduct ρ.detChar ℓ),
      ← mul_assoc (algebraMap K _ c), ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  exact LinearEquiv.ofBijective (ρ.mulSemiInvariantLinearMap ρ.detChar J hJ_mem)
    (ρ.mulSemiInvariantLinearMap_bijective ρ.detChar hJ_ne hJ_mem hJ_dvd)

/-- Coercing `ρ.steinbergJacobianSemiInvariantEquiv hρ b hu hbij q` to
`SymmetricAlgebra K (Module.Dual K V)` multiplies `q` by `jacobian b (fun i ↦ u i)`. -/
@[simp, grind =]
theorem coe_steinbergJacobianSemiInvariantEquiv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (hρ : Function.Injective ρ) (b : Module.Basis n K (Module.Dual K V))
    {u : n → ρ.dual.symmetricAlgebraInvariants} {d : n → ℕ}
    (hu : ∀ i, (u i : SymmetricAlgebra K (Module.Dual K V)) ∈
      homogeneousSubmodule K (Module.Dual K V) (d i))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := K) u))
    (q : ρ.dual.symmetricAlgebraInvariants) :
    (ρ.steinbergJacobianSemiInvariantEquiv hρ b hu hbij q :
        SymmetricAlgebra K (Module.Dual K V)) =
      (q : SymmetricAlgebra K (Module.Dual K V)) *
        jacobian b fun i ↦ (u i : SymmetricAlgebra K (Module.Dual K V)) := (rfl)

end StanleyMain

/-! ### 4. Counterexample Witness Without Pseudoreflection Generation (`-I_2` on `ℚ × ℚ`) -/

section NonPseudoreflectionWitness

/-- Faithful `Multiplicative (ZMod 2)`-action on `ℚ × ℚ` acting by `-id` at `ofAdd 1`. -/
def zmodTwoNegPlaneRat : Representation ℚ (Multiplicative (ZMod 2)) (ℚ × ℚ) where
  toFun g := if g.toAdd = 0 then LinearMap.id else -LinearMap.id
  map_one' := rfl
  map_mul' g h := LinearMap.ext fun v ↦ by
    change (if (g * h).toAdd = 0 then LinearMap.id else -LinearMap.id) v =
      (if g.toAdd = 0 then LinearMap.id else -LinearMap.id)
        ((if h.toAdd = 0 then LinearMap.id else -LinearMap.id) v)
    rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      rcases h.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      simp [toAdd_mul, CharTwo.add_self_eq_zero (1 : ZMod 2)]

/-- Defining operator formula for `Representation.zmodTwoNegPlaneRat`. -/
theorem zmodTwoNegPlaneRat_def (g : Multiplicative (ZMod 2)) :
    zmodTwoNegPlaneRat g = if g.toAdd = 0 then LinearMap.id else -LinearMap.id := (rfl)

/-- At `Multiplicative.ofAdd 0`, `zmodTwoNegPlaneRat` acts as the identity on `ℚ × ℚ`. -/
@[grind =] theorem zmodTwoNegPlaneRat_ofAdd_zero_apply (v : ℚ × ℚ) :
    zmodTwoNegPlaneRat (Multiplicative.ofAdd (0 : ZMod 2)) v = v := (rfl)

/-- At `Multiplicative.ofAdd 1`, `zmodTwoNegPlaneRat` negates vectors in `ℚ × ℚ`. -/
@[simp, grind =] theorem zmodTwoNegPlaneRat_ofAdd_one_apply (v : ℚ × ℚ) :
    zmodTwoNegPlaneRat (Multiplicative.ofAdd (1 : ZMod 2)) v = -v := by simp [zmodTwoNegPlaneRat]

/-- `zmodTwoNegPlaneRat` is faithful on `ℚ × ℚ`. -/
theorem zmodTwoNegPlaneRat_injective : Function.Injective zmodTwoNegPlaneRat := by
  have h01 : zmodTwoNegPlaneRat 1 ≠ zmodTwoNegPlaneRat (Multiplicative.ofAdd 1) := fun h ↦ by
    have hfst := congrArg Prod.fst (LinearMap.congr_fun h (1, 0))
    rw [map_one, one_apply_eq_self, zmodTwoNegPlaneRat_ofAdd_one_apply] at hfst; norm_num at hfst
  intro g h hgh
  rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
    rcases h.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
    first | rfl | exact (h01 hgh).elim | exact (h01 hgh.symm).elim

/-- `-I_2` on `ℚ × ℚ` has no pseudoreflections (`reflectingHyperplanes` is empty). -/
theorem isEmpty_reflectingHyperplanes_zmodTwoNegPlaneRat :
    IsEmpty zmodTwoNegPlaneRat.reflectingHyperplanes := by
  refine ⟨fun ⟨H, hH⟩ ↦ ?_⟩
  obtain ⟨g, hcodim, _⟩ := zmodTwoNegPlaneRat.mem_reflectingHyperplanes.mp hH
  rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
  · exact zmodTwoNegPlaneRat.ne_one_of_finrank_quotient_fixedSubmodule_eq_one hcodim rfl
  · have hbot : (zmodTwoNegPlaneRat (Multiplicative.ofAdd 1)).fixedSubmodule = ⊥ := by
      ext v; simp only [LinearMap.mem_fixedSubmodule_iff, zmodTwoNegPlaneRat_ofAdd_one_apply,
        Submodule.mem_bot, Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero]
      constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hbot, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq,
      Module.finrank_prod, Module.finrank_self] at hcodim; omega

/-- Stanley's hyperplane product for `zmodTwoNegPlaneRat` equals `1`. -/
@[simp, grind =]
theorem stanleyHyperplaneProduct_zmodTwoNegPlaneRat (χ : Multiplicative (ZMod 2) →* ℚˣ)
    (ℓ : (H : zmodTwoNegPlaneRat.reflectingHyperplanes) → Module.Dual ℚ (ℚ × ℚ)) :
    zmodTwoNegPlaneRat.stanleyHyperplaneProduct χ ℓ = 1 := by
  classical
  have := isEmpty_reflectingHyperplanes_zmodTwoNegPlaneRat
  dsimp only [stanleyHyperplaneProduct]; simp

/-- `1` is not a `TauCeti.cyclicTwoSign ℚˣ`-semi-invariant of `zmodTwoNegPlaneRat.dual`. -/
theorem one_not_mem_zmodTwoNegPlaneRat_dual_semiInvariants :
    (1 : SymmetricAlgebra ℚ (Module.Dual ℚ (ℚ × ℚ))) ∉
      zmodTwoNegPlaneRat.dual.symmetricAlgebraSemiInvariants (TauCeti.cyclicTwoSign ℚˣ) := by
  rw [← map_one (algebraMap ℚ (SymmetricAlgebra ℚ (Module.Dual ℚ (ℚ × ℚ)))),
    algebraMap_mem_symmetricAlgebraSemiInvariants_iff]
  intro h; have h1 := h (Multiplicative.ofAdd (1 : ZMod 2))
  simp only [TauCeti.cyclicTwoSign_ofAdd_one, Units.val_neg, Units.val_one] at h1; norm_num at h1

/-- **Failure of rank-one generation without pseudoreflection generation:** no single element spans
`zmodTwoNegPlaneRat.dual.symmetricAlgebraSemiInvariantsOver (TauCeti.cyclicTwoSign ℚˣ)` over
`zmodTwoNegPlaneRat.dual.symmetricAlgebraInvariants`. -/
theorem not_exists_span_singleton_eq_top_zmodTwoNegPlaneRat_semiInvariantsOver :
    ¬ ∃ h : zmodTwoNegPlaneRat.dual.symmetricAlgebraSemiInvariantsOver (TauCeti.cyclicTwoSign ℚˣ),
      Submodule.span zmodTwoNegPlaneRat.dual.symmetricAlgebraInvariants {h} = ⊤ := by
  rintro ⟨h, hspan⟩
  let M := Module.Dual ℚ (ℚ × ℚ)
  let A := SymmetricAlgebra ℚ M; let Hsub := homogeneousSubmodule ℚ M
  have hdual_one (φ : M) : zmodTwoNegPlaneRat.dual (Multiplicative.ofAdd (1 : ZMod 2)) φ = -φ :=
    LinearMap.ext fun v ↦ by
      have hinv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) := by
        decide
      rw [dual_apply, hinv, Module.Dual.transpose_apply, LinearMap.comp_apply,
        zmodTwoNegPlaneRat_ofAdd_one_apply, map_neg, LinearMap.neg_apply]
  have hι_mem (φ : M) :
      ι ℚ M φ ∈
        zmodTwoNegPlaneRat.dual.symmetricAlgebraSemiInvariantsOver (TauCeti.cyclicTwoSign ℚˣ) := by
    rw [mem_symmetricAlgebraSemiInvariantsOver, ← mem_symmetricAlgebraSemiInvariants,
      ι_mem_symmetricAlgebraSemiInvariants_iff]
    intro g; rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
    · rw [map_one, one_apply_eq_self, map_one, Units.val_one, one_smul]
    · rw [hdual_one, TauCeti.cyclicTwoSign_ofAdd_one, Units.val_neg, Units.val_one, neg_one_smul]
  have hinv_deg1_zero (a : zmodTwoNegPlaneRat.dual.symmetricAlgebraInvariants) :
      (DirectSum.decompose Hsub (a : A) 1 : A) = 0 := by
    have ha1_mem := zmodTwoNegPlaneRat.dual.isHomogeneous_symmetricAlgebraInvariants 1 a.2
    set a₁ := DirectSum.decompose Hsub (a : A) 1
    have hφ := ι_homogeneousSubmoduleOneEquiv_apply ℚ M a₁
    have hfix := (zmodTwoNegPlaneRat.dual.mem_symmetricAlgebraInvariants a₁.1).mp ha1_mem
      (Multiplicative.ofAdd (1 : ZMod 2))
    rw [← hφ, symmetricAlgebra_ι, hdual_one] at hfix
    have hφ0 : homogeneousSubmoduleOneEquiv ℚ M a₁ = 0 := LinearMap.ext fun v ↦ by
      have hv := LinearMap.congr_fun (ι_injective ℚ M hfix) v
      rw [LinearMap.neg_apply] at hv; change homogeneousSubmoduleOneEquiv ℚ M a₁ v = 0; linarith
    rw [← hφ, hφ0, map_zero]
  have hh_deg0_zero : (DirectSum.decompose Hsub (h : A) 0 : A) = 0 := by
    have hh_mem : (h : A) ∈
        zmodTwoNegPlaneRat.dual.symmetricAlgebraSemiInvariants (TauCeti.cyclicTwoSign ℚˣ) :=
      (zmodTwoNegPlaneRat.dual.mem_symmetricAlgebraSemiInvariants _ _).mpr
        ((zmodTwoNegPlaneRat.dual.mem_symmetricAlgebraSemiInvariantsOver _ _).mp h.2)
    have hh0_mem := zmodTwoNegPlaneRat.dual.isHomogeneous_symmetricAlgebraSemiInvariants
      (TauCeti.cyclicTwoSign ℚˣ) 0 hh_mem
    set h₀ := DirectSum.decompose Hsub (h : A) 0
    have hc := algebraMap_homogeneousSubmoduleZeroEquiv_apply ℚ M h₀
    rw [← hc, algebraMap_mem_symmetricAlgebraSemiInvariants_iff] at hh0_mem
    have h1 := hh0_mem (Multiplicative.ofAdd (1 : ZMod 2))
    simp only [TauCeti.cyclicTwoSign_ofAdd_one, Units.val_neg, Units.val_one] at h1
    rw [← hc, show homogeneousSubmoduleZeroEquiv ℚ M h₀ = 0 by linarith, map_zero]
  set h₁ := DirectSum.decompose Hsub (h : A) 1
  let φ₀ : M := homogeneousSubmoduleOneEquiv ℚ M h₁
  have hcollinear (ψ : M) : ∃ r : ℚ, ψ = r • φ₀ := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (show (⟨ι ℚ M ψ, hι_mem ψ⟩ :
        zmodTwoNegPlaneRat.dual.symmetricAlgebraSemiInvariantsOver
          (TauCeti.cyclicTwoSign ℚˣ)) ∈ _ by
      rw [hspan]; exact Submodule.mem_top)
    have ha_val : (a : A) * (h : A) = ι ℚ M ψ := congrArg Subtype.val ha
    set a₀ := DirectSum.decompose Hsub (a : A) 0; let r : ℚ := homogeneousSubmoduleZeroEquiv ℚ M a₀
    have hcomp : (DirectSum.decompose Hsub ((a : A) * (h : A)) 1 : A) = r • (h₁ : A) := by
      rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal,
        show (Finset.antidiagonal (1 : ℕ)) = {(0, 1), (1, 0)} by decide,
        Finset.sum_pair (by decide : ((0 : ℕ), (1 : ℕ)) ≠ (1, 0))]
      dsimp only; rw [hinv_deg1_zero a, hh_deg0_zero, mul_zero, add_zero,
        ← algebraMap_homogeneousSubmoduleZeroEquiv_apply ℚ M a₀,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [ha_val, DirectSum.decompose_of_mem_same _ (ι_mem_homogeneousSubmodule ℚ M ψ),
      ← ι_homogeneousSubmoduleOneEquiv_apply ℚ M h₁, ← map_smul] at hcomp
    exact ⟨r, ι_injective ℚ M hcomp⟩
  obtain ⟨r₁, hr₁⟩ := hcollinear (LinearMap.fst ℚ ℚ ℚ)
  obtain ⟨r₂, hr₂⟩ := hcollinear (LinearMap.snd ℚ ℚ ℚ)
  have h10_fst : (1 : ℚ) = r₁ * φ₀ (1, 0) := by
    have hev := LinearMap.congr_fun hr₁ (1, 0)
    rwa [LinearMap.fst_apply, LinearMap.smul_apply, smul_eq_mul] at hev
  have h01_fst : (0 : ℚ) = r₁ * φ₀ (0, 1) := by
    have hev := LinearMap.congr_fun hr₁ (0, 1)
    rwa [LinearMap.fst_apply, LinearMap.smul_apply, smul_eq_mul] at hev
  have h01_snd : (1 : ℚ) = r₂ * φ₀ (0, 1) := by
    have hev := LinearMap.congr_fun hr₂ (0, 1)
    rwa [LinearMap.snd_apply, LinearMap.smul_apply, smul_eq_mul] at hev
  have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h10_fst; norm_num at h10_fst
  rw [(mul_eq_zero.mp h01_fst.symm).resolve_left hr₁_ne, mul_zero] at h01_snd; norm_num at h01_snd

end NonPseudoreflectionWitness
end Representation
end

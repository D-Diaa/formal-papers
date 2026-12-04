module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Quadratic Galois Surjections, Schreier Index-Two Extensions, and Base Change

This module develops the group-extension and Galois-theoretic foundations underlying Clozel,
Harris, and Taylor (*Automorphy for some $\ell$-adic lifts of automorphic mod $\ell$
representations*, Publ. Math. Inst. Hautes Études Sci. 108 (2008), §2.1) and Barnet-Lamb, Gee,
Geraghty, and Taylor (*Potential automorphy and change of weight*, Ann. of Math. 179 (2014), §2.1)
for extending Galois representations from $\Gamma_E = \ker(\varepsilon)$ across a quadratic
extension $E / F^+$:

* `QuadraticCharPair Γ`: a group $\Gamma$ equipped with a quadratic character
  `signHom : Γ →* Multiplicative (ZMod 2)` and a chosen odd coset representative `conjElem : Γ`
  mapping to `Multiplicative.ofAdd 1`, with index-two normal subgroup `kerSubgroup`, conjugation
  automorphism `conjAut`, and unique left/right coset factorizations.
* `IsCompatibleIndexTwoLift` and `indexTwoLiftHom`: the Schreier index-two extension criterion and
  explicit universal lifting homomorphism `r : Γ →* H` extending `r₀ : P.kerSubgroup →* H` with
  `r P.conjElem = h_c`, together with unique-existence equivalences, component-map compatibility,
  and injectivity characterizations.
* `QuadraticCharPair.pullback`: linearly disjoint base change along `res : Γ' →* Γ`, tower
  functoriality, and base-change commutation for `indexTwoLiftHom`.
* Genuine field-automorphism and finite-group realizations: `(ℂ ≃ₐ[ℝ] ℂ) ≃* Multiplicative (ZMod 2)`
  producing `complexQuadraticCharPair`, non-abelian dihedral pairs `dihedralReflectionPair`,
  non-split cyclic order-four `zmodFourQuadraticCharPair` with `conjElem ^ 2 ≠ 1`, and faithful
  two-dimensional lifts into `Matrix.GeneralLinearGroup (Fin 2) ℚ` and `ℂ`.
* Sharpness obstructions (`not_exists_lift_of_sq_ne`, `not_exists_lift_of_conj_ne`, and
  `not_surjective_signHom_comp_kerSubgroup_subtype`).

## Source correspondence

Corresponds to companion section `\label{sec:qgl-main}` in `QuadraticGaloisLift.tex`:
* `\label{def:qgl-pair}`, `\label{prop:qgl-coset-index}`, `\label{lem:qgl-unique-cosets}`:
  `QuadraticCharPair`, `QuadraticCharPair.kerSubgroup`, `QuadraticCharPair.conjAut`, and cosets.
* `\label{def:qgl-schreier-compat}`, `\label{thm:qgl-schreier-extension}`,
  `\label{prop:qgl-component-inj}`: `IsCompatibleIndexTwoLift` and `indexTwoLiftHom`.
* `\label{def:qgl-pullback}`, `\label{thm:qgl-base-change}`: `QuadraticCharPair.pullback`.
* `\label{thm:qgl-complex-gal}`, `\label{prop:qgl-dihedral-cyclic}`, `\label{thm:qgl-gl2-lifts}`,
  `\label{thm:qgl-sharpness}`: Galois, dihedral, $\mathrm{GL}_2$, and sharpness realizations.

All declarations in this module are proved unconditionally under standard Lean axioms.
-/

@[expose] public section

namespace GaloisRepresentations.DisconnectedPolarizedGroup.QuadraticGaloisLift

/-!
## Multiplicative Parity Helpers on `Multiplicative (ZMod 2)`
-/

/-- Every element of `Multiplicative (ZMod 2)` equals `1` or `Multiplicative.ofAdd 1`. -/
theorem mulZModTwo_eq_one_or_ofAdd_one (u : Multiplicative (ZMod 2)) :
    u = 1 ∨ u = Multiplicative.ofAdd 1 := by
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
    intro x
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hx (Multiplicative.toAdd u) with h0 | h1
  · exact Or.inl (Multiplicative.toAdd.injective h0)
  · exact Or.inr (Multiplicative.toAdd.injective h1)

/-- The generator `Multiplicative.ofAdd 1` of `Multiplicative (ZMod 2)` is distinct from `1`. -/
theorem ofAdd_one_ne_one : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
  intro h
  exact one_ne_zero (congrArg Multiplicative.toAdd h)

/-- Multiplying `Multiplicative.ofAdd 1` by itself in `Multiplicative (ZMod 2)` yields `1`. -/
theorem ofAdd_one_mul_self :
    (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
  rw [← ofAdd_add]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11]
  rfl

/-- In `Multiplicative (ZMod 2)`, `u ≠ 1` holds iff `u = Multiplicative.ofAdd 1`. -/
theorem mulZModTwo_ne_one_iff (u : Multiplicative (ZMod 2)) :
    u ≠ 1 ↔ u = Multiplicative.ofAdd 1 := by
  constructor
  · intro hu
    rcases mulZModTwo_eq_one_or_ofAdd_one u with rfl | rfl
    · exact absurd rfl hu
    · rfl
  · rintro rfl
    exact ofAdd_one_ne_one

/-!
## Quadratic Galois Surjections and Index-Two Coset Decomposition
-/

/-- A group `Γ` equipped with a quadratic character `signHom : Γ →* Multiplicative (ZMod 2)` and a
chosen odd coset representative `conjElem : Γ` mapping to `Multiplicative.ofAdd 1`, modeling
$(\Gamma_{F^+}, \varepsilon_{E/F^+}, c)$ for a quadratic extension $E / F^+$. -/
@[ext]
structure QuadraticCharPair (Γ : Type*) [Group Γ] where
  /-- The quadratic character mapping `Γ` onto `Multiplicative (ZMod 2)`. -/
  signHom : Γ →* Multiplicative (ZMod 2)
  /-- Chosen non-trivial coset representative (complex conjugation) in `Γ`. -/
  conjElem : Γ
  /-- Witness that `conjElem` maps to the non-trivial element `Multiplicative.ofAdd 1`. -/
  signHom_conjElem : signHom conjElem = Multiplicative.ofAdd 1

namespace QuadraticCharPair

section CosetStructure

variable {Γ : Type*} [Group Γ]

/-- The index-two normal kernel subgroup `kerSubgroup := P.signHom.ker` modeling $\Gamma_E$. -/
def kerSubgroup (P : QuadraticCharPair Γ) : Subgroup Γ :=
  P.signHom.ker

/-- Membership in `P.kerSubgroup` holds iff `P.signHom γ = 1`. -/
@[scoped simp]
theorem mem_kerSubgroup_iff (P : QuadraticCharPair Γ) (γ : Γ) :
    γ ∈ P.kerSubgroup ↔ P.signHom γ = 1 :=
  Iff.rfl

/-- Normality of `P.kerSubgroup` inside `Γ` as the kernel of `P.signHom`. -/
scoped instance kerSubgroupNormal (P : QuadraticCharPair Γ) : P.kerSubgroup.Normal :=
  P.signHom.normal_ker

/-- Surjectivity of the quadratic character `P.signHom : Γ →* Multiplicative (ZMod 2)`. -/
theorem signHom_surjective (P : QuadraticCharPair Γ) : Function.Surjective P.signHom := by
  intro u
  rcases mulZModTwo_eq_one_or_ofAdd_one u with rfl | rfl
  · exact ⟨1, P.signHom.map_one⟩
  · exact ⟨P.conjElem, P.signHom_conjElem⟩

/-- Every `γ : Γ` maps under `P.signHom` to `1` or `Multiplicative.ofAdd 1`. -/
theorem signHom_eq_one_or_ofAdd_one (P : QuadraticCharPair Γ) (γ : Γ) :
    P.signHom γ = 1 ∨ P.signHom γ = Multiplicative.ofAdd 1 :=
  mulZModTwo_eq_one_or_ofAdd_one (P.signHom γ)

/-- Non-membership in `P.kerSubgroup` holds iff `P.signHom γ = Multiplicative.ofAdd 1`. -/
theorem notMem_kerSubgroup_iff (P : QuadraticCharPair Γ) (γ : Γ) :
    γ ∉ P.kerSubgroup ↔ P.signHom γ = Multiplicative.ofAdd 1 := by
  rw [mem_kerSubgroup_iff]
  exact mulZModTwo_ne_one_iff (P.signHom γ)

/-- The chosen odd coset representative `P.conjElem` lies outside `P.kerSubgroup`. -/
theorem conjElem_notMem_kerSubgroup (P : QuadraticCharPair Γ) : P.conjElem ∉ P.kerSubgroup := by
  rw [notMem_kerSubgroup_iff]
  exact P.signHom_conjElem

/-- The chosen odd coset representative `P.conjElem` is non-trivial (`≠ 1`). -/
theorem conjElem_ne_one (P : QuadraticCharPair Γ) : P.conjElem ≠ 1 := by
  intro h
  exact P.conjElem_notMem_kerSubgroup (h ▸ P.kerSubgroup.one_mem)

/-- The inverse `P.conjElem⁻¹` also maps to `Multiplicative.ofAdd 1` under `P.signHom`. -/
theorem signHom_conjElem_inv (P : QuadraticCharPair Γ) :
    P.signHom P.conjElem⁻¹ = Multiplicative.ofAdd 1 := by
  rw [map_inv, P.signHom_conjElem]
  exact inv_eq_of_mul_eq_one_right ofAdd_one_mul_self

/-- The product `P.conjElem * P.conjElem` belongs to `P.kerSubgroup`. -/
theorem conjElem_mul_self_mem (P : QuadraticCharPair Γ) :
    P.conjElem * P.conjElem ∈ P.kerSubgroup := by
  rw [mem_kerSubgroup_iff, map_mul, P.signHom_conjElem]
  exact ofAdd_one_mul_self

/-- The square `P.conjElem ^ 2` belongs to `P.kerSubgroup`. -/
theorem conjElem_sq_mem (P : QuadraticCharPair Γ) : P.conjElem ^ 2 ∈ P.kerSubgroup := by
  rw [sq]
  exact P.conjElem_mul_self_mem

/-- The canonical square element `⟨P.conjElem ^ 2, P.conjElem_sq_mem⟩` in `P.kerSubgroup`. -/
def conjSqElem (P : QuadraticCharPair Γ) : P.kerSubgroup :=
  ⟨P.conjElem ^ 2, P.conjElem_sq_mem⟩

/-- Coercion of `P.conjSqElem` to `Γ` is `P.conjElem ^ 2`. -/
@[scoped simp]
theorem conjSqElem_coe (P : QuadraticCharPair Γ) : (P.conjSqElem : Γ) = P.conjElem ^ 2 :=
  rfl

/-- Right-multiplying an odd element `γ` by `P.conjElem⁻¹` lands in `P.kerSubgroup`. -/
theorem mul_conjElem_inv_mem_of_signHom_eq (P : QuadraticCharPair Γ) {γ : Γ}
    (hγ : P.signHom γ = Multiplicative.ofAdd 1) : γ * P.conjElem⁻¹ ∈ P.kerSubgroup := by
  rw [mem_kerSubgroup_iff, map_mul, hγ, P.signHom_conjElem_inv]
  exact ofAdd_one_mul_self

/-- Left-multiplying an odd element `γ` by `P.conjElem⁻¹` lands in `P.kerSubgroup`. -/
theorem conjElem_inv_mul_mem_of_signHom_eq (P : QuadraticCharPair Γ) {γ : Γ}
    (hγ : P.signHom γ = Multiplicative.ofAdd 1) : P.conjElem⁻¹ * γ ∈ P.kerSubgroup := by
  rw [mem_kerSubgroup_iff, map_mul, P.signHom_conjElem_inv, hγ]
  exact ofAdd_one_mul_self

/-- The product of any two elements outside `P.kerSubgroup` belongs to `P.kerSubgroup`. -/
theorem mul_mem_kerSubgroup_of_notMem (P : QuadraticCharPair Γ) {γ₁ γ₂ : Γ}
    (h₁ : γ₁ ∉ P.kerSubgroup) (h₂ : γ₂ ∉ P.kerSubgroup) : γ₁ * γ₂ ∈ P.kerSubgroup := by
  rw [notMem_kerSubgroup_iff] at h₁ h₂
  rw [mem_kerSubgroup_iff, map_mul, h₁, h₂]
  exact ofAdd_one_mul_self

/-!
### Conjugation Automorphism and Unique Coset Factorizations
-/

/-- Group automorphism `δ ↦ c * δ * c⁻¹` of `P.kerSubgroup` induced by `P.conjElem`. -/
def conjAut (P : QuadraticCharPair Γ) : P.kerSubgroup ≃* P.kerSubgroup where
  toFun δ := ⟨P.conjElem * δ.1 * P.conjElem⁻¹, P.signHom.normal_ker.conj_mem δ.1 δ.2 P.conjElem⟩
  invFun δ := ⟨P.conjElem⁻¹ * δ.1 * P.conjElem, by
    simpa using P.signHom.normal_ker.conj_mem δ.1 δ.2 P.conjElem⁻¹⟩
  left_inv δ := by
    ext
    simp [mul_assoc]
  right_inv δ := by
    ext
    simp [mul_assoc]
  map_mul' δ₁ δ₂ := by
    ext
    simp [mul_assoc]

/-- Coercion to `Γ` of `P.conjAut δ` equals `P.conjElem * δ.1 * P.conjElem⁻¹`. -/
@[scoped simp]
theorem conjAut_apply_coe (P : QuadraticCharPair Γ) (δ : P.kerSubgroup) :
    (P.conjAut δ : Γ) = P.conjElem * δ.1 * P.conjElem⁻¹ :=
  rfl

/-- Coercion to `Γ` of `P.conjAut.symm δ` equals `P.conjElem⁻¹ * δ.1 * P.conjElem`. -/
@[scoped simp]
theorem conjAut_symm_apply_coe (P : QuadraticCharPair Γ) (δ : P.kerSubgroup) :
    (P.conjAut.symm δ : Γ) = P.conjElem⁻¹ * δ.1 * P.conjElem :=
  rfl

/-- Iterating `P.conjAut` twice agrees with inner conjugation by `P.conjSqElem` inside
`P.kerSubgroup` (the Schreier outer-action identity $\mathrm{Ad}(c)^2 = \mathrm{Ad}(c^2)$). -/
theorem conjAut_conjAut (P : QuadraticCharPair Γ) (δ : P.kerSubgroup) :
    P.conjAut (P.conjAut δ) = P.conjSqElem * δ * P.conjSqElem⁻¹ := by
  ext
  simp [sq, mul_assoc]

/-- The square element `P.conjSqElem` in `P.kerSubgroup` is fixed by `P.conjAut`. -/
@[scoped simp]
theorem conjAut_conjSqElem (P : QuadraticCharPair Γ) :
    P.conjAut P.conjSqElem = P.conjSqElem := by
  ext
  simp [sq, mul_assoc]

/-- Every odd element `γ : Γ` admits a unique right coset factorization `γ = δ.1 * P.conjElem`
with `δ : P.kerSubgroup`. -/
theorem existsUnique_rightCoset_of_signHom_eq (P : QuadraticCharPair Γ) {γ : Γ}
    (hγ : P.signHom γ = Multiplicative.ofAdd 1) :
    ∃! δ : P.kerSubgroup, γ = δ.1 * P.conjElem := by
  refine ⟨⟨γ * P.conjElem⁻¹, P.mul_conjElem_inv_mem_of_signHom_eq hγ⟩, by simp [mul_assoc], ?_⟩
  intro δ hδ
  ext
  calc
    δ.1 = (δ.1 * P.conjElem) * P.conjElem⁻¹ := by simp [mul_assoc]
    _ = γ * P.conjElem⁻¹ := by rw [← hδ]

/-- Every odd element `γ : Γ` admits a unique left coset factorization `γ = P.conjElem * δ'.1`
with `δ' : P.kerSubgroup`. -/
theorem existsUnique_leftCoset_of_signHom_eq (P : QuadraticCharPair Γ) {γ : Γ}
    (hγ : P.signHom γ = Multiplicative.ofAdd 1) :
    ∃! δ' : P.kerSubgroup, γ = P.conjElem * δ'.1 := by
  refine ⟨⟨P.conjElem⁻¹ * γ, P.conjElem_inv_mul_mem_of_signHom_eq hγ⟩, by simp, ?_⟩
  intro δ' hδ'
  ext
  calc
    δ'.1 = P.conjElem⁻¹ * (P.conjElem * δ'.1) := by simp
    _ = P.conjElem⁻¹ * γ := by rw [← hδ']

/-- Disjoint coset dichotomy: every `γ : Γ` either lies in `P.kerSubgroup` or writes as
`δ.1 * P.conjElem` for some `δ : P.kerSubgroup`. -/
theorem mem_kerSubgroup_or_exists_rightCoset (P : QuadraticCharPair Γ) (γ : Γ) :
    γ ∈ P.kerSubgroup ∨ ∃ δ : P.kerSubgroup, γ = δ.1 * P.conjElem := by
  rcases P.signHom_eq_one_or_ofAdd_one γ with h0 | h1
  · exact Or.inl h0
  · exact Or.inr ⟨⟨γ * P.conjElem⁻¹, P.mul_conjElem_inv_mem_of_signHom_eq h1⟩, by simp [mul_assoc]⟩

/-- Canonical quotient isomorphism `(Γ ⧸ P.kerSubgroup) ≃* Multiplicative (ZMod 2)`. -/
noncomputable def quotientEquivZModTwo (P : QuadraticCharPair Γ) :
    (Γ ⧸ P.kerSubgroup) ≃* Multiplicative (ZMod 2) :=
  QuotientGroup.quotientKerEquivOfSurjective P.signHom P.signHom_surjective

/-- Evaluating `P.quotientEquivZModTwo` on the coset of `γ : Γ` returns `P.signHom γ`. -/
@[scoped simp]
theorem quotientEquivZModTwo_mk (P : QuadraticCharPair Γ) (γ : Γ) :
    P.quotientEquivZModTwo (QuotientGroup.mk γ) = P.signHom γ :=
  rfl

/-- The kernel subgroup `P.kerSubgroup` has subgroup index `2` inside `Γ`. -/
theorem kerSubgroup_index_eq_two (P : QuadraticCharPair Γ) : P.kerSubgroup.index = 2 := by
  have htop : P.signHom.range = ⊤ := MonoidHom.range_eq_top.mpr P.signHom_surjective
  rw [kerSubgroup, Subgroup.index_ker, htop]
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd]
  exact Nat.card_zmod 2

end CosetStructure

end QuadraticCharPair

/-!
## Schreier Index-Two Group Extension Universal Property
-/

section SchreierExtension

variable {Γ H H' : Type*} [Group Γ] [Group H] [Group H']

/-- Schreier compatibility predicate for extending `r₀ : P.kerSubgroup →* H` to `Γ →* H` via
`r P.conjElem = h_c`: requires `h_c ^ 2 = r₀ P.conjSqElem` and conjugation intertwining
`∀ δ, h_c * r₀ δ * h_c⁻¹ = r₀ (P.conjAut δ)`. -/
def IsCompatibleIndexTwoLift (P : QuadraticCharPair Γ)
    (r₀ : P.kerSubgroup →* H) (h_c : H) : Prop :=
  h_c ^ 2 = r₀ P.conjSqElem ∧
    ∀ δ : P.kerSubgroup, h_c * r₀ δ * h_c⁻¹ = r₀ (P.conjAut δ)

namespace IsCompatibleIndexTwoLift

/-- Product form `h_c * h_c = r₀ ⟨P.conjElem * P.conjElem, P.conjElem_mul_self_mem⟩`. -/
theorem mul_self_eq {P : QuadraticCharPair Γ} {r₀ : P.kerSubgroup →* H} {h_c : H}
    (hcomp : IsCompatibleIndexTwoLift P r₀ h_c) :
    h_c * h_c = r₀ ⟨P.conjElem * P.conjElem, P.conjElem_mul_self_mem⟩ := by
  have hsq : h_c * h_c = r₀ P.conjSqElem := by
    rw [← sq]
    exact hcomp.1
  rw [hsq]
  exact congrArg r₀ (Subtype.ext (sq P.conjElem))

/-- Right-multiplied intertwining identity `h_c * r₀ δ = r₀ (P.conjAut δ) * h_c`. -/
theorem h_c_mul_r₀ {P : QuadraticCharPair Γ} {r₀ : P.kerSubgroup →* H} {h_c : H}
    (hcomp : IsCompatibleIndexTwoLift P r₀ h_c) (δ : P.kerSubgroup) :
    h_c * r₀ δ = r₀ (P.conjAut δ) * h_c := by
  calc
    h_c * r₀ δ = (h_c * r₀ δ * h_c⁻¹) * h_c := by simp [mul_assoc]
    _ = r₀ (P.conjAut δ) * h_c := by rw [hcomp.2 δ]

/-- Pushforward functoriality of `IsCompatibleIndexTwoLift` along `φ : H →* H'`. -/
theorem map {P : QuadraticCharPair Γ} {r₀ : P.kerSubgroup →* H} {h_c : H}
    (hcomp : IsCompatibleIndexTwoLift P r₀ h_c) (φ : H →* H') :
    IsCompatibleIndexTwoLift P (φ.comp r₀) (φ h_c) := by
  constructor
  · rw [← map_pow, hcomp.1]
    rfl
  · intro δ
    calc
      φ h_c * (φ.comp r₀) δ * (φ h_c)⁻¹ = φ (h_c * r₀ δ * h_c⁻¹) := by
        simp [MonoidHom.comp_apply, map_mul, map_inv]
      _ = (φ.comp r₀) (P.conjAut δ) := by
        rw [hcomp.2 δ]
        rfl

end IsCompatibleIndexTwoLift

/-- Homomorphisms `r₁ r₂ : Γ →* H` agreeing on `P.kerSubgroup` and at `P.conjElem` coincide. -/
theorem ext_of_kerSubgroup_and_conjElem (P : QuadraticCharPair Γ) {r₁ r₂ : Γ →* H}
    (hker : ∀ δ : P.kerSubgroup, r₁ δ.1 = r₂ δ.1) (hc : r₁ P.conjElem = r₂ P.conjElem) :
    r₁ = r₂ := by
  ext γ
  rcases P.mem_kerSubgroup_or_exists_rightCoset γ with hmem | ⟨δ, rfl⟩
  · exact hker ⟨γ, hmem⟩
  · rw [map_mul, map_mul, hker δ, hc]

/-- Necessity of Schreier compatibility for any extending homomorphism `r : Γ →* H`. -/
theorem isCompatibleIndexTwoLift_of_extension (P : QuadraticCharPair Γ)
    (r₀ : P.kerSubgroup →* H) (h_c : H) (r : Γ →* H)
    (hker : ∀ δ : P.kerSubgroup, r δ.1 = r₀ δ) (hc : r P.conjElem = h_c) :
    IsCompatibleIndexTwoLift P r₀ h_c := by
  constructor
  · calc
      h_c ^ 2 = r (P.conjElem ^ 2) := by rw [← hc, ← map_pow]
      _ = r₀ P.conjSqElem := hker P.conjSqElem
  · intro δ
    calc
      h_c * r₀ δ * h_c⁻¹ = r (P.conjElem * δ.1 * P.conjElem⁻¹) := by
        rw [← hc, ← hker δ]
        simp [map_mul, map_inv]
      _ = r₀ (P.conjAut δ) := hker (P.conjAut δ)

/-- Piecewise coset map sending `γ ∈ P.kerSubgroup` to `r₀ ⟨γ, _⟩` and `γ ∉ P.kerSubgroup` to
`r₀ ⟨γ * P.conjElem⁻¹, _⟩ * h_c`. -/
def indexTwoLiftFun (P : QuadraticCharPair Γ) (r₀ : P.kerSubgroup →* H) (h_c : H) (γ : Γ) : H :=
  if h : P.signHom γ = 1 then
    r₀ ⟨γ, h⟩
  else
    r₀ ⟨γ * P.conjElem⁻¹,
      P.mul_conjElem_inv_mem_of_signHom_eq ((mulZModTwo_ne_one_iff (P.signHom γ)).mp h)⟩ * h_c

/-- Evaluation of `indexTwoLiftFun` on `γ ∈ P.kerSubgroup`. -/
theorem indexTwoLiftFun_of_mem (P : QuadraticCharPair Γ)
    (r₀ : P.kerSubgroup →* H) (h_c : H) {γ : Γ} (hγ : γ ∈ P.kerSubgroup) :
    indexTwoLiftFun P r₀ h_c γ = r₀ ⟨γ, hγ⟩ := by
  have hs : P.signHom γ = 1 := hγ
  simp [indexTwoLiftFun, hs]

/-- Evaluation of `indexTwoLiftFun` on the odd coset `P.signHom γ = Multiplicative.ofAdd 1`. -/
theorem indexTwoLiftFun_of_signHom_eq (P : QuadraticCharPair Γ)
    (r₀ : P.kerSubgroup →* H) (h_c : H) {γ : Γ}
    (hγ : P.signHom γ = Multiplicative.ofAdd 1) :
    indexTwoLiftFun P r₀ h_c γ =
      r₀ ⟨γ * P.conjElem⁻¹, P.mul_conjElem_inv_mem_of_signHom_eq hγ⟩ * h_c := by
  have hne : P.signHom γ ≠ 1 := (mulZModTwo_ne_one_iff (P.signHom γ)).mpr hγ
  simp [indexTwoLiftFun, hne]

/-- Four-case parity proof that `indexTwoLiftFun` is multiplicative under Schreier compatibility. -/
theorem indexTwoLiftFun_mul (P : QuadraticCharPair Γ) (r₀ : P.kerSubgroup →* H) (h_c : H)
    (hcomp : IsCompatibleIndexTwoLift P r₀ h_c) (γ₁ γ₂ : Γ) :
    indexTwoLiftFun P r₀ h_c (γ₁ * γ₂) =
      indexTwoLiftFun P r₀ h_c γ₁ * indexTwoLiftFun P r₀ h_c γ₂ := by
  rcases P.signHom_eq_one_or_ofAdd_one γ₁ with h₁ | h₁
  · rcases P.signHom_eq_one_or_ofAdd_one γ₂ with h₂ | h₂
    · have h₁₂ : γ₁ * γ₂ ∈ P.kerSubgroup := P.kerSubgroup.mul_mem h₁ h₂
      rw [indexTwoLiftFun_of_mem P r₀ h_c h₁₂, indexTwoLiftFun_of_mem P r₀ h_c h₁,
        indexTwoLiftFun_of_mem P r₀ h_c h₂]
      exact r₀.map_mul ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩
    · have h₁₂ : P.signHom (γ₁ * γ₂) = Multiplicative.ofAdd 1 := by rw [map_mul, h₁, h₂, one_mul]
      rw [indexTwoLiftFun_of_signHom_eq P r₀ h_c h₁₂, indexTwoLiftFun_of_mem P r₀ h_c h₁,
        indexTwoLiftFun_of_signHom_eq P r₀ h_c h₂]
      have hsub : (⟨γ₁ * γ₂ * P.conjElem⁻¹, P.mul_conjElem_inv_mem_of_signHom_eq h₁₂⟩ :
          P.kerSubgroup) =
          ⟨γ₁, h₁⟩ * ⟨γ₂ * P.conjElem⁻¹, P.mul_conjElem_inv_mem_of_signHom_eq h₂⟩ := by
        ext
        simp [mul_assoc]
      rw [hsub, r₀.map_mul, mul_assoc]
  · rcases P.signHom_eq_one_or_ofAdd_one γ₂ with h₂ | h₂
    · have h₁₂ : P.signHom (γ₁ * γ₂) = Multiplicative.ofAdd 1 := by rw [map_mul, h₁, h₂, mul_one]
      rw [indexTwoLiftFun_of_signHom_eq P r₀ h_c h₁₂, indexTwoLiftFun_of_signHom_eq P r₀ h_c h₁,
        indexTwoLiftFun_of_mem P r₀ h_c h₂]
      have hsub : (⟨γ₁ * γ₂ * P.conjElem⁻¹, P.mul_conjElem_inv_mem_of_signHom_eq h₁₂⟩ :
          P.kerSubgroup) =
          ⟨γ₁ * P.conjElem⁻¹, P.mul_conjElem_inv_mem_of_signHom_eq h₁⟩ *
            P.conjAut ⟨γ₂, h₂⟩ := by
        ext
        simp [QuadraticCharPair.conjAut_apply_coe, mul_assoc]
      rw [hsub, r₀.map_mul, mul_assoc, ← hcomp.h_c_mul_r₀ ⟨γ₂, h₂⟩, mul_assoc]
    · have h₁₂ : γ₁ * γ₂ ∈ P.kerSubgroup := by
        rw [QuadraticCharPair.mem_kerSubgroup_iff, map_mul, h₁, h₂]
        exact ofAdd_one_mul_self
      rw [indexTwoLiftFun_of_mem P r₀ h_c h₁₂, indexTwoLiftFun_of_signHom_eq P r₀ h_c h₁,
        indexTwoLiftFun_of_signHom_eq P r₀ h_c h₂]
      let δ₁ : P.kerSubgroup := ⟨γ₁ * P.conjElem⁻¹, P.mul_conjElem_inv_mem_of_signHom_eq h₁⟩
      let δ₂ : P.kerSubgroup := ⟨γ₂ * P.conjElem⁻¹, P.mul_conjElem_inv_mem_of_signHom_eq h₂⟩
      have hsub : (⟨γ₁ * γ₂, h₁₂⟩ : P.kerSubgroup) =
          δ₁ * P.conjAut δ₂ * ⟨P.conjElem * P.conjElem, P.conjElem_mul_self_mem⟩ := by
        ext
        simp [δ₁, δ₂, QuadraticCharPair.conjAut_apply_coe, mul_assoc]
      rw [hsub, r₀.map_mul, r₀.map_mul, ← hcomp.mul_self_eq]
      calc
        r₀ δ₁ * r₀ (P.conjAut δ₂) * (h_c * h_c) =
            r₀ δ₁ * (r₀ (P.conjAut δ₂) * h_c) * h_c := by simp [mul_assoc]
        _ = r₀ δ₁ * (h_c * r₀ δ₂) * h_c := by rw [← hcomp.h_c_mul_r₀ δ₂]
        _ = (r₀ δ₁ * h_c) * (r₀ δ₂ * h_c) := by simp [mul_assoc]

/-- The Schreier index-two extension homomorphism `Γ →* H` built from `(r₀, h_c)`. -/
def indexTwoLiftHom (P : QuadraticCharPair Γ) (r₀ : P.kerSubgroup →* H) (h_c : H)
    (hcomp : IsCompatibleIndexTwoLift P r₀ h_c) : Γ →* H where
  toFun := indexTwoLiftFun P r₀ h_c
  map_one' := (indexTwoLiftFun_of_mem P r₀ h_c P.kerSubgroup.one_mem).trans r₀.map_one
  map_mul' := indexTwoLiftFun_mul P r₀ h_c hcomp

/-- `indexTwoLiftHom` restricts to `r₀` on every `δ : P.kerSubgroup`. -/
@[scoped simp]
theorem indexTwoLiftHom_coe_kerSubgroup (P : QuadraticCharPair Γ)
    (r₀ : P.kerSubgroup →* H) (h_c : H)
    (hcomp : IsCompatibleIndexTwoLift P r₀ h_c) (δ : P.kerSubgroup) :
    indexTwoLiftHom P r₀ h_c hcomp δ.1 = r₀ δ :=
  indexTwoLiftFun_of_mem P r₀ h_c δ.2

/-- `indexTwoLiftHom` maps `P.conjElem` to `h_c`. -/
@[scoped simp]
theorem indexTwoLiftHom_conjElem (P : QuadraticCharPair Γ)
    (r₀ : P.kerSubgroup →* H) (h_c : H) (hcomp : IsCompatibleIndexTwoLift P r₀ h_c) :
    indexTwoLiftHom P r₀ h_c hcomp P.conjElem = h_c := by
  change indexTwoLiftFun P r₀ h_c P.conjElem = h_c
  rw [indexTwoLiftFun_of_signHom_eq P r₀ h_c P.signHom_conjElem]
  have hone : (⟨P.conjElem * P.conjElem⁻¹,
      P.mul_conjElem_inv_mem_of_signHom_eq P.signHom_conjElem⟩ : P.kerSubgroup) = 1 :=
    Subtype.ext (mul_inv_cancel P.conjElem)
  rw [hone, r₀.map_one, one_mul]

/-- Evaluation of `indexTwoLiftHom` on right coset elements `δ.1 * P.conjElem`. -/
theorem indexTwoLiftHom_mul_conjElem (P : QuadraticCharPair Γ)
    (r₀ : P.kerSubgroup →* H) (h_c : H)
    (hcomp : IsCompatibleIndexTwoLift P r₀ h_c) (δ : P.kerSubgroup) :
    indexTwoLiftHom P r₀ h_c hcomp (δ.1 * P.conjElem) = r₀ δ * h_c := by
  rw [map_mul, indexTwoLiftHom_coe_kerSubgroup, indexTwoLiftHom_conjElem]

/-- **Schreier Index-Two Universal Property**: when `IsCompatibleIndexTwoLift P r₀ h_c` holds,
there exists a unique homomorphism `r : Γ →* H` extending `r₀` with `r P.conjElem = h_c`. -/
theorem existsUnique_indexTwoExtension (P : QuadraticCharPair Γ)
    (r₀ : P.kerSubgroup →* H) (h_c : H) (hcomp : IsCompatibleIndexTwoLift P r₀ h_c) :
    ∃! r : Γ →* H, (∀ δ : P.kerSubgroup, r δ.1 = r₀ δ) ∧ r P.conjElem = h_c := by
  refine ⟨indexTwoLiftHom P r₀ h_c hcomp,
    ⟨indexTwoLiftHom_coe_kerSubgroup P r₀ h_c hcomp,
      indexTwoLiftHom_conjElem P r₀ h_c hcomp⟩, ?_⟩
  rintro r ⟨hker, hc⟩
  exact ext_of_kerSubgroup_and_conjElem P
    (fun δ => (hker δ).trans (indexTwoLiftHom_coe_kerSubgroup P r₀ h_c hcomp δ).symm)
    (hc.trans (indexTwoLiftHom_conjElem P r₀ h_c hcomp).symm)

/-- **Schreier Index-Two Extension Theorem (Existence Form)**: `IsCompatibleIndexTwoLift P r₀ h_c`
holds iff there exists `r : Γ →* H` extending `r₀` with `r P.conjElem = h_c`. -/
theorem isCompatibleIndexTwoLift_iff_exists_extension (P : QuadraticCharPair Γ)
    (r₀ : P.kerSubgroup →* H) (h_c : H) :
    IsCompatibleIndexTwoLift P r₀ h_c ↔
      ∃ r : Γ →* H, (∀ δ : P.kerSubgroup, r δ.1 = r₀ δ) ∧ r P.conjElem = h_c := by
  constructor
  · intro hcomp
    exact ⟨indexTwoLiftHom P r₀ h_c hcomp, indexTwoLiftHom_coe_kerSubgroup P r₀ h_c hcomp,
      indexTwoLiftHom_conjElem P r₀ h_c hcomp⟩
  · rintro ⟨r, hker, hc⟩
    exact isCompatibleIndexTwoLift_of_extension P r₀ h_c r hker hc

/-- **Schreier Index-Two Extension Theorem (Unique-Existence Form)**: `IsCompatibleIndexTwoLift`
holds iff there exists a unique extending homomorphism `r : Γ →* H`. -/
theorem isCompatibleIndexTwoLift_iff_existsUnique_extension (P : QuadraticCharPair Γ)
    (r₀ : P.kerSubgroup →* H) (h_c : H) :
    IsCompatibleIndexTwoLift P r₀ h_c ↔
      ∃! r : Γ →* H, (∀ δ : P.kerSubgroup, r δ.1 = r₀ δ) ∧ r P.conjElem = h_c := by
  constructor
  · exact existsUnique_indexTwoExtension P r₀ h_c
  · rintro ⟨r, ⟨hker, hc⟩, _⟩
    exact isCompatibleIndexTwoLift_of_extension P r₀ h_c r hker hc

/-!
### Target Component Map Compatibility and Faithfulness Criteria
-/

/-- Automatic component compatibility (Clozel-Harris-Taylor §2.1): if `π : H →* Multiplicative
(ZMod 2)` trivializes `r₀` on `P.kerSubgroup` and maps `h_c` to `Multiplicative.ofAdd 1`, then
`π.comp (indexTwoLiftHom P r₀ h_c hcomp) = P.signHom`. -/
theorem comp_indexTwoLiftHom_eq_signHom (P : QuadraticCharPair Γ)
    (r₀ : P.kerSubgroup →* H) (h_c : H) (hcomp : IsCompatibleIndexTwoLift P r₀ h_c)
    (π : H →* Multiplicative (ZMod 2))
    (hker : ∀ δ : P.kerSubgroup, π (r₀ δ) = 1) (hc : π h_c = Multiplicative.ofAdd 1) :
    π.comp (indexTwoLiftHom P r₀ h_c hcomp) = P.signHom := by
  apply ext_of_kerSubgroup_and_conjElem P
  · intro δ
    have hδ : P.signHom δ.1 = 1 := δ.2
    rw [MonoidHom.comp_apply, indexTwoLiftHom_coe_kerSubgroup, hker δ, hδ]
  · rw [MonoidHom.comp_apply, indexTwoLiftHom_conjElem, hc, P.signHom_conjElem]

/-- Exact injectivity characterization: when `r₀` is injective, `indexTwoLiftHom P r₀ h_c hcomp`
is injective iff `h_c ∉ r₀.range`. -/
theorem indexTwoLiftHom_injective_iff (P : QuadraticCharPair Γ)
    (r₀ : P.kerSubgroup →* H) (h_c : H) (hcomp : IsCompatibleIndexTwoLift P r₀ h_c)
    (hr₀ : Function.Injective r₀) :
    Function.Injective (indexTwoLiftHom P r₀ h_c hcomp) ↔ h_c ∉ r₀.range := by
  rw [← MonoidHom.ker_eq_bot_iff]
  constructor
  · rintro hbot ⟨δ, hδ⟩
    have hmem : δ⁻¹.1 * P.conjElem ∈ (indexTwoLiftHom P r₀ h_c hcomp).ker := by
      rw [MonoidHom.mem_ker, indexTwoLiftHom_mul_conjElem, map_inv, ← hδ, inv_mul_cancel]
    rw [hbot, Subgroup.mem_bot] at hmem
    have heq : P.conjElem = δ.1 := by
      calc
        P.conjElem = δ.1 * (δ⁻¹.1 * P.conjElem) := by simp [← mul_assoc]
        _ = δ.1 := by rw [hmem, mul_one]
    exact P.conjElem_notMem_kerSubgroup (heq ▸ δ.2)
  · intro hnotMem
    rw [eq_bot_iff]
    intro γ hγ
    rw [MonoidHom.mem_ker] at hγ
    rcases P.mem_kerSubgroup_or_exists_rightCoset γ with hmem | ⟨δ, rfl⟩
    · rw [indexTwoLiftHom_coe_kerSubgroup P r₀ h_c hcomp ⟨γ, hmem⟩] at hγ
      exact congrArg Subtype.val (hr₀ (hγ.trans r₀.map_one.symm))
    · rw [indexTwoLiftHom_mul_conjElem] at hγ
      refine False.elim (hnotMem ⟨δ⁻¹, ?_⟩)
      calc
        r₀ δ⁻¹ = (r₀ δ)⁻¹ * (r₀ δ * h_c) := by rw [map_inv, hγ, mul_one]
        _ = h_c := inv_mul_cancel_left (r₀ δ) h_c

/-- Component-character injectivity criterion: if `r₀` is injective and `π : H →* M` kills `r₀`
while mapping `h_c` non-trivially, then `indexTwoLiftHom` is injective. -/
theorem indexTwoLiftHom_injective_of_sep {M : Type*} [Group M]
    (P : QuadraticCharPair Γ) (r₀ : P.kerSubgroup →* H) (h_c : H)
    (hcomp : IsCompatibleIndexTwoLift P r₀ h_c) (hr₀ : Function.Injective r₀)
    (π : H →* M) (hker : ∀ δ : P.kerSubgroup, π (r₀ δ) = 1) (hc : π h_c ≠ 1) :
    Function.Injective (indexTwoLiftHom P r₀ h_c hcomp) := by
  rw [indexTwoLiftHom_injective_iff P r₀ h_c hcomp hr₀]
  rintro ⟨δ, hδ⟩
  exact hc (hδ ▸ hker δ)

end SchreierExtension

/-!
## Linearly Disjoint Base Change and Tower Functoriality
-/

namespace QuadraticCharPair

section BaseChange

variable {Γ Γ' Γ'' H : Type*} [Group Γ] [Group Γ'] [Group Γ''] [Group H]

/-- Linearly disjoint base change of `P : QuadraticCharPair Γ` along `res : Γ' →* Γ` at an element
`c' : Γ'` satisfying `P.signHom (res c') = Multiplicative.ofAdd 1`. -/
def pullback (P : QuadraticCharPair Γ) (res : Γ' →* Γ) (c' : Γ')
    (hc' : P.signHom (res c') = Multiplicative.ofAdd 1) : QuadraticCharPair Γ' where
  signHom := P.signHom.comp res
  conjElem := c'
  signHom_conjElem := hc'

/-- The sign homomorphism of `P.pullback res c' hc'` is `P.signHom.comp res`. -/
@[scoped simp]
theorem pullback_signHom (P : QuadraticCharPair Γ) (res : Γ' →* Γ) (c' : Γ')
    (hc' : P.signHom (res c') = Multiplicative.ofAdd 1) :
    (P.pullback res c' hc').signHom = P.signHom.comp res :=
  rfl

/-- The odd coset representative of `P.pullback res c' hc'` is `c'`. -/
@[scoped simp]
theorem pullback_conjElem (P : QuadraticCharPair Γ) (res : Γ' →* Γ) (c' : Γ')
    (hc' : P.signHom (res c') = Multiplicative.ofAdd 1) :
    (P.pullback res c' hc').conjElem = c' :=
  rfl

/-- Surjectivity of `P.signHom.comp res` onto `Multiplicative (ZMod 2)` after disjoint pullback. -/
theorem pullback_signHom_surjective (P : QuadraticCharPair Γ) (res : Γ' →* Γ) (c' : Γ')
    (hc' : P.signHom (res c') = Multiplicative.ofAdd 1) :
    Function.Surjective (P.signHom.comp res) :=
  (P.pullback res c' hc').signHom_surjective

/-- Membership in `(P.pullback res c' hc').kerSubgroup` holds iff `res γ' ∈ P.kerSubgroup`. -/
theorem mem_pullback_kerSubgroup_iff (P : QuadraticCharPair Γ) (res : Γ' →* Γ) (c' : Γ')
    (hc' : P.signHom (res c') = Multiplicative.ofAdd 1) (γ' : Γ') :
    γ' ∈ (P.pullback res c' hc').kerSubgroup ↔ res γ' ∈ P.kerSubgroup :=
  Iff.rfl

/-- Restricted homomorphism `(P.pullback res c' hc').kerSubgroup →* P.kerSubgroup` modeling
$\mathrm{Gal}(\overline{F} / E F'^+) \to \mathrm{Gal}(\overline{F} / E)$. -/
def pullbackKerRes (P : QuadraticCharPair Γ) (res : Γ' →* Γ) (c' : Γ')
    (hc' : P.signHom (res c') = Multiplicative.ofAdd 1) :
    (P.pullback res c' hc').kerSubgroup →* P.kerSubgroup where
  toFun δ' := ⟨res δ'.1, δ'.2⟩
  map_one' := Subtype.ext res.map_one
  map_mul' δ₁' δ₂' := Subtype.ext (res.map_mul δ₁'.1 δ₂'.1)

/-- Coercion to `Γ` of `P.pullbackKerRes res c' hc' δ'` equals `res δ'.1`. -/
@[scoped simp]
theorem pullbackKerRes_apply_coe (P : QuadraticCharPair Γ) (res : Γ' →* Γ) (c' : Γ')
    (hc' : P.signHom (res c') = Multiplicative.ofAdd 1)
    (δ' : (P.pullback res c' hc').kerSubgroup) :
    (P.pullbackKerRes res c' hc' δ' : Γ) = res δ'.1 :=
  rfl

/-- Tower transitivity of `pullback` across `res₁.comp res₂`. -/
theorem pullback_comp (P : QuadraticCharPair Γ)
    (res₁ : Γ' →* Γ) (c' : Γ') (hc' : P.signHom (res₁ c') = Multiplicative.ofAdd 1)
    (res₂ : Γ'' →* Γ') (c'' : Γ'')
    (hc'' : (P.pullback res₁ c' hc').signHom (res₂ c'') = Multiplicative.ofAdd 1) :
    (P.pullback res₁ c' hc').pullback res₂ c'' hc'' = P.pullback (res₁.comp res₂) c'' hc'' :=
  QuadraticCharPair.ext rfl rfl

/-- General base-change compatibility for an arbitrary lifted odd coset representative `c'`. -/
theorem isCompatibleIndexTwoLift_pullback_general (P : QuadraticCharPair Γ)
    (res : Γ' →* Γ) (c' : Γ') (hc' : P.signHom (res c') = Multiplicative.ofAdd 1)
    (r₀ : P.kerSubgroup →* H) (h_c : H) (hcomp : IsCompatibleIndexTwoLift P r₀ h_c) :
    IsCompatibleIndexTwoLift (P.pullback res c' hc')
      (r₀.comp (P.pullbackKerRes res c' hc')) (indexTwoLiftHom P r₀ h_c hcomp (res c')) := by
  refine isCompatibleIndexTwoLift_of_extension (P.pullback res c' hc')
    (r₀.comp (P.pullbackKerRes res c' hc')) (indexTwoLiftHom P r₀ h_c hcomp (res c'))
    ((indexTwoLiftHom P r₀ h_c hcomp).comp res) ?_ rfl
  intro δ'
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
  exact indexTwoLiftHom_coe_kerSubgroup P r₀ h_c hcomp (P.pullbackKerRes res c' hc' δ')

/-- General base-change commutation: `(indexTwoLiftHom P r₀ h_c hcomp).comp res` coincides with
`indexTwoLiftHom` on `P.pullback res c' hc'`. -/
theorem indexTwoLiftHom_comp_pullback_general (P : QuadraticCharPair Γ)
    (res : Γ' →* Γ) (c' : Γ') (hc' : P.signHom (res c') = Multiplicative.ofAdd 1)
    (r₀ : P.kerSubgroup →* H) (h_c : H) (hcomp : IsCompatibleIndexTwoLift P r₀ h_c) :
    (indexTwoLiftHom P r₀ h_c hcomp).comp res =
      indexTwoLiftHom (P.pullback res c' hc')
        (r₀.comp (P.pullbackKerRes res c' hc')) (indexTwoLiftHom P r₀ h_c hcomp (res c'))
        (P.isCompatibleIndexTwoLift_pullback_general res c' hc' r₀ h_c hcomp) := by
  apply ext_of_kerSubgroup_and_conjElem (P.pullback res c' hc')
  · intro δ'
    rw [MonoidHom.comp_apply, indexTwoLiftHom_coe_kerSubgroup, MonoidHom.comp_apply]
    exact indexTwoLiftHom_coe_kerSubgroup P r₀ h_c hcomp (P.pullbackKerRes res c' hc' δ')
  · rw [MonoidHom.comp_apply, pullback_conjElem]
    exact (indexTwoLiftHom_conjElem (P.pullback res c' hc')
      (r₀.comp (P.pullbackKerRes res c' hc')) (indexTwoLiftHom P r₀ h_c hcomp (res c'))
      (P.isCompatibleIndexTwoLift_pullback_general res c' hc' r₀ h_c hcomp)).symm

/-- Nose-on base-change compatibility when `res c' = P.conjElem`. -/
theorem isCompatibleIndexTwoLift_pullback (P : QuadraticCharPair Γ)
    (res : Γ' →* Γ) (c' : Γ') (hc' : P.signHom (res c') = Multiplicative.ofAdd 1)
    (hmap : res c' = P.conjElem) (r₀ : P.kerSubgroup →* H) (h_c : H)
    (hcomp : IsCompatibleIndexTwoLift P r₀ h_c) :
    IsCompatibleIndexTwoLift (P.pullback res c' hc')
      (r₀.comp (P.pullbackKerRes res c' hc')) h_c := by
  have hgen := P.isCompatibleIndexTwoLift_pullback_general res c' hc' r₀ h_c hcomp
  rwa [hmap, indexTwoLiftHom_conjElem] at hgen

/-- Nose-on base-change commutation when `res c' = P.conjElem`. -/
theorem indexTwoLiftHom_comp_pullback (P : QuadraticCharPair Γ)
    (res : Γ' →* Γ) (c' : Γ') (hc' : P.signHom (res c') = Multiplicative.ofAdd 1)
    (hmap : res c' = P.conjElem) (r₀ : P.kerSubgroup →* H) (h_c : H)
    (hcomp : IsCompatibleIndexTwoLift P r₀ h_c) :
    (indexTwoLiftHom P r₀ h_c hcomp).comp res =
      indexTwoLiftHom (P.pullback res c' hc') (r₀.comp (P.pullbackKerRes res c' hc')) h_c
        (P.isCompatibleIndexTwoLift_pullback res c' hc' hmap r₀ h_c hcomp) := by
  apply ext_of_kerSubgroup_and_conjElem (P.pullback res c' hc')
  · intro δ'
    rw [MonoidHom.comp_apply, indexTwoLiftHom_coe_kerSubgroup, MonoidHom.comp_apply]
    exact indexTwoLiftHom_coe_kerSubgroup P r₀ h_c hcomp (P.pullbackKerRes res c' hc' δ')
  · rw [MonoidHom.comp_apply, pullback_conjElem, hmap, indexTwoLiftHom_conjElem]
    exact (indexTwoLiftHom_conjElem (P.pullback res c' hc')
      (r₀.comp (P.pullbackKerRes res c' hc')) h_c
      (P.isCompatibleIndexTwoLift_pullback res c' hc' hmap r₀ h_c hcomp)).symm

end BaseChange

end QuadraticCharPair

/-!
## Genuine Field-Automorphism Realization on $\mathrm{Gal}(\mathbb{C}/\mathbb{R})$
-/

section ComplexGaloisRealization

/-- Every `ℝ`-algebra automorphism of `ℂ` equals `1` (`AlgEquiv.refl`) or `Complex.conjAe`. -/
theorem complex_algEquiv_eq_one_or_conjAe (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with hid | hconj
  · left
    ext z
    exact AlgHom.congr_fun hid z
  · right
    ext z
    exact AlgHom.congr_fun hconj z

/-- Complex conjugation `Complex.conjAe` is distinct from `1` in `ℂ ≃ₐ[ℝ] ℂ`. -/
theorem complex_conjAe_ne_one : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := by
  intro h
  have hI : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) Complex.I = (1 : ℂ ≃ₐ[ℝ] ℂ) Complex.I :=
    congrArg (fun τ : ℂ ≃ₐ[ℝ] ℂ => τ Complex.I) h
  have him : ((Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) Complex.I).im = ((1 : ℂ ≃ₐ[ℝ] ℂ) Complex.I).im :=
    congrArg Complex.im hI
  simp only [Complex.conjAe_coe, Complex.conj_I, Complex.neg_im, Complex.I_im,
    AlgEquiv.one_apply] at him
  norm_num at him

/-- Multiplying `Complex.conjAe` by itself in `ℂ ≃ₐ[ℝ] ℂ` yields `1`. -/
theorem complex_conjAe_mul_self : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) * Complex.conjAe = 1 := by
  ext z
  simp [AlgEquiv.mul_apply]

/-- Constructive group homomorphism `Multiplicative (ZMod 2) →* (ℂ ≃ₐ[ℝ] ℂ)` sending `1` to `1`
and `Multiplicative.ofAdd 1` to `Complex.conjAe`. -/
def zmodTwoToComplexGal : Multiplicative (ZMod 2) →* (ℂ ≃ₐ[ℝ] ℂ) where
  toFun u := if u = 1 then 1 else Complex.conjAe
  map_one' := rfl
  map_mul' u v := by
    rcases mulZModTwo_eq_one_or_ofAdd_one u with rfl | rfl
    · rcases mulZModTwo_eq_one_or_ofAdd_one v with rfl | rfl
      · simp
      · simp
    · rcases mulZModTwo_eq_one_or_ofAdd_one v with rfl | rfl
      · simp
      · simp [ofAdd_one_mul_self, complex_conjAe_mul_self]

/-- `zmodTwoToComplexGal` maps `1` to `1`. -/
@[simp]
theorem zmodTwoToComplexGal_one : zmodTwoToComplexGal 1 = 1 :=
  rfl

/-- `zmodTwoToComplexGal` maps `Multiplicative.ofAdd 1` to `Complex.conjAe`. -/
@[scoped simp]
theorem zmodTwoToComplexGal_ofAdd_one :
    zmodTwoToComplexGal (Multiplicative.ofAdd 1) = Complex.conjAe := by
  change (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then 1 else Complex.conjAe) = Complex.conjAe
  rw [ite_eq_right_iff]
  intro h
  exact absurd h ofAdd_one_ne_one

/-- Bijectivity of `zmodTwoToComplexGal : Multiplicative (ZMod 2) →* (ℂ ≃ₐ[ℝ] ℂ)`. -/
theorem zmodTwoToComplexGal_bijective : Function.Bijective zmodTwoToComplexGal := by
  constructor
  · intro u v huv
    rcases mulZModTwo_eq_one_or_ofAdd_one u with rfl | rfl
    · rcases mulZModTwo_eq_one_or_ofAdd_one v with rfl | rfl
      · rfl
      · simp only [zmodTwoToComplexGal_one, zmodTwoToComplexGal_ofAdd_one] at huv
        exact absurd huv.symm complex_conjAe_ne_one
    · rcases mulZModTwo_eq_one_or_ofAdd_one v with rfl | rfl
      · simp only [zmodTwoToComplexGal_ofAdd_one, zmodTwoToComplexGal_one] at huv
        exact absurd huv complex_conjAe_ne_one
      · rfl
  · intro σ
    rcases complex_algEquiv_eq_one_or_conjAe σ with rfl | rfl
    · exact ⟨1, zmodTwoToComplexGal_one⟩
    · exact ⟨Multiplicative.ofAdd 1, zmodTwoToComplexGal_ofAdd_one⟩

/-- Canonical group isomorphism `(ℂ ≃ₐ[ℝ] ℂ) ≃* Multiplicative (ZMod 2)`. -/
noncomputable def complexGalEquivZModTwo : (ℂ ≃ₐ[ℝ] ℂ) ≃* Multiplicative (ZMod 2) :=
  (MulEquiv.ofBijective zmodTwoToComplexGal zmodTwoToComplexGal_bijective).symm

/-- `complexGalEquivZModTwo` maps `Complex.conjAe` to `Multiplicative.ofAdd 1`. -/
@[scoped simp]
theorem complexGalEquivZModTwo_conjAe :
    complexGalEquivZModTwo Complex.conjAe = Multiplicative.ofAdd 1 := by
  rw [complexGalEquivZModTwo, MulEquiv.symm_apply_eq]
  exact zmodTwoToComplexGal_ofAdd_one.symm

/-- Concrete archimedean `QuadraticCharPair` on `ℂ ≃ₐ[ℝ] ℂ` with `conjElem := Complex.conjAe`. -/
noncomputable def complexQuadraticCharPair : QuadraticCharPair (ℂ ≃ₐ[ℝ] ℂ) where
  signHom := complexGalEquivZModTwo.toMonoidHom
  conjElem := Complex.conjAe
  signHom_conjElem := complexGalEquivZModTwo_conjAe

/-- The kernel subgroup of `complexQuadraticCharPair` is trivial (`⊥`). -/
theorem complexQuadraticCharPair_kerSubgroup_eq_bot :
    complexQuadraticCharPair.kerSubgroup = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  rw [QuadraticCharPair.mem_kerSubgroup_iff] at hσ
  exact complexGalEquivZModTwo.injective (hσ.trans complexGalEquivZModTwo.map_one.symm)

end ComplexGaloisRealization

/-!
## Dihedral, Cyclic Order-Four, and Two-Dimensional $\mathrm{GL}_2$ Realizations
-/

section ConcreteRealizations

/-- Four-case numeral decomposition of `ZMod 4`. -/
theorem zmodFour_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Reflection sign homomorphism `DihedralGroup n →* Multiplicative (ZMod 2)` mapping rotations to
`1` and reflections to `Multiplicative.ofAdd 1`. -/
def dihedralReflectionSignHom (n : ℕ) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun
    | .r _ => 1
    | .sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' g₁ g₂ := by
    cases g₁ with
    | r i =>
      cases g₂ with
      | r j => simp
      | sr j => simp
    | sr i =>
      cases g₂ with
      | r j => simp
      | sr j =>
        simp only [DihedralGroup.sr_mul_sr]
        exact ofAdd_one_mul_self.symm

/-- `dihedralReflectionSignHom` maps every rotation `DihedralGroup.r i` to `1`. -/
@[scoped simp]
theorem dihedralReflectionSignHom_r (n : ℕ) (i : ZMod n) :
    dihedralReflectionSignHom n (DihedralGroup.r i) = 1 :=
  rfl

/-- `dihedralReflectionSignHom` maps every reflection `DihedralGroup.sr i` to
`Multiplicative.ofAdd 1`. -/
@[scoped simp]
theorem dihedralReflectionSignHom_sr (n : ℕ) (i : ZMod n) :
    dihedralReflectionSignHom n (DihedralGroup.sr i) = Multiplicative.ofAdd 1 :=
  rfl

/-- Split dihedral `QuadraticCharPair` on `DihedralGroup n` at `DihedralGroup.sr 0`. -/
def dihedralReflectionPair (n : ℕ) : QuadraticCharPair (DihedralGroup n) where
  signHom := dihedralReflectionSignHom n
  conjElem := DihedralGroup.sr 0
  signHom_conjElem := rfl

/-- Membership in `(dihedralReflectionPair n).kerSubgroup` characterizes the rotation subgroup. -/
theorem mem_dihedralReflectionPair_kerSubgroup_iff (n : ℕ) (g : DihedralGroup n) :
    g ∈ (dihedralReflectionPair n).kerSubgroup ↔ ∃ i : ZMod n, g = DihedralGroup.r i := by
  cases g with
  | r i => exact ⟨fun _ => ⟨i, rfl⟩, fun _ => rfl⟩
  | sr i =>
    refine ⟨fun h => absurd h ofAdd_one_ne_one, ?_⟩
    rintro ⟨j, hj⟩
    cases hj

/-- Conjugation `conjAut` on `(dihedralReflectionPair n).kerSubgroup` inverts rotations. -/
theorem dihedralReflectionPair_conjAut_r (n : ℕ) (i : ZMod n) :
    ((dihedralReflectionPair n).conjAut ⟨DihedralGroup.r i, rfl⟩ : DihedralGroup n) =
      DihedralGroup.r (-i) := by
  change DihedralGroup.sr 0 * DihedralGroup.r i * (DihedralGroup.sr 0)⁻¹ = DihedralGroup.r (-i)
  simp

/-- Non-triviality of `conjAut` on `dihedralReflectionPair 4` ($D_8$). -/
theorem dihedralReflectionPair_four_conjAut_nontrivial :
    (dihedralReflectionPair 4).conjAut ⟨DihedralGroup.r 1, rfl⟩ ≠ ⟨DihedralGroup.r 1, rfl⟩ := by
  intro h
  have hval : ((dihedralReflectionPair 4).conjAut ⟨DihedralGroup.r 1, rfl⟩ : DihedralGroup 4) =
      DihedralGroup.r 1 := congrArg Subtype.val h
  rw [dihedralReflectionPair_conjAut_r] at hval
  injection hval with hi
  revert hi
  decide

/-- Mod-`2` reduction homomorphism `Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)`. -/
def zmodFourToTwoHom : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

/-- Non-split cyclic order-four `QuadraticCharPair` on `Multiplicative (ZMod 4)`. -/
def zmodFourQuadraticCharPair : QuadraticCharPair (Multiplicative (ZMod 4)) where
  signHom := zmodFourToTwoHom
  conjElem := Multiplicative.ofAdd 1
  signHom_conjElem := rfl

/-- In `zmodFourQuadraticCharPair`, `conjElem ^ 2 ≠ 1` yet lies in `kerSubgroup`. -/
theorem zmodFourQuadraticCharPair_conjElem_sq_ne_one :
    zmodFourQuadraticCharPair.conjElem ^ 2 ≠ 1 := by
  intro h
  have hadd : Multiplicative.toAdd (zmodFourQuadraticCharPair.conjElem ^ 2) = 0 :=
    congrArg Multiplicative.toAdd h
  change (1 : ZMod 4) + 1 = 0 at hadd
  revert hadd
  decide

/-!
### Concrete Two-Dimensional Matrix Realizations in $\mathrm{GL}_2$
-/

/-- Entrywise equality helper for `2 × 2` matrices. -/
theorem ext_fin_two {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- Invertible reflection matrix $\mathrm{diag}(1, -1)$ in `GL (Fin 2) R`. -/
def glTwoReflMatrix (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![1, 0], ![0, -1]]
  inv := Matrix.of ![![1, 0], ![0, -1]]
  val_inv := ext_fin_two (by simp) (by simp) (by simp) (by simp)
  inv_val := ext_fin_two (by simp) (by simp) (by simp) (by simp)

/-- `glTwoReflMatrix R` is an involution (`S ^ 2 = 1`). -/
@[scoped simp]
theorem glTwoReflMatrix_sq (R : Type*) [CommRing R] : (glTwoReflMatrix R) ^ 2 = 1 := by
  ext : 1
  rw [sq, Units.val_mul]
  exact (glTwoReflMatrix R).val_inv

/-- Determinant of `glTwoReflMatrix R` equals `-1`. -/
@[scoped simp]
theorem det_glTwoReflMatrix (R : Type*) [CommRing R] :
    ((glTwoReflMatrix R : Matrix (Fin 2) (Fin 2) R)).det = -1 := by
  simp [glTwoReflMatrix, Matrix.det_fin_two_of]

/-- Standard symplectic matrix $J$ with rows `(0, -1)` and `(1, 0)` in `GL (Fin 2) R`. -/
def glTwoSympMatrix (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![0, -1], ![1, 0]]
  inv := Matrix.of ![![0, 1], ![-1, 0]]
  val_inv := ext_fin_two (by simp) (by simp) (by simp) (by simp)
  inv_val := ext_fin_two (by simp) (by simp) (by simp) (by simp)

/-- Squaring `glTwoSympMatrix R` produces `Matrix.GeneralLinearGroup.scalar (Fin 2) (-1)`. -/
@[scoped simp]
theorem glTwoSympMatrix_sq (R : Type*) [CommRing R] :
    (glTwoSympMatrix R) ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) := by
  ext : 1
  rw [sq, Units.val_mul]
  exact ext_fin_two (by simp [glTwoSympMatrix]) (by simp [glTwoSympMatrix])
    (by simp [glTwoSympMatrix]) (by simp [glTwoSympMatrix])

/-- `glTwoSympMatrix R` has multiplicative order dividing `4` (`J ^ 4 = 1`). -/
theorem glTwoSympMatrix_pow_four (R : Type*) [CommRing R] : (glTwoSympMatrix R) ^ 4 = 1 := by
  calc
    (glTwoSympMatrix R) ^ 4 = ((glTwoSympMatrix R) ^ 2) ^ 2 := by rw [← pow_mul]
    _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) (-1)) ^ 2 := by rw [glTwoSympMatrix_sq]
    _ = 1 := by
      rw [← map_pow]
      have hneg : (-1 : Rˣ) ^ 2 = 1 := by
        ext
        simp
      rw [hneg, map_one]

/-- Determinant of `glTwoSympMatrix R` equals `1`. -/
@[scoped simp]
theorem det_glTwoSympMatrix (R : Type*) [CommRing R] :
    ((glTwoSympMatrix R : Matrix (Fin 2) (Fin 2) R)).det = 1 := by
  simp [glTwoSympMatrix, Matrix.det_fin_two_of]

/-- Over any nontrivial commutative ring `R`, `glTwoSympMatrix R ≠ 1`. -/
theorem glTwoSympMatrix_ne_one (R : Type*) [CommRing R] [Nontrivial R] :
    glTwoSympMatrix R ≠ 1 := by
  intro h
  have h10 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) R => g.val 1 0) h
  simp only [glTwoSympMatrix, Units.val_one, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
  exact one_ne_zero h10

/-- Over `ℚ`, the scalar matrix `-I_2` in `GL (Fin 2) ℚ` is distinct from `1`. -/
theorem glTwo_scalar_neg_one_rat_ne_one :
    Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : ℚˣ) ≠ 1 := by
  intro h
  have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ => g.val 0 0) h
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Units.val_one, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, Units.val_neg, Matrix.one_apply_eq] at h00
  norm_num at h00

/-- Conjugating `glTwoSympMatrix R` by `glTwoReflMatrix R` yields `(glTwoSympMatrix R)⁻¹`. -/
theorem glTwoReflMatrix_conj_glTwoSympMatrix (R : Type*) [CommRing R] :
    glTwoReflMatrix R * glTwoSympMatrix R * (glTwoReflMatrix R)⁻¹ = (glTwoSympMatrix R)⁻¹ := by
  ext : 1
  exact ext_fin_two (by simp [glTwoReflMatrix, glTwoSympMatrix])
    (by simp [glTwoReflMatrix, glTwoSympMatrix])
    (by simp [glTwoReflMatrix, glTwoSympMatrix])
    (by simp [glTwoReflMatrix, glTwoSympMatrix])

/-- Concrete Producer 1 of `IsCompatibleIndexTwoLift`: lifting the trivial kernel character on
`complexQuadraticCharPair` to `GL (Fin 2) ℂ` via `glTwoReflMatrix ℂ`. -/
theorem isCompatibleIndexTwoLift_complex_glTwo :
    IsCompatibleIndexTwoLift complexQuadraticCharPair
      (1 : complexQuadraticCharPair.kerSubgroup →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
      (glTwoReflMatrix ℂ) := by
  constructor
  · rw [glTwoReflMatrix_sq]
    rfl
  · intro δ
    simp

/-- Two-dimensional complex Galois representation `(ℂ ≃ₐ[ℝ] ℂ) →* GL (Fin 2) ℂ` obtained via
`indexTwoLiftHom`, sending `Complex.conjAe` to `glTwoReflMatrix ℂ`. -/
noncomputable def complexGalToGLTwo :
    (ℂ ≃ₐ[ℝ] ℂ) →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  indexTwoLiftHom complexQuadraticCharPair 1 (glTwoReflMatrix ℂ)
    isCompatibleIndexTwoLift_complex_glTwo

/-- `complexGalToGLTwo` maps `Complex.conjAe` to `glTwoReflMatrix ℂ`. -/
@[scoped simp]
theorem complexGalToGLTwo_conjAe : complexGalToGLTwo Complex.conjAe = glTwoReflMatrix ℂ :=
  indexTwoLiftHom_conjElem complexQuadraticCharPair 1 (glTwoReflMatrix ℂ)
    isCompatibleIndexTwoLift_complex_glTwo

/-- Extraction of the rotation parameter `i : ZMod n` from `DihedralGroup n`. -/
def dihedralRotParam {n : ℕ} : DihedralGroup n → ZMod n
  | .r i => i
  | .sr _ => 0

/-- `dihedralRotParam` is additive across products in `(dihedralReflectionPair n).kerSubgroup`. -/
theorem dihedralRotParam_mul_ker {n : ℕ} (δ₁ δ₂ : (dihedralReflectionPair n).kerSubgroup) :
    dihedralRotParam (δ₁ * δ₂).1 = dihedralRotParam δ₁.1 + dihedralRotParam δ₂.1 := by
  rw [Subgroup.coe_mul]
  rcases (mem_dihedralReflectionPair_kerSubgroup_iff n δ₁.1).mp δ₁.2 with ⟨i, hi⟩
  rcases (mem_dihedralReflectionPair_kerSubgroup_iff n δ₂.1).mp δ₂.2 with ⟨j, hj⟩
  rw [hi, hj, DihedralGroup.r_mul_r]
  rfl

/-- Modular exponentiation helper: if `g ^ 4 = 1`, then `x ↦ g ^ x.val` is homomorphic from
additive `ZMod 4`. -/
theorem pow_zmodFour_val_add {G : Type*} [Group G] {g : G} (hg : g ^ 4 = 1) (a b : ZMod 4) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  have hval : (a + b).val = (a.val + b.val) % 4 := ZMod.val_add a b
  have hdiv : a.val + b.val = 4 * ((a.val + b.val) / 4) + (a.val + b.val) % 4 :=
    (Nat.div_add_mod (a.val + b.val) 4).symm
  rw [← pow_add, hdiv, pow_add, pow_mul, hg, one_pow, one_mul, ← hval]

/-- Rotation-subgroup representation `(dihedralReflectionPair 4).kerSubgroup →* GL (Fin 2) R`
sending `DihedralGroup.r i` to `(glTwoSympMatrix R) ^ i.val`. -/
def dihedralFourRotToGLTwo (R : Type*) [CommRing R] :
    (dihedralReflectionPair 4).kerSubgroup →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun δ := (glTwoSympMatrix R) ^ (dihedralRotParam δ.1).val
  map_one' := rfl
  map_mul' δ₁ δ₂ := by
    rw [dihedralRotParam_mul_ker δ₁ δ₂]
    exact pow_zmodFour_val_add (glTwoSympMatrix_pow_four R) _ _

/-- Evaluating `dihedralFourRotToGLTwo R` on `⟨DihedralGroup.r i, rfl⟩`. -/
@[scoped simp]
theorem dihedralFourRotToGLTwo_r (R : Type*) [CommRing R] (i : ZMod 4) :
    dihedralFourRotToGLTwo R ⟨DihedralGroup.r i, rfl⟩ = (glTwoSympMatrix R) ^ i.val :=
  rfl

/-- Parametric Schreier compatibility for lifting `dihedralFourRotToGLTwo R` across
`dihedralReflectionPair 4` via `glTwoReflMatrix R`. -/
theorem isCompatibleIndexTwoLift_dihedralFour_glTwo (R : Type*) [CommRing R] :
    IsCompatibleIndexTwoLift (dihedralReflectionPair 4)
      (dihedralFourRotToGLTwo R) (glTwoReflMatrix R) := by
  constructor
  · rw [glTwoReflMatrix_sq]
    have hsq : (dihedralReflectionPair 4).conjSqElem = 1 := by
      ext
      simp [QuadraticCharPair.conjSqElem_coe, dihedralReflectionPair, sq]
    rw [hsq, map_one]
  · intro δ
    rcases (mem_dihedralReflectionPair_kerSubgroup_iff 4 δ.1).mp δ.2 with ⟨i, hi⟩
    have hδ : δ = ⟨DihedralGroup.r i, rfl⟩ := Subtype.ext hi
    rw [hδ]
    have hconj_pow : ∀ k : ℕ,
        glTwoReflMatrix R * (glTwoSympMatrix R) ^ k * (glTwoReflMatrix R)⁻¹ =
          ((glTwoSympMatrix R)⁻¹) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          glTwoReflMatrix R * (glTwoSympMatrix R) ^ (k + 1) * (glTwoReflMatrix R)⁻¹ =
              (glTwoReflMatrix R * (glTwoSympMatrix R) ^ k * (glTwoReflMatrix R)⁻¹) *
                (glTwoReflMatrix R * glTwoSympMatrix R * (glTwoReflMatrix R)⁻¹) := by
            simp [pow_succ, mul_assoc]
          _ = ((glTwoSympMatrix R)⁻¹) ^ (k + 1) := by
            rw [ih, glTwoReflMatrix_conj_glTwoSympMatrix, ← pow_succ]
    have haut : (dihedralReflectionPair 4).conjAut ⟨DihedralGroup.r i, rfl⟩ =
        ⟨DihedralGroup.r (-i), rfl⟩ := Subtype.ext (dihedralReflectionPair_conjAut_r 4 i)
    rw [dihedralFourRotToGLTwo_r, hconj_pow i.val, haut, dihedralFourRotToGLTwo_r]
    have hinv_eq : (glTwoSympMatrix R)⁻¹ = (glTwoSympMatrix R) ^ 3 := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ']
      exact glTwoSympMatrix_pow_four R
    rcases zmodFour_cases i with rfl | rfl | rfl | rfl
    · simp
    · change ((glTwoSympMatrix R)⁻¹) ^ 1 = (glTwoSympMatrix R) ^ 3
      exact (pow_one _).trans hinv_eq
    · change ((glTwoSympMatrix R)⁻¹) ^ 2 = (glTwoSympMatrix R) ^ 2
      rw [hinv_eq, ← pow_mul]
      calc
        (glTwoSympMatrix R) ^ (3 * 2) = (glTwoSympMatrix R) ^ 4 * (glTwoSympMatrix R) ^ 2 := by
          rw [← pow_add]
        _ = (glTwoSympMatrix R) ^ 2 := by rw [glTwoSympMatrix_pow_four, one_mul]
    · change ((glTwoSympMatrix R)⁻¹) ^ 3 = (glTwoSympMatrix R) ^ 1
      rw [pow_one, inv_pow]
      apply inv_eq_of_mul_eq_one_left
      rw [← pow_succ']
      exact glTwoSympMatrix_pow_four R

/-- Concrete Producer 2 of `IsCompatibleIndexTwoLift`: rational $D_8$ lift into $\mathrm{GL}_2$. -/
theorem isCompatibleIndexTwoLift_dihedralFour_glTwo_rat :
    IsCompatibleIndexTwoLift (dihedralReflectionPair 4)
      (dihedralFourRotToGLTwo ℚ) (glTwoReflMatrix ℚ) :=
  isCompatibleIndexTwoLift_dihedralFour_glTwo ℚ

/-- Two-dimensional rational dihedral representation `DihedralGroup 4 →* GL (Fin 2) ℚ`. -/
def dihedralFourToGLTwoRat : DihedralGroup 4 →* Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  indexTwoLiftHom (dihedralReflectionPair 4) (dihedralFourRotToGLTwo ℚ) (glTwoReflMatrix ℚ)
    isCompatibleIndexTwoLift_dihedralFour_glTwo_rat

/-- Two-dimensional complex dihedral representation `DihedralGroup 4 →* GL (Fin 2) ℂ`. -/
def dihedralFourToGLTwoComplex : DihedralGroup 4 →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  indexTwoLiftHom (dihedralReflectionPair 4) (dihedralFourRotToGLTwo ℂ) (glTwoReflMatrix ℂ)
    (isCompatibleIndexTwoLift_dihedralFour_glTwo ℂ)

/-- Faithfulness of `dihedralFourToGLTwoRat : DihedralGroup 4 →* GL (Fin 2) ℚ`. -/
theorem dihedralFourToGLTwoRat_injective : Function.Injective dihedralFourToGLTwoRat := by
  refine indexTwoLiftHom_injective_of_sep (dihedralReflectionPair 4)
    (dihedralFourRotToGLTwo ℚ) (glTwoReflMatrix ℚ)
    isCompatibleIndexTwoLift_dihedralFour_glTwo_rat ?_
    Matrix.GeneralLinearGroup.det ?_ ?_
  · rw [injective_iff_map_eq_one]
    intro δ h1
    rcases (mem_dihedralReflectionPair_kerSubgroup_iff 4 δ.1).mp δ.2 with ⟨i, hi⟩
    have hδ : δ = ⟨DihedralGroup.r i, rfl⟩ := Subtype.ext hi
    rw [hδ, dihedralFourRotToGLTwo_r] at h1
    rw [hδ]
    rcases zmodFour_cases i with rfl | rfl | rfl | rfl
    · rfl
    · change (glTwoSympMatrix ℚ) ^ 1 = 1 at h1
      exact absurd ((pow_one _).symm.trans h1) (glTwoSympMatrix_ne_one ℚ)
    · change (glTwoSympMatrix ℚ) ^ 2 = 1 at h1
      exact absurd ((glTwoSympMatrix_sq ℚ).symm.trans h1) glTwo_scalar_neg_one_rat_ne_one
    · change (glTwoSympMatrix ℚ) ^ 3 = 1 at h1
      have hmul : (glTwoSympMatrix ℚ) ^ 3 * glTwoSympMatrix ℚ = 1 := by
        rw [← pow_succ, glTwoSympMatrix_pow_four]
      rw [h1, one_mul] at hmul
      exact absurd hmul (glTwoSympMatrix_ne_one ℚ)
  · intro δ
    rcases (mem_dihedralReflectionPair_kerSubgroup_iff 4 δ.1).mp δ.2 with ⟨i, hi⟩
    have hδ : δ = ⟨DihedralGroup.r i, rfl⟩ := Subtype.ext hi
    rw [hδ, dihedralFourRotToGLTwo_r, map_pow]
    have hdet1 : Matrix.GeneralLinearGroup.det (glTwoSympMatrix ℚ) = 1 :=
      Units.ext (det_glTwoSympMatrix ℚ)
    rw [hdet1, one_pow]
  · intro hdet
    have hval : ((glTwoReflMatrix ℚ : Matrix (Fin 2) (Fin 2) ℚ)).det = (1 : ℚ) :=
      congrArg Units.val hdet
    rw [det_glTwoReflMatrix] at hval
    norm_num at hval

/-- Symplectic-sign kernel homomorphism on `zmodFourQuadraticCharPair.kerSubgroup` sending `1` to
`1` and `Multiplicative.ofAdd 2` to `(glTwoSympMatrix R) ^ 2 = -I_2`. -/
def zmodFourKerSignToGLTwo (R : Type*) [CommRing R] :
    zmodFourQuadraticCharPair.kerSubgroup →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun δ := (glTwoSympMatrix R) ^ (Multiplicative.toAdd δ.1).val
  map_one' := rfl
  map_mul' δ₁ δ₂ := by
    rw [Subgroup.coe_mul, toAdd_mul]
    exact pow_zmodFour_val_add (glTwoSympMatrix_pow_four R) _ _

/-- Concrete Producer 3 of `IsCompatibleIndexTwoLift`: symplectic-sign lift on
`zmodFourQuadraticCharPair` into `GL (Fin 2) ℚ` via `glTwoSympMatrix ℚ`. -/
theorem isCompatibleIndexTwoLift_zmodFour_symplectic_rat :
    IsCompatibleIndexTwoLift zmodFourQuadraticCharPair
      (zmodFourKerSignToGLTwo ℚ) (glTwoSympMatrix ℚ) := by
  constructor
  · change (glTwoSympMatrix ℚ) ^ 2 = (glTwoSympMatrix ℚ) ^ (2 : ZMod 4).val
    rfl
  · intro δ
    have hcomm : zmodFourQuadraticCharPair.conjAut δ = δ := by
      ext
      simp [QuadraticCharPair.conjAut_apply_coe, mul_comm, mul_assoc]
    rw [hcomm]
    change glTwoSympMatrix ℚ * (glTwoSympMatrix ℚ) ^ (Multiplicative.toAdd δ.1).val *
        (glTwoSympMatrix ℚ)⁻¹ = (glTwoSympMatrix ℚ) ^ (Multiplicative.toAdd δ.1).val
    rw [← pow_succ', pow_succ, mul_assoc, mul_inv_cancel, mul_one]

/-- Concrete symplectic-sign Schreier extension `Multiplicative (ZMod 4) →* GL (Fin 2) ℚ`. -/
def zmodFourSympToGLTwoRat :
    Multiplicative (ZMod 4) →* Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  indexTwoLiftHom zmodFourQuadraticCharPair (zmodFourKerSignToGLTwo ℚ) (glTwoSympMatrix ℚ)
    isCompatibleIndexTwoLift_zmodFour_symplectic_rat

/-!
### Concrete Producers of Linearly Disjoint Base-Change Pullbacks
-/

/-- Concrete Producer 1 of `QuadraticCharPair.pullback`: pulling back `complexQuadraticCharPair`
along `zmodTwoToComplexGal.comp (dihedralReflectionSignHom 4)` at `DihedralGroup.sr 0`. -/
noncomputable def dihedralViaComplexPullbackPair : QuadraticCharPair (DihedralGroup 4) :=
  complexQuadraticCharPair.pullback
    (zmodTwoToComplexGal.comp (dihedralReflectionSignHom 4)) (DihedralGroup.sr 0)
    (by simp [complexQuadraticCharPair])

/-- Concrete Producer 2 of `QuadraticCharPair.pullback`: soluble degree-3 linearly disjoint product
tower `DihedralGroup 4 × Multiplicative (ZMod 3) →* DihedralGroup 4` pulling back
`dihedralReflectionPair 4` at `(DihedralGroup.sr 0, Multiplicative.ofAdd 1)`. -/
def dihedralProductPullbackPair :
    QuadraticCharPair (DihedralGroup 4 × Multiplicative (ZMod 3)) :=
  (dihedralReflectionPair 4).pullback
    (MonoidHom.fst (DihedralGroup 4) (Multiplicative (ZMod 3)))
    (DihedralGroup.sr 0, Multiplicative.ofAdd 1) rfl

/-- Base-change verification on `dihedralProductPullbackPair`: pulling back `dihedralFourToGLTwoRat`
along `MonoidHom.fst` agrees identically with `indexTwoLiftHom` on the pulled-back pair. -/
theorem dihedralFourToGLTwoRat_comp_fst_eq_pullback_lift :
    dihedralFourToGLTwoRat.comp (MonoidHom.fst (DihedralGroup 4) (Multiplicative (ZMod 3))) =
      indexTwoLiftHom dihedralProductPullbackPair
        ((dihedralFourRotToGLTwo ℚ).comp
          ((dihedralReflectionPair 4).pullbackKerRes
            (MonoidHom.fst (DihedralGroup 4) (Multiplicative (ZMod 3)))
            (DihedralGroup.sr 0, Multiplicative.ofAdd 1) rfl))
        (glTwoReflMatrix ℚ)
        ((dihedralReflectionPair 4).isCompatibleIndexTwoLift_pullback
          (MonoidHom.fst (DihedralGroup 4) (Multiplicative (ZMod 3)))
          (DihedralGroup.sr 0, Multiplicative.ofAdd 1) rfl rfl
          (dihedralFourRotToGLTwo ℚ) (glTwoReflMatrix ℚ)
          isCompatibleIndexTwoLift_dihedralFour_glTwo_rat) :=
  (dihedralReflectionPair 4).indexTwoLiftHom_comp_pullback
    (MonoidHom.fst (DihedralGroup 4) (Multiplicative (ZMod 3)))
    (DihedralGroup.sr 0, Multiplicative.ofAdd 1) rfl rfl
    (dihedralFourRotToGLTwo ℚ) (glTwoReflMatrix ℚ)
    isCompatibleIndexTwoLift_dihedralFour_glTwo_rat

end ConcreteRealizations

/-!
## Sharpness and Obstruction Witnesses
-/

section SharpnessWitnesses

variable {Γ H : Type*} [Group Γ] [Group H]

/-- **Sharpness of the Square Cocycle Identity**: if `h_c ^ 2 ≠ r₀ P.conjSqElem`, then no group
homomorphism `r : Γ →* H` extends `r₀` with `r P.conjElem = h_c`. -/
theorem not_exists_lift_of_sq_ne (P : QuadraticCharPair Γ)
    (r₀ : P.kerSubgroup →* H) (h_c : H) (hsq : h_c ^ 2 ≠ r₀ P.conjSqElem) :
    ¬ ∃ r : Γ →* H, (∀ δ : P.kerSubgroup, r δ.1 = r₀ δ) ∧ r P.conjElem = h_c := by
  rintro ⟨r, hker, hc⟩
  exact hsq (isCompatibleIndexTwoLift_of_extension P r₀ h_c r hker hc).1

/-- **Sharpness of Conjugation Intertwining**: if `h_c * r₀ δ * h_c⁻¹ ≠ r₀ (P.conjAut δ)` for some
`δ : P.kerSubgroup`, then no group homomorphism `r : Γ →* H` extends `r₀` with
`r P.conjElem = h_c`. -/
theorem not_exists_lift_of_conj_ne (P : QuadraticCharPair Γ)
    (r₀ : P.kerSubgroup →* H) (h_c : H)
    (hconj : ∃ δ : P.kerSubgroup, h_c * r₀ δ * h_c⁻¹ ≠ r₀ (P.conjAut δ)) :
    ¬ ∃ r : Γ →* H, (∀ δ : P.kerSubgroup, r δ.1 = r₀ δ) ∧ r P.conjElem = h_c := by
  rintro ⟨r, hker, hc⟩
  rcases hconj with ⟨δ, hδ⟩
  exact hδ ((isCompatibleIndexTwoLift_of_extension P r₀ h_c r hker hc).2 δ)

/-- Concrete unconditional square-cocycle obstruction on `complexQuadraticCharPair`: conjugation
intertwining holds on `kerSubgroup = ⊥` for `glTwoSympMatrix ℚ`, yet `J ^ 2 = -I_2 ≠ I_2` blocks
any extending homomorphism `(ℂ ≃ₐ[ℝ] ℂ) →* GL (Fin 2) ℚ`. -/
theorem no_lift_complexGal_sympMatrix :
    (∀ δ : complexQuadraticCharPair.kerSubgroup,
      glTwoSympMatrix ℚ *
        (1 : complexQuadraticCharPair.kerSubgroup →* Matrix.GeneralLinearGroup (Fin 2) ℚ) δ *
        (glTwoSympMatrix ℚ)⁻¹ =
        (1 : complexQuadraticCharPair.kerSubgroup →* Matrix.GeneralLinearGroup (Fin 2) ℚ)
          (complexQuadraticCharPair.conjAut δ)) ∧
      ¬ ∃ r : (ℂ ≃ₐ[ℝ] ℂ) →* Matrix.GeneralLinearGroup (Fin 2) ℚ,
        (∀ δ : complexQuadraticCharPair.kerSubgroup, r δ.1 = 1) ∧
          r Complex.conjAe = glTwoSympMatrix ℚ := by
  refine ⟨fun _ => by simp, ?_⟩
  refine not_exists_lift_of_sq_ne complexQuadraticCharPair 1 (glTwoSympMatrix ℚ) ?_
  rw [glTwoSympMatrix_sq, MonoidHom.one_apply]
  exact glTwo_scalar_neg_one_rat_ne_one

/-- Concrete unconditional conjugation obstruction on `dihedralReflectionPair 4` ($D_8$): choosing
`r₀ = dihedralFourRotToGLTwo ℚ` and `h_c = 1` satisfies `1 ^ 2 = r₀ conjSqElem`, yet fails
conjugation compatibility at `DihedralGroup.r 1` and admits no lift `DihedralGroup 4 →* GL 2 ℚ`. -/
theorem no_lift_dihedralFour_trivialRefl :
    (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) ^ 2 =
        dihedralFourRotToGLTwo ℚ (dihedralReflectionPair 4).conjSqElem ∧
      ¬ ∃ r : DihedralGroup 4 →* Matrix.GeneralLinearGroup (Fin 2) ℚ,
        (∀ δ : (dihedralReflectionPair 4).kerSubgroup, r δ.1 = dihedralFourRotToGLTwo ℚ δ) ∧
          r (DihedralGroup.sr 0) = 1 := by
  constructor
  · have h1 : (dihedralReflectionPair 4).conjSqElem = 1 := by
      ext
      simp [QuadraticCharPair.conjSqElem_coe, dihedralReflectionPair, sq]
    rw [one_pow, h1, map_one]
  · refine not_exists_lift_of_conj_ne (dihedralReflectionPair 4)
      (dihedralFourRotToGLTwo ℚ) 1 ⟨⟨DihedralGroup.r 1, rfl⟩, ?_⟩
    intro hconj
    have haut : (dihedralReflectionPair 4).conjAut ⟨DihedralGroup.r 1, rfl⟩ =
        ⟨DihedralGroup.r (-1), rfl⟩ := Subtype.ext (dihedralReflectionPair_conjAut_r 4 1)
    rw [one_mul, inv_one, mul_one, haut, dihedralFourRotToGLTwo_r,
      dihedralFourRotToGLTwo_r] at hconj
    change (glTwoSympMatrix ℚ) ^ 1 = (glTwoSympMatrix ℚ) ^ 3 at hconj
    have hmul : (glTwoSympMatrix ℚ) ^ 2 = 1 := by
      calc
        (glTwoSympMatrix ℚ) ^ 2 =
            (glTwoSympMatrix ℚ) ^ 2 * (glTwoSympMatrix ℚ * (glTwoSympMatrix ℚ)⁻¹) := by
          rw [mul_inv_cancel, mul_one]
        _ = (glTwoSympMatrix ℚ) ^ 3 * (glTwoSympMatrix ℚ)⁻¹ := by rw [← mul_assoc, ← pow_succ]
        _ = (glTwoSympMatrix ℚ) ^ 1 * (glTwoSympMatrix ℚ)⁻¹ := by rw [← hconj]
        _ = 1 := by rw [pow_one, mul_inv_cancel]
    rw [glTwoSympMatrix_sq] at hmul
    exact glTwo_scalar_neg_one_rat_ne_one hmul

/-- **Non-Disjoint Base-Change Collapse**: restricting `P.signHom` along `P.kerSubgroup.subtype`
(modeling $F'^+ = E$) collapses identically to `1`. -/
@[scoped simp]
theorem signHom_comp_kerSubgroup_subtype_eq_one (P : QuadraticCharPair Γ) :
    P.signHom.comp P.kerSubgroup.subtype = 1 := by
  ext δ
  exact δ.2

/-- Along `P.kerSubgroup.subtype : P.kerSubgroup →* Γ`, `P.signHom.comp P.kerSubgroup.subtype` is
never surjective onto `Multiplicative (ZMod 2)`, and no odd coset representative exists in
`P.kerSubgroup`. -/
theorem not_surjective_signHom_comp_kerSubgroup_subtype (P : QuadraticCharPair Γ) :
    ¬ Function.Surjective (P.signHom.comp P.kerSubgroup.subtype) ∧
      ¬ ∃ c' : P.kerSubgroup,
        P.signHom (P.kerSubgroup.subtype c') = Multiplicative.ofAdd 1 := by
  constructor
  · intro hsurj
    rcases hsurj (Multiplicative.ofAdd 1) with ⟨δ, hδ⟩
    rw [signHom_comp_kerSubgroup_subtype_eq_one, MonoidHom.one_apply] at hδ
    exact ofAdd_one_ne_one hδ.symm
  · rintro ⟨c', hc'⟩
    have h1 : P.signHom (P.kerSubgroup.subtype c') = 1 := c'.2
    rw [h1] at hc'
    exact ofAdd_one_ne_one hc'.symm

end SharpnessWitnesses

end GaloisRepresentations.DisconnectedPolarizedGroup.QuadraticGaloisLift

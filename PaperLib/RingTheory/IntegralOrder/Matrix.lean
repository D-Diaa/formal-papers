module

public import TauCeti.RingTheory.IntegralOrder.Maximal

import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Functoriality, Direct Products, Matrix Orders, and Eichler Orders

This module develops functoriality, opposite-algebra duality, direct-product decompositions, and
binary intersections for `R`-orders, maximal `R`-orders, and Eichler `R`-orders in `F`-algebras
building on `TauCeti.RingTheory.IntegralOrder.Basic` and
`TauCeti.RingTheory.IntegralOrder.Maximal`, together with the arithmetic of standard matrix orders
and upper congruence Eichler subalgebras (all proved under standard Lean axioms):

1. **Inner algebra automorphisms (`PaperLib.Units.conjAlgEquiv`)**: packages conjugation
   `x ↦ u * x * u⁻¹` by a unit `u : Aˣ` of an `R`-algebra `A` over a commutative semiring `R` as
   an `R`-algebra equivalence `A ≃ₐ[R] A`, with inverse `PaperLib.Units.conjAlgEquiv R u⁻¹`,
   identity law, and composition law.
2. **Eichler orders, isomorphism transport, opposite algebras, and direct products**: defines
   `PaperLib.IntegralOrder.IsEichlerOrder F Λ` as an intersection `O₁ ⊓ O₂` of two maximal
   `R`-orders over `F`, proves invariance of `IsOrder`, `IsMaximalOrder`, and `IsEichlerOrder`
   along `F`-algebra equivalences, inner automorphisms, and opposite algebras, and proves the full
   splitting of `IsOrder` and `IsMaximalOrder` in binary direct products `E₁ × E₂`.
3. **Intersections of orders and commutative rigidity**: proves that over a Noetherian ring `R`
   with fraction field `F`, binary intersections of `R`-orders (and hence all Eichler `R`-orders)
   are `R`-orders, while in commutative algebras whose integral closure is an `R`-order, Eichler
   orders coincide with maximal orders and with `integralClosure R E`.
4. **Standard matrix orders, upper congruence Eichler orders, and hierarchy witnesses**: defines
   `PaperLib.IntegralOrder.matrixOrder R F n` (`M_n(R) ⊆ M_n(F)`) and proves its maximality over
   any integrally closed domain `R` with fraction field `F` without trace or characteristic
   hypotheses; defines `PaperLib.IntegralOrder.eichlerUpperOrder R F I` (`B_0(I) ⊆ M_2(F)`),
   realizes principal congruence subalgebras `B_0(π R)` as intersections of `M_2(R)` with its
   conjugate by `PaperLib.IntegralOrder.diagOneElemUnit`, and exhibits concrete witnesses over `ℤ`
   and `ℚ` separating arbitrary subalgebras, orders, Eichler orders, and distinct maximal orders.

## Main declarations

- `PaperLib.Units.conjAlgEquiv`, `PaperLib.Units.conjAlgEquiv_def`,
  `PaperLib.Units.conjAlgEquiv_apply`, `PaperLib.Units.conjAlgEquiv_symm_apply`,
  `PaperLib.Units.conjAlgEquiv_symm`, `PaperLib.Units.conjAlgEquiv_one`,
  `PaperLib.Units.conjAlgEquiv_mul`: unit conjugation as an `R`-algebra automorphism.
- `PaperLib.IntegralOrder.IsEichlerOrder`, `PaperLib.IntegralOrder.isEichlerOrder_def`,
  `PaperLib.IntegralOrder.isEichlerOrder_iff`: Eichler `R`-orders over `F`.
- `PaperLib.IntegralOrder.IsOrder.map_algEquiv`,
  `PaperLib.IntegralOrder.isOrder_map_algEquiv_iff`,
  `PaperLib.IntegralOrder.IsMaximalOrder.map_algEquiv`,
  `PaperLib.IntegralOrder.isMaximalOrder_map_algEquiv_iff`,
  `PaperLib.IntegralOrder.IsEichlerOrder.map_algEquiv`,
  `PaperLib.IntegralOrder.isEichlerOrder_map_algEquiv_iff`,
  `PaperLib.IntegralOrder.isOrder_map_conjAlgEquiv_iff`,
  `PaperLib.IntegralOrder.isMaximalOrder_map_conjAlgEquiv_iff`,
  `PaperLib.IntegralOrder.isEichlerOrder_map_conjAlgEquiv_iff`: isomorphism and conjugation
  transport.
- `PaperLib.IntegralOrder.isMaximalOrder_op_iff`,
  `PaperLib.IntegralOrder.isEichlerOrder_op_iff`: duality in the opposite algebra `Eᵐᵒᵖ`.
- `PaperLib.IntegralOrder.IsOrder.fst`, `PaperLib.IntegralOrder.IsOrder.snd`,
  `PaperLib.IntegralOrder.le_prod_map_fst_snd`, `PaperLib.IntegralOrder.IsOrder.prod`,
  `PaperLib.IntegralOrder.isOrder_prod_iff`, `PaperLib.IntegralOrder.IsMaximalOrder.prod`,
  `PaperLib.IntegralOrder.isMaximalOrder_prod_iff`,
  `PaperLib.IntegralOrder.eq_prod_map_fst_snd_of_isMaximalOrder`,
  `PaperLib.IntegralOrder.isMaximalOrder_fst_of_isMaximalOrder`,
  `PaperLib.IntegralOrder.isMaximalOrder_snd_of_isMaximalOrder`: direct-product splitting.
- `PaperLib.IntegralOrder.IsMaximalOrder.isEichlerOrder`, `PaperLib.IntegralOrder.IsOrder.inf`,
  `PaperLib.IntegralOrder.IsEichlerOrder.isOrder`,
  `PaperLib.IntegralOrder.isEichlerOrder_iff_isMaximalOrder_of_isOrder_integralClosure`,
  `PaperLib.IntegralOrder.isEichlerOrder_iff_eq_integralClosure`: intersections and commutative
  rigidity.
- `PaperLib.IntegralOrder.matrixOrder`, `PaperLib.IntegralOrder.mem_matrixOrder_iff`,
  `PaperLib.IntegralOrder.single_one_mem_matrixOrder`,
  `PaperLib.IntegralOrder.toSubmodule_matrixOrder`,
  `PaperLib.IntegralOrder.matrixOrder_isOrder`,
  `PaperLib.IntegralOrder.matrixOrder_isMaximalOrder`: standard matrix orders and maximality.
- `PaperLib.IntegralOrder.eichlerUpperOrder`, `PaperLib.IntegralOrder.mem_eichlerUpperOrder_iff`,
  `PaperLib.IntegralOrder.eichlerUpperOrder_le_matrixOrder`,
  `PaperLib.IntegralOrder.eichlerUpperOrder_top`, `PaperLib.IntegralOrder.diagOneElemUnit`,
  `PaperLib.IntegralOrder.eichlerUpperOrder_span_singleton_eq_inf`,
  `PaperLib.IntegralOrder.isEichlerOrder_eichlerUpperOrder_span_singleton`,
  `PaperLib.IntegralOrder.eichlerUpperOrder_span_singleton_lt_matrixOrder`,
  `PaperLib.IntegralOrder.not_isMaximalOrder_eichlerUpperOrder_span_singleton`: upper congruence
  Eichler orders in `M_2(F)`.
- `PaperLib.IntegralOrder.not_isOrder_bot_matrix_fin_two`,
  `PaperLib.IntegralOrder.groupRing_int_zmod_two_isOrder_and_not_isEichlerOrder`,
  `PaperLib.IntegralOrder.exists_isOrder_and_not_isEichlerOrder`,
  `PaperLib.IntegralOrder.eichlerUpperOrder_int_two_isEichlerOrder_and_not_isMaximalOrder`,
  `PaperLib.IntegralOrder.exists_isEichlerOrder_and_not_isMaximalOrder`,
  `PaperLib.IntegralOrder.matrixOrder_int_fin_two_ne_conj_two`: concrete `[Nontrivial]` witnesses
  over `ℤ` and `ℚ`.

## References

- I. Reiner, *Maximal Orders*, London Mathematical Society Monographs, New Series 28,
  Oxford University Press, 2003 (`DOI: 10.1093/oso/9780198526735.001.0001`).
- J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021
  (`DOI: 10.1007/978-3-030-56694-4`).
- A. K. Pizer, *Type numbers of Eichler orders*, Journal für die reine und angewandte
  Mathematik 264 (1973) (`DOI: 10.1515/crll.1973.264.76`).
-/

public section

open Module Submodule

open scoped nonZeroDivisors

/-! ### 1. Inner algebra automorphisms by units -/

namespace PaperLib.Units

section ConjAlgEquiv

variable (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The inner `R`-algebra automorphism of an `R`-algebra `A` determined by a unit `u : Aˣ`,
acting via `x ↦ u * x * u⁻¹`. -/
def conjAlgEquiv (u : Aˣ) : A ≃ₐ[R] A where
  toFun x := (u : A) * x * (↑u⁻¹ : A)
  invFun x := (↑u⁻¹ : A) * x * (u : A)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes r (u : A), mul_assoc, _root_.Units.mul_inv, mul_one]

/-- Explicit underlying function of `PaperLib.Units.conjAlgEquiv`. -/
theorem conjAlgEquiv_def (u : Aˣ) :
    (conjAlgEquiv R u : A → A) = fun x ↦ (u : A) * x * (↑u⁻¹ : A) := by rfl

/-- Applying `PaperLib.Units.conjAlgEquiv R u` sends `x` to `u * x * u⁻¹`. -/
@[simp, grind =]
theorem conjAlgEquiv_apply (u : Aˣ) (x : A) :
    conjAlgEquiv R u x = (u : A) * x * (↑u⁻¹ : A) := by rfl

/-- Applying `(PaperLib.Units.conjAlgEquiv R u).symm` sends `x` to `u⁻¹ * x * u`. -/
@[simp, grind =]
theorem conjAlgEquiv_symm_apply (u : Aˣ) (x : A) :
    (conjAlgEquiv R u).symm x = (↑u⁻¹ : A) * x * (u : A) := by rfl

/-- The inverse of the inner `R`-algebra automorphism `PaperLib.Units.conjAlgEquiv R u` is
conjugation by `u⁻¹`. -/
theorem conjAlgEquiv_symm (u : Aˣ) : (conjAlgEquiv R u).symm = conjAlgEquiv R u⁻¹ := by
  ext x; simp

/-- Conjugation by `1 : Aˣ` is the identity `R`-algebra equivalence `AlgEquiv.refl`. -/
@[simp]
theorem conjAlgEquiv_one : conjAlgEquiv R (1 : Aˣ) = AlgEquiv.refl := by
  ext x; simp

/-- Conjugation by `u * v` equals `PaperLib.Units.conjAlgEquiv R v` followed by
`PaperLib.Units.conjAlgEquiv R u`. -/
theorem conjAlgEquiv_mul (u v : Aˣ) :
    conjAlgEquiv R (u * v) = (conjAlgEquiv R v).trans (conjAlgEquiv R u) := by
  ext x; simp [mul_inv_rev, mul_assoc]

end ConjAlgEquiv

end PaperLib.Units

namespace PaperLib.IntegralOrder

open TauCeti.IntegralOrder

/-! ### 2. Eichler orders, isomorphism transport, opposite duality, and direct products -/

section EichlerDef

/-- An `R`-subalgebra `Λ` of a ring `E` with `F`-algebra structure is an Eichler `R`-order over
`F` if it is the binary intersection `O₁ ⊓ O₂` of two maximal `R`-orders `O₁, O₂` in `E` over `F`.
-/
def IsEichlerOrder (F : Type*) {R E : Type*} [CommRing R] [CommRing F] [Ring E]
    [Algebra F E] [Algebra R E] (Λ : Subalgebra R E) : Prop :=
  ∃ O₁ O₂ : Subalgebra R E, IsMaximalOrder F O₁ ∧ IsMaximalOrder F O₂ ∧ Λ = O₁ ⊓ O₂

/-- Explicit definition of `PaperLib.IntegralOrder.IsEichlerOrder`. -/
theorem isEichlerOrder_def (F : Type*) {R E : Type*} [CommRing R] [CommRing F] [Ring E]
    [Algebra F E] [Algebra R E] (Λ : Subalgebra R E) :
    IsEichlerOrder F Λ =
      (∃ O₁ O₂ : Subalgebra R E, IsMaximalOrder F O₁ ∧ IsMaximalOrder F O₂ ∧ Λ = O₁ ⊓ O₂) := by
  rfl

/-- An `R`-subalgebra `Λ` of `E` is an Eichler `R`-order over `F` if and only if it is the
intersection `O₁ ⊓ O₂` of two maximal `R`-orders over `F`. -/
@[grind =]
theorem isEichlerOrder_iff {R F E : Type*} [CommRing R] [CommRing F] [Ring E]
    [Algebra F E] [Algebra R E] {Λ : Subalgebra R E} :
    IsEichlerOrder F Λ ↔
      ∃ O₁ O₂ : Subalgebra R E, IsMaximalOrder F O₁ ∧ IsMaximalOrder F O₂ ∧ Λ = O₁ ⊓ O₂ := by
  rfl

/-- Every maximal `R`-order in `E` over `F` is an Eichler `R`-order via `Λ = Λ ⊓ Λ`. -/
theorem IsMaximalOrder.isEichlerOrder {R F E : Type*} [CommRing R] [CommRing F] [Ring E]
    [Algebra F E] [Algebra R E] {Λ : Subalgebra R E}
    (h : IsMaximalOrder F Λ) : IsEichlerOrder F Λ :=
  ⟨Λ, Λ, h, h, (inf_idem Λ).symm⟩

end EichlerDef

private lemma finite_map_subalgebra {R E E' : Type*} [CommRing R] [Ring E] [Ring E']
    [Algebra R E] [Algebra R E'] (Λ : Subalgebra R E) [Module.Finite R Λ] (f : E →ₐ[R] E') :
    Module.Finite R (Λ.map f) := by
  let g : Λ →ₗ[R] Λ.map f :=
    { toFun x := ⟨f x.1, x.1, x.2, rfl⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  exact Module.Finite.of_surjective g fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩

section AlgEquivTransport

variable {R F E E' : Type*} [CommRing R] [CommRing F] [Ring E] [Ring E']
  [Algebra R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
  [Algebra F E'] [Algebra R E'] [IsScalarTower R F E']

private lemma map_symm_map_restrictScalars (e : E ≃ₐ[F] E') (Λ : Subalgebra R E) :
    (Λ.map (e.restrictScalars R).toAlgHom).map (e.symm.restrictScalars R).toAlgHom = Λ := by
  ext x; simp

/-- Any `F`-algebra equivalence `e : E ≃ₐ[F] E'` carries an `R`-order `Λ` in `E` over `F` to an
`R`-order in `E'` over `F`. -/
theorem IsOrder.map_algEquiv {Λ : Subalgebra R E} (h : IsOrder F Λ) (e : E ≃ₐ[F] E') :
    IsOrder F (Λ.map (e.restrictScalars R).toAlgHom) := by
  rw [isOrder_iff] at h ⊢
  obtain ⟨hfin, hspan⟩ := h
  have : Module.Finite R Λ := hfin
  refine ⟨finite_map_subalgebra Λ (e.restrictScalars R).toAlgHom, ?_⟩
  have hset : ((Λ.map (e.restrictScalars R).toAlgHom : Subalgebra R E') : Set E') =
      e.toLinearMap '' (Λ : Set E) := by ext y; simp
  rw [hset, ← LinearMap.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top]
  exact e.surjective

/-- An `F`-algebra equivalence `e : E ≃ₐ[F] E'` preserves and reflects `R`-orders over `F`. -/
theorem isOrder_map_algEquiv_iff (e : E ≃ₐ[F] E') {Λ : Subalgebra R E} :
    IsOrder F (Λ.map (e.restrictScalars R).toAlgHom) ↔ IsOrder F Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsOrder.map_algEquiv h e⟩
  rw [← map_symm_map_restrictScalars e Λ]
  exact IsOrder.map_algEquiv h e.symm

/-- Any `F`-algebra equivalence `e : E ≃ₐ[F] E'` carries a maximal `R`-order `Λ` in `E` over `F`
to a maximal `R`-order in `E'` over `F`. -/
theorem IsMaximalOrder.map_algEquiv {Λ : Subalgebra R E} (h : IsMaximalOrder F Λ)
    (e : E ≃ₐ[F] E') : IsMaximalOrder F (Λ.map (e.restrictScalars R).toAlgHom) := by
  rw [isMaximalOrder_iff_maximal] at h ⊢
  refine ⟨IsOrder.map_algEquiv h.prop e, fun Γ' hΓ' hle y hy ↦ ?_⟩
  have hle' : Λ ≤ Γ'.map (e.symm.restrictScalars R).toAlgHom := by
    rw [← map_symm_map_restrictScalars e Λ]
    exact Subalgebra.map_mono hle
  exact ⟨e.symm y, h.2 (IsOrder.map_algEquiv hΓ' e.symm) hle' ⟨y, hy, rfl⟩,
    e.apply_symm_apply y⟩

/-- An `F`-algebra equivalence `e : E ≃ₐ[F] E'` preserves and reflects maximal `R`-orders over
`F`. -/
theorem isMaximalOrder_map_algEquiv_iff (e : E ≃ₐ[F] E') {Λ : Subalgebra R E} :
    IsMaximalOrder F (Λ.map (e.restrictScalars R).toAlgHom) ↔ IsMaximalOrder F Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsMaximalOrder.map_algEquiv h e⟩
  rw [← map_symm_map_restrictScalars e Λ]
  exact IsMaximalOrder.map_algEquiv h e.symm

/-- Any `F`-algebra equivalence `e : E ≃ₐ[F] E'` carries an Eichler `R`-order `Λ` in `E` over `F`
to an Eichler `R`-order in `E'` over `F`. -/
theorem IsEichlerOrder.map_algEquiv {Λ : Subalgebra R E} (h : IsEichlerOrder F Λ)
    (e : E ≃ₐ[F] E') : IsEichlerOrder F (Λ.map (e.restrictScalars R).toAlgHom) := by
  obtain ⟨O₁, O₂, hO₁, hO₂, rfl⟩ := isEichlerOrder_iff.1 h
  refine ⟨O₁.map (e.restrictScalars R).toAlgHom, O₂.map (e.restrictScalars R).toAlgHom,
    IsMaximalOrder.map_algEquiv hO₁ e, IsMaximalOrder.map_algEquiv hO₂ e, le_antisymm
      (le_inf (Subalgebra.map_mono inf_le_left) (Subalgebra.map_mono inf_le_right)) ?_⟩
  rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx⟩⟩
  have hxx : x₂ = x₁ := e.injective hx
  exact ⟨x₁, ⟨hx₁, hxx ▸ hx₂⟩, rfl⟩

/-- An `F`-algebra equivalence `e : E ≃ₐ[F] E'` preserves and reflects Eichler `R`-orders over
`F`. -/
theorem isEichlerOrder_map_algEquiv_iff (e : E ≃ₐ[F] E') {Λ : Subalgebra R E} :
    IsEichlerOrder F (Λ.map (e.restrictScalars R).toAlgHom) ↔ IsEichlerOrder F Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_algEquiv e⟩
  rw [← map_symm_map_restrictScalars e Λ]
  exact h.map_algEquiv e.symm

end AlgEquivTransport

section ConjAndOpposite

variable {R F E : Type*} [CommRing R] [CommRing F] [Ring E]
  [Algebra R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

/-- Conjugation by any unit `u : Eˣ` preserves and reflects `R`-orders over `F`. -/
theorem isOrder_map_conjAlgEquiv_iff (u : Eˣ) {Λ : Subalgebra R E} :
    IsOrder F (Λ.map ((PaperLib.Units.conjAlgEquiv F u).restrictScalars R).toAlgHom) ↔
      IsOrder F Λ :=
  isOrder_map_algEquiv_iff (PaperLib.Units.conjAlgEquiv F u)

/-- Conjugation by any unit `u : Eˣ` preserves and reflects maximal `R`-orders over `F`. -/
theorem isMaximalOrder_map_conjAlgEquiv_iff (u : Eˣ) {Λ : Subalgebra R E} :
    IsMaximalOrder F (Λ.map ((PaperLib.Units.conjAlgEquiv F u).restrictScalars R).toAlgHom) ↔
      IsMaximalOrder F Λ :=
  isMaximalOrder_map_algEquiv_iff (PaperLib.Units.conjAlgEquiv F u)

/-- Conjugation by any unit `u : Eˣ` preserves and reflects Eichler `R`-orders over `F`. -/
theorem isEichlerOrder_map_conjAlgEquiv_iff (u : Eˣ) {Λ : Subalgebra R E} :
    IsEichlerOrder F (Λ.map ((PaperLib.Units.conjAlgEquiv F u).restrictScalars R).toAlgHom) ↔
      IsEichlerOrder F Λ :=
  isEichlerOrder_map_algEquiv_iff (PaperLib.Units.conjAlgEquiv F u)

omit [Algebra R F] [IsScalarTower R F E] in
/-- An `R`-subalgebra `Λ.op` of `Eᵐᵒᵖ` is a maximal `R`-order over `F` if and only if `Λ` is a
maximal `R`-order in `E` over `F`. -/
theorem isMaximalOrder_op_iff {Λ : Subalgebra R E} :
    IsMaximalOrder F Λ.op ↔ IsMaximalOrder F Λ := by
  rw [isMaximalOrder_iff_maximal, isMaximalOrder_iff_maximal]
  refine ⟨fun ⟨hop, hmax⟩ ↦ ⟨isOrder_op_iff.1 hop, fun Γ hΓ hle ↦ ?_⟩,
    fun ⟨hΛ, hmax⟩ ↦ ⟨isOrder_op_iff.2 hΛ, fun Γ' hΓ' hle x hx ↦ ?_⟩⟩
  · have hle' : Λ.op ≤ Γ.op := fun x hx ↦ Subalgebra.mem_op.2 (hle (Subalgebra.mem_op.1 hx))
    have hge := hmax (isOrder_op_iff.2 hΓ) hle'
    exact fun x hx ↦ Subalgebra.mem_op.1 (hge (Subalgebra.mem_op.2 hx))
  · have hle' : Λ ≤ Γ'.unop := fun y hy ↦ Subalgebra.mem_unop.2 (hle (Subalgebra.mem_op.2 hy))
    have hge := hmax (by simpa using isOrder_op_iff.1 hΓ') hle'
    exact Subalgebra.mem_op.2 (hge (Subalgebra.mem_unop.2 (by simpa using hx)))

omit [Algebra R F] [IsScalarTower R F E] in
/-- An `R`-subalgebra `Λ.op` of `Eᵐᵒᵖ` is an Eichler `R`-order over `F` if and only if `Λ` is an
Eichler `R`-order in `E` over `F`. -/
theorem isEichlerOrder_op_iff {Λ : Subalgebra R E} :
    IsEichlerOrder F Λ.op ↔ IsEichlerOrder F Λ := by
  rw [isEichlerOrder_iff, isEichlerOrder_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨O₁, O₂, hO₁, hO₂, heq⟩
    refine ⟨O₁.unop, O₂.unop, isMaximalOrder_op_iff.1 (by simpa using hO₁),
      isMaximalOrder_op_iff.1 (by simpa using hO₂), ?_⟩
    ext x
    have hx := SetLike.ext_iff.1 heq (MulOpposite.op x)
    simpa [Algebra.mem_inf] using hx
  · rintro ⟨O₁, O₂, hO₁, hO₂, rfl⟩
    refine ⟨O₁.op, O₂.op, isMaximalOrder_op_iff.2 hO₁, isMaximalOrder_op_iff.2 hO₂, ?_⟩
    ext x
    simp [Algebra.mem_inf]

end ConjAndOpposite

section DirectProduct

variable {R F E₁ E₂ : Type*} [CommRing R] [CommRing F] [Ring E₁] [Ring E₂]
  [Algebra F E₁] [Algebra R E₁] [Algebra F E₂] [Algebra R E₂]

/-- Projecting an `R`-order `Γ ⊆ E₁ × E₂` along `AlgHom.fst R E₁ E₂` yields an `R`-order in `E₁`
over `F`. -/
theorem IsOrder.fst {Γ : Subalgebra R (E₁ × E₂)} (h : IsOrder F Γ) :
    IsOrder F (Γ.map (AlgHom.fst R E₁ E₂)) := by
  rw [isOrder_iff] at h ⊢
  obtain ⟨hfin, hspan⟩ := h
  have : Module.Finite R Γ := hfin
  refine ⟨finite_map_subalgebra Γ (AlgHom.fst R E₁ E₂), ?_⟩
  have hset : ((Γ.map (AlgHom.fst R E₁ E₂) : Subalgebra R E₁) : Set E₁) =
      LinearMap.fst F E₁ E₂ '' (Γ : Set (E₁ × E₂)) := by ext x; simp
  rw [hset, ← LinearMap.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top]
  exact Prod.fst_surjective

/-- Projecting an `R`-order `Γ ⊆ E₁ × E₂` along `AlgHom.snd R E₁ E₂` yields an `R`-order in `E₂`
over `F`. -/
theorem IsOrder.snd {Γ : Subalgebra R (E₁ × E₂)} (h : IsOrder F Γ) :
    IsOrder F (Γ.map (AlgHom.snd R E₁ E₂)) := by
  rw [isOrder_iff] at h ⊢
  obtain ⟨hfin, hspan⟩ := h
  have : Module.Finite R Γ := hfin
  refine ⟨finite_map_subalgebra Γ (AlgHom.snd R E₁ E₂), ?_⟩
  have hset : ((Γ.map (AlgHom.snd R E₁ E₂) : Subalgebra R E₂) : Set E₂) =
      LinearMap.snd F E₁ E₂ '' (Γ : Set (E₁ × E₂)) := by ext y; simp
  rw [hset, ← LinearMap.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top]
  exact Prod.snd_surjective

omit [CommRing F] [Algebra F E₁] [Algebra F E₂] in
/-- Every `R`-subalgebra `Γ ⊆ E₁ × E₂` is contained in the product of its coordinate projections. -/
theorem le_prod_map_fst_snd (Γ : Subalgebra R (E₁ × E₂)) :
    Γ ≤ (Γ.map (AlgHom.fst R E₁ E₂)).prod (Γ.map (AlgHom.snd R E₁ E₂)) :=
  fun z hz ↦ ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩

private lemma map_fst_prod_self (Λ₁ : Subalgebra R E₁) (Λ₂ : Subalgebra R E₂) :
    (Λ₁.prod Λ₂).map (AlgHom.fst R E₁ E₂) = Λ₁ :=
  le_antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz.1) (fun x hx ↦ ⟨(x, 0), ⟨hx, Λ₂.zero_mem⟩, rfl⟩)

private lemma map_snd_prod_self (Λ₁ : Subalgebra R E₁) (Λ₂ : Subalgebra R E₂) :
    (Λ₁.prod Λ₂).map (AlgHom.snd R E₁ E₂) = Λ₂ :=
  le_antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz.2) (fun y hy ↦ ⟨(0, y), ⟨Λ₁.zero_mem, hy⟩, rfl⟩)

/-- The direct product `Λ₁.prod Λ₂` of two `R`-orders over `F` is an `R`-order in `E₁ × E₂` over
`F`. -/
theorem IsOrder.prod {Λ₁ : Subalgebra R E₁} {Λ₂ : Subalgebra R E₂}
    (h₁ : IsOrder F Λ₁) (h₂ : IsOrder F Λ₂) : IsOrder F (Λ₁.prod Λ₂) := by
  rw [isOrder_iff] at h₁ h₂ ⊢
  obtain ⟨hfin₁, hspan₁⟩ := h₁
  obtain ⟨hfin₂, hspan₂⟩ := h₂
  have : Module.Finite R Λ₁ := hfin₁
  have : Module.Finite R Λ₂ := hfin₂
  refine ⟨?_, eq_top_iff.2 ?_⟩
  · let e : (↥Λ₁ × ↥Λ₂) ≃ₗ[R] ↥(Λ₁.prod Λ₂) :=
      { toFun p := ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
        invFun z := (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
        left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    exact Module.Finite.equiv e
  · rintro ⟨y₁, y₂⟩ -
    have hy₁ : (y₁, (0 : E₂)) ∈ span F ((Λ₁.prod Λ₂ : Subalgebra R (E₁ × E₂)) : Set (E₁ × E₂)) := by
      refine span_mono (s := LinearMap.inl F E₁ E₂ '' (Λ₁ : Set E₁))
        (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hx, Λ₂.zero_mem⟩) ?_
      rw [← LinearMap.map_span, hspan₁]
      exact ⟨y₁, trivial, rfl⟩
    have hy₂ : ((0 : E₁), y₂) ∈ span F ((Λ₁.prod Λ₂ : Subalgebra R (E₁ × E₂)) : Set (E₁ × E₂)) := by
      refine span_mono (s := LinearMap.inr F E₁ E₂ '' (Λ₂ : Set E₂))
        (by rintro _ ⟨y, hy, rfl⟩; exact ⟨Λ₁.zero_mem, hy⟩) ?_
      rw [← LinearMap.map_span, hspan₂]
      exact ⟨y₂, trivial, rfl⟩
    simpa using add_mem hy₁ hy₂

/-- A product subalgebra `Λ₁.prod Λ₂ ⊆ E₁ × E₂` is an `R`-order over `F` if and only if both `Λ₁`
and `Λ₂` are `R`-orders over `F`. -/
theorem isOrder_prod_iff {Λ₁ : Subalgebra R E₁} {Λ₂ : Subalgebra R E₂} :
    IsOrder F (Λ₁.prod Λ₂) ↔ IsOrder F Λ₁ ∧ IsOrder F Λ₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ IsOrder.prod h₁ h₂⟩
  · rw [← map_fst_prod_self Λ₁ Λ₂]; exact IsOrder.fst h
  · rw [← map_snd_prod_self Λ₁ Λ₂]; exact IsOrder.snd h

/-- The direct product `Λ₁.prod Λ₂` of two maximal `R`-orders over `F` is a maximal `R`-order in
`E₁ × E₂` over `F`. -/
theorem IsMaximalOrder.prod {Λ₁ : Subalgebra R E₁} {Λ₂ : Subalgebra R E₂}
    (h₁ : IsMaximalOrder F Λ₁) (h₂ : IsMaximalOrder F Λ₂) :
    IsMaximalOrder F (Λ₁.prod Λ₂) := by
  rw [isMaximalOrder_iff_maximal] at h₁ h₂ ⊢
  refine ⟨IsOrder.prod h₁.prop h₂.prop, fun Γ hΓ hle ↦ ?_⟩
  have hle₁ : Λ₁ ≤ Γ.map (AlgHom.fst R E₁ E₂) := by
    rw [← map_fst_prod_self Λ₁ Λ₂]; exact Subalgebra.map_mono hle
  have hle₂ : Λ₂ ≤ Γ.map (AlgHom.snd R E₁ E₂) := by
    rw [← map_snd_prod_self Λ₁ Λ₂]; exact Subalgebra.map_mono hle
  exact (le_prod_map_fst_snd Γ).trans
    fun z hz ↦ ⟨h₁.2 (IsOrder.fst hΓ) hle₁ hz.1, h₂.2 (IsOrder.snd hΓ) hle₂ hz.2⟩

/-- A product subalgebra `Λ₁.prod Λ₂ ⊆ E₁ × E₂` is a maximal `R`-order over `F` if and only if both
`Λ₁` and `Λ₂` are maximal `R`-orders over `F`. -/
theorem isMaximalOrder_prod_iff {Λ₁ : Subalgebra R E₁} {Λ₂ : Subalgebra R E₂} :
    IsMaximalOrder F (Λ₁.prod Λ₂) ↔ IsMaximalOrder F Λ₁ ∧ IsMaximalOrder F Λ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ IsMaximalOrder.prod h₁ h₂⟩
  obtain ⟨h₁, h₂⟩ := isOrder_prod_iff.1 h.isOrder
  rw [isMaximalOrder_iff_maximal] at h
  refine ⟨isMaximalOrder_iff_maximal.2 ⟨h₁, fun O₁ hO₁ hle₁ x hx ↦ ?_⟩,
    isMaximalOrder_iff_maximal.2 ⟨h₂, fun O₂ hO₂ hle₂ y hy ↦ ?_⟩⟩
  · exact (@h.2 _ (IsOrder.prod hO₁ h₂) (fun z hz ↦ ⟨hle₁ hz.1, hz.2⟩)
      (x, 0) ⟨hx, Λ₂.zero_mem⟩).1
  · exact (@h.2 _ (IsOrder.prod h₁ hO₂) (fun z hz ↦ ⟨hz.1, hle₂ hz.2⟩)
      (0, y) ⟨Λ₁.zero_mem, hy⟩).2

/-- Every maximal `R`-order `Γ ⊆ E₁ × E₂` over `F` decomposes as the product of its coordinate
projections `(Γ.map (AlgHom.fst R E₁ E₂)).prod (Γ.map (AlgHom.snd R E₁ E₂))`. -/
theorem eq_prod_map_fst_snd_of_isMaximalOrder {Γ : Subalgebra R (E₁ × E₂)}
    (h : IsMaximalOrder F Γ) :
    Γ = (Γ.map (AlgHom.fst R E₁ E₂)).prod (Γ.map (AlgHom.snd R E₁ E₂)) :=
  have hle := le_prod_map_fst_snd Γ
  le_antisymm hle
    ((isMaximalOrder_iff_maximal.1 h).2
      (IsOrder.prod (IsOrder.fst h.isOrder) (IsOrder.snd h.isOrder)) hle)

/-- For any maximal `R`-order `Γ ⊆ E₁ × E₂` over `F`, its first projection
`Γ.map (AlgHom.fst R E₁ E₂)` is a maximal `R`-order in `E₁` over `F`. -/
theorem isMaximalOrder_fst_of_isMaximalOrder {Γ : Subalgebra R (E₁ × E₂)}
    (h : IsMaximalOrder F Γ) : IsMaximalOrder F (Γ.map (AlgHom.fst R E₁ E₂)) :=
  (isMaximalOrder_prod_iff.1 (eq_prod_map_fst_snd_of_isMaximalOrder h ▸ h)).1

/-- For any maximal `R`-order `Γ ⊆ E₁ × E₂` over `F`, its second projection
`Γ.map (AlgHom.snd R E₁ E₂)` is a maximal `R`-order in `E₂` over `F`. -/
theorem isMaximalOrder_snd_of_isMaximalOrder {Γ : Subalgebra R (E₁ × E₂)}
    (h : IsMaximalOrder F Γ) : IsMaximalOrder F (Γ.map (AlgHom.snd R E₁ E₂)) :=
  (isMaximalOrder_prod_iff.1 (eq_prod_map_fst_snd_of_isMaximalOrder h ▸ h)).2

end DirectProduct

/-! ### 3. Intersections of orders and commutative rigidity of Eichler orders -/

section Intersection

variable {R F E : Type*} [CommRing R] [IsNoetherianRing R] [Field F] [Ring E]
  [Algebra R F] [IsFractionRing R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

/-- Over a Noetherian commutative ring `R` with fraction field `F`, the intersection `Λ ⊓ Γ` of two
`R`-orders in `E` over `F` is an `R`-order in `E` over `F`. -/
theorem IsOrder.inf {Λ Γ : Subalgebra R E} (hΛ : IsOrder F Λ) (hΓ : IsOrder F Γ) :
    IsOrder F (Λ ⊓ Γ) := by
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := F)).2 (Field.toIsField F)
  refine isOrder_iff.2 ⟨Module.Finite.iff_fg.2
    ((Module.Finite.iff_fg.1 hΛ.finite).of_le
      (Subalgebra.toSubmodule.monotone (inf_le_left : Λ ⊓ Γ ≤ Λ))),
    eq_top_iff.2 fun x _ ↦ ?_⟩
  · obtain ⟨a, ha, hax⟩ := (fg_span_singleton (R := R) x).exists_smul_mem_of_le_span
      (F := F) (M := Subalgebra.toSubmodule Λ) R⁰ (fun v _ ↦ by simp [hΛ.span_eq_top])
    obtain ⟨b, hb, hbx⟩ := (fg_span_singleton (R := R) x).exists_smul_mem_of_le_span
      (F := F) (M := Subalgebra.toSubmodule Γ) R⁰ (fun v _ ↦ by simp [hΓ.span_eq_top])
    replace hax := hax x (mem_span_singleton_self x)
    replace hbx := hbx x (mem_span_singleton_self x)
    have hab_mem : (a * b) • x ∈ (Λ ⊓ Γ : Subalgebra R E) :=
      ⟨by rw [mul_comm, mul_smul]; exact (Subalgebra.toSubmodule Λ).smul_mem b hax,
        by rw [mul_smul]; exact (Subalgebra.toSubmodule Γ).smul_mem a hbx⟩
    have hab_ne : algebraMap R F (a * b) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (Submonoid.mul_mem _ ha hb)
    convert smul_mem (span F ((Λ ⊓ Γ : Subalgebra R E) : Set E))
      (algebraMap R F (a * b))⁻¹ (subset_span hab_mem) using 1
    rw [← algebraMap_smul F (a * b) x, smul_smul, inv_mul_cancel₀ hab_ne, one_smul]

/-- Over a Noetherian commutative ring `R` with fraction field `F`, every Eichler `R`-order in `E`
over `F` is an `R`-order in `E` over `F`. -/
theorem IsEichlerOrder.isOrder {Λ : Subalgebra R E} (h : IsEichlerOrder F Λ) : IsOrder F Λ := by
  obtain ⟨O₁, O₂, hO₁, hO₂, rfl⟩ := isEichlerOrder_iff.1 h
  exact IsOrder.inf hO₁.isOrder hO₂.isOrder

end Intersection

section CommutativeEichler

variable {R F E : Type*} [CommRing R] [CommRing F] [CommRing E] [Algebra F E] [Algebra R E]

/-- In a commutative `F`-algebra `E` whose integral closure `integralClosure R E` is an `R`-order
over `F`, Eichler `R`-orders coincide with `integralClosure R E`. -/
theorem isEichlerOrder_iff_eq_integralClosure (h : IsOrder F (integralClosure R E))
    {Λ : Subalgebra R E} : IsEichlerOrder F Λ ↔ Λ = integralClosure R E := by
  refine ⟨?_, ?_⟩
  · rintro ⟨O₁, O₂, hO₁, hO₂, rfl⟩
    rw [(isMaximalOrder_iff_eq_integralClosure h).1 hO₁,
      (isMaximalOrder_iff_eq_integralClosure h).1 hO₂, inf_idem]
  · rintro rfl
    exact IsMaximalOrder.isEichlerOrder (isMaximalOrder_integralClosure_of_isOrder h)

/-- In a commutative `F`-algebra `E` whose integral closure `integralClosure R E` is an `R`-order
over `F`, an `R`-subalgebra `Λ` is an Eichler `R`-order if and only if it is a maximal `R`-order. -/
theorem isEichlerOrder_iff_isMaximalOrder_of_isOrder_integralClosure
    (h : IsOrder F (integralClosure R E)) {Λ : Subalgebra R E} :
    IsEichlerOrder F Λ ↔ IsMaximalOrder F Λ := by
  rw [isEichlerOrder_iff_eq_integralClosure h, isMaximalOrder_iff_eq_integralClosure h]

end CommutativeEichler

/-! ### 4. Standard matrix orders and characteristic-free maximality -/

section MatrixOrder

variable (R F n : Type*) [CommRing R] [CommRing F] [Algebra R F] [Fintype n] [DecidableEq n]

/-- The standard matrix subalgebra `M_n(R) ⊆ M_n(F)`, realized as the range of the entrywise
`R`-algebra homomorphism `Matrix n n R →ₐ[R] Matrix n n F` induced by `Algebra.ofId R F`. -/
def matrixOrder : Subalgebra R (Matrix n n F) :=
  ((Algebra.ofId R F).mapMatrix).range

/-- Explicit definition of `PaperLib.IntegralOrder.matrixOrder`. -/
theorem matrixOrder_def : matrixOrder R F n = ((Algebra.ofId R F).mapMatrix).range := by rfl

variable {R F n}

/-- A matrix `A : Matrix n n F` belongs to `matrixOrder R F n` if and only if every entry `A i j`
lies in the range of `algebraMap R F`. -/
@[grind =]
theorem mem_matrixOrder_iff {A : Matrix n n F} :
    A ∈ matrixOrder R F n ↔ ∀ i j, A i j ∈ (algebraMap R F).range := by
  rw [matrixOrder_def, AlgHom.mem_range]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨B, rfl⟩ i j; exact ⟨B i j, by simp⟩
  · choose B hB using h
    exact ⟨Matrix.of B, by ext i j; simpa using hB i j⟩

/-- Each elementary matrix unit `Matrix.single i j 1` belongs to `matrixOrder R F n`. -/
theorem single_one_mem_matrixOrder (i j : n) :
    Matrix.single i j (1 : F) ∈ matrixOrder R F n := by
  rw [mem_matrixOrder_iff]
  intro p q
  rw [Matrix.single, Matrix.of_apply]
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩

variable (R F n) in
/-- As an `R`-submodule of `Matrix n n F`, `matrixOrder R F n` is spanned by the elementary matrix
units `Matrix.single p.1 p.2 1` for `p : n × n`. -/
theorem toSubmodule_matrixOrder :
    Subalgebra.toSubmodule (matrixOrder R F n) =
      span R (Set.range fun p : n × n ↦ Matrix.single p.1 p.2 (1 : F)) := by
  refine le_antisymm (fun A hA ↦ ?_) <|
    span_le.2 <| Set.range_subset_iff.2 fun p ↦ single_one_mem_matrixOrder p.1 p.2
  rw [Subalgebra.mem_toSubmodule, mem_matrixOrder_iff] at hA
  choose B hB using hA
  have hsum : A = ∑ p : n × n, B p.1 p.2 • Matrix.single p.1 p.2 (1 : F) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · rw [Matrix.smul_apply, Matrix.single_apply_same, ← Algebra.algebraMap_eq_smul_one, hB i j]
    · rintro ⟨p, q⟩ _ hpq
      have hne : ¬(i = p ∧ j = q) := fun ⟨rfl, rfl⟩ ↦ hpq rfl
      simp [Matrix.single, eq_comm, hne]
    · intro hij
      exact absurd (Finset.mem_univ (i, j)) hij
  rw [hsum]
  exact sum_mem fun p _ ↦ smul_mem _ (B p.1 p.2) (subset_span ⟨p, rfl⟩)

variable (R F n) in
/-- Over any commutative ring `R` and commutative `R`-algebra `F`, the standard matrix subalgebra
`matrixOrder R F n` is an `R`-order in `Matrix n n F` over `F`. -/
theorem matrixOrder_isOrder : IsOrder F (matrixOrder R F n) := by
  refine isOrder_iff.2 ⟨Module.Finite.iff_fg.2
    (show (Subalgebra.toSubmodule (matrixOrder R F n)).FG by
      rw [toSubmodule_matrixOrder]; exact fg_span (Set.finite_range _)),
    eq_top_iff.2 ?_⟩
  · rw [← (Matrix.stdBasis F n n).span_eq]
    refine span_mono <| Set.range_subset_iff.2 ?_
    rintro ⟨i, j⟩
    simpa [Matrix.stdBasis_eq_single] using single_one_mem_matrixOrder (R := R) (F := F) i j

end MatrixOrder

section MatrixMaximal

private lemma single_diag_pow_apply {n F : Type*} [Fintype n] [DecidableEq n] [Semiring F]
    (i : n) (c : F) (k : ℕ) : (Matrix.single i i c ^ k) i i = c ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    have hpow : ∀ m : ℕ, Matrix.single i i c ^ (m + 1) = Matrix.single i i (c ^ (m + 1)) := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, Matrix.single_mul_single_same, ← pow_succ]
    simp [hpow k]

private lemma aeval_single_diag_apply {R F n : Type*} [CommSemiring R] [CommSemiring F]
    [Algebra R F] [Fintype n] [DecidableEq n] (i : n) (c : F) (P : Polynomial R) :
    (Polynomial.aeval (Matrix.single i i c) P) i i = Polynomial.aeval c P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k r =>
    simp [Polynomial.aeval_monomial, single_diag_pow_apply, Algebra.algebraMap_eq_smul_one]

/-- Over an integrally closed domain `R` with fraction field `F`, `matrixOrder R F n` is a maximal
`R`-order in `Matrix n n F` over `F` for every finite index type `n`, without any trace or
characteristic assumptions. -/
theorem matrixOrder_isMaximalOrder (R F n : Type*) [CommRing R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Fintype n] [DecidableEq n] :
    IsMaximalOrder F (matrixOrder R F n) := by
  refine isMaximalOrder_iff_maximal.2 ⟨matrixOrder_isOrder R F n, fun Γ hΓ hle A hA ↦ ?_⟩
  rw [mem_matrixOrder_iff]
  intro i j
  have hX_mem : Matrix.single i i (1 : F) * A * Matrix.single j i (1 : F) ∈ Γ :=
    Γ.mul_mem (Γ.mul_mem (hle (single_one_mem_matrixOrder i i)) hA)
      (hle (single_one_mem_matrixOrder j i))
  have hX_eq : Matrix.single i i (1 : F) * A * Matrix.single j i (1 : F) =
      Matrix.single i i (A i j) := by
    ext p q
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · by_cases hp : i = p <;> by_cases hq : i = q
        · subst hp hq; simp
        · subst hp; simp [Matrix.single, hq]
        · simp [Matrix.single, hp]
        · simp [Matrix.single, hp]
      · intro b _ hbi; simp [Matrix.single, Ne.symm hbi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro b _ hbj; simp [Matrix.single, Ne.symm hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  obtain ⟨P, hPmonic, hPX⟩ := hX_eq ▸ hΓ.isIntegral hX_mem
  refine IsIntegrallyClosed.isIntegral_iff.1 ⟨P, hPmonic, ?_⟩
  rw [← Polynomial.aeval_def, ← aeval_single_diag_apply i (A i j) P, Polynomial.aeval_def, hPX]
  rfl

end MatrixMaximal

/-! ### 5. Upper congruence subalgebras and principal Eichler realizations in `M_2(F)` -/

section EichlerUpperOrder

variable (R F : Type*) [CommRing R] [CommRing F] [Algebra R F]

/-- The upper congruence subalgebra `B_0(I) ⊆ Matrix (Fin 2) (Fin 2) F` of level `I : Ideal R`,
consisting of `2 × 2` matrices whose `(0, 0)`, `(0, 1)`, and `(1, 1)` entries lie in the range of
`algebraMap R F` and whose lower-left `(1, 0)` entry lies in `algebraMap R F '' I`. -/
def eichlerUpperOrder (I : Ideal R) : Subalgebra R (Matrix (Fin 2) (Fin 2) F) where
  carrier := {A | A 0 0 ∈ (algebraMap R F).range ∧ A 0 1 ∈ (algebraMap R F).range ∧
    A 1 1 ∈ (algebraMap R F).range ∧ A 1 0 ∈ algebraMap R F '' (I : Set R)}
  mul_mem' {A B} hA hB := by
    obtain ⟨a, ha, ha_eq⟩ := hA.2.2.2
    obtain ⟨b, hb, hb_eq⟩ := hB.2.2.2
    have hA10 : A 1 0 ∈ (algebraMap R F).range := ⟨a, ha_eq⟩
    have hB10 : B 1 0 ∈ (algebraMap R F).range := ⟨b, hb_eq⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact Subring.add_mem _ (Subring.mul_mem _ hA.1 hB.1) (Subring.mul_mem _ hA.2.1 hB10)
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact Subring.add_mem _ (Subring.mul_mem _ hA.1 hB.2.1) (Subring.mul_mem _ hA.2.1 hB.2.2.1)
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact Subring.add_mem _ (Subring.mul_mem _ hA10 hB.2.1) (Subring.mul_mem _ hA.2.2.1 hB.2.2.1)
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      obtain ⟨b₀₀, hb₀₀_eq⟩ := hB.1
      obtain ⟨a₁₁, ha₁₁_eq⟩ := hA.2.2.1
      refine ⟨a * b₀₀ + a₁₁ * b,
        I.add_mem (I.mul_mem_right b₀₀ ha) (I.mul_mem_left a₁₁ hb), ?_⟩
      simp [ha_eq, hb₀₀_eq, ha₁₁_eq, hb_eq]
  add_mem' {A B} hA hB := by
    refine ⟨Subring.add_mem _ hA.1 hB.1, Subring.add_mem _ hA.2.1 hB.2.1,
      Subring.add_mem _ hA.2.2.1 hB.2.2.1, ?_⟩
    obtain ⟨a, ha, ha_eq⟩ := hA.2.2.2
    obtain ⟨b, hb, hb_eq⟩ := hB.2.2.2
    exact ⟨a + b, I.add_mem ha hb, by simp [ha_eq, hb_eq]⟩
  algebraMap_mem' r := by
    change (algebraMap R (Matrix (Fin 2) (Fin 2) F) r) 0 0 ∈ (algebraMap R F).range ∧
      (algebraMap R (Matrix (Fin 2) (Fin 2) F) r) 0 1 ∈ (algebraMap R F).range ∧
      (algebraMap R (Matrix (Fin 2) (Fin 2) F) r) 1 1 ∈ (algebraMap R F).range ∧
      (algebraMap R (Matrix (Fin 2) (Fin 2) F) r) 1 0 ∈ algebraMap R F '' (I : Set R)
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩, ⟨0, by simp⟩,
      ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩, ⟨0, I.zero_mem, by simp⟩⟩

/-- Explicit carrier set of `PaperLib.IntegralOrder.eichlerUpperOrder`. -/
theorem eichlerUpperOrder_def (I : Ideal R) :
    (eichlerUpperOrder R F I : Set (Matrix (Fin 2) (Fin 2) F)) =
      {A | A 0 0 ∈ (algebraMap R F).range ∧ A 0 1 ∈ (algebraMap R F).range ∧
        A 1 1 ∈ (algebraMap R F).range ∧ A 1 0 ∈ algebraMap R F '' (I : Set R)} := by rfl

variable {R F}

/-- A `2 × 2` matrix `A` over `F` belongs to `eichlerUpperOrder R F I` if and only if its
`(0, 0)`, `(0, 1)`, and `(1, 1)` entries lie in `(algebraMap R F).range` and its `(1, 0)` entry
lies in `algebraMap R F '' (I : Set R)`. -/
@[grind =]
theorem mem_eichlerUpperOrder_iff {I : Ideal R} {A : Matrix (Fin 2) (Fin 2) F} :
    A ∈ eichlerUpperOrder R F I ↔
      A 0 0 ∈ (algebraMap R F).range ∧ A 0 1 ∈ (algebraMap R F).range ∧
        A 1 1 ∈ (algebraMap R F).range ∧ A 1 0 ∈ algebraMap R F '' (I : Set R) := by rfl

variable (R F) in
/-- For every ideal `I : Ideal R`, the upper congruence subalgebra `eichlerUpperOrder R F I` is
contained in the full matrix subalgebra `matrixOrder R F (Fin 2)`. -/
theorem eichlerUpperOrder_le_matrixOrder (I : Ideal R) :
    eichlerUpperOrder R F I ≤ matrixOrder R F (Fin 2) := by
  intro A hA
  rw [mem_eichlerUpperOrder_iff] at hA
  rw [mem_matrixOrder_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · exact hA.1
  · exact hA.2.1
  · obtain ⟨r, _, hr⟩ := hA.2.2.2; exact ⟨r, hr⟩
  · exact hA.2.2.1

variable (R F) in
/-- At the unit ideal `⊤ : Ideal R`, `eichlerUpperOrder R F ⊤` coincides with
`matrixOrder R F (Fin 2)`. -/
@[simp]
theorem eichlerUpperOrder_top : eichlerUpperOrder R F ⊤ = matrixOrder R F (Fin 2) := by
  refine le_antisymm (eichlerUpperOrder_le_matrixOrder R F ⊤) fun A hA ↦ ?_
  rw [mem_matrixOrder_iff] at hA
  obtain ⟨r, hr⟩ := hA 1 0
  exact mem_eichlerUpperOrder_iff.2 ⟨hA 0 0, hA 0 1, hA 1 1, r, trivial, hr⟩

end EichlerUpperOrder

section PrincipalCongruence

variable (R F : Type*) [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]

/-- The invertible `2 × 2` diagonal matrix `diag(1, algebraMap R F π)` in `Matrix (Fin 2) (Fin 2) F`
attached to a nonzero element `π ≠ 0` of `R`. -/
noncomputable def diagOneElemUnit {π : R} (hπ : π ≠ 0) : (Matrix (Fin 2) (Fin 2) F)ˣ where
  val := Matrix.diagonal ![1, algebraMap R F π]
  inv := Matrix.diagonal ![1, (algebraMap R F π)⁻¹]
  val_inv := by
    have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := F)).2 (Field.toIsField F)
    have hπF : algebraMap R F π ≠ 0 :=
      fun h ↦ hπ (IsFractionRing.injective R F (h.trans (map_zero _).symm))
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp [hπF]
  inv_val := by
    have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := F)).2 (Field.toIsField F)
    have hπF : algebraMap R F π ≠ 0 :=
      fun h ↦ hπ (IsFractionRing.injective R F (h.trans (map_zero _).symm))
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp [hπF]

/-- Explicit underlying matrix of `PaperLib.IntegralOrder.diagOneElemUnit`. -/
theorem diagOneElemUnit_def {π : R} (hπ : π ≠ 0) :
    (diagOneElemUnit R F hπ : Matrix (Fin 2) (Fin 2) F) =
      Matrix.diagonal ![1, algebraMap R F π] := by rfl

/-- Entrywise evaluation of `diagOneElemUnit R F hπ`. -/
@[simp]
theorem coe_diagOneElemUnit_apply {π : R} (hπ : π ≠ 0) (i j : Fin 2) :
    (diagOneElemUnit R F hπ : Matrix (Fin 2) (Fin 2) F) i j =
      if i = j then (![1, algebraMap R F π] : Fin 2 → F) i else 0 := by
  exact Matrix.diagonal_apply _ i j

/-- Entrywise evaluation of the inverse of `diagOneElemUnit R F hπ`. -/
@[simp]
theorem coe_diagOneElemUnit_inv_apply {π : R} (hπ : π ≠ 0) (i j : Fin 2) :
    ((diagOneElemUnit R F hπ : Matrix (Fin 2) (Fin 2) F)⁻¹) i j =
      if i = j then (![1, (algebraMap R F π)⁻¹] : Fin 2 → F) i else 0 := by
  rw [← Matrix.coe_units_inv]
  exact Matrix.diagonal_apply _ i j

/-- For every nonzero element `π ≠ 0` of `R`, the principal upper congruence subalgebra
`eichlerUpperOrder R F (Ideal.span {π})` equals the intersection of `matrixOrder R F (Fin 2)` with
its conjugate by `diagOneElemUnit R F hπ`. -/
theorem eichlerUpperOrder_span_singleton_eq_inf {π : R} (hπ : π ≠ 0) :
    eichlerUpperOrder R F (Ideal.span {π}) =
      matrixOrder R F (Fin 2) ⊓
        (matrixOrder R F (Fin 2)).map
          ((PaperLib.Units.conjAlgEquiv F
            (diagOneElemUnit R F hπ)).restrictScalars R).toAlgHom := by
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := F)).2 (Field.toIsField F)
  have hπF : algebraMap R F π ≠ 0 :=
    fun h ↦ hπ (IsFractionRing.injective R F (h.trans (map_zero _).symm))
  refine le_antisymm (le_inf (eichlerUpperOrder_le_matrixOrder R F _) ?_) ?_
  · intro X hX
    refine Subalgebra.mem_map.2
      ⟨(PaperLib.Units.conjAlgEquiv F (diagOneElemUnit R F hπ)).symm X, ?_,
        (PaperLib.Units.conjAlgEquiv F (diagOneElemUnit R F hπ)).apply_symm_apply X⟩
    rw [mem_eichlerUpperOrder_iff] at hX
    rw [mem_matrixOrder_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [PaperLib.Units.conjAlgEquiv_symm_apply, Matrix.mul_apply] using hX.1
    · obtain ⟨b, hb⟩ := hX.2.1
      refine ⟨b * π, ?_⟩
      simp [PaperLib.Units.conjAlgEquiv_symm_apply, Matrix.mul_apply, ← hb]
    · obtain ⟨a, ha, ha_eq⟩ := hX.2.2.2
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 ha
      refine ⟨r, ?_⟩
      simp [PaperLib.Units.conjAlgEquiv_symm_apply, Matrix.mul_apply, ← ha_eq, hπF]
    · obtain ⟨d, hd⟩ := hX.2.2.1
      refine ⟨d, ?_⟩
      simp [PaperLib.Units.conjAlgEquiv_symm_apply, Matrix.mul_apply, ← hd, mul_right_comm,
        hπF]
  · intro X hX
    obtain ⟨hX₁, hX₂⟩ := Algebra.mem_inf.1 hX
    obtain ⟨Y, hY, rfl⟩ := Subalgebra.mem_map.1 hX₂
    rw [mem_matrixOrder_iff] at hX₁ hY
    rw [mem_eichlerUpperOrder_iff]
    refine ⟨hX₁ 0 0, hX₁ 0 1, hX₁ 1 1, ?_⟩
    obtain ⟨r, hr⟩ := hY 1 0
    refine ⟨π * r, Ideal.mem_span_singleton.2 ⟨r, rfl⟩, ?_⟩
    simp [PaperLib.Units.conjAlgEquiv_apply, Matrix.mul_apply, ← hr]

/-- Over an integrally closed domain `R` with fraction field `F`, for every nonzero `π ≠ 0` in `R`,
`eichlerUpperOrder R F (Ideal.span {π})` is an Eichler `R`-order in `Matrix (Fin 2) (Fin 2) F`
over `F`. -/
theorem isEichlerOrder_eichlerUpperOrder_span_singleton [IsIntegrallyClosed R] {π : R}
    (hπ : π ≠ 0) :
    IsEichlerOrder F (eichlerUpperOrder R F (Ideal.span {π})) := by
  rw [eichlerUpperOrder_span_singleton_eq_inf R F hπ]
  exact ⟨matrixOrder R F (Fin 2),
    (matrixOrder R F (Fin 2)).map
      ((PaperLib.Units.conjAlgEquiv F
        (diagOneElemUnit R F hπ)).restrictScalars R).toAlgHom,
    matrixOrder_isMaximalOrder R F (Fin 2),
    IsMaximalOrder.map_algEquiv (matrixOrder_isMaximalOrder R F (Fin 2))
      (PaperLib.Units.conjAlgEquiv F (diagOneElemUnit R F hπ)),
    rfl⟩

/-- Over a commutative ring `R` with fraction field `F`, whenever `π : R` is not a unit of `R`,
the upper congruence subalgebra `eichlerUpperOrder R F (Ideal.span {π})` is strictly contained
in `matrixOrder R F (Fin 2)`. -/
theorem eichlerUpperOrder_span_singleton_lt_matrixOrder {π : R} (hπ : ¬IsUnit π) :
    eichlerUpperOrder R F (Ideal.span {π}) < matrixOrder R F (Fin 2) := by
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := F)).2 (Field.toIsField F)
  refine lt_of_le_of_ne (eichlerUpperOrder_le_matrixOrder R F _) fun heq ↦ hπ ?_
  have hmem : Matrix.single 1 0 (1 : F) ∈ eichlerUpperOrder R F (Ideal.span {π}) :=
    heq.symm ▸ single_one_mem_matrixOrder 1 0
  rw [mem_eichlerUpperOrder_iff] at hmem
  obtain ⟨r, hr, hr_eq⟩ := hmem.2.2.2
  have hr1 : r = 1 := IsFractionRing.injective R F (by simpa [Matrix.single] using hr_eq)
  exact isUnit_iff_dvd_one.2 (Ideal.mem_span_singleton.1 (hr1 ▸ hr))

/-- Over a commutative ring `R` with fraction field `F`, whenever `π : R` is not a unit of `R`,
`eichlerUpperOrder R F (Ideal.span {π})` is not a maximal `R`-order in
`Matrix (Fin 2) (Fin 2) F` over `F`. -/
theorem not_isMaximalOrder_eichlerUpperOrder_span_singleton {π : R} (hπ : ¬IsUnit π) :
    ¬IsMaximalOrder F (eichlerUpperOrder R F (Ideal.span {π})) :=
  fun h ↦ (isMaximalOrder_iff_maximal.1 h).not_gt (matrixOrder_isOrder R F (Fin 2))
    (eichlerUpperOrder_span_singleton_lt_matrixOrder R F hπ)

end PrincipalCongruence

/-! ### 6. Concrete witnesses over `ℤ` and `ℚ` separating the order hierarchy -/

section ConcreteWitnesses

/-- The bottom `ℤ`-subalgebra `⊥` of `Matrix (Fin 2) (Fin 2) ℚ` is not a `ℤ`-order over `ℚ`. -/
theorem not_isOrder_bot_matrix_fin_two :
    ¬IsOrder ℚ (⊥ : Subalgebra ℤ (Matrix (Fin 2) (Fin 2) ℚ)) := by
  intro h
  have h01 : ∀ M ∈ span ℚ
      ((⊥ : Subalgebra ℤ (Matrix (Fin 2) (Fin 2) ℚ)) : Set (Matrix (Fin 2) (Fin 2) ℚ)),
      M 0 1 = 0 := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨m, rfl⟩ := Algebra.mem_bot.1 hM
      rw [Algebra.algebraMap_eq_smul_one]; simp
    | zero => rfl
    | add X Y _ _ hX hY => simp [hX, hY]
    | smul c X _ hX => simp [hX]
  have hsingle := h01 (Matrix.single 0 1 (1 : ℚ)) (h.span_eq_top.symm ▸ mem_top)
  simp [Matrix.single] at hsingle

/-- For the cyclic group `Multiplicative (ZMod 2)` of order `2`, the integral group ring
`groupRingSubalgebra ℤ ℚ (Multiplicative (ZMod 2))` is a `ℤ`-order over `ℚ` that is not an Eichler
`ℤ`-order over `ℚ`. -/
theorem groupRing_int_zmod_two_isOrder_and_not_isEichlerOrder :
    IsOrder ℚ (groupRingSubalgebra ℤ ℚ (Multiplicative (ZMod 2))) ∧
      ¬IsEichlerOrder ℚ (groupRingSubalgebra ℤ ℚ (Multiplicative (ZMod 2))) := by
  let G := Multiplicative (ZMod 2)
  refine ⟨groupRing_isOrder ℤ ℚ G, ?_⟩
  have hspan : span ℚ ((integralClosure ℤ (MonoidAlgebra ℚ G) : Subalgebra ℤ _) : Set _) = ⊤ :=
    eq_top_iff.2 <| (groupRing_isOrder ℤ ℚ G).span_eq_top.ge.trans <|
      span_mono (groupRing_isOrder ℤ ℚ G).le_integralClosure
  have hic : IsOrder ℚ (integralClosure ℤ (MonoidAlgebra ℚ G)) :=
    isOrder_of_isIntegral MonoidAlgebra.nondegenerate_regularTraceForm
      (fun _ hx ↦ (mem_integralClosure_iff ℤ (MonoidAlgebra ℚ G)).1 hx) hspan
  rw [isEichlerOrder_iff_isMaximalOrder_of_isOrder_integralClosure hic]
  exact groupRing_int_not_isMaximalOrder

/-- The congruence subalgebra `eichlerUpperOrder ℤ ℚ (Ideal.span {(2 : ℤ)})` in
`Matrix (Fin 2) (Fin 2) ℚ` is an Eichler `ℤ`-order over `ℚ` that is not a maximal `ℤ`-order. -/
theorem eichlerUpperOrder_int_two_isEichlerOrder_and_not_isMaximalOrder :
    IsEichlerOrder ℚ (eichlerUpperOrder ℤ ℚ (Ideal.span {(2 : ℤ)})) ∧
      ¬IsMaximalOrder ℚ (eichlerUpperOrder ℤ ℚ (Ideal.span {(2 : ℤ)})) :=
  ⟨isEichlerOrder_eichlerUpperOrder_span_singleton ℤ ℚ (by decide),
    not_isMaximalOrder_eichlerUpperOrder_span_singleton ℤ ℚ
      (fun h ↦ by rcases Int.isUnit_iff.1 h with h | h <;> omega)⟩

/-- In `Matrix (Fin 2) (Fin 2) ℚ`, the maximal `ℤ`-order `matrixOrder ℤ ℚ (Fin 2)` and its
conjugate by `diagOneElemUnit ℤ ℚ (2 ≠ 0)` are distinct maximal `ℤ`-orders over `ℚ`. -/
theorem matrixOrder_int_fin_two_ne_conj_two :
    matrixOrder ℤ ℚ (Fin 2) ≠
      (matrixOrder ℤ ℚ (Fin 2)).map
        ((PaperLib.Units.conjAlgEquiv ℚ
          (diagOneElemUnit ℤ ℚ (by decide : (2 : ℤ) ≠ 0))).restrictScalars ℤ).toAlgHom := by
  intro heq
  have hinf := eichlerUpperOrder_span_singleton_eq_inf ℤ ℚ (by decide : (2 : ℤ) ≠ 0)
  rw [← heq, inf_idem] at hinf
  have hlt := eichlerUpperOrder_span_singleton_lt_matrixOrder ℤ ℚ (π := 2)
    (fun h ↦ by rcases Int.isUnit_iff.1 h with h | h <;> omega)
  exact hlt.ne hinf

/-- There exists a nontrivial `ℤ`-order in `MonoidAlgebra ℚ (Multiplicative (ZMod 2))` over `ℚ`
that is not an Eichler `ℤ`-order. -/
theorem exists_isOrder_and_not_isEichlerOrder :
    ∃ Λ : Subalgebra ℤ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))),
      Nontrivial Λ ∧ IsOrder ℚ Λ ∧ ¬IsEichlerOrder ℚ Λ :=
  ⟨groupRingSubalgebra ℤ ℚ (Multiplicative (ZMod 2)), inferInstance,
    groupRing_int_zmod_two_isOrder_and_not_isEichlerOrder⟩

/-- There exists a nontrivial Eichler `ℤ`-order in `Matrix (Fin 2) (Fin 2) ℚ` over `ℚ` that is not
a maximal `ℤ`-order. -/
theorem exists_isEichlerOrder_and_not_isMaximalOrder :
    ∃ Λ : Subalgebra ℤ (Matrix (Fin 2) (Fin 2) ℚ),
      Nontrivial Λ ∧ IsEichlerOrder ℚ Λ ∧ ¬IsMaximalOrder ℚ Λ :=
  ⟨eichlerUpperOrder ℤ ℚ (Ideal.span {(2 : ℤ)}), inferInstance,
    eichlerUpperOrder_int_two_isEichlerOrder_and_not_isMaximalOrder⟩

end ConcreteWitnesses

end PaperLib.IntegralOrder

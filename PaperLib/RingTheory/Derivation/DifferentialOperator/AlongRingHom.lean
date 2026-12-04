/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.DifferentialOperator.TwistedCommutator

/-!
# Grothendieck Differential Operators Along Ring Homomorphisms

Building on `DifferentialOperator.smulCommutatorAlong` and its iterated calculus in
`PaperLib.RingTheory.DifferentialOperator.TwistedCommutator`, this module defines the ascending
order filtration `PaperLib.DifferentialOperator.differentialOperatorsAlong R φ M N m` of linear
differential operators of order at most `m` along a ring homomorphism `φ : B →+* A` and establishes
its main structural theorems under standard Lean axioms:

* agreement with `TauCeti.differentialOperators` along `RingHom.id A`, the canonical injective map
  into `φ`-semilinear homomorphisms `M →ₛₗ[φ] N` (upgrading to an `R`-linear equivalence when `φ`
  intertwines the `R`-algebra structure maps), and transport across module equivalences;
* the three-way equivalence (`List.TFAE`) between recursive order at most `m` and vanishing of list-
  and tuple-indexed `(m + 1)`-fold twisted commutators, together with order reduction;
* subadditivity of differential order under composition along composable ring homomorphisms
  `ψ ∘ φ`, ideal-power locality `I ^ (m + 1) • M → J • N` when `φ(I) ⊆ J`, and the nilpotent-ideal
  criterion for multiplicative maps between algebras;
* concrete point-derivation and order-zero non-isomorphism examples on `ℤ[X]`.

## Main definitions

* `PaperLib.DifferentialOperator.differentialOperatorsAlong`: ascending `R`-submodule filtration of
  differential operators along a ring homomorphism `φ : B →+* A`.
* `PaperLib.DifferentialOperator.alongZeroToSemilinear`,
  `PaperLib.DifferentialOperator.alongZeroEquiv`,
  `PaperLib.DifferentialOperator.alongZeroAlgHomEquiv`: order-zero `φ`-semilinear inclusion and
  `R`-linear equivalences when `φ` intertwines the `R`-algebra structure maps.
* `PaperLib.DifferentialOperator.conjAlongEquiv`: conjugation equivalence transporting differential
  operators along module equivalences.

## Main results

* `PaperLib.DifferentialOperator.differentialOperatorsAlong_id`: identification with
  `TauCeti.differentialOperators` along `RingHom.id A`.
* `PaperLib.DifferentialOperator.mem_differentialOperatorsAlong_tfae`,
  `PaperLib.DifferentialOperator.iterSmulCommutatorAlongFin_mem_differentialOperatorsAlong`:
  characterization via `(m + 1)`-fold twisted commutators and order reduction.
* `PaperLib.DifferentialOperator.smulCommutatorAlong_comp`,
  `PaperLib.DifferentialOperator.comp_mem_differentialOperatorsAlong`,
  `PaperLib.DifferentialOperator.apply_mem_smul_top_of_mem_differentialOperatorsAlong`: composition
  along `ψ.comp φ` and ideal-power locality.
* `PaperLib.DifferentialOperator.smulCommutatorAlong_of_map_mul`,
  `PaperLib.DifferentialOperator.iterSmulCommutatorAlongFin_of_map_mul`,
  `PaperLib.DifferentialOperator.mem_along_of_map_sub_mem_ideal_pow_eq_bot`: multiplicative
  commutator formulas and nilpotent-ideal criterion.
* `PaperLib.DifferentialOperator.lcoeff_zero_mem_along_zero_intPolynomial`,
  `PaperLib.DifferentialOperator.lcoeff_zero_comp_derivative_mem_along_one_intPolynomial`,
  `PaperLib.DifferentialOperator.lcoeff_zero_comp_derivative_notMem_along_zero_intPolynomial`,
  `PaperLib.DifferentialOperator.isEmpty_alongZero_equiv_semilinear_intPolynomial`: point-derivation
  and non-isomorphism examples on `ℤ[X]`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. IV: Étude locale des schémas
  et des morphismes de schémas (Quatrième partie)* (1967), Publications Mathématiques de l'IHÉS 32,
  5-361, §16.8 (Opérateurs différentiels), doi:10.1007/bf02732123, MR238860, Zbl 0153.22301.
* [P. Berthelot, *Cohomologie cristalline des schémas de caractéristique p > 0*][Berthelot-1974]
  (1974), Lecture Notes in Mathematics 407, Ch. II, §4, doi:10.1007/bfb0068636, MR384804.

## Tags

differential operator, ring homomorphism, Grothendieck, commutator, semilinear, nilpotent ideal
-/

public section

namespace PaperLib.DifferentialOperator

open _root_.DifferentialOperator TauCeti

/-! ### Order filtration along a ring homomorphism -/

section DifferentialOperatorsAlong

variable (R : Type*) {B A : Type*} [CommSemiring R] [CommSemiring B] [CommSemiring A]
  [Algebra R B] [Algebra R A] (φ : B →+* A) (M N : Type*)
  [AddCommMonoid M] [Module B M] [Module R M] [IsScalarTower R B M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- The `R`-submodule `differentialOperatorsAlong R φ M N m` of differential operators `M →ₗ[R] N`
of order at most `m` along a ring homomorphism `φ : B →+* A`: order at most `0` is the intersection
of `ker (smulCommutatorAlong R φ b)` over `b : B`, and order at most `m + 1` is the intersection of
the preimages of order `m` under `smulCommutatorAlong R φ b`. -/
def differentialOperatorsAlong : ℕ → Submodule R (M →ₗ[R] N)
  | 0 => ⨅ b : B, LinearMap.ker (smulCommutatorAlong R φ b)
  | m + 1 => ⨅ b : B, (differentialOperatorsAlong m).comap (smulCommutatorAlong R φ b)

/-- Definitional unfolding of `differentialOperatorsAlong` at order `0`. -/
theorem differentialOperatorsAlong_zero_def :
    differentialOperatorsAlong R φ M N 0 =
      ⨅ b : B, LinearMap.ker (smulCommutatorAlong R φ b) := by
  rfl

/-- Definitional unfolding of `differentialOperatorsAlong` at order `m + 1`. -/
theorem differentialOperatorsAlong_succ_def (m : ℕ) :
    differentialOperatorsAlong R φ M N (m + 1) =
      ⨅ b : B, (differentialOperatorsAlong R φ M N m).comap (smulCommutatorAlong R φ b) := by
  rfl

variable {R φ M N}

/-- An `R`-linear map `D : M →ₗ[R] N` has differential order at most `0` along `φ : B →+* A` if and
only if its twisted scalar commutator `smulCommutatorAlong R φ b D` vanishes for every `b : B`. -/
theorem mem_differentialOperatorsAlong_zero_iff_smulCommutatorAlong {D : M →ₗ[R] N} :
    D ∈ differentialOperatorsAlong R φ M N 0 ↔ ∀ b : B, smulCommutatorAlong R φ b D = 0 := by
  simp [differentialOperatorsAlong, Submodule.mem_iInf]

/-- An `R`-linear map `D : M →ₗ[R] N` has differential order at most `0` along `φ : B →+* A` if and
only if `D (b • x) = φ b • D x` for all `b : B` and `x : M`. -/
theorem mem_differentialOperatorsAlong_zero_iff {D : M →ₗ[R] N} :
    D ∈ differentialOperatorsAlong R φ M N 0 ↔ ∀ (b : B) (x : M), D (b • x) = φ b • D x := by
  simp [mem_differentialOperatorsAlong_zero_iff_smulCommutatorAlong]

/-- An `R`-linear map `D : M →ₗ[R] N` has differential order at most `m + 1` along `φ : B →+* A` if
and only if `smulCommutatorAlong R φ b D` has order at most `m` along `φ` for every `b : B`. -/
theorem mem_differentialOperatorsAlong_succ_iff {D : M →ₗ[R] N} {m : ℕ} :
    D ∈ differentialOperatorsAlong R φ M N (m + 1) ↔
      ∀ b : B, smulCommutatorAlong R φ b D ∈ differentialOperatorsAlong R φ M N m := by
  simp [differentialOperatorsAlong, Submodule.mem_iInf]

/-- Taking `smulCommutatorAlong R φ b` lowers differential order along `φ` from `m + 1` to `m`. -/
theorem smulCommutatorAlong_mem_differentialOperatorsAlong {D : M →ₗ[R] N} {m : ℕ}
    (hD : D ∈ differentialOperatorsAlong R φ M N (m + 1)) (b : B) :
    smulCommutatorAlong R φ b D ∈ differentialOperatorsAlong R φ M N m :=
  mem_differentialOperatorsAlong_succ_iff.1 hD b

/-- Every `smulCommutatorAlong R φ b` vanishes on operators of differential order `0` along `φ`. -/
theorem smulCommutatorAlong_eq_zero_of_mem_along_zero {D : M →ₗ[R] N}
    (hD : D ∈ differentialOperatorsAlong R φ M N 0) (b : B) :
    smulCommutatorAlong R φ b D = 0 :=
  mem_differentialOperatorsAlong_zero_iff_smulCommutatorAlong.1 hD b

variable (R φ M N) in
/-- Canonical injective `R`-linear map equipping an operator of order at most `0` along `φ` with its
`φ`-semilinearity law `M →ₛₗ[φ] N`. -/
def alongZeroToSemilinear : differentialOperatorsAlong R φ M N 0 →ₗ[R] (M →ₛₗ[φ] N) where
  toFun D :=
    { toFun := D.1
      map_add' := D.1.map_add
      map_smul' := mem_differentialOperatorsAlong_zero_iff.1 D.2 }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `alongZeroToSemilinear`. -/
theorem alongZeroToSemilinear_def (D : differentialOperatorsAlong R φ M N 0) :
    alongZeroToSemilinear R φ M N D =
      { toFun := D.1
        map_add' := D.1.map_add
        map_smul' := mem_differentialOperatorsAlong_zero_iff.1 D.2 } := by
  rfl

/-- Evaluation of `alongZeroToSemilinear` agrees with the underlying `R`-linear map. -/
@[simp, grind =]
theorem alongZeroToSemilinear_apply (D : differentialOperatorsAlong R φ M N 0) (x : M) :
    alongZeroToSemilinear R φ M N D x = (D : M →ₗ[R] N) x := by
  rfl

/-- The canonical map `alongZeroToSemilinear` into `M →ₛₗ[φ] N` is injective for every ring
homomorphism `φ : B →+* A`. -/
theorem alongZeroToSemilinear_injective :
    Function.Injective (alongZeroToSemilinear R φ M N) := by
  intro D₁ D₂ h
  ext x
  exact congr($h x)

variable (R φ M N) in
/-- When `φ : B →+* A` commutes with the `R`-algebra structure maps
(`RingHomCompTriple (algebraMap R B) φ (algebraMap R A)`), differential operators of order at most
`0` along `φ` are canonically `R`-linearly isomorphic to `φ`-semilinear maps `M →ₛₗ[φ] N`. -/
def alongZeroEquiv [RingHomCompTriple (algebraMap R B) φ (algebraMap R A)] :
    differentialOperatorsAlong R φ M N 0 ≃ₗ[R] (M →ₛₗ[φ] N) where
  toFun := alongZeroToSemilinear R φ M N
  invFun f :=
    ⟨{ toFun := f
       map_add' := f.map_add
       map_smul' := fun r x ↦ by
         have hcomp := congr($(RingHomCompTriple.comp_eq
           (σ₁₂ := algebraMap R B) (σ₂₃ := φ) (σ₁₃ := algebraMap R A)) r)
         simp only [RingHom.comp_apply] at hcomp
         rw [← algebraMap_smul B r x, f.map_smulₛₗ, hcomp, algebraMap_smul, RingHom.id_apply] },
      mem_differentialOperatorsAlong_zero_iff.2 f.map_smulₛₗ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Definitional unfolding of `alongZeroEquiv` in terms of `alongZeroToSemilinear`. -/
theorem alongZeroEquiv_def [RingHomCompTriple (algebraMap R B) φ (algebraMap R A)]
    (D : differentialOperatorsAlong R φ M N 0) :
    alongZeroEquiv R φ M N D = alongZeroToSemilinear R φ M N D := by
  rfl

/-- Evaluation of `alongZeroEquiv` agrees with the underlying `R`-linear map. -/
@[simp, grind =]
theorem alongZeroEquiv_apply [RingHomCompTriple (algebraMap R B) φ (algebraMap R A)]
    (D : differentialOperatorsAlong R φ M N 0) (x : M) :
    alongZeroEquiv R φ M N D x = (D : M →ₗ[R] N) x := by
  rfl

/-- Evaluation of the inverse of `alongZeroEquiv` recovers the `φ`-semilinear map. -/
@[simp, grind =]
theorem coe_alongZeroEquiv_symm_apply [RingHomCompTriple (algebraMap R B) φ (algebraMap R A)]
    (f : M →ₛₗ[φ] N) (x : M) :
    ((alongZeroEquiv R φ M N).symm f : M →ₗ[R] N) x = f x := by
  rfl

variable (R M N) in
/-- Along an `R`-algebra homomorphism `ψ : B →ₐ[R] A`, differential operators of order at most `0`
are canonically `R`-linearly isomorphic to `ψ`-semilinear maps `M →ₛₗ[(ψ : B →+* A)] N`. -/
def alongZeroAlgHomEquiv (ψ : B →ₐ[R] A) :
    differentialOperatorsAlong R (ψ : B →+* A) M N 0 ≃ₗ[R] (M →ₛₗ[(ψ : B →+* A)] N) :=
  let _ : RingHomCompTriple (algebraMap R B) (ψ : B →+* A) (algebraMap R A) :=
    ⟨ψ.comp_algebraMap⟩
  alongZeroEquiv R (ψ : B →+* A) M N

/-- Definitional unfolding of `alongZeroAlgHomEquiv` in terms of `alongZeroToSemilinear`. -/
theorem alongZeroAlgHomEquiv_def (ψ : B →ₐ[R] A)
    (D : differentialOperatorsAlong R (ψ : B →+* A) M N 0) :
    alongZeroAlgHomEquiv R M N ψ D = alongZeroToSemilinear R (ψ : B →+* A) M N D := by
  rfl

/-- Evaluation of `alongZeroAlgHomEquiv` agrees with the underlying `R`-linear map. -/
@[simp, grind =]
theorem alongZeroAlgHomEquiv_apply (ψ : B →ₐ[R] A)
    (D : differentialOperatorsAlong R (ψ : B →+* A) M N 0) (x : M) :
    alongZeroAlgHomEquiv R M N ψ D x = (D : M →ₗ[R] N) x := by
  rfl

/-- Evaluation of the inverse of `alongZeroAlgHomEquiv` recovers the `ψ`-semilinear map. -/
@[simp, grind =]
theorem coe_alongZeroAlgHomEquiv_symm_apply (ψ : B →ₐ[R] A)
    (f : M →ₛₗ[(ψ : B →+* A)] N) (x : M) :
    ((alongZeroAlgHomEquiv R M N ψ).symm f : M →ₗ[R] N) x = f x := by
  rfl

/-- Upward step inclusion `differentialOperatorsAlong R φ M N m ≤ ... (m + 1)`. -/
theorem differentialOperatorsAlong_le_succ (m : ℕ) :
    differentialOperatorsAlong R φ M N m ≤ differentialOperatorsAlong R φ M N (m + 1) := by
  induction m with
  | zero =>
    intro D hD
    rw [mem_differentialOperatorsAlong_succ_iff]
    intro b
    rw [smulCommutatorAlong_eq_zero_of_mem_along_zero hD b]
    exact zero_mem _
  | succ m ih =>
    intro D hD
    rw [mem_differentialOperatorsAlong_succ_iff] at hD ⊢
    exact fun b ↦ ih (hD b)

/-- The order filtration `differentialOperatorsAlong R φ M N` is monotone in `m : ℕ`. -/
theorem differentialOperatorsAlong_mono :
    Monotone (differentialOperatorsAlong R φ M N) :=
  monotone_nat_of_le_succ differentialOperatorsAlong_le_succ

/-- Multiplying the values of `D` by a target scalar `g : A` preserves
`differentialOperatorsAlong R φ M N m`. -/
theorem smul_mem_differentialOperatorsAlong (g : A) {D : M →ₗ[R] N} {m : ℕ}
    (hD : D ∈ differentialOperatorsAlong R φ M N m) :
    g • D ∈ differentialOperatorsAlong R φ M N m := by
  induction m generalizing D with
  | zero =>
    rw [mem_differentialOperatorsAlong_zero_iff_smulCommutatorAlong] at hD ⊢
    intro b
    rw [smulCommutatorAlong_apply_smul, hD, smul_zero]
  | succ m ih =>
    rw [mem_differentialOperatorsAlong_succ_iff] at hD ⊢
    intro b
    rw [smulCommutatorAlong_apply_smul]
    exact ih (hD b)

/-- Characterization of `differentialOperatorsAlong R φ M N m` by the vanishing of
`iterSmulCommutatorAlong R φ bs D` on all lists `bs : List B` of length `m + 1`. -/
theorem mem_along_iff_iterSmulCommutatorAlong_eq_zero
    {m : ℕ} {D : M →ₗ[R] N} :
    D ∈ differentialOperatorsAlong R φ M N m ↔
      ∀ bs : List B, bs.length = m + 1 → iterSmulCommutatorAlong R φ bs D = 0 := by
  induction m generalizing D with
  | zero =>
    rw [mem_differentialOperatorsAlong_zero_iff_smulCommutatorAlong]
    refine ⟨fun h bs hbs ↦ ?_, fun h b ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbs
      simpa using h b
    · simpa using h [b] rfl
  | succ m ih =>
    simp only [mem_differentialOperatorsAlong_succ_iff, ih]
    refine ⟨fun h bs hbs ↦ ?_, fun h b bs hbs ↦ ?_⟩
    · rcases bs with _ | ⟨b, bs⟩
      · cases hbs
      · rw [List.length_cons, Nat.add_right_cancel_iff] at hbs
        rw [iterSmulCommutatorAlong_cons, (commute_smulCommutatorAlong_iter φ b bs).eq,
          mul_apply_eq_comp]
        exact h b bs hbs
    · have hcons := h (b :: bs) (by rw [List.length_cons, hbs])
      rwa [iterSmulCommutatorAlong_cons, (commute_smulCommutatorAlong_iter φ b bs).eq,
        mul_apply_eq_comp] at hcons

/-- Characterization of `differentialOperatorsAlong R φ M N m` by the vanishing of
`iterSmulCommutatorAlongFin R φ (m + 1) f D` on all `(m + 1)`-tuples `f : Fin (m + 1) → B`. -/
theorem mem_along_iff_iterSmulCommutatorAlongFin_eq_zero
    {m : ℕ} {D : M →ₗ[R] N} :
    D ∈ differentialOperatorsAlong R φ M N m ↔
      ∀ f : Fin (m + 1) → B, iterSmulCommutatorAlongFin R φ (m + 1) f D = 0 := by
  induction m generalizing D with
  | zero =>
    rw [mem_differentialOperatorsAlong_zero_iff_smulCommutatorAlong]
    simp only [iterSmulCommutatorAlongFin_succ, iterSmulCommutatorAlongFin_zero, mul_one]
    exact ⟨fun h f ↦ h (f 0), fun h b ↦ h fun _ ↦ b⟩
  | succ m ih =>
    rw [mem_differentialOperatorsAlong_succ_iff, Fin.forall_fin_succ_pi]
    refine forall_congr' fun b ↦ ?_
    rw [ih]
    refine forall_congr' fun f ↦ ?_
    conv_rhs =>
      rw [iterSmulCommutatorAlongFin_succ, Fin.cons_zero, Fin.tail_cons,
        iterSmulCommutatorAlongFin_eq_iterSmulCommutatorAlong,
        (commute_smulCommutatorAlong_iter φ b (List.ofFn f)).eq,
        ← iterSmulCommutatorAlongFin_eq_iterSmulCommutatorAlong, mul_apply_eq_comp]

/-- Three-way equivalence (`List.TFAE`) characterizing differential operators of order at most `m`
along `φ` via recursive membership, lists of length `m + 1`, and `(m + 1)`-tuples. -/
theorem mem_differentialOperatorsAlong_tfae (φ : B →+* A) (m : ℕ) (D : M →ₗ[R] N) :
    List.TFAE [
      D ∈ differentialOperatorsAlong R φ M N m,
      ∀ bs : List B, bs.length = m + 1 → iterSmulCommutatorAlong R φ bs D = 0,
      ∀ f : Fin (m + 1) → B, iterSmulCommutatorAlongFin R φ (m + 1) f D = 0] := by
  have h12 := mem_along_iff_iterSmulCommutatorAlong_eq_zero (φ := φ)
    (m := m) (D := D)
  have h13 := mem_along_iff_iterSmulCommutatorAlongFin_eq_zero (φ := φ)
    (m := m) (D := D)
  intro p hp q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> tauto

/-- Applying `iterSmulCommutatorAlongFin R φ k f` reduces differential order along `φ` from
`m + k` to `m`. -/
theorem iterSmulCommutatorAlongFin_mem_differentialOperatorsAlong
    {m k : ℕ} {D : M →ₗ[R] N}
    (hD : D ∈ differentialOperatorsAlong R φ M N (m + k)) (f : Fin k → B) :
    iterSmulCommutatorAlongFin R φ k f D ∈ differentialOperatorsAlong R φ M N m := by
  induction k generalizing m D with
  | zero => simpa using hD
  | succ k ih =>
    rw [iterSmulCommutatorAlongFin_succ, iterSmulCommutatorAlongFin_eq_iterSmulCommutatorAlong,
      (commute_smulCommutatorAlong_iter φ (f 0) (List.ofFn (Fin.tail f))).eq,
      mul_apply_eq_comp, ← iterSmulCommutatorAlongFin_eq_iterSmulCommutatorAlong]
    exact ih (smulCommutatorAlong_mem_differentialOperatorsAlong (by rwa [← add_assoc] at hD)
      (f 0)) (Fin.tail f)

/-- Ideal-power locality along `φ`: if `I ≤ B` and `J ≤ A` are ideals with `φ b ∈ J` for all
`b ∈ I`, then every `D ∈ differentialOperatorsAlong R φ M N m` maps `I ^ (m + 1) • ⊤` into
`J • ⊤`. -/
theorem apply_mem_smul_top_of_mem_differentialOperatorsAlong
    {D : M →ₗ[R] N} {m : ℕ} (hD : D ∈ differentialOperatorsAlong R φ M N m)
    {I : Ideal B} {J : Ideal A} (hIJ : ∀ b ∈ I, φ b ∈ J)
    {x : M} (hx : x ∈ I ^ (m + 1) • (⊤ : Submodule B M)) :
    D x ∈ J • (⊤ : Submodule A N) := by
  induction m generalizing D x with
  | zero =>
    rw [zero_add, pow_one] at hx
    refine Submodule.smul_induction_on hx (fun b hb y _ ↦ ?_)
      fun y z hy hz ↦ by rw [map_add]; exact add_mem hy hz
    rw [mem_differentialOperatorsAlong_zero_iff.1 hD]
    exact Submodule.smul_mem_smul (hIJ b hb) Submodule.mem_top
  | succ m ih =>
    rw [pow_succ', Submodule.mul_smul] at hx
    refine Submodule.smul_induction_on hx (fun b hb y hy ↦ ?_)
      fun y z hy hz ↦ by rw [map_add]; exact add_mem hy hz
    rw [apply_smul_eq_smulCommutatorAlong_add φ b D y]
    exact add_mem
      (ih (smulCommutatorAlong_mem_differentialOperatorsAlong hD b) hy)
      (Submodule.smul_mem_smul (hIJ b hb) Submodule.mem_top)

end DifferentialOperatorsAlong

section DifferentialOperatorsAlongId

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Along `RingHom.id A`, `differentialOperatorsAlong` coincides with
`TauCeti.differentialOperators`. -/
@[simp, grind =]
theorem differentialOperatorsAlong_id (m : ℕ) :
    differentialOperatorsAlong R (RingHom.id A) M N m =
      differentialOperators R A M N m := by
  induction m with
  | zero =>
    ext D
    simp [mem_differentialOperatorsAlong_zero_iff_smulCommutatorAlong,
      mem_differentialOperators_zero_iff_smulCommutator]
  | succ m ih =>
    ext D
    simp [mem_differentialOperatorsAlong_succ_iff, mem_differentialOperators_succ_iff, ih]

end DifferentialOperatorsAlongId

/-! ### Transport along module equivalences -/

section ConjAlong

variable {R B A M N M' N' : Type*} [CommSemiring R] [CommSemiring B] [CommSemiring A]
  [Algebra R B] [Algebra R A]
  [AddCommMonoid M] [Module B M] [Module R M] [IsScalarTower R B M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [AddCommMonoid M'] [Module B M'] [Module R M'] [IsScalarTower R B M']
  [AddCommGroup N'] [Module A N'] [Module R N'] [IsScalarTower R A N']

/-- Conjugating `D : M →ₗ[R] N` by a `B`-linear equivalence `eM : M' ≃ₗ[B] M` and an `A`-linear
equivalence `eN : N ≃ₗ[A] N'` intertwines `smulCommutatorAlong R φ b`. -/
theorem smulCommutatorAlong_conj_linearEquiv (φ : B →+* A) (eM : M' ≃ₗ[B] M) (eN : N ≃ₗ[A] N')
    (b : B) (D : M →ₗ[R] N) :
    smulCommutatorAlong R φ b
        (eN.toLinearMap.restrictScalars R ∘ₗ D ∘ₗ eM.toLinearMap.restrictScalars R) =
      eN.toLinearMap.restrictScalars R ∘ₗ
        smulCommutatorAlong R φ b D ∘ₗ eM.toLinearMap.restrictScalars R := by
  ext x'
  simp

/-- Conjugating an operator of order at most `m` along `φ` by `eM : M' ≃ₗ[B] M` and
`eN : N ≃ₗ[A] N'` preserves order at most `m` along `φ`. -/
theorem conj_linearEquiv_mem_differentialOperatorsAlong (φ : B →+* A)
    (eM : M' ≃ₗ[B] M) (eN : N ≃ₗ[A] N') {m : ℕ} {D : M →ₗ[R] N}
    (hD : D ∈ differentialOperatorsAlong R φ M N m) :
    eN.toLinearMap.restrictScalars R ∘ₗ D ∘ₗ eM.toLinearMap.restrictScalars R ∈
      differentialOperatorsAlong R φ M' N' m := by
  induction m generalizing D with
  | zero =>
    rw [mem_differentialOperatorsAlong_zero_iff_smulCommutatorAlong] at hD ⊢
    intro b
    rw [smulCommutatorAlong_conj_linearEquiv, hD b]
    simp
  | succ m ih =>
    rw [mem_differentialOperatorsAlong_succ_iff] at hD ⊢
    intro b
    rw [smulCommutatorAlong_conj_linearEquiv]
    exact ih (hD b)

/-- Conjugation by `eM : M' ≃ₗ[B] M` and `eN : N ≃ₗ[A] N'` preserves and reflects membership in
`differentialOperatorsAlong R φ _ _ m`. -/
theorem conj_linearEquiv_mem_differentialOperatorsAlong_iff (φ : B →+* A)
    (eM : M' ≃ₗ[B] M) (eN : N ≃ₗ[A] N') {m : ℕ} {D : M →ₗ[R] N} :
    eN.toLinearMap.restrictScalars R ∘ₗ D ∘ₗ eM.toLinearMap.restrictScalars R ∈
        differentialOperatorsAlong R φ M' N' m ↔
      D ∈ differentialOperatorsAlong R φ M N m := by
  refine ⟨fun h ↦ ?_, conj_linearEquiv_mem_differentialOperatorsAlong φ eM eN⟩
  convert conj_linearEquiv_mem_differentialOperatorsAlong φ eM.symm eN.symm h using 1
  ext x
  simp

variable (R) in
/-- Conjugation `D ↦ eN ∘ D ∘ eM` by a `B`-linear equivalence `eM : M' ≃ₗ[B] M` and an `A`-linear
equivalence `eN : N ≃ₗ[A] N'` as an `R`-linear equivalence on `differentialOperatorsAlong`. -/
def conjAlongEquiv (φ : B →+* A) (eM : M' ≃ₗ[B] M) (eN : N ≃ₗ[A] N') (m : ℕ) :
    differentialOperatorsAlong R φ M N m ≃ₗ[R] differentialOperatorsAlong R φ M' N' m where
  toFun D :=
    ⟨eN.toLinearMap.restrictScalars R ∘ₗ (D : M →ₗ[R] N) ∘ₗ eM.toLinearMap.restrictScalars R,
      conj_linearEquiv_mem_differentialOperatorsAlong φ eM eN D.2⟩
  invFun D :=
    ⟨eN.symm.toLinearMap.restrictScalars R ∘ₗ (D : M' →ₗ[R] N') ∘ₗ
        eM.symm.toLinearMap.restrictScalars R,
      conj_linearEquiv_mem_differentialOperatorsAlong φ eM.symm eN.symm D.2⟩
  map_add' D₁ D₂ := by ext; simp
  map_smul' r D := by ext x'; exact eN.toLinearMap.map_smul_of_tower r _
  left_inv D := by ext; simp
  right_inv D := by ext; simp

/-- Definitional unfolding of `conjAlongEquiv`. -/
theorem conjAlongEquiv_def (φ : B →+* A) (eM : M' ≃ₗ[B] M) (eN : N ≃ₗ[A] N') (m : ℕ)
    (D : differentialOperatorsAlong R φ M N m) :
    conjAlongEquiv R φ eM eN m D =
      ⟨eN.toLinearMap.restrictScalars R ∘ₗ (D : M →ₗ[R] N) ∘ₗ eM.toLinearMap.restrictScalars R,
        conj_linearEquiv_mem_differentialOperatorsAlong φ eM eN D.2⟩ := by
  rfl

/-- Underlying `R`-linear map of `conjAlongEquiv`. -/
@[simp, grind =]
theorem coe_conjAlongEquiv (φ : B →+* A) (eM : M' ≃ₗ[B] M) (eN : N ≃ₗ[A] N') (m : ℕ)
    (D : differentialOperatorsAlong R φ M N m) :
    (conjAlongEquiv R φ eM eN m D : M' →ₗ[R] N') =
      eN.toLinearMap.restrictScalars R ∘ₗ (D : M →ₗ[R] N) ∘ₗ
        eM.toLinearMap.restrictScalars R := by
  rfl

/-- The inverse of `conjAlongEquiv` is conjugation by the inverse module equivalences. -/
@[simp]
theorem conjAlongEquiv_symm (φ : B →+* A) (eM : M' ≃ₗ[B] M) (eN : N ≃ₗ[A] N') (m : ℕ) :
    (conjAlongEquiv R φ eM eN m).symm = conjAlongEquiv R φ eM.symm eN.symm m := by
  rfl

end ConjAlong

section ConjAlongRefl

variable {R B A M N : Type*} [CommSemiring R] [CommSemiring B] [CommSemiring A]
  [Algebra R B] [Algebra R A]
  [AddCommMonoid M] [Module B M] [Module R M] [IsScalarTower R B M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Conjugation by the identity module equivalences is the identity on
`differentialOperatorsAlong`. -/
@[simp]
theorem conjAlongEquiv_refl (φ : B →+* A) (m : ℕ) :
    conjAlongEquiv R φ (LinearEquiv.refl B M) (LinearEquiv.refl A N) m =
      LinearEquiv.refl R (differentialOperatorsAlong R φ M N m) := by
  ext D x
  simp

end ConjAlongRefl

section ConjAlongTrans

variable {R B A M N M' N' M'' N'' : Type*} [CommSemiring R] [CommSemiring B] [CommSemiring A]
  [Algebra R B] [Algebra R A]
  [AddCommMonoid M] [Module B M] [Module R M] [IsScalarTower R B M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [AddCommMonoid M'] [Module B M'] [Module R M'] [IsScalarTower R B M']
  [AddCommGroup N'] [Module A N'] [Module R N'] [IsScalarTower R A N']
  [AddCommMonoid M''] [Module B M''] [Module R M''] [IsScalarTower R B M'']
  [AddCommGroup N''] [Module A N''] [Module R N''] [IsScalarTower R A N'']

/-- Functoriality of `conjAlongEquiv` under composition of module equivalences. -/
theorem conjAlongEquiv_trans (φ : B →+* A) (eM₁ : M' ≃ₗ[B] M) (eM₂ : M'' ≃ₗ[B] M')
    (eN₁ : N ≃ₗ[A] N') (eN₂ : N' ≃ₗ[A] N'') (m : ℕ) :
    (conjAlongEquiv R φ eM₁ eN₁ m).trans (conjAlongEquiv R φ eM₂ eN₂ m) =
      conjAlongEquiv R φ (eM₂.trans eM₁) (eN₁.trans eN₂) m := by
  ext D x''
  simp

end ConjAlongTrans

/-! ### Composition along ring homomorphisms and nilpotent-ideal criterion -/

section CompAlong

variable {R C B A L M N : Type*} [CommSemiring R] [CommSemiring C] [CommSemiring B]
  [CommSemiring A] [Algebra R C] [Algebra R B] [Algebra R A]
  [AddCommMonoid L] [Module C L] [Module R L] [IsScalarTower R C L]
  [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Leibniz rule for `smulCommutatorAlong` of a composite `P ∘ₗ Q` along a composite ring
homomorphism `ψ.comp φ`. -/
theorem smulCommutatorAlong_comp (ψ : B →+* A) (φ : C →+* B) (c : C)
    (P : M →ₗ[R] N) (Q : L →ₗ[R] M) :
    smulCommutatorAlong R (ψ.comp φ) c (P ∘ₗ Q) =
      P ∘ₗ smulCommutatorAlong R φ c Q + smulCommutatorAlong R ψ (φ c) P ∘ₗ Q := by
  ext z
  simp only [smulCommutatorAlong_apply_apply, LinearMap.comp_apply, RingHom.comp_apply,
    LinearMap.add_apply, map_sub]
  abel

/-- Subadditivity of differential order under composition along composable ring homomorphisms
`ψ : B →+* A` and `φ : C →+* B`. -/
theorem comp_mem_differentialOperatorsAlong {ψ : B →+* A} {φ : C →+* B}
    {P : M →ₗ[R] N} {Q : L →ₗ[R] M} {m k : ℕ}
    (hP : P ∈ differentialOperatorsAlong R ψ M N m)
    (hQ : Q ∈ differentialOperatorsAlong R φ L M k) :
    P ∘ₗ Q ∈ differentialOperatorsAlong R (ψ.comp φ) L N (m + k) := by
  induction h : m + k generalizing m k P Q with
  | zero =>
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ k = 0 := by omega
    rw [mem_differentialOperatorsAlong_zero_iff] at hP hQ ⊢
    intro c z
    simp [hP, hQ]
  | succ n ih =>
    rw [mem_differentialOperatorsAlong_succ_iff]
    intro c
    rw [smulCommutatorAlong_comp]
    refine add_mem ?_ ?_
    · rcases k with _ | k
      · simp [smulCommutatorAlong_eq_zero_of_mem_along_zero hQ c]
      · exact ih hP (smulCommutatorAlong_mem_differentialOperatorsAlong hQ c) (by omega)
    · rcases m with _ | m
      · simp [smulCommutatorAlong_eq_zero_of_mem_along_zero hP (φ c)]
      · exact ih (smulCommutatorAlong_mem_differentialOperatorsAlong hP (φ c)) hQ (by omega)

end CompAlong

section NilpotentCriterionAlong

variable {R B A ℬ 𝒜 : Type*} [CommSemiring R] [CommSemiring B] [CommSemiring A]
  [Algebra R B] [Algebra R A]
  [CommSemiring ℬ] [Algebra R ℬ] [Algebra B ℬ] [IsScalarTower R B ℬ]
  [CommRing 𝒜] [Algebra R 𝒜] [Algebra A 𝒜] [IsScalarTower R A 𝒜]

/-- Single-commutator formula for an `R`-linear multiplicative map `Φ : ℬ →ₗ[R] 𝒜` along
`φ : B →+* A`. -/
theorem smulCommutatorAlong_of_map_mul (φ : B →+* A) {Φ : ℬ →ₗ[R] 𝒜}
    (hΦ : ∀ x y : ℬ, Φ (x * y) = Φ x * Φ y) (b : B) (x : ℬ) :
    smulCommutatorAlong R φ b Φ x = (Φ (b • (1 : ℬ)) - φ b • (1 : 𝒜)) * Φ x := by
  have hb : b • x = (b • (1 : ℬ)) * x := by rw [smul_mul_assoc, one_mul]
  have hφb : φ b • Φ x = (φ b • (1 : 𝒜)) * Φ x := by rw [smul_mul_assoc, one_mul]
  rw [smulCommutatorAlong_apply_apply, hb, hΦ, hφb, sub_mul]

/-- `k`-fold iterated commutator formula for an `R`-linear multiplicative map `Φ : ℬ →ₗ[R] 𝒜` along
`φ : B →+* A`. -/
theorem iterSmulCommutatorAlongFin_of_map_mul (φ : B →+* A) (k : ℕ) {Φ : ℬ →ₗ[R] 𝒜}
    (hΦ : ∀ x y : ℬ, Φ (x * y) = Φ x * Φ y) (f : Fin k → B) (x : ℬ) :
    iterSmulCommutatorAlongFin R φ k f Φ x =
      (∏ i : Fin k, (Φ (f i • (1 : ℬ)) - φ (f i) • (1 : 𝒜))) * Φ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hb : f 0 • x = (f 0 • (1 : ℬ)) * x := by rw [smul_mul_assoc, one_mul]
    rw [iterSmulCommutatorAlongFin_succ, mul_apply_eq_comp, smulCommutatorAlong_apply_apply,
      ih (Fin.tail f) (f 0 • x), ih (Fin.tail f) x, hb, hΦ, Fin.prod_univ_succ]
    have hφ0 :
        φ (f 0) • ((∏ i : Fin k, (Φ (f i.succ • (1 : ℬ)) - φ (f i.succ) • (1 : 𝒜))) * Φ x) =
          (φ (f 0) • (1 : 𝒜)) *
            ((∏ i : Fin k, (Φ (f i.succ • (1 : ℬ)) - φ (f i.succ) • (1 : 𝒜))) * Φ x) := by
      rw [smul_mul_assoc, one_mul]
    simp only [Fin.tail_def]
    rw [hφ0]
    ring

/-- Nilpotent-ideal criterion: if `Φ : ℬ →ₗ[R] 𝒜` is multiplicative and every defect
`Φ (b • 1) - φ b • 1` belongs to an ideal `J ≤ 𝒜` satisfying `J ^ (n + 1) = ⊥`, then `Φ` has
differential order at most `n` along `φ`. -/
theorem mem_along_of_map_sub_mem_ideal_pow_eq_bot
    (φ : B →+* A) {n : ℕ} {Φ : ℬ →ₗ[R] 𝒜} (hΦ : ∀ x y : ℬ, Φ (x * y) = Φ x * Φ y)
    {J : Ideal 𝒜} (hJ : ∀ b : B, Φ (b • (1 : ℬ)) - φ b • (1 : 𝒜) ∈ J)
    (hJ_nilp : J ^ (n + 1) = ⊥) :
    Φ ∈ differentialOperatorsAlong R φ ℬ 𝒜 n := by
  rw [mem_along_iff_iterSmulCommutatorAlongFin_eq_zero]
  intro f
  ext x
  rw [iterSmulCommutatorAlongFin_of_map_mul φ (n + 1) hΦ f x, LinearMap.zero_apply]
  have hprod : ∀ (m : ℕ) (g : Fin m → B),
      (∏ i : Fin m, (Φ (g i • (1 : ℬ)) - φ (g i) • (1 : 𝒜))) ∈ J ^ m := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Fin.prod_univ_zero, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ m ihm =>
      intro g
      rw [Fin.prod_univ_succ, pow_succ']
      exact Ideal.mul_mem_mul (hJ (g 0)) (ihm (Fin.tail g))
  have hmem := hprod (n + 1) f
  rw [hJ_nilp, Ideal.mem_bot] at hmem
  rw [hmem, zero_mul]

end NilpotentCriterionAlong

/-! ### Point-derivation and order-zero non-isomorphism examples on `ℤ[X]` -/

section IntPolynomialExamples

/-- The constant-term functional `Polynomial.lcoeff ℤ 0 : ℤ[X] →ₗ[ℤ] ℤ` (`p ↦ p(0)`) has
differential order at most `0` along `Polynomial.evalRingHom (0 : ℤ)`. -/
theorem lcoeff_zero_mem_along_zero_intPolynomial :
    Polynomial.lcoeff ℤ 0 ∈
      differentialOperatorsAlong ℤ (Polynomial.evalRingHom (0 : ℤ)) (Polynomial ℤ) ℤ 0 := by
  rw [mem_differentialOperatorsAlong_zero_iff]
  intro b p
  simp [smul_eq_mul, Polynomial.coeff_zero_eq_eval_zero]

/-- The point-derivation `p ↦ p'(0)` (`Polynomial.lcoeff ℤ 0 ∘ₗ Polynomial.derivative`) has
differential order at most `1` along `Polynomial.evalRingHom (0 : ℤ)`. -/
theorem lcoeff_zero_comp_derivative_mem_along_one_intPolynomial :
    (Polynomial.lcoeff ℤ 0 ∘ₗ Polynomial.derivative) ∈
      differentialOperatorsAlong ℤ (Polynomial.evalRingHom (0 : ℤ)) (Polynomial ℤ) ℤ 1 := by
  have hderiv_eq :
      ((Polynomial.derivative' : Derivation ℤ (Polynomial ℤ) (Polynomial ℤ)) :
        Polynomial ℤ →ₗ[ℤ] Polynomial ℤ) = Polynomial.derivative :=
    LinearMap.ext Polynomial.derivative'_apply
  have hderiv :
      Polynomial.derivative ∈
        differentialOperatorsAlong ℤ (RingHom.id (Polynomial ℤ))
          (Polynomial ℤ) (Polynomial ℤ) 1 := by
    rw [differentialOperatorsAlong_id, ← hderiv_eq]
    exact (Polynomial.derivative' (R := ℤ)).mem_differentialOperators_one
  simpa using comp_mem_differentialOperatorsAlong
    lcoeff_zero_mem_along_zero_intPolynomial hderiv

/-- Evaluating the twisted commutator along `Polynomial.evalRingHom (0 : ℤ)` with `Polynomial.X`
of the point-derivation `p ↦ p'(0)` at `1` yields `1`. -/
theorem smulCommutatorAlong_lcoeff_comp_derivative_X_intPolynomial :
    smulCommutatorAlong ℤ (Polynomial.evalRingHom (0 : ℤ)) Polynomial.X
      (Polynomial.lcoeff ℤ 0 ∘ₗ Polynomial.derivative) 1 = 1 := by
  simp [smul_eq_mul]

/-- The point-derivation `p ↦ p'(0)` does not have differential order at most `0` along
`Polynomial.evalRingHom (0 : ℤ)`. -/
theorem lcoeff_zero_comp_derivative_notMem_along_zero_intPolynomial :
    (Polynomial.lcoeff ℤ 0 ∘ₗ Polynomial.derivative) ∉
      differentialOperatorsAlong ℤ (Polynomial.evalRingHom (0 : ℤ)) (Polynomial ℤ) ℤ 0 := by
  intro hD
  have h1 := smulCommutatorAlong_lcoeff_comp_derivative_X_intPolynomial
  rw [smulCommutatorAlong_eq_zero_of_mem_along_zero hD Polynomial.X,
    LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- Counterexample showing that without `RingHomCompTriple (algebraMap R B) φ (algebraMap R A)`,
`differentialOperatorsAlong R φ M N 0` need not be in bijection with `M →ₛₗ[φ] N`: taking
`R = B = A = M = N = ℤ[X]` and `φ = Polynomial.C.comp (Polynomial.evalRingHom 0)`, the order-zero
submodule is trivial whereas `ℤ[X] →ₛₗ[φ] ℤ[X]` is nontrivial. -/
theorem isEmpty_alongZero_equiv_semilinear_intPolynomial :
    let φ : Polynomial ℤ →+* Polynomial ℤ :=
      Polynomial.C.comp (Polynomial.evalRingHom (0 : ℤ))
    IsEmpty (differentialOperatorsAlong (Polynomial ℤ) φ (Polynomial ℤ) (Polynomial ℤ) 0
      ≃ₗ[Polynomial ℤ] (Polynomial ℤ →ₛₗ[φ] Polynomial ℤ)) := by
  intro φ
  refine ⟨fun e ↦ ?_⟩
  let f : Polynomial ℤ →ₛₗ[φ] Polynomial ℤ :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun b p ↦ by simp [smul_eq_mul] }
  have hf : f ≠ 0 := fun h0 ↦ by
    have h1 : f 1 = 0 := congr($h0 1)
    simp [f] at h1
  let D := e.symm f
  have hDX : Polynomial.X * D.1 1 = 0 := by
    calc
      Polynomial.X * D.1 1 = D.1 (Polynomial.X • (1 : Polynomial ℤ)) := by
        rw [← smul_eq_mul, ← D.1.map_smul]
      _ = φ Polynomial.X • D.1 1 :=
        mem_differentialOperatorsAlong_zero_iff.1 D.2 Polynomial.X 1
      _ = 0 := by simp [φ]
  have hD1 : D.1 1 = 0 := (mul_eq_zero.mp hDX).resolve_left Polynomial.X_ne_zero
  have hD0 : D = 0 :=
    Subtype.ext <| LinearMap.ext fun p ↦ by
      have hp : p = p • (1 : Polynomial ℤ) := by simp
      rw [hp, D.1.map_smul, hD1, smul_zero]
      rfl
  exact hf (by simpa [D, hD0] using (e.apply_symm_apply f).symm)

end IntPolynomialExamples

end PaperLib.DifferentialOperator

module

public import PaperLib.GroupTheory.GroupCohomology.BaerSum
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.Module.ZMod

/-!
# Commutator Splitting of $H^2(A, B)$, Symmetric Subgroup, and Cup-Product Realizations

For abelian groups $A$ and $B$ with trivial $A$-action on $B$, we develop the commutator exact
sequence $0 \to \mathrm{Ext}_{\mathrm{ab}}(A, B) \to H^2(A, B) \xrightarrow{\omega_B}
\mathrm{Alt}^2_{\mathbb{Z}}(A, B) \to 0$, its canonical splitting when squaring is bijective on
$B$, and its exact cup-product realization and $\mathbb{F}_p$-spanning.

## Main declarations

* `TauCeti.FactorSet.IsSymmetric`, `TauCeti.FactorSet.commutatorAlt`,
  `groupCohomology.commutatorMap`, `groupCohomology.symmetricH2`,
  `groupCohomology.ker_commutatorMap`, `TauCeti.GroupExtension.inl_commutatorMap_factorSet`,
  `TauCeti.GroupExtension.forall_mul_comm_iff_mem_symmetricH2`,
  `TauCeti.FactorSet.exists_ne_one_isSymmetric_and_not_isSymmetric`.
* `groupCohomology.isUnit_two_zmod`, `groupCohomology.odd_natCard_of_pow_prime_eq_one`,
  `groupCohomology.bijective_mul_self_of_odd_natCard`,
  `groupCohomology.bijective_mul_self_of_isUnit_two`, `groupCohomology.halfMulEquiv`,
  `groupCohomology.halfFactorSet`, `groupCohomology.canonicalSplittingH2`,
  `groupCohomology.commutatorMap_canonicalSplittingH2`, `groupCohomology.symmetricPartH2`,
  `groupCohomology.h2EquivSymmetricProdAlt`.
* `TauCeti.FactorSet.cupFactorSet`, `groupCohomology.wedgeAlt`, `groupCohomology.cupH2`,
  `groupCohomology.cupH2_eq_canonicalSplittingH2_wedgeAlt`, `groupCohomology.cupExtension`,
  `groupCohomology.range_canonicalSplittingH2_eq_closure_cupH2`,
  `groupCohomology.exists_cupH2_eq_canonicalSplittingH2_and_ne_two_nsmul`.
-/

public section

open scoped commutatorElement
open TauCeti

section AltHelpers

private lemma alt2_map_add_left {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (γ : AlternatingMap R M N (Fin 2)) (x₁ x₂ y : M) :
    γ ![x₁ + x₂, y] = γ ![x₁, y] + γ ![x₂, y] := by
  have hu (z : M) : Function.update ![0, y] (0 : Fin 2) z = ![z, y] := by ext i; fin_cases i <;> rfl
  simpa only [hu] using γ.map_update_add ![0, y] (0 : Fin 2) x₁ x₂

private lemma alt2_map_add_right {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (γ : AlternatingMap R M N (Fin 2)) (x y₁ y₂ : M) :
    γ ![x, y₁ + y₂] = γ ![x, y₁] + γ ![x, y₂] := by
  have hu (z : M) : Function.update ![x, 0] (1 : Fin 2) z = ![x, z] := by ext i; fin_cases i <;> rfl
  simpa only [hu] using γ.map_update_add ![x, 0] (1 : Fin 2) y₁ y₂

private lemma alt2_map_smul_left {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (γ : AlternatingMap R M N (Fin 2)) (r : R) (x y : M) :
    γ ![r • x, y] = r • γ ![x, y] := by
  have hu (z : M) : Function.update ![x, y] (0 : Fin 2) z = ![z, y] := by ext i; fin_cases i <;> rfl
  simpa only [hu] using γ.map_update_smul ![x, y] (0 : Fin 2) r x

private lemma alt2_map_smul_right {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (γ : AlternatingMap R M N (Fin 2)) (r : R) (x y : M) :
    γ ![x, r • y] = r • γ ![x, y] := by
  have hu (z : M) : Function.update ![x, y] (1 : Fin 2) z = ![x, z] := by ext i; fin_cases i <;> rfl
  simpa only [hu] using γ.map_update_smul ![x, y] (1 : Fin 2) r y

private lemma alt2_map_swap {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (γ : AlternatingMap R M N (Fin 2)) (x y : M) :
    γ ![y, x] = -γ ![x, y] := by
  have hcomp : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by ext i; fin_cases i <;> rfl
  simpa only [hcomp] using γ.map_swap ![x, y] (i := (0 : Fin 2)) (j := (1 : Fin 2)) Fin.zero_ne_one

private lemma alt2_map_self {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (γ : AlternatingMap R M N (Fin 2)) (x : M) :
    γ ![x, x] = 0 :=
  γ.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl Fin.zero_ne_one

private def mkAlt2 {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M → M → N)
    (hadd_left : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hadd_right : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ + f x y₂)
    (hdiag : ∀ x, f x x = 0) : AlternatingMap ℤ M N (Fin 2) where
  toFun v := f (v 0) (v 1)
  map_update_add' := by
    intro hdec v i x y
    have : hdec = instDecidableEqFin 2 := Subsingleton.elim _ _; subst this
    fin_cases i
    · simpa only [Fin.zero_eta, Function.update_self,
        Function.update_of_ne Fin.zero_ne_one.symm] using hadd_left x y (v 1)
    · simpa only [Fin.mk_one, Function.update_self,
        Function.update_of_ne Fin.zero_ne_one] using hadd_right (v 0) x y
  map_update_smul' := by
    intro hdec v i n x
    have : hdec = instDecidableEqFin 2 := Subsingleton.elim _ _; subst this
    fin_cases i
    · simpa only [Fin.zero_eta, Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
        AddMonoidHom.mk'_apply, RingHom.id_apply] using
        map_zsmul (AddMonoidHom.mk' (fun a ↦ f a (v 1)) fun a₁ a₂ ↦ hadd_left a₁ a₂ (v 1)) n x
    · simpa only [Fin.mk_one, Function.update_self, Function.update_of_ne Fin.zero_ne_one,
        AddMonoidHom.mk'_apply, RingHom.id_apply] using
        map_zsmul (AddMonoidHom.mk' (fun b ↦ f (v 0) b) fun b₁ b₂ ↦ hadd_right (v 0) b₁ b₂) n x
  map_eq_zero_of_eq' v i j hv hij := by
    have hv01 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hv
      · exact hv.symm
      · exact (hij rfl).elim
    rw [hv01, hdiag]

end AltHelpers

namespace groupCohomology

/-- For an odd prime `p`, `2` is a unit in `ZMod p`. -/
theorem isUnit_two_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : IsUnit (2 : ZMod p) :=
  isUnit_iff_ne_zero.mpr fun h20 ↦ by
    have hcast : ((2 : ℕ) : ZMod p) = 0 := by simpa using h20
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hcast
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hdvd)

/-- A finite abelian group of odd prime exponent `p` has odd cardinality. -/
theorem odd_natCard_of_pow_prime_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {B : Type*} [CommGroup B] [Finite B] (hexpB : ∀ b : B, b ^ p = 1) :
    Odd (Nat.card B) := by
  let _ : Fintype B := Fintype.ofFinite B
  rw [Nat.odd_iff]
  by_contra hne
  have h2dvd : 2 ∣ Fintype.card B := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.dvd_of_mod_eq_zero (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
  have h2p : 2 ∣ p := by rw [← hb]; exact orderOf_dvd_of_pow_eq_one (hexpB b)
  exact hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp h2p).symm

end groupCohomology

/-! ### 1. Commutator Alternating Map and Symmetric Subgroup of $H^2(A, B)$ -/

namespace TauCeti.FactorSet

section CommutatorAlt

variable {A B : Type*} [CommGroup A] [CommGroup B] [MulDistribMulAction A B]

/-- A factor set `α : FactorSet A B` on a commutative group `A` is **symmetric** if
`α (a₁, a₂) = α (a₂, a₁)` for all `a₁, a₂ : A`. -/
def IsSymmetric (α : FactorSet A B) : Prop := ∀ a₁ a₂ : A, α (a₁, a₂) = α (a₂, a₁)

@[simp, grind =] theorem isSymmetric_iff (α : FactorSet A B) :
    α.IsSymmetric ↔ ∀ a₁ a₂ : A, α (a₁, a₂) = α (a₂, a₁) := Iff.rfl

theorem isSymmetric_one : (1 : FactorSet A B).IsSymmetric := fun _ _ ↦ by simp

/-- Pointwise product of symmetric factor sets is symmetric. -/
theorem IsSymmetric.mul {α β : FactorSet A B} (hα : α.IsSymmetric) (hβ : β.IsSymmetric) :
    (α * β).IsSymmetric := fun a₁ a₂ ↦ by simp [hα a₁ a₂, hβ a₁ a₂]

/-- Pointwise inverse of a symmetric factor set is symmetric. -/
theorem IsSymmetric.inv {α : FactorSet A B} (hα : α.IsSymmetric) : α⁻¹.IsSymmetric :=
  fun a₁ a₂ ↦ by simp [hα a₁ a₂]

private theorem commutatorRatio_mul_left (α : FactorSet A B)
    (htriv : ∀ (a : A) (b : B), a • b = b) (a₁ a₂ b : A) :
    α (a₁ * a₂, b) / α (b, a₁ * a₂) =
      (α (a₁, b) / α (b, a₁)) * (α (a₂, b) / α (b, a₂)) := by
  have e1 := sub_eq_zero.mpr
    (congrArg Additive.ofMul (by simpa [htriv] using α.isMulCocycle₂ a₁ a₂ b))
  have e2 := sub_eq_zero.mpr (congrArg Additive.ofMul
    (by simpa [htriv, mul_comm a₁ b, mul_comm b a₂] using α.isMulCocycle₂ a₁ b a₂))
  have e3 := sub_eq_zero.mpr
    (congrArg Additive.ofMul (by simpa [htriv] using α.isMulCocycle₂ b a₁ a₂))
  simp only [ofMul_mul] at e1 e2 e3
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  rw [← @sub_eq_zero (Additive B) _]
  calc Additive.ofMul (α (a₁ * a₂, b)) - Additive.ofMul (α (b, a₁ * a₂)) -
        (Additive.ofMul (α (a₁, b)) - Additive.ofMul (α (b, a₁)) +
          (Additive.ofMul (α (a₂, b)) - Additive.ofMul (α (b, a₂))))
      = (Additive.ofMul (α (a₁ * a₂, b)) + Additive.ofMul (α (a₁, a₂)) -
          (Additive.ofMul (α (a₂, b)) + Additive.ofMul (α (a₁, a₂ * b)))) -
        (Additive.ofMul (α (b * a₁, a₂)) + Additive.ofMul (α (a₁, b)) -
          (Additive.ofMul (α (b, a₂)) + Additive.ofMul (α (a₁, a₂ * b)))) +
        (Additive.ofMul (α (b * a₁, a₂)) + Additive.ofMul (α (b, a₁)) -
          (Additive.ofMul (α (a₁, a₂)) + Additive.ofMul (α (b, a₁ * a₂)))) := by abel
    _ = 0 := by rw [e1, e2, e3]; abel

private theorem commutatorRatio_mul_right (α : FactorSet A B)
    (htriv : ∀ (a : A) (b : B), a • b = b) (a b₁ b₂ : A) :
    α (a, b₁ * b₂) / α (b₁ * b₂, a) =
      (α (a, b₁) / α (b₁, a)) * (α (a, b₂) / α (b₂, a)) := by
  simpa only [inv_div, mul_inv] using congrArg Inv.inv (commutatorRatio_mul_left α htriv b₁ b₂ a)

/-- For a trivial action of a commutative group `A` on `B`, the **commutator alternating pairing**
of a factor set `α : FactorSet A B`, sending
`![a₁, a₂] ↦ Additive.ofMul (α (a₁, a₂) / α (a₂, a₁))`. -/
def commutatorAlt (α : FactorSet A B) (htriv : ∀ (a : A) (b : B), a • b = b) :
    AlternatingMap ℤ (Additive A) (Additive B) (Fin 2) :=
  mkAlt2
    (fun x y ↦ Additive.ofMul (α (Additive.toMul x, Additive.toMul y) /
      α (Additive.toMul y, Additive.toMul x)))
    (fun x₁ x₂ y ↦ by rw [toMul_add, commutatorRatio_mul_left α htriv, ofMul_mul])
    (fun x y₁ y₂ ↦ by rw [toMul_add, commutatorRatio_mul_right α htriv, ofMul_mul])
    (fun x ↦ by simp)

/-- Defining formula for `TauCeti.FactorSet.commutatorAlt`. -/
theorem commutatorAlt_def (α : FactorSet A B) (htriv : ∀ (a : A) (b : B), a • b = b)
    (v : Fin 2 → Additive A) :
    α.commutatorAlt htriv v = Additive.ofMul (α (Additive.toMul (v 0), Additive.toMul (v 1)) /
      α (Additive.toMul (v 1), Additive.toMul (v 0))) := by rfl

@[simp, grind =] theorem commutatorAlt_apply (α : FactorSet A B)
    (htriv : ∀ (a : A) (b : B), a • b = b) (v : Fin 2 → Additive A) :
    α.commutatorAlt htriv v = Additive.ofMul (α (Additive.toMul (v 0), Additive.toMul (v 1)) /
      α (Additive.toMul (v 1), Additive.toMul (v 0))) := by rfl

@[simp] theorem commutatorAlt_one (htriv : ∀ (a : A) (b : B), a • b = b) :
    (1 : FactorSet A B).commutatorAlt htriv = 0 := by ext v; simp

@[simp] theorem commutatorAlt_mul (α β : FactorSet A B) (htriv : ∀ (a : A) (b : B), a • b = b) :
    (α * β).commutatorAlt htriv = α.commutatorAlt htriv + β.commutatorAlt htriv := by
  ext v; simp only [commutatorAlt_apply, mul_apply, add_apply, ← ofMul_mul, mul_div_mul_comm]

@[simp] theorem commutatorAlt_inv (α : FactorSet A B) (htriv : ∀ (a : A) (b : B), a • b = b) :
    α⁻¹.commutatorAlt htriv = -α.commutatorAlt htriv := by
  ext v; simp only [commutatorAlt_apply, inv_apply, neg_apply, ← ofMul_inv, inv_div]
  rw [div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]

/-- A factor set has trivial commutator alternating pairing if and only if it is symmetric. -/
theorem commutatorAlt_eq_zero_iff (α : FactorSet A B) (htriv : ∀ (a : A) (b : B), a • b = b) :
    α.commutatorAlt htriv = 0 ↔ α.IsSymmetric := by
  refine ⟨fun h a₁ a₂ ↦ ?_, fun h ↦ ?_⟩
  · have hv := DFunLike.congr_fun h ![Additive.ofMul a₁, Additive.ofMul a₂]
    simp only [commutatorAlt_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, toMul_ofMul, zero_apply] at hv
    exact div_eq_one.mp (Additive.ofMul.injective hv)
  · ext v; simp [h (Additive.toMul (v 0)) (Additive.toMul (v 1))]

/-- Cohomologous factor sets on a commutative group with trivial action induce the same
commutator alternating pairing, because coboundaries are symmetric. -/
theorem commutatorAlt_eq_of_isMulCoboundary₂ {α β : FactorSet A B}
    (htriv : ∀ (a : A) (b : B), a • b = b)
    (h : groupCohomology.IsMulCoboundary₂ fun p : A × A ↦ α p / β p) :
    α.commutatorAlt htriv = β.commutatorAlt htriv := by
  obtain ⟨x, hx⟩ := h
  refine AlternatingMap.ext fun v ↦ ?_
  set a := Additive.toMul (v 0)
  set b := Additive.toMul (v 1)
  have h1 := sub_eq_zero.mpr (congrArg Additive.ofMul (hx a b))
  have h2 := sub_eq_zero.mpr (congrArg Additive.ofMul (hx b a))
  simp only [htriv, mul_comm b a, ofMul_mul, ofMul_div] at h1 h2
  rw [commutatorAlt_apply, commutatorAlt_apply, ofMul_div, ofMul_div, ← sub_eq_zero]
  calc Additive.ofMul (α (a, b)) - Additive.ofMul (α (b, a)) -
        (Additive.ofMul (β (a, b)) - Additive.ofMul (β (b, a)))
      = -(Additive.ofMul (x b) - Additive.ofMul (x (a * b)) + Additive.ofMul (x a) -
            (Additive.ofMul (α (a, b)) - Additive.ofMul (β (a, b)))) +
        (Additive.ofMul (x a) - Additive.ofMul (x (a * b)) + Additive.ofMul (x b) -
            (Additive.ofMul (α (b, a)) - Additive.ofMul (β (b, a)))) := by abel
    _ = 0 := by rw [h1, h2]; abel

/-- For a trivial action on a commutative group `A`, the twisted extension `α.Extension` is
commutative if and only if `α` is symmetric. -/
theorem isSymmetric_iff_forall_mul_comm (α : FactorSet A B)
    (htriv : ∀ (a : A) (b : B), a • b = b) :
    α.IsSymmetric ↔ ∀ x y : α.Extension, x * y = y * x := by
  refine ⟨fun hsymm x y ↦ ?_, fun hcomm a₁ a₂ ↦ ?_⟩
  · ext
    · simp only [Extension.mul_left, htriv, hsymm x.right y.right]; ac_rfl
    · exact mul_comm x.right y.right
  · simpa [htriv] using congrArg Extension.left (hcomm ⟨1, a₁⟩ ⟨1, a₂⟩)

end CommutatorAlt

end TauCeti.FactorSet

namespace groupCohomology

section CommutatorMap

variable {A B : Type} [CommGroup A] [CommGroup B] [MulDistribMulAction A B]

/-- The **commutator homomorphism**
$\omega_B \colon H^2(A, B) \to \mathrm{Alt}^2_{\mathbb{Z}}(A, B)$
for commutative groups $A, B$ with trivial $A$-action on $B$, sending the class of a factor set
$\alpha$ to its commutator alternating pairing `(a₁, a₂) ↦ α (a₁, a₂) / α (a₂, a₁)`. -/
noncomputable def commutatorMap (htriv : ∀ (a : A) (b : B), a • b = b) :
    H2 (Rep.ofMulDistribMulAction A B) →+ AlternatingMap ℤ (Additive A) (Additive B) (Fin 2) where
  toFun c := Quotient.liftOn ((FactorSet.cohomologyClassAddEquiv A B).symm c)
    (fun α : FactorSet A B ↦ α.commutatorAlt htriv) fun _ _ h ↦
      FactorSet.commutatorAlt_eq_of_isMulCoboundary₂ htriv
        ((FactorSet.cohomologyClass_eq_iff _ _).mp
          (FactorSet.isCohomologous_iff_cohomologyClass_eq.mp
            (FactorSet.isCohomologousSetoid_apply.mp h)))
  map_zero' := by
    rw [map_zero, ← FactorSet.mk_one_isCohomologousSetoid]; exact FactorSet.commutatorAlt_one htriv
  map_add' x y := by
    rw [map_add]
    generalize (FactorSet.cohomologyClassAddEquiv A B).symm x = qx
    generalize (FactorSet.cohomologyClassAddEquiv A B).symm y = qy
    refine Quotient.inductionOn₂ qx qy fun α β ↦ ?_
    rw [← FactorSet.mk_mul_isCohomologousSetoid]; exact FactorSet.commutatorAlt_mul α β htriv

/-- Defining expression for `groupCohomology.commutatorMap`. -/
theorem commutatorMap_def (htriv : ∀ (a : A) (b : B), a • b = b)
    (c : H2 (Rep.ofMulDistribMulAction A B)) :
    commutatorMap htriv c = Quotient.liftOn ((FactorSet.cohomologyClassAddEquiv A B).symm c)
      (fun α : FactorSet A B ↦ α.commutatorAlt htriv) fun _ _ h ↦
        FactorSet.commutatorAlt_eq_of_isMulCoboundary₂ htriv
          ((FactorSet.cohomologyClass_eq_iff _ _).mp
            (FactorSet.isCohomologous_iff_cohomologyClass_eq.mp
              (FactorSet.isCohomologousSetoid_apply.mp h))) := by rfl

@[simp, grind =] theorem commutatorMap_cohomologyClass (htriv : ∀ (a : A) (b : B), a • b = b)
    (α : FactorSet A B) : commutatorMap htriv α.cohomologyClass = α.commutatorAlt htriv := by
  rw [commutatorMap_def, FactorSet.cohomologyClassAddEquiv_symm_apply]; rfl

variable (A B) in
/-- The **symmetric subgroup** `Ext¹_ab(A, B) ⊆ H²(A, B)` consisting of cohomology classes
represented by symmetric factor sets (equivalently, abelian central extensions of `A` by `B`). -/
def symmetricH2 : AddSubgroup (H2 (Rep.ofMulDistribMulAction A B)) where
  carrier := {c | ∃ α : FactorSet A B, α.IsSymmetric ∧ α.cohomologyClass = c}
  zero_mem' := ⟨1, FactorSet.isSymmetric_one, FactorSet.cohomologyClass_one⟩
  add_mem' := by
    rintro _ _ ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩
    exact ⟨α * β, hα.mul hβ, FactorSet.cohomologyClass_mul α β⟩
  neg_mem' := by rintro _ ⟨α, hα, rfl⟩; exact ⟨α⁻¹, hα.inv, FactorSet.cohomologyClass_inv α⟩

@[simp, grind =] theorem mem_symmetricH2_iff {c : H2 (Rep.ofMulDistribMulAction A B)} :
    c ∈ symmetricH2 A B ↔ ∃ α : FactorSet A B, α.IsSymmetric ∧ α.cohomologyClass = c := Iff.rfl

/-- **Exactness at $H^2(A, B)$**: for a trivial action of a commutative group $A$ on $B$, the
kernel of `commutatorMap` is precisely the symmetric subgroup `symmetricH2 A B`. -/
theorem ker_commutatorMap (htriv : ∀ (a : A) (b : B), a • b = b) :
    (commutatorMap htriv).ker = symmetricH2 A B := by
  ext c; rw [AddMonoidHom.mem_ker, mem_symmetricH2_iff]
  refine ⟨fun hc ↦ ?_, fun ⟨α, hα, h⟩ ↦ h ▸ ?_⟩
  · obtain ⟨α, rfl⟩ := FactorSet.exists_cohomologyClass_eq c
    exact ⟨α, (FactorSet.commutatorAlt_eq_zero_iff α htriv).mp
      (commutatorMap_cohomologyClass htriv α ▸ hc), rfl⟩
  · rwa [commutatorMap_cohomologyClass, FactorSet.commutatorAlt_eq_zero_iff]

/-- Naturality of `commutatorMap` under contravariant pullback along `f : A' →* A`. -/
theorem commutatorMap_pullback {A' : Type} [CommGroup A'] [MulDistribMulAction A' B]
    (htriv : ∀ (a : A) (b : B), a • b = b) (htriv' : ∀ (a' : A') (b : B), a' • b = b)
    (f : A' →* A) (c : H2 (Rep.ofMulDistribMulAction A B)) (v : Fin 2 → Additive A') :
    commutatorMap htriv'
        (groupCohomology.map f (Rep.resOfMulDistribMulActionHom f fun a' b ↦ by
          rw [htriv', htriv]) 2 c) v =
      commutatorMap htriv c (fun i ↦ Additive.ofMul (f (Additive.toMul (v i)))) := by
  obtain ⟨α, rfl⟩ := FactorSet.exists_cohomologyClass_eq c
  rw [← FactorSet.cohomologyClass_comap α f (fun a' b ↦ by rw [htriv', htriv]),
    commutatorMap_cohomologyClass, commutatorMap_cohomologyClass]
  simp

end CommutatorMap

end groupCohomology

namespace TauCeti.GroupExtension

section CentralCommutator

variable {A B : Type} [CommGroup A] [CommGroup B] [MulDistribMulAction A B]
  {E : Type*} [Group E] {S : GroupExtension B E A}

/-- In a central extension `S : GroupExtension B E A` of a commutative group `A` by `B`, the
commutator `⁅e₁, e₂⁆` of any lifts of `a₁, a₂ : A` agrees with the image under `S.inl` of the
commutator pairing `commutatorMap` applied to the cohomology class of `S`. -/
theorem inl_commutatorMap_factorSet (htriv : ∀ (a : A) (b : B), a • b = b)
    (σ : S.Section) (hσ : σ 1 = 1) (hact : InducesAction S)
    {e₁ e₂ : E} {a₁ a₂ : A} (h₁ : S.rightHom e₁ = a₁) (h₂ : S.rightHom e₂ = a₂) :
    S.inl (Additive.toMul (groupCohomology.commutatorMap htriv
        (factorSet σ hσ hact).cohomologyClass ![Additive.ofMul a₁, Additive.ofMul a₂])) =
      ⁅e₁, e₂⁆ := by
  rw [groupCohomology.commutatorMap_cohomologyClass]
  let eEquiv := factorSetToGroupExtensionEquiv σ hσ hact
  let x := eEquiv.symm e₁; let y := eEquiv.symm e₂
  have hx : x.right = a₁ := by
    simpa [x, eEquiv, h₁] using _root_.GroupExtension.Equiv.rightHom_map eEquiv.symm e₁
  have hy : y.right = a₂ := by
    simpa [y, eEquiv, h₂] using _root_.GroupExtension.Equiv.rightHom_map eEquiv.symm e₂
  have hmap := congrArg eEquiv
    (FactorSet.commutatorElement_eq_inl (factorSet σ hσ hact) htriv x y)
  simp only [map_commutatorElement, _root_.GroupExtension.Equiv.apply_symm_apply, x, y,
    ← FactorSet.groupExtension_inl, _root_.GroupExtension.Equiv.map_inl, hx, hy] at hmap
  simpa using hmap.symm

/-- For a central extension `S : GroupExtension B E A` of a commutative group `A` by `B`, the
total group `E` is commutative if and only if the class of `S` lies in `symmetricH2 A B`. -/
theorem forall_mul_comm_iff_mem_symmetricH2 (htriv : ∀ (a : A) (b : B), a • b = b)
    (σ : S.Section) (hσ : σ 1 = 1) (hact : InducesAction S) :
    (∀ e₁ e₂ : E, e₁ * e₂ = e₂ * e₁) ↔
      (factorSet σ hσ hact).cohomologyClass ∈ groupCohomology.symmetricH2 A B := by
  rw [← groupCohomology.ker_commutatorMap htriv, AddMonoidHom.mem_ker,
    groupCohomology.commutatorMap_cohomologyClass, FactorSet.commutatorAlt_eq_zero_iff,
    FactorSet.isSymmetric_iff_forall_mul_comm _ htriv]
  let e := factorSetToGroupExtensionEquiv σ hσ hact
  exact ⟨fun hcomm x y ↦ e.injective (by simp [hcomm (e x) (e y)]),
    fun hcomm e₁ e₂ ↦ by simpa using congrArg e (hcomm (e.symm e₁) (e.symm e₂))⟩

end CentralCommutator

end TauCeti.GroupExtension

/-! ### 2. Canonical Splitting When Multiplication by $2$ Is Bijective -/

namespace groupCohomology

section BijectiveMulSelf

/-- If `Odd (Nat.card B)` for a commutative group `B`, then squaring `b ↦ b * b` is bijective. -/
theorem bijective_mul_self_of_odd_natCard {B : Type*} [CommGroup B] (hodd : Odd (Nat.card B)) :
    Function.Bijective (fun b : B ↦ b * b) := by
  have hfin : Finite B :=
    Nat.finite_of_card_ne_zero fun h0 ↦ by rw [h0] at hodd; exact Nat.not_odd_zero hodd
  let _ : Fintype B := Fintype.ofFinite B
  obtain ⟨k, hk⟩ := hodd
  have hcard (b : B) : b ^ Nat.card B = 1 := by
    rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
  refine Function.bijective_iff_has_inverse.mpr ⟨fun b ↦ b ^ (k + 1), fun b ↦ ?_, fun b ↦ ?_⟩
  · calc (b * b) ^ (k + 1) = (b ^ 2) ^ (k + 1) := by rw [sq]
      _ = b ^ (2 * k + 1) * b := by rw [← pow_mul, mul_add, mul_one, ← pow_succ]
      _ = b ^ Nat.card B * b := by rw [hk]
      _ = b := by rw [hcard b, one_mul]
  · calc b ^ (k + 1) * b ^ (k + 1) = b ^ (2 * k + 1) * b := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
      _ = b ^ Nat.card B * b := by rw [hk]
      _ = b := by rw [hcard b, one_mul]

/-- If `M` is a module over a ring `R` in which `2` is a unit, then squaring on `Multiplicative M`
is bijective. -/
theorem bijective_mul_self_of_isUnit_two {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (h2 : IsUnit (2 : R)) : Function.Bijective (fun b : Multiplicative M ↦ b * b) := by
  obtain ⟨u, hu⟩ := h2
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun b ↦ Multiplicative.ofAdd ((↑u⁻¹ : R) • Multiplicative.toAdd b), fun b ↦ ?_, fun b ↦ ?_⟩
  · apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd, toAdd_mul]
    rw [← two_smul R, ← hu, ← mul_smul, Units.inv_mul, one_smul]
  · apply Multiplicative.toAdd.injective; simp only [toAdd_mul, toAdd_ofAdd]
    rw [← two_smul R, ← hu, ← mul_smul, Units.mul_inv, one_smul]

end BijectiveMulSelf

section CanonicalSplitting

variable {A B : Type} [CommGroup A] [CommGroup B] [MulDistribMulAction A B]

private def sqMonoidHom : B →* B :=
  ⟨⟨fun b ↦ b * b, mul_one 1⟩, fun b₁ b₂ ↦ mul_mul_mul_comm b₁ b₂ b₁ b₂⟩

/-- The unique square-root equivalence on `B` when `b ↦ b * b` is bijective. -/
noncomputable def halfMulEquiv (h2 : Function.Bijective (fun b : B ↦ b * b)) : B ≃* B :=
  (MulEquiv.ofBijective (sqMonoidHom (B := B)) h2).symm

@[simp, grind =] theorem halfMulEquiv_mul_self (h2 : Function.Bijective (fun b : B ↦ b * b))
    (b : B) : halfMulEquiv h2 b * halfMulEquiv h2 b = b := by
  exact (MulEquiv.ofBijective (sqMonoidHom (B := B)) h2).apply_symm_apply b

@[simp, grind =] theorem halfMulEquiv_apply_mul_self (h2 : Function.Bijective (fun b : B ↦ b * b))
    (b : B) : halfMulEquiv h2 (b * b) = b := by
  exact (MulEquiv.ofBijective (sqMonoidHom (B := B)) h2).symm_apply_apply b

/-- Given an alternating pairing `γ : AlternatingMap ℤ (Additive A) (Additive B) (Fin 2)` and
bijective squaring on `B`, the factor set `(a₁, a₂) ↦ half (γ ![a₁, a₂])`. -/
noncomputable def halfFactorSet (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b))
    (γ : AlternatingMap ℤ (Additive A) (Additive B) (Fin 2)) : FactorSet A B where
  toFun p := halfMulEquiv h2 (Additive.toMul (γ ![Additive.ofMul p.1, Additive.ofMul p.2]))
  isMulCocycle₂' a₁ a₂ a₃ := by
    simp only [htriv, ← map_mul, ← toMul_add, ofMul_mul]
    congr 2; rw [alt2_map_add_left, alt2_map_add_right]; abel
  map_one_one' := by rw [alt2_map_self, toMul_zero, map_one]

/-- Defining formula for `groupCohomology.halfFactorSet`. -/
theorem halfFactorSet_def (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b))
    (γ : AlternatingMap ℤ (Additive A) (Additive B) (Fin 2)) (p : A × A) :
    halfFactorSet htriv h2 γ p =
      halfMulEquiv h2 (Additive.toMul (γ ![Additive.ofMul p.1, Additive.ofMul p.2])) := by rfl

@[simp, grind =] theorem halfFactorSet_apply (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b))
    (γ : AlternatingMap ℤ (Additive A) (Additive B) (Fin 2)) (a₁ a₂ : A) :
    halfFactorSet htriv h2 γ (a₁, a₂) =
      halfMulEquiv h2 (Additive.toMul (γ ![Additive.ofMul a₁, Additive.ofMul a₂])) := by rfl

@[simp] theorem halfFactorSet_zero (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b)) :
    halfFactorSet (A := A) (B := B) htriv h2 0 = 1 := by ext ⟨a₁, a₂⟩; simp

@[simp] theorem halfFactorSet_add (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b))
    (γ₁ γ₂ : AlternatingMap ℤ (Additive A) (Additive B) (Fin 2)) :
    halfFactorSet htriv h2 (γ₁ + γ₂) = halfFactorSet htriv h2 γ₁ * halfFactorSet htriv h2 γ₂ := by
  ext ⟨a₁, a₂⟩; simp [halfFactorSet_apply, toMul_add, map_mul]

/-- The **canonical splitting** $s_B \colon \mathrm{Alt}^2_{\mathbb{Z}}(A, B) \to H^2(A, B)$ of
`commutatorMap` when squaring on $B$ is bijective. -/
noncomputable def canonicalSplittingH2 (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b)) :
    AlternatingMap ℤ (Additive A) (Additive B) (Fin 2) →+ H2 (Rep.ofMulDistribMulAction A B) where
  toFun γ := (halfFactorSet htriv h2 γ).cohomologyClass
  map_zero' := by rw [halfFactorSet_zero, FactorSet.cohomologyClass_one]
  map_add' γ₁ γ₂ := by rw [halfFactorSet_add, FactorSet.cohomologyClass_mul]

/-- Defining expression for `groupCohomology.canonicalSplittingH2`. -/
theorem canonicalSplittingH2_def (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b))
    (γ : AlternatingMap ℤ (Additive A) (Additive B) (Fin 2)) :
    canonicalSplittingH2 htriv h2 γ = (halfFactorSet htriv h2 γ).cohomologyClass := by rfl

@[simp, grind =] theorem commutatorMap_canonicalSplittingH2 (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b))
    (γ : AlternatingMap ℤ (Additive A) (Additive B) (Fin 2)) :
    commutatorMap htriv (canonicalSplittingH2 htriv h2 γ) = γ := by
  ext v; rw [canonicalSplittingH2_def, commutatorMap_cohomologyClass, FactorSet.commutatorAlt_apply,
    halfFactorSet_apply, halfFactorSet_apply]
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  simp only [ofMul_toMul, alt2_map_swap γ (v 0) (v 1), toMul_neg, map_inv, div_inv_eq_mul,
    halfMulEquiv_mul_self, hv]

/-- When squaring on `B` is bijective, `commutatorMap` is surjective. -/
theorem commutatorMap_surjective (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b)) : Function.Surjective (commutatorMap htriv) :=
  fun γ ↦ ⟨canonicalSplittingH2 htriv h2 γ, commutatorMap_canonicalSplittingH2 htriv h2 γ⟩

/-- When squaring on `B` is bijective, `canonicalSplittingH2` is injective. -/
theorem canonicalSplittingH2_injective (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b)) :
    Function.Injective (canonicalSplittingH2 htriv h2) :=
  Function.LeftInverse.injective (commutatorMap_canonicalSplittingH2 htriv h2)

/-- Naturality of `canonicalSplittingH2` under pullback along `f : A' →* A`. -/
theorem canonicalSplittingH2_compLinearMap {A' : Type} [CommGroup A'] [MulDistribMulAction A' B]
    (htriv : ∀ (a : A) (b : B), a • b = b) (htriv' : ∀ (a' : A') (b : B), a' • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b))
    (f : A' →* A) (γ : AlternatingMap ℤ (Additive A) (Additive B) (Fin 2)) :
    canonicalSplittingH2 htriv' h2 (γ.compLinearMap f.toAdditive.toIntLinearMap) =
      groupCohomology.map f (Rep.resOfMulDistribMulActionHom f fun a' b ↦ by
        rw [htriv', htriv]) 2 (canonicalSplittingH2 htriv h2 γ) := by
  rw [canonicalSplittingH2_def, canonicalSplittingH2_def,
    ← FactorSet.cohomologyClass_comap _ f (fun a' b ↦ by rw [htriv', htriv])]
  congr 1; ext ⟨a₁, a₂⟩
  simp only [halfFactorSet_apply, AlternatingMap.compLinearMap_apply, FactorSet.comap_apply]
  have hfun : (fun i ↦ f.toAdditive.toIntLinearMap (![Additive.ofMul a₁, Additive.ofMul a₂] i)) =
      ![Additive.ofMul (f a₁), Additive.ofMul (f a₂)] := by ext i; fin_cases i <;> rfl
  rw [hfun]

/-- The projection `H²(A, B) →+ symmetricH2 A B` induced by `canonicalSplittingH2`, sending
`c ↦ c - s_B (ω_B c)`. -/
noncomputable def symmetricPartH2 (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b)) :
    H2 (Rep.ofMulDistribMulAction A B) →+ symmetricH2 A B where
  toFun c := ⟨c - canonicalSplittingH2 htriv h2 (commutatorMap htriv c), by
    rw [← ker_commutatorMap htriv, AddMonoidHom.mem_ker, map_sub,
      commutatorMap_canonicalSplittingH2, sub_self]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' c₁ c₂ := Subtype.ext (by simp only [map_add, AddSubgroup.coe_add]; abel)

@[simp, grind =] theorem coe_symmetricPartH2 (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b)) (c : H2 (Rep.ofMulDistribMulAction A B)) :
    (symmetricPartH2 htriv h2 c : H2 (Rep.ofMulDistribMulAction A B)) =
      c - canonicalSplittingH2 htriv h2 (commutatorMap htriv c) := by rfl

/-- A class `c ∈ H²(A, B)` lies in the range of `canonicalSplittingH2` if and only if its
symmetric projection `symmetricPartH2` vanishes. -/
theorem mem_range_canonicalSplittingH2_iff (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b)) (c : H2 (Rep.ofMulDistribMulAction A B)) :
    c ∈ Set.range (canonicalSplittingH2 htriv h2) ↔ symmetricPartH2 htriv h2 c = 0 :=
  ⟨fun ⟨_, hγ⟩ ↦ Subtype.ext (by simp [← hγ]),
    fun hc ↦ ⟨commutatorMap htriv c, (sub_eq_zero.mp (congrArg Subtype.val hc)).symm⟩⟩

/-- **Canonical direct-sum decomposition of $H^2(A, B)$**: when squaring on $B$ is bijective,
$H^2(A, B) \simeq_+ \mathrm{Ext}_{\mathrm{ab}}(A, B) \times \mathrm{Alt}^2_{\mathbb{Z}}(A, B)$. -/
noncomputable def h2EquivSymmetricProdAlt (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b)) :
    H2 (Rep.ofMulDistribMulAction A B) ≃+
      symmetricH2 A B × AlternatingMap ℤ (Additive A) (Additive B) (Fin 2) where
  toFun c := (symmetricPartH2 htriv h2 c, commutatorMap htriv c)
  invFun p := (p.1 : H2 (Rep.ofMulDistribMulAction A B)) + canonicalSplittingH2 htriv h2 p.2
  left_inv c := by simp
  right_inv p := by
    have hp1 : commutatorMap htriv p.1.1 = 0 :=
      AddMonoidHom.mem_ker.mp ((ker_commutatorMap htriv).symm ▸ p.1.2)
    ext <;> simp [hp1]
  map_add' c₁ c₂ := by ext <;> simp

@[simp, grind =] theorem h2EquivSymmetricProdAlt_apply (htriv : ∀ (a : A) (b : B), a • b = b)
    (h2 : Function.Bijective (fun b : B ↦ b * b)) (c : H2 (Rep.ofMulDistribMulAction A B)) :
    h2EquivSymmetricProdAlt htriv h2 c =
      (symmetricPartH2 htriv h2 c, commutatorMap htriv c) := by rfl

@[simp, grind =] theorem h2EquivSymmetricProdAlt_symm_apply
    (htriv : ∀ (a : A) (b : B), a • b = b) (h2 : Function.Bijective (fun b : B ↦ b * b))
    (p : symmetricH2 A B × AlternatingMap ℤ (Additive A) (Additive B) (Fin 2)) :
    (h2EquivSymmetricProdAlt htriv h2).symm p =
      (p.1 : H2 (Rep.ofMulDistribMulAction A B)) + canonicalSplittingH2 htriv h2 p.2 := by rfl

end CanonicalSplitting

end groupCohomology

/-! ### 3. Cup-Product Identification, $H_\gamma$ Realization, and $\mathbb{F}_p$-Spanning -/

namespace TauCeti.FactorSet

section CupFactorSet

variable {A R : Type*} [CommGroup A] [CommRing R] [MulDistribMulAction A (Multiplicative R)]

/-- The inhomogeneous cup-product factor set `(a₁, a₂) ↦ Multiplicative.ofAdd (α₁ a₁ * α₂ a₂)`
associated to two homomorphisms `α₁, α₂ : Additive A →+ R` under a trivial action. -/
def cupFactorSet (htriv : ∀ (a : A) (r : Multiplicative R), a • r = r)
    (α₁ α₂ : Additive A →+ R) : FactorSet A (Multiplicative R) where
  toFun p := Multiplicative.ofAdd (α₁ (Additive.ofMul p.1) * α₂ (Additive.ofMul p.2))
  isMulCocycle₂' a₁ a₂ a₃ := by
    simp only [htriv, ← ofAdd_add, ofMul_mul, map_add]; congr 1; ring
  map_one_one' := by simp

/-- Defining formula for `TauCeti.FactorSet.cupFactorSet`. -/
theorem cupFactorSet_def (htriv : ∀ (a : A) (r : Multiplicative R), a • r = r)
    (α₁ α₂ : Additive A →+ R) (p : A × A) :
    cupFactorSet htriv α₁ α₂ p =
      Multiplicative.ofAdd (α₁ (Additive.ofMul p.1) * α₂ (Additive.ofMul p.2)) := by rfl

@[simp, grind =] theorem cupFactorSet_apply (htriv : ∀ (a : A) (r : Multiplicative R), a • r = r)
    (α₁ α₂ : Additive A →+ R) (a₁ a₂ : A) :
    cupFactorSet htriv α₁ α₂ (a₁, a₂) =
      Multiplicative.ofAdd (α₁ (Additive.ofMul a₁) * α₂ (Additive.ofMul a₂)) := by rfl

end CupFactorSet

section SymmetricWitnesses

/-- **Nontrivial positive and negative witnesses for `TauCeti.FactorSet.IsSymmetric`** on
`Multiplicative (Fin 2 → ZMod 3)` with values in `Multiplicative (ZMod 3)`. -/
theorem exists_ne_one_isSymmetric_and_not_isSymmetric :
    let _ : MulDistribMulAction (Multiplicative (Fin 2 → ZMod 3)) (Multiplicative (ZMod 3)) :=
      TauCeti.trivialMulDistribMulAction _ _
    (∃ α : FactorSet (Multiplicative (Fin 2 → ZMod 3)) (Multiplicative (ZMod 3)),
      α ≠ 1 ∧ α.IsSymmetric) ∧
    (∃ β : FactorSet (Multiplicative (Fin 2 → ZMod 3)) (Multiplicative (ZMod 3)),
      ¬ β.IsSymmetric) := by
  let _ : MulDistribMulAction (Multiplicative (Fin 2 → ZMod 3)) (Multiplicative (ZMod 3)) :=
    TauCeti.trivialMulDistribMulAction _ _
  let π₀ : Additive (Multiplicative (Fin 2 → ZMod 3)) →+ ZMod 3 :=
    ⟨⟨fun x ↦ Multiplicative.toAdd (Additive.toMul x) 0, rfl⟩, fun _ _ ↦ rfl⟩
  let π₁ : Additive (Multiplicative (Fin 2 → ZMod 3)) →+ ZMod 3 :=
    ⟨⟨fun x ↦ Multiplicative.toAdd (Additive.toMul x) 1, rfl⟩, fun _ _ ↦ rfl⟩
  refine ⟨⟨cupFactorSet TauCeti.trivialMulDistribMulAction_smul π₀ π₀, fun h1 ↦ ?_,
      fun _ _ ↦ by simp only [cupFactorSet_apply, mul_comm]⟩,
    ⟨cupFactorSet TauCeti.trivialMulDistribMulAction_smul π₀ π₁, fun hsymm ↦ ?_⟩⟩
  · have hev := congrArg (fun f : FactorSet _ _ ↦
      Multiplicative.toAdd (f (Multiplicative.ofAdd ![1, 0], Multiplicative.ofAdd ![1, 0]))) h1
    simp [π₀] at hev
  · have hev := congrArg Multiplicative.toAdd
      (hsymm (Multiplicative.ofAdd ![1, 0]) (Multiplicative.ofAdd ![0, 1]))
    simp [π₀, π₁] at hev

end SymmetricWitnesses

end TauCeti.FactorSet

namespace groupCohomology

section WedgeAlt

variable {A R : Type} [CommGroup A] [CommRing R]

/-- The **wedge alternating pairing** $\alpha_1 \wedge \alpha_2$, sending
`![a₁, a₂] ↦ α₁ a₁ * α₂ a₂ - α₁ a₂ * α₂ a₁` viewed in `Additive (Multiplicative R)`. -/
def wedgeAlt (α₁ α₂ : Additive A →+ R) :
    AlternatingMap ℤ (Additive A) (Additive (Multiplicative R)) (Fin 2) :=
  mkAlt2
    (fun x y ↦ Additive.ofMul (Multiplicative.ofAdd (α₁ x * α₂ y - α₁ y * α₂ x)))
    (fun x₁ x₂ y ↦ by simp only [map_add, ← ofMul_mul, ← ofAdd_add]; congr 2; ring)
    (fun x y₁ y₂ ↦ by simp only [map_add, ← ofMul_mul, ← ofAdd_add]; congr 2; ring)
    (fun x ↦ by simp)

/-- Defining formula for `groupCohomology.wedgeAlt`. -/
theorem wedgeAlt_def (α₁ α₂ : Additive A →+ R) (v : Fin 2 → Additive A) :
    wedgeAlt α₁ α₂ v =
      Additive.ofMul (Multiplicative.ofAdd (α₁ (v 0) * α₂ (v 1) - α₁ (v 1) * α₂ (v 0))) := by rfl

@[simp, grind =] theorem wedgeAlt_apply (α₁ α₂ : Additive A →+ R) (v : Fin 2 → Additive A) :
    wedgeAlt α₁ α₂ v =
      Additive.ofMul (Multiplicative.ofAdd (α₁ (v 0) * α₂ (v 1) - α₁ (v 1) * α₂ (v 0))) := by rfl

end WedgeAlt

section CupProduct

variable {A R : Type} [CommGroup A] [CommRing R] [MulDistribMulAction A (Multiplicative R)]

/-- The **inhomogeneous cup-product class** $\alpha_1 \cup \alpha_2 \in H^2(A, R)$ represented by
`TauCeti.FactorSet.cupFactorSet htriv α₁ α₂`. -/
noncomputable def cupH2 (htriv : ∀ (a : A) (r : Multiplicative R), a • r = r)
    (α₁ α₂ : Additive A →+ R) : H2 (Rep.ofMulDistribMulAction A (Multiplicative R)) :=
  (FactorSet.cupFactorSet htriv α₁ α₂).cohomologyClass

/-- Defining expression for `groupCohomology.cupH2`. -/
theorem cupH2_def (htriv : ∀ (a : A) (r : Multiplicative R), a • r = r)
    (α₁ α₂ : Additive A →+ R) :
    cupH2 htriv α₁ α₂ = (FactorSet.cupFactorSet htriv α₁ α₂).cohomologyClass := by rfl

@[simp] theorem commutatorMap_cupH2 (htriv : ∀ (a : A) (r : Multiplicative R), a • r = r)
    (α₁ α₂ : Additive A →+ R) :
    commutatorMap htriv (cupH2 htriv α₁ α₂) = wedgeAlt α₁ α₂ := by
  ext v; simp only [cupH2_def, commutatorMap_cohomologyClass, FactorSet.commutatorAlt_apply,
    FactorSet.cupFactorSet_apply, wedgeAlt_apply, ofMul_toMul, ← ofAdd_sub]

/-- **Exact cup-product splitting identity**: when `2` is a unit in the commutative ring `R`,
$\alpha_1 \cup \alpha_2 = s_R(\alpha_1 \wedge \alpha_2) \in H^2(A, R)$. -/
theorem cupH2_eq_canonicalSplittingH2_wedgeAlt
    (htriv : ∀ (a : A) (r : Multiplicative R), a • r = r)
    (h2 : IsUnit (2 : R)) (α₁ α₂ : Additive A →+ R) :
    cupH2 htriv α₁ α₂ =
      canonicalSplittingH2 htriv (bijective_mul_self_of_isUnit_two (M := R) h2)
        (wedgeAlt α₁ α₂) := by
  obtain ⟨u, hu⟩ := h2
  have hu2 : (2 : R) * (↑u⁻¹ : R) = 1 := by rw [← hu, Units.mul_inv]
  have hhalf (r : R) :
      halfMulEquiv (bijective_mul_self_of_isUnit_two (M := R) ⟨u, hu⟩) (Multiplicative.ofAdd r) =
        Multiplicative.ofAdd ((↑u⁻¹ : R) * r) := by
    have hmul : Multiplicative.ofAdd ((↑u⁻¹ : R) * r) * Multiplicative.ofAdd ((↑u⁻¹ : R) * r) =
        Multiplicative.ofAdd r := by
      rw [← ofAdd_add]; congr 1
      calc (↑u⁻¹ : R) * r + (↑u⁻¹ : R) * r = ((2 : R) * (↑u⁻¹ : R)) * r := by ring
        _ = r := by rw [hu2, one_mul]
    rw [← hmul, halfMulEquiv_apply_mul_self]
  rw [cupH2_def, canonicalSplittingH2_def, FactorSet.cohomologyClass_eq_iff]
  refine ⟨fun a ↦ Multiplicative.ofAdd
      (-((↑u⁻¹ : R) * (α₁ (Additive.ofMul a) * α₂ (Additive.ofMul a)))), fun a₁ a₂ ↦ ?_⟩
  simp only [htriv, FactorSet.cupFactorSet_apply, halfFactorSet_apply, wedgeAlt_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    toMul_ofMul, hhalf, ofMul_mul, map_add, ← ofAdd_sub, ← ofAdd_add]
  congr 1
  linear_combination (α₁ (Additive.ofMul a₁) * α₂ (Additive.ofMul a₂)) * hu2

/-- Explicit central extension $H_{\alpha_1 \wedge \alpha_2}$ realized on
`(cupFactorSet htriv α₁ α₂).Extension`. -/
def cupExtension (htriv : ∀ (a : A) (r : Multiplicative R), a • r = r)
    (α₁ α₂ : Additive A →+ R) :
    GroupExtension (Multiplicative R) (FactorSet.cupFactorSet htriv α₁ α₂).Extension A :=
  (FactorSet.cupFactorSet htriv α₁ α₂).groupExtension

/-- Defining expression for `groupCohomology.cupExtension`. -/
theorem cupExtension_def (htriv : ∀ (a : A) (r : Multiplicative R), a • r = r)
    (α₁ α₂ : Additive A →+ R) :
    cupExtension htriv α₁ α₂ = (FactorSet.cupFactorSet htriv α₁ α₂).groupExtension := by rfl

/-- The explicit central extension `cupExtension htriv α₁ α₂` has commutator `wedgeAlt α₁ α₂`. -/
theorem commutatorElement_cupExtension (htriv : ∀ (a : A) (r : Multiplicative R), a • r = r)
    (α₁ α₂ : Additive A →+ R) (x y : (FactorSet.cupFactorSet htriv α₁ α₂).Extension) :
    ⁅x, y⁆ = (cupExtension htriv α₁ α₂).inl (Additive.toMul
      (wedgeAlt α₁ α₂ ![Additive.ofMul x.right, Additive.ofMul y.right])) := by
  rw [cupExtension_def, FactorSet.groupExtension_inl, FactorSet.commutatorElement_eq_inl _ htriv]
  simp [FactorSet.cupFactorSet_apply, wedgeAlt_apply, ← ofAdd_sub]

/-- The cohomology class of `cupExtension htriv α₁ α₂` equals `cupH2 htriv α₁ α₂`, and hence
`canonicalSplittingH2 (wedgeAlt α₁ α₂)` whenever `IsUnit (2 : R)`. -/
theorem cohomologyClass_cupExtension (htriv : ∀ (a : A) (r : Multiplicative R), a • r = r)
    (h2 : IsUnit (2 : R)) (α₁ α₂ : Additive A →+ R) :
    (TauCeti.GroupExtension.factorSet
        (FactorSet.cupFactorSet htriv α₁ α₂).canonicalSection
        (FactorSet.cupFactorSet htriv α₁ α₂).canonicalSection_one
        (TauCeti.GroupExtension.inducesAction_groupExtension
          (FactorSet.cupFactorSet htriv α₁ α₂))).cohomologyClass =
      canonicalSplittingH2 htriv (bijective_mul_self_of_isUnit_two (M := R) h2)
        (wedgeAlt α₁ α₂) := by
  rw [TauCeti.GroupExtension.factorSet_canonicalSection, ← cupH2_def,
    cupH2_eq_canonicalSplittingH2_wedgeAlt htriv h2]

end CupProduct

section PrimeSpanning

private theorem mem_closure_cupH2_of_module {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Type} [CommGroup A] [Finite A] [MulDistribMulAction A (Multiplicative (ZMod p))]
    (htriv : ∀ (a : A) (r : Multiplicative (ZMod p)), a • r = r)
    [Module (ZMod p) (Additive A)]
    (γ : AlternatingMap ℤ (Additive A) (Additive (Multiplicative (ZMod p))) (Fin 2)) :
    canonicalSplittingH2 htriv
        (bijective_mul_self_of_isUnit_two (M := ZMod p) (isUnit_two_zmod hp)) γ ∈
      AddSubgroup.closure
        {c | ∃ α₁ α₂ : Additive A →+ ZMod p, c = cupH2 htriv α₁ α₂} := by
  classical
  have h2u : IsUnit (2 : ZMod p) := isUnit_two_zmod hp
  have : Finite (Additive A) := Finite.of_equiv A Additive.ofMul
  let b := Module.finBasis (ZMod p) (Additive A)
  let d := Module.finrank (ZMod p) (Additive A)
  let halfTwo : ZMod p := (2 : ZMod p)⁻¹
  have h2inv : (2 : ZMod p) * halfTwo = 1 := mul_inv_cancel₀ h2u.ne_zero
  have hsmul0 (r : ZMod p) (x y : Additive A) :
      γ ![r • x, y] = Additive.ofMul (Multiplicative.ofAdd
        (r * Multiplicative.toAdd (Additive.toMul (γ ![x, y])))) := by
    have hrz : r • x = (r.val : ℤ) • x := by
      rw [← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hrz, alt2_map_smul_left]
    apply Additive.toMul.injective; apply Multiplicative.toAdd.injective; simp [zsmul_eq_mul]
  have hsmul1 (r : ZMod p) (x y : Additive A) :
      γ ![x, r • y] = Additive.ofMul (Multiplicative.ofAdd
        (r * Multiplicative.toAdd (Additive.toMul (γ ![x, y])))) := by
    have hrz : r • y = (r.val : ℤ) • y := by
      rw [← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hrz, alt2_map_smul_right]
    apply Additive.toMul.injective; apply Multiplicative.toAdd.injective; simp [zsmul_eq_mul]
  let g (i j : Fin d) : ZMod p := Multiplicative.toAdd (Additive.toMul (γ ![b i, b j]))
  have hγ_eq : γ = ∑ i : Fin d, ∑ j : Fin d,
      wedgeAlt
        ((halfTwo • (g i j • (b.coord i : Additive A →ₗ[ZMod p] ZMod p))).toAddMonoidHom)
        (b.coord j : Additive A →ₗ[ZMod p] ZMod p).toAddMonoidHom := by
    ext v
    have hv0 : v 0 = ∑ i : Fin d, b.repr (v 0) i • b i := (b.sum_repr (v 0)).symm
    have hv1 : v 1 = ∑ j : Fin d, b.repr (v 1) j • b j := (b.sum_repr (v 1)).symm
    have hγ_bilin : γ v = ∑ i : Fin d, ∑ j : Fin d,
        Additive.ofMul (Multiplicative.ofAdd (b.repr (v 0) i * b.repr (v 1) j * g i j)) := by
      have hv_eq : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
      have hsum_left (f : Fin d → Additive A) (y : Additive A) :
          γ ![∑ i : Fin d, f i, y] = ∑ i : Fin d, γ ![f i, y] :=
        map_sum (AddMonoidHom.mk' (fun x ↦ γ ![x, y]) fun x₁ x₂ ↦ alt2_map_add_left γ x₁ x₂ y) _ _
      have hsum_right (x : Additive A) (f : Fin d → Additive A) :
          γ ![x, ∑ j : Fin d, f j] = ∑ j ∈ Finset.univ, γ ![x, f j] :=
        map_sum (AddMonoidHom.mk' (fun y ↦ γ ![x, y]) fun y₁ y₂ ↦ alt2_map_add_right γ x y₁ y₂) _ _
      conv_lhs => rw [hv_eq, hv0, hsum_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [hv1, hsum_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsmul0, hsmul1]; simp only [g, toMul_ofMul, toAdd_ofAdd]; congr 2; ring
    rw [hγ_bilin]
    simp only [sum_apply, wedgeAlt_apply, LinearMap.toAddMonoidHom_coe,
      LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    have hswap (i j : Fin d) : g j i = -g i j := by
      dsimp only [g]; rw [alt2_map_swap, toMul_neg, toAdd_inv]
    have hsum_cast (f : Fin d → Fin d → ZMod p) :
        ∑ i : Fin d, ∑ j : Fin d, Additive.ofMul (Multiplicative.ofAdd (f i j)) =
          Additive.ofMul (Multiplicative.ofAdd (∑ i : Fin d, ∑ j : Fin d, f i j)) := by
      apply Additive.toMul.injective; apply Multiplicative.toAdd.injective; simp
    rw [hsum_cast, hsum_cast]
    apply congrArg (fun z : ZMod p ↦ Additive.ofMul (Multiplicative.ofAdd z))
    have hsymm_sum :
        ∑ i : Fin d, ∑ j : Fin d, (halfTwo * (g i j * b.repr (v 1) i) * b.repr (v 0) j) =
          -(∑ i : Fin d, ∑ j : Fin d, (halfTwo * (g i j * b.repr (v 0) i) * b.repr (v 1) j)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _; rw [hswap i j]; ring
    calc ∑ i : Fin d, ∑ j : Fin d, b.repr (v 0) i * b.repr (v 1) j * g i j
        = ∑ i : Fin d, ∑ j : Fin d, ((halfTwo * (g i j * b.repr (v 0) i) * b.repr (v 1) j) +
            (halfTwo * (g i j * b.repr (v 0) i) * b.repr (v 1) j)) := by
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
          linear_combination (b.repr (v 0) i * b.repr (v 1) j * g i j) * h2inv.symm
      _ = (∑ i : Fin d, ∑ j : Fin d, halfTwo * (g i j * b.repr (v 0) i) * b.repr (v 1) j) -
            (∑ i : Fin d, ∑ j : Fin d, halfTwo * (g i j * b.repr (v 1) i) * b.repr (v 0) j) := by
          simp only [Finset.sum_add_distrib, hsymm_sum, sub_neg_eq_add]
      _ = ∑ i : Fin d, ∑ j : Fin d, (halfTwo * (g i j * b.repr (v 0) i) * b.repr (v 1) j -
            halfTwo * (g i j * b.repr (v 1) i) * b.repr (v 0) j) := by
          simp only [Finset.sum_sub_distrib]
  rw [hγ_eq, map_sum]; refine sum_mem fun i _ ↦ ?_
  rw [map_sum]; refine sum_mem fun j _ ↦ ?_
  rw [← cupH2_eq_canonicalSplittingH2_wedgeAlt htriv h2u]
  exact AddSubgroup.subset_closure ⟨_, _, rfl⟩

/-- Every alternating map on a finite abelian group `A` of odd prime exponent `p` with values in
`ZMod p` maps under `canonicalSplittingH2` into the subgroup generated by cup products `cupH2`,
and conversely. -/
theorem range_canonicalSplittingH2_eq_closure_cupH2 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {A : Type} [CommGroup A] [Finite A] [MulDistribMulAction A (Multiplicative (ZMod p))]
    (htriv : ∀ (a : A) (r : Multiplicative (ZMod p)), a • r = r) (hexp : ∀ a : A, a ^ p = 1) :
    (canonicalSplittingH2 htriv
      (bijective_mul_self_of_isUnit_two (M := ZMod p) (isUnit_two_zmod hp))).range =
      AddSubgroup.closure {c | ∃ α₁ α₂ : Additive A →+ ZMod p, c = cupH2 htriv α₁ α₂} := by
  let instMod : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule fun x ↦ by
    apply Additive.toMul.injective; simpa [toMul_nsmul] using hexp (Additive.toMul x)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨γ, rfl⟩; exact @mem_closure_cupH2_of_module p _ hp A _ _ _ htriv instMod γ
  · rw [AddSubgroup.closure_le]; rintro _ ⟨α₁, α₂, rfl⟩
    rw [cupH2_eq_canonicalSplittingH2_wedgeAlt htriv (isUnit_two_zmod hp)]
    exact ⟨wedgeAlt α₁ α₂, rfl⟩

/-- **Explicit witness over $\mathbb{Z}/3\mathbb{Z}$**: on $A = (\mathbb{Z}/3\mathbb{Z})^2$ with
$R = \mathbb{Z}/3\mathbb{Z}$, $\pi_0 \cup \pi_1 = s_R(\pi_0 \wedge \pi_1)$ while
$2 \cdot s_R(\pi_0 \wedge \pi_1) \neq \pi_0 \cup \pi_1$. -/
theorem exists_cupH2_eq_canonicalSplittingH2_and_ne_two_nsmul :
    let _ : MulDistribMulAction (Multiplicative (Fin 2 → ZMod 3)) (Multiplicative (ZMod 3)) :=
      TauCeti.trivialMulDistribMulAction _ _
    ∃ (α₁ α₂ : Additive (Multiplicative (Fin 2 → ZMod 3)) →+ ZMod 3),
      cupH2 TauCeti.trivialMulDistribMulAction_smul α₁ α₂ =
        canonicalSplittingH2 TauCeti.trivialMulDistribMulAction_smul
          (bijective_mul_self_of_isUnit_two (M := ZMod 3) (by decide : IsUnit (2 : ZMod 3)))
          (wedgeAlt α₁ α₂) ∧
      2 • canonicalSplittingH2 TauCeti.trivialMulDistribMulAction_smul
          (bijective_mul_self_of_isUnit_two (M := ZMod 3) (by decide : IsUnit (2 : ZMod 3)))
          (wedgeAlt α₁ α₂) ≠
        cupH2 TauCeti.trivialMulDistribMulAction_smul α₁ α₂ := by
  let _ : MulDistribMulAction (Multiplicative (Fin 2 → ZMod 3)) (Multiplicative (ZMod 3)) :=
    TauCeti.trivialMulDistribMulAction _ _
  let π₀ : Additive (Multiplicative (Fin 2 → ZMod 3)) →+ ZMod 3 :=
    ⟨⟨fun x ↦ Multiplicative.toAdd (Additive.toMul x) 0, rfl⟩, fun _ _ ↦ rfl⟩
  let π₁ : Additive (Multiplicative (Fin 2 → ZMod 3)) →+ ZMod 3 :=
    ⟨⟨fun x ↦ Multiplicative.toAdd (Additive.toMul x) 1, rfl⟩, fun _ _ ↦ rfl⟩
  have h2u : IsUnit (2 : ZMod 3) := by decide
  refine ⟨π₀, π₁, cupH2_eq_canonicalSplittingH2_wedgeAlt
    TauCeti.trivialMulDistribMulAction_smul h2u π₀ π₁, fun h2eq ↦ ?_⟩
  have hω := congrArg (commutatorMap (A := Multiplicative (Fin 2 → ZMod 3))
    (B := Multiplicative (ZMod 3)) TauCeti.trivialMulDistribMulAction_smul) h2eq
  rw [map_nsmul, commutatorMap_canonicalSplittingH2, commutatorMap_cupH2] at hω
  have h21 : (2 : ZMod 3) = 1 := by
    simpa [π₀, π₁] using congrArg (fun x : Additive (Multiplicative (ZMod 3)) ↦
      Multiplicative.toAdd (Additive.toMul x))
      (DFunLike.congr_fun hω ![Additive.ofMul (Multiplicative.ofAdd ![1, 0]),
        Additive.ofMul (Multiplicative.ofAdd ![0, 1])])
  exact (by decide : (2 : ZMod 3) ≠ 1) h21

end PrimeSpanning

end groupCohomology

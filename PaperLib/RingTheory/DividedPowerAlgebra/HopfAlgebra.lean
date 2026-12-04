module

public import PaperLib.Algebra.Coalgebra.MatrixDividedPower
public import PaperLib.Algebra.KoszulTateResolutions.DividedPowerShift
public import PaperLib.LinearAlgebra.SymmetricAlgebra.DividedPower
public import PaperLib.RingTheory.DividedPowerAlgebra.Prod
public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import TauCeti.RingTheory.DividedPowerAlgebra.BaseChange

import Mathlib.RingTheory.Bialgebra.GroupLike

/-!
# Bialgebra and Hopf Algebra Structures on Divided Power Algebras

Combining the module diagonal `m ↦ (m, m)` with the exponential isomorphism
`DividedPowerAlgebra.prodEquiv` endows `DividedPowerAlgebra R M` with a commutative, cocommutative
`R`-bialgebra structure over any commutative semiring `R`, and with an involutive `R`-Hopf algebra
structure over any commutative ring `R`:

1. **Cocommutative bialgebra structure**: `DividedPowerAlgebra.comulAlgHom R M` sends `dp R n m` to
   `∑ p ∈ Finset.antidiagonal n, dp R p.1 m ⊗ₜ[R] dp R p.2 m`, `augmentation R M` furnishes the
   counit, `instBialgebra` and `instIsCocomm` make `DividedPowerAlgebra R M` a cocommutative
   `R`-bialgebra, `1` is group-like, every degree-one generator `embed R M m` is primitive
   (`isPrimitiveElem_embed`), and `convMul_apply_dp` expands convolution products of `R`-algebra
   homomorphisms.
2. **Hopf algebra structure**: over `[CommRing R] [AddCommGroup M] [Module R M]`,
   `DividedPowerAlgebra.antipodeAlgHom R M := map R (-LinearMap.id)` satisfies
   `antipodeAlgHom R M (dp R n m) = dp R n (-m) = (-1 : R) ^ n • dp R n m`, makes
   `DividedPowerAlgebra R M` an `R`-Hopf algebra (`instHopfAlgebra`), and upgrades to an involutive
   `R`-bialgebra equivalence `antipodeBialgEquiv`.
3. **Bialgebra functoriality, binary products, and scalar extension**: `mapBialgHom`,
   `mapBialgEquiv`, `prodBialgEquiv`, and `baseChangeBialgEquiv` upgrade functorial maps, binary
   products, and Roby's base-change isomorphism `S ⊗[R] Γ_R(M) ≃ₐ[S] Γ_S(S ⊗[R] M)` to bialgebra
   morphisms and equivalences without flatness or freeness hypotheses.
4. **Symmetric bialgebra comparison and coordinate divided-power coalgebra**:
   `SymmetricAlgebra.toDividedPowerBialgHom` upgrades the comparison `Sym_R(M) → Γ_R(M)` to a
   bialgebra homomorphism (`SymmetricAlgebra.equivDividedPowerBialgEquiv` over `ℚ`-algebras),
   `DividedPowerAlgebra.rankOneCoalgEquiv` identifies `DividedPowerAlgebra R R ≃ₗc[R]
   Coalgebra.DividedPower R`, and `DividedPowerAlgebra.rankOneConvDualAlgEquiv` identifies
   `TauCeti.ConvolutionDual R (DividedPowerAlgebra R R) ≃ₐ[R] PowerSeries R`. Over `ℤ`,
   `dp ℤ 1 (1 : ℤ)` is primitive and nonzero while `dp ℤ 2 (1 : ℤ)` is not primitive.

## Main declarations

* `DividedPowerAlgebra.comulAlgHom`, `DividedPowerAlgebra.instBialgebra`,
  `DividedPowerAlgebra.instIsCocomm`, `DividedPowerAlgebra.isPrimitiveElem_embed`,
  `DividedPowerAlgebra.isGroupLikeElem_one`, `DividedPowerAlgebra.convMul_apply_dp`.
* `DividedPowerAlgebra.antipodeAlgHom`, `DividedPowerAlgebra.instHopfAlgebra`,
  `DividedPowerAlgebra.antipode_dp`, `DividedPowerAlgebra.antipode_antipode`,
  `DividedPowerAlgebra.antipodeBialgEquiv`.
* `DividedPowerAlgebra.mapBialgHom`, `DividedPowerAlgebra.mapBialgEquiv`,
  `DividedPowerAlgebra.prodBialgEquiv`, `DividedPowerAlgebra.baseChangeBialgEquiv`.
* `SymmetricAlgebra.toDividedPowerBialgHom`, `SymmetricAlgebra.equivDividedPowerBialgEquiv`,
  `DividedPowerAlgebra.rankOneCoalgEquiv`, `DividedPowerAlgebra.rankOneConvDualAlgEquiv`,
  `DividedPowerAlgebra.not_isPrimitiveElem_dp_two_one_int`.
-/

public section

noncomputable section

open Finset TensorProduct

namespace DividedPowerAlgebra

private theorem algHom_ext' {R M A : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Semiring A] [Algebra R A] {f g : DividedPowerAlgebra R M →ₐ[R] A}
    (h : ∀ n m, f (dp R n m) = g (dp R n m)) : f = g := by
  apply AlgHom.ext
  intro z
  induction z using DividedPowerAlgebra.induction_on with
  | C r => rw [AlgHom.commutes, AlgHom.commutes]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | dp x n m hx => rw [map_mul, map_mul, hx, h n m]

/-! ### 1. Cocommutative bialgebra structure -/

section Bialgebra

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The comultiplication `R`-algebra homomorphism
`Δ : DividedPowerAlgebra R M →ₐ[R] DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R M`, defined as
the composite `(prodEquiv R M M).toAlgHom ∘ map R (inl R M M + inr R M M)`. -/
def comulAlgHom :
    DividedPowerAlgebra R M →ₐ[R] DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R M :=
  (prodEquiv R M M).toAlgHom.comp (map R (LinearMap.inl R M M + LinearMap.inr R M M))

/-- Defining equation for `DividedPowerAlgebra.comulAlgHom`. -/
theorem comulAlgHom_def :
    comulAlgHom R M =
      (prodEquiv R M M).toAlgHom.comp (map R (LinearMap.inl R M M + LinearMap.inr R M M)) := by
  rfl

variable {R M}

/-- Cauchy antidiagonal formula for `DividedPowerAlgebra.comulAlgHom` on divided-power generators
`dp R n m`. -/
@[simp, grind =]
theorem comulAlgHom_dp (n : ℕ) (m : M) :
    comulAlgHom R M (dp R n m) =
      ∑ p ∈ antidiagonal n, dp R p.1 m ⊗ₜ[R] dp R p.2 m := by
  rw [comulAlgHom_def, AlgHom.comp_apply, map_apply_dp, LinearMap.add_apply, LinearMap.inl_apply,
    LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add, AlgEquiv.toAlgHom_apply, prodEquiv_dp]

variable (R M) in
/-- Commutative `R`-bialgebra structure on `DividedPowerAlgebra R M` over any commutative semiring
`R`, with comultiplication `DividedPowerAlgebra.comulAlgHom R M` and counit `augmentation R M`. -/
instance instBialgebra : Bialgebra R (DividedPowerAlgebra R M) :=
  Bialgebra.ofAlgHom
    (comulAlgHom R M)
    (augmentation R M)
    (by
      refine algHom_ext' fun n m ↦ ?_
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, comulAlgHom_dp, map_sum,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, sum_tmul, tmul_sum,
        Algebra.TensorProduct.assoc_tmul]
      rw [sum_sigma', sum_sigma']
      refine sum_bij (fun x _ ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_
      · rintro ⟨⟨ab, c⟩, ⟨a, b⟩⟩ hx
        rcases mem_sigma.mp hx with ⟨h1, h2⟩
        have habc : ab + c = n := mem_antidiagonal.mp h1
        have hab : a + b = ab := mem_antidiagonal.mp h2
        exact mem_sigma.mpr ⟨mem_antidiagonal.mpr (by dsimp only; omega), mem_antidiagonal.mpr rfl⟩
      · rintro ⟨⟨ab₁, c₁⟩, ⟨a₁, b₁⟩⟩ hx₁ ⟨⟨ab₂, c₂⟩, ⟨a₂, b₂⟩⟩ hx₂ heq
        rcases mem_sigma.mp hx₁ with ⟨_, h2₁⟩
        rcases mem_sigma.mp hx₂ with ⟨_, h2₂⟩
        have hab₁ : a₁ + b₁ = ab₁ := mem_antidiagonal.mp h2₁
        have hab₂ : a₂ + b₂ = ab₂ := mem_antidiagonal.mp h2₂
        simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at heq
        obtain ⟨⟨rfl, hc⟩, rfl, hb⟩ := heq
        obtain rfl : c₁ = c₂ := by omega
        obtain rfl : ab₁ = ab₂ := by omega
        rfl
      · rintro ⟨⟨a, bc⟩, ⟨b, c⟩⟩ hy
        rcases mem_sigma.mp hy with ⟨h1, h2⟩
        have habc : a + bc = n := mem_antidiagonal.mp h1
        have hbc : b + c = bc := mem_antidiagonal.mp h2
        refine ⟨⟨(a + b, c), (a, b)⟩, ?_, ?_⟩
        · exact mem_sigma.mpr
            ⟨mem_antidiagonal.mpr (by dsimp only; omega), mem_antidiagonal.mpr rfl⟩
        · exact Sigma.ext (Prod.ext rfl hbc) (heq_of_eq rfl)
      · rintro ⟨⟨ab, c⟩, ⟨a, b⟩⟩ _
        rfl)
    (by
      refine algHom_ext' fun n m ↦ ?_
      simp only [AlgHom.comp_apply, comulAlgHom_dp, map_sum, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]
      rw [sum_eq_single (0, n)]
      · simp
      · intro p hp hne
        have hp1 : p.1 ≠ 0 := fun h0 ↦
          hne (Prod.ext h0 (by have := mem_antidiagonal.mp hp; omega))
        rw [augmentation_dp_of_ne_zero hp1, zero_tmul]
      · exact fun hmem ↦ absurd (mem_antidiagonal.mpr (zero_add n)) hmem)
    (by
      refine algHom_ext' fun n m ↦ ?_
      simp only [AlgHom.comp_apply, comulAlgHom_dp, map_sum, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]
      rw [sum_eq_single (n, 0)]
      · simp
      · intro p hp hne
        have hp2 : p.2 ≠ 0 := fun h0 ↦
          hne (Prod.ext (by have := mem_antidiagonal.mp hp; omega) h0)
        rw [augmentation_dp_of_ne_zero hp2, tmul_zero]
      · exact fun hmem ↦ absurd (mem_antidiagonal.mpr (add_zero n)) hmem)

variable (R M) in
/-- `Bialgebra.comulAlgHom R (DividedPowerAlgebra R M)` coincides with
`DividedPowerAlgebra.comulAlgHom R M`. -/
theorem comulAlgHom_eq :
    Bialgebra.comulAlgHom R (DividedPowerAlgebra R M) = comulAlgHom R M := by
  rfl

variable (R M) in
/-- `Bialgebra.counitAlgHom R (DividedPowerAlgebra R M)` coincides with `augmentation R M`. -/
theorem counitAlgHom_eq_augmentation :
    Bialgebra.counitAlgHom R (DividedPowerAlgebra R M) = augmentation R M := by
  rfl

/-- `Coalgebra.counit` on `DividedPowerAlgebra R M` evaluates as `augmentation R M`. -/
theorem counit_eq_augmentation (z : DividedPowerAlgebra R M) :
    Coalgebra.counit (R := R) z = augmentation R M z := by
  rfl

/-- Cauchy antidiagonal formula for `Coalgebra.comul` on `dp R n m`. -/
@[simp, grind =]
theorem comul_dp (n : ℕ) (m : M) :
    Coalgebra.comul (R := R) (dp R n m) =
      ∑ p ∈ antidiagonal n, dp R p.1 m ⊗ₜ[R] dp R p.2 m :=
  comulAlgHom_dp n m

/-- Kronecker-delta formula for `Coalgebra.counit` on `dp R n m`. -/
@[simp, grind =]
theorem counit_dp (n : ℕ) (m : M) :
    Coalgebra.counit (R := R) (dp R n m) = if n = 0 then 1 else 0 :=
  augmentation_dp n m

variable (R M) in
/-- `DividedPowerAlgebra R M` is a cocommutative `R`-coalgebra. -/
instance instIsCocomm : Coalgebra.IsCocomm R (DividedPowerAlgebra R M) where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm R (DividedPowerAlgebra R M)
          (DividedPowerAlgebra R M)).toAlgHom.comp
        (Bialgebra.comulAlgHom R (DividedPowerAlgebra R M)) =
      Bialgebra.comulAlgHom R (DividedPowerAlgebra R M) := by
      refine algHom_ext' fun n m ↦ ?_
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Bialgebra.comulAlgHom_apply,
        comul_dp, map_sum, Algebra.TensorProduct.comm_tmul]
      exact Nat.sum_antidiagonal_swap (n := n) (f := fun p ↦ dp R p.1 m ⊗ₜ[R] dp R p.2 m)
    exact congr(($h).toLinearMap)

/-- Comultiplication of a degree-one generator `embed R M m`. -/
@[simp, grind =]
theorem comul_embed (m : M) :
    Coalgebra.comul (R := R) (embed R M m) = embed R M m ⊗ₜ[R] 1 + 1 ⊗ₜ[R] embed R M m := by
  rw [embed_def, comul_dp]
  simp [Nat.antidiagonal_succ, dp_zero, add_comm]

/-- Counit of a degree-one generator `embed R M m`. -/
@[simp, grind =]
theorem counit_embed (m : M) : Coalgebra.counit (R := R) (embed R M m) = 0 := by
  rw [embed_def, counit_dp]
  simp

/-- Every degree-one element `embed R M m` is primitive in `DividedPowerAlgebra R M`. -/
theorem isPrimitiveElem_embed (m : M) : Bialgebra.IsPrimitiveElem R (embed R M m) where
  counit_eq_zero := counit_embed m
  comul_eq_tmul_add_tmul := by rw [comul_embed, add_comm]

/-- Every degree-one divided power `dp R 1 m` is primitive in `DividedPowerAlgebra R M`. -/
theorem isPrimitiveElem_dp_one (m : M) : Bialgebra.IsPrimitiveElem R (dp R 1 m) :=
  isPrimitiveElem_embed m

/-- The unit `1 : DividedPowerAlgebra R M` is group-like. -/
theorem isGroupLikeElem_one : IsGroupLikeElem R (1 : DividedPowerAlgebra R M) :=
  IsGroupLikeElem.one

/-- Convolution multiplication of two `R`-algebra homomorphisms
`F G : WithConv (DividedPowerAlgebra R M →ₐ[R] A)` evaluates on `dp R n m` as the Cauchy sum
`∑ p ∈ Finset.antidiagonal n, F.ofConv (dp R p.1 m) * G.ofConv (dp R p.2 m)`. -/
@[simp, grind =]
theorem convMul_apply_dp {A : Type*} [CommSemiring A] [Algebra R A]
    (F G : WithConv (DividedPowerAlgebra R M →ₐ[R] A)) (n : ℕ) (m : M) :
    (F * G) (dp R n m) =
      ∑ p ∈ antidiagonal n, F.ofConv (dp R p.1 m) * G.ofConv (dp R p.2 m) := by
  rw [AlgHom.convMul_apply, comul_dp, map_sum]
  exact sum_congr rfl fun p _ ↦ Algebra.TensorProduct.lift_tmul _ _ _ _ _

end Bialgebra

/-! ### 2. Hopf algebra structure and involutive antipode -/

section HopfAlgebra

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The antipode `R`-algebra homomorphism `S = Γ(-id_M)` on `DividedPowerAlgebra R M`. -/
def antipodeAlgHom : DividedPowerAlgebra R M →ₐ[R] DividedPowerAlgebra R M :=
  map R (-LinearMap.id : M →ₗ[R] M)

/-- Defining equation for `DividedPowerAlgebra.antipodeAlgHom`. -/
theorem antipodeAlgHom_def :
    antipodeAlgHom R M = map R (-LinearMap.id : M →ₗ[R] M) := by
  rfl

variable {R M}

/-- Generator negation formula `antipodeAlgHom R M (dp R n m) = dp R n (-m)`. -/
@[simp, grind =]
theorem antipodeAlgHom_dp (n : ℕ) (m : M) :
    antipodeAlgHom R M (dp R n m) = dp R n (-m) := by
  rw [antipodeAlgHom_def, map_apply_dp, LinearMap.neg_apply, LinearMap.id_apply]

/-- Alternating sign formula `antipodeAlgHom R M (dp R n m) = (-1 : R) ^ n • dp R n m`. -/
theorem antipodeAlgHom_dp_eq_neg_one_pow (n : ℕ) (m : M) :
    antipodeAlgHom R M (dp R n m) = (-1 : R) ^ n • dp R n m := by
  rw [antipodeAlgHom_dp, ← neg_one_smul R m, dp_smul]

variable (R M) in
/-- Commutative, cocommutative `R`-Hopf algebra structure on `DividedPowerAlgebra R M` over any
commutative ring `R`, with antipode `DividedPowerAlgebra.antipodeAlgHom R M`. -/
instance instHopfAlgebra : HopfAlgebra R (DividedPowerAlgebra R M) :=
  HopfAlgebra.ofAlgHom
    (antipodeAlgHom R M)
    (by
      refine algHom_ext' fun n m ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, comulAlgHom_eq, counitAlgHom_eq_augmentation,
        comulAlgHom_dp, map_sum, Algebra.ofId_apply]
      have hsum : (∑ p ∈ antidiagonal n,
          (Algebra.TensorProduct.lift (antipodeAlgHom R M) (.id R (DividedPowerAlgebra R M))
            fun _ ↦ Commute.all _) (dp R p.1 m ⊗ₜ[R] dp R p.2 m)) =
          ∑ p ∈ antidiagonal n, dp R p.1 (-m) * dp R p.2 m :=
        sum_congr rfl fun p _ ↦ by
          change antipodeAlgHom R M (dp R p.1 m) * dp R p.2 m = _
          rw [antipodeAlgHom_dp]
      rw [hsum, ← dp_add, neg_add_cancel, dp_null, augmentation_dp]
      split_ifs <;> simp)
    (by
      refine algHom_ext' fun n m ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, comulAlgHom_eq, counitAlgHom_eq_augmentation,
        comulAlgHom_dp, map_sum, Algebra.ofId_apply]
      have hsum : (∑ p ∈ antidiagonal n,
          (Algebra.TensorProduct.lift (.id R (DividedPowerAlgebra R M)) (antipodeAlgHom R M)
            fun _ _ ↦ Commute.all _ _) (dp R p.1 m ⊗ₜ[R] dp R p.2 m)) =
          ∑ p ∈ antidiagonal n, dp R p.1 m * dp R p.2 (-m) :=
        sum_congr rfl fun p _ ↦ by
          rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, antipodeAlgHom_dp]
      rw [hsum, ← dp_add, add_neg_cancel, dp_null, augmentation_dp]
      split_ifs <;> simp)

/-- `HopfAlgebra.antipode R` on `DividedPowerAlgebra R M` evaluates as `antipodeAlgHom R M`. -/
theorem antipode_eq_antipodeAlgHom (z : DividedPowerAlgebra R M) :
    HopfAlgebra.antipode R z = antipodeAlgHom R M z := by
  rfl

/-- Alternating sign formula for `HopfAlgebra.antipode` on `dp R n m`. -/
@[simp, grind =]
theorem antipode_dp (n : ℕ) (m : M) :
    HopfAlgebra.antipode R (dp R n m) = (-1 : R) ^ n • dp R n m :=
  (antipode_eq_antipodeAlgHom (dp R n m)).trans (antipodeAlgHom_dp_eq_neg_one_pow n m)

/-- Generator negation form `HopfAlgebra.antipode R (dp R n m) = dp R n (-m)`. -/
theorem antipode_dp_eq_neg (n : ℕ) (m : M) :
    HopfAlgebra.antipode R (dp R n m) = dp R n (-m) :=
  (antipode_eq_antipodeAlgHom (dp R n m)).trans (antipodeAlgHom_dp n m)

/-- The antipode negates degree-one generators `embed R M m`. -/
@[simp, grind =]
theorem antipode_embed (m : M) :
    HopfAlgebra.antipode R (embed R M m) = -embed R M m := by
  rw [antipode_eq_antipodeAlgHom, antipodeAlgHom_def, map_embed_apply, LinearMap.neg_apply,
    LinearMap.id_apply, map_neg]

/-- The antipode on `DividedPowerAlgebra R M` is an involution (`S (S z) = z`). -/
@[grind =]
theorem antipode_antipode (z : DividedPowerAlgebra R M) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R z) = z := by
  rw [antipode_eq_antipodeAlgHom, antipode_eq_antipodeAlgHom]
  have h : (antipodeAlgHom R M).comp (antipodeAlgHom R M) = AlgHom.id R _ := by
    rw [antipodeAlgHom_def, ← map_comp]
    have hneg : (-LinearMap.id : M →ₗ[R] M).comp (-LinearMap.id) = LinearMap.id := by
      ext x; simp
    rw [hneg, map_id]
  exact AlgHom.congr_fun h z

variable (R M) in
/-- The antipode on `DividedPowerAlgebra R M` as an `R`-bialgebra endomorphism. -/
def antipodeBialgHom : DividedPowerAlgebra R M →ₐc[R] DividedPowerAlgebra R M :=
  BialgHom.ofAlgHom
    (antipodeAlgHom R M)
    (by
      refine algHom_ext' fun n m ↦ ?_
      rw [AlgHom.comp_apply, counitAlgHom_eq_augmentation, antipodeAlgHom_dp, augmentation_dp,
        augmentation_dp])
    (by
      refine algHom_ext' fun n m ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, comulAlgHom_eq, comulAlgHom_dp, map_sum,
        antipodeAlgHom_dp, comulAlgHom_dp]
      exact sum_congr rfl fun p _ ↦ by
        rw [Algebra.TensorProduct.map_tmul, antipodeAlgHom_dp, antipodeAlgHom_dp])

private theorem antipodeBialgHom_apply (z : DividedPowerAlgebra R M) :
    antipodeBialgHom R M z = HopfAlgebra.antipode R z := by
  rw [antipodeBialgHom, BialgHom.ofAlgHom_apply]
  exact (antipode_eq_antipodeAlgHom z).symm

variable (R M) in
/-- The antipode on `DividedPowerAlgebra R M` as an involutive `R`-bialgebra equivalence. -/
def antipodeBialgEquiv : DividedPowerAlgebra R M ≃ₐc[R] DividedPowerAlgebra R M :=
  BialgEquiv.ofBialgHom
    (antipodeBialgHom R M)
    (antipodeBialgHom R M)
    (BialgHom.ext fun z ↦ by
      rw [BialgHom.comp_apply, BialgHom.id_apply, antipodeBialgHom_apply, antipodeBialgHom_apply,
        antipode_antipode])
    (BialgHom.ext fun z ↦ by
      rw [BialgHom.comp_apply, BialgHom.id_apply, antipodeBialgHom_apply, antipodeBialgHom_apply,
        antipode_antipode])

variable (R M) in
/-- Defining equation for `(DividedPowerAlgebra.antipodeBialgEquiv R M : _ →ₐc[R] _)`. -/
theorem antipodeBialgEquiv_def :
    (antipodeBialgEquiv R M : DividedPowerAlgebra R M →ₐc[R] DividedPowerAlgebra R M) =
      antipodeBialgHom R M := by
  ext z; simp [antipodeBialgEquiv]

/-- Pointwise evaluation of `DividedPowerAlgebra.antipodeBialgEquiv` as `HopfAlgebra.antipode`. -/
@[simp, grind =]
theorem antipodeBialgEquiv_apply (z : DividedPowerAlgebra R M) :
    antipodeBialgEquiv R M z = HopfAlgebra.antipode R z := by
  rw [← antipodeBialgHom_apply]
  exact BialgHom.congr_fun (antipodeBialgEquiv_def R M) z

variable (R M) in
/-- `DividedPowerAlgebra.antipodeBialgEquiv` is self-inverse. -/
@[simp, grind =]
theorem antipodeBialgEquiv_symm :
    (antipodeBialgEquiv R M).symm = antipodeBialgEquiv R M := by
  rw [antipodeBialgEquiv, BialgEquiv.ofBialgHom_symm]

end HopfAlgebra

/-! ### 3. Bialgebra functoriality, binary products, and scalar extension -/

section Functoriality

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- Every `R`-linear map `f : M →ₗ[R] N` induces an `R`-bialgebra homomorphism
`mapBialgHom f : DividedPowerAlgebra R M →ₐc[R] DividedPowerAlgebra R N`. -/
def mapBialgHom (f : M →ₗ[R] N) :
    DividedPowerAlgebra R M →ₐc[R] DividedPowerAlgebra R N :=
  BialgHom.ofAlgHom
    (map R f)
    (by
      refine algHom_ext' fun n m ↦ ?_
      rw [AlgHom.comp_apply, counitAlgHom_eq_augmentation, counitAlgHom_eq_augmentation,
        map_apply_dp, augmentation_dp, augmentation_dp])
    (by
      refine algHom_ext' fun n m ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, comulAlgHom_eq, comulAlgHom_eq, comulAlgHom_dp,
        map_sum, map_apply_dp, comulAlgHom_dp]
      exact sum_congr rfl fun p _ ↦ by
        rw [Algebra.TensorProduct.map_tmul, map_apply_dp, map_apply_dp])

/-- Pointwise evaluation of `DividedPowerAlgebra.mapBialgHom` as `DividedPowerAlgebra.map`. -/
@[simp, grind =]
theorem mapBialgHom_apply (f : M →ₗ[R] N) (z : DividedPowerAlgebra R M) :
    mapBialgHom f z = map R f z := by
  rw [mapBialgHom, BialgHom.ofAlgHom_apply]

/-- Defining equation for `(DividedPowerAlgebra.mapBialgHom f).toAlgHom`. -/
theorem mapBialgHom_def (f : M →ₗ[R] N) :
    (mapBialgHom f).toAlgHom = map R f := by
  apply AlgHom.ext
  intro z
  exact mapBialgHom_apply f z

/-- Action of `DividedPowerAlgebra.mapBialgHom` on divided-power generators `dp R n m`. -/
@[grind =]
theorem mapBialgHom_dp (f : M →ₗ[R] N) (n : ℕ) (m : M) :
    mapBialgHom f (dp R n m) = dp R n (f m) := by
  rw [mapBialgHom_apply, map_apply_dp]

/-- Functoriality of `DividedPowerAlgebra.mapBialgHom` on the identity linear map. -/
@[simp, grind =]
theorem mapBialgHom_id :
    mapBialgHom (LinearMap.id : M →ₗ[R] M) = BialgHom.id R (DividedPowerAlgebra R M) := by
  apply BialgHom.coe_toAlgHom_injective
  rw [mapBialgHom_def, map_id, BialgHom.id_toAlgHom]

/-- Functoriality of `DividedPowerAlgebra.mapBialgHom` under composition of linear maps. -/
theorem mapBialgHom_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    mapBialgHom (g.comp f) = (mapBialgHom g).comp (mapBialgHom f) := by
  apply BialgHom.coe_toAlgHom_injective
  rw [mapBialgHom_def, BialgHom.comp_toAlgHom, mapBialgHom_def, mapBialgHom_def, map_comp]

/-- Every `R`-linear equivalence `e : M ≃ₗ[R] N` induces an `R`-bialgebra equivalence
`mapBialgEquiv e : DividedPowerAlgebra R M ≃ₐc[R] DividedPowerAlgebra R N`. -/
def mapBialgEquiv (e : M ≃ₗ[R] N) :
    DividedPowerAlgebra R M ≃ₐc[R] DividedPowerAlgebra R N :=
  BialgEquiv.ofBialgHom
    (mapBialgHom e.toLinearMap)
    (mapBialgHom e.symm.toLinearMap)
    (by rw [← mapBialgHom_comp, e.comp_symm, mapBialgHom_id])
    (by rw [← mapBialgHom_comp, e.symm_comp, mapBialgHom_id])

/-- Defining equation for `(DividedPowerAlgebra.mapBialgEquiv e : _ →ₐc[R] _)`. -/
theorem mapBialgEquiv_def (e : M ≃ₗ[R] N) :
    (mapBialgEquiv e : DividedPowerAlgebra R M →ₐc[R] DividedPowerAlgebra R N) =
      mapBialgHom e.toLinearMap := by
  ext z; simp [mapBialgEquiv]

/-- Pointwise evaluation of `DividedPowerAlgebra.mapBialgEquiv` as `mapEquiv`. -/
@[simp, grind =]
theorem mapBialgEquiv_apply (e : M ≃ₗ[R] N) (z : DividedPowerAlgebra R M) :
    mapBialgEquiv e z = mapEquiv e z := by
  exact (BialgHom.congr_fun (mapBialgEquiv_def e) z).trans
    ((mapBialgHom_apply e.toLinearMap z).trans (mapEquiv_apply e z).symm)

/-- Inverse of `DividedPowerAlgebra.mapBialgEquiv e` equals `mapBialgEquiv e.symm`. -/
@[simp, grind =]
theorem mapBialgEquiv_symm (e : M ≃ₗ[R] N) :
    (mapBialgEquiv e).symm = mapBialgEquiv e.symm := by
  rw [mapBialgEquiv, BialgEquiv.ofBialgHom_symm]; rfl

/-- `DividedPowerAlgebra.mapBialgEquiv` sends `LinearEquiv.refl` to `BialgEquiv.refl`. -/
@[simp, grind =]
theorem mapBialgEquiv_refl :
    mapBialgEquiv (LinearEquiv.refl R M) = BialgEquiv.refl R (DividedPowerAlgebra R M) := by
  ext z; simp

/-- `DividedPowerAlgebra.mapBialgEquiv` commutes with `LinearEquiv.trans`. -/
theorem mapBialgEquiv_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    (mapBialgEquiv e₁).trans (mapBialgEquiv e₂) = mapBialgEquiv (e₁.trans e₂) := by
  ext z
  change mapBialgEquiv e₂ (mapBialgEquiv e₁ z) = mapBialgEquiv (e₁.trans e₂) z
  rw [mapBialgEquiv_apply, mapBialgEquiv_apply, mapBialgEquiv_apply, ← AlgEquiv.trans_apply,
    mapEquiv_trans]

end Functoriality

section ProdBialgEquiv

variable (R M N : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- **Exponential `R`-bialgebra isomorphism**
`DividedPowerAlgebra R (M × N) ≃ₐc[R] DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N`
upgrading `DividedPowerAlgebra.prodEquiv`. -/
def prodBialgEquiv :
    DividedPowerAlgebra R (M × N) ≃ₐc[R]
      DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N :=
  BialgEquiv.ofAlgEquiv
    (prodEquiv R M N)
    (by
      refine algHom_ext' fun n x ↦ ?_
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Bialgebra.counitAlgHom_apply,
        counit_dp, prodEquiv_dp, map_sum, TensorProduct.counit_tmul, smul_eq_mul]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [hn, ↓reduceIte]
        refine sum_eq_zero fun p hp ↦ ?_
        have hsum := mem_antidiagonal.mp hp
        rcases eq_or_ne p.1 0 with hp1 | hp1
        · have hp2 : p.2 ≠ 0 := by omega
          simp [hp2]
        · simp [hp1])
    (by
      refine algHom_ext' fun n x ↦ ?_
      let f : DividedPowerAlgebra R (M × N) →ₐ[R]
          (DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N) ⊗[R]
            (DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N) :=
        (Algebra.TensorProduct.map (prodEquiv R M N).toAlgHom (prodEquiv R M N).toAlgHom).comp
          (Bialgebra.comulAlgHom R (DividedPowerAlgebra R (M × N)))
      let g : DividedPowerAlgebra R (M × N) →ₐ[R]
          (DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N) ⊗[R]
            (DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N) :=
        (Bialgebra.comulAlgHom R (DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N)).comp
          (prodEquiv R M N).toAlgHom
      change f (dp R n x) = g (dp R n x)
      have hx : x = (x.1, 0) + (0, x.2) := by ext <;> simp
      rw [hx, dp_add, map_sum, map_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [map_mul, map_mul]
      congr 1
      · simp only [f, g, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, prodEquiv_dp_inl,
          Bialgebra.comulAlgHom_apply, comul_dp, map_sum, Algebra.TensorProduct.map_tmul,
          TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, sum_tmul,
          TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
      · simp only [f, g, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, prodEquiv_dp_inr,
          Bialgebra.comulAlgHom_apply, comul_dp, map_sum, Algebra.TensorProduct.map_tmul,
          TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, tmul_sum,
          TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul])

/-- `(prodBialgEquiv R M N).toAlgEquiv` recovers `prodEquiv R M N`. -/
@[simp, grind =]
theorem prodBialgEquiv_toAlgEquiv :
    (prodBialgEquiv R M N).toAlgEquiv = prodEquiv R M N := by
  apply AlgEquiv.ext
  intro z
  change prodBialgEquiv R M N z = prodEquiv R M N z
  rw [prodBialgEquiv, BialgEquiv.ofAlgEquiv_apply, AlgEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
    AlgEquiv.coe_toEquiv]

variable {R M N}

/-- Pointwise evaluation of `DividedPowerAlgebra.prodBialgEquiv` as `prodEquiv`. -/
@[simp, grind =]
theorem prodBialgEquiv_apply (z : DividedPowerAlgebra R (M × N)) :
    prodBialgEquiv R M N z = prodEquiv R M N z := by
  rw [prodBialgEquiv, BialgEquiv.ofAlgEquiv_apply, AlgEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
    AlgEquiv.coe_toEquiv]

/-- Pointwise evaluation of `(DividedPowerAlgebra.prodBialgEquiv R M N).symm` as
`(prodEquiv R M N).symm`. -/
@[simp, grind =]
theorem prodBialgEquiv_symm_apply (w : DividedPowerAlgebra R M ⊗[R] DividedPowerAlgebra R N) :
    (prodBialgEquiv R M N).symm w = (prodEquiv R M N).symm w := by
  apply (prodEquiv R M N).injective
  rw [AlgEquiv.apply_symm_apply, ← prodBialgEquiv_apply, BialgEquiv.apply_symm_apply]

/-- Action of `DividedPowerAlgebra.prodBialgEquiv` on divided-power generators `dp R n x`. -/
@[grind =]
theorem prodBialgEquiv_dp (n : ℕ) (x : M × N) :
    prodBialgEquiv R M N (dp R n x) =
      ∑ p ∈ antidiagonal n, dp R p.1 x.1 ⊗ₜ[R] dp R p.2 x.2 := by
  rw [prodBialgEquiv_apply, prodEquiv_dp]

/-- Action of `(DividedPowerAlgebra.prodBialgEquiv R M N).symm` on pure tensors `u ⊗ₜ[R] v`. -/
@[grind =]
theorem prodBialgEquiv_symm_tmul (u : DividedPowerAlgebra R M) (v : DividedPowerAlgebra R N) :
    (prodBialgEquiv R M N).symm (u ⊗ₜ[R] v) =
      map R (LinearMap.inl R M N) u * map R (LinearMap.inr R M N) v := by
  rw [prodBialgEquiv_symm_apply, prodEquiv_symm_tmul]

end ProdBialgEquiv

section BaseChangeBialgEquiv

variable (R M S : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [CommSemiring S] [Algebra R S]

/-- **Base change of divided power bialgebras**: for any commutative `R`-algebra `S` and `R`-module
`M` (with no flatness or freeness assumption), `DividedPowerAlgebra.baseChangeEquiv R M S` upgrades
to a canonical `S`-bialgebra equivalence
`S ⊗[R] DividedPowerAlgebra R M ≃ₐc[S] DividedPowerAlgebra S (S ⊗[R] M)`. -/
def baseChangeBialgEquiv :
    S ⊗[R] DividedPowerAlgebra R M ≃ₐc[S] DividedPowerAlgebra S (S ⊗[R] M) :=
  BialgEquiv.ofAlgEquiv
    (baseChangeEquiv R M S)
    (by
      apply Algebra.TensorProduct.ext_ring
      refine algHom_ext' fun n m ↦ ?_
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgEquiv.toAlgHom_apply,
        baseChangeEquiv_one_tmul_dp, Bialgebra.counitAlgHom_apply, TensorProduct.counit_tmul,
        counit_dp, Bialgebra.counit_one]
      split_ifs <;> simp)
    (by
      apply Algebra.TensorProduct.ext_ring
      refine algHom_ext' fun n m ↦ ?_
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, Bialgebra.comulAlgHom_apply,
        TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, comul_dp,
        tmul_sum, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, map_sum,
        Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply, baseChangeEquiv_one_tmul_dp])

/-- `(baseChangeBialgEquiv R M S).toAlgEquiv` recovers `baseChangeEquiv R M S`. -/
@[simp, grind =]
theorem baseChangeBialgEquiv_toAlgEquiv :
    (baseChangeBialgEquiv R M S).toAlgEquiv = baseChangeEquiv R M S := by
  apply AlgEquiv.ext
  intro z
  change baseChangeBialgEquiv R M S z = baseChangeEquiv R M S z
  rw [baseChangeBialgEquiv, BialgEquiv.ofAlgEquiv_apply, AlgEquiv.toEquiv_eq_coe,
    Equiv.toFun_as_coe, AlgEquiv.coe_toEquiv]

variable {R M S}

/-- Pointwise evaluation of `DividedPowerAlgebra.baseChangeBialgEquiv` as `baseChangeEquiv`. -/
@[simp, grind =]
theorem baseChangeBialgEquiv_apply (z : S ⊗[R] DividedPowerAlgebra R M) :
    baseChangeBialgEquiv R M S z = baseChangeEquiv R M S z := by
  rw [baseChangeBialgEquiv, BialgEquiv.ofAlgEquiv_apply, AlgEquiv.toEquiv_eq_coe,
    Equiv.toFun_as_coe, AlgEquiv.coe_toEquiv]

/-- Pointwise evaluation of `(DividedPowerAlgebra.baseChangeBialgEquiv R M S).symm` as
`(baseChangeEquiv R M S).symm`. -/
@[simp, grind =]
theorem baseChangeBialgEquiv_symm_apply (w : DividedPowerAlgebra S (S ⊗[R] M)) :
    (baseChangeBialgEquiv R M S).symm w = (baseChangeEquiv R M S).symm w := by
  apply (baseChangeEquiv R M S).injective
  rw [AlgEquiv.apply_symm_apply, ← baseChangeBialgEquiv_apply, BialgEquiv.apply_symm_apply]

/-- Action of `DividedPowerAlgebra.baseChangeBialgEquiv` on pure tensors `s ⊗ₜ[R] z`. -/
@[grind =]
theorem baseChangeBialgEquiv_tmul (s : S) (z : DividedPowerAlgebra R M) :
    baseChangeBialgEquiv R M S (s ⊗ₜ[R] z) = s • map S (TensorProduct.mk R S M 1) z := by
  rw [baseChangeBialgEquiv_apply, baseChangeEquiv_tmul]

/-- Action of `(DividedPowerAlgebra.baseChangeBialgEquiv R M S).symm` on `dp S n (s ⊗ₜ[R] m)`. -/
@[grind =]
theorem baseChangeBialgEquiv_symm_dp_tmul (n : ℕ) (s : S) (m : M) :
    (baseChangeBialgEquiv R M S).symm (dp S n (s ⊗ₜ[R] m)) = (s ^ n) ⊗ₜ[R] dp R n m := by
  rw [baseChangeBialgEquiv_symm_apply, baseChangeEquiv_symm_dp_tmul]

end BaseChangeBialgEquiv

end DividedPowerAlgebra

/-! ### 4. Symmetric bialgebra comparison and coordinate divided-power coalgebra -/

namespace SymmetricAlgebra

private theorem algHom_ext' {R M A : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Semiring A] [Algebra R A] {f g : SymmetricAlgebra R M →ₐ[R] A}
    (h : ∀ m, f (ι R M m) = g (ι R M m)) : f = g := by
  apply AlgHom.ext
  intro p
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
  | ι m => exact h m
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

section SymBialgComparison

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The canonical comparison map `SymmetricAlgebra R M → DividedPowerAlgebra R M` (`ι m ↦ dp R 1 m`)
is an `R`-bialgebra homomorphism over any commutative semiring `R`. -/
def toDividedPowerBialgHom : SymmetricAlgebra R M →ₐc[R] DividedPowerAlgebra R M :=
  BialgHom.ofAlgHom
    (toDividedPowerAlgebra R M)
    (by
      rw [DividedPowerAlgebra.counitAlgHom_eq_augmentation, counitAlgHom_eq]
      exact augmentation_comp_toDividedPowerAlgebra R M)
    (by
      refine algHom_ext' fun m ↦ ?_
      change Algebra.TensorProduct.map (toDividedPowerAlgebra R M) (toDividedPowerAlgebra R M)
          (Coalgebra.comul (R := R) (ι R M m)) =
        Coalgebra.comul (R := R) (toDividedPowerAlgebra R M (ι R M m))
      rw [comul_ι, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        map_one, toDividedPowerAlgebra_ι, ← DividedPowerAlgebra.embed_def,
        DividedPowerAlgebra.comul_embed])

variable {R M}

/-- Pointwise evaluation of `SymmetricAlgebra.toDividedPowerBialgHom` as `toDividedPowerAlgebra`. -/
@[simp, grind =]
theorem toDividedPowerBialgHom_apply (p : SymmetricAlgebra R M) :
    toDividedPowerBialgHom R M p = toDividedPowerAlgebra R M p := by
  rw [toDividedPowerBialgHom, BialgHom.ofAlgHom_apply]

variable (R M) in
/-- Defining equation for `(SymmetricAlgebra.toDividedPowerBialgHom R M).toAlgHom`. -/
theorem toDividedPowerBialgHom_def :
    (toDividedPowerBialgHom R M).toAlgHom = toDividedPowerAlgebra R M := by
  apply AlgHom.ext
  intro p
  exact toDividedPowerBialgHom_apply p

/-- `SymmetricAlgebra.toDividedPowerBialgHom` maps `ι R M m` to `dp R 1 m`. -/
@[grind =]
theorem toDividedPowerBialgHom_ι (m : M) :
    toDividedPowerBialgHom R M (ι R M m) = DividedPowerAlgebra.dp R 1 m :=
  (toDividedPowerBialgHom_apply (ι R M m)).trans (toDividedPowerAlgebra_ι m)

end SymBialgComparison

section RatSymBialgEquiv

variable (R M : Type*) [CommSemiring R] [Algebra ℚ R] [AddCommMonoid M] [Module R M]

/-- Over any commutative `ℚ`-algebra `R` and arbitrary `R`-module `M`,
`SymmetricAlgebra.equivDividedPowerAlgebra R M` upgrades to a canonical `R`-bialgebra isomorphism
`SymmetricAlgebra R M ≃ₐc[R] DividedPowerAlgebra R M`. -/
def equivDividedPowerBialgEquiv : SymmetricAlgebra R M ≃ₐc[R] DividedPowerAlgebra R M :=
  BialgEquiv.ofAlgEquiv
    (equivDividedPowerAlgebra R M)
    (by
      change (Bialgebra.counitAlgHom R (DividedPowerAlgebra R M)).comp
          (equivDividedPowerAlgebra R M).toAlgHom =
        Bialgebra.counitAlgHom R (SymmetricAlgebra R M)
      rw [equivDividedPowerAlgebra_toAlgHom, ← toDividedPowerBialgHom_def]
      exact BialgHom.counitAlgHom_comp (toDividedPowerBialgHom R M))
    (by
      change (Algebra.TensorProduct.map (equivDividedPowerAlgebra R M).toAlgHom
          (equivDividedPowerAlgebra R M).toAlgHom).comp
          (Bialgebra.comulAlgHom R (SymmetricAlgebra R M)) =
        (Bialgebra.comulAlgHom R (DividedPowerAlgebra R M)).comp
          (equivDividedPowerAlgebra R M).toAlgHom
      rw [equivDividedPowerAlgebra_toAlgHom, ← toDividedPowerBialgHom_def]
      exact BialgHom.map_comp_comulAlgHom (toDividedPowerBialgHom R M))

/-- `(equivDividedPowerBialgEquiv R M).toAlgEquiv` recovers `equivDividedPowerAlgebra R M`. -/
@[simp, grind =]
theorem equivDividedPowerBialgEquiv_toAlgEquiv :
    (equivDividedPowerBialgEquiv R M).toAlgEquiv = equivDividedPowerAlgebra R M := by
  apply AlgEquiv.ext
  intro p
  change equivDividedPowerBialgEquiv R M p = equivDividedPowerAlgebra R M p
  rw [equivDividedPowerBialgEquiv, BialgEquiv.ofAlgEquiv_apply, AlgEquiv.toEquiv_eq_coe,
    Equiv.toFun_as_coe, AlgEquiv.coe_toEquiv]

variable {R M}

/-- Pointwise evaluation of `SymmetricAlgebra.equivDividedPowerBialgEquiv` as
`toDividedPowerAlgebra`. -/
@[simp, grind =]
theorem equivDividedPowerBialgEquiv_apply (p : SymmetricAlgebra R M) :
    equivDividedPowerBialgEquiv R M p = toDividedPowerAlgebra R M p := by
  rw [equivDividedPowerBialgEquiv, BialgEquiv.ofAlgEquiv_apply, AlgEquiv.toEquiv_eq_coe,
    Equiv.toFun_as_coe, AlgEquiv.coe_toEquiv, equivDividedPowerAlgebra_apply]

/-- `SymmetricAlgebra.equivDividedPowerBialgEquiv` maps `ι R M m` to `dp R 1 m`. -/
@[grind =]
theorem equivDividedPowerBialgEquiv_ι (m : M) :
    equivDividedPowerBialgEquiv R M (ι R M m) = DividedPowerAlgebra.dp R 1 m :=
  (equivDividedPowerBialgEquiv_apply (ι R M m)).trans (toDividedPowerAlgebra_ι m)

/-- Inverse of `SymmetricAlgebra.equivDividedPowerBialgEquiv` on `dp R n m`. -/
@[simp, grind =]
theorem equivDividedPowerBialgEquiv_symm_dp (n : ℕ) (m : M) :
    (equivDividedPowerBialgEquiv R M).symm (DividedPowerAlgebra.dp R n m) =
      Ring.inverse (n.factorial : R) • (ι R M m ^ n) := by
  have hsymm : (equivDividedPowerBialgEquiv R M).symm (DividedPowerAlgebra.dp R n m) =
      (equivDividedPowerAlgebra R M).symm (DividedPowerAlgebra.dp R n m) := by
    apply (equivDividedPowerAlgebra R M).injective
    rw [AlgEquiv.apply_symm_apply, equivDividedPowerAlgebra_apply,
      ← equivDividedPowerBialgEquiv_apply, BialgEquiv.apply_symm_apply]
  rw [hsymm, equivDividedPowerAlgebra_symm_dp]

end RatSymBialgEquiv

end SymmetricAlgebra

namespace DividedPowerAlgebra

section RankOneCoalgebra

variable (R : Type*) [CommSemiring R]

private def rankOneLinearEquiv : DividedPowerAlgebra R R ≃ₗ[R] Coalgebra.DividedPower R :=
  (rankOneBasis R).equiv (Coalgebra.DividedPower.basis R) (Equiv.refl ℕ)

private theorem rankOneLinearEquiv_dp_one (n : ℕ) :
    rankOneLinearEquiv R (dp R n (1 : R)) = Coalgebra.DividedPower.dpBasis R n := by
  rw [rankOneLinearEquiv, ← rankOneBasis_apply, Module.Basis.equiv_apply, Equiv.refl_apply,
    Coalgebra.DividedPower.basis_apply]

/-- Canonical `R`-coalgebra isomorphism `DividedPowerAlgebra R R ≃ₗc[R] Coalgebra.DividedPower R`
mapping the basis generator `dp R n 1` to the coordinate divided-power basis element
`Coalgebra.DividedPower.dpBasis R n`. -/
def rankOneCoalgEquiv : DividedPowerAlgebra R R ≃ₗc[R] Coalgebra.DividedPower R :=
  { rankOneLinearEquiv R with
    counit_comp := (rankOneBasis R).ext fun n ↦ by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, rankOneBasis_apply,
        rankOneLinearEquiv_dp_one, Coalgebra.DividedPower.counit_dpBasis, counit_dp]
    map_comp_comul := (rankOneBasis R).ext fun n ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, rankOneBasis_apply,
        comul_dp, map_sum, rankOneLinearEquiv_dp_one,
        Coalgebra.DividedPower.comul_dpBasis_eq_sum_antidiagonal]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [TensorProduct.map_tmul, LinearEquiv.coe_coe, rankOneLinearEquiv_dp_one,
        rankOneLinearEquiv_dp_one] }

/-- Underlying `R`-linear equivalence of `DividedPowerAlgebra.rankOneCoalgEquiv R`. -/
theorem rankOneCoalgEquiv_toLinearEquiv :
    (rankOneCoalgEquiv R : DividedPowerAlgebra R R ≃ₗ[R] Coalgebra.DividedPower R) =
      (rankOneBasis R).equiv (Coalgebra.DividedPower.basis R) (Equiv.refl ℕ) := by
  apply LinearEquiv.ext
  intro z
  change rankOneLinearEquiv R z = _
  rw [rankOneLinearEquiv]

variable {R}

/-- `DividedPowerAlgebra.rankOneCoalgEquiv` sends `dp R n 1` to
`Coalgebra.DividedPower.dpBasis R n`. -/
@[simp, grind =]
theorem rankOneCoalgEquiv_dp_one (n : ℕ) :
    rankOneCoalgEquiv R (dp R n (1 : R)) = Coalgebra.DividedPower.dpBasis R n :=
  rankOneLinearEquiv_dp_one R n

/-- `DividedPowerAlgebra.rankOneCoalgEquiv` sends `dp R n r` to
`(r ^ n) • Coalgebra.DividedPower.dpBasis R n`. -/
@[grind =]
theorem rankOneCoalgEquiv_dp (n : ℕ) (r : R) :
    rankOneCoalgEquiv R (dp R n r) = (r ^ n) • Coalgebra.DividedPower.dpBasis R n := by
  have hr : (r : R) = r • (1 : R) := (mul_one r).symm
  conv_lhs => rw [hr, dp_smul]
  rw [map_smul, rankOneCoalgEquiv_dp_one]

/-- Inverse of `DividedPowerAlgebra.rankOneCoalgEquiv` sends `dpBasis R n` to `dp R n 1`. -/
@[simp, grind =]
theorem rankOneCoalgEquiv_symm_dpBasis (n : ℕ) :
    (rankOneCoalgEquiv R).symm (Coalgebra.DividedPower.dpBasis R n) = dp R n (1 : R) := by
  apply (rankOneCoalgEquiv R).toEquiv.injective
  change rankOneCoalgEquiv R ((rankOneCoalgEquiv R).symm (Coalgebra.DividedPower.dpBasis R n)) =
    rankOneCoalgEquiv R (dp R n (1 : R))
  rw [CoalgEquiv.apply_symm_apply, rankOneCoalgEquiv_dp_one]

variable (R) in
/-- Canonical `R`-algebra isomorphism between the convolution dual
`TauCeti.ConvolutionDual R (DividedPowerAlgebra R R)` and the formal power series algebra
`PowerSeries R`, sending `φ ↦ ∑ n, φ (dp R n 1) X ^ n`. -/
def rankOneConvDualAlgEquiv :
    TauCeti.ConvolutionDual R (DividedPowerAlgebra R R) ≃ₐ[R] PowerSeries R :=
  (AlgEquiv.ofAlgHom
    ((rankOneCoalgEquiv R).symm.toCoalgHom.convPrecomp (A := R))
    ((rankOneCoalgEquiv R).toCoalgHom.convPrecomp (A := R))
    (AlgHom.ext fun ψ ↦ WithConv.ext <| LinearMap.ext fun z ↦ by
      simp [CoalgHom.convPrecomp])
    (AlgHom.ext fun φ ↦ WithConv.ext <| LinearMap.ext fun y ↦ by
      simp [CoalgHom.convPrecomp])).trans
    (Coalgebra.DividedPower.convDualAlgEquiv R)

/-- Explicit power-series formula for `DividedPowerAlgebra.rankOneConvDualAlgEquiv R`. -/
theorem rankOneConvDualAlgEquiv_def
    (φ : TauCeti.ConvolutionDual R (DividedPowerAlgebra R R)) :
    rankOneConvDualAlgEquiv R φ = PowerSeries.mk fun n ↦ φ.ofConv (dp R n (1 : R)) := by
  ext n
  simp [rankOneConvDualAlgEquiv, CoalgHom.convPrecomp]

/-- Coefficient formula for `DividedPowerAlgebra.rankOneConvDualAlgEquiv R`. -/
@[simp, grind =]
theorem coeff_rankOneConvDualAlgEquiv
    (φ : TauCeti.ConvolutionDual R (DividedPowerAlgebra R R)) (n : ℕ) :
    PowerSeries.coeff n (rankOneConvDualAlgEquiv R φ) = φ.ofConv (dp R n (1 : R)) := by
  rw [rankOneConvDualAlgEquiv_def, PowerSeries.coeff_mk]

/-- Evaluation of `(DividedPowerAlgebra.rankOneConvDualAlgEquiv R).symm F` on `dp R n 1`. -/
@[simp, grind =]
theorem rankOneConvDualAlgEquiv_symm_apply_dp_one (F : PowerSeries R) (n : ℕ) :
    ((rankOneConvDualAlgEquiv R).symm F).ofConv (dp R n (1 : R)) = PowerSeries.coeff n F := by
  rw [← coeff_rankOneConvDualAlgEquiv, AlgEquiv.apply_symm_apply]

end RankOneCoalgebra

/-! ### 5. Non-vacuity and non-primitive witnesses over `ℤ` -/

section NonVacuity

/-- Over `ℤ`, the degree-one generator `dp ℤ 1 (1 : ℤ)` is nonzero. -/
theorem dp_one_one_int_ne_zero : dp ℤ 1 (1 : ℤ) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x ↦ Coalgebra.DividedPower.coeff ℤ 1 (rankOneCoalgEquiv ℤ x)) h
  simp only [rankOneCoalgEquiv_dp_one, map_zero, Coalgebra.DividedPower.coeff_dpBasis,
    ↓reduceIte] at h1
  exact one_ne_zero h1

/-- Over `ℤ`, the degree-one generator `dp ℤ 1 (1 : ℤ)` is primitive. -/
theorem isPrimitiveElem_dp_one_one_int : Bialgebra.IsPrimitiveElem ℤ (dp ℤ 1 (1 : ℤ)) :=
  isPrimitiveElem_dp_one (1 : ℤ)

/-- Over `ℤ`, the degree-two divided power `dp ℤ 2 (1 : ℤ)` is not primitive in
`DividedPowerAlgebra ℤ ℤ`, because its comultiplication carries the non-vanishing cross term
`dp ℤ 1 1 ⊗ₜ[ℤ] dp ℤ 1 1`. -/
theorem not_isPrimitiveElem_dp_two_one_int :
    ¬ Bialgebra.IsPrimitiveElem ℤ (dp ℤ 2 (1 : ℤ)) := by
  intro hprim
  have hcomul := hprim.comul_eq_tmul_add_tmul
  have hant : (antidiagonal 2 : Finset (ℕ × ℕ)) = {(0, 2), (1, 1), (2, 0)} := by decide
  have hdisj1 : ((0, 2) : ℕ × ℕ) ∉ ({(1, 1), (2, 0)} : Finset (ℕ × ℕ)) := by decide
  have hdisj2 : ((1, 1) : ℕ × ℕ) ∉ ({(2, 0)} : Finset (ℕ × ℕ)) := by decide
  rw [comul_dp, hant, sum_insert hdisj1, sum_insert hdisj2, sum_singleton] at hcomul
  dsimp only at hcomul
  rw [dp_zero] at hcomul
  let c1 : DividedPowerAlgebra ℤ ℤ →ₗ[ℤ] ℤ :=
    (Coalgebra.DividedPower.coeff ℤ 1).comp (rankOneCoalgEquiv ℤ).toLinearMap
  let B : DividedPowerAlgebra ℤ ℤ ⊗[ℤ] DividedPowerAlgebra ℤ ℤ →ₗ[ℤ] ℤ :=
    TensorProduct.lift ((LinearMap.mul ℤ ℤ).compl₁₂ c1 c1)
  have hc0 : c1 1 = 0 := by
    rw [← dp_zero (R := ℤ) (m := (1 : ℤ))]
    change Coalgebra.DividedPower.coeff ℤ 1 (rankOneCoalgEquiv ℤ (dp ℤ 0 (1 : ℤ))) = 0
    rw [rankOneCoalgEquiv_dp_one, Coalgebra.DividedPower.coeff_dpBasis]; decide
  have hc1 : c1 (dp ℤ 1 (1 : ℤ)) = 1 := by
    change Coalgebra.DividedPower.coeff ℤ 1 (rankOneCoalgEquiv ℤ (dp ℤ 1 (1 : ℤ))) = 1
    rw [rankOneCoalgEquiv_dp_one, Coalgebra.DividedPower.coeff_dpBasis]; decide
  have hc2 : c1 (dp ℤ 2 (1 : ℤ)) = 0 := by
    change Coalgebra.DividedPower.coeff ℤ 1 (rankOneCoalgEquiv ℤ (dp ℤ 2 (1 : ℤ))) = 0
    rw [rankOneCoalgEquiv_dp_one, Coalgebra.DividedPower.coeff_dpBasis]; decide
  have hB := congrArg B hcomul
  rw [map_add, map_add, map_add] at hB
  have ht02 : B (1 ⊗ₜ[ℤ] dp ℤ 2 (1 : ℤ)) = 0 := by
    change c1 1 * c1 (dp ℤ 2 (1 : ℤ)) = 0; rw [hc0, zero_mul]
  have ht11 : B (dp ℤ 1 (1 : ℤ) ⊗ₜ[ℤ] dp ℤ 1 (1 : ℤ)) = 1 := by
    change c1 (dp ℤ 1 (1 : ℤ)) * c1 (dp ℤ 1 (1 : ℤ)) = 1; rw [hc1, mul_one]
  have ht20 : B (dp ℤ 2 (1 : ℤ) ⊗ₜ[ℤ] 1) = 0 := by
    change c1 (dp ℤ 2 (1 : ℤ)) * c1 1 = 0; rw [hc2, zero_mul]
  rw [ht02, ht11, ht20] at hB
  omega

end NonVacuity

end DividedPowerAlgebra

module

public import PaperLib.Algebra.PolynomialIdentity.NonUnital
public import PaperLib.Algebra.PolynomialIdentity.Defs.TIdeal
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Unital Multilinear Codimensions, Base Change, and Multilinearization of PI-Algebras

This module develops the unital and non-unital multilinear codimension API for associative
algebras over fields, scalar-extension invariance of multilinear polynomial identities, and
multilinearization of polynomial identities over fields, together with a concrete separating
example over `ℚ` contrasting `unitalCodim ℚ ℚ` with `NonUnitalFreeAlgebra ℚ ℕ` and
`FreeAlgebra ℚ ℕ`.

All results are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RingTheory.PolynomialIdentity.unitalMultilinearSubmodule`,
  `PaperLib.RingTheory.PolynomialIdentity.unitalMultilinearSubmodule_def`: the `F`-submodule of
  homogeneous multilinear polynomials of degree `n` in `FreeAlgebra F (Fin n)`.
* `PaperLib.RingTheory.PolynomialIdentity.unitalCodim`,
  `PaperLib.RingTheory.PolynomialIdentity.unitalCodim_def`: the `n`-th unital multilinear
  codimension of an `F`-algebra.

## Main results

* `PaperLib.RingTheory.PolynomialIdentity.finrank_unitalMultilinearSubmodule`,
  `PaperLib.RingTheory.PolynomialIdentity.unitalCodim_zero`,
  `PaperLib.RingTheory.PolynomialIdentity.unitalCodim_of_subsingleton`,
  `PaperLib.RingTheory.PolynomialIdentity.unitalCodim_eq_codim`: dimension `n!` of the unital
  multilinear space, degree-zero and subsingleton behavior, and coincidence with ordinary
  codimensions in degree `n ≥ 1`.
* `PaperLib.RingTheory.PolynomialIdentity.codim_le_of_nonUnitalAlgHom_surjective`,
  `PaperLib.RingTheory.PolynomialIdentity.codim_le_of_surjective`,
  `PaperLib.RingTheory.PolynomialIdentity.codim_le_of_nonUnitalAlgHom_injective`,
  `PaperLib.RingTheory.PolynomialIdentity.codim_le_of_injective`,
  `PaperLib.RingTheory.PolynomialIdentity.codim_eq_of_algEquiv`,
  `PaperLib.RingTheory.PolynomialIdentity.codim_le_factorial`: functoriality and the universal
  `n!` upper bound for ordinary codimensions.
* `PaperLib.RingTheory.PolynomialIdentity.satisfiesPoly_baseChange_of_multilinear`: invariance of
  homogeneous multilinear polynomial identities under scalar extension.
* `PaperLib.RingTheory.PolynomialIdentity.exists_monic_multilinear_satisfiesPoly_of_isPI`: every
  unital `PI`-algebra over a field satisfies a monic homogeneous multilinear polynomial identity.

## References

* V. Drensky, *Free Algebras and PI-Algebras*, Graduate Course in Algebra, Springer, Singapore,
  2000, ISBN 978-981-4021-48-7.
* A. Giambruno and M. Zaicev, *Polynomial Identities and Asymptotic Methods*, Mathematical Surveys
  and Monographs **122**, Amer. Math. Soc., Providence, RI, 2005, doi:10.1090/surv/122.
* A. Regev, *Existence of identities in $A \otimes B$*, Israel J. Math. **11** (1972), 131--152,
  doi:10.1007/BF02762615.
* L. H. Rowen, *Polynomial Identities in Ring Theory*, Pure and Applied Mathematics **84**,
  Academic Press, New York, 1980, doi:10.1016/S0079-8169(08)X6032-5.

## Tags

PI-algebra, multilinear polynomial, codimension, base change, multilinearization
-/

public section

namespace PaperLib.RingTheory.PolynomialIdentity

open scoped TensorProduct

/-! ### 1. Unital and non-unital multilinear codimension API -/

section MultilinearCodim

/-- The `F`-submodule of homogeneous multilinear polynomials of degree `n` inside
`FreeAlgebra F (Fin n)`. -/
noncomputable def unitalMultilinearSubmodule (F : Type*) [Field F] (n : ℕ) :
    Submodule F (FreeAlgebra F (Fin n)) :=
  Submodule.span F
    (Set.range fun σ : Equiv.Perm (Fin n) ↦
      (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι F (σ i)).prod)

/-- Definitional formula for `unitalMultilinearSubmodule`. -/
theorem unitalMultilinearSubmodule_def (F : Type*) [Field F] (n : ℕ) :
    unitalMultilinearSubmodule F n =
      Submodule.span F
        (Set.range fun σ : Equiv.Perm (Fin n) ↦
          (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι F (σ i)).prod) := by rfl

private theorem prod_ofFn_ι_eq_multilinearPoly_single {F : Type*} [Field F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι F (σ i)).prod =
      FreeAlgebra.multilinearPoly F
        (fun τ : Equiv.Perm (Fin n) ↦ if τ = σ then 1 else 0) := by
  classical
  rw [FreeAlgebra.multilinearPoly_def, Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτσ; simp [hτσ]
  · intro hσ; exact absurd (Finset.mem_univ σ) hσ

private theorem mem_unitalMultilinearSubmodule_iff {F : Type*} [Field F] {n : ℕ}
    {f : FreeAlgebra F (Fin n)} :
    f ∈ unitalMultilinearSubmodule F n ↔
      f = FreeAlgebra.multilinearPoly F
        (fun σ : Equiv.Perm (Fin n) ↦
          FreeAlgebra.wordCoeff f (FreeMonoid.ofList (List.ofFn σ))) := by
  rw [unitalMultilinearSubmodule_def]
  refine ⟨fun hf ↦ Submodule.span_induction
    (p := fun g _ ↦ g = FreeAlgebra.multilinearPoly F
      (fun σ : Equiv.Perm (Fin n) ↦
        FreeAlgebra.wordCoeff g (FreeMonoid.ofList (List.ofFn σ))))
    ?_ ?_ ?_ ?_ hf, fun hf ↦ ?_⟩
  · rintro _ ⟨τ, rfl⟩; dsimp only; rw [prod_ofFn_ι_eq_multilinearPoly_single τ]
    congr 1; ext σ; rw [FreeAlgebra.wordCoeff_multilinearPoly_ofFn]
  · rw [FreeAlgebra.multilinearPoly_def]; simp
  · intro g₁ g₂ _ _ hg₁ hg₂; conv_lhs => rw [hg₁, hg₂]
    simp [FreeAlgebra.multilinearPoly_def, add_smul, Finset.sum_add_distrib]
  · intro r g _ hg; conv_lhs => rw [hg]
    simp [FreeAlgebra.multilinearPoly_def, Finset.smul_sum, mul_smul]
  · rw [hf, FreeAlgebra.multilinearPoly_def]
    exact Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

private noncomputable def unitalMultilinearBasis (F : Type*) [Field F] (n : ℕ) :
    Module.Basis (Equiv.Perm (Fin n)) F (unitalMultilinearSubmodule F n) :=
  Module.Basis.ofRepr
    { toFun := fun f ↦ Finsupp.equivFunOnFinite.symm fun σ ↦
        FreeAlgebra.wordCoeff f.1 (FreeMonoid.ofList (List.ofFn σ))
      invFun := fun c ↦
        ⟨FreeAlgebra.multilinearPoly F c, mem_unitalMultilinearSubmodule_iff.mpr <|
          by congr 1; ext σ; exact (FreeAlgebra.wordCoeff_multilinearPoly_ofFn F c σ).symm⟩
      left_inv := fun ⟨_, hf⟩ ↦
        Subtype.ext (by simpa using (mem_unitalMultilinearSubmodule_iff.mp hf).symm)
      right_inv := fun c ↦
        Finsupp.ext fun σ ↦ by simp [FreeAlgebra.wordCoeff_multilinearPoly_ofFn]
      map_add' := fun f g ↦ Finsupp.ext fun σ ↦ by simp
      map_smul' := fun r f ↦ Finsupp.ext fun σ ↦ by simp }

/-- The `F`-dimension of `unitalMultilinearSubmodule F n` equals `n!` for all `n : ℕ`. -/
@[simp]
theorem finrank_unitalMultilinearSubmodule (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F (unitalMultilinearSubmodule F n) = n.factorial := by
  rw [Module.finrank_eq_card_basis (unitalMultilinearBasis F n), Fintype.card_perm,
    Fintype.card_fin]

/-- The unital `n`-th codimension of a unital `F`-algebra `A`. -/
noncomputable def unitalCodim (F A : Type*) [Field F] [Ring A] [Algebra F A] (n : ℕ) : ℕ :=
  Module.finrank F ((unitalMultilinearSubmodule F n) ⧸
    (((Algebra.tIdeal F (Fin n) A).asIdeal.restrictScalars F).comap
      (unitalMultilinearSubmodule F n).subtype))

/-- Definitional formula for `unitalCodim`. -/
theorem unitalCodim_def (F A : Type*) [Field F] [Ring A] [Algebra F A] (n : ℕ) :
    unitalCodim F A n = Module.finrank F ((unitalMultilinearSubmodule F n) ⧸
      (((Algebra.tIdeal F (Fin n) A).asIdeal.restrictScalars F).comap
        (unitalMultilinearSubmodule F n).subtype)) := by rfl

/-- For a nontrivial unital `F`-algebra `A`, the zeroth unital codimension equals `1`. -/
@[simp]
theorem unitalCodim_zero (F A : Type*) [Field F] [Ring A] [Algebra F A] [Nontrivial A] :
    unitalCodim F A 0 = 1 := by
  let P := unitalMultilinearSubmodule F 0
  let K := ((Algebra.tIdeal F (Fin 0) A).asIdeal.restrictScalars F).comap P.subtype
  have hbot : K = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    have hsat : Algebra.SatisfiesPoly F A f.1 := (Algebra.mem_asIdeal_tIdeal_iff).mp hf
    have hml := mem_unitalMultilinearSubmodule_iff.mp f.2
    have hf1 : f.1 =
        FreeAlgebra.wordCoeff f.1 (FreeMonoid.ofList (List.ofFn (1 : Equiv.Perm (Fin 0)))) •
          (1 : FreeAlgebra F (Fin 0)) := by
      conv_lhs => rw [hml, FreeAlgebra.multilinearPoly_def]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))
        (fun σ _ hσ ↦ absurd (Subsingleton.elim σ 1) hσ)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have heval : FreeAlgebra.lift F (fun _ : Fin 0 ↦ (0 : A)) f.1 = 0 := hsat _
    rw [hf1, map_smul, map_one] at heval
    have hc0 : FreeAlgebra.wordCoeff f.1
        (FreeMonoid.ofList (List.ofFn (1 : Equiv.Perm (Fin 0)))) = 0 :=
      (smul_eq_zero.mp heval).resolve_right one_ne_zero
    apply Subtype.ext
    rw [hf1, hc0, zero_smul]
    rfl
  rw [unitalCodim_def, (Submodule.quotEquivOfEqBot K hbot).finrank_eq,
    finrank_unitalMultilinearSubmodule, Nat.factorial_zero]

/-- For a subsingleton unital `F`-algebra `A`, every unital codimension vanishes. -/
@[simp]
theorem unitalCodim_of_subsingleton (F A : Type*) [Field F] [Ring A] [Algebra F A]
    [Subsingleton A] (n : ℕ) : unitalCodim F A n = 0 := by
  let P := unitalMultilinearSubmodule F n
  let K := ((Algebra.tIdeal F (Fin n) A).asIdeal.restrictScalars F).comap P.subtype
  have hsubQ : Subsingleton (P ⧸ K) := ⟨fun x y ↦ by
    obtain ⟨x', rfl⟩ := K.mkQ_surjective x
    obtain ⟨y', rfl⟩ := K.mkQ_surjective y
    change Submodule.Quotient.mk x' = Submodule.Quotient.mk y'
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    exact (Algebra.mem_asIdeal_tIdeal_iff).mpr fun _ ↦ Subsingleton.elim _ 0⟩
  rw [unitalCodim_def, Module.finrank_zero_of_subsingleton]

/-- For every `1 ≤ n`, `unitalCodim F A n = NonUnitalAlgebra.codim F A n`. -/
theorem unitalCodim_eq_codim (F A : Type*) [Field F] [Ring A] [Algebra F A]
    {n : ℕ} (hn : 1 ≤ n) : unitalCodim F A n = NonUnitalAlgebra.codim F A n := by
  let bNU := NonUnitalFreeAlgebra.multilinearBasis F hn
  let bU := unitalMultilinearBasis F n
  let e : NonUnitalFreeAlgebra.multilinearSubmodule F n ≃ₗ[F]
      unitalMultilinearSubmodule F n := bNU.repr.trans bU.repr.symm
  let K_NU : Submodule F (NonUnitalFreeAlgebra.multilinearSubmodule F n) :=
    (NonUnitalAlgebra.ordinaryTIdeal F A (Fin n)).comap
      (NonUnitalFreeAlgebra.multilinearSubmodule F n).subtype
  let K_U : Submodule F (unitalMultilinearSubmodule F n) :=
    ((Algebra.tIdeal F (Fin n) A).asIdeal.restrictScalars F).comap
      (unitalMultilinearSubmodule F n).subtype
  have hbU_val : ∀ σ : Equiv.Perm (Fin n),
      (bU σ).1 = (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι F (σ i)).prod := fun σ ↦ by
    rw [mem_unitalMultilinearSubmodule_iff.mp (bU σ).2,
      prod_ofFn_ι_eq_multilinearPoly_single σ]
    congr 1; ext τ
    change (bU.repr (bU σ)) τ = if τ = σ then 1 else 0
    rw [bU.repr_self, Finsupp.single_apply]
    by_cases hτσ : τ = σ
    · subst hτσ; simp
    · simp [hτσ, Ne.symm hτσ]
  have heval : ∀ (f : NonUnitalFreeAlgebra.multilinearSubmodule F n) (v : Fin n → A),
      FreeAlgebra.lift F v (e f).1 = NonUnitalFreeAlgebra.eval v f.1 := fun f v ↦ by
    let lhs : NonUnitalFreeAlgebra.multilinearSubmodule F n →ₗ[F] A :=
      (FreeAlgebra.lift F v).toLinearMap.comp
        ((unitalMultilinearSubmodule F n).subtype.comp (e : _ →ₗ[F] _))
    let rhs : NonUnitalFreeAlgebra.multilinearSubmodule F n →ₗ[F] A :=
      { toFun := fun g ↦ NonUnitalFreeAlgebra.eval (R := F) v g.1
        map_add' := fun a b ↦ map_add _ a.1 b.1
        map_smul' := fun r a ↦ map_smul _ r a.1 }
    have hfun : lhs = rhs := bNU.ext fun σ ↦ by
      change FreeAlgebra.lift F v (e (bNU σ)).1 = NonUnitalFreeAlgebra.eval v (bNU σ).1
      rw [show e (bNU σ) = bU σ by simp [e], hbU_val,
        NonUnitalFreeAlgebra.coe_multilinearBasis_apply, NonUnitalFreeAlgebra.eval_permMonomial,
        NonUnitalFreeAlgebra.permWord_def, FreeSemigroup.lift_ofFin_eq_prod, map_list_prod]
      congr 1; ext1 i; simp
    exact congrArg (· f) hfun
  have hmap : K_NU.map (e : _ →ₗ[F] _) = K_U := by
    ext g; rw [Submodule.mem_map]; constructor
    · rintro ⟨f, hf, rfl⟩; change (e f).1 ∈ (Algebra.tIdeal F (Fin n) A).asIdeal
      rw [Algebra.mem_asIdeal_tIdeal_iff]; intro v; rw [heval f v]; exact hf v
    · intro hg; refine ⟨e.symm g, fun v ↦ ?_, e.apply_symm_apply g⟩
      change NonUnitalFreeAlgebra.eval v (e.symm g).1 = 0
      rw [← heval (e.symm g) v, e.apply_symm_apply g]
      exact (Algebra.mem_asIdeal_tIdeal_iff.mp hg) v
  rw [unitalCodim_def, NonUnitalAlgebra.codim_def]
  exact (Submodule.Quotient.equiv K_NU K_U e hmap).finrank_eq.symm

/-- Monotonicity of codimensions along surjective non-unital `F`-algebra homomorphisms. -/
theorem codim_le_of_nonUnitalAlgHom_surjective
    {F A B : Type*} [Field F] [NonUnitalRing A] [Module F A] [IsScalarTower F A A]
    [SMulCommClass F A A] [NonUnitalRing B] [Module F B] [IsScalarTower F B B]
    [SMulCommClass F B B] (φ : A →ₙₐ[F] B) (hφ : Function.Surjective φ) (n : ℕ) :
    NonUnitalAlgebra.codim F B n ≤ NonUnitalAlgebra.codim F A n := by
  let P := NonUnitalFreeAlgebra.multilinearSubmodule F n
  have hle : (NonUnitalAlgebra.ordinaryTIdeal F A (Fin n)).comap P.subtype ≤
      (NonUnitalAlgebra.ordinaryTIdeal F B (Fin n)).comap P.subtype :=
    fun _ hf ↦ NonUnitalAlgebra.SatisfiesPoly.of_surjective φ hφ hf
  rw [NonUnitalAlgebra.codim_def, NonUnitalAlgebra.codim_def]
  exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hle)

/-- Monotonicity of codimensions along surjective unital `F`-algebra homomorphisms. -/
theorem codim_le_of_surjective
    {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (φ : A →ₐ[F] B) (hφ : Function.Surjective φ) (n : ℕ) :
    NonUnitalAlgebra.codim F B n ≤ NonUnitalAlgebra.codim F A n :=
  codim_le_of_nonUnitalAlgHom_surjective φ.toNonUnitalAlgHom hφ n

/-- Monotonicity of codimensions along injective non-unital `F`-algebra homomorphisms. -/
theorem codim_le_of_nonUnitalAlgHom_injective
    {F A B : Type*} [Field F] [NonUnitalRing A] [Module F A] [IsScalarTower F A A]
    [SMulCommClass F A A] [NonUnitalRing B] [Module F B] [IsScalarTower F B B]
    [SMulCommClass F B B] (φ : A →ₙₐ[F] B) (hφ : Function.Injective φ) (n : ℕ) :
    NonUnitalAlgebra.codim F A n ≤ NonUnitalAlgebra.codim F B n := by
  let P := NonUnitalFreeAlgebra.multilinearSubmodule F n
  have hle : (NonUnitalAlgebra.ordinaryTIdeal F B (Fin n)).comap P.subtype ≤
      (NonUnitalAlgebra.ordinaryTIdeal F A (Fin n)).comap P.subtype :=
    fun _ hf ↦ NonUnitalAlgebra.SatisfiesPoly.of_injective φ hφ hf
  rw [NonUnitalAlgebra.codim_def, NonUnitalAlgebra.codim_def]
  exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hle)

/-- Monotonicity of codimensions along injective unital `F`-algebra homomorphisms. -/
theorem codim_le_of_injective
    {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (φ : A →ₐ[F] B) (hφ : Function.Injective φ) (n : ℕ) :
    NonUnitalAlgebra.codim F A n ≤ NonUnitalAlgebra.codim F B n :=
  codim_le_of_nonUnitalAlgHom_injective φ.toNonUnitalAlgHom hφ n

/-- Invariance of ordinary codimensions under `F`-algebra isomorphisms. -/
theorem codim_eq_of_algEquiv
    {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (e : A ≃ₐ[F] B) (n : ℕ) : NonUnitalAlgebra.codim F A n = NonUnitalAlgebra.codim F B n :=
  le_antisymm (codim_le_of_injective e.toAlgHom e.injective n)
    (codim_le_of_surjective e.toAlgHom e.surjective n)

/-- Universal factorial upper bound `NonUnitalAlgebra.codim F A n ≤ n!`. -/
theorem codim_le_factorial
    (F A : Type*) [Field F] [NonUnitalRing A] [Module F A] [IsScalarTower F A A]
    [SMulCommClass F A A] (n : ℕ) : NonUnitalAlgebra.codim F A n ≤ n.factorial :=
  NonUnitalAlgebra.codim_le_factorial F A n

private theorem multilinear_tensor_eq_zero_of_pure
    {F L A N ι : Type*} [CommSemiring F] [AddCommMonoid L] [Module F L]
    [AddCommMonoid A] [Module F A] [AddCommMonoid N] [Finite ι] [DecidableEq ι]
    (Φ : (ι → L ⊗[F] A) → N)
    (hadd : ∀ (v : ι → L ⊗[F] A) (i : ι) (x y : L ⊗[F] A),
      Φ (Function.update v i (x + y)) = Φ (Function.update v i x) + Φ (Function.update v i y))
    (hpure : ∀ (l : ι → L) (a : ι → A), Φ (fun i ↦ l i ⊗ₜ[F] a i) = 0)
    (v : ι → L ⊗[F] A) : Φ v = 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ (S : Finset ι) (w : ι → L ⊗[F] A),
      (∀ i ∉ S, ∃ l a, w i = l ⊗ₜ[F] a) → Φ w = 0 from
    h Finset.univ v fun i hi ↦ absurd (Finset.mem_univ i) hi
  intro S; induction S using Finset.induction_on with
  | empty =>
    intro w hw; choose l a hla using fun i ↦ hw i (Finset.notMem_empty i)
    rw [show w = fun i ↦ l i ⊗ₜ[F] a i from funext hla]; exact hpure l a
  | @insert x S _ ih =>
    intro w hw
    have htail : ∀ t : L ⊗[F] A, Φ (Function.update w x t) = 0 := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul l₀ a₀ =>
        refine ih _ fun i hi ↦ ?_
        by_cases hix : i = x
        · subst hix; exact ⟨l₀, a₀, by simp⟩
        · simpa [Function.update_of_ne hix] using
            hw i fun hm ↦ (Finset.mem_insert.mp hm).elim hix hi
      | add t₁ t₂ ht₁ ht₂ => rw [hadd, ht₁, ht₂, add_zero]
    simpa using htail (w x)

private theorem list_prod_map_update_add {ι A : Type*} [DecidableEq ι] [Semiring A]
    (v : ι → A) (k : ι) (x y : A) :
    ∀ {l : List ι}, l.Nodup → k ∈ l →
      (l.map (Function.update v k (x + y))).prod =
        (l.map (Function.update v k x)).prod + (l.map (Function.update v k y)).prod
  | [], _, hk => absurd hk List.not_mem_nil
  | a :: as, hnd, hk => by
    obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
    by_cases hak : a = k
    · subst hak
      have hcongr : ∀ z : A, as.map (Function.update v a z) = as.map v := fun z ↦
        List.map_congr_left fun b hb ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hb ha_not)]
      simp only [List.map_cons, List.prod_cons, Function.update_self, hcongr, add_mul]
    · have ih := list_prod_map_update_add v k x y has_nd
        ((List.mem_cons.mp hk).resolve_left (Ne.symm hak))
      simp only [List.map_cons, List.prod_cons, Function.update_of_ne hak, ih, mul_add]

private theorem list_prod_tmul_map {F L A ι : Type*} [CommSemiring F] [Semiring L]
    [Algebra F L] [Semiring A] [Algebra F A] (l : ι → L) (a : ι → A) :
    ∀ xs : List ι,
      (xs.map fun i ↦ l i ⊗ₜ[F] a i).prod = (xs.map l).prod ⊗ₜ[F] (xs.map a).prod
  | [] => by simp [Algebra.TensorProduct.one_def]
  | x :: xs => by
    simp only [List.map_cons, List.prod_cons, list_prod_tmul_map l a xs,
      Algebra.TensorProduct.tmul_mul_tmul]

/-- Base-change preservation of multilinear polynomial identities. -/
theorem satisfiesPoly_baseChange_of_multilinear
    {F L A : Type*} [CommSemiring F] [CommSemiring L] [Algebra F L]
    [Semiring A] [Algebra F A] {d : ℕ} {c : Equiv.Perm (Fin d) → F}
    (hsat : Algebra.SatisfiesPoly F A (FreeAlgebra.multilinearPoly F c)) :
    Algebra.SatisfiesPoly L (L ⊗[F] A)
      (FreeAlgebra.multilinearPoly L (fun σ ↦ algebraMap F L (c σ))) := by
  classical
  intro v; rw [FreeAlgebra.lift_multilinearPoly]
  let Φ : (Fin d → L ⊗[F] A) → L ⊗[F] A := fun w ↦
    ∑ σ : Equiv.Perm (Fin d), algebraMap F L (c σ) • (List.ofFn fun i : Fin d ↦ w (σ i)).prod
  change Φ v = 0
  refine multilinear_tensor_eq_zero_of_pure (F := F) (L := L) (A := A) Φ ?_ ?_ v
  · intro w k x y; dsimp only [Φ]; simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hadd := list_prod_map_update_add w k x y (List.nodup_ofFn.mpr σ.injective)
      (List.mem_ofFn.mpr ⟨σ.symm k, σ.apply_symm_apply k⟩)
    simp only [List.map_ofFn, Function.comp_def] at hadd; rw [hadd, smul_add]
  · intro l a; dsimp only [Φ]
    have hterm : ∀ σ : Equiv.Perm (Fin d),
        algebraMap F L (c σ) • (List.ofFn fun i : Fin d ↦ l (σ i) ⊗ₜ[F] a (σ i)).prod =
          (∏ j : Fin d, l j) ⊗ₜ[F] (c σ • (List.ofFn fun i : Fin d ↦ a (σ i)).prod) :=
      fun σ ↦ by
        have htm := list_prod_tmul_map (F := F) l a (List.ofFn σ)
        simp only [List.map_ofFn, Function.comp_def] at htm
        rw [htm, List.prod_ofFn, Equiv.prod_comp σ l]
        change (algebraMap F L (c σ) • (∏ j : Fin d, l j)) ⊗ₜ[F]
          (List.ofFn fun i : Fin d ↦ a (σ i)).prod = _
        rw [algebraMap_smul, TensorProduct.smul_tmul]
    simp_rw [hterm, ← TensorProduct.tmul_sum]
    have hzero : (∑ σ : Equiv.Perm (Fin d),
        c σ • (List.ofFn fun i : Fin d ↦ a (σ i)).prod) = 0 := by
      simpa [FreeAlgebra.lift_multilinearPoly] using hsat a
    rw [hzero, TensorProduct.tmul_zero]

end MultilinearCodim

/-! ### 2. Multilinearization of polynomial identities over fields -/

section Multilinearization

private noncomputable def wordSupport {F : Type*} [Field F] (f : FreeAlgebra F ℕ) :
    Finset (FreeMonoid ℕ) :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support

private theorem mem_wordSupport_iff {F : Type*} [Field F] {f : FreeAlgebra F ℕ}
    {w : FreeMonoid ℕ} : w ∈ wordSupport f ↔ FreeAlgebra.wordCoeff f w ≠ 0 := by
  rw [wordSupport, Finsupp.mem_support_iff]; rfl

private theorem wordSupport_nonempty_iff {F : Type*} [Field F] {f : FreeAlgebra F ℕ} :
    (wordSupport f).Nonempty ↔ f ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, wordSupport, Finsupp.support_eq_empty]
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff ≠ 0 ↔ f ≠ 0
  rw [not_iff_not]
  exact ⟨fun h ↦ FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective (by ext w; simp [h]),
    fun h ↦ by subst h; simp⟩

private theorem freeAlgebra_eq_sum_wordSupport {F : Type*} [Field F] (f : FreeAlgebra F ℕ) :
    f = ∑ w ∈ wordSupport f,
      FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι F)).prod := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  rw [map_sum]; simp only [map_smul, FreeAlgebra.equivMonoidAlgebraFreeMonoid_list_prod_map_ι,
    FreeMonoid.ofList_toList]
  ext u; rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hu : u ∈ wordSupport f
  · rw [Finset.sum_eq_single u (fun w _ hwu ↦ by simp [MonoidAlgebra.coeff_single, hwu])
      (fun h ↦ absurd hu h)]; simp [FreeAlgebra.wordCoeff_def]
  · rw [Finset.sum_eq_zero (fun w hw ↦ by
      simp [MonoidAlgebra.coeff_single, show w ≠ u from fun h ↦ hu (h ▸ hw)])]
    simpa [FreeAlgebra.wordCoeff_def] using Finsupp.notMem_support_iff.mp hu

private theorem wordCoeff_one_eq_zero_of_satisfiesPoly {F A : Type*} [Field F] [Ring A]
    [Algebra F A] [Nontrivial A] {f : FreeAlgebra F ℕ} (hsat : Algebra.SatisfiesPoly F A f) :
    FreeAlgebra.wordCoeff f 1 = 0 := by
  classical
  have hz : FreeAlgebra.lift F (fun _ : ℕ ↦ (0 : A)) f = FreeAlgebra.wordCoeff f 1 • (1 : A) := by
    conv_lhs => rw [freeAlgebra_eq_sum_wordSupport f]
    rw [map_sum]
    have hprod : ∀ w : FreeMonoid ℕ,
        (FreeAlgebra.lift F (fun _ : ℕ ↦ (0 : A))) ((w.toList.map (FreeAlgebra.ι F)).prod) =
          if w = 1 then (1 : A) else 0 := fun w ↦ by
      cases hl : w.toList with
      | nil => have hw1 : w = 1 := FreeMonoid.ext hl; rw [hw1]; simp
      | cons a as =>
        have hne : w ≠ 1 := fun h ↦ by simp [h] at hl
        rw [List.map_cons, List.prod_cons, map_mul, FreeAlgebra.lift_ι_apply, zero_mul,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    simp_rw [map_smul, hprod]
    by_cases h1 : (1 : FreeMonoid ℕ) ∈ wordSupport f
    · rw [Finset.sum_eq_single 1 (fun w _ hw ↦ by simp [hw]) (fun h ↦ absurd h1 h)]; simp
    · rw [Finset.sum_eq_zero fun w hw ↦ by simp [show w ≠ 1 from fun h ↦ h1 (h ▸ hw)]]
      rw [show FreeAlgebra.wordCoeff f 1 = 0 from not_not.mp (mt mem_wordSupport_iff.mpr h1),
        zero_smul]
  exact (smul_eq_zero.mp (hz.symm.trans (hsat (fun _ ↦ 0)))).resolve_right one_ne_zero

private noncomputable def allVars {F : Type*} [Field F] (f : FreeAlgebra F ℕ) : Finset ℕ :=
  (wordSupport f).biUnion fun w ↦ w.toList.toFinset

private theorem lift_zero_var_word {F : Type*} [Field F] (x : ℕ) :
    ∀ l : List ℕ,
      FreeAlgebra.lift F (fun y ↦ if y = x then 0 else FreeAlgebra.ι F y)
        ((l.map (FreeAlgebra.ι F)).prod) =
        if x ∈ l then 0 else (l.map (FreeAlgebra.ι F)).prod
  | [] => by simp
  | y :: ys => by
    simp only [List.map_cons, List.prod_cons, map_mul, FreeAlgebra.lift_ι_apply,
      lift_zero_var_word x ys, List.mem_cons]
    by_cases hy : y = x
    · simp [hy]
    · simp only [hy, ↓reduceIte, Ne.symm hy, false_or]; split_ifs <;> simp

private theorem wordCoeff_sub_lift_zero_var {F : Type*} [Field F] (f : FreeAlgebra F ℕ) (x : ℕ)
    (u : FreeMonoid ℕ) :
    FreeAlgebra.wordCoeff
      (f - FreeAlgebra.lift F (fun y ↦ if y = x then 0 else FreeAlgebra.ι F y) f) u =
      if x ∈ u.toList then FreeAlgebra.wordCoeff f u else 0 := by
  classical
  have hg_eq : f - FreeAlgebra.lift F (fun y ↦ if y = x then 0 else FreeAlgebra.ι F y) f =
      ∑ w ∈ (wordSupport f).filter (fun w ↦ x ∈ w.toList),
        FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι F)).prod := by
    conv_lhs => arg 1; rw [freeAlgebra_eq_sum_wordSupport f]
    conv_lhs => arg 2; arg 2; rw [freeAlgebra_eq_sum_wordSupport f]
    rw [map_sum]; simp_rw [map_smul, lift_zero_var_word x]
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by by_cases hxw : x ∈ w.toList <;> simp [hxw]
  rw [hg_eq, FreeAlgebra.wordCoeff_sum]
  simp_rw [FreeAlgebra.wordCoeff_smul, FreeAlgebra.wordCoeff_list_prod_map_ι, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases hu : u ∈ (wordSupport f).filter (fun w ↦ x ∈ w.toList)
  · rw [Finset.sum_eq_single u (fun w _ hwu ↦ by
      simp [show u.toList ≠ w.toList from fun h ↦ hwu (FreeMonoid.ext h.symm)])
      (fun h ↦ absurd hu h)]
    simp [(Finset.mem_filter.mp hu).2]
  · rw [Finset.sum_eq_zero fun w hw ↦ by
      simp [show u.toList ≠ w.toList from fun h ↦ hu (FreeMonoid.ext h.symm ▸ hw)]]
    simp only [Finset.mem_filter, not_and] at hu
    by_cases hxu : x ∈ u.toList
    · simp only [hxu, ↓reduceIte]
      have hu_not : u ∉ wordSupport f := fun hmem ↦ hu hmem hxu
      exact (not_not.mp (mt mem_wordSupport_iff.mpr hu_not)).symm
    · simp [hxu]

private theorem exists_blended_satisfiesPoly {F A : Type*} [Field F] [Ring A] [Algebra F A] :
    ∀ (k : ℕ) (f : FreeAlgebra F ℕ),
      (wordSupport f).card ≤ k → f ≠ 0 → FreeAlgebra.wordCoeff f 1 = 0 →
      Algebra.SatisfiesPoly F A f →
      ∃ g : FreeAlgebra F ℕ, g ≠ 0 ∧ FreeAlgebra.wordCoeff g 1 = 0 ∧
        Algebra.SatisfiesPoly F A g ∧ (∀ w ∈ wordSupport g, w.toList.toFinset = allVars g)
  | 0, f, hk, hf, _, _ =>
    absurd (wordSupport_nonempty_iff.mpr hf)
      (by rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hk)]; simp)
  | k + 1, f, hk, hf, h1, hsat => by
    classical
    by_cases hblend : ∀ w ∈ wordSupport f, w.toList.toFinset = allVars f
    · exact ⟨f, hf, h1, hsat, hblend⟩
    · push Not at hblend; obtain ⟨w₀, hw₀, hne⟩ := hblend
      obtain ⟨x, hx_all, hx_w₀⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_biUnion_of_mem (fun w : FreeMonoid ℕ ↦ w.toList.toFinset) hw₀, hne⟩)
      let φ := FreeAlgebra.lift F (fun y ↦ if y = x then 0 else FreeAlgebra.ι F y)
      let g := f - φ f
      have hsupp_g : wordSupport g = (wordSupport f).filter (fun w ↦ x ∈ w.toList) := by
        ext u; dsimp only [g, φ]
        rw [mem_wordSupport_iff, wordCoeff_sub_lift_zero_var, Finset.mem_filter,
          mem_wordSupport_iff]
        by_cases hxu : x ∈ u.toList <;> simp [hxu]
      obtain ⟨w₁, hw₁, hxw₁⟩ := Finset.mem_biUnion.mp hx_all
      have hg_ne : g ≠ 0 := by
        rw [← wordSupport_nonempty_iff, hsupp_g]
        exact ⟨w₁, Finset.mem_filter.mpr ⟨hw₁, by simpa using hxw₁⟩⟩
      have hcard_lt : (wordSupport g).card < (wordSupport f).card := by
        rw [hsupp_g]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
        have hw₀' : w₀ ∈ (wordSupport f).filter (fun w ↦ x ∈ w.toList) := by rw [heq]; exact hw₀
        exact hx_w₀ (List.mem_toFinset.mpr (Finset.mem_filter.mp hw₀').2)
      have hg1 : FreeAlgebra.wordCoeff g 1 = 0 := by
        dsimp [g, φ]; rw [wordCoeff_sub_lift_zero_var]; simp
      exact exists_blended_satisfiesPoly k g (by omega) hg_ne hg1
        (hsat.sub (hsat.comp_algHom φ))

private theorem wordCoeff_ι_mul {F : Type*} [Field F] (z : ℕ) (f : FreeAlgebra F ℕ)
    (w : List ℕ) :
    FreeAlgebra.wordCoeff (FreeAlgebra.ι F z * f) (FreeMonoid.ofList w) =
      match w with
      | [] => 0
      | a :: as => if a = z then FreeAlgebra.wordCoeff f (FreeMonoid.ofList as) else 0 := by
  classical
  conv_lhs => arg 1; arg 2; rw [freeAlgebra_eq_sum_wordSupport f]
  rw [Finset.mul_sum, FreeAlgebra.wordCoeff_sum]
  simp_rw [mul_smul_comm, ← List.prod_cons, ← List.map_cons, FreeAlgebra.wordCoeff_smul,
    FreeAlgebra.wordCoeff_list_prod_map_ι, smul_eq_mul, mul_ite, mul_one, mul_zero]
  cases w with
  | nil => simp
  | cons a as =>
    by_cases haz : a = z
    · subst haz; by_cases has : FreeMonoid.ofList as ∈ wordSupport f
      · rw [Finset.sum_eq_single (FreeMonoid.ofList as) (fun u _ hu ↦ by
          simp [show as ≠ u.toList from fun h ↦ hu (FreeMonoid.ext h.symm)])
          (fun h ↦ absurd has h)]; simp
      · rw [Finset.sum_eq_zero fun u hu ↦ by
          simp [show as ≠ u.toList from fun h ↦ has (FreeMonoid.ext h.symm ▸ hu)]]
        simpa using (not_not.mp (mt mem_wordSupport_iff.mpr has)).symm
    · simp only [haz, ↓reduceIte]
      exact Finset.sum_eq_zero fun u _ ↦ by
        simp [show a :: as ≠ z :: u.toList from fun h ↦ haz (List.cons.inj h).1]

private theorem wordCoeff_polarize_word {F : Type*} [Field F] (x z : ℕ) (hzx : z ≠ x) :
    ∀ (l m : List ℕ), z ∉ l →
      FreeAlgebra.wordCoeff (FreeAlgebra.lift F
        (fun y ↦ if y = x then FreeAlgebra.ι F x + FreeAlgebra.ι F z else FreeAlgebra.ι F y)
        ((l.map (FreeAlgebra.ι F)).prod)) (FreeMonoid.ofList m) =
        if m.map (fun y ↦ if y = z then x else y) = l then 1 else 0
  | [], m, _ => by
    simp only [List.map_nil, List.prod_nil, map_one, FreeAlgebra.wordCoeff_one]
    cases m <;> simp
  | y :: ys, m, hz => by
    have hz' : z ∉ ys := fun hm ↦ hz (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons, List.prod_cons, map_mul, FreeAlgebra.lift_ι_apply]
    by_cases hy : y = x
    · simp only [hy, ↓reduceIte, add_mul, FreeAlgebra.wordCoeff_add, wordCoeff_ι_mul]
      cases m with
      | nil => simp
      | cons a as =>
        dsimp only; rw [wordCoeff_polarize_word x z hzx ys as hz']
        by_cases hax : a = x
        · subst hax; simp [hzx.symm]
        · by_cases haz : a = z
          · subst haz; simp [hzx]
          · simp [hax, haz]
    · simp only [hy, ↓reduceIte, wordCoeff_ι_mul]
      cases m with
      | nil => simp
      | cons a as =>
        dsimp only; rw [wordCoeff_polarize_word x z hzx ys as hz']
        have hay_ne : y ≠ z := ne_of_mem_of_not_mem List.mem_cons_self hz
        by_cases hay : a = y
        · subst hay; simp [hay_ne]
        · have hne_head : (if a = z then x else a) ≠ y := fun h ↦ by
            split_ifs at h with haz
            · exact hy h.symm
            · exact hay h
          simp [hay, hne_head]

private theorem wordCoeff_polarize_sub_word {F : Type*} [Field F] (x z : ℕ) (hzx : z ≠ x)
    (w u : List ℕ) (hxw : x ∈ w) (hzw : z ∉ w) :
    FreeAlgebra.wordCoeff
      (FreeAlgebra.lift F (fun y ↦ if y = x then FreeAlgebra.ι F x + FreeAlgebra.ι F z
        else FreeAlgebra.ι F y) ((w.map (FreeAlgebra.ι F)).prod) -
       (w.map (FreeAlgebra.ι F)).prod -
       FreeAlgebra.rename (fun y ↦ if y = x then z else y)
        ((w.map (FreeAlgebra.ι F)).prod)) (FreeMonoid.ofList u) =
      if x ∈ u ∧ z ∈ u ∧ u.map (fun y ↦ if y = z then x else y) = w then 1 else 0 := by
  let col : ℕ → ℕ := fun y ↦ if y = z then x else y
  let ren : ℕ → ℕ := fun y ↦ if y = x then z else y
  have hren_eq : FreeAlgebra.rename ren ((w.map (FreeAlgebra.ι F)).prod) =
      ((w.map ren).map (FreeAlgebra.ι F)).prod := by
    rw [map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun y _ ↦ FreeAlgebra.rename_ι ren y)
  rw [FreeAlgebra.wordCoeff_sub, FreeAlgebra.wordCoeff_sub,
    wordCoeff_polarize_word x z hzx w u hzw, FreeAlgebra.wordCoeff_list_prod_map_ι,
    hren_eq, FreeAlgebra.wordCoeff_list_prod_map_ι]
  have hx_not_ren : x ∉ w.map ren := fun hm ↦ by
    rcases List.mem_map.mp hm with ⟨y, _, hy⟩
    by_cases hyx : y = x
    · simp [ren, hyx, hzx] at hy
    · simp [ren, hyx] at hy
  have hz_mem_ren : z ∈ w.map ren := List.mem_map.mpr ⟨x, hxw, by simp [ren]⟩
  have hcol_ren : (w.map ren).map col = w := by
    rw [List.map_map]; refine (List.map_congr_left fun y hy ↦ ?_).trans (List.map_id w)
    by_cases hyx : y = x <;> simp [col, ren, hyx, ne_of_mem_of_not_mem hy hzw]
  have hcol_eq_ren : x ∉ u → (u.map col = w ↔ u = w.map ren) := fun hnx ↦
    ⟨fun hmap ↦ by
      rw [← hmap, List.map_map]; symm
      refine (List.map_congr_left fun a ha ↦ ?_).trans (List.map_id u)
      by_cases haz : a = z
      · subst haz; simp [col, ren]
      · simp [col, ren, haz, ne_of_mem_of_not_mem ha hnx], fun hu ↦ hu ▸ hcol_ren⟩
  have hcol_id : z ∉ u → u.map col = u := fun hnz ↦
    (List.map_congr_left fun a ha ↦ by simp [col,
      ne_of_mem_of_not_mem ha hnz]).trans (List.map_id u)
  rw [FreeMonoid.toList_ofList]
  change (if u.map col = w then (1 : F) else 0) - (if u = w then 1 else 0) -
    (if u = w.map ren then 1 else 0) = if x ∈ u ∧ z ∈ u ∧ u.map col = w then 1 else 0
  by_cases hxu : x ∈ u <;> by_cases hzu : z ∈ u
  · have h1 : u ≠ w := fun h ↦ hzw (h ▸ hzu)
    have h2 : u ≠ w.map ren := fun h ↦ hx_not_ren (h ▸ hxu)
    simp [h1, h2, hxu, hzu]
  · have h2 : u ≠ w.map ren := fun h ↦ hzu (h ▸ hz_mem_ren)
    simp only [hcol_id hzu, h2, ↓reduceIte, sub_zero, hxu, hzu, and_false, false_and]
    by_cases huw : u = w
    · subst huw; simp
    · simp [huw]
  · have h1 : u ≠ w := fun h ↦ hxu (h ▸ hxw)
    simp only [h1, ↓reduceIte, sub_zero, hcol_eq_ren hxu, hxu, false_and]
    by_cases hur : u = w.map ren
    · subst hur; simp
    · simp [hur]
  · have h1 : u ≠ w := fun h ↦ hxu (h ▸ hxw)
    have h2 : u ≠ w.map ren := fun h ↦ hzu (h ▸ hz_mem_ren)
    simp [hcol_id hzu, h1, h2, hxu]

private theorem exists_two_indices_of_two_le_count {α : Type*} [DecidableEq α] (x : α) :
    ∀ (l : List α), 2 ≤ l.count x →
      ∃ (i₁ i₂ : Fin l.length), i₁ < i₂ ∧ l[i₁.1] = x ∧ l[i₂.1] = x
  | [], h => by simp at h
  | a :: as, h => by
    by_cases hax : a = x
    · rw [hax, List.count_cons_self] at h
      have hx_as : x ∈ as := List.count_pos_iff.mp (by omega)
      obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hx_as
      exact ⟨0, ⟨j + 1, by simp; omega⟩, Nat.zero_lt_succ j, hax, hxj⟩
    · have hc : (a :: as).count x = as.count x := by
        rw [List.count_cons, beq_false_of_ne hax]; simp
      rw [hc] at h
      obtain ⟨i₁, i₂, hlt, h1, h2⟩ := exists_two_indices_of_two_le_count x as h
      exact ⟨i₁.succ, i₂.succ, Fin.succ_lt_succ_iff.mpr hlt, h1, h2⟩

private theorem list_nodup_of_length_le_toFinset_card :
    ∀ l : List ℕ, l.length ≤ l.toFinset.card → l.Nodup
  | [], _ => List.nodup_nil
  | y :: ys, h => by
    have hy : y ∉ ys := fun hmem ↦ by
      have hsub : (y :: ys).toFinset = ys.toFinset := by ext z; simp [List.mem_toFinset, hmem]
      rw [hsub, List.length_cons] at h; have := List.toFinset_card_le ys; omega
    have hcard : (y :: ys).toFinset.card = ys.toFinset.card + 1 := by
      rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using hy)]
    rw [hcard, List.length_cons] at h
    exact List.nodup_cons.mpr ⟨hy, list_nodup_of_length_le_toFinset_card ys (by omega)⟩

private theorem exists_multilinear_satisfiesPoly_of_blended {F A : Type*} [Field F] [Ring A]
    [Algebra F A] :
    ∀ (k : ℕ) (f : FreeAlgebra F ℕ),
      (wordSupport f).sup (fun w ↦ w.toList.length - (allVars f).card) ≤ k →
      f ≠ 0 → FreeAlgebra.wordCoeff f 1 = 0 → Algebra.SatisfiesPoly F A f →
      (∀ w ∈ wordSupport f, w.toList.toFinset = allVars f) →
      ∃ g : FreeAlgebra F ℕ, g ≠ 0 ∧ FreeAlgebra.wordCoeff g 1 = 0 ∧
        Algebra.SatisfiesPoly F A g ∧
        (∀ w ∈ wordSupport g, w.toList.toFinset = allVars g ∧ w.toList.Nodup)
  | 0, f, hk, hf, h1, hsat, hblend => by
    refine ⟨f, hf, h1, hsat, fun w hw ↦ ⟨hblend w hw, ?_⟩⟩
    have hle := (Finset.le_sup (f := fun w : FreeMonoid ℕ ↦ w.toList.length - (allVars f).card)
      hw).trans hk
    exact list_nodup_of_length_le_toFinset_card w.toList (by rw [hblend w hw]; omega)
  | k' + 1, f, hk, hf, h1, hsat, hblend => by
    classical
    by_cases hnodup : ∀ w ∈ wordSupport f, w.toList.Nodup
    · exact ⟨f, hf, h1, hsat, fun w hw ↦ ⟨hblend w hw, hnodup w hw⟩⟩
    · push Not at hnodup; obtain ⟨w₀, hw₀, hnot_nodup⟩ := hnodup
      obtain ⟨x, hxw₀, hx_cnt⟩ : ∃ x ∈ w₀.toList, 2 ≤ w₀.toList.count x := by
        by_contra hno; push Not at hno
        exact hnot_nodup (List.nodup_iff_count_le_one.mpr fun x ↦
          if hx : x ∈ w₀.toList then Nat.lt_succ_iff.mp (hno x hx)
          else by simp [List.count_eq_zero.mpr hx])
      have hx_all : x ∈ allVars f := by rw [← hblend w₀ hw₀]; exact List.mem_toFinset.mpr hxw₀
      let z : ℕ := (allVars f).sup id + 1
      have hz_not : z ∉ allVars f := fun h ↦ by
        have := Finset.le_sup (f := id) h; dsimp [z] at this; omega
      have hzx : z ≠ x := fun h ↦ hz_not (h ▸ hx_all)
      let φxy := FreeAlgebra.lift F (fun y ↦ if y = x then
        FreeAlgebra.ι F x + FreeAlgebra.ι F z else FreeAlgebra.ι F y)
      let φy : ℕ → ℕ := fun y ↦ if y = x then z else y
      let h := φxy f - f - FreeAlgebra.rename φy f
      let collapse : ℕ → ℕ := fun y ↦ if y = z then x else y
      have h_coeff : ∀ u : FreeMonoid ℕ, FreeAlgebra.wordCoeff h u =
          if x ∈ u.toList ∧ z ∈ u.toList then
            FreeAlgebra.wordCoeff f (FreeMonoid.ofList (u.toList.map collapse)) else 0 := by
        intro u; dsimp [h]; conv_lhs => rw [freeAlgebra_eq_sum_wordSupport f]
        simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub,
          FreeAlgebra.wordCoeff_sum, FreeAlgebra.wordCoeff_smul, smul_eq_mul]
        have hterm : ∀ w ∈ wordSupport f,
            FreeAlgebra.wordCoeff (φxy ((w.toList.map (FreeAlgebra.ι F)).prod) -
              (w.toList.map (FreeAlgebra.ι F)).prod -
              FreeAlgebra.rename φy ((w.toList.map (FreeAlgebra.ι F)).prod)) u =
              if x ∈ u.toList ∧ z ∈ u.toList ∧ u.toList.map collapse = w.toList then 1 else 0 :=
          fun w hw ↦ by
            have hw_all : w.toList.toFinset = allVars f := hblend w hw
            simpa only [FreeMonoid.ofList_toList] using
              wordCoeff_polarize_sub_word (F := F) x z hzx w.toList u.toList
                (List.mem_toFinset.mp (hw_all ▸ hx_all))
                (fun hm ↦ hz_not (hw_all ▸ List.mem_toFinset.mpr hm))
        let w_u := FreeMonoid.ofList (u.toList.map collapse)
        by_cases hcond : x ∈ u.toList ∧ z ∈ u.toList ∧ w_u ∈ wordSupport f
        · rw [Finset.sum_eq_single w_u]
          · rw [hterm w_u hcond.2.2]; simp [w_u, hcond]
          · intro w hw hne; rw [hterm w hw]; simp [show u.toList.map collapse ≠ w.toList from
              fun heq ↦ hne (FreeMonoid.ext (by simp [w_u, heq]))]
          · intro hn; exact absurd hcond.2.2 hn
        · rw [Finset.sum_eq_zero fun w hw ↦ ?_]
          · split_ifs with hxz
            · have hwu : w_u ∉ wordSupport f := fun hm ↦ hcond ⟨hxz.1, hxz.2, hm⟩
              exact (Finsupp.notMem_support_iff.mp hwu).symm
            · rfl
          · rw [hterm w hw]; split_ifs with hc
            · exact absurd ⟨hc.1, hc.2.1,
                by rwa [show w_u = w from FreeMonoid.ext (by simp [w_u, hc.2.2])]⟩ hcond
            · simp
      obtain ⟨i₁, i₂, hi₁₂, hi₁x, hi₂x⟩ :=
        exists_two_indices_of_two_le_count x w₀.toList hx_cnt
      let m₀ : List ℕ := List.ofFn fun i : Fin w₀.toList.length ↦
        if i = i₁ then z else w₀.toList[i.1]
      have hm₀_map : m₀.map collapse = w₀.toList := by
        refine List.ext_getElem (by simp [m₀]) fun idx h₁ h₂ ↦ ?_
        simp only [m₀, List.getElem_map, List.getElem_ofFn]
        split_ifs with hidx1
        · simp only [collapse, ↓reduceIte]
          rw [← hi₁x]
          exact congrArg (fun k : Fin w₀.toList.length ↦ w₀.toList[k.1]) hidx1.symm
        · have hzw₀ : w₀.toList[idx] ≠ z := fun heq ↦ hz_not (hblend w₀ hw₀ ▸
            List.mem_toFinset.mpr (heq ▸ List.getElem_mem h₂))
          simp [collapse, hzw₀]
      have hm₀_xz : x ∈ m₀ ∧ z ∈ m₀ :=
        ⟨List.mem_ofFn.mpr ⟨i₂, by simp [hi₁₂.ne.symm, hi₂x]⟩, List.mem_ofFn.mpr ⟨i₁, by simp⟩⟩
      have hh_ne : h ≠ 0 := by
        rw [← wordSupport_nonempty_iff]
        refine ⟨FreeMonoid.ofList m₀, mem_wordSupport_iff.mpr ?_⟩
        rw [h_coeff]; simpa [hm₀_xz.1, hm₀_xz.2, hm₀_map] using mem_wordSupport_iff.mp hw₀
      have hh1 : FreeAlgebra.wordCoeff h 1 = 0 := by rw [h_coeff]; simp
      have hhsat : Algebra.SatisfiesPoly F A h :=
        ((hsat.comp_algHom φxy).sub hsat).sub (hsat.rename φy)
      let S' : Finset ℕ := insert z (allVars f)
      have hS'_card : S'.card = (allVars f).card + 1 := Finset.card_insert_of_notMem hz_not
      have hw_vars : ∀ u ∈ wordSupport h, u.toList.toFinset = S' := by
        intro u hu; rw [mem_wordSupport_iff, h_coeff] at hu
        split_ifs at hu with hc
        · have hw_all : (u.toList.map collapse).toFinset = allVars f := by
            simpa using hblend (FreeMonoid.ofList (u.toList.map collapse))
              (mem_wordSupport_iff.mpr hu)
          ext y; simp only [List.mem_toFinset, S', Finset.mem_insert]; constructor
          · intro hy
            by_cases hyz : y = z
            · exact Or.inl hyz
            · refine Or.inr ?_; rw [← hw_all, List.mem_toFinset]
              exact List.mem_map.mpr ⟨y, hy, by simp [collapse, hyz]⟩
          · rintro (rfl | hy_all)
            · exact hc.2
            · rw [← hw_all, List.mem_toFinset, List.mem_map] at hy_all
              obtain ⟨a, ha, hac⟩ := hy_all
              by_cases haz : a = z
              · simp only [collapse, haz, ↓reduceIte] at hac
                have hx_u := hc.1
                rwa [hac] at hx_u
              · simp only [collapse, haz, ↓reduceIte] at hac
                rwa [← hac]
        · exact absurd rfl hu
      have hall_h : allVars h = S' := by
        ext y; simp only [allVars, Finset.mem_biUnion]
        exact ⟨fun ⟨u, hu, hy⟩ ↦ hw_vars u hu ▸ hy, fun hy ↦ by
          obtain ⟨u, hu⟩ := wordSupport_nonempty_iff.mpr hh_ne
          exact ⟨u, hu, hw_vars u hu ▸ hy⟩⟩
      have hsup_h : (wordSupport h).sup (fun u ↦ u.toList.length - (allVars h).card) ≤ k' := by
        refine Finset.sup_le fun u hu ↦ ?_
        have hu' := hu; rw [mem_wordSupport_iff, h_coeff] at hu'
        split_ifs at hu' with hc
        · have hle_w := Finset.le_sup (f := fun w : FreeMonoid ℕ ↦
            w.toList.length - (allVars f).card) (mem_wordSupport_iff.mpr hu')
          have hlen_c : (FreeMonoid.ofList (u.toList.map collapse)).toList.length =
              u.toList.length := by simp
          rw [hall_h, hS'_card]; rw [hlen_c] at hle_w; omega
        · exact absurd rfl hu'
      exact exists_multilinear_satisfiesPoly_of_blended k' h hsup_h hh_ne hh1 hhsat
        (fun u hu ↦ by rw [hw_vars u hu, hall_h])

/-- Every unital `PI`-algebra `A` over a field `F` satisfies a monic multilinear polynomial
identity `FreeAlgebra.multilinearPoly F c` of some degree `d ≥ 1` (with `c 1 = 1`). -/
theorem exists_monic_multilinear_satisfiesPoly_of_isPI
    (F A : Type*) [Field F] [Ring A] [Algebra F A] [Algebra.IsPI F A] :
    ∃ (d : ℕ) (_ : 1 ≤ d) (c : Equiv.Perm (Fin d) → F),
      c 1 = 1 ∧ Algebra.SatisfiesPoly F A (FreeAlgebra.multilinearPoly F c) := by
  by_cases hsub : Subsingleton A
  · exact ⟨1, le_rfl, fun _ ↦ 1, rfl, fun _ ↦ Subsingleton.elim _ 0⟩
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
  obtain ⟨f₀, hf₀_ne, hf₀_sat⟩ :=
    Algebra.isPI_iff_exists_ne_zero.mp (inferInstance : Algebra.IsPI F A)
  have hf₀1 : FreeAlgebra.wordCoeff f₀ 1 = 0 := wordCoeff_one_eq_zero_of_satisfiesPoly hf₀_sat
  obtain ⟨f₁, hf₁_ne, hf₁1, hf₁_sat, hf₁_blend⟩ :=
    exists_blended_satisfiesPoly (wordSupport f₀).card f₀ le_rfl hf₀_ne hf₀1 hf₀_sat
  obtain ⟨f₂, hf₂_ne, hf₂1, hf₂_sat, hf₂_nodup⟩ :=
    exists_multilinear_satisfiesPoly_of_blended
      ((wordSupport f₁).sup fun w ↦ w.toList.length - (allVars f₁).card)
      f₁ le_rfl hf₁_ne hf₁1 hf₁_sat hf₁_blend
  let S := allVars f₂; obtain ⟨w₀, hw₀⟩ := wordSupport_nonempty_iff.mpr hf₂_ne
  have hS_ne : S.Nonempty := by
    by_cases hnil : w₀.toList = []
    · exact absurd (show w₀ = 1 from FreeMonoid.ext hnil)
        (fun heq ↦ mem_wordSupport_iff.mp hw₀ (heq ▸ hf₂1))
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hnil
      exact ⟨x, Finset.mem_biUnion.mpr ⟨w₀, hw₀, List.mem_toFinset.mpr hx⟩⟩
  let d := S.card; have hd : 1 ≤ d := Finset.card_pos.mpr hS_ne
  classical
  let eS : ↥S ≃ Fin d := S.equivFin
  let e : ℕ → Fin d := fun x ↦ if hx : x ∈ S then eS ⟨x, hx⟩ else ⟨0, hd⟩
  have he_inj : ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → e a = e b → a = b := fun a ha b hb hab ↦ by
    simp only [e, ha, hb, ↓reduceDIte] at hab; exact congrArg Subtype.val (eS.injective hab)
  let g : FreeAlgebra F (Fin d) := FreeAlgebra.rename e f₂
  have hw_perm : ∀ w ∈ wordSupport f₂,
      ∃ σ : Equiv.Perm (Fin d), w.toList.map e = List.ofFn σ := fun w hw ↦ by
    obtain ⟨hw_set, hw_nd⟩ := hf₂_nodup w hw; have hw_sub : w.toList.toFinset = S := hw_set
    have hmap_nd : (w.toList.map e).Nodup := hw_nd.map_on fun a ha b hb ↦
      he_inj (hw_sub ▸ List.mem_toFinset.mpr ha) (hw_sub ▸ List.mem_toFinset.mpr hb)
    have hmap_len : (w.toList.map e).length = d := by
      rw [List.length_map, ← List.toFinset_card_of_nodup hw_nd, hw_sub]
    let fn : Fin d → Fin d := fun i ↦ (w.toList.map e)[i.1]'(hmap_len.symm ▸ i.2)
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective fn
      ((Fintype.bijective_iff_injective_and_card fn).mpr
        ⟨fun _ _ hab ↦ Fin.ext (hmap_nd.getElem_inj_iff.mp hab), rfl⟩)
    refine ⟨σ, List.ext_getElem (by simp [hmap_len]) fun idx h₁ h₂ ↦ ?_⟩
    rw [List.getElem_ofFn]; rfl
  have hg_mem : g ∈ unitalMultilinearSubmodule F d := by
    dsimp [g]; rw [freeAlgebra_eq_sum_wordSupport f₂, map_sum]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    obtain ⟨σ, hσ⟩ := hw_perm w hw
    have hprod : FreeAlgebra.rename e ((w.toList.map (FreeAlgebra.ι F)).prod) =
        (List.ofFn fun i : Fin d ↦ FreeAlgebra.ι F (σ i)).prod := by
      rw [map_list_prod, List.map_map]
      have hfn : (FreeAlgebra.rename e ∘ FreeAlgebra.ι F) = FreeAlgebra.ι F ∘ e :=
        funext fun y ↦ FreeAlgebra.rename_ι e y
      rw [hfn, ← List.map_map, hσ, List.map_ofFn]; rfl
    rw [map_smul, hprod]
    exact Submodule.smul_mem _ _ (unitalMultilinearSubmodule_def F d ▸ Submodule.subset_span ⟨σ,
      rfl⟩)
  have hg_ml : g = FreeAlgebra.multilinearPoly F (fun σ : Equiv.Perm (Fin d) ↦
      FreeAlgebra.wordCoeff g (FreeMonoid.ofList (List.ofFn σ))) :=
    mem_unitalMultilinearSubmodule_iff.mp hg_mem
  let c₀ : Equiv.Perm (Fin d) → F := fun σ ↦
    FreeAlgebra.wordCoeff g (FreeMonoid.ofList (List.ofFn σ))
  have hg_ne : g ≠ 0 := by
    obtain ⟨σw₀, hmap_w₀⟩ := hw_perm w₀ hw₀
    have hw₀_set : w₀.toList.toFinset = S := (hf₂_nodup w₀ hw₀).1
    have hfn : (FreeAlgebra.rename e ∘ FreeAlgebra.ι F) = FreeAlgebra.ι F ∘ e :=
      funext fun y ↦ FreeAlgebra.rename_ι e y
    have hcoeff : FreeAlgebra.wordCoeff g (FreeMonoid.ofList (List.ofFn σw₀)) =
        FreeAlgebra.wordCoeff f₂ w₀ := by
      dsimp [g]; conv_lhs => arg 1; rw [freeAlgebra_eq_sum_wordSupport f₂, map_sum]
      rw [FreeAlgebra.wordCoeff_sum, Finset.sum_eq_single w₀]
      · rw [map_smul, FreeAlgebra.wordCoeff_smul, map_list_prod, List.map_map, hfn,
          ← List.map_map, FreeAlgebra.wordCoeff_list_prod_map_ι, hmap_w₀]; simp
      · intro w hw hne
        rw [map_smul, FreeAlgebra.wordCoeff_smul, map_list_prod, List.map_map, hfn,
          ← List.map_map, FreeAlgebra.wordCoeff_list_prod_map_ι]
        have hne_map : w.toList.map e ≠ List.ofFn σw₀ := fun hmap ↦ hne <| FreeMonoid.ext <| by
          have hl : w.toList.map e = w₀.toList.map e := hmap.trans hmap_w₀.symm
          have hw_set : w.toList.toFinset = S := (hf₂_nodup w hw).1
          refine List.ext_getElem (by
            have hlen1 := congrArg List.length hl
            simp only [List.length_map] at hlen1
            exact hlen1) fun idx h₁ h₂ ↦ ?_
          have hget := List.getElem_of_eq hl (by simpa using h₁)
          simp only [List.getElem_map] at hget
          exact he_inj (hw_set ▸ List.mem_toFinset.mpr (List.getElem_mem h₁))
            (hw₀_set ▸ List.mem_toFinset.mpr (List.getElem_mem h₂)) hget
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_map.symm, smul_zero]
      · intro h0; exact absurd hw₀ h0
    intro hg0; rw [hg0, FreeAlgebra.wordCoeff_zero] at hcoeff
    exact mem_wordSupport_iff.mp hw₀ hcoeff.symm
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    dsimp only [c₀] at h0; rw [h0, FreeAlgebra.multilinearPoly_def] at hg_ml
    exact hg_ne (by simpa using hg_ml)
  obtain ⟨σ₀, hσ₀⟩ := Function.ne_iff.mp hc₀_ne
  let c : Equiv.Perm (Fin d) → F := fun τ ↦ (c₀ σ₀)⁻¹ * c₀ (σ₀ * τ)
  refine ⟨d, hd, c, by simp [c, inv_mul_cancel₀ hσ₀], ?_⟩
  have hc_eq : FreeAlgebra.multilinearPoly F c =
      (c₀ σ₀)⁻¹ • FreeAlgebra.rename (σ₀.symm : Fin d → Fin d) g := by
    rw [hg_ml]
    change FreeAlgebra.multilinearPoly F c =
      (c₀ σ₀)⁻¹ • FreeAlgebra.rename (σ₀.symm : Fin d → Fin d) (FreeAlgebra.multilinearPoly F c₀)
    simp only [FreeAlgebra.multilinearPoly_def, map_sum, map_smul, map_list_prod,
      List.map_ofFn, Function.comp_def, FreeAlgebra.rename_ι, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft σ₀) _ _ fun τ ↦ ?_
    dsimp only [c, Equiv.coe_mulLeft]; rw [smul_smul]; congr 2
    ext1 i; simp
  rw [hc_eq]; exact ((hf₂_sat.rename e).rename (σ₀.symm : Fin d → Fin d)).smul _

end Multilinearization

/-! ### 3. Separating witnesses -/

section Witnesses

-- Concrete codimension and non-PI witnesses over `ℚ`: `unitalCodim ℚ ℚ 0 = 1`,
-- `unitalCodim ℚ ℚ 2 = 1`, `NonUnitalAlgebra.codim ℚ (NonUnitalFreeAlgebra ℚ ℕ) 2 = 2`,
-- and `FreeAlgebra ℚ ℕ` is not a PI-algebra.
example :
    unitalCodim ℚ ℚ 0 = 1 ∧
      unitalCodim ℚ ℚ 2 = 1 ∧
      NonUnitalAlgebra.codim ℚ (NonUnitalFreeAlgebra ℚ ℕ) 2 = 2 ∧
      ¬ Algebra.IsPI ℚ (FreeAlgebra ℚ ℕ) :=
  ⟨unitalCodim_zero ℚ ℚ,
   (unitalCodim_eq_codim ℚ ℚ (by decide)).trans (NonUnitalAlgebra.codim_rat_eq_one (by decide)),
   NonUnitalAlgebra.codim_nonUnitalFreeAlgebra_eq_factorial ℚ (by decide),
   Algebra.not_isPI_freeAlgebra_nat⟩

end Witnesses

end PaperLib.RingTheory.PolynomialIdentity

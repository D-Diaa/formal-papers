module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Idempotents
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RingTheory.GlobalDimension.Semiprimary
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DualNumber
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.RingTheory.Idempotents.Simple.Basic
import TauCeti.RingTheory.Morita.GlobalDimension

/-!
# Global Dimension via Simple Modules and Minimal Projective Resolutions

This module develops simple-module and minimal-resolution characterizations of projective dimension
and global dimension over semiprimary and left Artinian rings, building on `Mathlib` and `TauCeti`:

1. **Simple-module transfer across surjective ring homomorphisms**: over arbitrary (not necessarily
   commutative) rings, module simplicity is preserved and reflected by restriction of scalars along
   any surjective ring homomorphism (`PaperLib.RingHom.isSimpleModule_iff_of_surjective`,
   `PaperLib.RingHom.isSimpleModule_restrictScalars_iff`,
   `PaperLib.Module.IsTorsionBySet.isSimpleModule_iff`).
2. **Simple-module formula for global dimension of semiprimary rings**: after establishing finite
   direct-product bounds for projective dimension
   (`PaperLib.GlobalDimension.hasProjectiveDimensionLT_pi`,
   `PaperLib.GlobalDimension.projectiveDimension_pi`), we combine Auslander's theorem
   (`TauCeti.globalDimension_eq_projectiveDimension_quotient_jacobson`) with primitive orthogonal
   idempotent decomposition of `A ⧸ Ring.jacobson A` to show that for any semiprimary ring `A`,
   `globalDimension.{v} A = ⨆ (S : ModuleCat.{v} A) (_ : IsSimpleModule A S), projectiveDimension S`
   (`PaperLib.GlobalDimension.globalDimension_eq_iSup_isSimpleModule`).
3. **Simple heads over left Artinian rings**: given a complete family `e : ι → A` of primitive
   orthogonal idempotents in a left Artinian ring `A`, every simple `A`-module is isomorphic to a
   head `(Ideal.span {e i} : Ideal A) ⧸ Ring.jacobson A • ⊤`
   (`PaperLib.GlobalDimension.exists_linearEquiv_head_of_isSimpleModule`), and
   `globalDimension.{v} A` equals the supremum of the projective dimensions of these finitely many
   simple heads (`PaperLib.GlobalDimension.globalDimension_eq_iSup_simpleHead`), including the
   empty-index subsingleton case.
4. **Minimal projective resolutions over semiprimary rings**: any surjection from a projective
   module whose kernel lies in `J • ⊤` is a projective cover
   (`PaperLib.GlobalDimension.isProjectiveCover_of_ker_le_jacobson`); along a minimal projective
   resolution `⋯ → F₁ → F₀ → M → 0`, vanishing propagates upward
   (`PaperLib.GlobalDimension.subsingleton_succ_of_subsingleton_of_minimal`,
   `PaperLib.GlobalDimension.subsingleton_of_le_of_minimal`), bounded projective dimension is
   detected by the vanishing of `F (n + 1)`
   (`PaperLib.GlobalDimension.hasProjectiveDimensionLE_iff_subsingleton_of_minimal`),
   and the exact projective dimension equals the supremum of nontrivial degrees
   (`PaperLib.GlobalDimension.projectiveDimension_eq_iSup_of_minimal`,
   `PaperLib.GlobalDimension.projectiveDimension_eq_top_iff_of_minimal`).
5. **Concrete nontrivial witnesses**: for any field `k`, `k × k` has global dimension `0` via its
   two primitive orthogonal idempotents (`PaperLib.GlobalDimension.globalDimension_prod_field`),
   `Fin 0 → k` has global dimension `⊥` (`PaperLib.GlobalDimension.globalDimension_fin_zero`), and
   the dual numbers `DualNumber k` and `k[X] ⧸ Ideal.span {Polynomial.X ^ 2}` have global dimension
   `⊤` via an explicit periodic minimal projective resolution of the residue field
   (`PaperLib.GlobalDimension.projectiveDimension_residue_dualNumber`,
   `PaperLib.GlobalDimension.globalDimension_dualNumber`,
   `PaperLib.GlobalDimension.globalDimension_quotient_X_sq`).

## Main results

- `PaperLib.RingHom.isSimpleModule_iff_of_surjective`,
  `PaperLib.RingHom.isSimpleModule_restrictScalars_iff`,
  `PaperLib.Module.IsTorsionBySet.isSimpleModule_iff`: transfer of `IsSimpleModule` across
  surjective ring homomorphisms and ideal quotients.
- `PaperLib.GlobalDimension.hasProjectiveDimensionLT_pi`,
  `PaperLib.GlobalDimension.projectiveDimension_pi`,
  `PaperLib.GlobalDimension.globalDimension_eq_iSup_isSimpleModule`: finite-product projective
  dimension formula and simple-module characterization of global dimension over semiprimary rings.
- `PaperLib.GlobalDimension.exists_linearEquiv_head_of_isSimpleModule`,
  `PaperLib.GlobalDimension.globalDimension_eq_iSup_simpleHead`: simple-head classification and
  finite-supremum global dimension formula for left Artinian rings.
- `PaperLib.GlobalDimension.isProjectiveCover_of_ker_le_jacobson`,
  `PaperLib.GlobalDimension.subsingleton_succ_of_subsingleton_of_minimal`,
  `PaperLib.GlobalDimension.subsingleton_of_le_of_minimal`,
  `PaperLib.GlobalDimension.hasProjectiveDimensionLE_iff_subsingleton_of_minimal`,
  `PaperLib.GlobalDimension.projectiveDimension_eq_iSup_of_minimal`,
  `PaperLib.GlobalDimension.projectiveDimension_eq_top_iff_of_minimal`: projective-cover and
  projective-dimension theory of minimal projective resolutions over semiprimary rings.
- `PaperLib.GlobalDimension.globalDimension_prod_field`,
  `PaperLib.GlobalDimension.globalDimension_fin_zero`,
  `PaperLib.GlobalDimension.projectiveDimension_residue_dualNumber`,
  `PaperLib.GlobalDimension.globalDimension_dualNumber`,
  `PaperLib.GlobalDimension.globalDimension_quotient_X_sq`: concrete witnesses with global
  dimensions `0`, `⊥`, and `⊤`.

## References

- M. Auslander, *On the Dimension of Modules and Algebras (III): Global Dimension*,
  Nagoya Math. J. **9** (1955), 67–77. DOI: `10.1017/s0027763000023291`.
- S. Eilenberg, *Homological Dimension and Syzygies*, Ann. of Math. **64** (1956), 328–336.
  DOI: `10.2307/1969977`.
- H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton University Press, 1956.
- T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Springer, 2001.
  DOI: `10.1007/978-1-4419-8616-0`.
- C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, AMS, 2013.
  ISBN: `978-0-8218-9132-2`.
-/

public section

open CategoryTheory TauCeti

open scoped DirectSum Pointwise

namespace PaperLib

universe u u₁ u₂ v w

/-! ### 1. Simple-module transfer across surjective ring homomorphisms -/

section SurjectiveTransfer

/-- Transfer of module simplicity along a surjective ring homomorphism `f : R →+* S` when the
`R`-action on `M` is restriction of scalars along `f`. -/
theorem RingHom.isSimpleModule_iff_of_surjective {R : Type u₁} {S : Type u₂}
    [Ring R] [Ring S] {M : Type v} [AddCommGroup M] [Module R M] [Module S M]
    (f : R →+* S) (hf : Function.Surjective f) (hsmul : ∀ (r : R) (m : M), r • m = f r • m) :
    IsSimpleModule R M ↔ IsSimpleModule S M := by
  have : RingHomSurjective f := ⟨hf⟩
  let l : M →ₛₗ[f] M :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ hsmul r m }
  exact l.isSimpleModule_iff_of_bijective Function.bijective_id

/-- Restriction of scalars along a surjective ring homomorphism preserves and reflects
simplicity of modules. -/
theorem RingHom.isSimpleModule_restrictScalars_iff {R : Type u₁} {S : Type u₂}
    [Ring R] [Ring S] (f : R →+* S) (hf : Function.Surjective f) (M : ModuleCat.{v} S) :
    IsSimpleModule R ((ModuleCat.restrictScalars f).obj M) ↔ IsSimpleModule S M :=
  PaperLib.RingHom.isSimpleModule_iff_of_surjective f hf
    (fun r m ↦ ModuleCat.restrictScalars.smul_def f r m)

/-- An `R`-module annihilated by a two-sided ideal `I` is simple over `R ⧸ I` if and only if it is
simple over `R`. -/
theorem Module.IsTorsionBySet.isSimpleModule_iff {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] {I : Ideal R} [I.IsTwoSided]
    (hM : _root_.Module.IsTorsionBySet R M I) :
    let _ := hM.module
    IsSimpleModule (R ⧸ I) M ↔ IsSimpleModule R M := by
  let _ := hM.module
  exact (PaperLib.RingHom.isSimpleModule_iff_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective fun _ _ ↦ rfl).symm

end SurjectiveTransfer

namespace GlobalDimension

/-! ### 2. Finite products and global dimension over semiprimary rings -/

section SemiprimarySimple

private theorem hasProjectiveDimensionLT_pi_fin {A : Type u} [Ring A] :
    ∀ (n : ℕ) (Z : Fin n → ModuleCat.{v} A) (k : ℕ),
      (∀ i, HasProjectiveDimensionLT (Z i) k) →
        HasProjectiveDimensionLT (ModuleCat.of A (∀ i : Fin n, Z i)) k
  | 0, Z, k, _ => by
    have hz : Limits.IsZero (ModuleCat.of A (∀ i : Fin 0, Z i)) :=
      (ModuleCat.isZero_iff_subsingleton).mpr inferInstance
    have := hz.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 k (Nat.zero_le k)
  | n + 1, Z, k, hZ => by
    have h0 : HasProjectiveDimensionLT (Z 0) k := hZ 0
    have htail : HasProjectiveDimensionLT (ModuleCat.of A (∀ i : Fin n, Z i.succ)) k :=
      hasProjectiveDimensionLT_pi_fin n (fun i ↦ Z i.succ) k fun i ↦ hZ i.succ
    let e : (Z 0 × ∀ i : Fin n, Z i.succ) ≃ₗ[A] (∀ i : Fin (n + 1), Z i) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨a, g⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by simp)
        right_inv := fun f ↦ funext (Fin.cases (Fin.cons_zero _ _) fun _ ↦ Fin.cons_succ _ _ _)
        map_add' := fun p q ↦ funext (Fin.cases
          (by simp only [Prod.fst_add, Fin.cons_zero, Pi.add_apply])
          fun i ↦ by simp only [Prod.snd_add, Fin.cons_succ, Pi.add_apply])
        map_smul' := fun r p ↦ funext (Fin.cases
          (by simp only [Prod.smul_fst, Fin.cons_zero, Pi.smul_apply, RingHom.id_apply])
          fun i ↦ by simp only [Prod.smul_snd, Fin.cons_succ, Pi.smul_apply, RingHom.id_apply]) }
    have hprod : HasProjectiveDimensionLT (ModuleCat.of A (Z 0 × ∀ i : Fin n, Z i.succ)) k :=
      hasProjectiveDimensionLT_of_iso
        (ModuleCat.biprodIsoProd (Z 0) (ModuleCat.of A (∀ i : Fin n, Z i.succ))) k
    exact hasProjectiveDimensionLT_of_iso e.toModuleIso k

/-- A finite product of `A`-modules of projective dimension `< k` has projective dimension `< k`.
-/
theorem hasProjectiveDimensionLT_pi {A : Type u} [Ring A] {ι : Type w} [Finite ι]
    (Z : ι → ModuleCat.{max w v} A) (k : ℕ) [hZ : ∀ i, HasProjectiveDimensionLT (Z i) k] :
    HasProjectiveDimensionLT (ModuleCat.of A (∀ i : ι, Z i)) k := by
  classical
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  have hfin : HasProjectiveDimensionLT (ModuleCat.of A (∀ j : Fin n, Z (σ.symm j))) k :=
    hasProjectiveDimensionLT_pi_fin n (fun j ↦ Z (σ.symm j)) k fun j ↦ hZ (σ.symm j)
  let e : (∀ j : Fin n, Z (σ.symm j)) ≃ₗ[A] (∀ i : ι, Z i) :=
    (LinearEquiv.piCongrLeft' A (fun i ↦ Z i) σ).symm
  exact hasProjectiveDimensionLT_of_iso e.toModuleIso k

/-- The projective dimension of a finite product of `A`-modules equals the supremum of the
projective dimensions of the factors. -/
theorem projectiveDimension_pi {A : Type u} [Ring A] {ι : Type w} [Finite ι]
    (Z : ι → ModuleCat.{max w v} A) :
    projectiveDimension (ModuleCat.of A (∀ i : ι, Z i)) = ⨆ i : ι, projectiveDimension (Z i) := by
  classical
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · induction hd : (⨆ i : ι, projectiveDimension (Z i)) using WithBot.recBotCoe with
    | bot =>
      have hzero : ∀ i : ι, Limits.IsZero (Z i) := fun i ↦
        (projectiveDimension_eq_bot_iff (Z i)).mp (iSup_eq_bot.mp hd i)
      have hsub : ∀ i : ι, Subsingleton (Z i) := fun i ↦
        (ModuleCat.isZero_iff_subsingleton).mp (hzero i)
      exact ((projectiveDimension_eq_bot_iff _).mpr
        ((ModuleCat.isZero_iff_subsingleton).mpr Pi.instSubsingleton)).le
    | coe e =>
      induction e with
      | top => exact le_top
      | coe k =>
        have hcast : ((k : ℕ∞) : WithBot ℕ∞) = (k : WithBot ℕ∞) := rfl
        rw [hcast, projectiveDimension_le_iff]
        have hlt : ∀ i : ι, HasProjectiveDimensionLT (Z i) (k + 1) := fun i ↦
          (projectiveDimension_le_iff (Z i) k).mp ((le_iSup _ i).trans_eq (hd.trans hcast))
        exact hasProjectiveDimensionLT_pi Z (k + 1)
  · refine Retract.projectiveDimension_le
      { i := ModuleCat.ofHom (LinearMap.single A (fun j ↦ Z j) i)
        r := ModuleCat.ofHom (LinearMap.proj i)
        retract := by ext x; simp }

/-- **Simple-module formula for global dimension of a semiprimary ring**: over any semiprimary
ring `A`, the global dimension equals the supremum of the projective dimensions of all simple
`A`-modules. -/
theorem globalDimension_eq_iSup_isSimpleModule (A : Type u) [Ring A] [IsSemiprimaryRing A]
    [Small.{v} A] :
    globalDimension.{v} A =
      ⨆ (S : ModuleCat.{v} A) (_ : IsSimpleModule A S), projectiveDimension S := by
  refine le_antisymm ?_ (iSup₂_le fun S _ ↦ ModuleCat.projectiveDimension_le_globalDimension S)
  set J := Ring.jacobson A
  set Q := A ⧸ J
  let π : A →+* Q := Ideal.Quotient.mk J
  obtain ⟨n, e, he, hprim⟩ :=
    exists_completeOrthogonalIdempotents_isPrimitiveIdempotent (A := Q)
  let I : Fin n → Ideal Q := fun i ↦ Ideal.span {e i}
  have hsimpleQ (i : Fin n) : IsSimpleModule Q (I i) :=
    (isPrimitiveIdempotent_iff_isSimpleModule (he.idem i)).mp (hprim i)
  let M : Fin n → ModuleCat.{u} A := fun i ↦
    (ModuleCat.restrictScalars.{u} π).obj (ModuleCat.of Q (I i))
  have hsimpleM (i : Fin n) : IsSimpleModule A (M i) :=
    (PaperLib.RingHom.isSimpleModule_restrictScalars_iff π Ideal.Quotient.mk_surjective _).mpr
      (hsimpleQ i)
  have hsmallQ : Small.{v} Q := small_of_surjective Ideal.Quotient.mk_surjective
  have hsmallM (i : Fin n) : Small.{v} (M i) :=
    small_of_injective (f := fun x : I i ↦ (x : Q)) Subtype.coe_injective
  let S : Fin n → ModuleCat.{v} A := fun i ↦ ModuleCat.of A (Shrink.{v} (M i))
  have hsimpleS (i : Fin n) : IsSimpleModule A (S i) :=
    (Shrink.linearEquiv.{v} A (M i)).isSimpleModule_iff.mpr (hsimpleM i)
  let eDS : (⨁ i : Fin n, I i) ≃ₗ[Q] Q :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap I) he.isInternal_span_singleton
  let ePi : (⨁ i : Fin n, I i) ≃ₗ[Q] (∀ i : Fin n, I i) :=
    DirectSum.linearEquivFunOnFintype Q (Fin n) (fun i ↦ I i)
  let eQ : Q ≃ₗ[Q] (∀ i : Fin n, I i) := eDS.symm.trans ePi
  let eA : Q ≃ₗ[A] (∀ i : Fin n, M i) :=
    { toFun := fun q i ↦ eQ q i
      invFun := fun f ↦ eQ.symm f
      left_inv := fun q ↦ eQ.left_inv q
      right_inv := fun f ↦ eQ.right_inv f
      map_add' := fun q₁ q₂ ↦ funext fun i ↦ congrFun (eQ.map_add q₁ q₂) i
      map_smul' := fun a q ↦ funext fun i ↦ by
        have hsmul : a • q = π a • q := by
          induction q using Submodule.Quotient.induction_on
          rfl
        rw [hsmul, eQ.map_smul]
        exact (ModuleCat.restrictScalars.smul_def π a (M := ModuleCat.of Q (I i)) (eQ q i)).symm }
  let eShrink : Shrink.{v} Q ≃ₗ[A] (∀ i : Fin n, S i) :=
    (Shrink.linearEquiv.{v} A Q).trans
      (eA.trans (LinearEquiv.piCongrRight fun i ↦ (Shrink.linearEquiv.{v} A (M i)).symm))
  have hpd : globalDimension.{v} A = projectiveDimension (ModuleCat.of A (∀ i : Fin n, S i)) := by
    rw [globalDimension_eq_projectiveDimension_quotient_jacobson,
      ModuleCat.projectiveDimension_eq_of_linearEquiv
        (M := ModuleCat.of A (Shrink.{v} Q)) (N := ModuleCat.of A (∀ i : Fin n, S i)) eShrink]
  rw [hpd, projectiveDimension_pi]
  exact iSup_le fun i ↦ le_iSup₂_of_le (S i) (hsimpleS i) le_rfl

end SemiprimarySimple

/-! ### 3. Simple heads and global dimension for left Artinian rings -/

section ArtinianHeads

/-- Every simple module `S` over a left Artinian ring `A` equipped with a complete family
`e : ι → A` of primitive orthogonal idempotents is `A`-linearly isomorphic to the simple head
`(Ideal.span {e i} : Ideal A) ⧸ Ring.jacobson A • ⊤` for some `i : ι`. -/
theorem exists_linearEquiv_head_of_isSimpleModule {A : Type u} [Ring A] [IsArtinianRing A]
    {ι : Type*} [Fintype ι] {e : ι → A} (he : CompleteOrthogonalIdempotents e)
    (hprim : ∀ i, IsPrimitiveIdempotent (e i))
    (S : Type v) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    ∃ i : ι, Nonempty (S ≃ₗ[A] ((Ideal.span {e i} : Ideal A) ⧸
      Ring.jacobson A • (⊤ : Submodule A (Ideal.span {e i} : Ideal A)))) := by
  have := IsSimpleModule.nontrivial A S
  obtain ⟨i, f, hcov⟩ := he.exists_isProjectiveCover_of_isSimpleModule hprim S
  have := (hprim i).isSimpleModule_quotient_jacobson_smul_top
  have hker := ker_eq_jacobson_smul_top_of_ne_zero (LinearMap.ne_zero_of_surjective hcov.surjective)
  exact ⟨i, ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (f.quotKerEquivOfSurjective hcov.surjective)).symm⟩⟩

/-- **Simple-head formula for global dimension of a left Artinian ring**: given a complete family
`e : ι → A` of primitive orthogonal idempotents, `globalDimension.{v} A` equals the supremum of
the projective dimensions of the simple heads `(Ideal.span {e i} : Ideal A) ⧸ Ring.jacobson A • ⊤`
over `i : ι` (both sides equal `⊥` when `ι` is empty). -/
theorem globalDimension_eq_iSup_simpleHead {A : Type u} [Ring A] [IsArtinianRing A] [Small.{v} A]
    {ι : Type*} [Fintype ι] {e : ι → A} (he : CompleteOrthogonalIdempotents e)
    (hprim : ∀ i, IsPrimitiveIdempotent (e i)) :
    globalDimension.{v} A = ⨆ i : ι, projectiveDimension (ModuleCat.of A (Shrink.{v}
      ((Ideal.span {e i} : Ideal A) ⧸
        Ring.jacobson A • (⊤ : Submodule A (Ideal.span {e i} : Ideal A))))) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · rw [globalDimension_eq_iSup_isSimpleModule A]
    refine iSup₂_le fun S hS ↦ ?_
    obtain ⟨i, ⟨φ⟩⟩ := exists_linearEquiv_head_of_isSimpleModule he hprim S
    let ψ := φ.trans (Shrink.linearEquiv.{v} A _).symm
    rw [ModuleCat.projectiveDimension_eq_of_linearEquiv (M := ModuleCat.of A S)
      (N := ModuleCat.of A (Shrink.{v} ((Ideal.span {e i} : Ideal A) ⧸
        Ring.jacobson A • (⊤ : Submodule A (Ideal.span {e i} : Ideal A))))) ψ]
    exact le_iSup (fun j : ι ↦ projectiveDimension (ModuleCat.of A (Shrink.{v}
      ((Ideal.span {e j} : Ideal A) ⧸
        Ring.jacobson A • (⊤ : Submodule A (Ideal.span {e j} : Ideal A)))))) i
  · exact ModuleCat.projectiveDimension_le_globalDimension _

end ArtinianHeads

/-! ### 4. Minimal projective resolutions over semiprimary rings -/

section MinimalResolution

/-- Over a semiprimary ring `A`, any surjection from a projective module `P` whose kernel is
contained in `Ring.jacobson A • ⊤` is a projective cover. -/
theorem isProjectiveCover_of_ker_le_jacobson {A : Type u} [Ring A] [IsSemiprimaryRing A]
    {P : Type v} [AddCommGroup P] [Module A P] [Module.Projective A P]
    {M : Type w} [AddCommGroup M] [Module A M] {f : P →ₗ[A] M}
    (hf : Function.Surjective f) (hker : LinearMap.ker f ≤ Ring.jacobson A • (⊤ : Submodule A P)) :
    IsProjectiveCover f where
  projective := inferInstance
  surjective := hf
  isSuperfluous_ker :=
    (isSuperfluous_smul_top_of_isNilpotent IsSemiprimaryRing.isNilpotent).mono hker

/-- Along a minimal resolution over a semiprimary ring, if `F k` is subsingleton then `F (k + 1)`
is subsingleton. -/
theorem subsingleton_succ_of_subsingleton_of_minimal {A : Type u} [Ring A] [IsSemiprimaryRing A]
    {F : ℕ → Type v} [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)]
    {d : ∀ i, F (i + 1) →ₗ[A] F i}
    (hdmin : ∀ i, LinearMap.ker (d i) ≤ Ring.jacobson A • (⊤ : Submodule A (F (i + 1))))
    {k : ℕ} (hk : Subsingleton (F k)) : Subsingleton (F (k + 1)) := by
  have hker : LinearMap.ker (d k) = ⊤ := eq_top_iff.mpr fun x _ ↦ Subsingleton.elim (d k x) 0
  have htop : Ring.jacobson A • (⊤ : Submodule A (F (k + 1))) = ⊤ :=
    eq_top_iff.mpr (hker.symm.le.trans (hdmin k))
  have hsup : IsSuperfluous (⊤ : Submodule A (F (k + 1))) :=
    htop ▸ isSuperfluous_smul_top_of_isNilpotent IsSemiprimaryRing.isNilpotent
  exact isSuperfluous_top_iff.mp hsup

/-- Along a minimal resolution over a semiprimary ring, if `F k` is subsingleton then `F m` is
subsingleton for all `m ≥ k`. -/
theorem subsingleton_of_le_of_minimal {A : Type u} [Ring A] [IsSemiprimaryRing A]
    {F : ℕ → Type v} [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)]
    {d : ∀ i, F (i + 1) →ₗ[A] F i}
    (hdmin : ∀ i, LinearMap.ker (d i) ≤ Ring.jacobson A • (⊤ : Submodule A (F (i + 1))))
    {k m : ℕ} (hk : Subsingleton (F k)) (hkm : k ≤ m) : Subsingleton (F m) := by
  induction m, hkm using Nat.le_induction with
  | base => exact hk
  | succ _ _ ih => exact subsingleton_succ_of_subsingleton_of_minimal hdmin ih

private theorem projective_cat_iff_subsingleton_of_cover_exact {A : Type u} [Ring A]
    [IsSemiprimaryRing A] {P Q N : Type v} [AddCommGroup P] [Module A P] [Module.Projective A P]
    [AddCommGroup Q] [Module A Q] [AddCommGroup N] [Module A N]
    {g : P →ₗ[A] N} {f : Q →ₗ[A] P} (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (hgmin : LinearMap.ker g ≤ Ring.jacobson A • (⊤ : Submodule A P))
    (hfmin : LinearMap.ker f ≤ Ring.jacobson A • (⊤ : Submodule A Q)) :
    Projective (ModuleCat.of A N) ↔ Subsingleton Q := by
  constructor
  · intro _
    have : Epi (ModuleCat.ofHom g) := (ModuleCat.epi_iff_surjective _).mpr hg
    let s : ModuleCat.of A N ⟶ ModuleCat.of A P :=
      Projective.factorThru (𝟙 (ModuleCat.of A N)) (ModuleCat.ofHom g)
    have hscomp : g ∘ₗ s.hom = LinearMap.id := by
      change (ModuleCat.ofHom g).hom ∘ₗ s.hom = LinearMap.id
      rw [← ModuleCat.hom_comp, Projective.factorThru_comp]
      rfl
    have hcov : IsProjectiveCover g := isProjectiveCover_of_ker_le_jacobson hg hgmin
    have hssurj : Function.Surjective s.hom :=
      hcov.isSuperfluous_ker.surjective_of_surjective_comp
        (by rw [hscomp]; exact Function.surjective_id)
    have hker_g : LinearMap.ker g = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      obtain ⟨u, rfl⟩ := hssurj x
      obtain ⟨v, rfl⟩ := hssurj y
      have huv : u = v := by
        simpa [← LinearMap.comp_apply, hscomp] using hxy
      rw [huv]
    have hrange_f : LinearMap.range f = ⊥ := hfg.trans hker_g
    have hker_f : LinearMap.ker f = ⊤ := eq_top_iff.mpr fun q _ ↦ by
      rw [LinearMap.mem_ker, ← Submodule.mem_bot A, ← hrange_f]
      exact LinearMap.mem_range_self f q
    have htop : Ring.jacobson A • (⊤ : Submodule A Q) = ⊤ :=
      eq_top_iff.mpr (hker_f.symm.le.trans hfmin)
    exact isSuperfluous_top_iff.mp
      (htop ▸ isSuperfluous_smul_top_of_isNilpotent IsSemiprimaryRing.isNilpotent)
  · intro _
    have hrange_f : LinearMap.range f = ⊥ := eq_bot_iff.mpr fun x ⟨q, hq⟩ ↦ by
      rw [Submodule.mem_bot, ← hq, Subsingleton.elim q 0, map_zero]
    have hinj : Function.Injective g := LinearMap.ker_eq_bot.mp (hfg.symm.trans hrange_f)
    have : Module.Projective A N :=
      Module.Projective.of_equiv (LinearEquiv.ofBijective g ⟨hinj, hg⟩)
    exact ModuleCat.projective_of_categoryTheory_projective _

/-- **Detection of projective dimension along a minimal projective resolution**: over a semiprimary
ring `A`, a module `M` has projective dimension at most `n` if and only if the `(n + 1)`-st term of
a minimal projective resolution vanishes. -/
theorem hasProjectiveDimensionLE_iff_subsingleton_of_minimal {A : Type u} [Ring A]
    [IsSemiprimaryRing A] {F : ℕ → Type v} [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)]
    [∀ i, Module.Projective A (F i)] {M : Type v} [AddCommGroup M] [Module A M]
    {ε : F 0 →ₗ[A] M} {d : ∀ i, F (i + 1) →ₗ[A] F i} (hε : Function.Surjective ε)
    (h₀ : LinearMap.range (d 0) = LinearMap.ker ε)
    (hd : ∀ i, LinearMap.range (d (i + 1)) = LinearMap.ker (d i))
    (hεmin : LinearMap.ker ε ≤ Ring.jacobson A • (⊤ : Submodule A (F 0)))
    (hdmin : ∀ i, LinearMap.ker (d i) ≤ Ring.jacobson A • (⊤ : Submodule A (F (i + 1))))
    (n : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of A M) n ↔ Subsingleton (F (n + 1)) := by
  cases n with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero]
    exact projective_cat_iff_subsingleton_of_cover_exact hε h₀ hεmin (hdmin 0)
  | succ k =>
    rw [← projective_range_iff_hasProjectiveDimensionLE k hε (LinearMap.exact_iff.mpr h₀.symm)
      (fun i ↦ LinearMap.exact_iff.mpr (hd i).symm)]
    let q : F (k + 1) →ₗ[A] LinearMap.range (d k) := (d k).rangeRestrict
    have hq : Function.Surjective q := LinearMap.surjective_rangeRestrict (d k)
    have hqker : LinearMap.ker q = LinearMap.ker (d k) := LinearMap.ker_rangeRestrict (d k)
    have hcov_iff := projective_cat_iff_subsingleton_of_cover_exact hq
      ((hd k).trans hqker.symm) (hqker.le.trans (hdmin k)) (hdmin (k + 1))
    constructor
    · intro _
      exact hcov_iff.mp (ModuleCat.projective_of_categoryTheory_projective _)
    · intro hsub
      have hrange_f : LinearMap.range (d (k + 1)) = ⊥ := eq_bot_iff.mpr fun x ⟨y, hy⟩ ↦ by
        rw [Submodule.mem_bot, ← hy, Subsingleton.elim y 0, map_zero]
      have hinj : Function.Injective q :=
        LinearMap.ker_eq_bot.mp (hqker.trans ((hd k).symm.trans hrange_f))
      exact Module.Projective.of_equiv (LinearEquiv.ofBijective q ⟨hinj, hq⟩)

/-- **Exact projective dimension from a minimal projective resolution**: for a nontrivial module `M`
over a semiprimary ring `A` with a minimal projective resolution `F`, the projective dimension of
`M` equals the supremum of all degrees `k` where `F k` is nontrivial. -/
theorem projectiveDimension_eq_iSup_of_minimal {A : Type u} [Ring A] [IsSemiprimaryRing A]
    {F : ℕ → Type v} [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)]
    [∀ i, Module.Projective A (F i)] {M : Type v} [AddCommGroup M] [Module A M]
    [Nontrivial M] {ε : F 0 →ₗ[A] M} {d : ∀ i, F (i + 1) →ₗ[A] F i}
    (hε : Function.Surjective ε) (h₀ : LinearMap.range (d 0) = LinearMap.ker ε)
    (hd : ∀ i, LinearMap.range (d (i + 1)) = LinearMap.ker (d i))
    (hεmin : LinearMap.ker ε ≤ Ring.jacobson A • (⊤ : Submodule A (F 0)))
    (hdmin : ∀ i, LinearMap.ker (d i) ≤ Ring.jacobson A • (⊤ : Submodule A (F (i + 1)))) :
    projectiveDimension (ModuleCat.of A M) =
      ((⨆ (k : ℕ) (_ : Nontrivial (F k)), (k : ℕ∞) : ℕ∞) : WithBot ℕ∞) := by
  refine eq_of_forall_ge_iff fun b ↦ ?_
  induction b using WithBot.recBotCoe with
  | bot =>
    have hM : ¬ Limits.IsZero (ModuleCat.of A M) := by
      rw [ModuleCat.isZero_iff_subsingleton]
      exact not_subsingleton M
    simp only [le_bot_iff, projectiveDimension_eq_bot_iff, hM, false_iff]
    exact WithBot.coe_ne_bot
  | coe c =>
    induction c with
    | top => simp
    | coe n =>
      have hcast : ((n : ℕ∞) : WithBot ℕ∞) = (n : WithBot ℕ∞) := rfl
      rw [hcast, projectiveDimension_le_iff,
        hasProjectiveDimensionLE_iff_subsingleton_of_minimal hε h₀ hd hεmin hdmin n]
      have hcast2 : (n : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := rfl
      rw [hcast2, WithBot.coe_le_coe]
      simp only [iSup_le_iff, Nat.cast_le]
      constructor
      · intro hsub k hnt
        by_contra! hnk
        exact absurd (subsingleton_of_le_of_minimal hdmin hsub hnk) (not_subsingleton _)
      · intro hle
        by_contra hns
        have hnt : Nontrivial (F (n + 1)) := not_subsingleton_iff_nontrivial.mp hns
        exact absurd (hle (n + 1) hnt) (by omega)

/-- **Infinite projective dimension criterion**: along a minimal projective resolution `F` of `M`
over a semiprimary ring `A`, `M` has infinite projective dimension (`⊤`) if and only if every term
`F k` is nontrivial. -/
theorem projectiveDimension_eq_top_iff_of_minimal {A : Type u} [Ring A] [IsSemiprimaryRing A]
    {F : ℕ → Type v} [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)]
    [∀ i, Module.Projective A (F i)] {M : Type v} [AddCommGroup M] [Module A M]
    {ε : F 0 →ₗ[A] M} {d : ∀ i, F (i + 1) →ₗ[A] F i} (hε : Function.Surjective ε)
    (h₀ : LinearMap.range (d 0) = LinearMap.ker ε)
    (hd : ∀ i, LinearMap.range (d (i + 1)) = LinearMap.ker (d i))
    (hεmin : LinearMap.ker ε ≤ Ring.jacobson A • (⊤ : Submodule A (F 0)))
    (hdmin : ∀ i, LinearMap.ker (d i) ≤ Ring.jacobson A • (⊤ : Submodule A (F (i + 1)))) :
    projectiveDimension (ModuleCat.of A M) = ⊤ ↔ ∀ k : ℕ, Nontrivial (F k) := by
  rw [← not_iff_not, ← ne_eq]
  simp only [not_forall, projectiveDimension_ne_top_iff,
    hasProjectiveDimensionLE_iff_subsingleton_of_minimal hε h₀ hd hεmin hdmin,
    not_nontrivial_iff_subsingleton]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, hn⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  cases k with
  | zero => exact ⟨0, subsingleton_succ_of_subsingleton_of_minimal hdmin hk⟩
  | succ n => exact ⟨n, hk⟩

end MinimalResolution

/-! ### 5. Concrete nontrivial witnesses -/

section Witnesses

open Polynomial

/-- Concrete witness: for any field `k`, the product ring `k × k` has global dimension `0`,
verified via its two primitive orthogonal idempotents `(1, 0)` and `(0, 1)`. -/
theorem globalDimension_prod_field (k : Type u) [Field k] [Small.{v} k] :
    globalDimension.{v} (k × k) = 0 := by
  let e : Bool → k × k := fun b ↦ if b then (1, 0) else (0, 1)
  have he : CompleteOrthogonalIdempotents e :=
    { idem := fun b ↦ by cases b <;> ext <;> simp [e]
      ortho := fun {a b} hab ↦ by cases a <;> cases b <;> simp_all [e]
      complete := by simp [e] }
  have hprim : ∀ b, IsPrimitiveIdempotent (e b) := fun b ↦ by
    refine isPrimitiveIdempotent_of_eq_zero_or_eq (he.idem b)
      (by cases b <;> simp [e]) fun f hf hef _ ↦ ?_
    have hidem : ∀ c : k, IsIdempotentElem c → c = 0 ∨ c = 1 := fun c hc ↦
      Or.imp_right sub_eq_zero.mp
        (mul_eq_zero.mp (by rw [mul_sub, mul_one, hc.eq, sub_self]))
    cases b with
    | false =>
      have hf1 : f.1 = 0 := by simpa [e] using (congrArg Prod.fst hef).symm
      rcases hidem f.2 (congrArg Prod.snd hf.eq) with h0 | h1
      · exact Or.inl (Prod.ext hf1 h0)
      · exact Or.inr (Prod.ext hf1 h1)
    | true =>
      have hf2 : f.2 = 0 := by simpa [e] using (congrArg Prod.snd hef).symm
      rcases hidem f.1 (congrArg Prod.fst hf.eq) with h0 | h1
      · exact Or.inl (Prod.ext h0 hf2)
      · exact Or.inr (Prod.ext h1 hf2)
  have : Small.{v} (k × k) := inferInstance
  rw [globalDimension_eq_iSup_simpleHead he hprim]
  have hpd : ∀ b : Bool, projectiveDimension (ModuleCat.of (k × k) (Shrink.{v}
      ((Ideal.span {e b} : Ideal (k × k)) ⧸
        Ring.jacobson (k × k) • (⊤ : Submodule (k × k) (Ideal.span {e b} : Ideal (k × k)))))) =
      0 := fun b ↦ by
    have : Module.Projective (k × k) (Ideal.span {e b} : Ideal (k × k)) :=
      (he.idem b).projective_span_singleton
    have hJ : Ring.jacobson (k × k) = ⊥ := IsSemisimpleRing.jacobson_eq_bot (k × k)
    let P := (Ideal.span {e b} : Ideal (k × k))
    have hbot : Ring.jacobson (k × k) • (⊤ : Submodule (k × k) P) = ⊥ := by
      rw [hJ, Submodule.bot_smul]
    let equiv : Shrink.{v} (P ⧸ Ring.jacobson (k × k) • (⊤ : Submodule (k × k) P)) ≃ₗ[k × k]
        Shrink.{v} P :=
      (Shrink.linearEquiv.{v} (k × k) _).trans
        ((Submodule.quotEquivOfEqBot _ hbot).trans (Shrink.linearEquiv.{v} (k × k) P).symm)
    have : Module.Projective (k × k) (Shrink.{v} P) :=
      Module.Projective.of_equiv (Shrink.linearEquiv.{v} (k × k) P).symm
    have hnt : Nontrivial (Shrink.{v} P) :=
      (equivShrink.{v} P).symm.nontrivial_congr.mpr
        ⟨⟨⟨e b, Ideal.mem_span_singleton_self _⟩, 0, fun h ↦
          (hprim b).ne_zero (congrArg Subtype.val h)⟩⟩
    rw [ModuleCat.projectiveDimension_eq_of_linearEquiv
      (M := ModuleCat.of (k × k) (Shrink.{v} (P ⧸ Ring.jacobson (k × k) • ⊤)))
      (N := ModuleCat.of (k × k) (Shrink.{v} P)) equiv]
    exact ModuleCat.projectiveDimension_eq_zero_of_projective _
  simp [hpd]

/-- Edge-case witness: for any ring `k`, the empty product `Fin 0 → k` has global dimension `⊥`,
matching the empty-index supremum in `PaperLib.GlobalDimension.globalDimension_eq_iSup_simpleHead`.
-/
theorem globalDimension_fin_zero (k : Type u) [Ring k] [Small.{v} k] :
    globalDimension.{v} (Fin 0 → k) = ⊥ := by
  have : Small.{v} (Fin 0 → k) := inferInstance
  let e : Fin 0 → (Fin 0 → k) := Fin.elim0
  have he : CompleteOrthogonalIdempotents e :=
    { idem := fun i ↦ Fin.elim0 i
      ortho := fun i ↦ Fin.elim0 i
      complete := Subsingleton.elim _ _ }
  have hprim : ∀ i : Fin 0, IsPrimitiveIdempotent (e i) := fun i ↦ Fin.elim0 i
  rw [globalDimension_eq_iSup_simpleHead he hprim]
  simp

/-- Over a field `k`, the residue field `DualNumber k ⧸ Ring.jacobson (DualNumber k)` has
infinite projective dimension `⊤`, witnessed by its periodic minimal projective resolution. -/
theorem projectiveDimension_residue_dualNumber (k : Type u) [Field k] :
    projectiveDimension (ModuleCat.of (DualNumber k)
      (DualNumber k ⧸ Ring.jacobson (DualNumber k))) = ⊤ := by
  have hJ : Ring.jacobson (DualNumber k) = Ideal.span ({DualNumber.eps} : Set (DualNumber k)) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, DualNumber.maximalIdeal_eq_span_singleton_eps]
  let ε : DualNumber k →ₗ[DualNumber k] (DualNumber k ⧸ Ring.jacobson (DualNumber k)) :=
    (Ring.jacobson (DualNumber k)).mkQ
  let d : ℕ → DualNumber k →ₗ[DualNumber k] DualNumber k :=
    fun _ ↦ LinearMap.toSpanSingleton (DualNumber k) (DualNumber k) DualNumber.eps
  have hε : Function.Surjective ε := Submodule.mkQ_surjective _
  have hrange_d : ∀ i, LinearMap.range (d i) = Ring.jacobson (DualNumber k) := fun i ↦ by
    rw [hJ, ← Ideal.submodule_span_eq, LinearMap.span_singleton_eq_range]
  have hker_d : ∀ i, LinearMap.ker (d i) = Ring.jacobson (DualNumber k) := fun i ↦ by
    ext x
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul, hJ,
      Ideal.mem_span_singleton, ← DualNumber.fst_eq_zero_iff_eps_dvd]
    constructor
    · intro hx
      have hsnd := congrArg TrivSqZeroExt.snd hx
      simpa using hsnd
    · intro hx
      ext <;> simp [hx]
  have h₀ : LinearMap.range (d 0) = LinearMap.ker ε := by
    rw [hrange_d 0, Submodule.ker_mkQ]
  have hd : ∀ i, LinearMap.range (d (i + 1)) = LinearMap.ker (d i) := fun i ↦ by
    rw [hrange_d (i + 1), hker_d i]
  have hJsmul : Ring.jacobson (DualNumber k) =
      Ring.jacobson (DualNumber k) • (⊤ : Submodule (DualNumber k) (DualNumber k)) := by
    rw [smul_eq_mul, Ideal.mul_top]
  have hεmin : LinearMap.ker ε ≤
      Ring.jacobson (DualNumber k) • (⊤ : Submodule (DualNumber k) (DualNumber k)) := by
    rw [Submodule.ker_mkQ, ← hJsmul]
  have hdmin : ∀ i, LinearMap.ker (d i) ≤
      Ring.jacobson (DualNumber k) • (⊤ : Submodule (DualNumber k) (DualNumber k)) :=
    fun i ↦ by rw [hker_d i, ← hJsmul]
  have hnt : ∀ _ : ℕ, Nontrivial (DualNumber k) := fun _ ↦ inferInstance
  exact (projectiveDimension_eq_top_iff_of_minimal (F := fun _ ↦ DualNumber k)
    hε h₀ hd hεmin hdmin).mpr hnt

/-- Concrete witness: for any field `k`, the dual numbers `DualNumber k` have global dimension `⊤`.
-/
theorem globalDimension_dualNumber (k : Type u) [Field k] [Small.{v} k] :
    globalDimension.{v} (DualNumber k) = ⊤ := by
  have : Small.{v} (DualNumber k) :=
    small_of_injective (f := fun x : DualNumber k ↦ (x.fst, x.snd))
      fun _ _ h ↦ TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [globalDimension_eq_globalDimension.{v, u, u} (DualNumber k),
    globalDimension_eq_projectiveDimension_quotient_jacobson.{u, u}]
  have heq : (Shrink.{u} (DualNumber k ⧸ Ring.jacobson (DualNumber k))) ≃ₗ[DualNumber k]
      (DualNumber k ⧸ Ring.jacobson (DualNumber k)) :=
    Shrink.linearEquiv.{u} (DualNumber k) _
  rw [ModuleCat.projectiveDimension_eq_of_linearEquiv.{u, u, u}
    (M := ModuleCat.of (DualNumber k) (Shrink.{u} (DualNumber k ⧸ Ring.jacobson (DualNumber k))))
    (N := ModuleCat.of (DualNumber k) (DualNumber k ⧸ Ring.jacobson (DualNumber k))) heq]
  exact projectiveDimension_residue_dualNumber k

private noncomputable def polynomialModXSqRingEquiv (k : Type u) [CommRing k] :
    (k[X] ⧸ Ideal.span ({X ^ 2} : Set k[X])) ≃+* DualNumber k :=
  (AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom (X ^ 2 : k[X]) (Algebra.ofId k (DualNumber k))
      DualNumber.eps (by simp))
    (DualNumber.lift ⟨(Algebra.ofId k (AdjoinRoot (X ^ 2 : k[X])), AdjoinRoot.root (X ^ 2 : k[X])),
      by
        change AdjoinRoot.root (X ^ 2 : k[X]) * AdjoinRoot.root (X ^ 2 : k[X]) = 0
        rw [← sq, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self],
      fun _ ↦ Commute.all _ _⟩)
    (DualNumber.algHom_ext (by simp))
    (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, AlgHom.id_apply, AdjoinRoot.liftAlgHom_root,
        DualNumber.lift_apply_eps]))).toRingEquiv

/-- Concrete witness: for any field `k`, the truncated polynomial ring `k[X] ⧸ (X ^ 2)` has global
dimension `⊤`. -/
theorem globalDimension_quotient_X_sq (k : Type u) [Field k] [Small.{v} k] :
    globalDimension.{v} (k[X] ⧸ Ideal.span ({X ^ 2} : Set k[X])) = ⊤ := by
  rw [(polynomialModXSqRingEquiv k).globalDimension_eq]
  exact globalDimension_dualNumber k

end Witnesses

end GlobalDimension

end PaperLib

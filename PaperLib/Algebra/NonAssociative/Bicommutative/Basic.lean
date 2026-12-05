module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.Bicommutative.Foundations
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Bicommutative Rings, Algebras, Second Cohomology, and Central Extensions

Coordinate-free foundations of bicommutative algebras (Dzhumadil'daev–Tulenbaev 2003, also
called LR-algebras in Burde–Dekimpe–Deschamps 2009), together with the Skjelbred–Sund central
extension framework for finite-dimensional nilpotent bicommutative algebras:

1. **Bicommutative rings and algebras** (reusing canonical `BicommutativeRing` and
   `BicommutativeAlgebra` from `PaperLib.Algebra.NonAssociative.Bicommutative.Foundations`):
   surjective transfer (`NonAssocAlgebra.BicommutativeAlgebra.bicommutative_of_surjective`) and
   convenience constructors (`mkOfIdentities`, `mkOfModule`).
2. **One-generated non-unital algebras and annihilator components**
   (`NonAssocAlgebra.IsOneGenerated`, `NonAssocAlgebra.HasAnnihilatorComponent`):
   existence of a generator `x : A` whose generated non-unital subalgebra
   `NonUnitalAlgebra.adjoin R {x}` equals `⊤`, invariance under `NonUnitalAlgEquiv`,
   preservation under surjective homomorphisms, and the criterion that a nilpotent one-generated
   algebra with nonzero multiplication admits no annihilator component.
3. **Annihilator quotients** (`NonAssocAlgebra.QuotAnn`):
   the quotient algebra `A ⧸ NonAssocAlgebra.annihilator R A`, its canonical surjection
   `NonAssocAlgebra.QuotAnn.mkHom`, preservation of bicommutativity, nilpotency, and
   one-generation, functoriality under `NonUnitalAlgEquiv`, and non-vanishing annihilator
   (`NonAssocAlgebra.BicommutativeAlgebra.annihilator_ne_bot_of_isNilpotent`).
4. **Bicommutative 2-cocycles, 2-coboundaries, and second cohomology**:
   `NonAssocAlgebra.BicommutativeAlgebra.IsCocycle`,
   `NonAssocAlgebra.BicommutativeAlgebra.cocycleSubmodule` ($Z^2(A, V)$),
   `NonAssocAlgebra.BicommutativeAlgebra.coboundaryMap`,
   `NonAssocAlgebra.BicommutativeAlgebra.coboundarySubmodule` ($B^2(A, V)$),
   `NonAssocAlgebra.BicommutativeAlgebra.SecondCohomology`
   ($H^2(A, V) = Z^2(A, V) / B^2(A, V)$),
   `NonAssocAlgebra.BicommutativeAlgebra.cocycleAnnihilator` ($\mathrm{Ann}(\theta)$), and the
   right action of `A ≃ₙₐ[R] A` on $Z^2(A, V)$ and $H^2(A, V)$.
5. **Central extensions** (`NonAssocAlgebra.BicommutativeAlgebra.CentralExt`):
   the product `(a, v) * (b, w) = (a * b, θ a b)` on `A × V`, bicommutativity equivalence
   (`NonAssocAlgebra.BicommutativeAlgebra.CentralExt.isBicommutative_iff`), annihilator formula
   `NonAssocAlgebra.BicommutativeAlgebra.CentralExt.mem_annihilator_iff`
   ($\mathrm{Ann}(A_\theta) = (\mathrm{Ann}(\theta) \cap \mathrm{Ann}(A)) \oplus V$),
   and nilpotency preservation.

## Main declarations

- `NonAssocAlgebra.BicommutativeAlgebra.bicommutative_of_surjective`,
  `NonAssocAlgebra.BicommutativeAlgebra.mkOfIdentities`,
  `NonAssocAlgebra.BicommutativeAlgebra.mkOfModule`.
- `NonAssocAlgebra.IsOneGenerated`, `NonAssocAlgebra.HasAnnihilatorComponent`,
  `NonAssocAlgebra.isOneGenerated_congr`, `NonAssocAlgebra.IsOneGenerated.of_surjective`,
  `NonAssocAlgebra.not_hasAnnihilatorComponent_of_isOneGenerated_of_isNilpotent`.
- `NonAssocAlgebra.QuotAnn`, `NonAssocAlgebra.QuotAnn.mkHom`, `NonAssocAlgebra.QuotAnn.congr`,
  `NonAssocAlgebra.QuotAnn.instBicommutativeRing`,
  `NonAssocAlgebra.QuotAnn.isNilpotent`, `NonAssocAlgebra.QuotAnn.isOneGenerated`,
  `NonAssocAlgebra.BicommutativeAlgebra.annihilator_ne_bot_of_isNilpotent`.
- `NonAssocAlgebra.BicommutativeAlgebra.IsCocycle`,
  `NonAssocAlgebra.BicommutativeAlgebra.cocycleSubmodule`,
  `NonAssocAlgebra.BicommutativeAlgebra.coboundaryMap`,
  `NonAssocAlgebra.BicommutativeAlgebra.coboundarySubmodule`,
  `NonAssocAlgebra.BicommutativeAlgebra.SecondCohomology`,
  `NonAssocAlgebra.BicommutativeAlgebra.mkCohomology`,
  `NonAssocAlgebra.BicommutativeAlgebra.cocycleAnnihilator`,
  `NonAssocAlgebra.BicommutativeAlgebra.autActBilin`,
  `NonAssocAlgebra.BicommutativeAlgebra.autActCocycle`,
  `NonAssocAlgebra.BicommutativeAlgebra.autActCohomology`.
- `NonAssocAlgebra.BicommutativeAlgebra.CentralExt`,
  `NonAssocAlgebra.BicommutativeAlgebra.CentralExt.instBicommutativeRing`,
  `NonAssocAlgebra.BicommutativeAlgebra.CentralExt.mem_annihilator_iff`,
  `NonAssocAlgebra.BicommutativeAlgebra.CentralExt.isNilpotent`.
-/

@[expose] public section

open PaperLib (BicommutativeRing BicommutativeAlgebra)

namespace NonAssocAlgebra

/-! ### 1. Bicommutative ring/algebra transfer and constructors -/

namespace BicommutativeAlgebra

/-- Transfer of bicommutativity along a surjective non-unital ring homomorphism. -/
theorem bicommutative_of_surjective {A B : Type*} [NonUnitalNonAssocRing A] [BicommutativeRing A]
    [NonUnitalNonAssocRing B]
    (f : A →ₙ+* B) (hf : Function.Surjective f) :
    (∀ x y z : B, (x * y) * z = (x * z) * y) ∧ (∀ x y z : B, x * (y * z) = y * (x * z)) := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hf x; obtain ⟨b, rfl⟩ := hf y; obtain ⟨c, rfl⟩ := hf z
    simp only [← map_mul, BicommutativeRing.mul_right_comm]
  · obtain ⟨a, rfl⟩ := hf x; obtain ⟨b, rfl⟩ := hf y; obtain ⟨c, rfl⟩ := hf z
    simp only [← map_mul, BicommutativeRing.mul_left_comm]

/-- Construct a `BicommutativeRing` from a `NonUnitalNonAssocRing` and its two identities. -/
theorem mkOfIdentities {A : Type*} [NonUnitalNonAssocRing A]
    (hR : ∀ x y z : A, (x * y) * z = (x * z) * y)
    (hL : ∀ x y z : A, x * (y * z) = y * (x * z)) : BicommutativeRing A where
  mul_left_comm' := hL
  mul_right_comm' := hR

/-- Construct a `BicommutativeAlgebra` from existing algebra scalar compatibility instances. -/
theorem mkOfModule (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [BicommutativeRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : BicommutativeAlgebra R A where

end BicommutativeAlgebra

/-! ### 2. One-generated non-unital algebras and annihilator components -/

section OneGenerated
variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- A non-unital non-associative `R`-algebra `A` is *one-generated* if there exists `x : A`
such that `NonUnitalAlgebra.adjoin R {x} = ⊤`. -/
def IsOneGenerated : Prop :=
  ∃ x : A, NonUnitalAlgebra.adjoin R ({x} : Set A) = ⊤

theorem isOneGenerated_def :
    IsOneGenerated R A = ∃ x : A, NonUnitalAlgebra.adjoin R ({x} : Set A) = ⊤ := rfl

@[simp, grind =] theorem isOneGenerated_iff :
    IsOneGenerated R A ↔ ∃ x : A, NonUnitalAlgebra.adjoin R ({x} : Set A) = ⊤ := Iff.rfl

/-- An algebra `A` has an *annihilator component* if `A = A₀ ⊕ I` as a direct sum of a
subalgebra `A₀` and a nonzero submodule `I ≤ annihilator R A`. -/
def HasAnnihilatorComponent : Prop :=
  ∃ (A₀ : NonUnitalSubalgebra R A) (I : Submodule R A),
    I ≠ ⊥ ∧ I ≤ annihilator R A ∧ IsCompl A₀.toSubmodule I

theorem hasAnnihilatorComponent_def :
    HasAnnihilatorComponent R A =
      ∃ (A₀ : NonUnitalSubalgebra R A) (I : Submodule R A),
        I ≠ ⊥ ∧ I ≤ annihilator R A ∧ IsCompl A₀.toSubmodule I := rfl

@[simp, grind =] theorem hasAnnihilatorComponent_iff :
    HasAnnihilatorComponent R A ↔
      ∃ (A₀ : NonUnitalSubalgebra R A) (I : Submodule R A),
        I ≠ ⊥ ∧ I ≤ annihilator R A ∧ IsCompl A₀.toSubmodule I := Iff.rfl

end OneGenerated

section OneGeneratedTransport
variable {R A B : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
  [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
  [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B]

/-- Surjective non-unital algebra homomorphisms preserve one-generation. -/
theorem IsOneGenerated.of_surjective (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    (hA : IsOneGenerated R A) : IsOneGenerated R B := by
  obtain ⟨x, hx⟩ := hA
  refine ⟨f x, ?_⟩
  have hmap : (NonUnitalAlgebra.adjoin R ({x} : Set A)).map f =
      NonUnitalAlgebra.adjoin R ({f x} : Set B) := by
    rw [NonUnitalAlgHom.map_adjoin_singleton]
  rw [← hmap, hx]
  refine le_antisymm le_top fun y _ ↦ ?_
  obtain ⟨a, rfl⟩ := hf y
  exact NonUnitalSubalgebra.mem_map.mpr ⟨a, trivial, rfl⟩

/-- One-generation is invariant under non-unital algebra equivalences. -/
theorem isOneGenerated_congr (e : A ≃ₙₐ[R] B) :
    IsOneGenerated R A ↔ IsOneGenerated R B :=
  ⟨IsOneGenerated.of_surjective e.toNonUnitalAlgHom e.surjective,
   IsOneGenerated.of_surjective e.symm.toNonUnitalAlgHom e.symm.surjective⟩

/-- Pushforward of an annihilator component along a non-unital algebra equivalence. -/
theorem HasAnnihilatorComponent.map (e : A ≃ₙₐ[R] B) (h : HasAnnihilatorComponent R A) :
    HasAnnihilatorComponent R B := by
  obtain ⟨A₀, I, hIne, hIle, hcompl⟩ := h
  refine ⟨A₀.map e.toNonUnitalAlgHom, I.map (toLinearEquiv e).toLinearMap, ?_, ?_, ?_⟩
  · intro hbot
    exact hIne ((Submodule.map_eq_bot_iff (e := toLinearEquiv e)).mp hbot)
  · rw [← annihilator_map e]
    exact Submodule.map_mono hIle
  · have hsub : (A₀.map e.toNonUnitalAlgHom).toSubmodule =
        A₀.toSubmodule.map (toLinearEquiv e).toLinearMap := by
      ext y
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩
    rw [hsub]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, ← Submodule.map_inf _ (toLinearEquiv e).injective,
        disjoint_iff.mp hcompl.1, Submodule.map_bot]
    · rw [codisjoint_iff, ← Submodule.map_sup, codisjoint_iff.mp hcompl.2,
        Submodule.map_top, LinearEquiv.range]

/-- Existence of an annihilator component is invariant under non-unital algebra equivalences. -/
theorem hasAnnihilatorComponent_congr (e : A ≃ₙₐ[R] B) :
    HasAnnihilatorComponent R A ↔ HasAnnihilatorComponent R B :=
  ⟨HasAnnihilatorComponent.map e, HasAnnihilatorComponent.map e.symm⟩

/-- In a nilpotent non-associative algebra over a field, if `A = I + A²` for a submodule `I`
contained in `annihilator K A`, then `A² = ⊥`. -/
theorem squareSubmodule_eq_bot_of_top_le_annihilator_sup_square {K X : Type*} [Field K]
    [NonUnitalNonAssocRing X] [Module K X] [IsScalarTower K X X] [SMulCommClass K X X]
    (hnil : IsNilpotent K X) {I : Submodule K X} (hI : I ≤ annihilator K X)
    (hcover : (⊤ : Submodule K X) ≤ I ⊔ squareSubmodule K X) :
    squareSubmodule K X = ⊥ := by
  have hle : ∀ k : ℕ, 1 ≤ k → squareSubmodule K X ≤ lowerPower K X k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · rw [lowerPower_one]; exact le_top
      · have hih : squareSubmodule K X ≤ lowerPower K X (m + 1) := ih (by omega)
        rw [squareSubmodule_def, mulSubmodule_le_iff]
        intro x _ y _
        obtain ⟨u, hu, a, ha, rfl⟩ := Submodule.mem_sup.mp (hcover (Submodule.mem_top (x := x)))
        obtain ⟨v, hv, b, hb, rfl⟩ := Submodule.mem_sup.mp (hcover (Submodule.mem_top (x := y)))
        have hua := hI hu; have hva := hI hv
        rw [add_mul, mul_add, mul_add, (hua v).1, (hua b).1, (hva a).2, zero_add, zero_add,
          zero_add]
        exact mul_mem_lowerPower (by omega) (by omega) (hih ha) (by rw [lowerPower_one]; trivial)
  obtain ⟨k, hk, hbot⟩ := hnil
  exact le_bot_iff.mp ((hle k hk).trans hbot.le)

/-- A nilpotent one-generated algebra over a field with nonzero multiplication (`A² ≠ ⊥`) admits
no annihilator component. -/
theorem not_hasAnnihilatorComponent_of_isOneGenerated_of_isNilpotent
    {K X : Type*} [Field K] [NonUnitalNonAssocRing X] [Module K X]
    [IsScalarTower K X X] [SMulCommClass K X X]
    (hgen : IsOneGenerated K X) (hnil : IsNilpotent K X) (hsq : squareSubmodule K X ≠ ⊥) :
    ¬ HasAnnihilatorComponent K X := by
  rintro ⟨A₀, I, hIne, hIle, hcompl⟩
  obtain ⟨x, hx⟩ := hgen
  have hmem_top : x ∈ A₀.toSubmodule ⊔ I := by
    rw [codisjoint_iff.mp hcompl.2]; exact Submodule.mem_top
  obtain ⟨a, ha, u, hu, hax⟩ := Submodule.mem_sup.mp hmem_top
  have hsq_le : squareSubmodule K X ≤ A₀.toSubmodule := by
    rw [squareSubmodule_def, mulSubmodule_le_iff]
    intro y _ z _
    have hy : y ∈ A₀.toSubmodule ⊔ I := by rw [codisjoint_iff.mp hcompl.2]; exact Submodule.mem_top
    have hz : z ∈ A₀.toSubmodule ⊔ I := by rw [codisjoint_iff.mp hcompl.2]; exact Submodule.mem_top
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨z₀, hz₀, z₁, hz₁, rfl⟩ := Submodule.mem_sup.mp hz
    have hy₁a := hIle hy₁; have hz₁a := hIle hz₁
    rw [add_mul, mul_add, mul_add, (hy₁a z₀).1, (hy₁a z₁).1, (hz₁a y₀).2, add_zero, add_zero,
      add_zero]
    exact A₀.mul_mem hy₀ hz₀
  have hadj_le : (NonUnitalAlgebra.adjoin K ({x} : Set X)).toSubmodule ≤
      Submodule.span K ({x} : Set X) ⊔ squareSubmodule K X := by
    let T : NonUnitalSubalgebra K X :=
      { toSubmodule := Submodule.span K ({x} : Set X) ⊔ squareSubmodule K X
        mul_mem' := fun {y z} _ _ ↦ Submodule.mem_sup_right (mul_mem_squareSubmodule y z) }
    exact NonUnitalAlgebra.adjoin_le (S := T)
      (Set.singleton_subset_iff.mpr (Submodule.mem_sup_left (Submodule.subset_span rfl)))
  have htop_le : (⊤ : Submodule K X) ≤ Submodule.span K ({x} : Set X) ⊔ squareSubmodule K X := by
    intro z _
    exact hadj_le (by rw [hx]; trivial)
  obtain ⟨v, hvI, hv0⟩ : ∃ v ∈ I, v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hIne ((Submodule.eq_bot_iff I).mpr hall)
  obtain ⟨w, hw, s, hs, hvs⟩ := Submodule.mem_sup.mp (htop_le (Submodule.mem_top (x := v)))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hboth : c • a + s = v - c • u := by
    rw [← hax, smul_add] at hvs
    calc c • a + s = (c • a + c • u + s) - c • u := by abel
      _ = v - c • u := by rw [hvs]
  have hzero_I : v - c • u = 0 := by
    have hmem : v - c • u ∈ A₀.toSubmodule ⊓ I :=
      ⟨hboth ▸ A₀.toSubmodule.add_mem (A₀.toSubmodule.smul_mem c ha) (hsq_le hs),
       I.sub_mem hvI (I.smul_mem c hu)⟩
    rw [disjoint_iff.mp hcompl.1] at hmem
    exact (Submodule.mem_bot K).mp hmem
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, zero_smul, sub_zero] at hzero_I; exact hv0 hzero_I
  have hca_eq : c • a + s = 0 := hboth.trans hzero_I
  have ha_sq : a ∈ squareSubmodule K X := by
    have h1 : c • a = -s := eq_neg_of_add_eq_zero_left hca_eq
    have h2 : a = c⁻¹ • (-s) := by rw [← h1, inv_smul_smul₀ hc0]
    rw [h2]
    exact (squareSubmodule K X).smul_mem _ ((squareSubmodule K X).neg_mem hs)
  have hcover : (⊤ : Submodule K X) ≤ I ⊔ squareSubmodule K X := by
    refine htop_le.trans (sup_le ?_ le_sup_right)
    rw [Submodule.span_singleton_le_iff_mem, ← hax]
    exact Submodule.add_mem _ (Submodule.mem_sup_right ha_sq) (Submodule.mem_sup_left hu)
  exact hsq (squareSubmodule_eq_bot_of_top_le_annihilator_sup_square hnil hIle hcover)

end OneGeneratedTransport

/-! ### 3. Annihilator quotients -/

section QuotAnn
variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The quotient `A ⧸ annihilator R A` of a non-associative `R`-algebra by its two-sided
annihilator, wrapped as a dedicated structure to carry its canonical quotient multiplication
without typeclass diamonds. -/
structure QuotAnn where
  /-- Underlying element of the quotient `R`-module `A ⧸ annihilator R A`. -/
  val : A ⧸ annihilator R A

namespace QuotAnn

variable {R A}

@[ext] theorem ext {x y : QuotAnn R A} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

/-- Quotient projection `A → QuotAnn R A`. -/
def of (a : A) : QuotAnn R A := ⟨Submodule.Quotient.mk a⟩

theorem of_def (a : A) : of (R := R) a = ⟨Submodule.Quotient.mk a⟩ := rfl

/-- Induction principle on `QuotAnn R A`. -/
@[elab_as_elim]
theorem induction_on {motive : QuotAnn R A → Prop} (q : QuotAnn R A)
    (h : ∀ a : A, motive (of a)) : motive q := by
  obtain ⟨v⟩ := q
  exact Submodule.Quotient.induction_on _ v fun a ↦ h a

/-- Equality of classes in `QuotAnn R A`. -/
theorem of_eq_of_iff {a b : A} :
    of (R := R) a = of (R := R) b ↔ a - b ∈ annihilator R A := by
  constructor
  · intro h
    have hv : (Submodule.Quotient.mk a : A ⧸ annihilator R A) = Submodule.Quotient.mk b :=
      congrArg val h
    exact (Submodule.Quotient.eq (annihilator R A)).mp hv
  · intro h
    exact ext ((Submodule.Quotient.eq (annihilator R A)).mpr h)

/-- Well-defined `R`-bilinear multiplication on `A ⧸ annihilator R A`. -/
def mulBilin : (A ⧸ annihilator R A) →ₗ[R] (A ⧸ annihilator R A) →ₗ[R]
    (A ⧸ annihilator R A) :=
  Submodule.liftQ (annihilator R A)
    (LinearMap.mk₂ R (fun a (q : A ⧸ annihilator R A) ↦
      Submodule.liftQ (annihilator R A)
        ((Submodule.mkQ (annihilator R A)).comp (LinearMap.mul R A a))
        (by
          intro b hb
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mul_apply',
            Submodule.mkQ_apply]
          rw [(mem_annihilator_iff.mp hb a).2, Submodule.Quotient.mk_zero]) q)
      (by
        intro a₁ a₂ q
        induction q using Submodule.Quotient.induction_on with | _ b => simp)
      (by
        intro r a q
        induction q using Submodule.Quotient.induction_on with | _ b => simp)
      (by intro a q₁ q₂; simp)
      (by intro r a q; simp))
    (by
      intro a ha
      refine LinearMap.ext fun q ↦ ?_
      induction q using Submodule.Quotient.induction_on with
      | _ b =>
        simp only [LinearMap.mk₂_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
          LinearMap.mul_apply', Submodule.mkQ_apply, LinearMap.zero_apply]
        rw [(mem_annihilator_iff.mp ha b).1, Submodule.Quotient.mk_zero])

/-- Non-unital non-associative ring structure on `QuotAnn R A` (built in one piece so
`AddCommGroup` and `NonUnitalNonAssocRing` share the exact same `AddCommMonoid`). -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (QuotAnn R A) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  mul x y := ⟨mulBilin x.val y.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change (Int.ofNat (n + 1)) • x.val = (Int.ofNat n) • x.val + x.val
    simp [add_zsmul])
  zsmul_neg' n x := ext (by
    change (Int.negSucc n) • x.val = -((Int.ofNat (n + 1)) • x.val)
    rw [Int.ofNat_eq_natCast, negSucc_zsmul, natCast_zsmul])
  left_distrib x y z := ext (map_add (mulBilin x.val) y.val z.val)
  right_distrib x y z := ext (by
    change mulBilin (x.val + y.val) z.val = mulBilin x.val z.val + mulBilin y.val z.val
    rw [map_add, LinearMap.add_apply])
  zero_mul x := ext (by change mulBilin 0 x.val = 0; simp)
  mul_zero x := ext (by change mulBilin x.val 0 = 0; simp)

/-- `R`-module structure on `QuotAnn R A`. -/
instance instModule : Module R (QuotAnn R A) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

/-- Scalar tower compatibility for `QuotAnn R A`. -/
instance instIsScalarTower : IsScalarTower R (QuotAnn R A) (QuotAnn R A) where
  smul_assoc r x y := ext (by
    change mulBilin (r • x.val) y.val = r • mulBilin x.val y.val
    rw [map_smul, LinearMap.smul_apply])

/-- Right scalar compatibility for `QuotAnn R A`. -/
instance instSMulCommClass : SMulCommClass R (QuotAnn R A) (QuotAnn R A) where
  smul_comm r x y := ext (by
    change r • mulBilin x.val y.val = mulBilin x.val (r • y.val)
    rw [map_smul])

/-- Canonical `R`-linear equivalence `QuotAnn R A ≃ₗ[R] (A ⧸ annihilator R A)`. -/
def toQuotientLinearEquiv : QuotAnn R A ≃ₗ[R] (A ⧸ annihilator R A) where
  toFun := val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem val_zero : (0 : QuotAnn R A).val = 0 := rfl

@[simp, grind =] theorem val_add (x y : QuotAnn R A) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem val_neg (x : QuotAnn R A) : (-x).val = -x.val := rfl

@[simp, grind =] theorem val_sub (x y : QuotAnn R A) : (x - y).val = x.val - y.val := rfl

@[simp, grind =] theorem val_smul (r : R) (x : QuotAnn R A) : (r • x).val = r • x.val := rfl

@[simp, grind =] theorem val_mul (x y : QuotAnn R A) :
    (x * y).val = mulBilin x.val y.val := rfl

@[simp, grind =] theorem of_zero : of (R := R) (0 : A) = 0 := ext rfl

@[simp, grind =] theorem of_add (a b : A) :
    of (R := R) (a + b) = of a + of b := ext rfl

@[simp, grind =] theorem of_neg (a : A) : of (R := R) (-a) = -of a := ext rfl

@[simp, grind =] theorem of_sub (a b : A) :
    of (R := R) (a - b) = of a - of b := ext rfl

@[simp, grind =] theorem of_smul (r : R) (a : A) :
    of (R := R) (r • a) = r • of a := ext rfl

@[simp, grind =] theorem of_eq_zero_iff {a : A} :
    of (R := R) a = 0 ↔ a ∈ annihilator R A := by
  simpa using (of_eq_of_iff (R := R) (a := a) (b := 0))

@[simp, grind =] theorem of_mul (a b : A) :
    of (R := R) (a * b) = of a * of b := by
  apply ext
  change Submodule.Quotient.mk (a * b) =
    mulBilin (Submodule.Quotient.mk a) (Submodule.Quotient.mk b)
  simp only [mulBilin, Submodule.liftQ_apply, LinearMap.mk₂_apply, LinearMap.comp_apply,
    LinearMap.mul_apply', Submodule.mkQ_apply]

variable (R A) in
/-- The canonical surjective non-unital `R`-algebra homomorphism `A →ₙₐ[R] QuotAnn R A`. -/
def mkHom : A →ₙₐ[R] QuotAnn R A where
  toFun := of
  map_mul' := of_mul
  map_zero' := of_zero
  map_add' := of_add
  map_smul' := of_smul

@[simp, grind =] theorem mkHom_apply (a : A) : mkHom R A a = of a := rfl

/-- `mkHom` is surjective. -/
theorem mkHom_surjective : Function.Surjective (mkHom R A) :=
  fun q ↦ q.induction_on fun a ↦ ⟨a, rfl⟩

variable (R A) in
/-- The canonical surjective `R`-linear projection `A →ₗ[R] QuotAnn R A`. -/
def mkLinear : A →ₗ[R] QuotAnn R A where
  toFun := of
  map_add' := of_add
  map_smul' := of_smul

@[simp, grind =] theorem mkLinear_apply (a : A) : mkLinear R A a = of a := rfl

/-- `mkLinear` is surjective. -/
theorem mkLinear_surjective : Function.Surjective (mkLinear R A) :=
  fun q ↦ q.induction_on fun a ↦ ⟨a, rfl⟩

/-- The quotient `QuotAnn R A` of a bicommutative algebra is bicommutative. -/
noncomputable instance instBicommutativeRing {X : Type*} [NonUnitalNonAssocRing X]
    [BicommutativeRing X] [Module R X] [IsScalarTower R X X] [SMulCommClass R X X] :
    BicommutativeRing (QuotAnn R X) where
  mul_left_comm' x y z := by
    induction x using induction_on with | _ a =>
    induction y using induction_on with | _ b =>
    induction z using induction_on with | _ c =>
      simp only [← of_mul, BicommutativeRing.mul_left_comm]
  mul_right_comm' x y z := by
    induction x using induction_on with | _ a =>
    induction y using induction_on with | _ b =>
    induction z using induction_on with | _ c =>
      simp only [← of_mul, BicommutativeRing.mul_right_comm]

/-- `QuotAnn R A` inherits `BicommutativeAlgebra R`. -/
noncomputable instance instBicommutativeAlgebra {X : Type*} [NonUnitalNonAssocRing X]
    [BicommutativeRing X] [Module R X] [IsScalarTower R X X] [SMulCommClass R X X] :
    BicommutativeAlgebra R (QuotAnn R X) where

/-- `QuotAnn R A` of a one-generated algebra is one-generated. -/
theorem isOneGenerated (h : IsOneGenerated R A) : IsOneGenerated R (QuotAnn R A) :=
  h.of_surjective (mkHom R A) mkHom_surjective

/-- Lower powers of `QuotAnn R A` are images of lower powers of `A` under `mkLinear`. -/
theorem lowerPower_eq_map (k : ℕ) (hk : 1 ≤ k) :
    lowerPower R (QuotAnn R A) k =
      (lowerPower R A k).map (mkLinear R A) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · omega
    · rw [lowerPower_one, lowerPower_one]
      symm
      rw [Submodule.map_top, LinearMap.range_eq_top]
      exact mkLinear_surjective
    · rw [lowerPower_eq_iSup R (QuotAnn R A) (by omega), lowerPower_eq_iSup R A (by omega),
        Submodule.map_iSup]
      refine iSup_congr fun i ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_congr fun hi ↦ ?_
      simp only [Finset.mem_Ico] at hi
      rw [ih i (by omega) hi.1, ih (k + 2 - i) (by omega) (by omega)]
      refine le_antisymm ?_ ?_
      · rw [mulSubmodule_le_iff]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact ⟨x * y, mul_mem_mulSubmodule hx hy, of_mul x y⟩
      · rw [Submodule.map_le_iff_le_comap, mulSubmodule_le_iff]
        intro x hx y hy
        rw [Submodule.mem_comap, mkLinear_apply, of_mul]
        exact mul_mem_mulSubmodule ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- `QuotAnn R A` of a nilpotent algebra is nilpotent. -/
theorem isNilpotent (h : IsNilpotent R A) : IsNilpotent R (QuotAnn R A) := by
  obtain ⟨k, hk, hbot⟩ := h
  exact ⟨k, hk, by rw [lowerPower_eq_map k hk, hbot, Submodule.map_bot]⟩

/-- Functoriality of `QuotAnn` along a non-unital algebra equivalence. -/
def congr {B : Type*} [NonUnitalNonAssocRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (e : A ≃ₙₐ[R] B) :
    QuotAnn R A ≃ₙₐ[R] QuotAnn R B :=
  let fLin : (A ⧸ annihilator R A) ≃ₗ[R] (B ⧸ annihilator R B) :=
    Submodule.Quotient.equiv (annihilator R A) (annihilator R B) (toLinearEquiv e)
      (annihilator_map e)
  { toFun := fun q ↦ ⟨fLin q.val⟩
    invFun := fun q ↦ ⟨fLin.symm q.val⟩
    left_inv := fun q ↦ ext (fLin.symm_apply_apply q.val)
    right_inv := fun q ↦ ext (fLin.apply_symm_apply q.val)
    map_add' := fun x y ↦ ext (map_add fLin x.val y.val)
    map_smul' := fun r x ↦ ext (map_smul fLin r x.val)
    map_mul' := fun x y ↦ by
      induction x using induction_on with | _ a =>
      induction y using induction_on with | _ b =>
        rw [← of_mul]
        have hmk : ∀ u : A, (⟨fLin (of u).val⟩ : QuotAnn R B) = of (e u) := fun _ ↦ rfl
        rw [hmk (a * b), hmk a, hmk b, map_mul, of_mul] }

@[simp, grind =] theorem congr_of {B : Type*} [NonUnitalNonAssocRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (e : A ≃ₙₐ[R] B) (a : A) :
    congr e (of a) = of (e a) := rfl

end QuotAnn

/-- Dimension formula for `QuotAnn K A` over a field `K`:
`finrank K (QuotAnn K A) + finrank K (annihilator K A) = finrank K A`. -/
theorem finrank_quotAnn_add_finrank_annihilator {K X : Type*} [Field K]
    [NonUnitalNonAssocRing X] [Module K X] [IsScalarTower K X X] [SMulCommClass K X X]
    [Module.Finite K X] :
    Module.finrank K (QuotAnn K X) + Module.finrank K (annihilator K X) = Module.finrank K X := by
  rw [(QuotAnn.toQuotientLinearEquiv (R := K) (A := X)).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank (annihilator K X)

end QuotAnn

/-! ### 4. Bicommutative 2-cocycles, 2-coboundaries, second cohomology, and Aut-action -/

namespace BicommutativeAlgebra

/-- Every nontrivial finite-dimensional nilpotent non-associative algebra over a field has
nonzero annihilator (`1 ≤ finrank K (annihilator K A)`). -/
theorem annihilator_ne_bot_of_isNilpotent {K X : Type*} [Field K]
    [NonUnitalNonAssocRing X] [Module K X] [IsScalarTower K X X] [SMulCommClass K X X]
    (hX : Nontrivial X) (hnil : IsNilpotent K X) :
    annihilator K X ≠ ⊥ := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ lowerPower K X k = ⊥ := hnil
  have hm : 1 ≤ Nat.find hex ∧ lowerPower K X (Nat.find hex) = ⊥ := Nat.find_spec hex
  cases hm_eq : Nat.find hex with
  | zero => rw [hm_eq] at hm; omega
  | succ m' =>
    cases hm'_eq : m' with
    | zero =>
      exfalso
      rw [hm_eq, hm'_eq] at hm
      have htop : (⊤ : Submodule K X) = ⊥ := by simpa [lowerPower_one] using hm.2
      obtain ⟨x, y, hxy⟩ := hX.exists_pair_ne
      have hx : x = 0 := (Submodule.mem_bot K).mp (htop ▸ Submodule.mem_top)
      have hy : y = 0 := (Submodule.mem_bot K).mp (htop ▸ Submodule.mem_top)
      exact hxy (hx.trans hy.symm)
    | succ m'' =>
      have hm_val : Nat.find hex = m'' + 2 := by rw [hm_eq, hm'_eq]
      have hprev : lowerPower K X (m'' + 1) ≠ ⊥ := by
        intro hbot
        have hlt : m'' + 1 < Nat.find hex := by rw [hm_val]; omega
        exact Nat.find_min hex hlt ⟨by omega, hbot⟩
      have hsub : lowerPower K X (m'' + 1) ≤ annihilator K X := by
        intro x hx
        rw [mem_annihilator_iff]
        intro y
        have h1 : x * y ∈ lowerPower K X (m'' + 2) :=
          mul_mem_lowerPower (i := m'' + 1) (j := 1) (by omega) (by omega) hx
            (by rw [lowerPower_one]; trivial)
        have h2 : y * x ∈ lowerPower K X (1 + (m'' + 1)) :=
          mul_mem_lowerPower (i := 1) (j := m'' + 1) (by omega) (by omega)
            (by rw [lowerPower_one]; trivial) hx
        have h2' : y * x ∈ lowerPower K X (m'' + 2) := by
          rwa [show 1 + (m'' + 1) = m'' + 2 by omega] at h2
        rw [hm_val] at hm
        rw [hm.2, Submodule.mem_bot] at h1 h2'
        exact ⟨h1, h2'⟩
      intro hbot
      exact hprev (le_bot_iff.mp (hsub.trans hbot.le))

section AnnihilatorBilin
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- The annihilator $\mathrm{Ann}(\theta) = \{x \in A \mid \forall y, \theta(x, y) = 0 \land
\theta(y, x) = 0\}$ of a bilinear map `θ : A →ₗ[R] A →ₗ[R] V`. -/
def cocycleAnnihilator (θ : A →ₗ[R] A →ₗ[R] V) : Submodule R A where
  carrier := {x | ∀ y : A, θ x y = 0 ∧ θ y x = 0}
  add_mem' {a b} ha hb y :=
    ⟨by rw [map_add, LinearMap.add_apply, (ha y).1, (hb y).1, add_zero],
     by rw [map_add, (ha y).2, (hb y).2, add_zero]⟩
  zero_mem' y := ⟨by simp, by simp⟩
  smul_mem' r {x} hx y :=
    ⟨by rw [map_smul, LinearMap.smul_apply, (hx y).1, smul_zero],
     by rw [map_smul, (hx y).2, smul_zero]⟩

theorem cocycleAnnihilator_def (θ : A →ₗ[R] A →ₗ[R] V) :
    (cocycleAnnihilator θ : Set A) = {x : A | ∀ y : A, θ x y = 0 ∧ θ y x = 0} := rfl

@[simp, grind =] theorem mem_cocycleAnnihilator_iff {θ : A →ₗ[R] A →ₗ[R] V} {x : A} :
    x ∈ cocycleAnnihilator θ ↔ ∀ y : A, θ x y = 0 ∧ θ y x = 0 := Iff.rfl

end AnnihilatorBilin

section Cohomology
variable (R A V : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- A bilinear map `θ : A →ₗ[R] A →ₗ[R] V` is a *bicommutative 2-cocycle* if
`θ (x * y) z = θ (x * z) y` and `θ x (y * z) = θ y (x * z)` for all `x, y, z : A`. -/
def IsCocycle (θ : A →ₗ[R] A →ₗ[R] V) : Prop :=
  (∀ x y z : A, θ (x * y) z = θ (x * z) y) ∧ (∀ x y z : A, θ x (y * z) = θ y (x * z))

variable {R A V} in
theorem isCocycle_def (θ : A →ₗ[R] A →ₗ[R] V) :
    IsCocycle R A V θ =
      ((∀ x y z : A, θ (x * y) z = θ (x * z) y) ∧ (∀ x y z : A, θ x (y * z) = θ y (x * z))) :=
  rfl

variable {R A V} in
@[simp, grind =] theorem isCocycle_iff (θ : A →ₗ[R] A →ₗ[R] V) :
    IsCocycle R A V θ ↔
      (∀ x y z : A, θ (x * y) z = θ (x * z) y) ∧ (∀ x y z : A, θ x (y * z) = θ y (x * z)) :=
  Iff.rfl

/-- The `R`-submodule $Z^2(A, V)$ of bicommutative 2-cocycles `A × A → V`. -/
def cocycleSubmodule : Submodule R (A →ₗ[R] A →ₗ[R] V) where
  carrier := {θ | IsCocycle R A V θ}
  add_mem' {θ₁ θ₂} h₁ h₂ :=
    ⟨fun x y z ↦ by simp only [LinearMap.add_apply, h₁.1 x y z, h₂.1 x y z],
     fun x y z ↦ by simp only [LinearMap.add_apply, h₁.2 x y z, h₂.2 x y z]⟩
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  smul_mem' r {θ} h :=
    ⟨fun x y z ↦ by simp only [LinearMap.smul_apply, h.1 x y z],
     fun x y z ↦ by simp only [LinearMap.smul_apply, h.2 x y z]⟩

/-- Shortcut `AddCommGroup` instance on `cocycleSubmodule R A V` for quotient synthesis. -/
instance instAddCommGroupCocycleSubmodule : AddCommGroup (cocycleSubmodule R A V) :=
  Submodule.addCommGroup (cocycleSubmodule R A V)

theorem cocycleSubmodule_def :
    (cocycleSubmodule R A V : Set (A →ₗ[R] A →ₗ[R] V)) = {θ | IsCocycle R A V θ} := rfl

variable {R A V} in
@[simp, grind =] theorem mem_cocycleSubmodule_iff {θ : A →ₗ[R] A →ₗ[R] V} :
    θ ∈ cocycleSubmodule R A V ↔ IsCocycle R A V θ := Iff.rfl

section Coboundary
variable [BicommutativeRing A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- The coboundary linear map `δ : (A →ₗ[R] V) →ₗ[R] cocycleSubmodule R A V` sending
`f` to `(x, y) ↦ f (x * y)`. -/
def coboundaryMap : (A →ₗ[R] V) →ₗ[R] cocycleSubmodule R A V where
  toFun f :=
    ⟨LinearMap.mk₂ R (fun x y ↦ f (x * y))
      (fun x₁ x₂ y ↦ by rw [add_mul, map_add])
      (fun r x y ↦ by rw [smul_mul_assoc, map_smul])
      (fun x y₁ y₂ ↦ by rw [mul_add, map_add])
      (fun r x y ↦ by rw [mul_smul_comm, map_smul]),
     ⟨fun x y z ↦ by simp only [LinearMap.mk₂_apply, BicommutativeRing.mul_right_comm],
      fun x y z ↦ by simp only [LinearMap.mk₂_apply, BicommutativeRing.mul_left_comm]⟩⟩
  map_add' f g := Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ rfl
  map_smul' r f := Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ rfl

variable {R A V} in
@[simp, grind =] theorem coboundaryMap_apply (f : A →ₗ[R] V) (x y : A) :
    (coboundaryMap R A V f : A →ₗ[R] A →ₗ[R] V) x y = f (x * y) := rfl

/-- The `R`-submodule $B^2(A, V) \le Z^2(A, V)$ of bicommutative 2-coboundaries. -/
def coboundarySubmodule : Submodule R (cocycleSubmodule R A V) :=
  LinearMap.range (coboundaryMap R A V)

theorem coboundarySubmodule_def :
    coboundarySubmodule R A V = LinearMap.range (coboundaryMap R A V) := rfl

variable {R A V} in
@[simp, grind =] theorem mem_coboundarySubmodule_iff {θ : cocycleSubmodule R A V} :
    θ ∈ coboundarySubmodule R A V ↔
      ∃ f : A →ₗ[R] V, ∀ x y : A, (θ : A →ₗ[R] A →ₗ[R] V) x y = f (x * y) := by
  simp only [coboundarySubmodule, LinearMap.mem_range]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun x y ↦ by rw [← hf]; rfl⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ (hf x y).symm⟩

/-- The second cohomology space $H^2(A, V) = Z^2(A, V) / B^2(A, V)$. -/
abbrev SecondCohomology : Type _ := cocycleSubmodule R A V ⧸ coboundarySubmodule R A V

/-- Canonical quotient map $Z^2(A, V) \to H^2(A, V)$. -/
def mkCohomology : cocycleSubmodule R A V →ₗ[R] SecondCohomology R A V :=
  Submodule.mkQ (coboundarySubmodule R A V)

theorem mkCohomology_def :
    mkCohomology R A V = Submodule.mkQ (coboundarySubmodule R A V) := rfl

variable {R A V} in
theorem mkCohomology_apply (θ : cocycleSubmodule R A V) :
    mkCohomology R A V θ = Submodule.Quotient.mk θ := rfl

variable {R A V} in
@[simp, grind =] theorem mkCohomology_eq_zero_iff (θ : cocycleSubmodule R A V) :
    mkCohomology R A V θ = 0 ↔ θ ∈ coboundarySubmodule R A V :=
  Submodule.Quotient.mk_eq_zero (coboundarySubmodule R A V)

variable {R A V} in
/-- Every coboundary vanishes on $\mathrm{Ann}(A)$, so
$\mathrm{Ann}(A) \le \mathrm{Ann}(\delta f)$. -/
theorem annihilator_le_cocycleAnnihilator_coboundary (f : A →ₗ[R] V) :
    NonAssocAlgebra.annihilator R A ≤
      cocycleAnnihilator (coboundaryMap R A V f : A →ₗ[R] A →ₗ[R] V) := by
  intro x hx
  rw [mem_cocycleAnnihilator_iff]
  intro y
  rw [coboundaryMap_apply, coboundaryMap_apply, (NonAssocAlgebra.mem_annihilator_iff.mp hx y).1,
    (NonAssocAlgebra.mem_annihilator_iff.mp hx y).2, map_zero]
  exact ⟨rfl, rfl⟩

variable {R A V} in
/-- Cohomologous cocycles have the same intersection $\mathrm{Ann}(\theta) \cap \mathrm{Ann}(A)$. -/
theorem cocycleAnnihilator_inf_annihilator_eq_of_mkCohomology_eq
    {θ₁ θ₂ : cocycleSubmodule R A V}
    (h : mkCohomology R A V θ₁ = mkCohomology R A V θ₂) :
    cocycleAnnihilator (θ₁ : A →ₗ[R] A →ₗ[R] V) ⊓ NonAssocAlgebra.annihilator R A =
      cocycleAnnihilator (θ₂ : A →ₗ[R] A →ₗ[R] V) ⊓ NonAssocAlgebra.annihilator R A := by
  have hsub : θ₁ - θ₂ ∈ coboundarySubmodule R A V := by
    rw [← mkCohomology_eq_zero_iff, map_sub, h, sub_self]
  obtain ⟨f, hf⟩ := mem_coboundarySubmodule_iff.mp hsub
  ext x
  simp only [Submodule.mem_inf, mem_cocycleAnnihilator_iff, NonAssocAlgebra.mem_annihilator_iff]
  refine ⟨fun ⟨h₁, hA⟩ ↦ ⟨fun y ↦ ?_, hA⟩, fun ⟨h₂, hA⟩ ↦ ⟨fun y ↦ ?_, hA⟩⟩
  · have hxy := hf x y; have hyx := hf y x
    simp only [Submodule.coe_sub, LinearMap.sub_apply] at hxy hyx
    rw [(hA y).1, map_zero] at hxy; rw [(hA y).2, map_zero] at hyx
    rw [(h₁ y).1, zero_sub, neg_eq_zero] at hxy
    rw [(h₁ y).2, zero_sub, neg_eq_zero] at hyx
    exact ⟨hxy, hyx⟩
  · have hxy := hf x y; have hyx := hf y x
    simp only [Submodule.coe_sub, LinearMap.sub_apply] at hxy hyx
    rw [(hA y).1, map_zero] at hxy; rw [(hA y).2, map_zero] at hyx
    rw [(h₂ y).1, sub_zero] at hxy; rw [(h₂ y).2, sub_zero] at hyx
    exact ⟨hxy, hyx⟩

end Coboundary

variable {R A V} in
/-- Pullback of a bilinear map `θ : A →ₗ[R] A →ₗ[R] V` along an algebra automorphism
`φ : A ≃ₙₐ[R] A`: `(autActBilin φ θ) x y = θ (φ x) (φ y)`. -/
def autActBilin (φ : A ≃ₙₐ[R] A) : (A →ₗ[R] A →ₗ[R] V) →ₗ[R] (A →ₗ[R] A →ₗ[R] V) where
  toFun θ := LinearMap.mk₂ R (fun x y ↦ θ (φ x) (φ y))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

variable {R A V} in
@[simp, grind =] theorem autActBilin_apply (φ : A ≃ₙₐ[R] A) (θ : A →ₗ[R] A →ₗ[R] V) (x y : A) :
    autActBilin φ θ x y = θ (φ x) (φ y) := rfl

variable {R A V} in
/-- `autActBilin φ` preserves bicommutative 2-cocycles, yielding an `R`-linear automorphism of
$Z^2(A, V)$. -/
def autActCocycle (φ : A ≃ₙₐ[R] A) :
    cocycleSubmodule R A V ≃ₗ[R] cocycleSubmodule R A V where
  toFun θ :=
    ⟨autActBilin φ θ.1,
     ⟨fun x y z ↦ by simp only [autActBilin_apply, map_mul, θ.2.1],
      fun x y z ↦ by simp only [autActBilin_apply, map_mul, θ.2.2]⟩⟩
  invFun θ :=
    ⟨autActBilin φ.symm θ.1,
     ⟨fun x y z ↦ by simp only [autActBilin_apply, map_mul, θ.2.1],
      fun x y z ↦ by simp only [autActBilin_apply, map_mul, θ.2.2]⟩⟩
  left_inv θ := Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp
  right_inv θ := Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

variable {R A V} in
@[simp, grind =] theorem autActCocycle_apply (φ : A ≃ₙₐ[R] A) (θ : cocycleSubmodule R A V)
    (x y : A) : (autActCocycle φ θ : A →ₗ[R] A →ₗ[R] V) x y = θ.1 (φ x) (φ y) := rfl

section AutCohomology
variable [BicommutativeRing A] [IsScalarTower R A A] [SMulCommClass R A A]

variable {R A V} in
/-- `autActCocycle φ` maps coboundaries to coboundaries. -/
theorem autActCocycle_coboundary (φ : A ≃ₙₐ[R] A) (f : A →ₗ[R] V) :
    autActCocycle φ (coboundaryMap R A V f) =
      coboundaryMap R A V (f.comp (NonAssocAlgebra.toLinearEquiv φ).toLinearMap) := by
  apply Subtype.ext; ext x y
  simp [NonAssocAlgebra.toLinearEquiv_apply, map_mul]

variable {R A V} in
/-- `autActCocycle φ` leaves $B^2(A, V)$ invariant. -/
theorem map_coboundarySubmodule_autActCocycle (φ : A ≃ₙₐ[R] A) :
    (coboundarySubmodule R A V).map (autActCocycle φ).toLinearMap = coboundarySubmodule R A V := by
  ext θ
  simp only [Submodule.mem_map, mem_coboundarySubmodule_iff]
  constructor
  · rintro ⟨ψ, ⟨f, hf⟩, rfl⟩
    refine ⟨f.comp (NonAssocAlgebra.toLinearEquiv φ).toLinearMap, fun x y ↦ ?_⟩
    simp only [LinearEquiv.coe_coe, autActCocycle_apply, LinearMap.comp_apply,
      NonAssocAlgebra.toLinearEquiv_apply, map_mul, hf]
  · rintro ⟨f, hf⟩
    refine ⟨autActCocycle φ.symm θ, ⟨f.comp (NonAssocAlgebra.toLinearEquiv φ.symm).toLinearMap,
      fun x y ↦ ?_⟩, ?_⟩
    · change θ.1 (φ.symm x) (φ.symm y) = f (φ.symm (x * y))
      rw [hf, map_mul φ.symm]
    · exact (autActCocycle φ).apply_symm_apply θ

variable {R A V} in
/-- Induced `R`-linear automorphism of $H^2(A, V)$ associated to `φ : A ≃ₙₐ[R] A`. -/
def autActCohomology (φ : A ≃ₙₐ[R] A) :
    SecondCohomology R A V ≃ₗ[R] SecondCohomology R A V :=
  Submodule.Quotient.equiv (coboundarySubmodule R A V) (coboundarySubmodule R A V)
    (autActCocycle φ) (map_coboundarySubmodule_autActCocycle φ)

variable {R A V} in
@[simp, grind =] theorem autActCohomology_mk (φ : A ≃ₙₐ[R] A) (θ : cocycleSubmodule R A V) :
    autActCohomology φ (mkCohomology R A V θ) = mkCohomology R A V (autActCocycle φ θ) := rfl

variable {R A V} in
/-- Composition law for the right action of `Aut(A)` on $H^2(A, V)$:
`autActCohomology (φ * ψ) = autActCohomology ψ ∘ autActCohomology φ`. -/
theorem autActCohomology_mul (φ ψ : A ≃ₙₐ[R] A) (c : SecondCohomology R A V) :
    autActCohomology (φ * ψ) c = autActCohomology ψ (autActCohomology φ c) := by
  induction c using Submodule.Quotient.induction_on with | _ θ =>
    change autActCohomology (φ * ψ) (mkCohomology R A V θ) =
      autActCohomology ψ (autActCohomology φ (mkCohomology R A V θ))
    simp only [autActCohomology_mk]
    congr 1

variable {R A V} in
/-- Identity law for the action of `Aut(A)` on $H^2(A, V)$. -/
@[simp, grind =] theorem autActCohomology_one (c : SecondCohomology R A V) :
    autActCohomology (1 : A ≃ₙₐ[R] A) c = c := by
  induction c using Submodule.Quotient.induction_on with | _ θ =>
    change autActCohomology (1 : A ≃ₙₐ[R] A) (mkCohomology R A V θ) = mkCohomology R A V θ
    rw [autActCohomology_mk]
    congr 1

end AutCohomology

variable {R A V} in
/-- Compatibility of `cocycleAnnihilator` with `autActBilin`:
`x ∈ Ann(φ·θ)` iff `φ x ∈ Ann(θ)`. -/
theorem mem_cocycleAnnihilator_autActBilin_iff (φ : A ≃ₙₐ[R] A) (θ : A →ₗ[R] A →ₗ[R] V)
    (x : A) :
    x ∈ cocycleAnnihilator (autActBilin φ θ) ↔ φ x ∈ cocycleAnnihilator θ := by
  simp only [mem_cocycleAnnihilator_iff, autActBilin_apply]
  exact ⟨fun h y ↦ by simpa using h (φ.symm y), fun h y ↦ h (φ y)⟩

end Cohomology

/-! ### 5. Central extensions of bicommutative algebras -/

section CentralExt
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- The central extension $A_\theta = A \oplus V$ of a non-associative `R`-algebra `A` by an
`R`-module `V` with bilinear cocycle `θ : A →ₗ[R] A →ₗ[R] V`, endowed with multiplication
`(a₁, v₁) * (a₂, v₂) = (a₁ * a₂, θ a₁ a₂)`. -/
@[ext]
structure CentralExt (θ : A →ₗ[R] A →ₗ[R] V) where
  /-- Component in the base algebra `A`. -/
  fst : A
  /-- Central component in `V`. -/
  snd : V

namespace CentralExt

variable {θ : A →ₗ[R] A →ₗ[R] V}

/-- Non-unital non-associative ring structure on `CentralExt θ`:
`(a₁, v₁) * (a₂, v₂) = (a₁ * a₂, θ a₁ a₂)`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (CentralExt θ) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  mul x y := ⟨x.fst * y.fst, θ x.fst y.fst⟩
  add_assoc _ _ _ := CentralExt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := CentralExt.ext (zero_add _) (zero_add _)
  add_zero _ := CentralExt.ext (add_zero _) (add_zero _)
  add_comm _ _ := CentralExt.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := CentralExt.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := CentralExt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := CentralExt.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := CentralExt.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := CentralExt.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := CentralExt.ext (by
    change (Int.ofNat (n + 1)) • x.fst = (Int.ofNat n) • x.fst + x.fst
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
    (by
    change (Int.ofNat (n + 1)) • x.snd = (Int.ofNat n) • x.snd + x.snd
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := CentralExt.ext (by
    change (Int.negSucc n) • x.fst = -((Int.ofNat (n + 1)) • x.fst)
    rw [Int.ofNat_eq_natCast, negSucc_zsmul, natCast_zsmul])
    (by
    change (Int.negSucc n) • x.snd = -((Int.ofNat (n + 1)) • x.snd)
    rw [Int.ofNat_eq_natCast, negSucc_zsmul, natCast_zsmul])
  left_distrib x y z := CentralExt.ext (mul_add _ _ _) (map_add (θ x.fst) y.fst z.fst)
  right_distrib x y z := CentralExt.ext (add_mul _ _ _)
    (by change θ (x.fst + y.fst) z.fst = θ x.fst z.fst + θ y.fst z.fst
        rw [map_add, LinearMap.add_apply])
  zero_mul x := CentralExt.ext (zero_mul _) (by change θ 0 x.fst = 0; simp)
  mul_zero x := CentralExt.ext (mul_zero _) (by change θ x.fst 0 = 0; simp)

/-- `R`-module structure on `CentralExt θ`. -/
instance instModule : Module R (CentralExt θ) where
  smul r x := ⟨r • x.fst, r • x.snd⟩
  one_smul _ := CentralExt.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := CentralExt.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := CentralExt.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := CentralExt.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := CentralExt.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := CentralExt.ext (zero_smul _ _) (zero_smul _ _)

@[simp, grind =] theorem zero_fst : (0 : CentralExt θ).fst = 0 := rfl

@[simp, grind =] theorem zero_snd : (0 : CentralExt θ).snd = 0 := rfl

@[simp, grind =] theorem add_fst (x y : CentralExt θ) : (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] theorem add_snd (x y : CentralExt θ) : (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] theorem neg_fst (x : CentralExt θ) : (-x).fst = -x.fst := rfl

@[simp, grind =] theorem neg_snd (x : CentralExt θ) : (-x).snd = -x.snd := rfl

@[simp, grind =] theorem sub_fst (x y : CentralExt θ) : (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =] theorem sub_snd (x y : CentralExt θ) : (x - y).snd = x.snd - y.snd := rfl

@[simp, grind =] theorem smul_fst (r : R) (x : CentralExt θ) : (r • x).fst = r • x.fst := rfl

@[simp, grind =] theorem smul_snd (r : R) (x : CentralExt θ) : (r • x).snd = r • x.snd := rfl

@[simp, grind =] theorem mul_fst (x y : CentralExt θ) : (x * y).fst = x.fst * y.fst := rfl

@[simp, grind =] theorem mul_snd (x y : CentralExt θ) : (x * y).snd = θ x.fst y.fst := rfl

@[simp] theorem eta (x : CentralExt θ) : (⟨x.fst, x.snd⟩ : CentralExt θ) = x := rfl

@[simp, grind =] theorem mk_zero : (⟨0, 0⟩ : CentralExt θ) = 0 := rfl

@[simp, grind =] theorem mk_add (a₁ a₂ : A) (v₁ v₂ : V) :
    (⟨a₁, v₁⟩ + ⟨a₂, v₂⟩ : CentralExt θ) = ⟨a₁ + a₂, v₁ + v₂⟩ := rfl

@[simp, grind =] theorem mk_neg (a : A) (v : V) :
    (-⟨a, v⟩ : CentralExt θ) = ⟨-a, -v⟩ := rfl

@[simp, grind =] theorem mk_sub (a₁ a₂ : A) (v₁ v₂ : V) :
    (⟨a₁, v₁⟩ - ⟨a₂, v₂⟩ : CentralExt θ) = ⟨a₁ - a₂, v₁ - v₂⟩ := rfl

@[simp, grind =] theorem mk_smul (r : R) (a : A) (v : V) :
    (r • ⟨a, v⟩ : CentralExt θ) = ⟨r • a, r • v⟩ := rfl

@[simp, grind =] theorem mk_mul (a₁ a₂ : A) (v₁ v₂ : V) :
    (⟨a₁, v₁⟩ * ⟨a₂, v₂⟩ : CentralExt θ) = ⟨a₁ * a₂, θ a₁ a₂⟩ := rfl

/-- Scalar tower compatibility for `CentralExt θ`. -/
instance instIsScalarTower [IsScalarTower R A A] :
    IsScalarTower R (CentralExt θ) (CentralExt θ) where
  smul_assoc r x y := CentralExt.ext (smul_mul_assoc r x.fst y.fst) (by simp)

/-- Right scalar compatibility for `CentralExt θ`. -/
instance instSMulCommClass [SMulCommClass R A A] :
    SMulCommClass R (CentralExt θ) (CentralExt θ) where
  smul_comm r x y := CentralExt.ext (mul_smul_comm r x.fst y.fst).symm (by simp)

/-- Underlying `R`-linear equivalence `CentralExt θ ≃ₗ[R] A × V`. -/
def toProdLinearEquiv : CentralExt θ ≃ₗ[R] A × V where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toProdLinearEquiv_apply (x : CentralExt θ) :
    toProdLinearEquiv x = (x.fst, x.snd) := rfl

@[simp, grind =] theorem toProdLinearEquiv_symm_apply (p : A × V) :
    (toProdLinearEquiv (θ := θ)).symm p = ⟨p.1, p.2⟩ := rfl

/-- Projection homomorphism `CentralExt θ →ₙₐ[R] A`. -/
def fstHom : CentralExt θ →ₙₐ[R] A where
  toFun := fst
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem fstHom_apply (x : CentralExt θ) : fstHom x = x.fst := rfl

/-- Projection as an `R`-linear map `CentralExt θ →ₗ[R] A`. -/
def fstLinear : CentralExt θ →ₗ[R] A where
  toFun := fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem fstLinear_apply (x : CentralExt θ) : fstLinear x = x.fst := rfl

/-- Canonical central inclusion `V →ₗ[R] CentralExt θ`. -/
def inrLinear : V →ₗ[R] CentralExt θ where
  toFun v := ⟨0, v⟩
  map_add' _ _ := CentralExt.ext (zero_add 0).symm rfl
  map_smul' _ _ := CentralExt.ext (smul_zero _).symm rfl

@[simp, grind =] theorem inrLinear_apply (v : V) : inrLinear (θ := θ) v = ⟨0, v⟩ := rfl

/-- The annihilator of `CentralExt θ` consists precisely of `(a, v)` with
`a ∈ cocycleAnnihilator θ ⊓ annihilator R A`. -/
theorem mem_annihilator_iff [IsScalarTower R A A] [SMulCommClass R A A] (x : CentralExt θ) :
    x ∈ NonAssocAlgebra.annihilator R (CentralExt θ) ↔
      x.fst ∈ cocycleAnnihilator θ ⊓ NonAssocAlgebra.annihilator R A := by
  simp only [NonAssocAlgebra.mem_annihilator_iff, Submodule.mem_inf, mem_cocycleAnnihilator_iff]
  constructor
  · intro h
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · have h1 := h ⟨y, 0⟩
      exact ⟨congrArg snd h1.1, congrArg snd h1.2⟩
    · have h1 := h ⟨y, 0⟩
      exact ⟨congrArg fst h1.1, congrArg fst h1.2⟩
  · rintro ⟨hθ, hA⟩ y
    exact ⟨CentralExt.ext (hA y.fst).1 (hθ y.fst).1, CentralExt.ext (hA y.fst).2 (hθ y.fst).2⟩

/-- Central extension of a nilpotent algebra is nilpotent. -/
theorem isNilpotent
    (hA : NonAssocAlgebra.IsNilpotent R A) :
    NonAssocAlgebra.IsNilpotent R (CentralExt θ) := by
  obtain ⟨k, hk, hbot⟩ := hA
  have hfst : ∀ m : ℕ, 1 ≤ m →
      (NonAssocAlgebra.lowerPower R (CentralExt θ) m).map fstLinear ≤
        NonAssocAlgebra.lowerPower R A m := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | m
      · omega
      · rw [NonAssocAlgebra.lowerPower_one, NonAssocAlgebra.lowerPower_one]; exact le_top
      · rw [NonAssocAlgebra.lowerPower_eq_iSup R (CentralExt θ) (by omega),
          NonAssocAlgebra.lowerPower_eq_iSup R A (by omega), Submodule.map_iSup]
        refine iSup_le fun i ↦ ?_
        rw [Submodule.map_iSup]
        refine iSup_le fun hi ↦ ?_
        have hi' := Finset.mem_Ico.mp hi
        rw [Submodule.map_le_iff_le_comap, NonAssocAlgebra.mulSubmodule_le_iff]
        intro x hx y hy
        have hx' : x.fst ∈ NonAssocAlgebra.lowerPower R A i :=
          ih i (by omega) hi'.1 ⟨x, hx, rfl⟩
        have hy' : y.fst ∈ NonAssocAlgebra.lowerPower R A (m + 2 - i) :=
          ih (m + 2 - i) (by omega) (by omega) ⟨y, hy, rfl⟩
        rw [Submodule.mem_comap, fstLinear_apply, mul_fst]
        exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
          (NonAssocAlgebra.mul_mem_mulSubmodule hx' hy'))
  have hk_zero : ∀ x ∈ NonAssocAlgebra.lowerPower R (CentralExt θ) k, x.fst = 0 := fun x hx ↦ by
    have hmem : x.fst ∈ NonAssocAlgebra.lowerPower R A k := hfst k hk ⟨x, hx, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact hmem
  refine ⟨2 * k, by omega, ?_⟩
  rw [eq_bot_iff, NonAssocAlgebra.lowerPower_eq_iSup R (CentralExt θ) (by omega)]
  refine iSup₂_le fun i hi ↦ ?_
  simp only [Finset.mem_Ico] at hi
  rw [NonAssocAlgebra.mulSubmodule_le_iff]
  intro x hx y hy
  rw [Submodule.mem_bot]
  by_cases hik : k ≤ i
  · have hx0 : x.fst = 0 := hk_zero x (NonAssocAlgebra.lowerPower_antitone R _ hk hik hx)
    exact CentralExt.ext (by rw [mul_fst, hx0, zero_mul, zero_fst])
      (by rw [mul_snd, hx0, map_zero, LinearMap.zero_apply, zero_snd])
  · have hjk : k ≤ 2 * k - i := by omega
    have hy0 : y.fst = 0 := hk_zero y (NonAssocAlgebra.lowerPower_antitone R _ hk hjk hy)
    exact CentralExt.ext (by rw [mul_fst, hy0, mul_zero, zero_fst])
      (by rw [mul_snd, hy0, map_zero, zero_snd])

/-- Dimension formula for `CentralExt θ`:
`finrank K (CentralExt θ) = finrank K A + finrank K V`. -/
theorem finrank_eq {K : Type*} [Field K] {X W : Type*}
    [NonUnitalNonAssocRing X] [Module K X] [AddCommGroup W] [Module K W]
    [Module.Finite K X] [Module.Finite K W] (θ : X →ₗ[K] X →ₗ[K] W) :
    Module.finrank K (CentralExt θ) = Module.finrank K X + Module.finrank K W := by
  rw [(CentralExt.toProdLinearEquiv (θ := θ)).finrank_eq, Module.finrank_prod]

end CentralExt

end CentralExt

section BicommutativeCentralExt
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [BicommutativeRing A]
  [Module R A] [AddCommGroup V] [Module R V]

/-- A central extension `CentralExt θ` of a bicommutative algebra `A` satisfies the
bicommutative identities if and only if `θ` is a bicommutative 2-cocycle. -/
theorem CentralExt.isBicommutative_iff (θ : A →ₗ[R] A →ₗ[R] V) :
    ((∀ x y z : CentralExt θ, (x * y) * z = (x * z) * y) ∧
      (∀ x y z : CentralExt θ, x * (y * z) = y * (x * z))) ↔ IsCocycle R A V θ := by
  constructor
  · rintro ⟨hR, hL⟩
    refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · exact congrArg CentralExt.snd (hR ⟨a, 0⟩ ⟨b, 0⟩ ⟨c, 0⟩)
    · exact congrArg CentralExt.snd (hL ⟨a, 0⟩ ⟨b, 0⟩ ⟨c, 0⟩)
  · rintro ⟨hR, hL⟩
    refine ⟨fun _ _ _ ↦ CentralExt.ext (BicommutativeRing.mul_right_comm _ _ _) (hR _ _ _),
      fun _ _ _ ↦ CentralExt.ext (BicommutativeRing.mul_left_comm _ _ _) (hL _ _ _)⟩

/-- For any cocycle `θ : cocycleSubmodule R A V`, `CentralExt θ.1` is a bicommutative ring. -/
instance CentralExt.instBicommutativeRing (θ : cocycleSubmodule R A V) :
    BicommutativeRing (CentralExt θ.1) where
  mul_left_comm' _ _ _ :=
    CentralExt.ext (BicommutativeRing.mul_left_comm _ _ _) (θ.2.2 _ _ _)
  mul_right_comm' _ _ _ :=
    CentralExt.ext (BicommutativeRing.mul_right_comm _ _ _) (θ.2.1 _ _ _)

/-- For any cocycle `θ : cocycleSubmodule R A V`, `CentralExt θ.1` is a bicommutative
`R`-algebra. -/
instance CentralExt.instBicommutativeAlgebra [IsScalarTower R A A] [SMulCommClass R A A]
    (θ : cocycleSubmodule R A V) :
    BicommutativeAlgebra R (CentralExt θ.1) where

end BicommutativeCentralExt

end BicommutativeAlgebra

end NonAssocAlgebra

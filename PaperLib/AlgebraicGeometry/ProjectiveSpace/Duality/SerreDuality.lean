module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Duality.CoordEquiv
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Perfect Serre Duality Pairing and Rank Formulas on Projective Space

Building on `PaperLib.AlgebraicGeometry.ProjectiveSpace.Duality.CoordEquiv`, this module
establishes the perfect `R`-bilinear Laurent–Serre duality pairing on projective space
`ℙ_R(b) = Proj (Sym_R M)` over arbitrary commutative rings `R` and the exact rank and `finrank`
formulas over nontrivial commutative rings:
1. Choice-free and chosen `R`-bilinear pairings `Module.Basis.serreDualityPairingOfEquiv` /
   `Module.Basis.serreDualityPairing`, left/right perfectness isomorphisms onto `Module.Dual`
   (`Module.Basis.serreDualityLeftEquiv*`, `Module.Basis.serreDualityRightEquiv*`), and direct
   cohomology equivalence `Module.Basis.cohomologyZeroEquivTop`.
2. Finite freeness (`Module.Basis.free_and_finite_serreDuality_pair`), exact binomial cardinal
   ranks, and `Module.finrank` equalities over nontrivial commutative rings
   (`Module.Basis.rank_cohomology_zero_eq_rank_cohomology_top`,
   `Module.Basis.rank_cohomology_zero_twistingSheaf_int`,
   `Module.Basis.rank_cohomology_top_twistingSheaf_int`,
   `Module.Basis.finrank_cohomology_zero_eq_finrank_cohomology_top`).

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Module.Basis.serreDualityPairingOfEquiv`, `Module.Basis.serreDualityPairing`,
  `Module.Basis.serreDualityLeftEquivOfEquiv`, `Module.Basis.serreDualityRightEquivOfEquiv`,
  `Module.Basis.serreDualityLeftEquiv`, `Module.Basis.serreDualityRightEquiv`,
  `Module.Basis.cohomologyZeroEquivTop`.
* `Module.Basis.free_and_finite_serreDuality_pair`,
  `Module.Basis.rank_cohomology_zero_eq_rank_cohomology_top`,
  `Module.Basis.rank_cohomology_zero_twistingSheaf_eq_natCard`,
  `Module.Basis.rank_cohomology_top_twistingSheaf_eq_natCard`,
  `Module.Basis.rank_cohomology_zero_twistingSheaf_int`,
  `Module.Basis.rank_cohomology_top_twistingSheaf_int`,
  `Module.Basis.finrank_cohomology_zero_eq_finrank_cohomology_top`.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace Module.Basis

open TauCeti.SymmetricAlgebra

/-- Underlying `AddCommMonoid` structure on scheme-module cohomology `Cohomology M i`. -/
@[expose, instance_reducible] def cohomologyAddCommMonoid {X : Scheme.{u}} (M : X.Modules)
    (i : ℕ) : AddCommMonoid (Cohomology M i) :=
  inferInstance

attribute [local instance 2000] cohomologyAddCommMonoid

/-- Base-ring `R`-module structure on `Cohomology (Proj.twistingSheaf 𝒜 m) i`. -/
@[expose, instance_reducible] def projTwistingCohomologyModule {R M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] (m : ℤ) (i : ℕ) :
    Module R (Cohomology (Proj.twistingSheaf (homogeneousSubmodule R M) m) i) :=
  cohomologyBaseModule R (Proj (homogeneousSubmodule R M))
    (Proj.twistingSheaf (homogeneousSubmodule R M) m) i

attribute [local instance 2000] projTwistingCohomologyModule

private lemma nontrivial_of_card_eq_succ {κ : Type*} [Fintype κ] {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) : Nontrivial κ :=
  Fintype.one_lt_card_iff_nontrivial.mp (hκ ▸ Nat.succ_lt_succ hn)

private def finsuppKroneckerLeftEquiv {R : Type*} [CommRing R] {α β : Type*} [Finite α]
    (δ : α ≃ β) : (α →₀ R) ≃ₗ[R] Module.Dual R (β →₀ R) :=
  (Finsupp.linearEquivFunOnFinite R R α).trans
    ((LinearEquiv.funCongrLeft R R δ.symm).trans (Finsupp.llift R R R β))

@[simp] private lemma finsuppKroneckerLeftEquiv_apply {R : Type*} [CommRing R] {α β : Type*}
    [Fintype α] (δ : α ≃ β) (f : α →₀ R) (g : β →₀ R) :
    finsuppKroneckerLeftEquiv δ f g = ∑ a : α, f a * g (δ a) := by
  let _ : Fintype β := Fintype.ofEquiv α δ
  simp only [finsuppKroneckerLeftEquiv, LinearEquiv.trans_apply, Finsupp.llift_apply,
    Finsupp.lift_apply]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), ← Equiv.sum_comp δ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [LinearEquiv.funCongrLeft_apply, mul_comm]

private def finsuppKroneckerPairing {R : Type*} [CommRing R] {α β : Type*} [Finite α]
    (δ : α ≃ β) : (α →₀ R) →ₗ[R] (β →₀ R) →ₗ[R] R :=
  (finsuppKroneckerLeftEquiv (R := R) δ).toLinearMap

@[simp, grind =] private lemma finsuppKroneckerPairing_apply {R : Type*} [CommRing R]
    {α β : Type*} [Fintype α] (δ : α ≃ β) (f : α →₀ R) (g : β →₀ R) :
    finsuppKroneckerPairing δ f g = ∑ a : α, f a * g (δ a) := finsuppKroneckerLeftEquiv_apply δ f g

private def finsuppKroneckerRightEquiv {R : Type*} [CommRing R] {α β : Type*} [Finite α]
    (δ : α ≃ β) : (β →₀ R) ≃ₗ[R] Module.Dual R (α →₀ R) :=
  have : Finite β := Finite.of_equiv α δ
  finsuppKroneckerLeftEquiv (R := R) δ.symm

@[simp] private lemma finsuppKroneckerRightEquiv_apply {R : Type*} [CommRing R] {α β : Type*}
    [Fintype α] (δ : α ≃ β) (g : β →₀ R) (f : α →₀ R) :
    finsuppKroneckerRightEquiv δ g f = ∑ a : α, f a * g (δ a) := by
  let _ : Fintype β := Fintype.ofEquiv α δ
  simp only [finsuppKroneckerRightEquiv, finsuppKroneckerLeftEquiv_apply]
  refine (Equiv.sum_comp δ fun b ↦ g b * f (δ.symm b)).symm.trans ?_
  exact Finset.sum_congr rfl fun a _ ↦ by rw [δ.symm_apply_apply, mul_comm]

private lemma finsuppKroneckerRight_eq_left {R : Type*} [CommRing R] {α β : Type*} [Finite α]
    (δ : α ≃ β) (f : α →₀ R) (g : β →₀ R) :
    finsuppKroneckerRightEquiv (R := R) δ g f = finsuppKroneckerPairing (R := R) δ f g := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [finsuppKroneckerRightEquiv_apply, finsuppKroneckerPairing_apply]

private lemma rank_eq_natCard_of_equiv_finsupp {R P : Type u} [CommRing R] [Nontrivial R]
    [AddCommMonoid P] [Module R P] {ι : Type*} [Finite ι] (e : P ≃ₗ[R] (ι →₀ R)) :
    Module.rank R P = (Nat.card ι : Cardinal.{u}) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let c : Module.Basis (ULift.{u} (Fin (Fintype.card ι))) R P :=
    (Finsupp.basisSingleOne.map e.symm).reindex ((Fintype.equivFin ι).trans Equiv.ulift.symm)
  rw [← c.mk_eq_rank'', Cardinal.mk_fintype, Fintype.card_ulift, Fintype.card_fin,
    Nat.card_eq_fintype_card]

section AbstractPairing

variable {R : Type u} [CommRing R] {P Q : Type u} [AddCommMonoid P]
  [AddCommMonoid Q] [Module R P] [Module R Q]
  {α β : Type*} [Finite α]

private def pairingOfCoordEquiv (δ : α ≃ β) (μ : P ≃ₗ[R] (α →₀ R)) (τ : Q ≃ₗ[R] (β →₀ R)) :
    P →ₗ[R] Q →ₗ[R] R :=
  (μ.trans ((finsuppKroneckerLeftEquiv (R := R) δ).trans τ.dualMap)).toLinearMap

private lemma pairingOfCoordEquiv_apply (δ : α ≃ β) (μ : P ≃ₗ[R] (α →₀ R))
    (τ : Q ≃ₗ[R] (β →₀ R)) (s : P) (η : Q) :
    pairingOfCoordEquiv δ μ τ s η = (μ s).sum fun a c ↦ c * τ η (δ a) := by
  let _ : Fintype α := Fintype.ofFinite α
  simp only [pairingOfCoordEquiv, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.dualMap_apply, finsuppKroneckerLeftEquiv_apply]
  exact (Finsupp.sum_fintype (μ s) (fun a c ↦ c * τ η (δ a)) fun _ ↦ zero_mul _).symm

private def leftEquivOfCoordEquiv (δ : α ≃ β) (μ : P ≃ₗ[R] (α →₀ R)) (τ : Q ≃ₗ[R] (β →₀ R)) :
    P ≃ₗ[R] Module.Dual R Q :=
  μ.trans ((finsuppKroneckerLeftEquiv (R := R) δ).trans τ.dualMap)

private lemma leftEquivOfCoordEquiv_apply (δ : α ≃ β) (μ : P ≃ₗ[R] (α →₀ R))
    (τ : Q ≃ₗ[R] (β →₀ R)) (s : P) (η : Q) :
    leftEquivOfCoordEquiv δ μ τ s η = pairingOfCoordEquiv δ μ τ s η := rfl

private def rightEquivOfCoordEquiv (δ : α ≃ β) (μ : P ≃ₗ[R] (α →₀ R)) (τ : Q ≃ₗ[R] (β →₀ R)) :
    Q ≃ₗ[R] Module.Dual R P :=
  τ.trans ((finsuppKroneckerRightEquiv (R := R) δ).trans μ.dualMap)

private lemma rightEquivOfCoordEquiv_apply (δ : α ≃ β) (μ : P ≃ₗ[R] (α →₀ R))
    (τ : Q ≃ₗ[R] (β →₀ R)) (η : Q) (s : P) :
    rightEquivOfCoordEquiv δ μ τ η s = pairingOfCoordEquiv δ μ τ s η := by
  simp only [rightEquivOfCoordEquiv, pairingOfCoordEquiv, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, LinearEquiv.dualMap_apply]
  exact finsuppKroneckerRight_eq_left δ (μ s) (τ η)

private def directEquivOfCoordEquiv (δ : α ≃ β) (μ : P ≃ₗ[R] (α →₀ R)) (τ : Q ≃ₗ[R] (β →₀ R)) :
    P ≃ₗ[R] Q :=
  μ.trans ((Finsupp.domLCongr δ).trans τ.symm)

omit [Finite α] in
private lemma rank_eq_of_coordEquiv (δ : α ≃ β) (μ : P ≃ₗ[R] (α →₀ R)) (τ : Q ≃ₗ[R] (β →₀ R)) :
    Module.rank R P = Module.rank R Q :=
  (directEquivOfCoordEquiv δ μ τ).rank_eq

private lemma free_and_finite_pair_of_coordEquiv (δ : α ≃ β) (μ : P ≃ₗ[R] (α →₀ R))
    (τ : Q ≃ₗ[R] (β →₀ R)) :
    Module.Free R P ∧ Module.Finite R P ∧ Module.Free R Q ∧ Module.Finite R Q := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofEquiv α δ
  exact ⟨Module.Free.of_equiv μ.symm, Module.Finite.equiv μ.symm,
    Module.Free.of_equiv τ.symm, Module.Finite.equiv τ.symm⟩

private lemma finrank_pair_of_coordEquiv [Nontrivial R] (δ : α ≃ β) (μ : P ≃ₗ[R] (α →₀ R))
    (τ : Q ≃ₗ[R] (β →₀ R)) :
    Module.Free R P ∧ Module.Finite R P ∧ Module.Free R Q ∧ Module.Finite R Q ∧
      Module.rank R P = Module.rank R Q ∧ Module.finrank R P = Module.finrank R Q ∧
      Module.finrank R P = Nat.card α := by
  obtain ⟨hfP, hfinP, hfQ, hfinQ⟩ := free_and_finite_pair_of_coordEquiv δ μ τ
  exact ⟨hfP, hfinP, hfQ, hfinQ, rank_eq_of_coordEquiv δ μ τ,
    (directEquivOfCoordEquiv δ μ τ).finrank_eq,
    Module.finrank_eq_of_rank_eq (rank_eq_natCard_of_equiv_finsupp μ)⟩

end AbstractPairing

section CommRing

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type*} [Fintype κ]
local notation "𝒜" => homogeneousSubmodule R M

/-- Choice-free $R$-bilinear Laurent–Serre pairing associated to any top-cohomology coordinate
isomorphism $\tau$. -/
def serreDualityPairingOfEquiv [Nontrivial κ] (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (m : ℤ)
    (τ : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n ≃ₗ[R]
      (negativeExponents κ (-(n : ℤ) - 1 - m) →₀ R)) :
    Cohomology (Proj.twistingSheaf 𝒜 m) 0 →ₗ[R]
      Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n →ₗ[R] R :=
  pairingOfCoordEquiv (serreExponentEquiv hκ m) (b.cohomologyZeroCoordEquiv m) τ

/-- Explicit Laurent residue sum formula for `serreDualityPairingOfEquiv` via `Finsupp.sum`
(requiring no manual `Fintype` synthesis on `nonnegativeExponents κ m`). -/
theorem serreDualityPairingOfEquiv_apply [Nontrivial κ] (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (m : ℤ)
    (τ : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n ≃ₗ[R]
      (negativeExponents κ (-(n : ℤ) - 1 - m) →₀ R))
    (s : Cohomology (Proj.twistingSheaf 𝒜 m) 0)
    (η : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n) :
    b.serreDualityPairingOfEquiv hκ m τ s η =
      (b.cohomologyZeroCoordEquiv m s).sum fun α c ↦ c * τ η (serreExponentEquiv hκ m α) :=
  pairingOfCoordEquiv_apply (serreExponentEquiv hκ m) (b.cohomologyZeroCoordEquiv m) τ s η

/-- Choice-free left Serre duality isomorphism onto
$\mathrm{Hom}_R(H^n(\mathbb{P}_R(b), \mathcal{O}(-n - 1 - m)), R)$ over any commutative ring $R$. -/
def serreDualityLeftEquivOfEquiv [Nontrivial κ] (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (m : ℤ)
    (τ : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n ≃ₗ[R]
      (negativeExponents κ (-(n : ℤ) - 1 - m) →₀ R)) :
    Cohomology (Proj.twistingSheaf 𝒜 m) 0 ≃ₗ[R]
      Module.Dual R (Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n) :=
  leftEquivOfCoordEquiv (serreExponentEquiv hκ m) (b.cohomologyZeroCoordEquiv m) τ

/-- Applying `serreDualityLeftEquivOfEquiv` evaluates the pairing `serreDualityPairingOfEquiv` in
its left slot. -/
@[simp, grind =] theorem serreDualityLeftEquivOfEquiv_apply [Nontrivial κ] (b : Module.Basis κ R M)
    {n : ℕ} (hκ : Fintype.card κ = n + 1) (m : ℤ)
    (τ : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n ≃ₗ[R]
      (negativeExponents κ (-(n : ℤ) - 1 - m) →₀ R))
    (s : Cohomology (Proj.twistingSheaf 𝒜 m) 0)
    (η : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n) :
    b.serreDualityLeftEquivOfEquiv hκ m τ s η = b.serreDualityPairingOfEquiv hκ m τ s η :=
  leftEquivOfCoordEquiv_apply (serreExponentEquiv hκ m) (b.cohomologyZeroCoordEquiv m) τ s η

/-- Choice-free right Serre duality isomorphism onto
$\mathrm{Hom}_R(H^0(\mathbb{P}_R(b), \mathcal{O}(m)), R)$ over any commutative ring $R$. -/
def serreDualityRightEquivOfEquiv [Nontrivial κ] (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (m : ℤ)
    (τ : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n ≃ₗ[R]
      (negativeExponents κ (-(n : ℤ) - 1 - m) →₀ R)) :
    Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n ≃ₗ[R]
      Module.Dual R (Cohomology (Proj.twistingSheaf 𝒜 m) 0) :=
  rightEquivOfCoordEquiv (serreExponentEquiv hκ m) (b.cohomologyZeroCoordEquiv m) τ

/-- Applying `serreDualityRightEquivOfEquiv` evaluates the pairing `serreDualityPairingOfEquiv` in
its right slot. -/
@[simp, grind =] theorem serreDualityRightEquivOfEquiv_apply [Nontrivial κ] (b : Module.Basis κ R M)
    {n : ℕ} (hκ : Fintype.card κ = n + 1) (m : ℤ)
    (τ : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n ≃ₗ[R]
      (negativeExponents κ (-(n : ℤ) - 1 - m) →₀ R))
    (η : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n)
    (s : Cohomology (Proj.twistingSheaf 𝒜 m) 0) :
    b.serreDualityRightEquivOfEquiv hκ m τ η s = b.serreDualityPairingOfEquiv hκ m τ s η :=
  rightEquivOfCoordEquiv_apply (serreExponentEquiv hκ m) (b.cohomologyZeroCoordEquiv m) τ η s

/-- The $R$-bilinear Laurent–Serre duality pairing on projective space for every $m \in \mathbb{Z}$.
-/
def serreDualityPairing (b : Module.Basis κ R M) {n : ℕ} (hκ : Fintype.card κ = n + 1)
    (hn : 1 ≤ n) (m : ℤ) :
    Cohomology (Proj.twistingSheaf 𝒜 m) 0 →ₗ[R]
      Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n →ₗ[R] R :=
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (hκ ▸ Nat.succ_lt_succ hn)
  b.serreDualityPairingOfEquiv hκ m (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1 - m))

/-- Unfolding equation for `serreDualityPairing` in terms of `serreDualityPairingOfEquiv`. -/
theorem serreDualityPairing_def (b : Module.Basis κ R M) {n : ℕ} (hκ : Fintype.card κ = n + 1)
    (hn : 1 ≤ n) (m : ℤ) :
    b.serreDualityPairing hκ hn m =
      have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (hκ ▸ Nat.succ_lt_succ hn)
      b.serreDualityPairingOfEquiv hκ m
        (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1 - m)) :=
  (rfl)

/-- Explicit Laurent residue sum formula for `serreDualityPairing`. -/
theorem serreDualityPairing_apply (b : Module.Basis κ R M) {n : ℕ} (hκ : Fintype.card κ = n + 1)
    (hn : 1 ≤ n) (m : ℤ)
    (s : Cohomology (Proj.twistingSheaf 𝒜 m) 0)
    (η : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n) :
    b.serreDualityPairing hκ hn m s η =
      have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (hκ ▸ Nat.succ_lt_succ hn)
      (b.cohomologyZeroCoordEquiv m s).sum fun α c ↦
        c * b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1 - m) η (serreExponentEquiv hκ m α) :=
  let _ : Nontrivial κ := nontrivial_of_card_eq_succ hκ hn
  b.serreDualityPairingOfEquiv_apply hκ m
    (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1 - m)) s η

/-- Perfectness of the Serre duality pairing in the left slot for all $m \in \mathbb{Z}$ over any
commutative ring $R$. -/
def serreDualityLeftEquiv (b : Module.Basis κ R M) {n : ℕ} (hκ : Fintype.card κ = n + 1)
    (hn : 1 ≤ n) (m : ℤ) :
    Cohomology (Proj.twistingSheaf 𝒜 m) 0 ≃ₗ[R]
      Module.Dual R (Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n) :=
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (hκ ▸ Nat.succ_lt_succ hn)
  b.serreDualityLeftEquivOfEquiv hκ m (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1 - m))

/-- Unfolding equation for `serreDualityLeftEquiv` in terms of `serreDualityLeftEquivOfEquiv`. -/
theorem serreDualityLeftEquiv_def (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) (m : ℤ) :
    b.serreDualityLeftEquiv hκ hn m =
      have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (hκ ▸ Nat.succ_lt_succ hn)
      b.serreDualityLeftEquivOfEquiv hκ m
        (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1 - m)) :=
  (rfl)

/-- Applying `serreDualityLeftEquiv` evaluates `serreDualityPairing` in its left slot. -/
@[simp, grind =] theorem serreDualityLeftEquiv_apply (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) (m : ℤ)
    (s : Cohomology (Proj.twistingSheaf 𝒜 m) 0)
    (η : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n) :
    b.serreDualityLeftEquiv hκ hn m s η = b.serreDualityPairing hκ hn m s η :=
  let _ : Nontrivial κ := nontrivial_of_card_eq_succ hκ hn
  b.serreDualityLeftEquivOfEquiv_apply hκ m
    (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1 - m)) s η

/-- Perfectness of the Serre duality pairing in the right slot for all $m \in \mathbb{Z}$ over any
commutative ring $R$. -/
def serreDualityRightEquiv (b : Module.Basis κ R M) {n : ℕ} (hκ : Fintype.card κ = n + 1)
    (hn : 1 ≤ n) (m : ℤ) :
    Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n ≃ₗ[R]
      Module.Dual R (Cohomology (Proj.twistingSheaf 𝒜 m) 0) :=
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (hκ ▸ Nat.succ_lt_succ hn)
  b.serreDualityRightEquivOfEquiv hκ m (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1 - m))

/-- Unfolding equation for `serreDualityRightEquiv` in terms of `serreDualityRightEquivOfEquiv`. -/
theorem serreDualityRightEquiv_def (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) (m : ℤ) :
    b.serreDualityRightEquiv hκ hn m =
      have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (hκ ▸ Nat.succ_lt_succ hn)
      b.serreDualityRightEquivOfEquiv hκ m
        (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1 - m)) :=
  (rfl)

/-- Applying `serreDualityRightEquiv` evaluates `serreDualityPairing` in its right slot. -/
@[simp, grind =] theorem serreDualityRightEquiv_apply (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) (m : ℤ)
    (η : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n)
    (s : Cohomology (Proj.twistingSheaf 𝒜 m) 0) :
    b.serreDualityRightEquiv hκ hn m η s = b.serreDualityPairing hκ hn m s η :=
  let _ : Nontrivial κ := nontrivial_of_card_eq_succ hκ hn
  b.serreDualityRightEquivOfEquiv_apply hκ m
    (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1 - m)) η s

/-- Direct $R$-linear equivalence between $H^0(\mathbb{P}_R(b), \mathcal{O}(m))$ and
$H^n(\mathbb{P}_R(b), \mathcal{O}(-n - 1 - m))$ induced by the Laurent exponent bijection. -/
def cohomologyZeroEquivTop (b : Module.Basis κ R M) {n : ℕ} (hκ : Fintype.card κ = n + 1)
    (hn : 1 ≤ n) (m : ℤ) :
    Cohomology (Proj.twistingSheaf 𝒜 m) 0 ≃ₗ[R]
      Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n :=
  have : Nontrivial κ := nontrivial_of_card_eq_succ hκ hn
  directEquivOfCoordEquiv (serreExponentEquiv hκ m) (b.cohomologyZeroCoordEquiv m)
    (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1 - m))

/-- Over any commutative ring $R$, $H^0(\mathbb{P}_R(b), \mathcal{O}(m))$ and
$H^n(\mathbb{P}_R(b), \mathcal{O}(-n - 1 - m))$ have equal cardinal rank for all $m \in \mathbb{Z}$.
-/
theorem rank_cohomology_zero_eq_rank_cohomology_top (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) (m : ℤ) :
    Module.rank R (Cohomology (Proj.twistingSheaf 𝒜 m) 0) =
      Module.rank R (Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n) :=
  have : Nontrivial κ := nontrivial_of_card_eq_succ hκ hn
  rank_eq_of_coordEquiv (serreExponentEquiv hκ m) (b.cohomologyZeroCoordEquiv m)
    (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1 - m))

/-- Both $H^0(\mathbb{P}_R(b), \mathcal{O}(m))$ and
$H^n(\mathbb{P}_R(b), \mathcal{O}(-n - 1 - m))$ are finite free $R$-modules for all
$m \in \mathbb{Z}$. -/
theorem free_and_finite_serreDuality_pair (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) (m : ℤ) :
    Module.Free R (Cohomology (Proj.twistingSheaf 𝒜 m) 0) ∧
      Module.Finite R (Cohomology (Proj.twistingSheaf 𝒜 m) 0) ∧
      Module.Free R (Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n) ∧
      Module.Finite R (Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n) :=
  have : Nontrivial κ := nontrivial_of_card_eq_succ hκ hn
  free_and_finite_pair_of_coordEquiv (serreExponentEquiv hκ m) (b.cohomologyZeroCoordEquiv m)
    (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1 - m))

end CommRing

section NontrivialRing

variable {R M : Type u} [CommRing R] [Nontrivial R] [AddCommMonoid M] [Module R M]
  {κ : Type*} [Fintype κ]
local notation "𝒜" => homogeneousSubmodule R M

/-- Over any nontrivial commutative ring $R$, the cardinal rank of
$H^0(\mathbb{P}_R(b), \mathcal{O}(m))$ equals `Nat.card (nonnegativeExponents κ m)`. -/
theorem rank_cohomology_zero_twistingSheaf_eq_natCard [Nontrivial κ] (b : Module.Basis κ R M)
    (m : ℤ) : Module.rank R (Cohomology (Proj.twistingSheaf 𝒜 m) 0) =
      (Nat.card (nonnegativeExponents κ m) : Cardinal.{u}) :=
  rank_eq_natCard_of_equiv_finsupp (b.cohomologyZeroCoordEquiv m)

/-- Over any nontrivial commutative ring $R$, the cardinal rank of
$H^n(\mathbb{P}_R(b), \mathcal{O}(\ell))$ equals `Nat.card (negativeExponents κ l)`. -/
theorem rank_cohomology_top_twistingSheaf_eq_natCard (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) (l : ℤ) :
    Module.rank R (Cohomology (Proj.twistingSheaf 𝒜 l) n) =
      (Nat.card (negativeExponents κ l) : Cardinal.{u}) :=
  have : Finite (negativeExponents κ l) :=
    Finite.of_equiv _ (negativeExponentsEquivNonnegative κ l).symm
  rank_eq_natCard_of_equiv_finsupp (b.topCohomologyCoordEquiv hκ hn l)

/-- Piecewise binomial rank formula for $H^0(\mathbb{P}_R(b), \mathcal{O}(m))$ over any nontrivial
commutative ring $R$: rank $\binom{j + n}{n}$ for $m = (j : \mathbb{Z}) \ge 0$ and $0$ for $m < 0$.
-/
theorem rank_cohomology_zero_twistingSheaf_int (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) :
    (∀ j : ℕ, Module.rank R (Cohomology (Proj.twistingSheaf 𝒜 (j : ℤ)) 0) =
      ((j + n).choose n : Cardinal.{u})) ∧
      (∀ m : ℤ, m < 0 → Module.rank R (Cohomology (Proj.twistingSheaf 𝒜 m) 0) = 0) :=
  have : Nontrivial κ := nontrivial_of_card_eq_succ hκ hn
  ⟨fun j ↦ (b.rank_cohomology_zero_twistingSheaf_eq_natCard (j : ℤ)).trans
      (congrArg Nat.cast (natCard_nonnegativeExponents_eq_choose hκ j)),
    fun m hm ↦ (b.rank_cohomology_zero_twistingSheaf_eq_natCard m).trans
      ((congrArg Nat.cast (natCard_nonnegativeExponents_of_neg hm)).trans Nat.cast_zero)⟩

/-- Piecewise binomial rank formula for $H^n(\mathbb{P}_R(b), \mathcal{O}(-n - 1 - m))$ over any
nontrivial commutative ring $R$: rank $\binom{j + n}{n}$ for $m = (j : \mathbb{Z}) \ge 0$ and $0$
for $m < 0$. -/
theorem rank_cohomology_top_twistingSheaf_int (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) :
    (∀ j : ℕ,
        Module.rank R (Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - (j : ℤ))) n) =
          ((j + n).choose n : Cardinal.{u})) ∧
      (∀ m : ℤ, m < 0 →
        Module.rank R (Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n) = 0) :=
  let ⟨hpos, hneg⟩ := b.rank_cohomology_zero_twistingSheaf_int hκ hn
  ⟨fun j ↦ (b.rank_cohomology_zero_eq_rank_cohomology_top hκ hn (j : ℤ)).symm.trans (hpos j),
    fun m hm ↦ (b.rank_cohomology_zero_eq_rank_cohomology_top hκ hn m).symm.trans (hneg m hm)⟩

/-- Over any nontrivial commutative ring $R$, the finite free modules
$H^0(\mathbb{P}_R(b), \mathcal{O}(m))$ and $H^n(\mathbb{P}_R(b), \mathcal{O}(-n - 1 - m))$ have
equal `Module.rank` and equal `Module.finrank` equal to `Nat.card (nonnegativeExponents κ m)`. -/
theorem finrank_cohomology_zero_eq_finrank_cohomology_top (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) (m : ℤ) :
    Module.Free R (Cohomology (Proj.twistingSheaf 𝒜 m) 0) ∧
      Module.Finite R (Cohomology (Proj.twistingSheaf 𝒜 m) 0) ∧
      Module.Free R (Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n) ∧
      Module.Finite R (Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n) ∧
      Module.rank R (Cohomology (Proj.twistingSheaf 𝒜 m) 0) =
        Module.rank R (Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n) ∧
      Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 m) 0) =
        Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) n) ∧
      Module.finrank R (Cohomology (Proj.twistingSheaf 𝒜 m) 0) =
        Nat.card (nonnegativeExponents κ m) :=
  have : Nontrivial κ := nontrivial_of_card_eq_succ hκ hn
  finrank_pair_of_coordEquiv (serreExponentEquiv hκ m) (b.cohomologyZeroCoordEquiv m)
    (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1 - m))

end NontrivialRing

end Module.Basis

end
end

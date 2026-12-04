module

public import PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProjective
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Duality.Exponents

import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology

/-!
# Cohomology Coordinate Equivalences and the Canonical Laurent Trace on Projective Space

Building on `PaperLib.AlgebraicGeometry.ProjectiveSpace.Duality.Exponents` and
`PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProjective`, this module establishes the
degree-`0` monomial coordinate isomorphism `Module.Basis.cohomologyZeroCoordEquiv`, the top-degree
Laurent coordinate isomorphism `Module.Basis.topCohomologyCoordEquiv`, top-cohomology vanishing
above degree `-n - 1` (`Module.Basis.subsingleton_cohomology_top_twistingSheaf_of_gt`), and the
canonical Laurent trace isomorphism `Module.Basis.laurentTraceLinearEquiv` over arbitrary
commutative rings `R`.

## Main declarations

* `Module.Basis.cohomologyZeroCoordEquiv`, `Module.Basis.cohomologyZeroCoordEquiv_of_neg`,
  `Module.Basis.cohomologyZeroCoordEquiv_nat_basis`.
* `Module.Basis.nonempty_linearEquiv_cohomology_top_twistingSheaf_of_pos`,
  `Module.Basis.topCohomologyCoordEquiv`,
  `Module.Basis.subsingleton_cohomology_top_twistingSheaf_of_gt`.
* `Module.Basis.laurentTraceLinearEquiv`, `Module.Basis.laurentTraceLinearEquiv_def`,
  `Module.Basis.laurentTraceLinearEquiv_apply`.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace Module.Basis

open TauCeti.SymmetricAlgebra

private def linearEquivOfSubsingleton {R : Type*} [CommRing R] {P Q : Type*} [AddCommMonoid P]
    [AddCommMonoid Q] [Module R P] [Module R Q] [Subsingleton P] [Subsingleton Q] : P ≃ₗ[R] Q where
  toFun := fun _ ↦ 0
  invFun := fun _ ↦ 0
  left_inv := fun _ ↦ Subsingleton.elim _ _
  right_inv := fun _ ↦ Subsingleton.elim _ _
  map_add' := fun _ _ ↦ (add_zero 0).symm
  map_smul' := fun c _ ↦ (smul_zero c).symm

section CommRing

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type*} [Fintype κ]
local notation "𝒜" => homogeneousSubmodule R M

/-- Monomial coordinate isomorphism
$\mu_{b, m} : H^0(\mathbb{P}_R(b), \mathcal{O}(m)) \xrightarrow{\sim} R^{(\mathcal{E}^+_\kappa(m))}$
for every integer $m \in \mathbb{Z}$, agreeing with `cohomologyZeroTwistingSheafBasis` for $m \ge 0$
and the unique zero equivalence when $m < 0$. -/
def cohomologyZeroCoordEquiv [Nontrivial κ] (b : Module.Basis κ R M) (m : ℤ) :
    Cohomology (Proj.twistingSheaf 𝒜 m) 0 ≃ₗ[R] (nonnegativeExponents κ m →₀ R) :=
  if hm : 0 ≤ m then
    Int.toNat_of_nonneg hm ▸ ((cohomologyZeroTwistingSheafBasis m.toNat b).repr.trans
      (Finsupp.domLCongr (R := R) (M := R) (nonnegativeExponentsEquivSym κ m.toNat).symm))
  else
    have : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 m) 0) :=
      subsingleton_cohomology_zero_twistingSheaf_of_neg (not_le.mp hm) b
    have : IsEmpty (nonnegativeExponents κ m) := isEmpty_nonnegativeExponents_of_neg (not_le.mp hm)
    linearEquivOfSubsingleton

/-- For `m < 0`, `cohomologyZeroCoordEquiv` vanishes identically. -/
theorem cohomologyZeroCoordEquiv_of_neg [Nontrivial κ] (b : Module.Basis κ R M) {m : ℤ}
    (hm : m < 0) (s : Cohomology (Proj.twistingSheaf 𝒜 m) 0) :
    b.cohomologyZeroCoordEquiv m s = 0 := by
  have : IsEmpty (nonnegativeExponents κ m) := isEmpty_nonnegativeExponents_of_neg hm
  exact Subsingleton.elim _ _

/-- On nonnegative twists `m = (j : ℤ)`, `cohomologyZeroCoordEquiv` sends each monomial basis
element `cohomologyZeroTwistingSheafBasis j b s` to the indicator `Finsupp.single` at `s`. -/
theorem cohomologyZeroCoordEquiv_nat_basis [Nontrivial κ] (b : Module.Basis κ R M) (j : ℕ)
    (s : Sym κ j) :
    b.cohomologyZeroCoordEquiv (j : ℤ) (cohomologyZeroTwistingSheafBasis j b s) =
      Finsupp.single ((nonnegativeExponentsEquivSym κ j).symm s) 1 := by
  rw [cohomologyZeroCoordEquiv, dite_eq_left (Nat.cast_nonneg j)]
  have hp : Int.toNat_of_nonneg (Nat.cast_nonneg j) = (rfl : ((j : ℤ).toNat : ℤ) = (j : ℤ)) :=
    Subsingleton.elim _ _
  rw [hp]
  change (((cohomologyZeroTwistingSheafBasis j b).repr.trans
    (Finsupp.domLCongr (R := R) (M := R) (nonnegativeExponentsEquivSym κ j).symm))
      (cohomologyZeroTwistingSheafBasis j b s)) = _
  rw [LinearEquiv.trans_apply, Module.Basis.repr_self, Finsupp.domLCongr_single]

/-- Top cohomology $H^n(\mathrm{Proj}(\mathrm{Sym}_R(M)), \mathcal{O}(\ell))$ is isomorphic to the
free $R$-module on `negativeExponents κ l` whenever $\lvert \kappa \rvert = n + 1$ and $1 \le n$. -/
theorem nonempty_linearEquiv_cohomology_top_twistingSheaf_of_pos (b : Module.Basis κ R M)
    {n : ℕ} (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) (l : ℤ) :
    Nonempty (Cohomology (Proj.twistingSheaf 𝒜 l) n ≃ₗ[R] (negativeExponents κ l →₀ R)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact b.nonempty_linearEquiv_cohomology_top_twistingSheaf l hκ

/-- Chosen top-cohomology Laurent coordinate isomorphism
$H^n(\mathbb{P}_R(b), \mathcal{O}(\ell)) \xrightarrow{\sim} R^{(\mathcal{E}^-_\kappa(\ell))}$.
All pairing and duality constructions below are also given choice-freely in `*OfEquiv` form. -/
def topCohomologyCoordEquiv (b : Module.Basis κ R M) {n : ℕ} (hκ : Fintype.card κ = n + 1)
    (hn : 1 ≤ n) (l : ℤ) :
    Cohomology (Proj.twistingSheaf 𝒜 l) n ≃ₗ[R] (negativeExponents κ l →₀ R) :=
  (b.nonempty_linearEquiv_cohomology_top_twistingSheaf_of_pos hκ hn l).some

/-- Vanishing of top cohomology $H^n(\mathrm{Proj}(\mathrm{Sym}_R(M)), \mathcal{O}(\ell)) = 0$
for all $\ell > -n - 1$. -/
theorem subsingleton_cohomology_top_twistingSheaf_of_gt (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) {l : ℤ} (hl : -(n : ℤ) - 1 < l) :
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 l) n) :=
  b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
    (by rw [hκ]; push_cast; omega) (by omega)

/-- Canonical Laurent trace isomorphism
$\mathrm{tr}_b : H^n(\mathrm{Proj}(\mathrm{Sym}_R(M)), \mathcal{O}(-n - 1)) \xrightarrow{\sim} R$.
-/
def laurentTraceLinearEquiv (b : Module.Basis κ R M) {n : ℕ} (hκ : Fintype.card κ = n + 1)
    (hn : 1 ≤ n) : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1)) n ≃ₗ[R] R :=
  laurentTraceLinearEquivOfEquiv hκ (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1))

/-- Unfolding equation for `laurentTraceLinearEquiv`. -/
theorem laurentTraceLinearEquiv_def (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) :
    b.laurentTraceLinearEquiv hκ hn =
      laurentTraceLinearEquivOfEquiv hκ (b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1)) := by rfl

@[simp, grind =] theorem laurentTraceLinearEquiv_apply (b : Module.Basis κ R M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n)
    (η : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1)) n) :
    b.laurentTraceLinearEquiv hκ hn η =
      b.topCohomologyCoordEquiv hκ hn (-(n : ℤ) - 1) η
        ((negativeExponentsCast (κ := κ) (by rw [hκ]; push_cast; ring)).symm
          (topResidueExponent κ)) :=
  laurentTraceLinearEquivOfEquiv_apply hκ _ η

end CommRing

end Module.Basis

end
end

module

public import PaperLib.Combinatorics.MatroidHodge.FreeCoextension
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Singular.BettiNumber

import PaperLib.Combinatorics.MatroidHodge.OrlikSolomonProof
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Orlik–Solomon Arrangement Cohomology and Matroid Betti Numbers

Canonical rational singular cohomology Betti numbers `rationalCohomologyBetti`, complex hyperplane
arrangement complements `Submodule.arrangementComplement` and `Submodule.projArrangementComplement`,
the Orlik–Solomon Betti property `Submodule.SatisfiesOrlikSolomonBetti`, (under standard Lean
axioms)
base-case
witnesses (empty ground set, non-loopless arrangements, and the nontrivial $U_{1, 1}$ punctured
complex line $\mathbb{C}^\times \simeq S^1$), a sharpness under standard Lean axioms
counterexample for the loopless
hypothesis in the Whitney-number formula, the canonical Brieskorn / Orlik–Solomon megatheorem
`Submodule.orlik_solomon_betti`, and its standard `@[megatheorem_corollary]` consequences.

## Main declarations
- `rationalCohomologyBetti`, `rationalCohomologyBetti_def`,
  `rationalCohomologyBetti_eq_bettiNumber`, `finite_rationalSingularCohomology_of_isEmpty`,
  `rationalCohomologyBetti_of_isEmpty`, `finite_rationalSingularCohomology_of_contractibleSpace`,
  `rationalCohomologyBetti_of_contractibleSpace`,
  `ContinuousMap.HomotopyEquiv.finite_rationalSingularCohomology_iff`,
  `ContinuousMap.HomotopyEquiv.rationalCohomologyBetti_eq`,
  `Homeomorph.finite_rationalSingularCohomology_iff`, `Homeomorph.rationalCohomologyBetti_eq`.
- `Submodule.arrangementComplement`, `Submodule.arrangementComplement_def`,
  `Submodule.projArrangementComplement`, `Submodule.projArrangementComplement_def`,
  `Submodule.projArrangementComplement_mem_iff`, `Submodule.SatisfiesOrlikSolomonBetti`,
  `Submodule.satisfiesOrlikSolomonBetti_def`, `Submodule.satisfiesOrlikSolomonBetti_iff`,
  `Submodule.SatisfiesOrlikSolomonBetti.of_coordEquiv`.
- Witnesses and sharpness (under standard Lean axioms) counterexample:
  `Submodule.satisfiesOrlikSolomonBetti_of_isEmpty`,
  `Submodule.satisfiesOrlikSolomonBetti_of_not_loopless`,
  `Submodule.satisfiesOrlikSolomonBetti_top_fin_one`,
  `Submodule.exists_not_loopless_betti_ne_unsignedWhitneyFirst`.
- Canonical megatheorem and corollaries: `Submodule.orlik_solomon_betti`,
  `Submodule.orlik_solomon_betti_all`,
  `Submodule.rationalCohomologyBetti_arrangementComplement_of_loopless`,
  `Submodule.rationalCohomologyBetti_projArrangementComplement`,
  `Submodule.rationalCohomologyBetti_arrangementComplement_eq_add_proj`,
  `Submodule.rationalCohomologyBetti_projArrangementComplement_top`,
  `Submodule.eulerChar_projArrangementComplement_eq_eval_one_reducedCharPoly`,
  `Submodule.eulerChar_projArrangementComplement_eq_crapoBeta`,
  `Submodule.rationalCohomologyBetti_arrangementComplement_eq_tuttePoly`.
-/

@[expose] public section

open CategoryTheory Polynomial Set

universe u

/-! ### 1. Canonical Rational Singular Cohomology Betti Numbers -/
section RationalCohomologyBetti

/-- The `i`-th rational singular cohomology Betti number $\dim_{\mathbb{Q}} H^i(X; \mathbb{Q})$
of a topological space `X : Type u`, computed via `TopCat.singularCohomology` over `ULift.{u} ℚ`. -/
noncomputable def rationalCohomologyBetti (X : Type u) [TopologicalSpace X] (i : ℕ) : ℕ :=
  Module.finrank (ULift.{u} ℚ) ((TopCat.of X).singularCohomology
    (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
    (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i)

/-- Definitional unfolding of `rationalCohomologyBetti`. -/
lemma rationalCohomologyBetti_def (X : Type u) [TopologicalSpace X] (i : ℕ) :
    rationalCohomologyBetti X i = Module.finrank (ULift.{u} ℚ) ((TopCat.of X).singularCohomology
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i) := rfl

/-- By universal coefficients over `ULift.{u} ℚ`, `rationalCohomologyBetti X i` agrees with the
singular homology Betti number `TauCeti.bettiNumber (ULift.{u} ℚ) X i`. -/
theorem rationalCohomologyBetti_eq_bettiNumber (X : Type u) [TopologicalSpace X] (i : ℕ) :
    rationalCohomologyBetti X i = TauCeti.bettiNumber (ULift.{u} ℚ) X i := by
  rw [rationalCohomologyBetti_def, TauCeti.bettiNumber_def]
  exact TopCat.finrank_singularCohomology (TopCat.of X) i

private noncomputable def homotopyEquivCohomologyLinearEquiv {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (i : ℕ) :
    ((TopCat.of Y).singularCohomology (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i) ≃ₗ[ULift.{u} ℚ]
      ((TopCat.of X).singularCohomology (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i) :=
  have := e.isIso_singularCohomologyMap (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))
    (ULift.{u} ℚ) (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i
  (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))
    (k := ULift.{u} ℚ) (M := ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))
    (TopCat.ofHom e.toFun) i)).toLinearEquiv

/-- Finite-dimensionality of rational singular cohomology is homotopy invariant. -/
theorem ContinuousMap.HomotopyEquiv.finite_rationalSingularCohomology_iff {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (i : ℕ) :
    Module.Finite (ULift.{u} ℚ) ((TopCat.of X).singularCohomology
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i) ↔
      Module.Finite (ULift.{u} ℚ) ((TopCat.of Y).singularCohomology
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i) :=
  (Module.Finite.equiv_iff (homotopyEquivCohomologyLinearEquiv e i)).symm

/-- Homotopy equivalent spaces have identical rational singular cohomology Betti numbers. -/
theorem ContinuousMap.HomotopyEquiv.rationalCohomologyBetti_eq {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (i : ℕ) :
    rationalCohomologyBetti X i = rationalCohomologyBetti Y i :=
  (homotopyEquivCohomologyLinearEquiv e i).finrank_eq.symm

/-- Finite-dimensionality of rational singular cohomology is invariant under homeomorphism. -/
theorem Homeomorph.finite_rationalSingularCohomology_iff {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (i : ℕ) :
    Module.Finite (ULift.{u} ℚ) ((TopCat.of X).singularCohomology
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i) ↔
      Module.Finite (ULift.{u} ℚ) ((TopCat.of Y).singularCohomology
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i) :=
  e.toHomotopyEquiv.finite_rationalSingularCohomology_iff i

/-- Homeomorphic spaces have identical rational singular cohomology Betti numbers. -/
theorem Homeomorph.rationalCohomologyBetti_eq {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (i : ℕ) :
    rationalCohomologyBetti X i = rationalCohomologyBetti Y i :=
  e.toHomotopyEquiv.rationalCohomologyBetti_eq i

/-- Rational singular cohomology of an empty space is finite-dimensional in every degree. -/
theorem finite_rationalSingularCohomology_of_isEmpty (X : Type u) [TopologicalSpace X]
    [IsEmpty X] (i : ℕ) :
    Module.Finite (ULift.{u} ℚ) ((TopCat.of X).singularCohomology
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i) := by
  have := ModuleCat.isZero_iff_subsingleton.mp (TauCeti.isZero_singularCohomology_of_isEmpty
    (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
    (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (TopCat.of X) i)
  infer_instance

/-- Every rational singular cohomology Betti number of an empty space is zero. -/
@[simp] theorem rationalCohomologyBetti_of_isEmpty (X : Type u) [TopologicalSpace X]
    [IsEmpty X] (i : ℕ) : rationalCohomologyBetti X i = 0 := by
  have := ModuleCat.isZero_iff_subsingleton.mp (TauCeti.isZero_singularCohomology_of_isEmpty
    (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
    (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (TopCat.of X) i)
  exact Module.finrank_zero_of_subsingleton

private noncomputable def pointRationalCohomologyZeroEquiv :
    ((TopCat.of PUnit.{u + 1}).singularCohomology (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))
      (ULift.{u} ℚ) (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) 0) ≃ₗ[ULift.{u} ℚ] ULift.{u} ℚ :=
  ((TauCeti.singularCohomologyPointZeroIso (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))
      (ULift.{u} ℚ) (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))
      (TopCat.of PUnit.{u + 1})).toLinearEquiv).trans
    (ModuleCat.homLinearEquiv.trans
      (LinearMap.ringLmapEquivSelf (ULift.{u} ℚ) (ULift.{u} ℚ) (ULift.{u} ℚ)))

/-- Rational singular cohomology of a contractible space is finite-dimensional in every degree. -/
theorem finite_rationalSingularCohomology_of_contractibleSpace (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] (i : ℕ) :
    Module.Finite (ULift.{u} ℚ) ((TopCat.of X).singularCohomology
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i) := by
  by_cases hi : i = 0
  · subst hi; obtain ⟨e⟩ := ContractibleSpace.hequiv X PUnit.{u + 1}
    exact (e.finite_rationalSingularCohomology_iff 0).mpr
      (Module.Finite.equiv pointRationalCohomologyZeroEquiv.symm)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (TauCeti.isZero_singularCohomology_of_contractibleSpace
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (TopCat.of X) hi)
    infer_instance

/-- A contractible space has rational Betti number `1` in degree `0` and `0` in positive degrees. -/
@[simp] theorem rationalCohomologyBetti_of_contractibleSpace (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] (i : ℕ) : rationalCohomologyBetti X i = if i = 0 then 1 else 0 := by
  by_cases hi : i = 0
  · subst hi; obtain ⟨e⟩ := ContractibleSpace.hequiv X PUnit.{u + 1}
    rw [ite_eq_left rfl, e.rationalCohomologyBetti_eq 0, rationalCohomologyBetti_def,
      pointRationalCohomologyZeroEquiv.finrank_eq, Module.finrank_self]
  · rw [ite_eq_right hi, rationalCohomologyBetti_def]
    have := ModuleCat.isZero_iff_subsingleton.mp
      (TauCeti.isZero_singularCohomology_of_contractibleSpace
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (TopCat.of X) hi)
    exact Module.finrank_zero_of_subsingleton

end RationalCohomologyBetti

/-! ### 2. Hyperplane Arrangement Complements and `SatisfiesOrlikSolomonBetti` -/
namespace Submodule

/-- The affine hyperplane arrangement complement $\mathring{L} = \{x \in L : \forall e \in E,\;
x_e \neq 0\}$ of a complex subspace $L \le \mathbb{C}^E$, carrying the subtype topology. -/
abbrev arrangementComplement {E : Type u} (L : Submodule ℂ (E → ℂ)) : Type u :=
  {x : L // ∀ e : E, x.1 e ≠ 0}

/-- Definitional unfolding of `Submodule.arrangementComplement`. -/
lemma arrangementComplement_def {E : Type u} (L : Submodule ℂ (E → ℂ)) :
    L.arrangementComplement = {x : L // ∀ e : E, x.1 e ≠ 0} := rfl

/-- The projective hyperplane arrangement complement
$\mathbb{P}\mathring{L} = \{[x] \in \mathbb{P}(L) : \forall e \in E,\; x_e \neq 0\}$
of a complex subspace $L \le \mathbb{C}^E$, carrying the subtype topology of `Projectivization`. -/
abbrev projArrangementComplement {E : Type u} (L : Submodule ℂ (E → ℂ)) : Type u :=
  {p : Projectivization ℂ L // ∀ e : E, p.rep.1 e ≠ 0}

/-- Definitional unfolding of `Submodule.projArrangementComplement`. -/
lemma projArrangementComplement_def {E : Type u} (L : Submodule ℂ (E → ℂ)) :
    L.projArrangementComplement = {p : Projectivization ℂ L // ∀ e : E, p.rep.1 e ≠ 0} := rfl

/-- Well-definedness of `Submodule.projArrangementComplement`: the nonvanishing condition on
`p.rep` for `p = Projectivization.mk ℂ v hv` is equivalent to coordinatewise nonvanishing of `v`,
independent of the choice of homogeneous representative. -/
@[simp] theorem projArrangementComplement_mem_iff {E : Type u} (L : Submodule ℂ (E → ℂ))
    {v : L} (hv : v ≠ 0) :
    (∀ e : E, (Projectivization.mk ℂ v hv).rep.1 e ≠ 0) ↔ ∀ e : E, v.1 e ≠ 0 := by
  have hmk : Projectivization.mk ℂ (Projectivization.mk ℂ v hv).rep
      (Projectivization.rep_ne_zero _) = Projectivization.mk ℂ v hv := Projectivization.mk_rep _
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
  have hcoord (e : E) : (a : ℂ) * v.1 e = (Projectivization.mk ℂ v hv).rep.1 e := by
    simpa [Units.smul_def, smul_eq_mul] using congrArg (fun w : L ↦ w.1 e) ha
  exact ⟨fun h e hve ↦ h e (by rw [← hcoord e, hve, mul_zero]),
    fun h e ↦ by rw [← hcoord e]; exact mul_ne_zero a.ne_zero (h e)⟩

/-- The Orlik–Solomon Betti property for a complex subspace $L \le \mathbb{C}^E$ with finite
ground index type $E$ and realized matroid $M = L.\mathrm{realizedMatroid}$ of rank $r$:
1. $H^i(\mathring{L}; \mathbb{Q})$ and $H^i(\mathbb{P}\mathring{L}; \mathbb{Q})$ are
   finite-dimensional over $\mathbb{Q}$ in every degree $i$;
2. $b_i(\mathring{L}) = (-1)^i [t^{r - i}] \chi_M(t)$ for $i \le r$ and $0$ for $i > r$;
3. $b_i(\mathbb{P}\mathring{L}) = \mu^i(M)$ for $i < r$ and $0$ for $i \ge r$. -/
def SatisfiesOrlikSolomonBetti {E : Type u} (L : Submodule ℂ (E → ℂ)) : Prop :=
  (∀ i : ℕ, Module.Finite (ULift.{u} ℚ) ((TopCat.of L.arrangementComplement).singularCohomology
    (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
    (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i)) ∧
  (∀ i : ℕ, Module.Finite (ULift.{u} ℚ) ((TopCat.of L.projArrangementComplement).singularCohomology
    (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
    (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i)) ∧
  (∀ i : ℕ, (rationalCohomologyBetti L.arrangementComplement i : ℤ) =
    if i ≤ L.realizedMatroid.rank then
      (-1 : ℤ) ^ i * L.realizedMatroid.charPoly.coeff (L.realizedMatroid.rank - i) else 0) ∧
  (∀ i : ℕ, (rationalCohomologyBetti L.projArrangementComplement i : ℤ) =
    if i < L.realizedMatroid.rank then L.realizedMatroid.reducedCharCoeff i else 0)

/-- Definitional unfolding of `Submodule.SatisfiesOrlikSolomonBetti`. -/
lemma satisfiesOrlikSolomonBetti_def {E : Type u} (L : Submodule ℂ (E → ℂ)) :
    L.SatisfiesOrlikSolomonBetti =
      ((∀ i : ℕ, Module.Finite (ULift.{u} ℚ) ((TopCat.of L.arrangementComplement).singularCohomology
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i)) ∧
      (∀ i : ℕ, Module.Finite (ULift.{u} ℚ)
        ((TopCat.of L.projArrangementComplement).singularCohomology
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i)) ∧
      (∀ i : ℕ, (rationalCohomologyBetti L.arrangementComplement i : ℤ) =
        if i ≤ L.realizedMatroid.rank then
          (-1 : ℤ) ^ i * L.realizedMatroid.charPoly.coeff (L.realizedMatroid.rank - i) else 0) ∧
      (∀ i : ℕ, (rationalCohomologyBetti L.projArrangementComplement i : ℤ) =
        if i < L.realizedMatroid.rank then L.realizedMatroid.reducedCharCoeff i else 0)) := rfl

/-- Logical unfolding of `Submodule.SatisfiesOrlikSolomonBetti`. -/
@[simp, grind =] theorem satisfiesOrlikSolomonBetti_iff {E : Type u}
    (L : Submodule ℂ (E → ℂ)) :
    L.SatisfiesOrlikSolomonBetti ↔
      (∀ i : ℕ, Module.Finite (ULift.{u} ℚ) ((TopCat.of L.arrangementComplement).singularCohomology
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
        (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i)) ∧
      (∀ i : ℕ, Module.Finite (ULift.{u} ℚ)
        ((TopCat.of L.projArrangementComplement).singularCohomology
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (ULift.{u} ℚ)
          (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) i)) ∧
      (∀ i : ℕ, (rationalCohomologyBetti L.arrangementComplement i : ℤ) =
        if i ≤ L.realizedMatroid.rank then
          (-1 : ℤ) ^ i * L.realizedMatroid.charPoly.coeff (L.realizedMatroid.rank - i) else 0) ∧
      (∀ i : ℕ, (rationalCohomologyBetti L.projArrangementComplement i : ℤ) =
        if i < L.realizedMatroid.rank then L.realizedMatroid.reducedCharCoeff i else 0) := Iff.rfl

/-- Under standard Lean axioms, transport of `Submodule.SatisfiesOrlikSolomonBetti` along a
coordinate relabeling
`e : E₁ ≃ E₂`. -/
theorem SatisfiesOrlikSolomonBetti.of_coordEquiv {E₁ E₂ : Type u}
    (e : E₁ ≃ E₂) {L : Submodule ℂ (E₁ → ℂ)}
    (hOS : (L.map (LinearEquiv.funCongrLeft ℂ ℂ e.symm).toLinearMap).SatisfiesOrlikSolomonBetti) :
    L.SatisfiesOrlikSolomonBetti := by
  let φ : (E₁ → ℂ) ≃ₗ[ℂ] (E₂ → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  let L' : Submodule ℂ (E₂ → ℂ) := L.map φ.toLinearMap
  let ψ : L ≃ₗ[ℂ] L' := φ.submoduleMap L
  have hcont_φ : Continuous φ := continuous_pi fun j ↦ continuous_apply (e.symm j)
  have hcont_φ_symm : Continuous φ.symm := by
    have hEq : (φ.symm : (E₂ → ℂ) → E₁ → ℂ) = fun y i ↦ y (e i) :=
      funext fun y ↦ funext fun i ↦ by simp [φ]
    rw [hEq]; exact continuous_pi fun i ↦ continuous_apply (e i)
  let hHomeoL : L ≃ₜ L' :=
    { toEquiv := ψ.toEquiv
      continuous_toFun := (hcont_φ.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hcont_φ_symm.comp continuous_subtype_val).subtype_mk _ }
  have hψ_val (x : L) (j : E₂) : (ψ x).1 j = x.1 (e.symm j) := rfl
  have hmem_arr (x : L) : (∀ j : E₂, (ψ x).1 j ≠ 0) ↔ ∀ i : E₁, x.1 i ≠ 0 :=
    ⟨fun h i ↦ by simpa [hψ_val] using h (e i), fun h j ↦ by rw [hψ_val]; exact h (e.symm j)⟩
  let hHomeoArr : L.arrangementComplement ≃ₜ L'.arrangementComplement :=
    { toFun := fun z ↦ ⟨ψ z.1, (hmem_arr z.1).mpr z.2⟩
      invFun := fun w ↦ ⟨ψ.symm w.1, (hmem_arr (ψ.symm w.1)).mp (by simpa using w.2)⟩
      left_inv := fun z ↦ Subtype.ext (ψ.symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext (ψ.apply_symm_apply w.1)
      continuous_toFun := (hHomeoL.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hHomeoL.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hproj_left (p : Projectivization ℂ L) :
      Projectivization.map ψ.symm.toLinearMap ψ.symm.injective
        (Projectivization.map ψ.toLinearMap ψ.injective p) = p := by
    induction p using Projectivization.ind with | h v hv =>
    rw [Projectivization.map_mk, Projectivization.map_mk]; congr 1; exact ψ.symm_apply_apply v
  have hproj_right (q : Projectivization ℂ L') :
      Projectivization.map ψ.toLinearMap ψ.injective
        (Projectivization.map ψ.symm.toLinearMap ψ.symm.injective q) = q := by
    induction q using Projectivization.ind with | h w hw =>
    rw [Projectivization.map_mk, Projectivization.map_mk]; congr 1; exact ψ.apply_symm_apply w
  have hmem_proj (p : Projectivization ℂ L) :
      (∀ j : E₂, (Projectivization.map ψ.toLinearMap ψ.injective p).rep.1 j ≠ 0) ↔
        ∀ i : E₁, p.rep.1 i ≠ 0 := by
    induction p using Projectivization.ind with | h v hv =>
    rw [Projectivization.map_mk, L'.projArrangementComplement_mem_iff,
      L.projArrangementComplement_mem_iff]; exact hmem_arr v
  let hHomeoProj : L.projArrangementComplement ≃ₜ L'.projArrangementComplement :=
    { toFun := fun p ↦ ⟨Projectivization.map ψ.toLinearMap ψ.injective p.1, (hmem_proj p.1).mpr p.2⟩
      invFun := fun q ↦ ⟨Projectivization.map ψ.symm.toLinearMap ψ.symm.injective q.1,
        (hmem_proj _).mp (by rw [hproj_right q.1]; exact q.2)⟩
      left_inv := fun p ↦ Subtype.ext (hproj_left p.1)
      right_inv := fun q ↦ Subtype.ext (hproj_right q.1)
      continuous_toFun := ((Projectivization.continuous_map ψ.injective hHomeoL.continuous).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((Projectivization.continuous_map ψ.symm.injective hHomeoL.symm.continuous).comp
          continuous_subtype_val).subtype_mk _ }
  have hIso := realizedMatroidIsoOfCoordEquiv L e
  refine ⟨fun i ↦ (hHomeoArr.finite_rationalSingularCohomology_iff i).mpr (hOS.1 i),
    fun i ↦ (hHomeoProj.finite_rationalSingularCohomology_iff i).mpr (hOS.2.1 i),
    fun i ↦ by rw [hHomeoArr.rationalCohomologyBetti_eq i, hOS.2.2.1 i, hIso.rank_eq,
      hIso.charPoly_eq],
    fun i ↦ by rw [hHomeoProj.rationalCohomologyBetti_eq i, hOS.2.2.2 i, hIso.rank_eq,
      hIso.reducedCharCoeff_eq i]⟩

/-! ### 3. Base-Case (under standard Lean axioms) Witnesses and Sharpness Counterexample -/
private lemma eq_emptyOn_of_ground_eq_empty {α : Type*} {M : Matroid α} (hE : M.E = ∅) :
    M = Matroid.emptyOn α :=
  Matroid.ext_indep hE fun I hI ↦ by
    obtain rfl : I = ∅ := Set.subset_empty_iff.mp (hE ▸ hI); simp

private lemma rank_emptyOn_eq_zero (α : Type*) : (Matroid.emptyOn α).rank = 0 := by
  rw [← Matroid.rk_ground, Matroid.emptyOn_ground, Matroid.rk_empty]

/-- Under standard Lean axioms, empty-ground base case: when `E` is empty, $\mathring{L} \simeq
\mathrm{pt}$ is
contractible and $\mathbb{P}\mathring{L} = \emptyset$, so `Submodule.SatisfiesOrlikSolomonBetti`
holds unconditionally. -/
theorem satisfiesOrlikSolomonBetti_of_isEmpty {E : Type u} [IsEmpty E]
    (L : Submodule ℂ (E → ℂ)) : L.SatisfiesOrlikSolomonBetti := by
  have huniqL : Unique L :=
    { default := 0, uniq := fun x ↦ Subtype.ext (funext fun e ↦ isEmptyElim e) }
  have huniqArr : Unique L.arrangementComplement :=
    { default := ⟨0, fun e ↦ isEmptyElim e⟩
      uniq := fun x ↦ Subtype.ext (Subsingleton.elim x.1 0) }
  have hempProj : IsEmpty L.projArrangementComplement := ⟨fun ⟨p, _⟩ ↦ by
    induction p using Projectivization.ind with | h v hv => exact hv (Subsingleton.elim v 0)⟩
  have hMat : L.realizedMatroid = Matroid.emptyOn E :=
    eq_emptyOn_of_ground_eq_empty (Set.eq_empty_of_isEmpty _)
  have hr0 : L.realizedMatroid.rank = 0 := hMat ▸ rank_emptyOn_eq_zero E
  refine ⟨fun i ↦ finite_rationalSingularCohomology_of_contractibleSpace L.arrangementComplement i,
    fun i ↦ finite_rationalSingularCohomology_of_isEmpty L.projArrangementComplement i,
    fun i ↦ ?_, fun i ↦ by rw [rationalCohomologyBetti_of_isEmpty, hr0]; simp⟩
  rw [rationalCohomologyBetti_of_contractibleSpace, hr0, hMat, Matroid.emptyOn_charPoly]
  rcases i with _ | k <;> simp

private lemma exists_isLoop_of_not_loopless {E : Type u} {L : Submodule ℂ (E → ℂ)}
    (hL : ¬ L.realizedMatroid.Loopless) : ∃ e : E, L.realizedMatroid.IsLoop e := by
  rw [L.realizedMatroid_loopless_iff] at hL; push Not at hL
  obtain ⟨e, he⟩ := hL; exact ⟨e, (L.realizedMatroid_isLoop_iff e).mpr he⟩

/-- Under standard Lean axioms, loop base case: whenever `¬ L.realizedMatroid.Loopless`, both
$\mathring{L}$ and
$\mathbb{P}\mathring{L}$ are empty, $\chi_{M(L)} = 0$, and $\overline{\chi}_{M(L)} = 0$, so
`Submodule.SatisfiesOrlikSolomonBetti` holds unconditionally. -/
theorem satisfiesOrlikSolomonBetti_of_not_loopless {E : Type u} [Finite E]
    (L : Submodule ℂ (E → ℂ)) (hL : ¬ L.realizedMatroid.Loopless) :
    L.SatisfiesOrlikSolomonBetti := by
  obtain ⟨e, hloop⟩ := exists_isLoop_of_not_loopless hL
  have he := (L.realizedMatroid_isLoop_iff e).mp hloop
  have hempArr : IsEmpty L.arrangementComplement := ⟨fun ⟨x, hx⟩ ↦ hx e (he x.1 x.2)⟩
  have hempProj : IsEmpty L.projArrangementComplement := ⟨fun ⟨p, hp⟩ ↦ by
    induction p using Projectivization.ind with | h v hv =>
    exact ((L.projArrangementComplement_mem_iff hv).mp hp e) (he v.1 v.2)⟩
  have hcp : L.realizedMatroid.charPoly = 0 := hloop.charPoly_eq_zero
  refine ⟨fun i ↦ finite_rationalSingularCohomology_of_isEmpty L.arrangementComplement i,
    fun i ↦ finite_rationalSingularCohomology_of_isEmpty L.projArrangementComplement i,
    fun i ↦ by rw [rationalCohomologyBetti_of_isEmpty, hcp]; simp,
    fun i ↦ by
      rw [rationalCohomologyBetti_of_isEmpty, Matroid.reducedCharCoeff_def,
        Matroid.reducedCharPoly_def, hcp, zero_divByMonic, coeff_zero, mul_zero]; simp⟩

private noncomputable def puncturedComplexHomotopyEquivSphere :
    ContinuousMap.HomotopyEquiv {z : ℂ // z ≠ 0} (Metric.sphere (0 : ℂ) 1) :=
  let hnorm : ∀ z : {z : ℂ // z ≠ 0}, ‖z.1‖⁻¹ • z.1 ∈ Metric.sphere (0 : ℂ) 1 := fun z ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.2)]
  let toSph : C({z : ℂ // z ≠ 0}, Metric.sphere (0 : ℂ) 1) :=
    ⟨fun z ↦ ⟨‖z.1‖⁻¹ • z.1, hnorm z⟩,
      Continuous.subtype_mk (((continuous_norm.comp continuous_subtype_val).inv₀
        (fun z ↦ norm_ne_zero_iff.mpr z.2)).smul continuous_subtype_val) hnorm⟩
  let toC : C(Metric.sphere (0 : ℂ) 1, {z : ℂ // z ≠ 0}) :=
    ⟨fun w ↦ ⟨w.1, fun h ↦ by
        have hw := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at hw; exact zero_ne_one hw⟩,
      continuous_subtype_val.subtype_mk _⟩
  { toFun := toSph, invFun := toC
    left_inv := ⟨{
      toFun := fun p ↦ ⟨(((1 - (p.1 : ℝ)) * ‖p.2.1‖⁻¹ + (p.1 : ℝ)) : ℝ) • p.2.1, by
        have hpos : 0 < (1 - (p.1 : ℝ)) * ‖p.2.1‖⁻¹ + (p.1 : ℝ) := by
          have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1; have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
          have hinv : 0 < ‖p.2.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr p.2.2)
          rcases eq_or_lt_of_le ht0 with h0 | _
          · rw [← h0]; linarith
          · have : 0 ≤ (1 - (p.1 : ℝ)) * ‖p.2.1‖⁻¹ := mul_nonneg (by linarith) hinv.le; linarith
        exact smul_ne_zero hpos.ne' p.2.2⟩
      continuous_toFun :=
        have h1 : Continuous fun p : unitInterval × {z : ℂ // z ≠ 0} ↦ (p.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        have h2 : Continuous fun p : unitInterval × {z : ℂ // z ≠ 0} ↦ ‖p.2.1‖⁻¹ :=
          (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).inv₀
            fun p ↦ norm_ne_zero_iff.mpr p.2.2
        ((((continuous_const.sub h1).mul h2).add h1).smul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left := fun z ↦ Subtype.ext <| by
        change ((1 - (0 : ℝ)) * ‖z.1‖⁻¹ + 0) • z.1 = ‖z.1‖⁻¹ • z.1; simp
      map_one_left := fun z ↦ Subtype.ext <| by
        change ((1 - (1 : ℝ)) * ‖z.1‖⁻¹ + 1) • z.1 = z.1; simp }⟩
    right_inv := by
      have hcomp : toSph.comp toC = ContinuousMap.id _ := by
        ext w; have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
        change (‖w.1‖⁻¹ • w.1 : ℂ) = w.1; rw [hw, inv_one, one_smul]
      rw [hcomp] }

/-- Under standard Lean axioms, nontrivial $U_{1, 1}$ base case: for `E = Fin 1` and `L = ⊤ :
Submodule ℂ (Fin 1 → ℂ)`,
$\mathring{L} \simeq_t \mathbb{C}^\times \simeq S^1$ has $b_0 = b_1 = 1$, $b_{i \ge 2} = 0$,
and $\mathbb{P}\mathring{L} \simeq_t \mathrm{pt}$ has $b_0 = 1$, $b_{i \ge 1} = 0$, matching
$\chi_{U_{1,1}}(t) = t - 1$ and $\overline{\chi}_{U_{1,1}}(t) = 1$. -/
theorem satisfiesOrlikSolomonBetti_top_fin_one :
    (⊤ : Submodule ℂ (Fin 1 → ℂ)).SatisfiesOrlikSolomonBetti := by
  let L : Submodule ℂ (Fin 1 → ℂ) := ⊤; change L.SatisfiesOrlikSolomonBetti
  have hArrHomeo : L.arrangementComplement ≃ₜ {z : ℂ // z ≠ 0} :=
    { toFun := fun x ↦ ⟨x.1.1 0, x.2 0⟩
      invFun := fun z ↦ ⟨⟨fun _ ↦ z.1, trivial⟩, fun _ ↦ z.2⟩
      left_inv := fun x ↦ Subtype.ext <| Subtype.ext <| funext fun i ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := ((continuous_apply (0 : Fin 1)).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        ((continuous_pi fun _ ↦ continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have hSphereHomeo : Metric.sphere (0 : ℂ) 1 ≃ₜ TopCat.sphere.{0} 1 :=
    (TauCeti.sphereHomeomorphOfFinrankEq (Complex.finrank_real_complex.trans
      (TauCeti.finrank_euclideanSpace_ulift_fin.{0} 2).symm)).trans
      (TauCeti.diskBoundaryHomeomorph.{0} 2).symm
  have hArrHequiv : ContinuousMap.HomotopyEquiv L.arrangementComplement (TopCat.sphere.{0} 1) :=
    hArrHomeo.toHomotopyEquiv.trans
      (puncturedComplexHomotopyEquivSphere.trans hSphereHomeo.toHomotopyEquiv)
  let e₀ : L := ⟨fun _ ↦ 1, trivial⟩
  have he₀_ne : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun v : L ↦ v.1 0) h)
  have huniqProj : Unique L.projArrangementComplement :=
    { default := ⟨Projectivization.mk ℂ e₀ he₀_ne,
        (L.projArrangementComplement_mem_iff he₀_ne).mpr fun _ ↦ one_ne_zero⟩
      uniq := fun ⟨p, hp⟩ ↦ Subtype.ext <| by
        induction p using Projectivization.ind with | h v hv =>
        have hv0 : v.1 0 ≠ 0 := (L.projArrangementComplement_mem_iff hv).mp hp 0
        exact (Projectivization.mk_eq_mk_iff ℂ v e₀ hv he₀_ne).mpr
          ⟨Units.mk0 (v.1 0) hv0, Subtype.ext <| funext fun i ↦ by
            fin_cases i; simp [e₀, Units.smul_def]⟩ }
  have hrk : L.realizedMatroid.rank = 1 := by
    rw [L.realizedMatroid_rank_eq_finrank]
    exact (LinearEquiv.ofTop (⊤ : Submodule ℂ (Fin 1 → ℂ)) rfl).finrank_eq.trans (by simp)
  have hloopless : L.realizedMatroid.Loopless :=
    L.realizedMatroid_loopless_iff.mpr fun _ ↦ ⟨fun _ ↦ 1, trivial, one_ne_zero⟩
  have hcol : L.realizedMatroid.IsColoop (0 : Fin 1) :=
    Matroid.isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ by
      obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hB.ncard_eq_rank, hrk]; omega)
      fin_cases i; exact hi
  have hcon_empty : L.realizedMatroid.contract ({0} : Set (Fin 1)) = Matroid.emptyOn (Fin 1) :=
    eq_emptyOn_of_ground_eq_empty <| by
      rw [Matroid.contract_ground, L.realizedMatroid_ground]; ext i; fin_cases i; simp
  have hcp : L.realizedMatroid.charPoly = X - 1 := by
    rw [hcol.charPoly_eq, hcon_empty, Matroid.emptyOn_charPoly, mul_one]
  have hmu0 : L.realizedMatroid.reducedCharCoeff 0 = 1 :=
    Matroid.reducedCharCoeff_zero L.realizedMatroid (by omega)
  refine ⟨fun i ↦ ?_,
    fun i ↦ finite_rationalSingularCohomology_of_contractibleSpace L.projArrangementComplement i,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hArrHequiv.finite_rationalSingularCohomology_iff i,
      TopCat.finite_singularCohomology_iff (TopCat.sphere.{0} 1) i]
    exact ModuleCat.finite_singularHomology_sphere (ModuleCat.of (ULift.{0} ℚ) (ULift.{0} ℚ)) 1 i
  · rw [hArrHequiv.rationalCohomologyBetti_eq i, rationalCohomologyBetti_eq_bettiNumber,
      TauCeti.bettiNumber_def]
    have hsp := ModuleCat.finrank_singularHomology_sphere
      (ModuleCat.of (ULift.{0} ℚ) (ULift.{0} ℚ)) 1 i
    rw [Module.finrank_self (ULift.{0} ℚ)] at hsp
    change (Module.finrank (ULift.{0} ℚ) _ : ℤ) = _
    rw [hsp, hrk, hcp]; rcases i with _ | _ | k <;> simp [Polynomial.coeff_one]
  · rw [rationalCohomologyBetti_of_contractibleSpace, hrk]; rcases i with _ | k <;> simp [hmu0]

/-- Sharpness (under standard Lean axioms) counterexample: the loopless hypothesis is essential for
the Whitney-number
formula $b_i(\mathring{L}) = w_i^+(M(L))$. On the rank-$1$ coordinate line
$H_0 = \{v \in \mathbb{C}^2 : v_0 = 0\}$, coordinate $0$ is a loop, so $\mathring{H}_0 = \emptyset$
has $b_0(\mathring{H}_0) = 0$, while $w_0^+(M(H_0)) = 1$. -/
theorem exists_not_loopless_betti_ne_unsignedWhitneyFirst :
    ∃ L : Submodule ℂ (Fin 2 → ℂ),
      ¬ L.realizedMatroid.Loopless ∧ L.realizedMatroid.rank = 1 ∧
      rationalCohomologyBetti L.arrangementComplement 0 = 0 ∧
      L.realizedMatroid.unsignedWhitneyFirst 0 = 1 ∧
      (rationalCohomologyBetti L.arrangementComplement 0 : ℤ) ≠
        L.realizedMatroid.unsignedWhitneyFirst 0 := by
  let H₀ : Submodule ℂ (Fin 2 → ℂ) := LinearMap.ker (LinearMap.proj (R := ℂ) (0 : Fin 2))
  have hnotL : ¬ H₀.realizedMatroid.Loopless := fun hL ↦ by
    obtain ⟨x, hx, hx0⟩ := (H₀.realizedMatroid_loopless_iff.mp hL) 0; exact hx0 hx
  have hemp : IsEmpty H₀.arrangementComplement := ⟨fun ⟨x, hx⟩ ↦ hx 0 x.2⟩
  have hEqv : H₀ ≃ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v.1 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨![0, c], rfl⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> [exact v.2.symm; rfl]
      right_inv := fun _ ↦ rfl }
  have hrk : H₀.realizedMatroid.rank = 1 := by
    rw [H₀.realizedMatroid_rank_eq_finrank, hEqv.finrank_eq, Module.finrank_self]
  have hb0 : rationalCohomologyBetti H₀.arrangementComplement 0 = 0 :=
    rationalCohomologyBetti_of_isEmpty H₀.arrangementComplement 0
  have hw0 : H₀.realizedMatroid.unsignedWhitneyFirst 0 = 1 :=
    Matroid.unsignedWhitneyFirst_zero H₀.realizedMatroid
  exact ⟨H₀, hnotL, hrk, hb0, hw0, by rw [hb0, hw0]; norm_num⟩

/-! ### 4. Canonical Orlik–Solomon Megatheorem and Corollaries -/

/-- **Orlik–Solomon Arrangement Cohomology Dimension Theorem** (Brieskorn 1973; Orlik–Solomon 1980,
*Invent. Math.* 56, 167–189): for every finite ground index type `E` and every complex subspace
`L : Submodule ℂ (E → ℂ)` whose realized matroid `L.realizedMatroid` is loopless, the rational
singular cohomologies of the affine complement $\mathring{L}$ and projective complement
$\mathbb{P}\mathring{L}$ are finite-dimensional in every degree with Betti numbers
$b_i(\mathring{L}) = (-1)^i [t^{r - i}] \chi_{M(L)}(t)$ ($i \le r$) and
$b_i(\mathbb{P}\mathring{L}) = \mu^i(M(L))$ ($i < r$), vanishing above those ranges. -/
theorem orlik_solomon_betti {E : Type u} [Finite E] (L : Submodule ℂ (E → ℂ))
    [L.realizedMatroid.Loopless] : L.SatisfiesOrlikSolomonBetti :=
  orlik_solomon_betti_aux L

/-- Combining `Submodule.orlik_solomon_betti` with the (under standard Lean axioms) loop base case
establishes
`Submodule.SatisfiesOrlikSolomonBetti` for every complex subspace `L : Submodule ℂ (E → ℂ)` without
any looplessness assumption. -/
theorem orlik_solomon_betti_all {E : Type u} [Finite E] (L : Submodule ℂ (E → ℂ)) :
    L.SatisfiesOrlikSolomonBetti := by
  by_cases hL : L.realizedMatroid.Loopless
  · exact orlik_solomon_betti L
  · exact satisfiesOrlikSolomonBetti_of_not_loopless L hL

/-- For every complex subspace `L` with loopless realized matroid `M = L.realizedMatroid`, the
affine complement Betti numbers are the unsigned Whitney numbers of the first kind:
$b_i(\mathring{L}) = w_i^+(M)$ for $i \le r(M)$ and $0$ for $i > r(M)$. -/
theorem rationalCohomologyBetti_arrangementComplement_of_loopless {E : Type u} [Finite E]
    (L : Submodule ℂ (E → ℂ)) [L.realizedMatroid.Loopless] (i : ℕ) :
    (rationalCohomologyBetti L.arrangementComplement i : ℤ) =
      if i ≤ L.realizedMatroid.rank then L.realizedMatroid.unsignedWhitneyFirst i else 0 := by
  rw [(orlik_solomon_betti L).2.2.1 i]; split_ifs with hi
  · rw [Matroid.coeff_charPoly_sub_eq_whitneyFirst L.realizedMatroid hi,
      ← Matroid.unsignedWhitneyFirst_def]
  · rfl

/-- For every complex subspace `L : Submodule ℂ (E → ℂ)` (loopless or not), the projective
complement Betti numbers satisfy $b_i(\mathbb{P}\mathring{L}) = \mu^i(M(L))$ for $i < r(M(L))$
and $0$ for $r(M(L)) \le i$. -/
theorem rationalCohomologyBetti_projArrangementComplement {E : Type u} [Finite E]
    (L : Submodule ℂ (E → ℂ)) (i : ℕ) :
    (rationalCohomologyBetti L.projArrangementComplement i : ℤ) =
      if i < L.realizedMatroid.rank then L.realizedMatroid.reducedCharCoeff i else 0 :=
  (orlik_solomon_betti_all L).2.2.2 i

/-- Künneth Betti splitting $b_i(\mathring{L}) = b_{i - 1}(\mathbb{P}\mathring{L}) +
b_i(\mathbb{P}\mathring{L})$ for every complex subspace `L` and every degree `1 ≤ i`, reflecting
the product splitting $\mathring{L} \simeq_t \mathbb{P}\mathring{L} \times \mathbb{C}^\times$. -/
theorem rationalCohomologyBetti_arrangementComplement_eq_add_proj {E : Type u} [Finite E]
    (L : Submodule ℂ (E → ℂ)) {i : ℕ} (hi : 1 ≤ i) :
    rationalCohomologyBetti L.arrangementComplement i =
      rationalCohomologyBetti L.projArrangementComplement (i - 1) +
        rationalCohomologyBetti L.projArrangementComplement i := by
  apply Nat.cast_injective (R := ℤ); push_cast
  by_cases hL : L.realizedMatroid.Loopless
  · rw [rationalCohomologyBetti_arrangementComplement_of_loopless L i,
      rationalCohomologyBetti_projArrangementComplement L (i - 1),
      rationalCohomologyBetti_projArrangementComplement L i]
    rcases Nat.eq_zero_or_pos L.realizedMatroid.rank with hr0 | hrpos
    · rw [hr0]; simp [show ¬ i ≤ 0 by omega]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hrpos
      by_cases hilt : i ≤ d
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
          Matroid.unsignedWhitneyFirst_eq_add_reducedCharCoeff L.realizedMatroid hd hi hilt,
          add_comm]
      · by_cases hieq : i = d + 1
        · subst hieq
          rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), add_zero,
            Nat.add_sub_cancel,
            Matroid.unsignedWhitneyFirst_rank_eq_reducedCharCoeff L.realizedMatroid hd]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · obtain ⟨e, hloop⟩ := exists_isLoop_of_not_loopless hL
    have hOS := satisfiesOrlikSolomonBetti_of_not_loopless L hL
    rw [hOS.2.2.1 i, hOS.2.2.2 (i - 1), hOS.2.2.2 i, hloop.charPoly_eq_zero]
    simp [Matroid.reducedCharCoeff_def, Matroid.reducedCharPoly_def, hloop.charPoly_eq_zero]

/-- Top-degree projective Betti number identity: for every complex subspace `L` with
`1 ≤ L.realizedMatroid.rank`, $b_{r - 1}(\mathbb{P}\mathring{L}) = T_{M(L)}(1, 0)$. -/
theorem rationalCohomologyBetti_projArrangementComplement_top {E : Type u} [Finite E]
    (L : Submodule ℂ (E → ℂ)) (hr : 1 ≤ L.realizedMatroid.rank) :
    (rationalCohomologyBetti L.projArrangementComplement (L.realizedMatroid.rank - 1) : ℤ) =
      MvPolynomial.eval ![1, 0] L.realizedMatroid.tuttePoly := by
  rw [rationalCohomologyBetti_projArrangementComplement L (L.realizedMatroid.rank - 1),
    ite_eq_left (by omega)]
  by_cases hL : L.realizedMatroid.Loopless
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hr
    rw [hd, Nat.add_sub_cancel,
      ← Matroid.unsignedWhitneyFirst_rank_eq_reducedCharCoeff L.realizedMatroid hd, ← hd,
      ← Matroid.eval_one_zero_tuttePoly_eq_unsignedWhitneyFirst_rank]
  · obtain ⟨e, hloop⟩ := exists_isLoop_of_not_loopless hL
    rw [Matroid.reducedCharCoeff_def, Matroid.reducedCharPoly_def, hloop.charPoly_eq_zero,
      zero_divByMonic, coeff_zero, mul_zero, hloop.tuttePoly_eq, map_mul, MvPolynomial.eval_X]
    simp

/-- Signed alternating sum of projective Betti numbers: for every complex subspace `L` with
`1 ≤ L.realizedMatroid.rank`,
$\sum_{i = 0}^{r - 1} (-1)^{r - 1 - i} b_i(\mathbb{P}\mathring{L}) =
(-1)^{r - 1} \overline{\chi}_{M(L)}(1)$. -/
theorem eulerChar_projArrangementComplement_eq_eval_one_reducedCharPoly {E : Type u} [Finite E]
    (L : Submodule ℂ (E → ℂ)) (hr : 1 ≤ L.realizedMatroid.rank) :
    ∑ i ∈ Finset.range L.realizedMatroid.rank, (-1 : ℤ) ^ (L.realizedMatroid.rank - 1 - i) *
        (rationalCohomologyBetti L.projArrangementComplement i : ℤ) =
      (-1 : ℤ) ^ (L.realizedMatroid.rank - 1) * L.realizedMatroid.reducedCharPoly.eval 1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hr
  have hdeg : L.realizedMatroid.reducedCharPoly.natDegree ≤ d := by
    by_cases hL : L.realizedMatroid.Loopless
    · have hcp_deg : L.realizedMatroid.charPoly.natDegree ≤ d + 1 :=
        natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
          rw [Matroid.charPoly_eq_sum_whitneyFirst L.realizedMatroid, hd, finsetSum_coeff]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [coeff_C_mul, coeff_X_pow, ite_eq_right (show n ≠ d + 1 - k by omega), mul_zero]
      have hmon : (X - (1 : Polynomial ℤ)).Monic := by rw [← C_1]; exact monic_X_sub_C 1
      rw [Matroid.reducedCharPoly_def, natDegree_divByMonic _ hmon,
        show (X - (1 : Polynomial ℤ)) = X - C 1 by simp, natDegree_X_sub_C]; omega
    · obtain ⟨e, hloop⟩ := exists_isLoop_of_not_loopless hL
      rw [Matroid.reducedCharPoly_def, hloop.charPoly_eq_zero, zero_divByMonic, natDegree_zero]
      exact Nat.zero_le d
  rw [hd, Nat.add_sub_cancel, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    Finset.mul_sum, Finset.sum_congr rfl fun i hi ↦ by
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [rationalCohomologyBetti_projArrangementComplement L i, ite_eq_left (by omega),
        Matroid.reducedCharCoeff_of_rank_eq_succ hd i, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hid]]
  refine Finset.sum_bij (fun i _ ↦ d - i)
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun i hi j hj h ↦ by simp only [Finset.mem_range] at hi hj; omega)
    (fun j hj ↦ ⟨d - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
      by have := Finset.mem_range.mp hj; omega⟩) (fun _ _ ↦ by simp)

private lemma eval_one_reducedCharPoly_eq_crapoBeta {α : Type*} (M : Matroid α) [M.Finite]
    (hr : 1 ≤ M.rank) : (-1 : ℤ) ^ (M.rank - 1) * M.reducedCharPoly.eval 1 = M.crapoBeta := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hr
  by_cases hcard : 2 ≤ M.E.ncard
  · rw [hd, Nat.add_sub_cancel]
    exact Matroid.neg_one_pow_mul_eval_one_reducedCharPoly_eq_crapoBeta M hd hcard
  · obtain ⟨B₀, hB₀⟩ := M.exists_isBase
    obtain ⟨e, heB₀⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hB₀.ncard_eq_rank]; omega)
    have hEsing : M.E = {e} :=
      (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr (hB₀.subset_ground heB₀))
        (by rw [Set.ncard_singleton]; omega) M.ground_finite).symm
    have hcol : M.IsColoop e := Matroid.isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ by
      obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hB.ncard_eq_rank]; omega)
      exact (Set.mem_singleton_iff.mp (hEsing ▸ hB.subset_ground hx)) ▸ hx
    have hcon : M.contract ({e} : Set α) = Matroid.emptyOn α :=
      eq_emptyOn_of_ground_eq_empty <| by rw [Matroid.contract_ground, hEsing, Set.sdiff_self]
    have hr1 : M.rank = 1 := by
      have := hcol.isNonloop.contractElem_rank_add_one_eq
      rw [hcon, rank_emptyOn_eq_zero] at this; omega
    have hcp : M.charPoly = X - 1 := by
      rw [hcol.charPoly_eq, hcon, Matroid.emptyOn_charPoly, mul_one]
    have hred : M.reducedCharPoly = 1 := by
      have hmon : (X - (1 : Polynomial ℤ)).Monic := by rw [← C_1]; exact monic_X_sub_C 1
      have h1 := Matroid.charPoly_eq_X_sub_one_mul_reducedCharPoly M hr
      rw [hcp] at h1; exact (mul_right_inj' hmon.ne_zero).mp (by simpa using h1.symm)
    rw [hr1, Nat.sub_self, pow_zero, one_mul, hred, Polynomial.eval_one,
      Matroid.crapoBeta_eq_one_of_ground_eq_singleton hEsing hcol]

/-- Signed topological Euler characteristic of $\mathbb{P}\mathring{L}$ equals Crapo's beta
invariant and the top reduced Whitney count $w'_{r - 1}(M(L))$: for every complex subspace `L`
with `1 ≤ L.realizedMatroid.rank`,
$\sum_{i = 0}^{r - 1} (-1)^{r - 1 - i} b_i(\mathbb{P}\mathring{L}) = \beta(M(L)) =
w'_{r - 1}(M(L))$. -/
theorem eulerChar_projArrangementComplement_eq_crapoBeta {E : Type u} [Finite E]
    (L : Submodule ℂ (E → ℂ)) (hr : 1 ≤ L.realizedMatroid.rank) :
    (∑ i ∈ Finset.range L.realizedMatroid.rank, (-1 : ℤ) ^ (L.realizedMatroid.rank - 1 - i) *
        (rationalCohomologyBetti L.projArrangementComplement i : ℤ) =
      L.realizedMatroid.crapoBeta) ∧
    (∑ i ∈ Finset.range L.realizedMatroid.rank, (-1 : ℤ) ^ (L.realizedMatroid.rank - 1 - i) *
        (rationalCohomologyBetti L.projArrangementComplement i : ℤ) =
      L.realizedMatroid.reducedWhitneyCount (L.realizedMatroid.rank - 1)) := by
  have hmain := (eulerChar_projArrangementComplement_eq_eval_one_reducedCharPoly L hr).trans
    (eval_one_reducedCharPoly_eq_crapoBeta L.realizedMatroid hr)
  exact ⟨hmain, hmain.trans (Matroid.reducedWhitneyCount_rank_sub_one_eq_crapoBeta hr).symm⟩

private lemma coeff_comp_neg_X (p : Polynomial ℤ) (n : ℕ) :
    (p.comp (-Polynomial.X)).coeff n = (-1 : ℤ) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial k a =>
    rw [monomial_comp, show (-Polynomial.X : Polynomial ℤ) = (-1) * Polynomial.X by ring, mul_pow,
      show (-1 : Polynomial ℤ) ^ k = C ((-1 : ℤ) ^ k) by simp, ← mul_assoc, ← C_mul,
      coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n <;> [subst h; skip] <;> simp [*, mul_comm, Ne.symm]

/-- Full non-loopless Tutte formula for ALL complex subspaces `L : Submodule ℂ (E → ℂ)`:
$b_i(\mathring{L}) = [X^{r(M(L)) - i}]\, T_{M(L)}(X + 1, 0)$ for $i \le r(M(L))$ and $0$ for
$i > r(M(L))$. -/
theorem rationalCohomologyBetti_arrangementComplement_eq_tuttePoly {E : Type u} [Finite E]
    (L : Submodule ℂ (E → ℂ)) (i : ℕ) :
    (rationalCohomologyBetti L.arrangementComplement i : ℤ) =
      if i ≤ L.realizedMatroid.rank then
        (MvPolynomial.aeval ![Polynomial.X + 1, (0 : Polynomial ℤ)]
          L.realizedMatroid.tuttePoly).coeff (L.realizedMatroid.rank - i) else 0 := by
  rw [(orlik_solomon_betti_all L).2.2.1 i]
  split_ifs with hi
  · have hcp := congrArg (fun q : Polynomial ℤ ↦
        (-1 : Polynomial ℤ) ^ L.realizedMatroid.rank * q.comp (-Polynomial.X))
      L.realizedMatroid.charPoly_eq_aeval_tuttePoly
    rw [mul_comp, pow_comp, neg_comp, one_comp, ← mul_assoc, ← pow_add,
      show L.realizedMatroid.rank + L.realizedMatroid.rank = 2 * L.realizedMatroid.rank by omega,
      pow_mul, show (-1 : Polynomial ℤ) ^ 2 = 1 by ring, one_pow, one_mul,
      Matroid.aeval_tuttePoly_comp,
      show (fun j : Fin 2 ↦ (![1 - Polynomial.X, (0 : Polynomial ℤ)] j).comp (-Polynomial.X)) =
        ![Polynomial.X + 1, (0 : Polynomial ℤ)] by
        ext j; fin_cases j <;> simp [sub_comp, add_comm]] at hcp
    rw [← hcp, show (-1 : Polynomial ℤ) ^ L.realizedMatroid.rank =
        C ((-1 : ℤ) ^ L.realizedMatroid.rank) by simp, coeff_C_mul, coeff_comp_neg_X, ← mul_assoc,
      ← pow_add, show L.realizedMatroid.rank + (L.realizedMatroid.rank - i) =
        2 * (L.realizedMatroid.rank - i) + i by omega, pow_add, pow_mul]
    norm_num
  · rfl

end Submodule

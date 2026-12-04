module

public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.UnitaryBaseChange
public import PaperLib.RepresentationTheory.LapidRallisDoublingGamma.SiegelIntertwiningOperator

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuationRing

/-!
# Lapid--Rallis Ten Commandments and Uniqueness for Unitary Doubling Gamma Factors

Unconditional formalization of unitary base change for $U(1) = E^1$ (extending the canonical
group-level carriers in `ConjugateSelfDualBaseChange.UnitaryBaseChange` to continuous unitary
characters), Galois-conjugation invariance of local Tate Euler, Gauss-sum, epsilon, and gamma
factors (both unramified and ramified), parabolically induced unitary gamma/L/epsilon factors from
Levi subgroups $M = \mathrm{GL}_{r_1}(E) \times \cdots \times \mathrm{GL}_{r_k}(E) \times U(W_0)$,
all Lapid--Rallis Ten Commandments (permutation invariance, unramified L-ratio normalization, full
multiplicativity under parabolic induction, $U(1)$ and $U(1, 1)$ Tate normalization, functional
equation / self-duality, conjugate-contragredient equivariance, additive-character dependence,
central-character twist by $\eta \circ \det$, and unramified vertical shift $s \mapsto s + it$),
plus the `IsLapidRallisGamma` characterization, local parabolic-induction uniqueness,
global-to-local uniqueness at a distinguished place (Lapid--Rallis 2005, Theorem 4), and concrete
non-vacuous instantiations. All results are proved strictly under standard Lean axioms.
-/

public section

namespace UnitaryDoubling

open TauCeti
open scoped ValuativeRel Topology

/-! ### 1. Unitary Base Change for $U(1) = E^1$ and Conjugate-Contragredient Duality -/

section UnitaryBaseChange
universe u

section Alg
variable {E : Type u} [CommRing E]

/-- The norm-one unitary group $U(1) = E^1 = \{u \in E^\times \mid u \, \sigma(u) = 1\}$,
reusing `ConjugateSelfDualBaseChange.normOneSubgroup`. -/
abbrev unitaryOneGroup (σ : E ≃+* E) : Subgroup Eˣ :=
  ConjugateSelfDualBaseChange.normOneSubgroup (Units.mapEquiv σ.toMulEquiv)

@[grind =] theorem mem_unitaryOneGroup_iff (σ : E ≃+* E) (u : Eˣ) :
    u ∈ unitaryOneGroup σ ↔ (u : E) * σ (u : E) = 1 := by
  rw [unitaryOneGroup, ConjugateSelfDualBaseChange.mem_normOneSubgroup_iff]
  constructor
  · intro h
    have h1 := congrArg Units.val h
    simpa [Units.val_mul] using h1
  · intro h
    ext
    simpa [Units.val_mul] using h

theorem neg_one_mem_unitaryOneGroup (σ : E ≃+* E) : (-1 : Eˣ) ∈ unitaryOneGroup σ := by
  rw [mem_unitaryOneGroup_iff]; simp

theorem normOne_mem_of_div_sigma {σ : E ≃+* E} (hσ : Function.Involutive σ) (x : Eˣ) :
    x * (Units.map σ.toMonoidHom x)⁻¹ ∈ unitaryOneGroup σ := by
  have h : x * (Units.map σ.toMonoidHom x)⁻¹ =
      ((ConjugateSelfDualBaseChange.hilbert90Map (Units.mapEquiv σ.toMulEquiv)
        (fun u ↦ Units.ext (hσ (u : E))) x : unitaryOneGroup σ) : Eˣ) :=
    (ConjugateSelfDualBaseChange.coe_hilbert90Map (Units.mapEquiv σ.toMulEquiv)
      (fun u ↦ Units.ext (hσ (u : E))) x).symm
  rw [h]
  exact (ConjugateSelfDualBaseChange.hilbert90Map (Units.mapEquiv σ.toMulEquiv)
    (fun u ↦ Units.ext (hσ (u : E))) x).2

/-- The Hilbert 90 homomorphism $E^\times \to U(1)$, $x \mapsto x / \sigma(x)$, reusing
`ConjugateSelfDualBaseChange.hilbert90Map`. -/
abbrev hilbert90Map (σ : E ≃+* E) (hσ : Function.Involutive σ) : Eˣ →* unitaryOneGroup σ :=
  ConjugateSelfDualBaseChange.hilbert90Map (Units.mapEquiv σ.toMulEquiv)
    (fun u ↦ Units.ext (hσ (u : E)))

@[simp, grind =] theorem hilbert90Map_apply (σ : E ≃+* E) (hσ : Function.Involutive σ) (x : Eˣ) :
    ((hilbert90Map σ hσ x : unitaryOneGroup σ) : Eˣ) =
      x * (Units.map σ.toMonoidHom x)⁻¹ := by
  exact ConjugateSelfDualBaseChange.coe_hilbert90Map (Units.mapEquiv σ.toMulEquiv)
    (fun u ↦ Units.ext (hσ (u : E))) x

@[simp] theorem hilbert90Map_neg_one (σ : E ≃+* E) (hσ : Function.Involutive σ) :
    hilbert90Map σ hσ (-1) = 1 := by
  ext; simp only [hilbert90Map_apply, Subgroup.coe_one]
  have hneg : Units.map σ.toMonoidHom (-1 : Eˣ) = (-1 : Eˣ) := by ext; simp
  rw [hneg]; simp

theorem hilbert90Map_sigma (σ : E ≃+* E) (hσ : Function.Involutive σ) (x : Eˣ) :
    hilbert90Map σ hσ (Units.map σ.toMonoidHom x) = (hilbert90Map σ hσ x)⁻¹ := by
  ext; simp only [hilbert90Map_apply, Subgroup.coe_inv, mul_inv_rev, inv_inv]
  have hss : Units.map σ.toMonoidHom (Units.map σ.toMonoidHom x) = x := by ext; exact hσ (x : E)
  rw [hss, mul_comm]

end Alg

section TopChar
variable {E : Type u} [CommRing E] [TopologicalSpace E]

private lemma continuous_unitsMap (σ : E ≃+* E) (hσ_cont : Continuous σ) :
    Continuous (Units.map σ.toMonoidHom) := by
  rw [Units.continuous_iff]
  refine ⟨hσ_cont.comp Units.continuous_val, ?_⟩
  have hinv : (fun u : Eˣ ↦ (((Units.map σ.toMonoidHom u)⁻¹ : Eˣ) : E)) =
      fun u : Eˣ ↦ σ ((u⁻¹ : Eˣ) : E) := by funext u; rfl
  rw [hinv]; exact hσ_cont.comp Units.continuous_coe_inv

/-- Total Hermitian rank $n_0 + 2 \sum_i r_i$ of a parabolically induced representation. -/
def inducedRank (τs : List (List (PontryaginDual Eˣ))) (n₀ : ℕ) : ℕ :=
  n₀ + 2 * (τs.map List.length).sum
@[simp] theorem inducedRank_nil (n₀ : ℕ) : inducedRank (E := E) [] n₀ = n₀ := by simp [inducedRank]
@[simp] theorem inducedRank_cons (τ : List (PontryaginDual Eˣ))
    (τs : List (List (PontryaginDual Eˣ))) (n₀ : ℕ) :
    inducedRank (τ :: τs) n₀ = inducedRank τs n₀ + 2 * τ.length := by
  simp only [inducedRank, List.map_cons, List.sum_cons]; omega

/-- The Galois-conjugate unitary character $\chi^c(x) = \chi(\sigma(x))$. -/
noncomputable def conjDualChar (σ : E ≃+* E) (hσ_cont : Continuous σ) (χ : PontryaginDual Eˣ) :
    PontryaginDual Eˣ := χ.comp ⟨Units.map σ.toMonoidHom, continuous_unitsMap σ hσ_cont⟩
@[simp, grind =] theorem conjDualChar_apply (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (χ : PontryaginDual Eˣ) (x : Eˣ) :
    conjDualChar σ hσ_cont χ x = χ (Units.map σ.toMonoidHom x) := by rfl
@[simp] theorem conjDualChar_one (σ : E ≃+* E) (hσ_cont : Continuous σ) :
    conjDualChar σ hσ_cont 1 = 1 := ContinuousMonoidHom.ext fun _ ↦ rfl
@[simp] theorem conjDualChar_mul (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (χ₁ χ₂ : PontryaginDual Eˣ) :
    conjDualChar σ hσ_cont (χ₁ * χ₂) = conjDualChar σ hσ_cont χ₁ * conjDualChar σ hσ_cont χ₂ :=
  ContinuousMonoidHom.ext fun _ ↦ rfl
@[simp] theorem conjDualChar_inv (σ : E ≃+* E) (hσ_cont : Continuous σ) (χ : PontryaginDual Eˣ) :
    conjDualChar σ hσ_cont χ⁻¹ = (conjDualChar σ hσ_cont χ)⁻¹ := ContinuousMonoidHom.ext fun _ ↦ rfl
theorem conjDualChar_involutive {σ : E ≃+* E} (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (χ : PontryaginDual Eˣ) :
    conjDualChar σ hσ_cont (conjDualChar σ hσ_cont χ) = χ := by
  apply ContinuousMonoidHom.ext; intro x
  have hss : Units.map σ.toMonoidHom (Units.map σ.toMonoidHom x) = x := by ext; exact hσ (x : E)
  change χ (Units.map σ.toMonoidHom (Units.map σ.toMonoidHom x)) = χ x; rw [hss]

/-- The conjugate-inverse unitary character $(\chi^c)^{-1}(x) = \chi(\sigma(x))^{-1}$. -/
noncomputable def conjInvDualChar (σ : E ≃+* E) (hσ_cont : Continuous σ) (χ : PontryaginDual Eˣ) :
    PontryaginDual Eˣ := (conjDualChar σ hσ_cont χ)⁻¹
@[simp, grind =] theorem conjInvDualChar_apply (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (χ : PontryaginDual Eˣ) (x : Eˣ) :
    conjInvDualChar σ hσ_cont χ x = (χ (Units.map σ.toMonoidHom x))⁻¹ := by rfl
@[simp] theorem conjInvDualChar_one (σ : E ≃+* E) (hσ_cont : Continuous σ) :
    conjInvDualChar σ hσ_cont 1 = 1 := by simp [conjInvDualChar]
@[simp] theorem conjInvDualChar_mul (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (χ₁ χ₂ : PontryaginDual Eˣ) :
    conjInvDualChar σ hσ_cont (χ₁ * χ₂) =
      conjInvDualChar σ hσ_cont χ₁ * conjInvDualChar σ hσ_cont χ₂ := by
  rw [conjInvDualChar, conjInvDualChar, conjInvDualChar, conjDualChar_mul, mul_inv]
@[simp] theorem conjInvDualChar_inv (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (χ : PontryaginDual Eˣ) :
    conjInvDualChar σ hσ_cont χ⁻¹ = (conjInvDualChar σ hσ_cont χ)⁻¹ := by simp [conjInvDualChar]
theorem conjInvDualChar_conjDualChar_comm (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (χ : PontryaginDual Eˣ) :
    conjInvDualChar σ hσ_cont (conjDualChar σ hσ_cont χ) =
      conjDualChar σ hσ_cont (conjInvDualChar σ hσ_cont χ) := by simp [conjInvDualChar]
theorem conjInvDualChar_involutive {σ : E ≃+* E} (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (χ : PontryaginDual Eˣ) :
    conjInvDualChar σ hσ_cont (conjInvDualChar σ hσ_cont χ) = χ := by
  simp [conjInvDualChar, conjDualChar_involutive hσ hσ_cont]

/-- A unitary character $\chi \in \widehat{E^\times}$ is conjugate-self-dual if
$\chi^c = \chi^{-1}$, reusing `ConjugateSelfDualBaseChange.IsConjugateSelfDualChar`. -/
abbrev IsConjSelfDualChar (σ : E ≃+* E) (_hσ_cont : Continuous σ)
    (χ : PontryaginDual Eˣ) : Prop :=
  ConjugateSelfDualBaseChange.IsConjugateSelfDualChar (Units.mapEquiv σ.toMulEquiv) χ.toMonoidHom

@[simp, grind =] theorem isConjSelfDualChar_iff (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (χ : PontryaginDual Eˣ) :
    IsConjSelfDualChar σ hσ_cont χ ↔ conjDualChar σ hσ_cont χ = χ⁻¹ := by
  rw [IsConjSelfDualChar, ConjugateSelfDualBaseChange.isConjugateSelfDualChar_def]
  constructor
  · intro h
    exact ContinuousMonoidHom.ext fun x ↦ h x
  · intro h x
    exact congrArg (fun f : PontryaginDual Eˣ ↦ f x) h

theorem isConjSelfDualChar_iff_conjInvDualChar_eq (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (χ : PontryaginDual Eˣ) :
    IsConjSelfDualChar σ hσ_cont χ ↔ conjInvDualChar σ hσ_cont χ = χ := by
  rw [isConjSelfDualChar_iff, conjInvDualChar]
  exact ⟨fun h ↦ by rw [h, inv_inv], fun h ↦ by rw [← inv_inv (conjDualChar σ hσ_cont χ), h]⟩

/-- Base-changed central character on $E^\times$ of a parabolically induced unitary representation,
$\omega_0 \cdot \prod_i \prod_{\eta \in \tau_i} \eta (\eta^c)^{-1}$. -/
noncomputable def inducedCentralChar (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (τs : List (List (PontryaginDual Eˣ))) (ω₀ : PontryaginDual Eˣ) : PontryaginDual Eˣ :=
  ω₀ * (τs.map (fun τ ↦ (τ.map (fun η ↦ η * conjInvDualChar σ hσ_cont η)).prod)).prod
@[simp] theorem inducedCentralChar_nil (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (ω₀ : PontryaginDual Eˣ) : inducedCentralChar σ hσ_cont [] ω₀ = ω₀ := by
  simp [inducedCentralChar]
@[simp] theorem inducedCentralChar_cons (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (τ : List (PontryaginDual Eˣ)) (τs : List (List (PontryaginDual Eˣ)))
    (ω₀ : PontryaginDual Eˣ) :
    inducedCentralChar σ hσ_cont (τ :: τs) ω₀ =
      (τ.map (fun η ↦ η * conjInvDualChar σ hσ_cont η)).prod *
        inducedCentralChar σ hσ_cont τs ω₀ := by
  simp only [inducedCentralChar, List.map_cons, List.prod_cons]; ac_rfl
theorem isConjSelfDualChar_inducedCentralChar {σ : E ≃+* E} (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (τs : List (List (PontryaginDual Eˣ))) {ω₀ : PontryaginDual Eˣ}
    (hω₀ : IsConjSelfDualChar σ hσ_cont ω₀) :
    IsConjSelfDualChar σ hσ_cont (inducedCentralChar σ hσ_cont τs ω₀) := by
  induction τs with
  | nil => simpa using hω₀
  | cons τ τs ih =>
    rw [inducedCentralChar_cons, isConjSelfDualChar_iff, conjDualChar_mul, mul_inv,
      (isConjSelfDualChar_iff σ hσ_cont _).mp ih]
    congr 1; induction τ with
    | nil => simp
    | cons η τ ihτ =>
      simp only [List.map_cons, List.prod_cons, conjDualChar_mul, mul_inv, ihτ]; congr 1
      rw [conjInvDualChar, conjDualChar_inv, conjDualChar_involutive hσ hσ_cont, inv_inv, mul_comm]

end TopChar

section BaseChangeTop
variable {E : Type u} [CommRing E] [TopologicalSpace E] [ContinuousMul E]

theorem continuous_hilbert90Map (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) : Continuous (hilbert90Map σ hσ) := by
  refine Continuous.subtype_mk ?_ _
  have hfun : (fun x : Eˣ ↦ ((hilbert90Map σ hσ x : unitaryOneGroup σ) : Eˣ)) =
      fun x : Eˣ ↦ x * (Units.map σ.toMonoidHom x)⁻¹ :=
    funext (hilbert90Map_apply σ hσ)
  change Continuous (fun x : Eˣ ↦ ((hilbert90Map σ hσ x : unitaryOneGroup σ) : Eˣ))
  rw [hfun]
  exact continuous_id.mul (continuous_inv.comp (continuous_unitsMap σ hσ_cont))

/-- Base change of a unitary character $\pi \in \widehat{U(1)}$ to $\widehat{E^\times}$ via
$\mathrm{BC}(\pi)(x) = \pi(x / \sigma(x))$, lifting
`ConjugateSelfDualBaseChange.u1StandardBaseChange` to `PontryaginDual`. -/
noncomputable def u1BaseChange (σ : E ≃+* E) (hσ : Function.Involutive σ) (hσ_cont : Continuous σ)
    (π : PontryaginDual (unitaryOneGroup σ)) : PontryaginDual Eˣ where
  toMonoidHom := ConjugateSelfDualBaseChange.u1StandardBaseChange (Units.mapEquiv σ.toMulEquiv)
    (fun u ↦ Units.ext (hσ (u : E))) π.toMonoidHom
  continuous_toFun := by
    have hfun : (fun x : Eˣ ↦ ConjugateSelfDualBaseChange.u1StandardBaseChange
        (Units.mapEquiv σ.toMulEquiv) (fun u ↦ Units.ext (hσ (u : E))) π.toMonoidHom x) =
        fun x ↦ π (hilbert90Map σ hσ x) :=
      funext (ConjugateSelfDualBaseChange.u1StandardBaseChange_apply _ _ π.toMonoidHom)
    change Continuous (fun x : Eˣ ↦ ConjugateSelfDualBaseChange.u1StandardBaseChange
      (Units.mapEquiv σ.toMulEquiv) (fun u ↦ Units.ext (hσ (u : E))) π.toMonoidHom x)
    rw [hfun]
    exact π.continuous.comp (continuous_hilbert90Map σ hσ hσ_cont)

@[simp, grind =] theorem u1BaseChange_apply (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (π : PontryaginDual (unitaryOneGroup σ)) (x : Eˣ) :
    u1BaseChange σ hσ hσ_cont π x = π (hilbert90Map σ hσ x) :=
  ConjugateSelfDualBaseChange.u1StandardBaseChange_apply _ _ π.toMonoidHom x
theorem u1BaseChange_neg_one (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (π : PontryaginDual (unitaryOneGroup σ)) :
    u1BaseChange σ hσ hσ_cont π (-1) = 1 := by
  rw [u1BaseChange_apply, hilbert90Map_neg_one, map_one]
theorem u1BaseChange_conj_eq_inv (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (π : PontryaginDual (unitaryOneGroup σ)) (x : Eˣ) :
    u1BaseChange σ hσ hσ_cont π (Units.map σ.toMonoidHom x) =
      (u1BaseChange σ hσ hσ_cont π x)⁻¹ := by
  rw [u1BaseChange_apply, hilbert90Map_sigma, map_inv, u1BaseChange_apply]
@[simp] theorem u1BaseChange_one (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) : u1BaseChange σ hσ hσ_cont 1 = 1 :=
  ContinuousMonoidHom.ext fun x ↦ u1BaseChange_apply σ hσ hσ_cont 1 x
@[simp] theorem u1BaseChange_mul (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (π₁ π₂ : PontryaginDual (unitaryOneGroup σ)) :
    u1BaseChange σ hσ hσ_cont (π₁ * π₂) =
      u1BaseChange σ hσ hσ_cont π₁ * u1BaseChange σ hσ hσ_cont π₂ :=
  ContinuousMonoidHom.ext fun x ↦ by
    calc (u1BaseChange σ hσ hσ_cont (π₁ * π₂) : PontryaginDual Eˣ) x
        = (π₁ * π₂) (hilbert90Map σ hσ x) := u1BaseChange_apply σ hσ hσ_cont (π₁ * π₂) x
      _ = π₁ (hilbert90Map σ hσ x) * π₂ (hilbert90Map σ hσ x) := rfl
      _ = (u1BaseChange σ hσ hσ_cont π₁) x * (u1BaseChange σ hσ hσ_cont π₂) x := by
          rw [← u1BaseChange_apply, ← u1BaseChange_apply]
@[simp] theorem u1BaseChange_inv (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (π : PontryaginDual (unitaryOneGroup σ)) :
    u1BaseChange σ hσ hσ_cont π⁻¹ = (u1BaseChange σ hσ hσ_cont π)⁻¹ :=
  ContinuousMonoidHom.ext fun x ↦ by
    calc (u1BaseChange σ hσ hσ_cont π⁻¹ : PontryaginDual Eˣ) x
        = π⁻¹ (hilbert90Map σ hσ x) := u1BaseChange_apply σ hσ hσ_cont π⁻¹ x
      _ = (π (hilbert90Map σ hσ x))⁻¹ := rfl
      _ = ((u1BaseChange σ hσ hσ_cont π) x)⁻¹ := by rw [← u1BaseChange_apply]
theorem isConjSelfDualChar_u1BaseChange (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (π : PontryaginDual (unitaryOneGroup σ)) :
    IsConjSelfDualChar σ hσ_cont (u1BaseChange σ hσ hσ_cont π) :=
  (isConjSelfDualChar_iff σ hσ_cont _).mpr <|
    ContinuousMonoidHom.ext fun x ↦ u1BaseChange_conj_eq_inv σ hσ hσ_cont π x

end BaseChangeTop

theorem isUnramifiedChar_u1BaseChange_of_trivial {E : Type u} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (σ : E ≃+* E) (hσ : Function.Involutive σ) (hσ_cont : Continuous σ) :
    IsUnramifiedChar (u1BaseChange σ hσ hσ_cont 1) := by
  rw [u1BaseChange_one]; exact isUnramifiedChar_one

end UnitaryBaseChange

/-! ### 2. Galois-Conjugation Invariance of Local Tate Factors -/

section GaloisTateInvariance
universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

private instance instFiniteUnitQuot_tc (f : ℕ) : Finite (UnitQuot E f) := by
  have : (unitFiltration E f).IsFiniteRelIndex (unitFiltration E 0) :=
    TauCeti.unitFiltration_isFiniteRelIndex_zero f
  exact Subgroup.finite_quotient_of_finiteIndex
private lemma unitFiltration_zero_mem_valBall_aux {u : Eˣ} (hu : u ∈ unitFiltration E 0) :
    (u : E) ∈ valBall E 0 := by
  rw [valBall_zero]
  exact (mem_integer_iff_toAdd_normalizedValuation_nonneg u).mpr
    (by rw [(normalizedValuation_eq_one_iff u).mpr ((mem_unitFiltration_zero u).mp hu), toAdd_one])
private lemma uniformizer_zpow_mem_valBall_aux {ϖ : Eˣ} (hϖ : IsUniformizer E ϖ) (e : ℤ) :
    ((ϖ : E) ^ e) ∈ valBall E e := by
  rw [mem_valBall_iff_le_toAdd (zpow_ne_zero e ϖ.ne_zero)]
  have hunit : Units.mk0 ((ϖ : E) ^ e) (zpow_ne_zero e ϖ.ne_zero) = ϖ ^ e := by ext; simp
  rw [hunit, normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def (K := E) ϖ).mp hϖ) e,
    toAdd_ofAdd]
private lemma sub_one_mem_valBall_of_mem_unitFiltration_aux {f : ℕ} (hf : 1 ≤ f) {v : Eˣ}
    (hv : v ∈ unitFiltration E f) : ((v : E) - 1) ∈ valBall E (f : ℤ) := by
  by_cases hv1 : (v : E) - 1 = 0
  · rw [hv1]; exact zero_mem_valBall _
  · obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := E)
    obtain ⟨π, hπ_irr, hπ_eq⟩ := (isUniformizer_iff_exists_irreducible (K := E) ϖ).mp hϖ
    have hle := (TauCeti.mem_unitFiltration_iff_valuation_sub_one_le (by omega) hπ_irr).mp hv
    rw [hπ_eq] at hle; rw [mem_valBall_iff_le_toAdd hv1]
    exact (TauCeti.le_toAdd_normalizedValuation_iff_valuation_le_zpow
      ((isUniformizer_def (K := E) ϖ).mp hϖ) (f : ℤ) (Units.mk0 ((v : E) - 1) hv1)).mpr
      (by simpa [zpow_natCast] using hle)
private lemma mem_unitFiltration_of_sub_one_mem_valBall_aux {m : ℕ} {u : Eˣ}
    (hu0 : u ∈ unitFiltration E 0) (hsub : ((u : E) - 1) ∈ valBall E (m : ℤ)) :
    u ∈ unitFiltration E m := by
  cases m with
  | zero => exact hu0
  | succ k =>
    obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := E)
    obtain ⟨π, hπ_irr, hπ_eq⟩ := (isUniformizer_iff_exists_irreducible (K := E) ϖ).mp hϖ
    rw [TauCeti.mem_unitFiltration_succ_valuation k u π hπ_irr, hπ_eq]
    by_cases h0 : (u : E) - 1 = 0
    · rw [h0, map_zero]; exact zero_le
    · rw [mem_valBall_iff_le_toAdd h0] at hsub
      have hle := (TauCeti.le_toAdd_normalizedValuation_iff_valuation_le_zpow
        ((isUniformizer_def (K := E) ϖ).mp hϖ) ((k + 1 : ℕ) : ℤ)
        (Units.mk0 ((u : E) - 1) h0)).mp hsub
      rw [zpow_natCast] at hle; simpa [map_pow] using hle
private lemma gaussSum_summand_congr_aux {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ)
    {χ : PontryaginDual Eˣ} (hf : 1 ≤ charConductor χ) {ϖ : Eˣ} (hϖ : IsUniformizer E ϖ)
    {u u' : unitFiltration E 0}
    (heq : (QuotientGroup.mk u : UnitQuot E (charConductor χ)) = QuotientGroup.mk u') :
    (χ (u.1 * ϖ ^ (addCharCond ψ - (charConductor χ : ℤ))) : ℂ)⁻¹ *
        ψ ((u.1 * ϖ ^ (addCharCond ψ - (charConductor χ : ℤ)) : Eˣ) : E) =
      (χ (u'.1 * ϖ ^ (addCharCond ψ - (charConductor χ : ℤ))) : ℂ)⁻¹ *
        ψ ((u'.1 * ϖ ^ (addCharCond ψ - (charConductor χ : ℤ)) : Eˣ) : E) := by
  have hv : u.1⁻¹ * u'.1 ∈ unitFiltration E (charConductor χ) :=
    (Subgroup.mem_subgroupOf).mp (QuotientGroup.eq.mp heq)
  set v : Eˣ := u.1⁻¹ * u'.1; have hu' : u'.1 = u.1 * v := by simp [v]
  set e : ℤ := addCharCond ψ - (charConductor χ : ℤ)
  have hχ_eq : χ (u'.1 * ϖ ^ e) = χ (u.1 * ϖ ^ e) := by
    rw [hu', mul_right_comm, map_mul, charConductor_spec χ v hv, mul_one]
  rw [hχ_eq]; congr 1
  have hdiff : ((u'.1 * ϖ ^ e : Eˣ) : E) =
      ((u.1 * ϖ ^ e : Eˣ) : E) + (u.1 : E) * ((v : E) - 1) * ((ϖ : E) ^ e) := by
    rw [hu']; push_cast; ring
  rw [hdiff, ψ.map_add_eq_mul]
  have hprod := mul_mem_valBall (mul_mem_valBall (unitFiltration_zero_mem_valBall_aux u.2)
    (sub_one_mem_valBall_of_mem_unitFiltration_aux hf hv)) (uniformizer_zpow_mem_valBall_aux hϖ e)
  rw [show (0 : ℤ) + (charConductor χ : ℤ) + e = addCharCond ψ by ring] at hprod
  rw [(addCharCond_spec hψ).1 _ hprod, mul_one]
/-- An absolute-value-preserving ring automorphism preserves the normalized valuation. -/
theorem normalizedValuation_map_ringEquiv {σ : E ≃+* E}
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x) (u : Eˣ) :
    normalizedValuation E (Units.map σ.toMonoidHom u) = normalizedValuation E u := by
  have h1 := hσ_abs (u : E)
  rw [normalizedAbsoluteValue_apply_ne_zero (σ (u : E)) (Units.map σ.toMonoidHom u).ne_zero,
    normalizedAbsoluteValue_apply_ne_zero (u : E) u.ne_zero] at h1
  have hq_gt : (1 : NNRat) < (Nat.card 𝓀[E] : NNRat) := by
    have hlt : 1 < Nat.card 𝓀[E] := Finite.one_lt_card; exact_mod_cast hlt
  have hinj := StrictMono.injective (zpow_right_strictMono₀ hq_gt) h1
  have hmk1 : Units.mk0 (σ (u : E)) (Units.map σ.toMonoidHom u).ne_zero =
      Units.map σ.toMonoidHom u := by ext; rfl
  have hmk2 : Units.mk0 (u : E) u.ne_zero = u := by ext; rfl
  rw [hmk1, hmk2] at hinj; exact Multiplicative.toAdd.injective (by omega)
theorem mem_valBall_map_ringEquiv {σ : E ≃+* E}
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {n : ℤ} {x : E} : σ x ∈ valBall E n ↔ x ∈ valBall E n := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hσx : σ x ≠ 0 := fun h ↦ hx (σ.injective (h.trans (map_zero σ).symm))
    rw [mem_valBall_iff_le_toAdd hσx, mem_valBall_iff_le_toAdd hx]
    have hmk : Units.mk0 (σ x) hσx = Units.map σ.toMonoidHom (Units.mk0 x hx) := by ext; rfl
    rw [hmk, normalizedValuation_map_ringEquiv hσ_abs]
theorem mem_unitFiltration_map_ringEquiv {σ : E ≃+* E}
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {n : ℕ} {u : Eˣ} :
    Units.map σ.toMonoidHom u ∈ unitFiltration E n ↔ u ∈ unitFiltration E n := by
  have h0 : Units.map σ.toMonoidHom u ∈ unitFiltration E 0 ↔ u ∈ unitFiltration E 0 := by
    rw [mem_unitFiltration_zero, mem_unitFiltration_zero,
      ← normalizedValuation_eq_one_iff, ← normalizedValuation_eq_one_iff,
      normalizedValuation_map_ringEquiv hσ_abs]
  cases n with
  | zero => exact h0
  | succ k =>
    constructor
    · intro hu
      have hu0 : u ∈ unitFiltration E 0 := h0.mp (unitFiltration_antitone (Nat.zero_le _) hu)
      have hsub : σ ((u : E) - 1) ∈ valBall E ((k + 1 : ℕ) : ℤ) := by
        simpa [map_sub, map_one] using
          sub_one_mem_valBall_of_mem_unitFiltration_aux (by omega : 1 ≤ k + 1) hu
      exact mem_unitFiltration_of_sub_one_mem_valBall_aux hu0
        ((mem_valBall_map_ringEquiv hσ_abs).mp hsub)
    · intro hu
      have hu0 : Units.map σ.toMonoidHom u ∈ unitFiltration E 0 :=
        h0.mpr (unitFiltration_antitone (Nat.zero_le _) hu)
      have hsub := sub_one_mem_valBall_of_mem_unitFiltration_aux (by omega : 1 ≤ k + 1) hu
      have hsub' : ((Units.map σ.toMonoidHom u : Eˣ) : E) - 1 ∈ valBall E ((k + 1 : ℕ) : ℤ) := by
        simpa [map_sub, map_one] using (mem_valBall_map_ringEquiv hσ_abs).mpr hsub
      exact mem_unitFiltration_of_sub_one_mem_valBall_aux hu0 hsub'
theorem isUniformizer_map_ringEquiv {σ : E ≃+* E}
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {ϖ : Eˣ} : IsUniformizer E (Units.map σ.toMonoidHom ϖ) ↔ IsUniformizer E ϖ := by
  rw [isUniformizer_def, isUniformizer_def, normalizedValuation_map_ringEquiv hσ_abs]
omit [ValuativeRel E] [IsNonarchimedeanLocalField E] in
theorem isSmoothAddChar_comp_ringEquiv {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_symm_cont : Continuous σ.symm) {ψ : AddChar E ℂ} :
    IsSmoothAddChar (ψ.compAddMonoidHom σ.toAddMonoidHom) ↔ IsSmoothAddChar ψ := by
  rw [isSmoothAddChar_iff, isSmoothAddChar_iff]
  constructor
  · rintro ⟨hcont, hnorm, x, hx⟩
    refine ⟨?_, fun y ↦ by simpa using hnorm (σ.symm y), σ x, hx⟩
    have heq : (ψ : E → ℂ) = (ψ.compAddMonoidHom σ.toAddMonoidHom) ∘ σ.symm := by funext y; simp
    rw [heq]; exact hcont.comp hσ_symm_cont
  · rintro ⟨hcont, hnorm, x, hx⟩
    exact ⟨hcont.comp hσ_cont, fun y ↦ hnorm (σ y), σ.symm x, by simpa using hx⟩
/-- Invariance of the additive character conductor under $\psi \mapsto \psi \circ \sigma$. -/
theorem addCharCond_comp_ringEquiv {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_symm_cont : Continuous σ.symm)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ) :
    addCharCond (ψ.compAddMonoidHom σ.toAddMonoidHom) = addCharCond ψ := by
  obtain ⟨htriv, x₀, hx₀_mem, hx₀_ne⟩ := addCharCond_spec hψ
  refine addCharCond_eq_of_spec ((isSmoothAddChar_comp_ringEquiv hσ_cont hσ_symm_cont).mpr hψ)
    (fun x hx ↦ htriv (σ x) ((mem_valBall_map_ringEquiv hσ_abs).mpr hx))
    ⟨σ.symm x₀, (mem_valBall_map_ringEquiv hσ_abs).mp (by simpa using hx₀_mem),
      by simpa using hx₀_ne⟩
theorem isUnramifiedChar_conjDualChar_iff {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {χ : PontryaginDual Eˣ} : IsUnramifiedChar (conjDualChar σ hσ_cont χ) ↔ IsUnramifiedChar χ := by
  simp only [isUnramifiedChar_iff, conjDualChar_apply]
  constructor
  · intro h u hu
    have hmap : Units.map σ.toMonoidHom (Units.map σ.symm.toMonoidHom u) = u := by ext; simp
    have hu' : Units.map σ.toMonoidHom (Units.map σ.symm.toMonoidHom u) ∈ unitFiltration E 0 := by
      rwa [hmap]
    have h1 := h (Units.map σ.symm.toMonoidHom u) ((mem_unitFiltration_map_ringEquiv hσ_abs).mp hu')
    rwa [hmap] at h1
  · intro h u hu
    exact h (Units.map σ.toMonoidHom u) ((mem_unitFiltration_map_ringEquiv hσ_abs).mpr hu)
theorem isUnramifiedChar_conjInvDualChar_iff {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {χ : PontryaginDual Eˣ} :
    IsUnramifiedChar (conjInvDualChar σ hσ_cont χ) ↔ IsUnramifiedChar χ := by
  rw [conjInvDualChar, isUnramifiedChar_inv_iff, isUnramifiedChar_conjDualChar_iff hσ_cont hσ_abs]
/-- Invariance of the multiplicative character conductor under $\chi \mapsto \chi^c$. -/
theorem charConductor_conjDualChar {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    (χ : PontryaginDual Eˣ) : charConductor (conjDualChar σ hσ_cont χ) = charConductor χ := by
  refine charConductor_eq_of_spec (fun u hu ↦ ?_) (fun hf ↦ ?_)
  · exact charConductor_spec χ (Units.map σ.toMonoidHom u)
      ((mem_unitFiltration_map_ringEquiv hσ_abs).mpr hu)
  · obtain ⟨u, hu_mem, hu_ne⟩ := exists_unitFiltration_pred_ne_one hf
    have hmap : Units.map σ.toMonoidHom (Units.map σ.symm.toMonoidHom u) = u := by ext; simp
    have hu' : Units.map σ.toMonoidHom (Units.map σ.symm.toMonoidHom u) ∈
        unitFiltration E (charConductor χ - 1) := by rwa [hmap]
    refine ⟨Units.map σ.symm.toMonoidHom u, (mem_unitFiltration_map_ringEquiv hσ_abs).mp hu', ?_⟩
    rwa [conjDualChar_apply, hmap]
theorem frobEigenval_conjDualChar_of_isUnramified {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {χ : PontryaginDual Eˣ} (hχ : IsUnramifiedChar χ) :
    frobEigenval (conjDualChar σ hσ_cont χ) = frobEigenval χ := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := E)
  rw [frobEigenval_eq_apply_uniformizer ((isUnramifiedChar_conjDualChar_iff hσ_cont hσ_abs).mpr hχ)
      hϖ, conjDualChar_apply,
    ← frobEigenval_eq_apply_uniformizer hχ ((isUniformizer_map_ringEquiv hσ_abs).mpr hϖ)]
/-- **Galois-conjugation invariance of the local Tate Euler factor**:
$L_E(s, \chi^c) = L_E(s, \chi)$. -/
theorem tateEulerFactor_conjDualChar {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    tateEulerFactor (conjDualChar σ hσ_cont χ) s = tateEulerFactor χ s := by
  by_cases hχ : IsUnramifiedChar χ
  · rw [tateEulerFactor_of_isUnramified ((isUnramifiedChar_conjDualChar_iff hσ_cont hσ_abs).mpr hχ),
      tateEulerFactor_of_isUnramified hχ,
        frobEigenval_conjDualChar_of_isUnramified hσ_cont hσ_abs hχ]
  · rw [tateEulerFactor_of_not_isUnramified
        (fun h ↦ hχ ((isUnramifiedChar_conjDualChar_iff hσ_cont hσ_abs).mp h)),
      tateEulerFactor_of_not_isUnramified hχ]
/-- **Galois-conjugation invariance of the local Tate Gauss sum** for ramified characters:
$W(\psi \circ \sigma, \chi^c) = W(\psi, \chi)$. -/
theorem tateGaussSum_conjDualChar {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_symm_cont : Continuous σ.symm)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ) {χ : PontryaginDual Eˣ} (hf : 1 ≤ charConductor χ) :
    tateGaussSum (ψ.compAddMonoidHom σ.toAddMonoidHom) (conjDualChar σ hσ_cont χ) =
      tateGaussSum ψ χ := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := E)
  have hψσ := (isSmoothAddChar_comp_ringEquiv hσ_cont hσ_symm_cont).mpr hψ
  have hcond_ψ := addCharCond_comp_ringEquiv hσ_cont hσ_symm_cont hσ_abs hψ
  have hcond_χ := charConductor_conjDualChar hσ_cont hσ_abs χ
  have hfσ : 1 ≤ charConductor (conjDualChar σ hσ_cont χ) := hcond_χ.symm ▸ hf
  have hϖσ := (isUniformizer_map_ringEquiv hσ_abs).mpr hϖ
  rw [tateGaussSum_eq_raw hψσ hfσ hϖ, tateGaussSum_eq_raw hψ hf hϖσ]
  let _ : Fintype (UnitQuot E (charConductor (conjDualChar σ hσ_cont χ))) := Fintype.ofFinite _
  let _ : Fintype (UnitQuot E (charConductor χ)) := Fintype.ofFinite _
  rw [tateGaussSumRaw_eq_sum_lift, tateGaussSumRaw_eq_sum_lift]; congr 1
  · rw [hcond_χ]
  set f := charConductor χ; set e : ℤ := addCharCond ψ - (f : ℤ)
  have he_eq : addCharCond (ψ.compAddMonoidHom σ.toAddMonoidHom) -
      (charConductor (conjDualChar σ hσ_cont χ) : ℤ) = e := by rw [hcond_ψ, hcond_χ]
  let σ0 : unitFiltration E 0 ≃* unitFiltration E 0 :=
    { toFun := fun u ↦ ⟨Units.map σ.toMonoidHom u.1,
      (mem_unitFiltration_map_ringEquiv hσ_abs).mpr u.2⟩
      invFun := fun u ↦ ⟨Units.map σ.symm.toMonoidHom u.1, by
        have hmap : Units.map σ.toMonoidHom (Units.map σ.symm.toMonoidHom u.1) = u.1 := by ext; simp
        have hu' : Units.map σ.toMonoidHom (Units.map σ.symm.toMonoidHom u.1) ∈
            unitFiltration E 0 := by rw [hmap]; exact u.2
        exact (mem_unitFiltration_map_ringEquiv hσ_abs).mp hu'⟩
      left_inv := fun u ↦ by ext; simp
      right_inv := fun u ↦ by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp }
  have hsub_map : ((unitFiltration E f).subgroupOf (unitFiltration E 0)).map σ0.toMonoidHom =
      (unitFiltration E f).subgroupOf (unitFiltration E 0) := by
    ext u; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]; constructor
    · rintro ⟨v, hv, rfl⟩; exact (mem_unitFiltration_map_ringEquiv hσ_abs).mpr hv
    · intro hu; refine ⟨σ0.symm u, ?_, σ0.apply_symm_apply u⟩
      have hmap : Units.map σ.toMonoidHom (σ0.symm u).1 = u.1 :=
        congrArg Subtype.val (σ0.apply_symm_apply u)
      have hu' : Units.map σ.toMonoidHom (σ0.symm u).1 ∈ unitFiltration E f := by rwa [hmap]
      exact (mem_unitFiltration_map_ringEquiv hσ_abs).mp hu'
  let σQ : UnitQuot E f ≃* UnitQuot E f :=
    QuotientGroup.congr ((unitFiltration E f).subgroupOf (unitFiltration E 0))
      ((unitFiltration E f).subgroupOf (unitFiltration E 0)) σ0 hsub_map
  let eqv : UnitQuot E (charConductor (conjDualChar σ hσ_cont χ)) ≃ UnitQuot E f :=
    (Equiv.cast (congrArg (UnitQuot E) hcond_χ)).trans σQ.toEquiv
  refine Finset.sum_equiv eqv (fun _ ↦ by simp) (fun u _ ↦ ?_)
  have hcast_out : ∀ {n m : ℕ} (hnm : n = m) (x : UnitQuot E n),
      (Equiv.cast (congrArg (UnitQuot E) hnm) x).out = x.out := fun hnm x ↦ by subst hnm; rfl
  set u' : UnitQuot E f := Equiv.cast (congrArg (UnitQuot E) hcond_χ) u
  have hmk_eq : (QuotientGroup.mk (σ0 u.out) : UnitQuot E f) = QuotientGroup.mk (eqv u).out := by
    rw [QuotientGroup.out_eq']; change QuotientGroup.mk (σ0 u.out) = σQ u'
    rw [← hcast_out hcond_χ u, ← QuotientGroup.out_eq' u']; rfl
  rw [he_eq]
  have hmul_map : Units.map σ.toMonoidHom (u.out.1 * ϖ ^ e) =
      (σ0 u.out).1 * (Units.map σ.toMonoidHom ϖ) ^ e := by simp [σ0, map_mul, map_zpow]
  have hcoe_map : σ ((u.out.1 * ϖ ^ e : Eˣ) : E) =
      (((σ0 u.out).1 * (Units.map σ.toMonoidHom ϖ) ^ e : Eˣ) : E) := by
    simpa using congrArg Units.val hmul_map
  have h1 : (conjDualChar σ hσ_cont χ (u.out.1 * ϖ ^ e) : ℂ)⁻¹ *
      (ψ.compAddMonoidHom σ.toAddMonoidHom) ((u.out.1 * ϖ ^ e : Eˣ) : E) =
        (χ ((σ0 u.out).1 * (Units.map σ.toMonoidHom ϖ) ^ e) : ℂ)⁻¹ *
          ψ (((σ0 u.out).1 * (Units.map σ.toMonoidHom ϖ) ^ e : Eˣ) : E) := by
    change (χ (Units.map σ.toMonoidHom (u.out.1 * ϖ ^ e)) : ℂ)⁻¹ *
      ψ (σ ((u.out.1 * ϖ ^ e : Eˣ) : E)) = _; rw [hmul_map, hcoe_map]
  rw [h1]; exact gaussSum_summand_congr_aux hψ hf hϖσ hmk_eq
/-- **Galois-conjugation invariance of the local Tate epsilon factor** (both unramified and
ramified): $\varepsilon_E(s, \chi^c, \psi \circ \sigma) = \varepsilon_E(s, \chi, \psi)$. -/
theorem tateEpsilonFactor_conjDualChar {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_symm_cont : Continuous σ.symm)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ) (χ : PontryaginDual Eˣ) (s : ℂ) :
    tateEpsilonFactor (ψ.compAddMonoidHom σ.toAddMonoidHom) (conjDualChar σ hσ_cont χ) s =
      tateEpsilonFactor ψ χ s := by
  by_cases hχ : IsUnramifiedChar χ
  · have hχc := (isUnramifiedChar_conjDualChar_iff hσ_cont hσ_abs).mpr hχ
    rw [tateEpsilonFactor_of_isUnramified _ hχc, tateEpsilonFactor_of_isUnramified _ hχ,
      frobEigenval_conjDualChar_of_isUnramified hσ_cont hσ_abs hχ,
      addCharCond_comp_ringEquiv hσ_cont hσ_symm_cont hσ_abs hψ]
  · have hf : 1 ≤ charConductor χ := by
      have hne : charConductor χ ≠ 0 := fun h0 ↦ hχ ((charConductor_eq_zero_iff χ).mp h0)
      omega
    have hcond_χ := charConductor_conjDualChar hσ_cont hσ_abs χ
    rw [tateEpsilonFactor_of_ramified _ (hcond_χ.symm ▸ hf), tateEpsilonFactor_of_ramified _ hf,
      hcond_χ, addCharCond_comp_ringEquiv hσ_cont hσ_symm_cont hσ_abs hψ,
      tateGaussSum_conjDualChar hσ_cont hσ_symm_cont hσ_abs hψ hf]
/-- **Galois-conjugation invariance of the local Tate gamma factor** (both unramified and
ramified): $\gamma_E(s, \chi^c, \psi \circ \sigma) = \gamma_E(s, \chi, \psi)$. -/
theorem tateGammaFactor_conjDualChar {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_symm_cont : Continuous σ.symm)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ) (χ : PontryaginDual Eˣ) (s : ℂ) :
    tateGammaFactor (ψ.compAddMonoidHom σ.toAddMonoidHom) (conjDualChar σ hσ_cont χ) s =
      tateGammaFactor ψ χ s := by
  rw [tateGammaFactor_def, tateGammaFactor_def,
    tateEpsilonFactor_conjDualChar hσ_cont hσ_symm_cont hσ_abs hψ χ s, ← conjDualChar_inv,
    tateEulerFactor_conjDualChar hσ_cont hσ_abs χ⁻¹ (1 - s),
    tateEulerFactor_conjDualChar hσ_cont hσ_abs χ s]

end GaloisTateInvariance

/-! ### 3. Unramified Vertical Shift Character $|\cdot|_E^{it}$ -/

section UnramifiedShift
universe u

private lemma norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [show Complex.I * (r : ℂ) = (r : ℂ) * Complex.I by ring]
  exact Complex.norm_exp_ofReal_mul_I r
private lemma cpow_zpow_eq_cpow_mul {q : ℂ} (hq : q ≠ 0) (w : ℂ) (n : ℤ) :
    (q ^ w) ^ n = q ^ ((n : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero hq, ← Complex.exp_int_mul,
    show (n : ℂ) * (Complex.log q * w) = Complex.log q * ((n : ℂ) * w) by ring,
    ← Complex.cpow_def_of_ne_zero hq]
private lemma normalizedAbsoluteValue_units_pos {E : Type u} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (x : Eˣ) :
    (0 : ℝ) < (normalizedAbsoluteValue E (x : E) : ℝ) := by
  rw [normalizedAbsoluteValue_apply_ne_zero (x : E) x.ne_zero]
  have hq : (0 : ℝ) < (Nat.card 𝓀[E] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  push_cast; exact zpow_pos hq _
private lemma continuous_normalizedAbsoluteValue_units {E : Type u} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] :
    Continuous (fun x : Eˣ ↦ (normalizedAbsoluteValue E (x : E) : ℝ)) := by
  rw [continuous_iff_continuousAt]; intro x₀
  have hnhds : {x : Eˣ | x₀⁻¹ * x ∈ unitFiltration E 0} ∈ 𝓝 x₀ :=
    ((TauCeti.isOpen_unitFiltration (K := E) 0).preimage
      (continuous_const.mul continuous_id)).mem_nhds (by simp)
  refine (continuousAt_const (y := (normalizedAbsoluteValue E (x₀ : E) : ℝ))).congr
    (Filter.eventually_of_mem hnhds fun x hx ↦ ?_)
  dsimp only
  have hv : normalizedValuation E (x₀⁻¹ * x) = 1 :=
    (normalizedValuation_eq_one_iff _).mpr ((mem_unitFiltration_zero _).mp hx)
  rw [map_mul, map_inv, inv_mul_eq_one] at hv
  rw [normalizedAbsoluteValue_apply_ne_zero (x : E) x.ne_zero,
    normalizedAbsoluteValue_apply_ne_zero (x₀ : E) x₀.ne_zero]
  have hmk1 : Units.mk0 (x : E) x.ne_zero = x := by ext; rfl
  have hmk2 : Units.mk0 (x₀ : E) x₀.ne_zero = x₀ := by ext; rfl
  rw [hmk1, hmk2, hv]

/-- The unramified unitary character $x \mapsto |x|_E^{it} = \exp(i t \log |x|_E)$ on $E^\times$
for $t \in \mathbb{R}$. -/
noncomputable def unramShiftChar (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (t : ℝ) : PontryaginDual Eˣ where
  toFun x :=
    ⟨Complex.exp (Complex.I * ((t * Real.log (normalizedAbsoluteValue E (x : E) : ℝ) : ℝ) : ℂ)),
      by change _ ∈ Metric.sphere (0 : ℂ) 1
         rw [mem_sphere_zero_iff_norm]; exact norm_exp_I_mul_real _⟩
  map_one' := by ext; simp
  map_mul' x y := by
    ext; change Complex.exp _ = Complex.exp _ * Complex.exp _
    rw [← Complex.exp_add]; congr 1; rw [Units.val_mul, map_mul]; push_cast
    rw [Real.log_mul (normalizedAbsoluteValue_units_pos x).ne'
      (normalizedAbsoluteValue_units_pos y).ne']; push_cast; ring
  continuous_toFun := Continuous.subtype_mk
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_normalizedAbsoluteValue_units.log
        (fun x ↦ (normalizedAbsoluteValue_units_pos x).ne')))))) _

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
@[simp, grind =] theorem unramShiftChar_apply (t : ℝ) (x : Eˣ) :
    (unramShiftChar E t x : ℂ) = Complex.exp
      (Complex.I * ((t * Real.log (normalizedAbsoluteValue E (x : E) : ℝ) : ℝ) : ℂ)) := by rfl
theorem isUnramifiedChar_unramShiftChar (t : ℝ) : IsUnramifiedChar (unramShiftChar E t) := by
  rw [isUnramifiedChar_iff]; intro u hu; ext; rw [unramShiftChar_apply, Circle.coe_one]
  have hv : normalizedValuation E u = 1 :=
    (normalizedValuation_eq_one_iff u).mpr ((mem_unitFiltration_zero u).mp hu)
  have habs : (normalizedAbsoluteValue E (u : E) : ℝ) = 1 := by
    rw [normalizedAbsoluteValue_apply_ne_zero (u : E) u.ne_zero]
    have hmk : Units.mk0 (u : E) u.ne_zero = u := by ext; rfl
    rw [hmk, hv, toAdd_one, neg_zero, zpow_zero]; simp
  rw [habs, Real.log_one, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
@[simp] theorem unramShiftChar_inv (t : ℝ) : (unramShiftChar E t)⁻¹ = unramShiftChar E (-t) := by
  apply ContinuousMonoidHom.ext; intro x; ext
  change (((unramShiftChar E t x)⁻¹ : Circle) : ℂ) = (unramShiftChar E (-t) x : ℂ)
  rw [Circle.coe_inv_eq_conj, unramShiftChar_apply, unramShiftChar_apply, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal]; congr 1; push_cast; ring
theorem conjDualChar_unramShiftChar {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x) (t : ℝ) :
    conjDualChar σ hσ_cont (unramShiftChar E t) = unramShiftChar E t := by
  apply ContinuousMonoidHom.ext; intro x; ext
  change (unramShiftChar E t (Units.map σ.toMonoidHom x) : ℂ) = (unramShiftChar E t x : ℂ)
  rw [unramShiftChar_apply, unramShiftChar_apply]
  have hval : ((Units.map σ.toMonoidHom x : Eˣ) : E) = σ (x : E) := rfl; rw [hval, hσ_abs]
theorem frobEigenval_unramShiftChar (t : ℝ) :
    frobEigenval (unramShiftChar E t) = (Nat.card 𝓀[E] : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := E)
  rw [frobEigenval_eq_apply_uniformizer (isUnramifiedChar_unramShiftChar t) hϖ,
    unramShiftChar_apply]
  have habs : (normalizedAbsoluteValue E (ϖ : E) : ℝ) = (Nat.card 𝓀[E] : ℝ)⁻¹ := by
    rw [normalizedAbsoluteValue_apply_ne_zero (ϖ : E) ϖ.ne_zero]
    have hmk : Units.mk0 (ϖ : E) ϖ.ne_zero = ϖ := by ext; rfl
    rw [hmk, (isUniformizer_def (K := E) ϖ).mp hϖ, toAdd_ofAdd, zpow_neg_one]; simp
  have hq : (0 : ℝ) < (Nat.card 𝓀[E] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [habs, Real.log_inv, ← Complex.ofReal_natCast,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'), ← Complex.ofReal_log hq.le]
  congr 1; push_cast; ring
theorem charConductor_mul_unramShiftChar (χ : PontryaginDual Eˣ) (t : ℝ) :
    charConductor (χ * unramShiftChar E t) = charConductor χ := by
  have hunr := isUnramifiedChar_iff.mp (isUnramifiedChar_unramShiftChar (E := E) t)
  refine charConductor_eq_of_spec (fun u hu ↦ ?_) (fun hf ↦ ?_)
  · have hu0 : u ∈ unitFiltration E 0 := unitFiltration_antitone (Nat.zero_le _) hu
    change χ u * unramShiftChar E t u = 1; rw [charConductor_spec χ u hu, hunr u hu0, mul_one]
  · obtain ⟨u, hu_mem, hu_ne⟩ := exists_unitFiltration_pred_ne_one hf
    have hu0 : u ∈ unitFiltration E 0 := unitFiltration_antitone (Nat.zero_le _) hu_mem
    refine ⟨u, hu_mem, ?_⟩; change χ u * unramShiftChar E t u ≠ 1; rwa [hunr u hu0, mul_one]
/-- Vertical shift law for the local Tate Euler factor:
$L_E(s, \chi |\cdot|_E^{it}) = L_E(s + it, \chi)$. -/
theorem tateEulerFactor_mul_unramShiftChar (χ : PontryaginDual Eˣ) (t : ℝ) (s : ℂ) :
    tateEulerFactor (χ * unramShiftChar E t) s = tateEulerFactor χ (s + Complex.I * (t : ℂ)) := by
  have hiff : IsUnramifiedChar (χ * unramShiftChar E t) ↔ IsUnramifiedChar χ := by
    rw [← charConductor_eq_zero_iff, ← charConductor_eq_zero_iff, charConductor_mul_unramShiftChar]
  by_cases hχ : IsUnramifiedChar χ
  · have hq : (Nat.card 𝓀[E] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [tateEulerFactor_of_isUnramified (hiff.mpr hχ), tateEulerFactor_of_isUnramified hχ,
      frobEigenval_mul, frobEigenval_unramShiftChar, mul_assoc, ← Complex.cpow_add _ _ hq]
    congr 3; ring
  · rw [tateEulerFactor_of_not_isUnramified (fun h ↦ hχ (hiff.mp h)),
      tateEulerFactor_of_not_isUnramified hχ]
/-- Vertical shift law for the local Tate epsilon factor (both unramified and ramified):
$\varepsilon_E(s, \chi |\cdot|_E^{it}, \psi) = \varepsilon_E(s + it, \chi, \psi)$. -/
theorem tateEpsilonFactor_mul_unramShiftChar {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ)
    (χ : PontryaginDual Eˣ) (t : ℝ) (s : ℂ) :
    tateEpsilonFactor ψ (χ * unramShiftChar E t) s =
      tateEpsilonFactor ψ χ (s + Complex.I * (t : ℂ)) := by
  have hq : (Nat.card 𝓀[E] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hiff : IsUnramifiedChar (χ * unramShiftChar E t) ↔ IsUnramifiedChar χ := by
    rw [← charConductor_eq_zero_iff, ← charConductor_eq_zero_iff, charConductor_mul_unramShiftChar]
  by_cases hχ : IsUnramifiedChar χ
  · rw [tateEpsilonFactor_of_isUnramified ψ (hiff.mpr hχ), tateEpsilonFactor_of_isUnramified ψ hχ,
      frobEigenval_mul, mul_zpow, frobEigenval_unramShiftChar, mul_assoc]
    congr 1; rw [cpow_zpow_eq_cpow_mul hq, ← Complex.cpow_add _ _ hq]; congr 1; push_cast; ring
  · have hf : 1 ≤ charConductor χ := by
      have hne : charConductor χ ≠ 0 := fun h0 ↦ hχ ((charConductor_eq_zero_iff χ).mp h0)
      omega
    have hcond := charConductor_mul_unramShiftChar χ t
    have hft : 1 ≤ charConductor (χ * unramShiftChar E t) := hcond.symm ▸ hf
    rw [tateEpsilonFactor_of_ramified ψ hft, tateEpsilonFactor_of_ramified ψ hf, hcond]
    obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := E)
    rw [tateGaussSum_eq_raw hψ hft hϖ, tateGaussSum_eq_raw hψ hf hϖ]
    let _ : Fintype (UnitQuot E (charConductor (χ * unramShiftChar E t))) := Fintype.ofFinite _
    let _ : Fintype (UnitQuot E (charConductor χ)) := Fintype.ofFinite _
    rw [tateGaussSumRaw_eq_sum_lift, tateGaussSumRaw_eq_sum_lift]
    set e : ℤ := addCharCond ψ - (charConductor χ : ℤ)
    have hshift_val : ∀ u : unitFiltration E 0, (unramShiftChar E t (u.1 * ϖ ^ e) : ℂ)⁻¹ =
        (Nat.card 𝓀[E] : ℂ) ^ ((e : ℂ) * (Complex.I * (t : ℂ))) := fun u ↦ by
      rw [map_mul, isUnramifiedChar_iff.mp (isUnramifiedChar_unramShiftChar t) u.1 u.2, one_mul,
        map_zpow, Circle.coe_zpow,
        ← frobEigenval_eq_apply_uniformizer (isUnramifiedChar_unramShiftChar t) hϖ,
        frobEigenval_unramShiftChar, cpow_zpow_eq_cpow_mul hq, ← Complex.cpow_neg]; congr 1; ring
    have he_eq : addCharCond ψ - (charConductor (χ * unramShiftChar E t) : ℤ) = e := by rw [hcond]
    have hsum_eq :
        (∑ u : UnitQuot E (charConductor (χ * unramShiftChar E t)),
          ((χ * unramShiftChar E t)
              (u.out.1 * ϖ ^ (addCharCond ψ - (charConductor (χ * unramShiftChar E t) : ℤ))) :
              ℂ)⁻¹ *
            ψ ((u.out.1 * ϖ ^ (addCharCond ψ - (charConductor (χ * unramShiftChar E t) : ℤ)) :
              Eˣ) : E)) = (Nat.card 𝓀[E] : ℂ) ^ ((e : ℂ) * (Complex.I * (t : ℂ))) *
          ∑ u : UnitQuot E (charConductor χ),
            (χ (u.out.1 * ϖ ^ e) : ℂ)⁻¹ * ψ ((u.out.1 * ϖ ^ e : Eˣ) : E) := by
      rw [Finset.mul_sum]
      refine Finset.sum_equiv (Equiv.cast (congrArg (UnitQuot E) hcond)) (fun _ ↦ by simp)
        (fun u _ ↦ ?_)
      have hcast_out : ∀ {n m : ℕ} (hnm : n = m) (x : UnitQuot E n),
          (Equiv.cast (congrArg (UnitQuot E) hnm) x).out = x.out := fun hnm x ↦ by subst hnm; rfl
      rw [hcast_out hcond u, he_eq]
      change ((χ (u.out.1 * ϖ ^ e) * unramShiftChar E t (u.out.1 * ϖ ^ e) : Circle) : ℂ)⁻¹ * _ = _
      rw [Circle.coe_mul, mul_inv, hshift_val u.out]; ring
    rw [hsum_eq, hcond]
    have hexp :
        (Nat.card 𝓀[E] : ℂ) ^ ((((charConductor χ : ℤ) - addCharCond ψ : ℤ) : ℂ) * (1 / 2 - s)) *
          (Nat.card 𝓀[E] : ℂ) ^ ((e : ℂ) * (Complex.I * (t : ℂ))) =
        (Nat.card 𝓀[E] : ℂ) ^ ((((charConductor χ : ℤ) - addCharCond ψ : ℤ) : ℂ) *
          (1 / 2 - (s + Complex.I * (t : ℂ)))) := by
      rw [← Complex.cpow_add _ _ hq]; congr 1; simp only [e]; push_cast; ring
    rw [← hexp]; ring
/-- Vertical shift law for the local Tate gamma factor (both unramified and ramified):
$\gamma_E(s, \chi |\cdot|_E^{it}, \psi) = \gamma_E(s + it, \chi, \psi)$. -/
theorem tateGammaFactor_mul_unramShiftChar {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ)
    (χ : PontryaginDual Eˣ) (t : ℝ) (s : ℂ) :
    tateGammaFactor ψ (χ * unramShiftChar E t) s =
      tateGammaFactor ψ χ (s + Complex.I * (t : ℂ)) := by
  rw [tateGammaFactor_def, tateGammaFactor_def, tateEpsilonFactor_mul_unramShiftChar hψ χ t s,
    tateEulerFactor_mul_unramShiftChar χ t s, mul_inv, unramShiftChar_inv,
    tateEulerFactor_mul_unramShiftChar χ⁻¹ (-t) (1 - s)]; congr 2; congr 1; push_cast; ring

end UnramifiedShift

/-! ### 4. Parabolically Induced Unitary Gamma, L, and Epsilon Factors & Ten Commandments -/

section ParabolicInductionAndCommandments
universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- Product of local Tate gamma factors attached to a $\mathrm{GL}_r(E)$ block. -/
noncomputable def glBlockGamma (ψ : AddChar E ℂ) (τ : List (PontryaginDual Eˣ))
    (χ : PontryaginDual Eˣ) (s : ℂ) : ℂ := (τ.map (fun η ↦ tateGammaFactor ψ (η * χ) s)).prod
/-- Product of local Tate Euler factors attached to a $\mathrm{GL}_r(E)$ block. -/
noncomputable def glBlockEuler (τ : List (PontryaginDual Eˣ)) (χ : PontryaginDual Eˣ) (s : ℂ) :
    ℂ := (τ.map (fun η ↦ tateEulerFactor (η * χ) s)).prod
/-- Product of local Tate epsilon factors attached to a $\mathrm{GL}_r(E)$ block. -/
noncomputable def glBlockEpsilon (ψ : AddChar E ℂ) (τ : List (PontryaginDual Eˣ))
    (χ : PontryaginDual Eˣ) (s : ℂ) : ℂ := (τ.map (fun η ↦ tateEpsilonFactor ψ (η * χ) s)).prod
theorem glBlockGamma_def (ψ : AddChar E ℂ) (τ : List (PontryaginDual Eˣ)) (χ : PontryaginDual Eˣ)
    (s : ℂ) : glBlockGamma ψ τ χ s = (τ.map (fun η ↦ tateGammaFactor ψ (η * χ) s)).prod := by rfl
theorem glBlockEuler_def (τ : List (PontryaginDual Eˣ)) (χ : PontryaginDual Eˣ) (s : ℂ) :
    glBlockEuler τ χ s = (τ.map (fun η ↦ tateEulerFactor (η * χ) s)).prod := by rfl
theorem glBlockEpsilon_def (ψ : AddChar E ℂ) (τ : List (PontryaginDual Eˣ))
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    glBlockEpsilon ψ τ χ s = (τ.map (fun η ↦ tateEpsilonFactor ψ (η * χ) s)).prod := by rfl
@[simp] theorem glBlockGamma_nil (ψ : AddChar E ℂ) (χ : PontryaginDual Eˣ) (s : ℂ) :
    glBlockGamma ψ [] χ s = 1 := by rfl
@[simp] theorem glBlockGamma_cons (ψ : AddChar E ℂ) (η : PontryaginDual Eˣ)
    (τ : List (PontryaginDual Eˣ)) (χ : PontryaginDual Eˣ) (s : ℂ) :
    glBlockGamma ψ (η :: τ) χ s = tateGammaFactor ψ (η * χ) s * glBlockGamma ψ τ χ s := by rfl
@[simp] theorem glBlockGamma_append (ψ : AddChar E ℂ) (τ₁ τ₂ : List (PontryaginDual Eˣ))
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    glBlockGamma ψ (τ₁ ++ τ₂) χ s = glBlockGamma ψ τ₁ χ s * glBlockGamma ψ τ₂ χ s := by
  simp [glBlockGamma_def]
@[simp] theorem glBlockEuler_nil (χ : PontryaginDual Eˣ) (s : ℂ) :
    glBlockEuler (E := E) [] χ s = 1 := by rfl
@[simp] theorem glBlockEuler_cons (η : PontryaginDual Eˣ) (τ : List (PontryaginDual Eˣ))
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    glBlockEuler (η :: τ) χ s = tateEulerFactor (η * χ) s * glBlockEuler τ χ s := by rfl
@[simp] theorem glBlockEuler_append (τ₁ τ₂ : List (PontryaginDual Eˣ))
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    glBlockEuler (τ₁ ++ τ₂) χ s = glBlockEuler τ₁ χ s * glBlockEuler τ₂ χ s := by
  simp [glBlockEuler_def]
@[simp] theorem glBlockEpsilon_nil (ψ : AddChar E ℂ) (χ : PontryaginDual Eˣ) (s : ℂ) :
    glBlockEpsilon ψ [] χ s = 1 := by rfl
@[simp] theorem glBlockEpsilon_cons (ψ : AddChar E ℂ) (η : PontryaginDual Eˣ)
    (τ : List (PontryaginDual Eˣ)) (χ : PontryaginDual Eˣ) (s : ℂ) :
    glBlockEpsilon ψ (η :: τ) χ s = tateEpsilonFactor ψ (η * χ) s * glBlockEpsilon ψ τ χ s := by rfl
@[simp] theorem glBlockEpsilon_append (ψ : AddChar E ℂ) (τ₁ τ₂ : List (PontryaginDual Eˣ))
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    glBlockEpsilon ψ (τ₁ ++ τ₂) χ s = glBlockEpsilon ψ τ₁ χ s * glBlockEpsilon ψ τ₂ χ s := by
  simp [glBlockEpsilon_def]
theorem glBlockGamma_perm {ψ : AddChar E ℂ} {τ₁ τ₂ : List (PontryaginDual Eˣ)}
    (hperm : τ₁.Perm τ₂) (χ : PontryaginDual Eˣ) (s : ℂ) :
    glBlockGamma ψ τ₁ χ s = glBlockGamma ψ τ₂ χ s := (hperm.map _).prod_eq
theorem glBlockGamma_eq_epsilon_mul_euler_div (ψ : AddChar E ℂ) (τ : List (PontryaginDual Eˣ))
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    glBlockGamma ψ τ χ s =
      glBlockEpsilon ψ τ χ s * glBlockEuler (τ.map Inv.inv) χ⁻¹ (1 - s) / glBlockEuler τ χ s := by
  induction τ with
  | nil => simp
  | cons η τ ih =>
    simp only [glBlockGamma_cons, glBlockEpsilon_cons, glBlockEuler_cons, List.map_cons,
      tateGammaFactor_def, ih, mul_inv]; ring
theorem glBlockEpsilon_of_isUnramified_cond_zero {ψ : AddChar E ℂ} (hcond : addCharCond ψ = 0)
    {τ : List (PontryaginDual Eˣ)} {χ : PontryaginDual Eˣ} (hτ : ∀ η ∈ τ, IsUnramifiedChar η)
    (hχ : IsUnramifiedChar χ) (s : ℂ) : glBlockEpsilon ψ τ χ s = 1 := by
  induction τ with
  | nil => rfl
  | cons η τ ih =>
    rw [glBlockEpsilon_cons, tateEpsilonFactor_of_isUnramified_cond_zero hcond
      (isUnramifiedChar_mul (hτ η (List.mem_cons_self ..)) hχ),
      ih (fun ρ hρ ↦ hτ ρ (List.mem_cons_of_mem _ hρ)), one_mul]
theorem glBlockGamma_mul_inv {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ)
    (τ : List (PontryaginDual Eˣ)) (χ : PontryaginDual Eˣ) (s : ℂ)
    (hL : ∀ η ∈ τ, tateEulerFactor (η * χ) s ≠ 0)
    (hL_inv : ∀ η ∈ τ, tateEulerFactor (η⁻¹ * χ⁻¹) (1 - s) ≠ 0) :
    glBlockGamma ψ τ χ s * glBlockGamma ψ⁻¹ (τ.map Inv.inv) χ⁻¹ (1 - s) = 1 := by
  induction τ with
  | nil => simp
  | cons η τ ih =>
    simp only [glBlockGamma_cons, List.map_cons]
    have hpair : tateGammaFactor ψ (η * χ) s * tateGammaFactor ψ⁻¹ (η⁻¹ * χ⁻¹) (1 - s) = 1 := by
      rw [← mul_inv]; exact tateGammaFactor_mul_inv hψ (η * χ) s (hL η (List.mem_cons_self ..))
        (by rw [mul_inv]; exact hL_inv η (List.mem_cons_self ..))
    have hih := ih (fun ρ hρ ↦ hL ρ (List.mem_cons_of_mem _ hρ))
      (fun ρ hρ ↦ hL_inv ρ (List.mem_cons_of_mem _ hρ))
    calc _ = (tateGammaFactor ψ (η * χ) s * tateGammaFactor ψ⁻¹ (η⁻¹ * χ⁻¹) (1 - s)) *
          (glBlockGamma ψ τ χ s * glBlockGamma ψ⁻¹ (τ.map Inv.inv) χ⁻¹ (1 - s)) := by ring
      _ = 1 := by rw [hpair, hih, one_mul]
theorem glBlockGamma_conjDualChar {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_symm_cont : Continuous σ.symm)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ) (τ : List (PontryaginDual Eˣ))
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    glBlockGamma (ψ.compAddMonoidHom σ.toAddMonoidHom) (τ.map (conjDualChar σ hσ_cont))
        (conjDualChar σ hσ_cont χ) s = glBlockGamma ψ τ χ s := by
  induction τ with
  | nil => rfl
  | cons η τ ih =>
    simp only [List.map_cons, glBlockGamma_cons, ← conjDualChar_mul,
      tateGammaFactor_conjDualChar hσ_cont hσ_symm_cont hσ_abs hψ, ih]
theorem glBlockGamma_scaleAddChar {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ)
    (τ : List (PontryaginDual Eˣ)) (χ : PontryaginDual Eˣ) (a : Eˣ) (s : ℂ) :
    glBlockGamma (scaleAddChar (a : E) ψ) τ χ s = ((τ.prod a : Circle) : ℂ) *
      (χ a : ℂ) ^ τ.length * ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^
        ((τ.length : ℂ) * (s - 1 / 2)) * glBlockGamma ψ τ χ s := by
  have habs_ne : ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (normalizedAbsoluteValue_units_pos a).ne'
  induction τ with
  | nil => simp
  | cons η τ ih =>
    simp only [glBlockGamma_cons, List.prod_cons, List.length_cons,
      tateGammaFactor_scaleAddChar hψ, ih]
    have hmul_a : (((η * τ.prod) a : Circle) : ℂ) = (η a : ℂ) * (τ.prod a : ℂ) := rfl
    have hηχ : (((η * χ) a : Circle) : ℂ) = (η a : ℂ) * (χ a : ℂ) := rfl
    have hpow : ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^
        (((τ.length + 1 : ℕ) : ℂ) * (s - 1 / 2)) =
      ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^ (s - 1 / 2) *
        ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^ ((τ.length : ℂ) * (s - 1 / 2)) := by
      rw [← Complex.cpow_add _ _ habs_ne]; congr 1; push_cast; ring
    rw [hmul_a, hηχ, hpow, pow_succ]; ring

/-- Parabolically induced doubling gamma factor for
$\mathrm{Ind}_P^{U(W)}(\tau_1 \boxtimes \cdots \boxtimes \tau_k \boxtimes \pi_0)$. -/
noncomputable def parabolicInducedGamma (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (ψ : AddChar E ℂ) (τs : List (List (PontryaginDual Eˣ)))
    (γ₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (χ : PontryaginDual Eˣ) (s : ℂ) : ℂ :=
  γ₀ χ ψ s * (τs.map (fun τ ↦
    glBlockGamma ψ τ χ s * glBlockGamma ψ (τ.map (conjInvDualChar σ hσ_cont)) χ s)).prod
/-- Parabolically induced doubling Euler factor. -/
noncomputable def parabolicInducedEuler (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (τs : List (List (PontryaginDual Eˣ))) (L₀ : PontryaginDual Eˣ → ℂ → ℂ)
    (χ : PontryaginDual Eˣ) (s : ℂ) : ℂ :=
  L₀ χ s * (τs.map (fun τ ↦
    glBlockEuler τ χ s * glBlockEuler (τ.map (conjInvDualChar σ hσ_cont)) χ s)).prod
/-- Parabolically induced doubling epsilon factor. -/
noncomputable def parabolicInducedEpsilon (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (ψ : AddChar E ℂ) (τs : List (List (PontryaginDual Eˣ)))
    (ε₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (χ : PontryaginDual Eˣ) (s : ℂ) : ℂ :=
  ε₀ χ ψ s * (τs.map (fun τ ↦
    glBlockEpsilon ψ τ χ s * glBlockEpsilon ψ (τ.map (conjInvDualChar σ hσ_cont)) χ s)).prod
theorem parabolicInducedGamma_def (σ : E ≃+* E) (hσ_cont : Continuous σ) (ψ : AddChar E ℂ)
    (τs : List (List (PontryaginDual Eˣ))) (γ₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ)
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    parabolicInducedGamma σ hσ_cont ψ τs γ₀ χ s = γ₀ χ ψ s * (τs.map (fun τ ↦
      glBlockGamma ψ τ χ s * glBlockGamma ψ (τ.map (conjInvDualChar σ hσ_cont)) χ s)).prod := by
  rfl
theorem parabolicInducedEuler_def (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (τs : List (List (PontryaginDual Eˣ))) (L₀ : PontryaginDual Eˣ → ℂ → ℂ)
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    parabolicInducedEuler σ hσ_cont τs L₀ χ s = L₀ χ s * (τs.map (fun τ ↦
      glBlockEuler τ χ s * glBlockEuler (τ.map (conjInvDualChar σ hσ_cont)) χ s)).prod := by rfl
theorem parabolicInducedEpsilon_def (σ : E ≃+* E) (hσ_cont : Continuous σ) (ψ : AddChar E ℂ)
    (τs : List (List (PontryaginDual Eˣ))) (ε₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ)
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    parabolicInducedEpsilon σ hσ_cont ψ τs ε₀ χ s = ε₀ χ ψ s * (τs.map (fun τ ↦
      glBlockEpsilon ψ τ χ s * glBlockEpsilon ψ (τ.map (conjInvDualChar σ hσ_cont)) χ s)).prod :=
  by rfl
@[simp] theorem parabolicInducedGamma_nil (σ : E ≃+* E) (hσ_cont : Continuous σ) (ψ : AddChar E ℂ)
    (γ₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (χ : PontryaginDual Eˣ) (s : ℂ) :
    parabolicInducedGamma σ hσ_cont ψ [] γ₀ χ s = γ₀ χ ψ s := by simp [parabolicInducedGamma_def]
@[simp] theorem parabolicInducedEuler_nil (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (L₀ : PontryaginDual Eˣ → ℂ → ℂ) (χ : PontryaginDual Eˣ) (s : ℂ) :
    parabolicInducedEuler σ hσ_cont [] L₀ χ s = L₀ χ s := by simp [parabolicInducedEuler_def]
@[simp] theorem parabolicInducedEpsilon_nil (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (ψ : AddChar E ℂ) (ε₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (χ : PontryaginDual Eˣ)
    (s : ℂ) : parabolicInducedEpsilon σ hσ_cont ψ [] ε₀ χ s = ε₀ χ ψ s := by
  simp [parabolicInducedEpsilon_def]
/-- Local doubling gamma factor for $U(1) = E^1$:
$\gamma(s, \pi \times \chi, \psi) = \gamma_E(s, \mathrm{BC}(\pi) \chi, \psi)$. -/
noncomputable def u1GammaFactor (σ : E ≃+* E) (hσ : Function.Involutive σ) (hσ_cont : Continuous σ)
    (ψ : AddChar E ℂ) (π : PontryaginDual (unitaryOneGroup σ)) (χ : PontryaginDual Eˣ)
    (s : ℂ) : ℂ := tateGammaFactor ψ (u1BaseChange σ hσ hσ_cont π * χ) s
theorem u1GammaFactor_def (σ : E ≃+* E) (hσ : Function.Involutive σ) (hσ_cont : Continuous σ)
    (ψ : AddChar E ℂ) (π : PontryaginDual (unitaryOneGroup σ)) (χ : PontryaginDual Eˣ) (s : ℂ) :
    u1GammaFactor σ hσ hσ_cont ψ π χ s = tateGammaFactor ψ (u1BaseChange σ hσ hσ_cont π * χ) s :=
  by rfl
/-- Local doubling gamma factor for a quasi-split $U(1, 1)$ principal series $\mathrm{Ind}(\tau)$.
-/
noncomputable def u11PrincipalSeriesGamma (σ : E ≃+* E) (hσ_cont : Continuous σ) (ψ : AddChar E ℂ)
    (τ χ : PontryaginDual Eˣ) (s : ℂ) : ℂ :=
  tateGammaFactor ψ (τ * χ) s * tateGammaFactor ψ (conjInvDualChar σ hσ_cont τ * χ) s
theorem u11PrincipalSeriesGamma_def (σ : E ≃+* E) (hσ_cont : Continuous σ) (ψ : AddChar E ℂ)
    (τ χ : PontryaginDual Eˣ) (s : ℂ) : u11PrincipalSeriesGamma σ hσ_cont ψ τ χ s =
      tateGammaFactor ψ (τ * χ) s * tateGammaFactor ψ (conjInvDualChar σ hσ_cont τ * χ) s := by rfl
/-- **Commandment 3a (Single-step multiplicativity)**. -/
theorem parabolicInducedGamma_cons (σ : E ≃+* E) (hσ_cont : Continuous σ) (ψ : AddChar E ℂ)
    (τ : List (PontryaginDual Eˣ)) (τs : List (List (PontryaginDual Eˣ)))
    (γ₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (χ : PontryaginDual Eˣ) (s : ℂ) :
    parabolicInducedGamma σ hσ_cont ψ (τ :: τs) γ₀ χ s =
      (glBlockGamma ψ τ χ s * glBlockGamma ψ (τ.map (conjInvDualChar σ hσ_cont)) χ s) *
        parabolicInducedGamma σ hσ_cont ψ τs γ₀ χ s := by
  simp only [parabolicInducedGamma_def, List.map_cons, List.prod_cons]; ring
/-- **Commandment 3b (Transitivity / induction in stages)**. -/
theorem parabolicInducedGamma_append (σ : E ≃+* E) (hσ_cont : Continuous σ) (ψ : AddChar E ℂ)
    (τs₁ τs₂ : List (List (PontryaginDual Eˣ))) (γ₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ)
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    parabolicInducedGamma σ hσ_cont ψ (τs₁ ++ τs₂) γ₀ χ s =
      parabolicInducedGamma σ hσ_cont ψ τs₁
        (fun χ' ψ' s' ↦ parabolicInducedGamma σ hσ_cont ψ' τs₂ γ₀ χ' s') χ s := by
  simp only [parabolicInducedGamma_def, List.map_append, List.prod_append]; ring
/-- **Commandment 1a (Levi-block permutation invariance)**. -/
theorem parabolicInducedGamma_perm_blocks (σ : E ≃+* E) (hσ_cont : Continuous σ) (ψ : AddChar E ℂ)
    {τs₁ τs₂ : List (List (PontryaginDual Eˣ))} (hperm : τs₁.Perm τs₂)
    (γ₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (χ : PontryaginDual Eˣ) (s : ℂ) :
    parabolicInducedGamma σ hσ_cont ψ τs₁ γ₀ χ s = parabolicInducedGamma σ hσ_cont ψ τs₂ γ₀ χ s :=
  by simp only [parabolicInducedGamma_def]; rw [(hperm.map _).prod_eq]
/-- **Commandment 1b (Within-block permutation invariance)**. -/
theorem parabolicInducedGamma_perm_within (σ : E ≃+* E) (hσ_cont : Continuous σ) (ψ : AddChar E ℂ)
    {τs₁ τs₂ : List (List (PontryaginDual Eˣ))} (hperm : List.Forall₂ List.Perm τs₁ τs₂)
    (γ₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (χ : PontryaginDual Eˣ) (s : ℂ) :
    parabolicInducedGamma σ hσ_cont ψ τs₁ γ₀ χ s =
      parabolicInducedGamma σ hσ_cont ψ τs₂ γ₀ χ s := by
  induction hperm with
  | nil => rfl
  | cons hτ _ ih =>
    rw [parabolicInducedGamma_cons, parabolicInducedGamma_cons,
      glBlockGamma_perm hτ, glBlockGamma_perm (hτ.map _), ih]
/-- General relation $\gamma = \varepsilon \cdot L^\vee(1 - s) / L(s)$ for parabolically induced
unitary representations. -/
theorem parabolicInducedGamma_eq_epsilon_mul_euler_div (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (ψ : AddChar E ℂ) (τs : List (List (PontryaginDual Eˣ)))
    (γ₀ ε₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (L₀ L₀_dual : PontryaginDual Eˣ → ℂ → ℂ)
    (χ : PontryaginDual Eˣ) (s : ℂ) (h₀ : γ₀ χ ψ s = ε₀ χ ψ s * L₀_dual χ⁻¹ (1 - s) / L₀ χ s) :
    parabolicInducedGamma σ hσ_cont ψ τs γ₀ χ s = parabolicInducedEpsilon σ hσ_cont ψ τs ε₀ χ s *
      parabolicInducedEuler σ hσ_cont (τs.map (List.map Inv.inv)) L₀_dual χ⁻¹ (1 - s) /
        parabolicInducedEuler σ hσ_cont τs L₀ χ s := by
  induction τs with
  | nil => simpa using h₀
  | cons τ τs ih =>
    have hmap_inv : (τ.map (conjInvDualChar σ hσ_cont)).map Inv.inv =
        (τ.map Inv.inv).map (conjInvDualChar σ hσ_cont) := by
      rw [List.map_map, List.map_map]; congr 1
    rw [parabolicInducedGamma_cons, ih, glBlockGamma_eq_epsilon_mul_euler_div ψ τ χ s,
      glBlockGamma_eq_epsilon_mul_euler_div ψ (τ.map (conjInvDualChar σ hσ_cont)) χ s, hmap_inv]
    simp only [parabolicInducedEpsilon_def, parabolicInducedEuler_def, List.map_cons,
      List.prod_cons]; ring
/-- **Commandment 2 (Unramified L-ratio agreement)**: for unramified data and conductor-zero
$\psi$, $\gamma(s, \pi \times \chi, \psi) = L(1 - s, \pi^\vee \times \chi^{-1}) /
L(s, \pi \times \chi)$. -/
theorem parabolicInducedGamma_of_isUnramified_cond_zero {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {ψ : AddChar E ℂ} (hcond : addCharCond ψ = 0) {τs : List (List (PontryaginDual Eˣ))}
    (γ₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (L₀ L₀_dual : PontryaginDual Eˣ → ℂ → ℂ)
    {χ : PontryaginDual Eˣ} (hτs : ∀ τ ∈ τs, ∀ η ∈ τ, IsUnramifiedChar η)
    (hχ : IsUnramifiedChar χ) (s : ℂ) (h₀ : γ₀ χ ψ s = L₀_dual χ⁻¹ (1 - s) / L₀ χ s) :
    parabolicInducedGamma σ hσ_cont ψ τs γ₀ χ s =
      parabolicInducedEuler σ hσ_cont (τs.map (List.map Inv.inv)) L₀_dual χ⁻¹ (1 - s) /
        parabolicInducedEuler σ hσ_cont τs L₀ χ s := by
  have heps : parabolicInducedEpsilon σ hσ_cont ψ τs (fun _ _ _ ↦ 1) χ s = 1 := by
    induction τs with
    | nil => simp
    | cons τ τs ih =>
      simp only [parabolicInducedEpsilon_def, List.map_cons, List.prod_cons, one_mul] at ih ⊢
      have hτ : ∀ η ∈ τ, IsUnramifiedChar η := hτs τ (List.mem_cons_self ..)
      have hτc : ∀ η ∈ τ.map (conjInvDualChar σ hσ_cont), IsUnramifiedChar η := by
        intro ρ hρ; rcases List.mem_map.mp hρ with ⟨η, hη, rfl⟩
        exact (isUnramifiedChar_conjInvDualChar_iff hσ_cont hσ_abs).mpr (hτ η hη)
      rw [glBlockEpsilon_of_isUnramified_cond_zero hcond hτ hχ s,
        glBlockEpsilon_of_isUnramified_cond_zero hcond hτc hχ s, one_mul, one_mul,
        ih (fun τ' hτ' ↦ hτs τ' (List.mem_cons_of_mem _ hτ'))]
  rw [parabolicInducedGamma_eq_epsilon_mul_euler_div σ hσ_cont ψ τs γ₀ (fun _ _ _ ↦ 1) L₀ L₀_dual
      χ s (by simpa using h₀), heps, one_mul]
/-- **Commandment 4 ($U(1, 1)$ principal-series Tate normalization)**. -/
theorem parabolicInducedGamma_singleton_singleton (σ : E ≃+* E) (hσ_cont : Continuous σ)
    (ψ : AddChar E ℂ) (τ χ : PontryaginDual Eˣ) (s : ℂ) :
    parabolicInducedGamma σ hσ_cont ψ [[τ]] (fun _ _ _ ↦ 1) χ s =
      u11PrincipalSeriesGamma σ hσ_cont ψ τ χ s := by
  simp [parabolicInducedGamma_def, glBlockGamma_def, u11PrincipalSeriesGamma_def]

/-- **Commandment 5 (Functional equation for parabolically induced representations)**:
$\gamma(s, \pi \times \chi, \psi) \gamma(1 - s, \pi^\vee \times \chi^{-1}, \psi^{-1}) = 1$. -/
theorem parabolicInducedGamma_mul_inv (σ : E ≃+* E) (hσ_cont : Continuous σ)
    {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ) (τs : List (List (PontryaginDual Eˣ)))
    (γ₀ γ₀_dual : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (χ : PontryaginDual Eˣ) (s : ℂ)
    (h₀ : γ₀ χ ψ s * γ₀_dual χ⁻¹ ψ⁻¹ (1 - s) = 1)
    (hL : ∀ τ ∈ τs, ∀ η ∈ τ,
      tateEulerFactor (η * χ) s ≠ 0 ∧ tateEulerFactor (conjInvDualChar σ hσ_cont η * χ) s ≠ 0)
    (hL_inv : ∀ τ ∈ τs, ∀ η ∈ τ,
      tateEulerFactor (η⁻¹ * χ⁻¹) (1 - s) ≠ 0 ∧
      tateEulerFactor ((conjInvDualChar σ hσ_cont η)⁻¹ * χ⁻¹) (1 - s) ≠ 0) :
    parabolicInducedGamma σ hσ_cont ψ τs γ₀ χ s *
      parabolicInducedGamma σ hσ_cont ψ⁻¹ (τs.map (List.map Inv.inv)) γ₀_dual χ⁻¹ (1 - s) = 1 := by
  induction τs with
  | nil => simpa using h₀
  | cons τ τs ih =>
    simp only [List.map_cons, parabolicInducedGamma_cons]
    have hmap_inv : (τ.map Inv.inv).map (conjInvDualChar σ hσ_cont) =
        (τ.map (conjInvDualChar σ hσ_cont)).map Inv.inv := by
      rw [List.map_map, List.map_map]; congr 1
    have h1 := glBlockGamma_mul_inv hψ τ χ s (fun η hη ↦ (hL τ (List.mem_cons_self ..) η hη).1)
      (fun η hη ↦ (hL_inv τ (List.mem_cons_self ..) η hη).1)
    have h2 : glBlockGamma ψ (τ.map (conjInvDualChar σ hσ_cont)) χ s *
        glBlockGamma ψ⁻¹ ((τ.map Inv.inv).map (conjInvDualChar σ hσ_cont)) χ⁻¹ (1 - s) = 1 := by
      rw [hmap_inv]; refine glBlockGamma_mul_inv hψ _ χ s ?_ ?_
      · intro ρ hρ; rcases List.mem_map.mp hρ with ⟨η, hη, rfl⟩
        exact (hL τ (List.mem_cons_self ..) η hη).2
      · intro ρ hρ; rcases List.mem_map.mp hρ with ⟨η, hη, rfl⟩
        exact (hL_inv τ (List.mem_cons_self ..) η hη).2
    have hih := ih (fun τ' hτ' ↦ hL τ' (List.mem_cons_of_mem _ hτ'))
      (fun τ' hτ' ↦ hL_inv τ' (List.mem_cons_of_mem _ hτ'))
    calc _ = (glBlockGamma ψ τ χ s * glBlockGamma ψ⁻¹ (τ.map Inv.inv) χ⁻¹ (1 - s)) *
          (glBlockGamma ψ (τ.map (conjInvDualChar σ hσ_cont)) χ s *
            glBlockGamma ψ⁻¹ ((τ.map Inv.inv).map (conjInvDualChar σ hσ_cont)) χ⁻¹ (1 - s)) *
          (parabolicInducedGamma σ hσ_cont ψ τs γ₀ χ s *
            parabolicInducedGamma σ hσ_cont ψ⁻¹ (τs.map (List.map Inv.inv)) γ₀_dual χ⁻¹ (1 - s)) :=
          by ring
      _ = 1 := by rw [h1, h2, hih]; ring
/-- **Commandment 5 for $U(1)$**. -/
theorem u1GammaFactor_mul_inv (σ : E ≃+* E) (hσ : Function.Involutive σ) (hσ_cont : Continuous σ)
    {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ) (π : PontryaginDual (unitaryOneGroup σ))
    (χ : PontryaginDual Eˣ) (s : ℂ) (hL : tateEulerFactor (u1BaseChange σ hσ hσ_cont π * χ) s ≠ 0)
    (hL_inv : tateEulerFactor (u1BaseChange σ hσ hσ_cont π⁻¹ * χ⁻¹) (1 - s) ≠ 0) :
    u1GammaFactor σ hσ hσ_cont ψ π χ s * u1GammaFactor σ hσ hσ_cont ψ⁻¹ π⁻¹ χ⁻¹ (1 - s) = 1 := by
  rw [u1GammaFactor_def, u1GammaFactor_def, u1BaseChange_inv, ← mul_inv]
  exact tateGammaFactor_mul_inv hψ (u1BaseChange σ hσ hσ_cont π * χ) s hL
    (by rwa [mul_inv, ← u1BaseChange_inv])
/-- **Commandment 5 for $U(1, 1)$ principal series**. -/
theorem u11PrincipalSeriesGamma_mul_inv (σ : E ≃+* E) (hσ_cont : Continuous σ)
    {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ) (τ χ : PontryaginDual Eˣ) (s : ℂ)
    (hL₁ : tateEulerFactor (τ * χ) s ≠
      0) (hL₂ : tateEulerFactor (conjInvDualChar σ hσ_cont τ * χ) s ≠ 0)
    (hL₁_inv : tateEulerFactor (τ⁻¹ * χ⁻¹) (1 - s) ≠ 0)
    (hL₂_inv : tateEulerFactor ((conjInvDualChar σ hσ_cont τ)⁻¹ * χ⁻¹) (1 - s) ≠ 0) :
    u11PrincipalSeriesGamma σ hσ_cont ψ τ χ s *
      u11PrincipalSeriesGamma σ hσ_cont ψ⁻¹ τ⁻¹ χ⁻¹ (1 - s) = 1 := by
  have h1 := parabolicInducedGamma_mul_inv σ hσ_cont hψ [[τ]] (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
    χ s (one_mul 1)
    (by intro τ' hτ' η hη; rw [List.mem_singleton] at hτ'; subst hτ'
        rw [List.mem_singleton] at hη; subst hη; exact ⟨hL₁, hL₂⟩)
    (by intro τ' hτ' η hη; rw [List.mem_singleton] at hτ'; subst hτ'
        rw [List.mem_singleton] at hη; subst hη; exact ⟨hL₁_inv, hL₂_inv⟩)
  simpa only [List.map_cons, List.map_nil, parabolicInducedGamma_singleton_singleton] using h1
/-- **Commandment 6 (Conjugate-contragredient equivariance)**:
$\gamma(s, \pi^c \times \chi^c, \psi \circ \sigma) = \gamma(s, \pi \times \chi, \psi)$. -/
theorem parabolicInducedGamma_conjDualChar {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_symm_cont : Continuous σ.symm)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ) (τs : List (List (PontryaginDual Eˣ)))
    (γ₀ γ₀_conj : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (χ : PontryaginDual Eˣ) (s : ℂ)
    (h₀ : γ₀_conj (conjDualChar σ hσ_cont χ) (ψ.compAddMonoidHom σ.toAddMonoidHom) s = γ₀ χ ψ s) :
    parabolicInducedGamma σ hσ_cont (ψ.compAddMonoidHom σ.toAddMonoidHom)
        (τs.map (List.map (conjDualChar σ hσ_cont))) γ₀_conj (conjDualChar σ hσ_cont χ) s =
      parabolicInducedGamma σ hσ_cont ψ τs γ₀ χ s := by
  induction τs with
  | nil => simpa using h₀
  | cons τ τs ih =>
    simp only [List.map_cons, parabolicInducedGamma_cons]
    have hcomm : (τ.map (conjDualChar σ hσ_cont)).map (conjInvDualChar σ hσ_cont) =
        (τ.map (conjInvDualChar σ hσ_cont)).map (conjDualChar σ hσ_cont) := by
      rw [List.map_map, List.map_map]; congr 1
    rw [glBlockGamma_conjDualChar hσ_cont hσ_symm_cont hσ_abs hψ, hcomm,
      glBlockGamma_conjDualChar hσ_cont hσ_symm_cont hσ_abs hψ, ih]
/-- **Commandment 6 for $U(1)$**. -/
theorem u1GammaFactor_conjDualChar {σ : E ≃+* E} (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (hσ_symm_cont : Continuous σ.symm)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ) (π : PontryaginDual (unitaryOneGroup σ))
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    u1GammaFactor σ hσ hσ_cont (ψ.compAddMonoidHom σ.toAddMonoidHom) π⁻¹
        (conjDualChar σ hσ_cont χ) s = u1GammaFactor σ hσ hσ_cont ψ π χ s := by
  rw [u1GammaFactor_def, u1GammaFactor_def, u1BaseChange_inv,
    ← (isConjSelfDualChar_iff σ hσ_cont _).mp (isConjSelfDualChar_u1BaseChange σ hσ hσ_cont π),
    ← conjDualChar_mul]
  exact tateGammaFactor_conjDualChar hσ_cont hσ_symm_cont hσ_abs hψ _ s
/-- **Commandment 6 for $U(1, 1)$ principal series**. -/
theorem u11PrincipalSeriesGamma_conjDualChar {σ : E ≃+* E} (hσ_cont : Continuous σ)
    (hσ_symm_cont : Continuous σ.symm)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x)
    {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ) (τ χ : PontryaginDual Eˣ) (s : ℂ) :
    u11PrincipalSeriesGamma σ hσ_cont (ψ.compAddMonoidHom σ.toAddMonoidHom)
        (conjDualChar σ hσ_cont τ) (conjDualChar σ hσ_cont χ) s =
      u11PrincipalSeriesGamma σ hσ_cont ψ τ χ s := by
  have h1 := parabolicInducedGamma_conjDualChar hσ_cont hσ_symm_cont hσ_abs hψ [[τ]]
    (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) χ s rfl
  simpa only [List.map_cons, List.map_nil, parabolicInducedGamma_singleton_singleton] using h1
/-- **Commandment 7 (Additive-character dependence)**. -/
theorem parabolicInducedGamma_scaleAddChar (σ : E ≃+* E) (hσ_cont : Continuous σ)
    {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ) (τs : List (List (PontryaginDual Eˣ)))
    (γ₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (n₀ : ℕ) (ω₀ χ : PontryaginDual Eˣ)
    (a : Eˣ) (s : ℂ)
    (h₀ : γ₀ χ (scaleAddChar (a : E) ψ) s = (ω₀ a : ℂ) * (χ a : ℂ) ^ n₀ *
      ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^ ((n₀ : ℂ) * (s - 1 / 2)) * γ₀ χ ψ s) :
    parabolicInducedGamma σ hσ_cont (scaleAddChar (a : E) ψ) τs γ₀ χ s =
      (inducedCentralChar σ hσ_cont τs ω₀ a : ℂ) * (χ a : ℂ) ^ (inducedRank τs n₀) *
        ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^ ((inducedRank τs n₀ : ℂ) * (s - 1 / 2)) *
          parabolicInducedGamma σ hσ_cont ψ τs γ₀ χ s := by
  have habs_ne : ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (normalizedAbsoluteValue_units_pos a).ne'
  induction τs with
  | nil => simpa using h₀
  | cons τ τs ih =>
    rw [parabolicInducedGamma_cons, parabolicInducedGamma_cons,
      glBlockGamma_scaleAddChar hψ τ χ a s,
      glBlockGamma_scaleAddChar hψ (τ.map (conjInvDualChar σ hσ_cont)) χ a s, ih,
      List.length_map, inducedCentralChar_cons, inducedRank_cons]
    have hprod_pair : (τ.map (fun η ↦ η * conjInvDualChar σ hσ_cont η)).prod =
        τ.prod * (τ.map (conjInvDualChar σ hσ_cont)).prod := by
      clear ih; induction τ with
      | nil => simp
      | cons η τ ihτ => simp only [List.map_cons, List.prod_cons, ihτ]; ac_rfl
    have hcent : (((τ.map (fun η ↦ η * conjInvDualChar σ hσ_cont η)).prod *
        inducedCentralChar σ hσ_cont τs ω₀) a : ℂ) = (τ.prod a : ℂ) *
      ((τ.map (conjInvDualChar σ hσ_cont)).prod a : ℂ) *
        (inducedCentralChar σ hσ_cont τs ω₀ a : ℂ) := by rw [hprod_pair]; rfl
    have hpow_χ : (χ a : ℂ) ^ (inducedRank τs n₀ + 2 * τ.length) =
        (χ a : ℂ) ^ τ.length * (χ a : ℂ) ^ τ.length * (χ a : ℂ) ^ inducedRank τs n₀ := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpow_abs : ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^
        (((inducedRank τs n₀ + 2 * τ.length : ℕ) : ℂ) * (s - 1 / 2)) =
        ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^ ((τ.length : ℂ) * (s - 1 / 2)) *
        ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^ ((τ.length : ℂ) * (s - 1 / 2)) *
        ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^ ((inducedRank τs n₀ : ℂ) * (s -
          1 / 2)) := by
      rw [← Complex.cpow_add _ _ habs_ne, ← Complex.cpow_add _ _ habs_ne]; congr 1; push_cast; ring
    rw [hcent, hpow_χ, hpow_abs]; ring
theorem u1GammaFactor_scaleAddChar (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ)
    (π : PontryaginDual (unitaryOneGroup σ)) (χ : PontryaginDual Eˣ) (a : Eˣ) (s : ℂ) :
    u1GammaFactor σ hσ hσ_cont (scaleAddChar (a : E) ψ) π χ s =
      (u1BaseChange σ hσ hσ_cont π a : ℂ) * (χ a : ℂ) *
        ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^ (s - 1 / 2) *
          u1GammaFactor σ hσ hσ_cont ψ π χ s := by
  rw [u1GammaFactor_def, u1GammaFactor_def, tateGammaFactor_scaleAddChar hψ]
  change ((u1BaseChange σ hσ hσ_cont π a : ℂ) * (χ a : ℂ)) * _ * _ = _; ring
/-- **Commandment 8a (Central-character twist by $\mathrm{BC}(\eta)$)**. -/
theorem parabolicInducedGamma_twist_u1BaseChange (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (ψ : AddChar E ℂ) (τs : List (List (PontryaginDual Eˣ)))
    (γ₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (η : PontryaginDual (unitaryOneGroup σ))
    (χ : PontryaginDual Eˣ) (s : ℂ) :
    parabolicInducedGamma σ hσ_cont ψ
        (τs.map (List.map (fun ρ ↦ ρ * u1BaseChange σ hσ hσ_cont η)))
        (fun χ' ψ' s' ↦ γ₀ (u1BaseChange σ hσ hσ_cont η * χ') ψ' s') χ s =
      parabolicInducedGamma σ hσ_cont ψ τs γ₀ (u1BaseChange σ hσ hσ_cont η * χ) s := by
  set μ : PontryaginDual Eˣ := u1BaseChange σ hσ hσ_cont η
  have hμ : conjInvDualChar σ hσ_cont μ = μ :=
    (isConjSelfDualChar_iff_conjInvDualChar_eq σ hσ_cont μ).mp
      (isConjSelfDualChar_u1BaseChange σ hσ hσ_cont η)
  induction τs with
  | nil => simp [μ]
  | cons τ τs ih =>
    simp only [List.map_cons, parabolicInducedGamma_cons, ih]; congr 1; congr 1
    · simp only [glBlockGamma_def, List.map_map]; congr 2; funext ρ
      simp only [Function.comp_apply]; congr 1; ac_rfl
    · simp only [glBlockGamma_def, List.map_map]; congr 2; funext ρ
      simp only [Function.comp_apply, conjInvDualChar_mul, hμ]; congr 1; ac_rfl
/-- **Commandment 8b (Vertical shift law $s \mapsto s + it$)**. -/
theorem parabolicInducedGamma_mul_unramShiftChar (σ : E ≃+* E) (hσ_cont : Continuous σ)
    {ψ : AddChar E ℂ} (hψ : IsSmoothAddChar ψ) (τs : List (List (PontryaginDual Eˣ)))
    (γ₀ : PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) (χ : PontryaginDual Eˣ) (t : ℝ) (s : ℂ)
    (h₀ : γ₀ (χ * unramShiftChar E t) ψ s = γ₀ χ ψ (s + Complex.I * (t : ℂ))) :
    parabolicInducedGamma σ hσ_cont ψ τs γ₀ (χ * unramShiftChar E t) s =
      parabolicInducedGamma σ hσ_cont ψ τs γ₀ χ (s + Complex.I * (t : ℂ)) := by
  have hblk : ∀ τ : List (PontryaginDual Eˣ), glBlockGamma ψ τ (χ * unramShiftChar E t) s =
      glBlockGamma ψ τ χ (s + Complex.I * (t : ℂ)) := fun τ ↦ by
    induction τ with
    | nil => rfl
    | cons η τ ih =>
      rw [glBlockGamma_cons, glBlockGamma_cons, ← mul_assoc,
        tateGammaFactor_mul_unramShiftChar hψ (η * χ) t s, ih]
  induction τs with
  | nil => simpa using h₀
  | cons τ τs ih =>
    rw [parabolicInducedGamma_cons, parabolicInducedGamma_cons, hblk τ,
      hblk (τ.map (conjInvDualChar σ hσ_cont)), ih]

end ParabolicInductionAndCommandments

/-! ### 5. `IsLapidRallisGamma` Predicate, Uniqueness Theorems, and Concrete Instantiation -/

/-- **Global-to-local uniqueness at a distinguished place (Lapid--Rallis 2005, Theorem 4)**:
if two families of local gamma factors agree at every place $v \in S \setminus \{v_0\}$ and satisfy
the same global functional equation $L^S(s) = (\prod_{v \in S} \gamma^{(i)}_v(s)) L^S(1 - s)$ with
$L^S(1 - s) \ne 0$ and $\gamma^{(1)}_v(s) \ne 0$ for all $v \in S \setminus \{v_0\}$, then
$\gamma^{(1)}_{v_0}(s) = \gamma^{(2)}_{v_0}(s)$. -/
theorem eq_at_distinguished_place_of_global_compat {ι : Type*}
    (S : Finset ι) {v₀ : ι} (hv₀ : v₀ ∈ S) (γ₁ γ₂ : ι → ℂ → ℂ) (L_S : ℂ → ℂ) (s : ℂ)
    (hagree : ∀ v ∈ S, v ≠ v₀ → γ₁ v s = γ₂ v s)
    (hfe₁ : L_S s = (∏ v ∈ S, γ₁ v s) * L_S (1 - s))
    (hfe₂ : L_S s = (∏ v ∈ S, γ₂ v s) * L_S (1 - s))
    (hL_ne : L_S (1 - s) ≠ 0) (hγ_ne : ∀ v ∈ S, v ≠ v₀ → γ₁ v s ≠ 0) : γ₁ v₀ s = γ₂ v₀ s := by
  classical
  have hprod_eq : (∏ v ∈ S, γ₁ v s) = ∏ v ∈ S, γ₂ v s :=
    mul_right_cancel₀ hL_ne (hfe₁.symm.trans hfe₂)
  rw [← Finset.mul_prod_erase S (fun v ↦ γ₁ v s) hv₀,
    ← Finset.mul_prod_erase S (fun v ↦ γ₂ v s) hv₀] at hprod_eq
  have herase_eq : (∏ v ∈ S.erase v₀, γ₁ v s) = ∏ v ∈ S.erase v₀, γ₂ v s :=
    Finset.prod_congr rfl fun v hv ↦ hagree v (Finset.mem_of_mem_erase hv)
      (Finset.ne_of_mem_erase hv)
  have herase_ne : (∏ v ∈ S.erase v₀, γ₁ v s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v hv ↦
    hγ_ne v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
  rw [herase_eq] at hprod_eq; exact mul_right_cancel₀ (herase_eq ▸ herase_ne) hprod_eq

section GammaSystemAndUniqueness
universe u v
variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- Predicate characterizing a local doubling gamma-factor family
`γ : List (List (PontryaginDual Eˣ)) → BaseRep → PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ`
satisfying the Lapid--Rallis Ten Commandments on parabolically induced unitary representations
from $\mathrm{GL}_{r_1}(E) \times \cdots \times \mathrm{GL}_{r_k}(E) \times U(W_0)$. -/
structure IsLapidRallisGamma (σ : E ≃+* E) (hσ_cont : Continuous σ) {BaseRep : Type v}
    (baseRank : BaseRep → ℕ) (baseCentralChar : BaseRep → PontryaginDual Eˣ)
    (baseDual baseConj : BaseRep → BaseRep) (baseEuler : BaseRep → PontryaginDual Eˣ → ℂ → ℂ)
    (γ : List (List (PontryaginDual Eˣ)) → BaseRep → PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ) :
    Prop where
  perm_blocks : ∀ {τs₁ τs₂ : List (List (PontryaginDual Eˣ))}, τs₁.Perm τs₂ →
    ∀ π₀ χ ψ s, γ τs₁ π₀ χ ψ s = γ τs₂ π₀ χ ψ s
  perm_within : ∀ {τs₁ τs₂ : List (List (PontryaginDual Eˣ))},
    List.Forall₂ List.Perm τs₁ τs₂ → ∀ π₀ χ ψ s, γ τs₁ π₀ χ ψ s = γ τs₂ π₀ χ ψ s
  unramified_eq : ∀ (τs : List (List (PontryaginDual Eˣ))) (π₀ : BaseRep)
    (χ : PontryaginDual Eˣ) (ψ : AddChar E ℂ) (s : ℂ), addCharCond ψ = 0 →
    (∀ τ ∈ τs, ∀ η ∈ τ, IsUnramifiedChar η) → IsUnramifiedChar χ →
    γ [] π₀ χ ψ s = baseEuler (baseDual π₀) χ⁻¹ (1 - s) / baseEuler π₀ χ s →
    γ τs π₀ χ ψ s = parabolicInducedEuler σ hσ_cont (τs.map (List.map Inv.inv))
      (baseEuler (baseDual π₀)) χ⁻¹ (1 - s) / parabolicInducedEuler σ hσ_cont τs (baseEuler π₀) χ s
  multiplicativity : ∀ (τ : List (PontryaginDual Eˣ)) (τs : List (List (PontryaginDual Eˣ)))
    (π₀ : BaseRep) (χ : PontryaginDual Eˣ) (ψ : AddChar E ℂ) (s : ℂ),
    γ (τ :: τs) π₀ χ ψ s = (glBlockGamma ψ τ χ s *
      glBlockGamma ψ (τ.map (conjInvDualChar σ hσ_cont)) χ s) * γ τs π₀ χ ψ s
  functional_eq : ∀ (τs : List (List (PontryaginDual Eˣ))) (π₀ : BaseRep)
    (χ : PontryaginDual Eˣ) (ψ : AddChar E ℂ) (s : ℂ), IsSmoothAddChar ψ →
    γ [] π₀ χ ψ s * γ [] (baseDual π₀) χ⁻¹ ψ⁻¹ (1 - s) = 1 →
    (∀ τ ∈ τs, ∀ η ∈ τ,
      tateEulerFactor (η * χ) s ≠ 0 ∧ tateEulerFactor (conjInvDualChar σ hσ_cont η * χ) s ≠ 0) →
    (∀ τ ∈ τs, ∀ η ∈ τ, tateEulerFactor (η⁻¹ * χ⁻¹) (1 - s) ≠ 0 ∧
      tateEulerFactor ((conjInvDualChar σ hσ_cont η)⁻¹ * χ⁻¹) (1 - s) ≠ 0) →
    γ τs π₀ χ ψ s * γ (τs.map (List.map Inv.inv)) (baseDual π₀) χ⁻¹ ψ⁻¹ (1 - s) = 1
  conj_equivariance : ∀ (τs : List (List (PontryaginDual Eˣ))) (π₀ : BaseRep)
    (χ : PontryaginDual Eˣ) (ψ : AddChar E ℂ) (s : ℂ), IsSmoothAddChar ψ →
    γ [] (baseConj π₀) (conjDualChar σ hσ_cont χ)
        (ψ.compAddMonoidHom σ.toAddMonoidHom) s = γ [] π₀ χ ψ s →
    γ (τs.map (List.map (conjDualChar σ hσ_cont))) (baseConj π₀)
        (conjDualChar σ hσ_cont χ) (ψ.compAddMonoidHom σ.toAddMonoidHom) s = γ τs π₀ χ ψ s
  scale_addChar : ∀ (τs : List (List (PontryaginDual Eˣ))) (π₀ : BaseRep)
    (χ : PontryaginDual Eˣ) (ψ : AddChar E ℂ) (a : Eˣ) (s : ℂ), IsSmoothAddChar ψ →
    γ [] π₀ χ (scaleAddChar (a : E) ψ) s = (baseCentralChar π₀ a : ℂ) *
      (χ a : ℂ) ^ (baseRank π₀) * ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^
        ((baseRank π₀ : ℂ) * (s - 1 / 2)) * γ [] π₀ χ ψ s →
    γ τs π₀ χ (scaleAddChar (a : E) ψ) s =
      (inducedCentralChar σ hσ_cont τs (baseCentralChar π₀) a : ℂ) *
        (χ a : ℂ) ^ (inducedRank τs (baseRank π₀)) * ((normalizedAbsoluteValue E (a : E) : ℝ) : ℂ) ^
          ((inducedRank τs (baseRank π₀) : ℂ) * (s - 1 / 2)) * γ τs π₀ χ ψ s
  shift_unram : ∀ (τs : List (List (PontryaginDual Eˣ))) (π₀ : BaseRep)
    (χ : PontryaginDual Eˣ) (ψ : AddChar E ℂ) (t : ℝ) (s : ℂ), IsSmoothAddChar ψ →
    γ [] π₀ (χ * unramShiftChar E t) ψ s = γ [] π₀ χ ψ (s + Complex.I * (t : ℂ)) →
    γ τs π₀ (χ * unramShiftChar E t) ψ s = γ τs π₀ χ ψ (s + Complex.I * (t : ℂ))
/-- **Local parabolic-induction uniqueness (Uniqueness Theorem 1)**: any two gamma-factor families
satisfying the Lapid--Rallis Ten Commandments and agreeing on the base representations $U(W_0)$
agree identically on every parabolically induced representation from
$\mathrm{GL}_{r_1}(E) \times \cdots \times \mathrm{GL}_{r_k}(E) \times U(W_0)$. -/
theorem eq_on_parabolicInduction_of_tenCommandments {σ : E ≃+* E} {hσ_cont : Continuous σ}
    {BaseRep : Type v} {baseRank : BaseRep → ℕ} {baseCentralChar : BaseRep → PontryaginDual Eˣ}
    {baseDual baseConj : BaseRep → BaseRep} {baseEuler : BaseRep → PontryaginDual Eˣ → ℂ → ℂ}
    {γ₁ γ₂ : List (List (PontryaginDual Eˣ)) → BaseRep → PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ}
    (h₁ : IsLapidRallisGamma σ hσ_cont baseRank baseCentralChar baseDual baseConj baseEuler γ₁)
    (h₂ : IsLapidRallisGamma σ hσ_cont baseRank baseCentralChar baseDual baseConj baseEuler γ₂)
    (hbase : ∀ π₀ χ ψ s, γ₁ [] π₀ χ ψ s = γ₂ [] π₀ χ ψ s)
    (τs : List (List (PontryaginDual Eˣ))) (π₀ : BaseRep) (χ : PontryaginDual Eˣ)
    (ψ : AddChar E ℂ) (s : ℂ) : γ₁ τs π₀ χ ψ s = γ₂ τs π₀ χ ψ s := by
  induction τs with
  | nil => exact hbase π₀ χ ψ s
  | cons τ τs ih => rw [h₁.multiplicativity, h₂.multiplicativity, ih]
/-- Every gamma-factor family satisfying `IsLapidRallisGamma` coincides identically with
`parabolicInducedGamma`. -/
theorem isLapidRallisGamma_eq_parabolicInducedGamma {σ : E ≃+* E} {hσ_cont : Continuous σ}
    {BaseRep : Type v} {baseRank : BaseRep → ℕ} {baseCentralChar : BaseRep → PontryaginDual Eˣ}
    {baseDual baseConj : BaseRep → BaseRep} {baseEuler : BaseRep → PontryaginDual Eˣ → ℂ → ℂ}
    {γ : List (List (PontryaginDual Eˣ)) → BaseRep → PontryaginDual Eˣ → AddChar E ℂ → ℂ → ℂ}
    (h : IsLapidRallisGamma σ hσ_cont baseRank baseCentralChar baseDual baseConj baseEuler γ)
    (τs : List (List (PontryaginDual Eˣ))) (π₀ : BaseRep) (χ : PontryaginDual Eˣ)
    (ψ : AddChar E ℂ) (s : ℂ) :
    γ τs π₀ χ ψ s = parabolicInducedGamma σ hσ_cont ψ τs (γ [] π₀) χ s := by
  induction τs with
  | nil => simp
  | cons τ τs ih => rw [h.multiplicativity, parabolicInducedGamma_cons, ih]
/-- Concrete doubling gamma-factor family on parabolically induced representations of
$U(2r + 1)$ from Levi subgroups $\mathrm{GL}_{r_1}(E) \times \cdots \times \mathrm{GL}_{r_k}(E)
\times U(1)$. -/
noncomputable def u1BaseParabolicGamma (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (τs : List (List (PontryaginDual Eˣ)))
    (π₀ : PontryaginDual (unitaryOneGroup σ)) (χ : PontryaginDual Eˣ) (ψ : AddChar E ℂ) (s : ℂ) :
    ℂ := parabolicInducedGamma σ hσ_cont ψ τs
      (fun χ' ψ' s' ↦ u1GammaFactor σ hσ hσ_cont ψ' π₀ χ' s') χ s
theorem u1BaseParabolicGamma_def (σ : E ≃+* E) (hσ : Function.Involutive σ) (hσ_cont : Continuous σ)
    (τs : List (List (PontryaginDual Eˣ))) (π₀ : PontryaginDual (unitaryOneGroup σ))
    (χ : PontryaginDual Eˣ) (ψ : AddChar E ℂ) (s : ℂ) :
    u1BaseParabolicGamma σ hσ hσ_cont τs π₀ χ ψ s = parabolicInducedGamma σ hσ_cont ψ τs
      (fun χ' ψ' s' ↦ u1GammaFactor σ hσ hσ_cont ψ' π₀ χ' s') χ s := by rfl
/-- Concrete non-vacuous instantiation: `u1BaseParabolicGamma` satisfies all Lapid--Rallis
Ten Commandments on every non-archimedean local field $E$. -/
theorem isLapidRallisGamma_u1BaseParabolicGamma (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (hσ_cont : Continuous σ) (hσ_symm_cont : Continuous σ.symm)
    (hσ_abs : ∀ x : E, normalizedAbsoluteValue E (σ x) = normalizedAbsoluteValue E x) :
    IsLapidRallisGamma σ hσ_cont (fun _ ↦ 1) (u1BaseChange σ hσ hσ_cont) Inv.inv Inv.inv
      (fun π₀ χ s ↦ tateEulerFactor (u1BaseChange σ hσ hσ_cont π₀ * χ) s)
      (u1BaseParabolicGamma σ hσ hσ_cont) where
  perm_blocks hperm _ χ ψ s := parabolicInducedGamma_perm_blocks σ hσ_cont ψ hperm _ χ s
  perm_within hperm _ χ ψ s := parabolicInducedGamma_perm_within σ hσ_cont ψ hperm _ χ s
  unramified_eq _ _ χ ψ s hcond hτs hχ hbase :=
    parabolicInducedGamma_of_isUnramified_cond_zero hσ_cont hσ_abs hcond _ _ _ hτs hχ s
      (by simpa [u1BaseParabolicGamma_def] using hbase)
  multiplicativity τ τs _ χ ψ s := parabolicInducedGamma_cons σ hσ_cont ψ τ τs _ χ s
  functional_eq τs _ χ ψ s hψ hbase hL hL_inv :=
    parabolicInducedGamma_mul_inv σ hσ_cont hψ τs _ _ χ s
      (by simpa [u1BaseParabolicGamma_def] using hbase) hL hL_inv
  conj_equivariance τs _ χ ψ s hψ hbase :=
    parabolicInducedGamma_conjDualChar hσ_cont hσ_symm_cont hσ_abs hψ τs _ _ χ s
      (by simpa [u1BaseParabolicGamma_def] using hbase)
  scale_addChar τs π₀ χ ψ a s hψ hbase :=
    parabolicInducedGamma_scaleAddChar σ hσ_cont hψ τs _ 1 (u1BaseChange σ hσ hσ_cont π₀) χ a s
      (by simpa [u1BaseParabolicGamma_def] using hbase)
  shift_unram τs _ χ ψ t s hψ hbase :=
    parabolicInducedGamma_mul_unramShiftChar σ hσ_cont hψ τs _ χ t s
      (by simpa [u1BaseParabolicGamma_def] using hbase)

end GammaSystemAndUniqueness

/-- Concrete non-vacuous $5$-adic witness for `u1BaseParabolicGamma` over $\mathbb{Q}_5$:
at the ramified quadratic character `padicQuadRamChar 5` and standard additive character
`padicStdAddChar 5`, the family satisfies `IsLapidRallisGamma` and evaluates to
$\gamma(1/2, 1 \times \chi_5, \psi_5) = 1$. -/
theorem u1BaseParabolicGamma_padic_five_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (hσ : Function.Involutive (RingEquiv.refl ℚ_[5]))
      (hσ_cont : Continuous (RingEquiv.refl ℚ_[5])),
      IsLapidRallisGamma (RingEquiv.refl ℚ_[5]) hσ_cont (fun _ ↦ 1)
        (u1BaseChange (RingEquiv.refl ℚ_[5]) hσ hσ_cont) Inv.inv Inv.inv
        (fun π₀ χ s ↦ tateEulerFactor (u1BaseChange (RingEquiv.refl ℚ_[5]) hσ hσ_cont π₀ * χ) s)
        (u1BaseParabolicGamma (RingEquiv.refl ℚ_[5]) hσ hσ_cont) ∧
      u1BaseParabolicGamma (RingEquiv.refl ℚ_[5]) hσ hσ_cont [] 1
        (padicQuadRamChar 5 (by decide)) (padicStdAddChar 5) (1 / 2) = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hσ : Function.Involutive (RingEquiv.refl ℚ_[5]) := fun _ ↦ rfl
  have hσ_cont : Continuous (RingEquiv.refl ℚ_[5]) := continuous_id
  refine ⟨hσ, hσ_cont,
    isLapidRallisGamma_u1BaseParabolicGamma (RingEquiv.refl ℚ_[5]) hσ hσ_cont hσ_cont
      (fun _ ↦ rfl), ?_⟩
  rw [u1BaseParabolicGamma_def, parabolicInducedGamma_nil, u1GammaFactor_def, u1BaseChange_one,
    one_mul, tateGammaFactor_def]
  have hnot : ¬ IsUnramifiedChar (padicQuadRamChar 5 (by decide)) := by
    intro h; have h0 := (charConductor_eq_zero_iff _).mpr h
    rw [charConductor_padicQuadRamChar 5 (by decide)] at h0; omega
  rw [padicQuadRamChar_inv 5 (by decide), tateEulerFactor_of_not_isUnramified hnot,
    tateEulerFactor_of_not_isUnramified hnot, mul_one, div_one]
  exact tateEpsilonFactor_padic_five_half

/-- Concrete non-vacuity witness with a genuinely nontrivial involution ($\sigma \ne \mathrm{id}$):
for complex conjugation $\sigma = \overline{(\cdot)}$ on $\mathbb{C}$ (reusing
`ConjugateSelfDualBaseChange.complexConjRingEquiv`), $\sigma(i) = -i \ne i$, and the Hilbert 90 map
sends $i \mapsto i / (-i) = -1 \ne 1$ in $U(1) = S^1$. -/
theorem hilbert90Map_complex_conj_nontrivial_witness :
    let σ : ℂ ≃+* ℂ := ConjugateSelfDualBaseChange.complexConjRingEquiv
    ∃ (hσ : Function.Involutive σ) (uI : ℂˣ),
      (uI : ℂ) = Complex.I ∧
      σ (uI : ℂ) ≠ (uI : ℂ) ∧
      ((hilbert90Map σ hσ uI : ℂˣ) : ℂ) = -1 ∧
      hilbert90Map σ hσ uI ≠ 1 := by
  let σ : ℂ ≃+* ℂ := ConjugateSelfDualBaseChange.complexConjRingEquiv
  have hσ : Function.Involutive σ := fun z ↦ by
    simp only [σ, ConjugateSelfDualBaseChange.complexConjRingEquiv_apply]
    exact star_involutive z
  have hneg :
      ((hilbert90Map σ hσ (Units.mk0 Complex.I Complex.I_ne_zero) : ℂˣ) : ℂ) = -1 := by
    rw [hilbert90Map_apply]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, Units.val_mk0]
    change Complex.I * (σ Complex.I)⁻¹ = -1
    rw [ConjugateSelfDualBaseChange.complexConjRingEquiv_apply, Complex.conj_I, inv_neg,
      Complex.inv_I, neg_neg, Complex.I_mul_I]
  refine ⟨hσ, Units.mk0 Complex.I Complex.I_ne_zero, rfl, ?_, hneg, ?_⟩
  · simp only [Units.val_mk0, ConjugateSelfDualBaseChange.complexConjRingEquiv_apply,
      Complex.conj_I]
    intro h
    have h1 := congrArg Complex.im h
    norm_num at h1
  · intro h1
    have hval : ((hilbert90Map σ hσ (Units.mk0 Complex.I Complex.I_ne_zero) : ℂˣ) : ℂ) = 1 :=
      congrArg (fun u : unitaryOneGroup σ ↦ ((u : ℂˣ) : ℂ)) h1
    rw [hneg] at hval
    norm_num at hval

end UnitaryDoubling

module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Binomial
public import TauCeti.Algebra.Module.Submodule.Ker
public import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Endomorphism Cohomology, Topological `N = 2` Superconformal Algebras, and Loop Witt–de Rham

This module develops the endomorphism-cohomology and mode-algebraic foundations of the chiral de
Rham complex following Malikov, Schechtman, and Vaintrob:

1. **Endomorphism cohomology (`LinearMap.endCohomology`)**: concrete cohomology modules
   `ker f ⧸ (range f ⊓ ker f)` of `R`-linear endomorphisms (in particular square-zero
   differentials), functorial chain maps, and explicit `R`-linear cohomology equivalences induced
   by chain deformation retracts.
2. **Topological `N = 2` superconformal mode algebras
   (`Superalgebra.TopologicalSuperconformalAlgebra`)**: integer-indexed endomorphism families
   `(L, J, Q, G)` with topological rank parameter `rankParam : R`, division-free derivations of all
   remaining brackets over any commutative ring `R` — including `{Q₀, Gₙ} = Lₙ`, `[Q₀, Lₙ] = 0`,
   `[G₀, L₀] = 0`, `[Jₖ, Lₙ]`, conformal weight `1` of `Qₙ`, and the centerless Virasoro relation
   `[Lₘ, Lₙ] = (m - n) • L_{m+n}` — and functorial `LinearEquiv` transport (`congr`).
3. **Loop-space Witt–de Rham realization**: `laurentDeriv`, `laurentShift`, and `loopWittDeRham`
   on `(ℤ →₀ R) × (ℤ →₀ R)`, together with non-vanishing witnesses for every mode family over any
   nontrivial commutative ring `R`.

## Main declarations

- `LinearMap.endCohomology`, `LinearMap.endCohomologyMap`,
  `LinearMap.endCohomologyEquivOfRetract`, `LinearMap.endCohomologyEquivOfEqZero`,
  `LinearMap.endCohomologyZeroEquiv`: cohomology of linear endomorphisms and deformation-retract
  linear equivalences.
- `Superalgebra.TopologicalSuperconformalAlgebra`: topologically twisted `N = 2` superconformal
  mode algebra of topological rank `rankParam : R`.
- `Superalgebra.TopologicalSuperconformalAlgebra.anticomm_Q_zero_G`,
  `Superalgebra.TopologicalSuperconformalAlgebra.comm_Q_zero_L`,
  `Superalgebra.TopologicalSuperconformalAlgebra.comm_G_zero_L_zero`,
  `Superalgebra.TopologicalSuperconformalAlgebra.comm_J_L`,
  `Superalgebra.TopologicalSuperconformalAlgebra.comm_L_J`,
  `Superalgebra.TopologicalSuperconformalAlgebra.comm_L_Q`,
  `Superalgebra.TopologicalSuperconformalAlgebra.comm_Q_L`,
  `Superalgebra.TopologicalSuperconformalAlgebra.comm_L_L`,
  `Superalgebra.TopologicalSuperconformalAlgebra.congr`:
  derived brackets, centerless Virasoro theorem, and functorial transfer along `V ≃ₗ[R] W`.
- `Superalgebra.laurentDeriv`, `Superalgebra.laurentShift`, `Superalgebra.loopWittDeRham`:
  loop-space Witt–de Rham realization on `(ℤ →₀ R) × (ℤ →₀ R)` and non-vanishing theorems.
-/

@[expose] public section

/-! ### Cohomology of linear endomorphisms -/

namespace LinearMap

section EndCohomology
variable {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- The cohomology module `ker f ⧸ (range f ⊓ ker f)` of an `R`-linear endomorphism
`f : M →ₗ[R] M`, realized as the quotient of `LinearMap.ker f` by
`(LinearMap.range f).comap (LinearMap.ker f).subtype`. -/
abbrev endCohomology (f : M →ₗ[R] M) : Type _ :=
  LinearMap.ker f ⧸ (LinearMap.range f).comap (LinearMap.ker f).subtype

/-- Functorial `R`-linear map on `endCohomology` induced by `φ : M →ₗ[R] N` (`φ ∘ₗ f = g ∘ₗ φ`). -/
def endCohomologyMap {f : M →ₗ[R] M} {g : N →ₗ[R] N} (φ : M →ₗ[R] N)
    (hφ : φ ∘ₗ f = g ∘ₗ φ) : f.endCohomology →ₗ[R] g.endCohomology :=
  Submodule.mapQ ((LinearMap.range f).comap (LinearMap.ker f).subtype)
    ((LinearMap.range g).comap (LinearMap.ker g).subtype)
    (LinearMap.codRestrict (LinearMap.ker g) (φ.comp (LinearMap.ker f).subtype)
      fun z ↦ map_mem_ker_of_comp_eq φ hφ z.2)
    (by
      rintro z ⟨x, hx⟩
      exact ⟨φ x, (LinearMap.congr_fun hφ x).symm.trans (by rw [LinearMap.comp_apply, hx]; rfl)⟩)

/-- Definitional unfolding of `LinearMap.endCohomologyMap`. -/
theorem endCohomologyMap_def {f : M →ₗ[R] M} {g : N →ₗ[R] N} (φ : M →ₗ[R] N)
    (hφ : φ ∘ₗ f = g ∘ₗ φ) :
    endCohomologyMap φ hφ =
      Submodule.mapQ ((LinearMap.range f).comap (LinearMap.ker f).subtype)
        ((LinearMap.range g).comap (LinearMap.ker g).subtype)
        (LinearMap.codRestrict (LinearMap.ker g) (φ.comp (LinearMap.ker f).subtype)
          fun z ↦ map_mem_ker_of_comp_eq φ hφ z.2)
        (by
          rintro z ⟨x, hx⟩
          exact ⟨φ x, (LinearMap.congr_fun hφ x).symm.trans
            (by rw [LinearMap.comp_apply, hx]; rfl)⟩) := rfl

/-- Action of `LinearMap.endCohomologyMap` on a cocycle cohomology class. -/
@[simp, grind =] theorem endCohomologyMap_mk {f : M →ₗ[R] M} {g : N →ₗ[R] N} (φ : M →ₗ[R] N)
    (hφ : φ ∘ₗ f = g ∘ₗ φ) (z : LinearMap.ker f) :
    endCohomologyMap φ hφ (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨φ z, map_mem_ker_of_comp_eq φ hφ z.2⟩ := rfl

/-- The identity linear map induces the identity on `LinearMap.endCohomology`. -/
@[simp, grind =] theorem endCohomologyMap_id (f : M →ₗ[R] M) :
    endCohomologyMap (LinearMap.id : M →ₗ[R] M)
      (by simp : LinearMap.id ∘ₗ f = f ∘ₗ LinearMap.id) = LinearMap.id := by
  ext ⟨z, hz⟩; rfl

/-- Functoriality of `endCohomologyMap` under composition of intertwining maps. -/
theorem endCohomologyMap_comp {f : M →ₗ[R] M} {g : N →ₗ[R] N} {k : P →ₗ[R] P}
    (ψ : N →ₗ[R] P) (φ : M →ₗ[R] N) (hφ : φ ∘ₗ f = g ∘ₗ φ) (hψ : ψ ∘ₗ g = k ∘ₗ ψ) :
    endCohomologyMap (ψ ∘ₗ φ) (by rw [comp_assoc, hφ, ← comp_assoc, hψ, comp_assoc]) =
      endCohomologyMap ψ hψ ∘ₗ endCohomologyMap φ hφ := by
  ext ⟨z, hz⟩; rfl

/-- Explicit `R`-linear isomorphism `f.endCohomology ≃ₗ[R] g.endCohomology` induced by a chain
deformation retract `(φ, ψ, h)` satisfying `ψ ∘ₗ φ = id` and `g ∘ₗ h + h ∘ₗ g = id - φ ∘ₗ ψ`. -/
def endCohomologyEquivOfRetract {f : M →ₗ[R] M} {g : N →ₗ[R] N}
    (φ : M →ₗ[R] N) (ψ : N →ₗ[R] M) (h : N →ₗ[R] N)
    (hφ : φ ∘ₗ f = g ∘ₗ φ) (hψ : ψ ∘ₗ g = f ∘ₗ ψ)
    (hψφ : ψ ∘ₗ φ = LinearMap.id) (hh : g ∘ₗ h + h ∘ₗ g = LinearMap.id - φ ∘ₗ ψ) :
    f.endCohomology ≃ₗ[R] g.endCohomology :=
  LinearEquiv.ofLinearMap (endCohomologyMap φ hφ) (endCohomologyMap ψ hψ)
    (LinearMap.ext fun c ↦ by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      simp only [LinearMap.comp_apply, endCohomologyMap_mk, LinearMap.id_apply]
      rw [Submodule.Quotient.eq]
      refine ⟨-h (w : N), ?_⟩
      have hw := LinearMap.congr_fun hh (w : N)
      have hgw : g (w : N) = 0 := w.2
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.id_apply, hgw, map_zero, add_zero] at hw
      rw [map_neg, hw, neg_sub]; rfl)
    (LinearMap.ext fun c ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      simp only [LinearMap.comp_apply, endCohomologyMap_mk, LinearMap.id_apply]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hψφ (z : M))))

/-- A cocycle `z : LinearMap.ker f` represents `0` in `f.endCohomology` if and only if
`(z : M) ∈ LinearMap.range f`. -/
theorem endCohomology_mk_eq_zero_iff {f : M →ₗ[R] M} (z : LinearMap.ker f) :
    (Submodule.Quotient.mk z : f.endCohomology) = 0 ↔ (z : M) ∈ LinearMap.range f :=
  Submodule.Quotient.mk_eq_zero _

/-- Two cocycles `x, y : LinearMap.ker f` represent the same class in `f.endCohomology` if and
only if `(x : M) - (y : M) ∈ LinearMap.range f`. -/
theorem endCohomology_mk_eq_mk_iff {f : M →ₗ[R] M} (x y : LinearMap.ker f) :
    (Submodule.Quotient.mk x : f.endCohomology) = Submodule.Quotient.mk y ↔
      (x : M) - (y : M) ∈ LinearMap.range f :=
  Submodule.Quotient.eq _

/-- The underlying forward linear map of `LinearMap.endCohomologyEquivOfRetract` is
`LinearMap.endCohomologyMap φ hφ`. -/
theorem toLinearMap_endCohomologyEquivOfRetract {f : M →ₗ[R] M} {g : N →ₗ[R] N}
    (φ : M →ₗ[R] N) (ψ : N →ₗ[R] M) (h : N →ₗ[R] N)
    (hφ : φ ∘ₗ f = g ∘ₗ φ) (hψ : ψ ∘ₗ g = f ∘ₗ ψ)
    (hψφ : ψ ∘ₗ φ = LinearMap.id) (hh : g ∘ₗ h + h ∘ₗ g = LinearMap.id - φ ∘ₗ ψ) :
    (endCohomologyEquivOfRetract φ ψ h hφ hψ hψφ hh).toLinearMap = endCohomologyMap φ hφ := rfl

/-- The underlying inverse linear map of `LinearMap.endCohomologyEquivOfRetract` is
`LinearMap.endCohomologyMap ψ hψ`. -/
theorem toLinearMap_endCohomologyEquivOfRetract_symm {f : M →ₗ[R] M} {g : N →ₗ[R] N}
    (φ : M →ₗ[R] N) (ψ : N →ₗ[R] M) (h : N →ₗ[R] N)
    (hφ : φ ∘ₗ f = g ∘ₗ φ) (hψ : ψ ∘ₗ g = f ∘ₗ ψ)
    (hψφ : ψ ∘ₗ φ = LinearMap.id) (hh : g ∘ₗ h + h ∘ₗ g = LinearMap.id - φ ∘ₗ ψ) :
    (endCohomologyEquivOfRetract φ ψ h hφ hψ hψφ hh).symm.toLinearMap =
      endCohomologyMap ψ hψ := rfl

/-- Forward action of `LinearMap.endCohomologyEquivOfRetract` on a cocycle cohomology class. -/
@[simp, grind =] theorem endCohomologyEquivOfRetract_mk {f : M →ₗ[R] M} {g : N →ₗ[R] N}
    (φ : M →ₗ[R] N) (ψ : N →ₗ[R] M) (h : N →ₗ[R] N)
    (hφ : φ ∘ₗ f = g ∘ₗ φ) (hψ : ψ ∘ₗ g = f ∘ₗ ψ)
    (hψφ : ψ ∘ₗ φ = LinearMap.id) (hh : g ∘ₗ h + h ∘ₗ g = LinearMap.id - φ ∘ₗ ψ)
    (z : LinearMap.ker f) :
    endCohomologyEquivOfRetract φ ψ h hφ hψ hψφ hh (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨φ z, map_mem_ker_of_comp_eq φ hφ z.2⟩ := rfl

/-- Inverse action of `LinearMap.endCohomologyEquivOfRetract` on a cocycle cohomology class. -/
@[simp, grind =] theorem endCohomologyEquivOfRetract_symm_mk {f : M →ₗ[R] M} {g : N →ₗ[R] N}
    (φ : M →ₗ[R] N) (ψ : N →ₗ[R] M) (h : N →ₗ[R] N)
    (hφ : φ ∘ₗ f = g ∘ₗ φ) (hψ : ψ ∘ₗ g = f ∘ₗ ψ)
    (hψφ : ψ ∘ₗ φ = LinearMap.id) (hh : g ∘ₗ h + h ∘ₗ g = LinearMap.id - φ ∘ₗ ψ)
    (w : LinearMap.ker g) :
    (endCohomologyEquivOfRetract φ ψ h hφ hψ hψφ hh).symm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨ψ w, map_mem_ker_of_comp_eq ψ hψ w.2⟩ := rfl

/-- Canonical `R`-linear isomorphism `f.endCohomology ≃ₗ[R] M` whenever `f = 0`. -/
def endCohomologyEquivOfEqZero {f : M →ₗ[R] M} (hf : f = 0) : f.endCohomology ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ ((LinearMap.range f).comap (LinearMap.ker f).subtype)
      (LinearMap.ker f).subtype fun _ ⟨w, hw⟩ ↦
        LinearMap.mem_ker.mpr (hw.symm.trans (LinearMap.congr_fun hf w)))
    ((Submodule.mkQ ((LinearMap.range f).comap (LinearMap.ker f).subtype)).comp
      (LinearMap.id.codRestrict (LinearMap.ker f) fun m ↦ LinearMap.congr_fun hf m))
    (LinearMap.ext fun _ ↦ rfl)
    (LinearMap.ext fun c ↦ by obtain ⟨⟨_, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c; rfl)

/-- Definitional unfolding of `LinearMap.endCohomologyEquivOfEqZero`. -/
theorem endCohomologyEquivOfEqZero_def {f : M →ₗ[R] M} (hf : f = 0) :
    endCohomologyEquivOfEqZero hf =
      LinearEquiv.ofLinearMap
        (Submodule.liftQ ((LinearMap.range f).comap (LinearMap.ker f).subtype)
          (LinearMap.ker f).subtype fun _ ⟨w, hw⟩ ↦
            LinearMap.mem_ker.mpr (hw.symm.trans (LinearMap.congr_fun hf w)))
        ((Submodule.mkQ ((LinearMap.range f).comap (LinearMap.ker f).subtype)).comp
          (LinearMap.id.codRestrict (LinearMap.ker f) fun m ↦ LinearMap.congr_fun hf m))
        (LinearMap.ext fun _ ↦ rfl)
        (LinearMap.ext fun c ↦ by
          obtain ⟨⟨_, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c; rfl) := rfl

/-- Forward action of `LinearMap.endCohomologyEquivOfEqZero` on a cocycle class. -/
@[simp, grind =] theorem endCohomologyEquivOfEqZero_mk {f : M →ₗ[R] M} (hf : f = 0)
    (z : LinearMap.ker f) :
    endCohomologyEquivOfEqZero hf (Submodule.Quotient.mk z) = (z : M) := rfl

/-- Inverse action of `LinearMap.endCohomologyEquivOfEqZero` on an element `m : M`. -/
@[simp, grind =] theorem endCohomologyEquivOfEqZero_symm_apply {f : M →ₗ[R] M} (hf : f = 0)
    (m : M) :
    (endCohomologyEquivOfEqZero hf).symm m =
      Submodule.Quotient.mk ⟨m, LinearMap.congr_fun hf m⟩ := rfl

variable (R M) in
/-- Canonical `R`-linear isomorphism `endCohomology (0 : M →ₗ[R] M) ≃ₗ[R] M`. -/
def endCohomologyZeroEquiv : endCohomology (0 : M →ₗ[R] M) ≃ₗ[R] M :=
  endCohomologyEquivOfEqZero (rfl : (0 : M →ₗ[R] M) = 0)

/-- Definitional unfolding of `LinearMap.endCohomologyZeroEquiv`. -/
theorem endCohomologyZeroEquiv_def :
    endCohomologyZeroEquiv R M = endCohomologyEquivOfEqZero (rfl : (0 : M →ₗ[R] M) = 0) := rfl

/-- Forward action of `LinearMap.endCohomologyZeroEquiv` on a cocycle class. -/
@[simp, grind =] theorem endCohomologyZeroEquiv_mk (z : LinearMap.ker (0 : M →ₗ[R] M)) :
    endCohomologyZeroEquiv R M (Submodule.Quotient.mk z) = (z : M) := rfl

/-- Inverse action of `LinearMap.endCohomologyZeroEquiv` on an element `m : M`. -/
@[simp, grind =] theorem endCohomologyZeroEquiv_symm_apply (m : M) :
    (endCohomologyZeroEquiv R M).symm m = Submodule.Quotient.mk ⟨m, rfl⟩ := rfl

/-- Whenever `ker f ≤ range f`, the cohomology module `f.endCohomology` is a subsingleton. -/
theorem subsingleton_endCohomology_of_ker_le_range {f : M →ₗ[R] M}
    (h : LinearMap.ker f ≤ LinearMap.range f) : Subsingleton f.endCohomology :=
  ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have hx : (Submodule.Quotient.mk x : f.endCohomology) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (h x.2)
    have hy : (Submodule.Quotient.mk y : f.endCohomology) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (h y.2)
    rw [hx, hy]⟩

end EndCohomology

end LinearMap

/-! ### Topologically twisted `N = 2` superconformal mode algebras -/

namespace Superalgebra

/-- A topologically twisted `N = 2` superconformal mode algebra on an `R`-module `V` with
topological rank (`U(1)` anomaly) parameter `rankParam : R`, following Malikov, Schechtman, and
Vaintrob. The even modes `L_m` and `J_m` are conformal Virasoro and `U(1)` fermion-charge operators,
while the odd modes `Q_m` and `G_m` are the BRST (chiral de Rham) differential modes and their
conformal homotopy superpartners. -/
@[ext]
structure TopologicalSuperconformalAlgebra (R V : Type*) [CommRing R] [AddCommGroup V]
    [Module R V] where
  /-- Conformal Virasoro modes `L_m`. -/
  L : ℤ → Module.End R V
  /-- `U(1)` fermion-charge modes `J_m`. -/
  J : ℤ → Module.End R V
  /-- BRST / chiral de Rham differential modes `Q_m`. -/
  Q : ℤ → Module.End R V
  /-- Homotopy / superpartner modes `G_m`. -/
  G : ℤ → Module.End R V
  /-- Topological rank (`U(1)`-anomaly) parameter `d ∈ R`. -/
  rankParam : R
  /-- Square-zero law `Q_m² = 0` for each BRST mode `Q_m`. -/
  Q_sq : ∀ m : ℤ, Q m * Q m = 0
  /-- Pairwise odd anticommutativity `{Q_m, Q_n} = 0` of BRST modes. -/
  Q_anticomm : ∀ m n : ℤ, Q m * Q n + Q n * Q m = 0
  /-- Square-zero law `G_m² = 0` for each homotopy mode `G_m`. -/
  G_sq : ∀ m : ℤ, G m * G m = 0
  /-- Pairwise odd anticommutativity `{G_m, G_n} = 0` of homotopy modes. -/
  G_anticomm : ∀ m n : ℤ, G m * G n + G n * G m = 0
  /-- Anomalous Heisenberg commutation relation `[J_m, J_n] = m d δ_{m+n,0}` for `U(1)` modes. -/
  comm_J_J : ∀ m n : ℤ, J m * J n - J n * J m = if m + n = 0 then m • (rankParam • 1) else 0
  /-- Charge `+1` commutation relation `[J_m, Q_n] = Q_{m+n}`. -/
  comm_J_Q : ∀ m n : ℤ, J m * Q n - Q n * J m = Q (m + n)
  /-- Charge `-1` commutation relation `[J_m, G_n] = -G_{m+n}`. -/
  comm_J_G : ∀ m n : ℤ, J m * G n - G n * J m = -G (m + n)
  /-- Conformal weight `2` commutation relation `[L_m, G_n] = (m - n) • G_{m+n}`. -/
  comm_L_G : ∀ m n : ℤ, L m * G n - G n * L m = (m - n) • G (m + n)
  /-- Fundamental topological anticommutator
  `{Q_m, G_n} = L_{m+n} + m • J_{m+n} + choose(m, 2) • (d • 1) δ_{m+n,0}`. -/
  anticomm_Q_G :
    ∀ m n : ℤ, Q m * G n + G n * Q m =
      L (m + n) + m • J (m + n) + if m + n = 0 then Ring.choose m 2 • (rankParam • 1) else 0

namespace TopologicalSuperconformalAlgebra

section DerivedBrackets
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable (A : TopologicalSuperconformalAlgebra R V)

private lemma ring_comm_mul_right {E : Type*} [Ring E] (x y z : E) :
    x * (y * z) - (y * z) * x = (x * y - y * x) * z + y * (x * z - z * x) := by
  simp only [sub_mul, mul_sub, mul_assoc]; abel

private lemma ring_comm_anticomm_left {E : Type*} [Ring E] (a b c : E) :
    (a * b + b * a) * c - c * (a * b + b * a) =
      a * (c * b + b * c) - (c * b + b * c) * a - (a * c + c * a) * b + b * (a * c + c * a) := by
  simp only [add_mul, mul_add, mul_assoc]; abel

private lemma comm_central_ite (X : Module.End R V) (c k : ℤ) (d : R) :
    X * (if c = 0 then k • (d • (1 : Module.End R V)) else 0) -
      (if c = 0 then k • (d • (1 : Module.End R V)) else 0) * X = 0 := by
  split_ifs
  · rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]
  · simp

/-- Every Virasoro mode `L_n` is `Q_0`-exact: `Q_0 * G_n + G_n * Q_0 = L_n`. -/
@[simp, grind =] theorem anticomm_Q_zero_G (n : ℤ) : A.Q 0 * A.G n + A.G n * A.Q 0 = A.L n := by
  have hc : Ring.choose (0 : ℤ) 2 = 0 := Ring.choose_zero_succ ℤ 1
  simpa [hc] using A.anticomm_Q_G 0 n

/-- At mode zero, `Q_0 * G_0 + G_0 * Q_0 = L_0`. -/
theorem anticomm_Q_zero_G_zero : A.Q 0 * A.G 0 + A.G 0 * A.Q 0 = A.L 0 := A.anticomm_Q_zero_G 0

/-- The chiral de Rham differential `Q_0` commutes with every Virasoro mode `L_n`. -/
theorem comm_Q_zero_L (n : ℤ) : A.Q 0 * A.L n - A.L n * A.Q 0 = 0 := by
  simp only [← A.anticomm_Q_zero_G n, mul_add, add_mul, ← mul_assoc]
  rw [A.Q_sq 0, zero_mul, mul_assoc (A.G n) (A.Q 0) (A.Q 0), A.Q_sq 0, mul_zero]; abel

/-- Multiplicative form `Q_0 * L_n = L_n * Q_0` of `[Q_0, L_n] = 0`. -/
theorem mul_Q_zero_L (n : ℤ) : A.Q 0 * A.L n = A.L n * A.Q 0 := sub_eq_zero.mp (A.comm_Q_zero_L n)

/-- The zero-mode homotopy `G_0` commutes with the conformal-weight operator `L_0`. -/
theorem comm_G_zero_L_zero : A.G 0 * A.L 0 - A.L 0 * A.G 0 = 0 := by
  simp only [← A.anticomm_Q_zero_G_zero, mul_add, add_mul, ← mul_assoc]
  rw [A.G_sq 0, zero_mul, mul_assoc (A.Q 0) (A.G 0) (A.G 0), A.G_sq 0, mul_zero]; abel

/-- Multiplicative form `G_0 * L_0 = L_0 * G_0` of `[G_0, L_0] = 0`. -/
theorem mul_G_zero_L_zero : A.G 0 * A.L 0 = A.L 0 * A.G 0 := sub_eq_zero.mp A.comm_G_zero_L_zero

/-- Anomalous commutator `[J_k, L_n] = k • J_{k+n} + choose(k, 2) • (d • 1) δ_{k+n,0}` confirming
the topological `U(1)` background-charge anomaly after twisting. -/
theorem comm_J_L (k n : ℤ) :
    A.J k * A.L n - A.L n * A.J k =
      k • A.J (k + n) + if k + n = 0 then Ring.choose k 2 • (A.rankParam • 1) else 0 := by
  have hJQ : A.J k * A.Q 0 - A.Q 0 * A.J k = A.Q k := by simpa using A.comm_J_Q k 0
  rw [← A.anticomm_Q_zero_G n, mul_add, add_mul, add_sub_add_comm,
    ring_comm_mul_right (A.J k) (A.Q 0) (A.G n), ring_comm_mul_right (A.J k) (A.G n) (A.Q 0),
    hJQ, A.comm_J_G k n, mul_neg, neg_mul]
  have hcomb :
      (A.Q k * A.G n + -(A.Q 0 * A.G (k + n))) + (-(A.G (k + n) * A.Q 0) + A.G n * A.Q k) =
        (A.Q k * A.G n + A.G n * A.Q k) - (A.Q 0 * A.G (k + n) + A.G (k + n) * A.Q 0) := by abel
  rw [hcomb, A.anticomm_Q_G k n, A.anticomm_Q_zero_G (k + n)]; abel

/-- Opposite Virasoro–Heisenberg commutator
`[L_m, J_n] = (-n) • J_{m+n} - choose(n, 2) • (d • 1) δ_{m+n,0}`. -/
theorem comm_L_J (m n : ℤ) :
    A.L m * A.J n - A.J n * A.L m =
      (-n) • A.J (m + n) - if m + n = 0 then Ring.choose n 2 • (A.rankParam • 1) else 0 := by
  have h := congrArg Neg.neg (A.comm_J_L n m)
  rw [neg_sub, add_comm n m, neg_add, ← neg_zsmul] at h
  simpa [sub_eq_add_neg] using h

/-- Conformal weight `1` primary bracket `[L_m, Q_n] = (-n) • Q_{m+n}` for the BRST current `Q`. -/
theorem comm_L_Q (m n : ℤ) :
    A.L m * A.Q n - A.Q n * A.L m = (-n) • A.Q (m + n) := by
  rw [← A.anticomm_Q_zero_G m, ring_comm_anticomm_left (A.Q 0) (A.G m) (A.Q n),
    A.Q_anticomm 0 n, zero_mul, mul_zero, sub_zero, add_zero, A.anticomm_Q_G n m]
  simp only [mul_add, add_mul, add_sub_add_comm]
  have hJ : A.Q 0 * (n • A.J (n + m)) - n • A.J (n + m) * A.Q 0 = (-n) • A.Q (m + n) := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have h0 := congrArg Neg.neg (A.comm_J_Q (n + m) 0)
    rw [neg_sub, add_zero] at h0
    rw [h0, smul_neg, neg_smul, add_comm n m]
  rw [A.comm_Q_zero_L (n + m), hJ, comm_central_ite (A.Q 0) (n + m) (Ring.choose n 2) A.rankParam,
    zero_add, add_zero]

/-- Skew-symmetric companion `[Q_m, L_n] = m • Q_{m+n}` of `comm_L_Q`. -/
theorem comm_Q_L (m n : ℤ) : A.Q m * A.L n - A.L n * A.Q m = m • A.Q (m + n) := by
  simpa [neg_sub, neg_smul, add_comm n m] using congrArg Neg.neg (A.comm_L_Q n m)

/-- **Centerless Virasoro Theorem**: in any topologically twisted `N = 2` superconformal mode
algebra over an arbitrary commutative ring `R`, the Virasoro modes satisfy the Witt relation
`[L_m, L_n] = (m - n) • L_{m+n}` with central charge `c = 0`, even when `rankParam ≠ 0`. -/
theorem comm_L_L (m n : ℤ) : A.L m * A.L n - A.L n * A.L m = (m - n) • A.L (m + n) := by
  have hLQ : A.L m * A.Q 0 - A.Q 0 * A.L m = 0 := by
    simpa [neg_sub] using congrArg Neg.neg (A.comm_Q_zero_L m)
  rw [← A.anticomm_Q_zero_G n, mul_add, add_mul, add_sub_add_comm,
    ring_comm_mul_right (A.L m) (A.Q 0) (A.G n), ring_comm_mul_right (A.L m) (A.G n) (A.Q 0),
    hLQ, A.comm_L_G m n, zero_mul, mul_zero, zero_add, add_zero, mul_smul_comm, smul_mul_assoc,
    ← smul_add, A.anticomm_Q_zero_G (m + n)]

end DerivedBrackets

section Congr
variable {R U V W : Type*} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private lemma conj_mul (e : V ≃ₗ[R] W) (f g : Module.End R V) :
    e.conj f * e.conj g = e.conj (f * g) := by ext w; simp [LinearEquiv.conj_apply]

private lemma conj_one (e : V ≃ₗ[R] W) :
    e.conj (1 : Module.End R V) = (1 : Module.End R W) := by ext w; simp [LinearEquiv.conj_apply]

private lemma conj_ite_rankParam (e : V ≃ₗ[R] W) (c k : ℤ) (d : R) :
    e.conj (if c = 0 then k • (d • (1 : Module.End R V)) else 0) =
      if c = 0 then k • (d • (1 : Module.End R W)) else 0 := by
  split_ifs
  · rw [map_zsmul, map_smul, conj_one]
  · exact map_zero _

/-- Functorial transport of a `TopologicalSuperconformalAlgebra` across `e : V ≃ₗ[R] W`. -/
def congr (e : V ≃ₗ[R] W) (A : TopologicalSuperconformalAlgebra R V) :
    TopologicalSuperconformalAlgebra R W where
  L m := e.conj (A.L m)
  J m := e.conj (A.J m)
  Q m := e.conj (A.Q m)
  G m := e.conj (A.G m)
  rankParam := A.rankParam
  Q_sq m := by rw [conj_mul, A.Q_sq m, map_zero]
  Q_anticomm m n := by rw [conj_mul, conj_mul, ← map_add, A.Q_anticomm m n, map_zero]
  G_sq m := by rw [conj_mul, A.G_sq m, map_zero]
  G_anticomm m n := by rw [conj_mul, conj_mul, ← map_add, A.G_anticomm m n, map_zero]
  comm_J_J m n := by rw [conj_mul, conj_mul, ← map_sub, A.comm_J_J m n, conj_ite_rankParam]
  comm_J_Q m n := by rw [conj_mul, conj_mul, ← map_sub, A.comm_J_Q m n]
  comm_J_G m n := by rw [conj_mul, conj_mul, ← map_sub, A.comm_J_G m n, map_neg]
  comm_L_G m n := by rw [conj_mul, conj_mul, ← map_sub, A.comm_L_G m n, map_zsmul]
  anticomm_Q_G m n := by
    rw [conj_mul, conj_mul, ← map_add, A.anticomm_Q_G m n, map_add, map_add, map_zsmul,
      conj_ite_rankParam]

/-- Virasoro modes of `A.congr e` are obtained by conjugating `A.L` by `e`. -/
theorem congr_L (e : V ≃ₗ[R] W) (A : TopologicalSuperconformalAlgebra R V) (m : ℤ) :
    (A.congr e).L m = e.conj (A.L m) := rfl

/-- `U(1)` fermion-charge modes of `A.congr e` are obtained by conjugating `A.J` by `e`. -/
theorem congr_J (e : V ≃ₗ[R] W) (A : TopologicalSuperconformalAlgebra R V) (m : ℤ) :
    (A.congr e).J m = e.conj (A.J m) := rfl

/-- BRST modes of `A.congr e` are obtained by conjugating `A.Q` by `e`. -/
theorem congr_Q (e : V ≃ₗ[R] W) (A : TopologicalSuperconformalAlgebra R V) (m : ℤ) :
    (A.congr e).Q m = e.conj (A.Q m) := rfl

/-- Homotopy modes of `A.congr e` are obtained by conjugating `A.G` by `e`. -/
theorem congr_G (e : V ≃ₗ[R] W) (A : TopologicalSuperconformalAlgebra R V) (m : ℤ) :
    (A.congr e).G m = e.conj (A.G m) := rfl

/-- Pointwise action of `(A.congr e).L m` on `w : W`. -/
@[simp, grind =] theorem congr_L_apply (e : V ≃ₗ[R] W) (A : TopologicalSuperconformalAlgebra R V)
    (m : ℤ) (w : W) : (A.congr e).L m w = e (A.L m (e.symm w)) := rfl

/-- Pointwise action of `(A.congr e).J m` on `w : W`. -/
@[simp, grind =] theorem congr_J_apply (e : V ≃ₗ[R] W) (A : TopologicalSuperconformalAlgebra R V)
    (m : ℤ) (w : W) : (A.congr e).J m w = e (A.J m (e.symm w)) := rfl

/-- Pointwise action of `(A.congr e).Q m` on `w : W`. -/
@[simp, grind =] theorem congr_Q_apply (e : V ≃ₗ[R] W) (A : TopologicalSuperconformalAlgebra R V)
    (m : ℤ) (w : W) : (A.congr e).Q m w = e (A.Q m (e.symm w)) := rfl

/-- Pointwise action of `(A.congr e).G m` on `w : W`. -/
@[simp, grind =] theorem congr_G_apply (e : V ≃ₗ[R] W) (A : TopologicalSuperconformalAlgebra R V)
    (m : ℤ) (w : W) : (A.congr e).G m w = e (A.G m (e.symm w)) := rfl

/-- Transport along a linear equivalence preserves `rankParam`. -/
@[simp, grind =] theorem congr_rankParam (e : V ≃ₗ[R] W)
    (A : TopologicalSuperconformalAlgebra R V) : (A.congr e).rankParam = A.rankParam := rfl

/-- Transport along `LinearEquiv.refl R V` is the identity. -/
@[simp, grind =] theorem congr_refl (A : TopologicalSuperconformalAlgebra R V) :
    A.congr (LinearEquiv.refl R V) = A := by ext <;> rfl

/-- Compatibility of `congr` with composition `e₁.trans e₂` of `R`-linear equivalences. -/
theorem congr_trans (e₁ : U ≃ₗ[R] V) (e₂ : V ≃ₗ[R] W)
    (A : TopologicalSuperconformalAlgebra R U) :
    A.congr (e₁.trans e₂) = (A.congr e₁).congr e₂ := by ext <;> rfl

end Congr

end TopologicalSuperconformalAlgebra

/-! ### Loop-space Witt–de Rham realization on `(ℤ →₀ R) × (ℤ →₀ R)` -/

section LoopWittDeRham
variable (R : Type*) [CommRing R]

/-- The Euler / Laurent derivation `t ∂_t` on `ℤ →₀ R`, sending `single k r ↦ single k (k • r)`. -/
noncomputable def laurentDeriv : (ℤ →₀ R) →ₗ[R] (ℤ →₀ R) :=
  Finsupp.lsum R fun k : ℤ ↦ k • (Finsupp.lsingle k : R →ₗ[R] ℤ →₀ R)

/-- Definitional unfolding of `Superalgebra.laurentDeriv`. -/
theorem laurentDeriv_def :
    laurentDeriv R = Finsupp.lsum R fun k : ℤ ↦ k • (Finsupp.lsingle k : R →ₗ[R] ℤ →₀ R) := rfl

/-- Action of `Superalgebra.laurentDeriv` on a single Laurent basis vector `Finsupp.single k r`. -/
@[simp, grind =] theorem laurentDeriv_single (k : ℤ) (r : R) :
    laurentDeriv R (Finsupp.single k r) = Finsupp.single k (k • r) := by simp [laurentDeriv]

/-- The mode-`m` Laurent shift `t^m` on `ℤ →₀ R`, sending `single k r ↦ single (k + m) r`. -/
noncomputable def laurentShift (m : ℤ) : (ℤ →₀ R) →ₗ[R] (ℤ →₀ R) :=
  Finsupp.lsum R fun k : ℤ ↦ (Finsupp.lsingle (k + m) : R →ₗ[R] ℤ →₀ R)

/-- Definitional unfolding of `Superalgebra.laurentShift`. -/
theorem laurentShift_def (m : ℤ) :
    laurentShift R m = Finsupp.lsum R fun k : ℤ ↦ (Finsupp.lsingle (k + m) : R →ₗ[R] ℤ →₀ R) := rfl

/-- Action of `Superalgebra.laurentShift` on a single Laurent basis vector `Finsupp.single k r`. -/
@[simp, grind =] theorem laurentShift_single (m k : ℤ) (r : R) :
    laurentShift R m (Finsupp.single k r) = Finsupp.single (k + m) r := by simp [laurentShift]

/-- The zero-mode Laurent shift `laurentShift R 0` is the identity map. -/
@[simp, grind =] theorem laurentShift_zero : laurentShift R 0 = LinearMap.id :=
  Finsupp.lhom_ext' fun _ ↦ LinearMap.ext fun _ ↦ by simp

/-- Laurent shifts compose additively: `S_m ∘ₗ S_n = S_{m+n}`. -/
theorem laurentShift_comp_laurentShift (m n : ℤ) :
    laurentShift R m ∘ₗ laurentShift R n = laurentShift R (m + n) :=
  Finsupp.lhom_ext' fun _ ↦ LinearMap.ext fun _ ↦ by simp [add_assoc, add_comm n m]

/-- Fundamental Leibniz commutation `D ∘ₗ S_m = S_m ∘ₗ D + m • S_m` on `ℤ →₀ R`. -/
theorem laurentDeriv_comp_laurentShift (m : ℤ) :
    laurentDeriv R ∘ₗ laurentShift R m =
      laurentShift R m ∘ₗ laurentDeriv R + m • laurentShift R m :=
  Finsupp.lhom_ext' fun _ ↦ LinearMap.ext fun _ ↦ by simp [add_smul, Finsupp.single_add]

private lemma laurentShift_comp_laurentDeriv (m : ℤ) :
    laurentShift R m ∘ₗ laurentDeriv R =
      laurentDeriv R ∘ₗ laurentShift R m - m • laurentShift R m := by
  rw [laurentDeriv_comp_laurentShift]; abel

private lemma neg_laurentDeriv_shift_comm (m n : ℤ) :
    (-laurentDeriv R ∘ₗ laurentShift R m) ∘ₗ (-laurentDeriv R ∘ₗ laurentShift R n) -
      (-laurentDeriv R ∘ₗ laurentShift R n) ∘ₗ (-laurentDeriv R ∘ₗ laurentShift R m) =
      (m - n) • (-laurentDeriv R ∘ₗ laurentShift R (m + n)) := by
  have expand : ∀ a b : ℤ,
      (-laurentDeriv R ∘ₗ laurentShift R a) ∘ₗ (-laurentDeriv R ∘ₗ laurentShift R b) =
        (laurentDeriv R ∘ₗ laurentDeriv R) ∘ₗ laurentShift R (a + b) -
          a • (laurentDeriv R ∘ₗ laurentShift R (a + b)) := fun a b ↦ by
    calc
      (-laurentDeriv R ∘ₗ laurentShift R a) ∘ₗ (-laurentDeriv R ∘ₗ laurentShift R b) =
          laurentDeriv R ∘ₗ (laurentShift R a ∘ₗ laurentDeriv R) ∘ₗ laurentShift R b :=
        LinearMap.ext fun _ ↦ by simp
      _ = laurentDeriv R ∘ₗ
            (laurentDeriv R ∘ₗ laurentShift R a - a • laurentShift R a) ∘ₗ laurentShift R b := by
        rw [laurentShift_comp_laurentDeriv]
      _ = (laurentDeriv R ∘ₗ laurentDeriv R) ∘ₗ laurentShift R (a + b) -
            a • (laurentDeriv R ∘ₗ laurentShift R (a + b)) := by
        simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc,
          LinearMap.smul_comp, LinearMap.comp_smul, laurentShift_comp_laurentShift]
  rw [expand m n, expand n m, add_comm n m]
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    smul_neg, sub_smul]; abel

/-- Concrete loop-space Witt–de Rham realization of `TopologicalSuperconformalAlgebra` on
`(ℤ →₀ R) × (ℤ →₀ R)` with `rankParam = 0`, `Q_m (f, g) = (0, S_m f)`,
`G_n (f, g) = (-D (S_n g), 0)`, `J_k (f, g) = (0, S_k g)`, and
`L_r (f, g) = (-D (S_r f), -D (S_r g))`. -/
noncomputable def loopWittDeRham :
    TopologicalSuperconformalAlgebra R ((ℤ →₀ R) × (ℤ →₀ R)) where
  L r := LinearMap.prodMap (-laurentDeriv R ∘ₗ laurentShift R r)
    (-laurentDeriv R ∘ₗ laurentShift R r)
  J k := (LinearMap.inr R (ℤ →₀ R) (ℤ →₀ R)).comp
    ((laurentShift R k).comp (LinearMap.snd R (ℤ →₀ R) (ℤ →₀ R)))
  Q m := (LinearMap.inr R (ℤ →₀ R) (ℤ →₀ R)).comp
    ((laurentShift R m).comp (LinearMap.fst R (ℤ →₀ R) (ℤ →₀ R)))
  G n := (LinearMap.inl R (ℤ →₀ R) (ℤ →₀ R)).comp
    ((-laurentDeriv R ∘ₗ laurentShift R n).comp (LinearMap.snd R (ℤ →₀ R) (ℤ →₀ R)))
  rankParam := 0
  Q_sq _ := LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
  Q_anticomm _ _ := LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
  G_sq _ := LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
  G_anticomm _ _ := LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
  comm_J_J m n := LinearMap.ext fun ⟨_, g⟩ ↦ Prod.ext (by simp) <| by
    have hmn : (laurentShift R m ∘ₗ laurentShift R n) g =
        (laurentShift R n ∘ₗ laurentShift R m) g := by
      rw [laurentShift_comp_laurentShift, laurentShift_comp_laurentShift, add_comm]
    simpa [mul_apply_eq_comp] using sub_eq_zero.mpr hmn
  comm_J_Q m n := LinearMap.ext fun ⟨f, _⟩ ↦ Prod.ext (by simp) <| by
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun (laurentShift_comp_laurentShift R m n) f
  comm_J_G m n := LinearMap.ext fun ⟨_, g⟩ ↦ Prod.ext
    (by
      have hmn := congrArg (fun x ↦ -laurentDeriv R x)
        (LinearMap.congr_fun (laurentShift_comp_laurentShift R n m) g)
      rw [add_comm n m] at hmn
      simpa [mul_apply_eq_comp] using hmn) (by simp)
  comm_L_G m n := LinearMap.ext fun ⟨_, g⟩ ↦ Prod.ext
    (by
      simpa [mul_apply_eq_comp, sub_eq_add_neg] using
        LinearMap.congr_fun (neg_laurentDeriv_shift_comm R m n) g)
    (by simp)
  anticomm_Q_G m n := LinearMap.ext fun ⟨f, g⟩ ↦ by
    have hf := congrArg (fun x ↦ -laurentDeriv R x)
      (LinearMap.congr_fun (laurentShift_comp_laurentShift R n m) f)
    rw [add_comm n m] at hf
    have hg : laurentShift R m (-laurentDeriv R (laurentShift R n g)) =
        -laurentDeriv R (laurentShift R (m + n) g) + m • laurentShift R (m + n) g := by
      calc
        laurentShift R m (-laurentDeriv R (laurentShift R n g)) =
            -((laurentShift R m ∘ₗ laurentDeriv R) (laurentShift R n g)) := by simp
        _ = -((laurentDeriv R ∘ₗ laurentShift R m - m • laurentShift R m)
              (laurentShift R n g)) := by rw [laurentShift_comp_laurentDeriv]
        _ = -laurentDeriv R (laurentShift R (m + n) g) + m • laurentShift R (m + n) g := by
          rw [← laurentShift_comp_laurentShift]
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]; abel
    exact Prod.ext (by simpa [mul_apply_eq_comp] using hf) (by simpa [mul_apply_eq_comp] using hg)

/-- Explicit formula for the Virasoro mode `(loopWittDeRham R).L r`. -/
theorem loopWittDeRham_L (r : ℤ) :
    (loopWittDeRham R).L r =
      LinearMap.prodMap (-laurentDeriv R ∘ₗ laurentShift R r)
        (-laurentDeriv R ∘ₗ laurentShift R r) := rfl

/-- Explicit formula for the `U(1)` fermion-charge mode `(loopWittDeRham R).J k`. -/
theorem loopWittDeRham_J (k : ℤ) :
    (loopWittDeRham R).J k =
      (LinearMap.inr R (ℤ →₀ R) (ℤ →₀ R)).comp
        ((laurentShift R k).comp (LinearMap.snd R (ℤ →₀ R) (ℤ →₀ R))) := rfl

/-- Explicit formula for the BRST mode `(loopWittDeRham R).Q m`. -/
theorem loopWittDeRham_Q (m : ℤ) :
    (loopWittDeRham R).Q m =
      (LinearMap.inr R (ℤ →₀ R) (ℤ →₀ R)).comp
        ((laurentShift R m).comp (LinearMap.fst R (ℤ →₀ R) (ℤ →₀ R))) := rfl

/-- Explicit formula for the homotopy mode `(loopWittDeRham R).G n`. -/
theorem loopWittDeRham_G (n : ℤ) :
    (loopWittDeRham R).G n =
      (LinearMap.inl R (ℤ →₀ R) (ℤ →₀ R)).comp
        ((-laurentDeriv R ∘ₗ laurentShift R n).comp (LinearMap.snd R (ℤ →₀ R) (ℤ →₀ R))) := rfl

/-- Pointwise action of `(loopWittDeRham R).L r` on `(ℤ →₀ R) × (ℤ →₀ R)`. -/
@[simp, grind =] theorem loopWittDeRham_L_apply (r : ℤ) (x : (ℤ →₀ R) × (ℤ →₀ R)) :
    (loopWittDeRham R).L r x =
      (-laurentDeriv R (laurentShift R r x.1), -laurentDeriv R (laurentShift R r x.2)) := rfl

/-- Pointwise action of `(loopWittDeRham R).J k` on `(ℤ →₀ R) × (ℤ →₀ R)`. -/
@[simp, grind =] theorem loopWittDeRham_J_apply (k : ℤ) (x : (ℤ →₀ R) × (ℤ →₀ R)) :
    (loopWittDeRham R).J k x = (0, laurentShift R k x.2) := rfl

/-- Pointwise action of `(loopWittDeRham R).Q m` on `(ℤ →₀ R) × (ℤ →₀ R)`. -/
@[simp, grind =] theorem loopWittDeRham_Q_apply (m : ℤ) (x : (ℤ →₀ R) × (ℤ →₀ R)) :
    (loopWittDeRham R).Q m x = (0, laurentShift R m x.1) := rfl

/-- Pointwise action of `(loopWittDeRham R).G n` on `(ℤ →₀ R) × (ℤ →₀ R)`. -/
@[simp, grind =] theorem loopWittDeRham_G_apply (n : ℤ) (x : (ℤ →₀ R) × (ℤ →₀ R)) :
    (loopWittDeRham R).G n x = (-laurentDeriv R (laurentShift R n x.2), 0) := rfl

/-- The loop-space Witt–de Rham algebra has `rankParam = 0`. -/
@[simp, grind =] theorem loopWittDeRham_rankParam : (loopWittDeRham R).rankParam = 0 := rfl

/-- Over any nontrivial commutative ring `R`, every Virasoro mode `L_r` of `loopWittDeRham R` is
nonzero. -/
theorem loopWittDeRham_L_ne_zero [Nontrivial R] (r : ℤ) : (loopWittDeRham R).L r ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun p : (ℤ →₀ R) × (ℤ →₀ R) ↦ p.1 1)
    (DFunLike.congr_fun h (Finsupp.single (1 - r) 1, 0))
  simp at h1

/-- Over any nontrivial commutative ring `R`, `(loopWittDeRham R).L 0 ≠ 0`. -/
theorem loopWittDeRham_L_zero_ne_zero [Nontrivial R] : (loopWittDeRham R).L 0 ≠ 0 :=
  loopWittDeRham_L_ne_zero R 0

/-- Over any nontrivial commutative ring `R`, every BRST mode `Q_m` of `loopWittDeRham R` is
nonzero. -/
theorem loopWittDeRham_Q_ne_zero [Nontrivial R] (m : ℤ) : (loopWittDeRham R).Q m ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun p : (ℤ →₀ R) × (ℤ →₀ R) ↦ p.2 m)
    (DFunLike.congr_fun h (Finsupp.single 0 1, 0))
  simp at h1

/-- Over any nontrivial commutative ring `R`, every homotopy mode `G_n` of `loopWittDeRham R` is
nonzero. -/
theorem loopWittDeRham_G_ne_zero [Nontrivial R] (n : ℤ) : (loopWittDeRham R).G n ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun p : (ℤ →₀ R) × (ℤ →₀ R) ↦ p.1 1)
    (DFunLike.congr_fun h (0, Finsupp.single (1 - n) 1))
  simp at h1

/-- Over any nontrivial commutative ring `R`, every `U(1)` mode `J_k` of `loopWittDeRham R` is
nonzero. -/
theorem loopWittDeRham_J_ne_zero [Nontrivial R] (k : ℤ) : (loopWittDeRham R).J k ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun p : (ℤ →₀ R) × (ℤ →₀ R) ↦ p.2 k)
    (DFunLike.congr_fun h (0, Finsupp.single 0 1))
  simp at h1

end LoopWittDeRham

end Superalgebra

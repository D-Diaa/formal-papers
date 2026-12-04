module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Topology.Sheaves.Flasque
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.PuncturedAffineSpace
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading

import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.AlgebraicGeometry.Modules.Tilde.Hartogs
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-!
# Acyclic Sheaves, Cohomological Dimension, and Quasi-Affine Serre Affineness

This module formalizes cohomological acyclicity and bounded cohomological amplitude of
`𝒪_X`-modules, quasi-coherent cohomological dimension of schemes, permanence and dimension-shifting
laws along short exact sequences, finite-cover and projective-space cohomological dimension bounds,
and Serre's cohomological affineness criterion on quasi-affine schemes.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.IsCohomologicallyAcyclic`: vanishing of `H^{i+1}(X, M)` for all
  `i : ℕ` (equivalently `H^q(X, M) = 0` for all `q > 0`).
* `AlgebraicGeometry.Scheme.Modules.HasCohomologicalAmplitude`: vanishing of `H^q(X, M)` for all
  `q > d`.
* `AlgebraicGeometry.Scheme.HasQuasicoherentCohomologicalDim`: every quasi-coherent `𝒪_X`-module on
  `X` has cohomological amplitude at most `d`.
* `AlgebraicGeometry.Scheme.Modules.hasCohomologicalAmplitude_biproduct_iff`,
  `AlgebraicGeometry.Scheme.Modules.isCohomologicallyAcyclic_biproduct_iff`,
  `AlgebraicGeometry.Scheme.Modules.hasCohomologicalAmplitude_pushforward_iff_of_isClosedImmersion`,
  `AlgebraicGeometry.Scheme.Modules.isCohomologicallyAcyclic_pushforward_iff_of_isClosedImmersion`:
  biproduct and closed-immersion permanence equivalences.
* `AlgebraicGeometry.Scheme.Modules.isCohomologicallyAcyclic_X₁_iff_surjective_sections`,
  `AlgebraicGeometry.Scheme.Modules.cohomologySuccAddEquivOfAcyclic`,
  `AlgebraicGeometry.Scheme.Modules.cohomologySuccBaseLinearEquivOfAcyclic`,
  `AlgebraicGeometry.Scheme.Modules.cohomologyOneBaseLinearEquivOfAcyclic`: exact global-section
  lifting and dimension-shifting equivalences along short exact sequences with acyclic middle term.
* `AlgebraicGeometry.Scheme.Modules.HasCohomologicalAmplitude.eulerCharBelow_eq`: stabilization of
  the truncated Euler characteristic `χ_{≤ m}(X, M)` for `m ≥ d + 1`.
* `AlgebraicGeometry.Scheme.hasQuasicoherentCohomologicalDim_of_isAffineOpen_cover`,
  `Module.Basis.hasQuasicoherentCohomologicalDim_proj`,
  `Module.Basis.not_hasQuasicoherentCohomologicalDim_proj`: finite affine cover bound and sharp
  cohomological dimension of projective space `ℙ^d_R = Proj(Sym_R(M))`.
* `AlgebraicGeometry.Scheme.hasQuasicoherentCohomologicalDim_zero_tfae`: equivalence on
  quasi-compact schemes with affine diagonal between `HasQuasicoherentCohomologicalDim X 0`,
  vanishing of `H¹` on quasi-coherent modules, and surjectivity of `Γ(X, -)` on short exact
  sequences of quasi-coherent modules.
* `AlgebraicGeometry.Scheme.isAffine_tfae_of_isQuasiAffine`,
  `AlgebraicGeometry.Scheme.isAffine_iff_hasQuasicoherentCohomologicalDim_zero`: Serre's
  cohomological affineness criterion on quasi-affine schemes, separated by `𝔸²_ℚ` and the
  punctured affine plane `𝔸²_ℚ \ {0}`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped Pointwise

universe u

namespace AlgebraicGeometry

namespace Scheme.Modules

/-! ### Cohomological acyclicity and bounded cohomological amplitude -/

section Definitions

variable {X : Scheme.{u}}

/-- An `𝒪_X`-module `M` on a scheme `X` is **cohomologically acyclic** if `H^{i+1}(X, M)` vanishes
(`Subsingleton`) for every `i : ℕ`. -/
def IsCohomologicallyAcyclic (M : X.Modules) : Prop :=
  ∀ i : ℕ, Subsingleton (Cohomology M (i + 1))

/-- Definitional unfolding of `IsCohomologicallyAcyclic` as vanishing of `H^{i+1}(X, M)` for all
`i : ℕ`. -/
theorem isCohomologicallyAcyclic_def (M : X.Modules) :
    M.IsCohomologicallyAcyclic = ∀ i : ℕ, Subsingleton (Cohomology M (i + 1)) :=
  rfl

/-- An `𝒪_X`-module `M` is cohomologically acyclic if and only if `H^{i+1}(X, M)` is subsingleton
for every `i : ℕ`. -/
@[simp, grind =]
theorem isCohomologicallyAcyclic_iff {M : X.Modules} :
    M.IsCohomologicallyAcyclic ↔ ∀ i : ℕ, Subsingleton (Cohomology M (i + 1)) :=
  Iff.rfl

/-- If `M` is cohomologically acyclic, then `H^q(X, M)` vanishes in every strictly positive degree
`0 < q`. -/
theorem IsCohomologicallyAcyclic.subsingleton_cohomology_of_pos {M : X.Modules}
    (hM : M.IsCohomologicallyAcyclic) {q : ℕ} (hq : 0 < q) :
    Subsingleton (Cohomology M q) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  exact isCohomologicallyAcyclic_iff.mp hM i

/-- An `𝒪_X`-module `M` is cohomologically acyclic if and only if `H^q(X, M)` vanishes for every
strictly positive integer `0 < q`. -/
theorem isCohomologicallyAcyclic_iff_forall_pos {M : X.Modules} :
    M.IsCohomologicallyAcyclic ↔ ∀ q : ℕ, 0 < q → Subsingleton (Cohomology M q) :=
  ⟨fun hM _ hq ↦ hM.subsingleton_cohomology_of_pos hq,
    fun h ↦ isCohomologicallyAcyclic_iff.mpr fun i ↦ h (i + 1) (Nat.succ_pos i)⟩

/-- An `𝒪_X`-module `M` has **cohomological amplitude at most `d`** (`d : ℕ`) if `H^q(X, M)`
vanishes (`Subsingleton`) for every integer `q > d`. -/
def HasCohomologicalAmplitude (M : X.Modules) (d : ℕ) : Prop :=
  ∀ q : ℕ, d < q → Subsingleton (Cohomology M q)

/-- Definitional unfolding of `HasCohomologicalAmplitude` as vanishing of `H^q(X, M)` for all
`q > d`. -/
theorem hasCohomologicalAmplitude_def (M : X.Modules) (d : ℕ) :
    M.HasCohomologicalAmplitude d = ∀ q : ℕ, d < q → Subsingleton (Cohomology M q) :=
  rfl

/-- An `𝒪_X`-module `M` has cohomological amplitude at most `d` if and only if `H^q(X, M)` is
subsingleton for every `q > d`. -/
@[simp, grind =]
theorem hasCohomologicalAmplitude_iff {M : X.Modules} {d : ℕ} :
    M.HasCohomologicalAmplitude d ↔ ∀ q : ℕ, d < q → Subsingleton (Cohomology M q) :=
  Iff.rfl

/-- Cohomological amplitude at most `0` is equivalent to cohomological acyclicity. -/
theorem hasCohomologicalAmplitude_zero_iff {M : X.Modules} :
    M.HasCohomologicalAmplitude 0 ↔ M.IsCohomologicallyAcyclic :=
  isCohomologicallyAcyclic_iff_forall_pos.symm

/-- Monotonicity of cohomological amplitude: if `M` has amplitude at most `d` and `d ≤ d'`, then
`M` has amplitude at most `d'`. -/
theorem HasCohomologicalAmplitude.mono {M : X.Modules} {d d' : ℕ}
    (hM : M.HasCohomologicalAmplitude d) (hdd' : d ≤ d') :
    M.HasCohomologicalAmplitude d' :=
  hasCohomologicalAmplitude_iff.mpr fun q hq ↦
    hasCohomologicalAmplitude_iff.mp hM q (lt_of_le_of_lt hdd' hq)

/-- Every cohomologically acyclic `𝒪_X`-module has cohomological amplitude at most `d` for every
`d : ℕ`. -/
theorem IsCohomologicallyAcyclic.hasCohomologicalAmplitude {M : X.Modules}
    (hM : M.IsCohomologicallyAcyclic) (d : ℕ) :
    M.HasCohomologicalAmplitude d :=
  (hasCohomologicalAmplitude_zero_iff.mpr hM).mono (Nat.zero_le d)

/-- Isomorphic `𝒪_X`-modules have the same cohomological amplitude bounds. -/
theorem hasCohomologicalAmplitude_congr {M N : X.Modules} (e : M ≅ N) (d : ℕ) :
    M.HasCohomologicalAmplitude d ↔ N.HasCohomologicalAmplitude d := by
  simp only [hasCohomologicalAmplitude_iff]
  exact forall_congr' fun q ↦ imp_congr_right fun _ ↦
    ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

/-- Cohomological acyclicity is invariant under isomorphism of `𝒪_X`-modules. -/
theorem isCohomologicallyAcyclic_congr {M N : X.Modules} (e : M ≅ N) :
    M.IsCohomologicallyAcyclic ↔ N.IsCohomologicallyAcyclic := by
  rw [← hasCohomologicalAmplitude_zero_iff, ← hasCohomologicalAmplitude_zero_iff]
  exact hasCohomologicalAmplitude_congr e 0

end Definitions

end Scheme.Modules

namespace Scheme

/-- A scheme `X` has **quasi-coherent cohomological dimension at most `d`** (`d : ℕ`) if every
quasi-coherent `𝒪_X`-module on `X` has cohomological amplitude at most `d`. -/
def HasQuasicoherentCohomologicalDim (X : Scheme.{u}) (d : ℕ) : Prop :=
  ∀ (M : X.Modules), [M.IsQuasicoherent] → M.HasCohomologicalAmplitude d

/-- Definitional unfolding of `HasQuasicoherentCohomologicalDim` as every quasi-coherent
`𝒪_X`-module having cohomological amplitude at most `d`. -/
theorem hasQuasicoherentCohomologicalDim_def (X : Scheme.{u}) (d : ℕ) :
    X.HasQuasicoherentCohomologicalDim d =
      ∀ (M : X.Modules), [M.IsQuasicoherent] → M.HasCohomologicalAmplitude d :=
  rfl

/-- A scheme `X` has quasi-coherent cohomological dimension at most `d` if and only if every
quasi-coherent `𝒪_X`-module on `X` has cohomological amplitude at most `d`. -/
@[simp, grind =]
theorem hasQuasicoherentCohomologicalDim_iff {X : Scheme.{u}} {d : ℕ} :
    X.HasQuasicoherentCohomologicalDim d ↔
      ∀ (M : X.Modules), [M.IsQuasicoherent] → M.HasCohomologicalAmplitude d :=
  Iff.rfl

/-- Monotonicity of quasi-coherent cohomological dimension in the bound `d`. -/
theorem HasQuasicoherentCohomologicalDim.mono {X : Scheme.{u}} {d d' : ℕ}
    (hX : X.HasQuasicoherentCohomologicalDim d) (hdd' : d ≤ d') :
    X.HasQuasicoherentCohomologicalDim d' :=
  hasQuasicoherentCohomologicalDim_iff.mpr fun M _ ↦
    (hasQuasicoherentCohomologicalDim_iff.mp hX M).mono hdd'

end Scheme

namespace Scheme.Modules

/-! ### Biproducts, geometric sources of acyclicity, and closed immersions -/

section Biproduct

/-- Over a commutative base ring `R`, a finite biproduct `⨁ j, F j` of `𝒪_X`-modules has
cohomological amplitude at most `d` if and only if every summand `F j` has cohomological amplitude
at most `d`. -/
theorem hasCohomologicalAmplitude_biproduct_iff (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {J : Type*} [Finite J] (F : J → X.Modules) [HasBiproduct F] (d : ℕ) :
    HasCohomologicalAmplitude (⨁ F) d ↔ ∀ j : J, HasCohomologicalAmplitude (F j) d := by
  cases nonempty_fintype J
  simp only [hasCohomologicalAmplitude_iff]
  refine ⟨fun h j q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · have hsub : Subsingleton (∀ k : J, Cohomology (F k) q) :=
      (cohomologyBiproductLinearEquiv R F q).toEquiv.subsingleton_congr.mp (h q hq)
    refine ⟨fun a b ↦ ?_⟩
    classical
    have hab := Subsingleton.elim (Function.update (0 : ∀ k : J, Cohomology (F k) q) j a)
      (Function.update (0 : ∀ k : J, Cohomology (F k) q) j b)
    simpa only [Function.update_self] using congrFun hab j
  · have hpi : Subsingleton (∀ j : J, Cohomology (F j) q) :=
      @Pi.instSubsingleton J (fun j ↦ Cohomology (F j) q) fun j ↦ h j q hq
    exact (cohomologyBiproductLinearEquiv R F q).toEquiv.subsingleton

/-- Over a commutative base ring `R`, a finite biproduct `⨁ j, F j` of `𝒪_X`-modules is
cohomologically acyclic if and only if every summand `F j` is cohomologically acyclic. -/
theorem isCohomologicallyAcyclic_biproduct_iff (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {J : Type*} [Finite J] (F : J → X.Modules) [HasBiproduct F] :
    IsCohomologicallyAcyclic (⨁ F) ↔ ∀ j : J, IsCohomologicallyAcyclic (F j) := by
  simp only [← hasCohomologicalAmplitude_zero_iff]
  exact hasCohomologicalAmplitude_biproduct_iff R F 0

end Biproduct

section GeometricSources

/-- Every flasque `𝒪_X`-module on a scheme `X` is cohomologically acyclic. -/
theorem isCohomologicallyAcyclic_of_isFlasque {X : Scheme.{u}} (M : X.Modules)
    [M.presheaf.IsFlasque] : M.IsCohomologicallyAcyclic :=
  isCohomologicallyAcyclic_iff.mpr (subsingleton_cohomology_succ_of_isFlasque M)

/-- Every quasi-coherent `𝒪_X`-module on an affine scheme `X` is cohomologically acyclic. -/
theorem isCohomologicallyAcyclic_of_isAffine {X : Scheme.{u}} [IsAffine X] (M : X.Modules)
    [M.IsQuasicoherent] : M.IsCohomologicallyAcyclic :=
  isCohomologicallyAcyclic_iff.mpr (subsingleton_cohomology_succ_of_isAffine M)

/-- If `f : Y ⟶ X` is an affine morphism into an affine scheme `X` and `N` is a quasi-coherent
`𝒪_Y`-module, then the pushforward `f_* N` is cohomologically acyclic on `X`. -/
theorem isCohomologicallyAcyclic_pushforward_of_isAffine {X Y : Scheme.{u}} [IsAffine X]
    (f : Y ⟶ X) [IsAffineHom f] (N : Y.Modules) [N.IsQuasicoherent] :
    IsCohomologicallyAcyclic ((pushforward f).obj N) :=
  isCohomologicallyAcyclic_of_isAffine ((pushforward f).obj N)

/-- Along a closed immersion `i : Z ⟶ X`, the direct image `i_* N` of an `𝒪_Z`-module `N` has
cohomological amplitude at most `d` on `X` if and only if `N` has cohomological amplitude at most
`d` on `Z`. -/
theorem hasCohomologicalAmplitude_pushforward_iff_of_isClosedImmersion {Z X : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (N : Z.Modules) (d : ℕ) :
    HasCohomologicalAmplitude ((pushforward i).obj N) d ↔ HasCohomologicalAmplitude N d := by
  simp only [hasCohomologicalAmplitude_iff]
  exact forall_congr' fun q ↦ imp_congr_right fun _ ↦
    (cohomologyPushforwardIso i N q).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

/-- Along a closed immersion `i : Z ⟶ X`, the direct image `i_* N` of an `𝒪_Z`-module `N` is
cohomologically acyclic on `X` if and only if `N` is cohomologically acyclic on `Z`. -/
theorem isCohomologicallyAcyclic_pushforward_iff_of_isClosedImmersion {Z X : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (N : Z.Modules) :
    IsCohomologicallyAcyclic ((pushforward i).obj N) ↔ IsCohomologicallyAcyclic N := by
  rw [← hasCohomologicalAmplitude_zero_iff, ← hasCohomologicalAmplitude_zero_iff,
    hasCohomologicalAmplitude_pushforward_iff_of_isClosedImmersion]

end GeometricSources

/-! ### Short exact sequences, global section lifting, and dimension shifting -/

section ShortExact

variable {X : Scheme.{u}} {S : ShortComplex X.Modules}

/-- In a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of `𝒪_X`-modules, if `M₁` and `M₃` have
cohomological amplitude at most `d`, then `M₂` has cohomological amplitude at most `d`. -/
theorem HasCohomologicalAmplitude.X₂ (hS : S.ShortExact) {d : ℕ}
    (h₁ : S.X₁.HasCohomologicalAmplitude d) (h₃ : S.X₃.HasCohomologicalAmplitude d) :
    S.X₂.HasCohomologicalAmplitude d :=
  hasCohomologicalAmplitude_iff.mpr fun q hq ↦
    subsingleton_cohomology_X₂ hS q
      (hasCohomologicalAmplitude_iff.mp h₁ q hq)
      (hasCohomologicalAmplitude_iff.mp h₃ q hq)

/-- In a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of `𝒪_X`-modules, if `M₁` and `M₃` are
cohomologically acyclic, then `M₂` is cohomologically acyclic. -/
theorem IsCohomologicallyAcyclic.X₂ (hS : S.ShortExact)
    (h₁ : S.X₁.IsCohomologicallyAcyclic) (h₃ : S.X₃.IsCohomologicallyAcyclic) :
    S.X₂.IsCohomologicallyAcyclic :=
  hasCohomologicalAmplitude_zero_iff.mp <|
    HasCohomologicalAmplitude.X₂ hS
      (hasCohomologicalAmplitude_zero_iff.mpr h₁)
      (hasCohomologicalAmplitude_zero_iff.mpr h₃)

/-- In a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of `𝒪_X`-modules, if `M₁` has cohomological
amplitude at most `d + 1` and `M₂` has cohomological amplitude at most `d`, then `M₃` has
cohomological amplitude at most `d`. -/
theorem HasCohomologicalAmplitude.X₃ (hS : S.ShortExact) {d : ℕ}
    (h₁ : S.X₁.HasCohomologicalAmplitude (d + 1)) (h₂ : S.X₂.HasCohomologicalAmplitude d) :
    S.X₃.HasCohomologicalAmplitude d :=
  hasCohomologicalAmplitude_iff.mpr fun q hq ↦
    subsingleton_cohomology_X₃ hS q (q + 1) rfl
      (hasCohomologicalAmplitude_iff.mp h₂ q hq)
      (hasCohomologicalAmplitude_iff.mp h₁ (q + 1) (Nat.add_lt_add_right hq 1))

/-- In a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of `𝒪_X`-modules, if `M₁` and `M₂` are
cohomologically acyclic, then `M₃` is cohomologically acyclic. -/
theorem IsCohomologicallyAcyclic.X₃ (hS : S.ShortExact)
    (h₁ : S.X₁.IsCohomologicallyAcyclic) (h₂ : S.X₂.IsCohomologicallyAcyclic) :
    S.X₃.IsCohomologicallyAcyclic :=
  hasCohomologicalAmplitude_zero_iff.mp <|
    HasCohomologicalAmplitude.X₃ hS (h₁.hasCohomologicalAmplitude 1)
      (hasCohomologicalAmplitude_zero_iff.mpr h₂)

/-- If `H¹(X, M₂) = 0` and `Γ(X, M₂) → Γ(X, M₃)` is surjective in a short exact sequence
`0 → M₁ → M₂ → M₃ → 0`, then `H¹(X, M₁) = 0`. -/
theorem subsingleton_cohomology_one_X₁_of_surjective_sections (hS : S.ShortExact)
    (h₂ : Subsingleton (Cohomology S.X₂ 1)) (hsurj : Function.Surjective ⇑(S.g.app ⊤)) :
    Subsingleton (Cohomology S.X₁ 1) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := cohomologyδ_surjective hS 0 1 rfl h₂ a
  obtain ⟨y, rfl⟩ := cohomologyδ_surjective hS 0 1 rfl h₂ b
  rw [← sub_eq_zero, ← map_sub]
  refine (exact_cohomologyMap_cohomologyδ hS 0 1 rfl (x - y)).mpr ?_
  obtain ⟨s₂, hs₂⟩ := hsurj (cohomologyZeroEquiv S.X₃ (x - y))
  refine ⟨(cohomologyZeroEquiv S.X₂).symm s₂, ?_⟩
  apply (cohomologyZeroEquiv S.X₃).injective
  rw [cohomologyZeroEquiv_cohomologyMap, AddEquiv.apply_symm_apply, hs₂]

/-- In a short exact sequence `0 → M₁ → M₂ → M₃ → 0` with `M₂` and `M₃` cohomologically acyclic,
`M₁` is cohomologically acyclic if and only if `Γ(X, M₂) → Γ(X, M₃)` is surjective. -/
theorem isCohomologicallyAcyclic_X₁_iff_surjective_sections (hS : S.ShortExact)
    (h₂ : S.X₂.IsCohomologicallyAcyclic) (h₃ : S.X₃.IsCohomologicallyAcyclic) :
    S.X₁.IsCohomologicallyAcyclic ↔ Function.Surjective ⇑(S.g.app ⊤) := by
  rw [isCohomologicallyAcyclic_iff]
  refine ⟨fun h₁ ↦ sections_surjective hS (h₁ 0), fun hsurj i ↦ ?_⟩
  rcases i with _ | n
  · exact subsingleton_cohomology_one_X₁_of_surjective_sections hS
      (isCohomologicallyAcyclic_iff.mp h₂ 0) hsurj
  · exact subsingleton_cohomology_X₁ hS (n + 1) (n + 2) rfl
      (isCohomologicallyAcyclic_iff.mp h₃ n)
      (isCohomologicallyAcyclic_iff.mp h₂ (n + 1))

/-- Additive dimension-shifting equivalence `H^{n+1}(X, M₃) ≃+ H^{n+2}(X, M₁)` induced by the
connecting homomorphism `δ` when the middle term `M₂` is cohomologically acyclic. -/
def cohomologySuccAddEquivOfAcyclic (hS : S.ShortExact) (h₂ : S.X₂.IsCohomologicallyAcyclic)
    (n : ℕ) :
    Cohomology S.X₃ (n + 1) ≃+ Cohomology S.X₁ (n + 2) :=
  AddEquiv.ofBijective (cohomologyδ hS (n + 1) (n + 2) rfl)
    (cohomologyδ_bijective hS (n + 1) (n + 2) rfl
      (isCohomologicallyAcyclic_iff.mp h₂ n)
      (isCohomologicallyAcyclic_iff.mp h₂ (n + 1)))

/-- Evaluating `cohomologySuccAddEquivOfAcyclic` on `x : H^{n+1}(X, M₃)` returns the connecting
homomorphism `δ(x) : H^{n+2}(X, M₁)`. -/
@[simp, grind =]
theorem cohomologySuccAddEquivOfAcyclic_apply (hS : S.ShortExact)
    (h₂ : S.X₂.IsCohomologicallyAcyclic) (n : ℕ) (x : Cohomology S.X₃ (n + 1)) :
    cohomologySuccAddEquivOfAcyclic hS h₂ n x = cohomologyδ hS (n + 1) (n + 2) rfl x :=
  rfl

end ShortExact

section DimensionShiftBase

variable {X : Scheme.{u}} {S : ShortComplex X.Modules}

/-- Over a commutative base ring `R`, when the middle term `M₂` of `0 → M₁ → M₂ → M₃ → 0` is
cohomologically acyclic, the connecting homomorphism induces an `R`-linear isomorphism
`H^{n+1}(X, M₃) ≃ₗ[R] H^{n+2}(X, M₁)` for every `n : ℕ`. -/
def cohomologySuccBaseLinearEquivOfAcyclic (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    (hS : S.ShortExact) (h₂ : S.X₂.IsCohomologicallyAcyclic) (n : ℕ) :
    Cohomology S.X₃ (n + 1) ≃ₗ[R] Cohomology S.X₁ (n + 2) :=
  LinearEquiv.ofBijective (cohomologyδBaseLinear R X hS (n + 1) (n + 2) rfl) <| by
    rw [coe_cohomologyδBaseLinear]
    exact cohomologyδ_bijective hS (n + 1) (n + 2) rfl
      (isCohomologicallyAcyclic_iff.mp h₂ n)
      (isCohomologicallyAcyclic_iff.mp h₂ (n + 1))

/-- Evaluating `cohomologySuccBaseLinearEquivOfAcyclic` on `x : H^{n+1}(X, M₃)` returns the
connecting homomorphism `δ(x) : H^{n+2}(X, M₁)`. -/
@[simp, grind =]
theorem cohomologySuccBaseLinearEquivOfAcyclic_apply (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] (hS : S.ShortExact) (h₂ : S.X₂.IsCohomologicallyAcyclic) (n : ℕ)
    (x : Cohomology S.X₃ (n + 1)) :
    cohomologySuccBaseLinearEquivOfAcyclic R hS h₂ n x =
      cohomologyδ hS (n + 1) (n + 2) rfl x :=
  (LinearEquiv.ofBijective_apply _ x).trans (cohomologyδBaseLinear_apply R X hS _ _ _ x)

/-- Over a commutative base ring `R`, when the middle term `M₂` of `0 → M₁ → M₂ → M₃ → 0` is
cohomologically acyclic, the degree-`0` connecting homomorphism induces an `R`-linear isomorphism
`H⁰(X, M₃) ⧸ im(H⁰(X, M₂) → H⁰(X, M₃)) ≃ₗ[R] H¹(X, M₁)`. -/
def cohomologyOneBaseLinearEquivOfAcyclic (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    (hS : S.ShortExact) (h₂ : S.X₂.IsCohomologicallyAcyclic) :
    (Cohomology S.X₃ 0 ⧸ LinearMap.range (cohomologyMapBaseLinear R X S.g 0)) ≃ₗ[R]
      Cohomology S.X₁ 1 :=
  (Submodule.quotEquivOfEq _ _
      (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS 0).linearMap_ker_eq.symm).trans
    ((cohomologyδBaseLinear R X hS 0 1 rfl).quotKerEquivOfSurjective <| by
      rw [coe_cohomologyδBaseLinear]
      exact cohomologyδ_surjective hS 0 1 rfl (isCohomologicallyAcyclic_iff.mp h₂ 0))

/-- Evaluating `cohomologyOneBaseLinearEquivOfAcyclic` on the quotient class of `x : H⁰(X, M₃)`
returns the degree-`0` connecting homomorphism `δ(x) : H¹(X, M₁)`. -/
@[simp, grind =]
theorem cohomologyOneBaseLinearEquivOfAcyclic_mk (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    (hS : S.ShortExact) (h₂ : S.X₂.IsCohomologicallyAcyclic) (x : Cohomology S.X₃ 0) :
    cohomologyOneBaseLinearEquivOfAcyclic R hS h₂ (Submodule.Quotient.mk x) =
      cohomologyδ hS 0 1 rfl x := by
  refine (LinearEquiv.trans_apply (Submodule.Quotient.mk x)).trans ?_
  rw [Submodule.quotEquivOfEq_mk]
  exact (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ x).trans
    (cohomologyδBaseLinear_apply R X hS _ _ _ x)

end DimensionShiftBase

/-! ### Stabilization of truncated Euler characteristics -/

section EulerCharStabilization

/-- Over a field `k`, if an `𝒪_X`-module `M` has cohomological amplitude at most `d`, then its
truncated Euler characteristic stabilizes at `d + 1`: for every `m ≥ d + 1`,
`χ_{≤ m}(X, M) = χ_{≤ d + 1}(X, M)`. -/
theorem HasCohomologicalAmplitude.eulerCharBelow_eq (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {M : X.Modules} {d : ℕ}
    (hM : M.HasCohomologicalAmplitude d) {m : ℕ} (hm : d + 1 ≤ m) :
    eulerCharBelow k X M m = eulerCharBelow k X M (d + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ, eulerCharBelow_succ]
    have hsub : Subsingleton (Cohomology M (d + 1 + r)) :=
      hasCohomologicalAmplitude_iff.mp hM (d + 1 + r) (by omega)
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, add_zero]
    exact ih (Nat.le_add_right (d + 1) r)

end EulerCharStabilization

end Scheme.Modules

end AlgebraicGeometry

/-! ### Cohomological dimension bounds and projective space sharpness -/

namespace AlgebraicGeometry.Scheme

section CoverBounds

/-- Every affine scheme has quasi-coherent cohomological dimension at most `0`. -/
theorem hasQuasicoherentCohomologicalDim_zero_of_isAffine (X : Scheme.{u}) [IsAffine X] :
    X.HasQuasicoherentCohomologicalDim 0 :=
  hasQuasicoherentCohomologicalDim_iff.mpr fun M _ ↦
    Modules.hasCohomologicalAmplitude_zero_iff.mpr (Modules.isCohomologicallyAcyclic_of_isAffine M)

/-- If a scheme `X` has affine diagonal and is covered by a nonempty finite family `s` of at most
`d + 1` affine open subsets, then `X` has quasi-coherent cohomological dimension at most `d`. -/
theorem hasQuasicoherentCohomologicalDim_of_isAffineOpen_cover {X : Scheme.{u}}
    [IsAffineHom (pullback.diagonal (terminal.from X))] {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (U : ι → X.Opens) (hU : ∀ i ∈ s, IsAffineOpen (U i)) (hcover : s.sup U = ⊤)
    {d : ℕ} (hcard : s.card ≤ d + 1) :
    X.HasQuasicoherentCohomologicalDim d :=
  hasQuasicoherentCohomologicalDim_iff.mpr fun M _ ↦
    Modules.hasCohomologicalAmplitude_iff.mpr fun q hq ↦
      Modules.subsingleton_cohomology_of_isAffineOpen_of_card_le M hs U hU hcover q
        (hcard.trans hq)

end CoverBounds

end AlgebraicGeometry.Scheme

namespace Module.Basis

open TauCeti.SymmetricAlgebra (homogeneousSubmodule negativeExponents mem_negativeExponents)

section ProjectiveSpace

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]

/-- For any commutative ring `R` and free `R`-module `M` with a finite basis indexed by `κ` of
cardinality `d + 1`, projective space `ℙ^d_R = Proj(Sym_R(M))` has quasi-coherent cohomological
dimension at most `d`. -/
theorem hasQuasicoherentCohomologicalDim_proj {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) {d : ℕ} (hd : Fintype.card κ = d + 1) :
    (Proj (homogeneousSubmodule R M)).HasQuasicoherentCohomologicalDim d := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  exact Scheme.hasQuasicoherentCohomologicalDim_iff.mpr fun F _ ↦
    Scheme.Modules.hasCohomologicalAmplitude_iff.mpr fun q hq ↦
      b.subsingleton_cohomology_proj_of_card_le F q (by omega)

/-- Sharpness of the projective-space cohomological dimension bound: over any nontrivial commutative
ring `R`, if `M` has a finite basis of cardinality `d + 2` (`d : ℕ`, so `ℙ^{d+1}_R` has dimension
`d + 1 ≥ 1`), then `Proj(Sym_R(M))` does not have quasi-coherent cohomological dimension at most
`d`, witnessed by `𝒪(-d - 2)` in degree `d + 1`. -/
theorem not_hasQuasicoherentCohomologicalDim_proj [Nontrivial R] {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) {d : ℕ} (hd : Fintype.card κ = d + 2) :
    ¬ (Proj (homogeneousSubmodule R M)).HasQuasicoherentCohomologicalDim d := by
  intro hdim
  have hsub : Subsingleton
      (Cohomology (Proj.twistingSheaf (homogeneousSubmodule R M) (-(d + 2 : ℤ))) (d + 1)) :=
    Scheme.Modules.hasCohomologicalAmplitude_iff.mp
      (Scheme.hasQuasicoherentCohomologicalDim_iff.mp hdim
        (Proj.twistingSheaf (homogeneousSubmodule R M) (-(d + 2 : ℤ))))
      (d + 1) (Nat.lt_succ_self d)
  obtain ⟨φ⟩ := b.nonempty_linearEquiv_cohomology_top_twistingSheaf (-(d + 2 : ℤ)) hd
  have hsubF : Subsingleton (negativeExponents κ (-(d + 2 : ℤ)) →₀ R) :=
    φ.symm.toEquiv.subsingleton
  have hsum_e : ∑ _ : κ, (-1 : ℤ) = -(d + 2 : ℤ) := by
    rw [Finset.sum_const, Finset.card_univ, hd]
    simp
  let e : negativeExponents κ (-(d + 2 : ℤ)) :=
    ⟨fun _ ↦ -1, mem_negativeExponents.mpr ⟨hsum_e, fun _ ↦ by omega⟩⟩
  have h10 : (Finsupp.single e (1 : R) : negativeExponents κ (-(d + 2 : ℤ)) →₀ R) =
      Finsupp.single e 0 := Subsingleton.elim _ _
  have h10' := Finsupp.ext_iff.mp h10 e
  simp only [Finsupp.single_eq_same] at h10'
  exact one_ne_zero h10'

end ProjectiveSpace

end Module.Basis

/-! ### Global section exactness and the quasi-affine Serre affineness criterion -/

namespace AlgebraicGeometry.Scheme

section ExactnessTFAE

/-- On a quasi-compact scheme `X` with affine diagonal, the following three conditions are
equivalent:
1. `X` has quasi-coherent cohomological dimension at most `0`;
2. `H¹(X, M)` vanishes for every quasi-coherent `𝒪_X`-module `M` on `X`;
3. for every short exact sequence `0 → M₁ → M₂ → M₃ → 0` of quasi-coherent `𝒪_X`-modules on `X`,
   the global-section map `Γ(X, M₂) → Γ(X, M₃)` is surjective. -/
theorem hasQuasicoherentCohomologicalDim_zero_tfae (X : Scheme.{u}) [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))] :
    List.TFAE
      [X.HasQuasicoherentCohomologicalDim 0,
       ∀ (M : X.Modules), M.IsQuasicoherent → Subsingleton (Cohomology M 1),
       ∀ (S : ShortComplex X.Modules), S.ShortExact → S.X₁.IsQuasicoherent →
         S.X₂.IsQuasicoherent → S.X₃.IsQuasicoherent → Function.Surjective ⇑(S.g.app ⊤)] := by
  tfae_have 1 → 2 := fun h M hM ↦
    have : M.IsQuasicoherent := hM
    Modules.hasCohomologicalAmplitude_iff.mp (hasQuasicoherentCohomologicalDim_iff.mp h M) 1
      Nat.one_pos
  tfae_have 2 → 3 := fun h S hS h₁ _ _ ↦ sections_surjective hS (h S.X₁ h₁)
  tfae_have 3 → 2 := by
    intro h M hM
    obtain ⟨I, ι, hI, hmono, hIacyc⟩ := M.exists_mono_isQuasicoherent_subsingleton_cohomology
    let S : ShortComplex X.Modules := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      .mk' (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)) hmono inferInstance
    exact Modules.subsingleton_cohomology_one_X₁_of_surjective_sections hS (hIacyc 0)
      (h S hS hM hI inferInstance)
  tfae_have 2 → 1 := by
    intro h
    rw [hasQuasicoherentCohomologicalDim_iff]
    suffices h_all : ∀ n : ℕ, ∀ (M : X.Modules), M.IsQuasicoherent →
        Subsingleton (Cohomology M (n + 1)) from
      fun M hM ↦ Modules.hasCohomologicalAmplitude_zero_iff.mpr
        (Modules.isCohomologicallyAcyclic_iff.mpr fun n ↦ h_all n M hM)
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      intro M hM
      obtain ⟨I, ι, hI, hmono, hIacyc⟩ := M.exists_mono_isQuasicoherent_subsingleton_cohomology
      let S : ShortComplex X.Modules := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
      have hS : S.ShortExact :=
        .mk' (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)) hmono inferInstance
      have hQ_sub : Subsingleton (Cohomology S.X₃ (n + 1)) := ih S.X₃ inferInstance
      exact (Modules.cohomologySuccAddEquivOfAcyclic hS
        (Modules.isCohomologicallyAcyclic_iff.mpr hIacyc) n).symm.toEquiv.subsingleton
  tfae_finish

end ExactnessTFAE

section QuasiAffineSerre

private lemma isAffine_of_isQuasiAffine_of_surjective_sections (X : Scheme.{u}) [X.IsQuasiAffine]
    (hc : ∀ (S : ShortComplex X.Modules), S.ShortExact → S.X₁.IsQuasicoherent →
      S.X₂.IsQuasicoherent → S.X₃.IsQuasicoherent → Function.Surjective ⇑(S.g.app ⊤)) :
    IsAffine X := by
  classical
  have hcov : (⊤ : Set X) ⊆
      ⋃ i : { r : Γ(X, ⊤) // IsAffineOpen (X.basicOpen r) }, (X.basicOpen i.1 : Set X) := by
    intro x _
    obtain ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hxr, -⟩ :=
      (IsQuasiAffine.isBasis_basicOpen X).exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, hxr⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i : { r : Γ(X, ⊤) // IsAffineOpen (X.basicOpen r) } ↦ (X.basicOpen i.1 : Set X))
    (fun i ↦ (X.basicOpen i.1).isOpen) hcov
  let r : s → Γ(X, ⊤) := fun j ↦ j.1.1
  have hr_aff (j : s) : IsAffineOpen (X.basicOpen (r j)) := j.1.2
  have hr_cov : ∀ x : X, ∃ j : s, x ∈ X.basicOpen (r j) := by
    intro x
    obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨i, his⟩, hxi⟩
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have : HasFiniteBiproducts X.Modules := .of_hasFiniteProducts
  let F : s → X.Modules := fun _ ↦ O
  let Φ : ⨁ F ⟶ O := biproduct.desc fun j ↦ Modules.globalSectionsSmul O (r j)
  have hLocSurj :
      Sheaf.IsLocallySurjective ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).map Φ) := by
    constructor
    intro U y x hxU
    obtain ⟨j, hxj⟩ := hr_cov x
    let V : X.Opens := U ⊓ X.basicOpen (r j)
    have hxV : x ∈ V := ⟨hxU, hxj⟩
    have hu_bo : IsUnit (X.presheaf.map (X.basicOpen (r j)).leTop.op (r j)) :=
      RingedSpace.isUnit_res_basicOpen X.toRingedSpace (r j)
    have hu_V : IsUnit (X.presheaf.map V.leTop.op (r j)) := by
      have hcomp : X.presheaf.map V.leTop.op (r j) =
          X.presheaf.map (homOfLE inf_le_right).op
            (X.presheaf.map (X.basicOpen (r j)).leTop.op (r j)) := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl
      rw [hcomp]
      exact hu_bo.map (X.presheaf.map (homOfLE inf_le_right).op).hom
    obtain ⟨u, hu⟩ := hu_V
    let yV : Γ(O, V) := O.presheaf.map (homOfLE inf_le_left).op (show Γ(O, U) from y)
    let z : Γ(O, V) := ((u⁻¹ : Γ(X, V)ˣ) : Γ(X, V)) • yV
    refine ⟨V, homOfLE inf_le_left, ⟨(biproduct.ι F j).app V z, ?_⟩, hxV⟩
    have hcomp := congrArg (fun ψ : O ⟶ O ↦ ψ.app V z)
      (biproduct.ι_desc (fun k : s ↦ Modules.globalSectionsSmul O (r k)) j)
    change Φ.app V ((biproduct.ι F j).app V z) = yV
    rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app]
    refine hcomp.trans ?_
    dsimp only [z]
    rw [Modules.globalSectionsSmul_app, Modules.smul_apply, ← hu, smul_smul, Units.mul_inv,
      one_smul]
  have hEpi : Epi Φ :=
    (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).epi_of_epi_map
      (Sheaf.epi_of_isLocallySurjective _)
  let S : ShortComplex X.Modules := ShortComplex.mk (kernel.ι Φ) Φ (kernel.condition Φ)
  have hS : S.ShortExact :=
    .mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel Φ)) inferInstance hEpi
  have hFO : ∀ j : s, (F j).IsQuasicoherent := fun _ ↦ inferInstance
  have hQC₂ : (⨁ F).IsQuasicoherent :=
    isQuasicoherent_of_isColimit (K := Discrete.functor F)
      (fun j ↦ hFO j.as) (biproduct.isColimit F)
  have hQC₃ : O.IsQuasicoherent := inferInstance
  have hQC₁ : (kernel Φ).IsQuasicoherent := inferInstance
  let fromR : Γ(X, ⊤) →+ Γ(O, ⊤) := { toFun x := x, map_zero' := rfl, map_add' _ _ := rfl }
  let toR : Γ(O, ⊤) →+ Γ(X, ⊤) := { toFun x := x, map_zero' := rfl, map_add' _ _ := rfl }
  obtain ⟨w, hw⟩ := hc S hS hQC₁ hQC₂ hQC₃ (fromR 1)
  have hΦ_sum : Φ = ∑ j : s, biproduct.π F j ≫ Modules.globalSectionsSmul O (r j) := by
    conv_lhs => rw [← Category.id_comp Φ, ← biproduct.total]
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Category.assoc, biproduct.ι_desc]
  let g : s → Γ(O, ⊤) := fun j ↦ (biproduct.π F j).app ⊤ w
  have happ : ∀ t : Finset s,
      (∑ j ∈ t, biproduct.π F j ≫ Modules.globalSectionsSmul O (r j)).app ⊤ w =
        ∑ j ∈ t, (Modules.globalSectionsSmul O (r j)).app ⊤ (g j) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      have hadd {M N : X.Modules} (φ₁ φ₂ : M ⟶ N) (x : Γ(M, ⊤)) :
          (φ₁ + φ₂).app ⊤ x = φ₁.app ⊤ x + φ₂.app ⊤ x := rfl
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih,
        Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hspan : Ideal.span (Set.range r) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hw' : ∑ j : s, (Modules.globalSectionsSmul O (r j)).app ⊤ (g j) = fromR 1 := by
      rw [← happ Finset.univ, ← hΦ_sum]
      exact hw
    have hsum : ∑ j : s, r j * toR (g j) = (1 : Γ(X, ⊤)) := by
      have h1 : toR (fromR 1) = (1 : Γ(X, ⊤)) := rfl
      rw [← h1, ← hw', map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsm : toR ((Modules.globalSectionsSmul O (r j)).app ⊤ (g j)) =
          X.presheaf.map (⊤ : X.Opens).leTop.op (r j) * toR (g j) := by
        rw [Modules.globalSectionsSmul_app, Modules.smul_apply]
        rfl
      rw [hsm, Subsingleton.elim (⊤ : X.Opens).leTop.op (𝟙 _), X.presheaf.map_id,
        CommRingCat.id_apply]
    rw [← hsum]
    exact sum_mem fun j _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  exact isAffine_of_isAffineOpen_basicOpen (Set.range r) hspan
    (by rintro _ ⟨j, rfl⟩; exact hr_aff j)

/-- **Quasi-Affine Serre Affineness Criterion.** For any quasi-affine scheme `X`, the following four
conditions are equivalent:
1. `X` is affine;
2. `X` has quasi-coherent cohomological dimension at most `0`;
3. `H¹(X, M)` vanishes for every quasi-coherent `𝒪_X`-module `M` on `X`;
4. for every short exact sequence `0 → M₁ → M₂ → M₃ → 0` of quasi-coherent `𝒪_X`-modules on `X`,
   the global-section map `Γ(X, M₂) → Γ(X, M₃)` is surjective. -/
theorem isAffine_tfae_of_isQuasiAffine (X : Scheme.{u}) [X.IsQuasiAffine] :
    List.TFAE
      [IsAffine X,
       X.HasQuasicoherentCohomologicalDim 0,
       ∀ (M : X.Modules), M.IsQuasicoherent → Subsingleton (Cohomology M 1),
       ∀ (S : ShortComplex X.Modules), S.ShortExact → S.X₁.IsQuasicoherent →
         S.X₂.IsQuasicoherent → S.X₃.IsQuasicoherent → Function.Surjective ⇑(S.g.app ⊤)] := by
  have htfae := hasQuasicoherentCohomologicalDim_zero_tfae X
  tfae_have 1 → 2 := fun _ ↦ hasQuasicoherentCohomologicalDim_zero_of_isAffine X
  tfae_have 2 → 3 := (htfae.out 1 2).mp
  tfae_have 3 → 4 := (htfae.out 2 3).mp
  tfae_have 4 → 1 := isAffine_of_isQuasiAffine_of_surjective_sections X
  tfae_finish

/-- A quasi-affine scheme is affine if and only if it has quasi-coherent cohomological dimension at
most `0`. -/
theorem isAffine_iff_hasQuasicoherentCohomologicalDim_zero (X : Scheme.{u}) [X.IsQuasiAffine] :
    IsAffine X ↔ X.HasQuasicoherentCohomologicalDim 0 :=
  (isAffine_tfae_of_isQuasiAffine X).out 1 2

end QuasiAffineSerre

/-! ### Explicit positive and negative quasi-affine witnesses over `ℚ` -/

section RationalWitnesses

private lemma isWeaklyRegular_mvPolynomial_fin_two_rat :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) ℚ)
      [MvPolynomial.X (R := ℚ) (0 : Fin 2), MvPolynomial.X 1] := by
  let P := MvPolynomial (Fin 2) ℚ
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨MvPolynomial.isRegular_X.isSMulRegular, ?_⟩
  have hideal : (MvPolynomial.X (0 : Fin 2) : P) • (⊤ : Ideal P) =
      Ideal.span {MvPolynomial.X (0 : Fin 2)} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  rw [(Submodule.quotEquivOfEq _ _ hideal).isSMulRegular_congr,
    isSMulRegular_quotient_iff_mem_of_smul_mem]
  have hprime : (Ideal.span {MvPolynomial.X (0 : Fin 2)} : Ideal P).IsPrime := by
    simpa only [Set.image_singleton] using
      MvPolynomial.span_X_image_isPrime (R := ℚ) ({0} : Set (Fin 2))
  have hout : (MvPolynomial.X (1 : Fin 2) : P) ∉
      (Ideal.span {MvPolynomial.X (0 : Fin 2)} : Ideal P) := by
    rw [← Set.image_singleton, MvPolynomial.span_X_image_eq_ker_aeval_ite_mem, RingHom.mem_ker]
    simp
  exact fun f hf ↦ (hprime.mul_mem_iff_mem_or_mem.mp hf).resolve_left hout

private lemma comap_eval_one_zero_ne_zero_one :
    (PrimeSpectrum.comap (MvPolynomial.eval ![1, 0]) (default : PrimeSpectrum ℚ) :
        Spec (.of (MvPolynomial (Fin 2) ℚ))) ≠
      PrimeSpectrum.comap (MvPolynomial.eval ![0, 1]) (default : PrimeSpectrum ℚ) := by
  let q0 : PrimeSpectrum ℚ := default
  intro h
  have hp := congrArg PrimeSpectrum.asIdeal h
  have hx1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∈
      (PrimeSpectrum.comap (MvPolynomial.eval ![0, 1]) q0).asIdeal := by
    change MvPolynomial.eval ![0, 1] (MvPolynomial.X 0) ∈ q0.asIdeal
    rw [MvPolynomial.eval_X]
    exact q0.asIdeal.zero_mem
  rw [← hp] at hx1
  change MvPolynomial.eval ![1, 0] (MvPolynomial.X 0) ∈ q0.asIdeal at hx1
  rw [MvPolynomial.eval_X] at hx1
  exact q0.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx1 isUnit_one)

/-- The punctured affine plane `𝔸²_ℚ \ {0}` has at least two distinct points. -/
instance nontrivial_puncturedAffinePlane_rat :
    Nontrivial (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).toScheme := by
  let U := TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)
  let q0 : PrimeSpectrum ℚ := default
  let p0 : Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
    PrimeSpectrum.comap (MvPolynomial.eval ![1, 0]) q0
  let p1 : Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
    PrimeSpectrum.comap (MvPolynomial.eval ![0, 1]) q0
  have hp0 : p0 ∈ U :=
    (TauCeti.mem_puncturedAffineSpaceOpens_iff ℚ (Fin 2) p0).mpr fun h ↦
      q0.isPrime.ne_top <| Ideal.eq_top_of_isUnit_mem _
        (by simpa [MvPolynomial.eval_X] using (show MvPolynomial.eval ![1, 0] (MvPolynomial.X 0) ∈
          q0.asIdeal from h ⟨0, rfl⟩)) isUnit_one
  have hp1 : p1 ∈ U :=
    (TauCeti.mem_puncturedAffineSpaceOpens_iff ℚ (Fin 2) p1).mpr fun h ↦
      q0.isPrime.ne_top <| Ideal.eq_top_of_isUnit_mem _
        (by simpa [MvPolynomial.eval_X] using (show MvPolynomial.eval ![0, 1] (MvPolynomial.X 1) ∈
          q0.asIdeal from h ⟨1, rfl⟩)) isUnit_one
  exact ⟨⟨⟨p0, hp0⟩, ⟨p1, hp1⟩, fun h ↦
    comap_eval_one_zero_ne_zero_one (congrArg Subtype.val h)⟩⟩

/-- The affine plane `𝔸²_ℚ = Spec ℚ[X₀, X₁]` has at least two distinct points. -/
instance nontrivial_affinePlane_rat :
    Nontrivial (Spec (.of (MvPolynomial (Fin 2) ℚ))) :=
  ⟨⟨_, _, comap_eval_one_zero_ne_zero_one⟩⟩

/-- Positive witness over `ℚ`: the affine plane `𝔸²_ℚ = Spec ℚ[X₀, X₁]` is quasi-affine, affine,
and has quasi-coherent cohomological dimension at most `0`. -/
theorem hasQuasicoherentCohomologicalDim_zero_affinePlane_rat :
    (Spec (.of (MvPolynomial (Fin 2) ℚ))).IsQuasiAffine ∧
      IsAffine (Spec (.of (MvPolynomial (Fin 2) ℚ))) ∧
      (Spec (.of (MvPolynomial (Fin 2) ℚ))).HasQuasicoherentCohomologicalDim 0 :=
  ⟨inferInstance, inferInstance,
    hasQuasicoherentCohomologicalDim_zero_of_isAffine (Spec (.of (MvPolynomial (Fin 2) ℚ)))⟩

/-- The punctured affine plane `𝔸²_ℚ \ {0}` is quasi-affine (being a quasi-compact open subscheme
of `Spec ℚ[X₀, X₁]` covered by `D(X₀)` and `D(X₁)`). -/
instance isQuasiAffine_puncturedAffinePlane_rat :
    (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).toScheme.IsQuasiAffine := by
  let U := TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)
  have hU_eq : U =
      (PrimeSpectrum.basicOpen (MvPolynomial.X 0) ⊔
        PrimeSpectrum.basicOpen (MvPolynomial.X 1) :
          (Spec (.of (MvPolynomial (Fin 2) ℚ))).Opens) :=
    Opens.ext <| Set.ext fun (p : PrimeSpectrum (MvPolynomial (Fin 2) ℚ)) ↦
      (TauCeti.mem_puncturedAffineSpaceOpens_iff ℚ (Fin 2) p).trans <| by
        refine Iff.trans ?_ Opens.mem_sup.symm
        constructor
        · intro hp
          by_contra! h
          exact hp fun x hx ↦ by
            rcases hx with ⟨i, rfl⟩
            fin_cases i
            · exact (PrimeSpectrum.mem_basicOpen _ p).not_left.mp h.1
            · exact (PrimeSpectrum.mem_basicOpen _ p).not_left.mp h.2
        · rintro (h0 | h1) hp
          · exact (PrimeSpectrum.mem_basicOpen _ p).mp h0 (hp ⟨0, rfl⟩)
          · exact (PrimeSpectrum.mem_basicOpen _ p).mp h1 (hp ⟨1, rfl⟩)
  have hrange : Set.range U.ι =
      (PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) :
          Set (PrimeSpectrum (MvPolynomial (Fin 2) ℚ))) ∪
        (PrimeSpectrum.basicOpen (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) :
          Set (PrimeSpectrum (MvPolynomial (Fin 2) ℚ))) :=
    (Scheme.Opens.range_ι U).trans (congrArg SetLike.coe hU_eq)
  have hcomp : IsCompact (Set.range U.ι) := hrange ▸
    (PrimeSpectrum.isCompact_basicOpen (MvPolynomial.X 0)).union
      (PrimeSpectrum.isCompact_basicOpen (MvPolynomial.X 1))
  have : CompactSpace (Set.range U.ι) := isCompact_iff_compactSpace.mp hcomp
  have : CompactSpace U.toScheme :=
    U.ι.isOpenEmbedding.isEmbedding.toHomeomorph.symm.compactSpace
  exact IsQuasiAffine.of_isImmersion U.ι

/-- By algebraic Hartogs extension across the codimension-`2` origin `(X₀, X₁)`, the punctured
affine plane `𝔸²_ℚ \ {0}` is not affine. -/
theorem not_isAffine_puncturedAffinePlane_rat :
    ¬ IsAffine (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).toScheme := by
  intro hAff
  let U := TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)
  have hbij_toOpen : Function.Bijective
      (AlgebraicGeometry.StructureSheaf.toOpenₗ (MvPolynomial (Fin 2) ℚ)
        (MvPolynomial (Fin 2) ℚ) U) :=
    TauCeti.AlgebraicGeometry.StructureSheaf.toOpenₗ_bijective_of_isWeaklyRegular
      isWeaklyRegular_mvPolynomial_fin_two_rat
      (fun p hp ↦ (TauCeti.mem_puncturedAffineSpaceOpens_iff ℚ (Fin 2) p).mpr fun h0 ↦
        (PrimeSpectrum.mem_basicOpen _ p).mp hp (h0 ⟨0, rfl⟩))
      (fun p hp ↦ (TauCeti.mem_puncturedAffineSpaceOpens_iff ℚ (Fin 2) p).mpr fun h1 ↦
        (PrimeSpectrum.mem_basicOpen _ p).mp hp (h1 ⟨1, rfl⟩))
  have hbij_res : Function.Bijective
      ((Spec (.of (MvPolynomial (Fin 2) ℚ))).presheaf.map U.leTop.op) :=
    (TauCeti.AlgebraicGeometry.Spec.presheaf_map_leTop_bijective_iff U).mpr hbij_toOpen
  have : IsIso U.ι.appTop := by
    rw [ConcreteCategory.isIso_iff_bijective, Scheme.Opens.ι_appTop]
    exact (ConcreteCategory.bijective_of_isIso U.topIso.inv).comp hbij_res
  have : IsIso U.ι := by
    rw [← MorphismProperty.isomorphisms.iff,
      MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
        (arrowIsoSpecΓOfIsAffine U.ι),
      MorphismProperty.isomorphisms.iff]
    exact inferInstanceAs (IsIso (Spec.map U.ι.appTop))
  let q0 : PrimeSpectrum ℚ := default
  let p_orig : Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
    PrimeSpectrum.comap (MvPolynomial.eval 0) q0
  obtain ⟨u, hu⟩ :=
    ((ConcreteCategory.bijective_of_isIso U.ι.base).2 : Function.Surjective U.ι) p_orig
  have hmem := (TauCeti.mem_puncturedAffineSpaceOpens_iff ℚ (Fin 2) p_orig).mp (hu ▸ u.2)
  exact hmem fun x hx ↦ by
    rcases hx with ⟨i, rfl⟩
    change MvPolynomial.eval 0 (MvPolynomial.X i) ∈ q0.asIdeal
    rw [MvPolynomial.eval_X, Pi.zero_apply]
    exact q0.asIdeal.zero_mem

/-- Negative witness over `ℚ`: the punctured affine plane `𝔸²_ℚ \ {0}` is quasi-affine, is not
affine, and does not have quasi-coherent cohomological dimension at most `0`. -/
theorem not_hasQuasicoherentCohomologicalDim_zero_puncturedAffinePlane_rat :
    ¬ (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).toScheme.HasQuasicoherentCohomologicalDim 0 :=
  fun hdim ↦ not_isAffine_puncturedAffinePlane_rat
    ((isAffine_iff_hasQuasicoherentCohomologicalDim_zero _).mpr hdim)

/-- Non-vacuity witness: there exists a nontrivial quasi-affine scheme (`𝔸²_ℚ`) that is affine and
has quasi-coherent cohomological dimension at most `0`. -/
theorem exists_isQuasiAffine_hasQuasicoherentCohomologicalDim_zero :
    ∃ X : Scheme.{0}, Nontrivial X ∧ X.IsQuasiAffine ∧ IsAffine X ∧
      X.HasQuasicoherentCohomologicalDim 0 :=
  ⟨Spec (.of (MvPolynomial (Fin 2) ℚ)), inferInstance, inferInstance, inferInstance,
    hasQuasicoherentCohomologicalDim_zero_of_isAffine _⟩

/-- Non-tautology witness: there exists a nontrivial quasi-affine scheme (`𝔸²_ℚ \ {0}`) that is
neither affine nor of quasi-coherent cohomological dimension at most `0`. -/
theorem exists_isQuasiAffine_not_hasQuasicoherentCohomologicalDim_zero :
    ∃ X : Scheme.{0}, Nontrivial X ∧ X.IsQuasiAffine ∧ ¬ IsAffine X ∧
      ¬ X.HasQuasicoherentCohomologicalDim 0 :=
  ⟨(TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).toScheme, inferInstance, inferInstance,
    not_isAffine_puncturedAffinePlane_rat,
    not_hasQuasicoherentCohomologicalDim_zero_puncturedAffinePlane_rat⟩

end RationalWitnesses

end AlgebraicGeometry.Scheme

end

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cobordism.TopologicalFieldTheory.DijkgraafWitten
public import PaperLib.AlgebraicTopology.Cobordism.TopologicalFieldTheory.FrobeniusAlgebra

import Mathlib.FieldTheory.Finite.Basic

/-!
# Finite-Field Group-Algebra Frobenius Coalgebras and Sphere-Counting 2D TQFTs

This module constructs the scaled Frobenius coalgebra structure on a finite-group algebra `R[G]`
for any unit `c ∈ Rˣ` and uses it to study closed two-dimensional topological field theory (2D TQFT)
partition functions over finite fields in modular characteristic, proved unconditionally under
standard Lean axioms (following Kock, *Frobenius Algebras and 2D Topological Quantum Field
Theories*, §§1.4 and 2.2):

- **Multiplicative closed-surface invariants for disconnected surfaces**
  (`PaperLib.Coalgebra.closedSurfaceMultisetScalar`): extending `Coalgebra.surfaceScalar`
  multiplicatively over multisets of component genera, with empty-manifold normalization,
  disjoint-union multiplicativity, pure-sphere power evaluation, and vanishing whenever a Frobenius
  coalgebra has trivial Euler element and the surface has a component of positive genus.
- **Scaled identity trace and Frobenius coalgebra on `R[G]`**
  (`PaperLib.MonoidAlgebra.scaledIdentityTrace`,
  `PaperLib.MonoidAlgebra.scaledFrobeniusCoalgebra`,
  `PaperLib.MonoidAlgebra.isFrobenius_scaledFrobeniusCoalgebra`,
  `PaperLib.MonoidAlgebra.isCocomm_scaledFrobeniusCoalgebra`): for any commutative semiring `R`,
  finite group `G`, and unit `c ∈ Rˣ`, the scaled trace `ε_c(x) = c * x.coeff 1` and
  comultiplication `Δ_c(x) = ∑ g : G, (x * single g 1) ⊗ₜ[R] single g⁻¹ c⁻¹` form a Frobenius
  coalgebra (cocommutative when `G` is abelian) whose Euler element is `(|G| * c⁻¹) • 1` and whose
  closed-surface scalar is `Z_c(Σ_g) = c * (|G| * c⁻¹) ^ g`.
- **Modular vanishing and prime-field sphere separation**
  (`PaperLib.MonoidAlgebra.eulerElem_scaledFrobeniusCoalgebra_of_card_eq_zero`,
  `PaperLib.MonoidAlgebra.surfaceScalar_scaledFrobeniusCoalgebra_eq_zero_of_pos`,
  `PaperLib.MonoidAlgebra.closedSurfaceMultisetScalar_zmod_sphere_injOn`): when `|G| = 0` in `R`,
  the Euler element vanishes identically, so every surface with a component of genus `≥ 1` evaluates
  to `0` while `m` disjoint `2`-spheres evaluate to `c ^ m`. Over `𝔽_p[C_p]` with a primitive root
  `c ∈ 𝔽_pˣ`, this yields a commutative Frobenius algebra distinguishing `1, ..., p - 1` disjoint
  `2`-spheres and vanishing on every higher-genus surface.
- **Concrete `𝔽₃₁[C₃₁]` TQFT witness and sharpness contrasts**
  (`PaperLib.MonoidAlgebra.f31CyclicFrobenius_distinguishes_thirty_spheres`,
  `PaperLib.MonoidAlgebra.f31CyclicFrobenius_unit_fails_to_distinguish_spheres`,
  `PaperLib.MonoidAlgebra.f31CyclicFrobenius_thirtyOne_spheres_eq_one_sphere`): specializing to
  `p = 31` and the primitive root `3 ∈ 𝔽₃₁ˣ` of multiplicative order `30`, together with negative
  contrasts showing that scaling by `c = 1` fails to separate spheres and that `30` is sharp because
  `3 ^ 31 = 3 ^ 1` in `𝔽₃₁`.

## Main definitions

- `PaperLib.Coalgebra.closedSurfaceMultisetScalar`: multiplicative closed-surface partition scalar
  for disconnected oriented surfaces.
- `PaperLib.MonoidAlgebra.scaledIdentityTrace`: scaled identity-coefficient trace on `R[G]`.
- `PaperLib.MonoidAlgebra.scaledFrobeniusComul`,
  `PaperLib.MonoidAlgebra.scaledFrobeniusCoalgebra`: scaled Frobenius comultiplication and
  coalgebra structure on a finite-group algebra `R[G]`.
- `PaperLib.MonoidAlgebra.f31PrimitiveRoot`: the primitive root `3 ∈ (ZMod 31)ˣ` of order `30`.

## Main results

- `PaperLib.Coalgebra.closedSurfaceMultisetScalar_add`,
  `PaperLib.Coalgebra.closedSurfaceMultisetScalar_replicate_zero`,
  `PaperLib.Coalgebra.closedSurfaceMultisetScalar_eq_zero_of_exists_pos`: multiplicativity, sphere
  power evaluation, and vanishing under trivial Euler element.
- `PaperLib.MonoidAlgebra.isSymmetricFrobeniusFunctional_scaledIdentityTrace`,
  `PaperLib.MonoidAlgebra.not_isFrobeniusFunctional_scaledIdentityTrace_zero`: Frobenius
  nondegeneracy for units and degeneracy contrast at `c = 0`.
- `PaperLib.MonoidAlgebra.isFrobenius_scaledFrobeniusCoalgebra`,
  `PaperLib.MonoidAlgebra.isCocomm_scaledFrobeniusCoalgebra`,
  `PaperLib.MonoidAlgebra.eulerElem_scaledFrobeniusCoalgebra`,
  `PaperLib.MonoidAlgebra.surfaceScalar_scaledFrobeniusCoalgebra`: scaled Frobenius coalgebra
  laws and explicit Euler element and surface-scalar formulas.
- `PaperLib.MonoidAlgebra.closedSurfaceMultisetScalar_zmod_sphere_injOn`,
  `PaperLib.MonoidAlgebra.exists_zmod_cyclicFrobenius_distinguishes_spheres`,
  `PaperLib.MonoidAlgebra.f31CyclicFrobenius_distinguishes_thirty_spheres`,
  `PaperLib.MonoidAlgebra.f31CyclicFrobenius_unit_fails_to_distinguish_spheres`,
  `PaperLib.MonoidAlgebra.f31CyclicFrobenius_thirtyOne_spheres_eq_one_sphere`: prime-field sphere
  separation, concrete `𝔽₃₁[C₃₁]` Frobenius algebra distinguishing `1, ..., 30` disjoint
  `2`-spheres while annihilating all surfaces with a component of genus `≥ 1`, and sharpness
  contrasts.

## References

- Joachim Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, London Mathematical
  Society Student Texts **59**, Cambridge University Press, 2004, §§1.4 and 2.2,
  ISBN 0-521-83267-5.
- [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics
  **189**, Springer New York, NY, Section 16, doi:10.1007/978-1-4612-0525-8.

## Tags

Frobenius algebra, topological quantum field theory, group algebra, finite field, sphere counting
-/

public section

open scoped TensorProduct

/-! ### Part 1: Multiplicative partition scalars for disconnected closed surfaces -/

section DisconnectedSurfaceWrapper

open _root_.Coalgebra

namespace PaperLib.Coalgebra

section DisconnectedSurface

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A]

/-- The closed-surface 2D TQFT partition scalar assigned to a disjoint union of closed connected
oriented surfaces whose genera are given by the multiset `components`, defined multiplicatively by
$\prod_{g \in \mathrm{components}} Z_{R,A}(g)$. -/
@[expose] def closedSurfaceMultisetScalar (components : Multiset ℕ) : R :=
  (components.map (surfaceScalar R A)).prod

/-- Definitional unfolding of `PaperLib.Coalgebra.closedSurfaceMultisetScalar`. -/
theorem closedSurfaceMultisetScalar_def (components : Multiset ℕ) :
    closedSurfaceMultisetScalar R A components = (components.map (surfaceScalar R A)).prod :=
  rfl

/-- The empty closed surface evaluates to `1`. -/
@[simp, grind =]
theorem closedSurfaceMultisetScalar_zero :
    closedSurfaceMultisetScalar R A 0 = 1 := by
  simp [closedSurfaceMultisetScalar_def]

/-- A single connected surface of genus `g` evaluates to `surfaceScalar R A g`. -/
@[simp, grind =]
theorem closedSurfaceMultisetScalar_singleton (g : ℕ) :
    closedSurfaceMultisetScalar R A {g} = surfaceScalar R A g := by
  simp [closedSurfaceMultisetScalar_def]

/-- Disjoint union of closed surfaces multiplies their partition scalars. -/
@[simp, grind =]
theorem closedSurfaceMultisetScalar_add (s t : Multiset ℕ) :
    closedSurfaceMultisetScalar R A (s + t) =
      closedSurfaceMultisetScalar R A s * closedSurfaceMultisetScalar R A t := by
  simp [closedSurfaceMultisetScalar_def]

/-- The disjoint union of `m` copies of a genus-`g` surface evaluates to `surfaceScalar R A g ^ m`.
-/
@[simp, grind =]
theorem closedSurfaceMultisetScalar_replicate (m g : ℕ) :
    closedSurfaceMultisetScalar R A (Multiset.replicate m g) = surfaceScalar R A g ^ m := by
  simp [closedSurfaceMultisetScalar_def]

/-- The disjoint union of `m` two-spheres evaluates to `(Coalgebra.counit (1 : A)) ^ m`. -/
theorem closedSurfaceMultisetScalar_replicate_zero (m : ℕ) :
    closedSurfaceMultisetScalar R A (Multiset.replicate m 0) =
      (counit (R := R) (1 : A)) ^ m := by
  simp [surfaceScalar_zero]

/-- If a closed surface has a connected component whose partition scalar vanishes, then the total
partition scalar vanishes. -/
theorem closedSurfaceMultisetScalar_eq_zero_of_exists_mem {components : Multiset ℕ}
    (h : ∃ g ∈ components, surfaceScalar R A g = 0) :
    closedSurfaceMultisetScalar R A components = 0 := by
  rcases h with ⟨g, hg, hzg⟩
  refine Multiset.prod_eq_zero ?_
  exact Multiset.mem_map.mpr ⟨g, hg, hzg⟩

end DisconnectedSurface

section TrivialEuler

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Coalgebra R A]
  [IsFrobenius R A]

/-- In a Frobenius coalgebra with `eulerElem R A = 0`, every connected closed surface of positive
genus has vanishing partition scalar. -/
theorem surfaceScalar_eq_zero_of_eulerElem_eq_zero {g : ℕ} (hg : 1 ≤ g)
    (he : eulerElem R A = 0) : surfaceScalar R A g = 0 := by
  rw [surfaceScalar_eq_counit_eulerElem_pow, he, zero_pow (Nat.one_le_iff_ne_zero.mp hg), map_zero]

/-- In a Frobenius coalgebra with `eulerElem R A = 0`, every closed surface having at least one
connected component of genus `≥ 1` has vanishing partition scalar. -/
theorem closedSurfaceMultisetScalar_eq_zero_of_exists_pos {components : Multiset ℕ}
    (h : ∃ g ∈ components, 1 ≤ g) (he : eulerElem R A = 0) :
    closedSurfaceMultisetScalar R A components = 0 := by
  rcases h with ⟨g, hg, hpos⟩
  exact closedSurfaceMultisetScalar_eq_zero_of_exists_mem R A
    ⟨g, hg, surfaceScalar_eq_zero_of_eulerElem_eq_zero hpos he⟩

end TrivialEuler

end PaperLib.Coalgebra

end DisconnectedSurfaceWrapper

/-! ### Part 2: Scaled identity trace and Frobenius coalgebra structure on `R[G]` -/

section ScaledTraceWrapper

open _root_.MonoidAlgebra
open PaperLib

namespace PaperLib.MonoidAlgebra

section ScaledTrace

/-- The `c`-scaled identity-coefficient trace `ε_c = c • τ_{R,G} : R[G] →ₗ[R] R`,
sending `∑ g, r_g e_g` to `c * r_1`. -/
@[expose] noncomputable def scaledIdentityTrace (R G : Type*) [CommSemiring R] [One G] (c : R) :
    MonoidAlgebra R G →ₗ[R] R :=
  c • identityTrace R G

variable {R G : Type*} [CommSemiring R] [One G]

/-- Definitional unfolding of `PaperLib.MonoidAlgebra.scaledIdentityTrace`. -/
theorem scaledIdentityTrace_def (c : R) :
    scaledIdentityTrace R G c = c • identityTrace R G :=
  rfl

/-- Applying `PaperLib.MonoidAlgebra.scaledIdentityTrace R G c` evaluates to `c * x.coeff 1`. -/
@[grind =]
theorem scaledIdentityTrace_apply (c : R) (x : MonoidAlgebra R G) :
    scaledIdentityTrace R G c x = c * x.coeff 1 :=
  rfl

/-- Evaluating `PaperLib.MonoidAlgebra.scaledIdentityTrace R G c` at the algebra unit `1` yields
`c`. -/
@[simp, grind =]
theorem scaledIdentityTrace_one (c : R) : scaledIdentityTrace R G c 1 = c := by
  simp [scaledIdentityTrace_apply]

/-- Evaluating `PaperLib.MonoidAlgebra.scaledIdentityTrace R G c` on `single g r` when `g = 1`
recovers `c * r`. -/
theorem scaledIdentityTrace_single_of_eq_one {g : G} (hg : g = 1) (c r : R) :
    scaledIdentityTrace R G c (single g r) = c * r := by
  subst hg
  simp [scaledIdentityTrace_apply]

/-- Evaluating `PaperLib.MonoidAlgebra.scaledIdentityTrace R G c` on `single g r` when `g ≠ 1`
yields `0`. -/
theorem scaledIdentityTrace_single_of_ne_one {g : G} (hg : g ≠ 1) (c r : R) :
    scaledIdentityTrace R G c (single g r) = 0 := by
  rw [scaledIdentityTrace_def, LinearMap.smul_apply, identityTrace_single_of_ne_one hg, smul_zero]

/-- Kronecker delta formula for `PaperLib.MonoidAlgebra.scaledIdentityTrace` on `single g r`. -/
@[simp]
theorem scaledIdentityTrace_single [DecidableEq G] (c : R) (g : G) (r : R) :
    scaledIdentityTrace R G c (single g r) = if g = 1 then c * r else 0 := by
  by_cases hg : g = 1
  · simp [hg, scaledIdentityTrace_single_of_eq_one]
  · simp [hg, scaledIdentityTrace_single_of_ne_one hg]

end ScaledTrace

section ScaledTraceGroup

variable {R G : Type*} [CommSemiring R] [Group G]

/-- Cyclic symmetry $\varepsilon_c(xy) = \varepsilon_c(yx)$ of `scaledIdentityTrace`. -/
theorem scaledIdentityTrace_mul_comm (c : R) (x y : MonoidAlgebra R G) :
    scaledIdentityTrace R G c (x * y) = scaledIdentityTrace R G c (y * x) := by
  rw [scaledIdentityTrace_def, LinearMap.smul_apply, LinearMap.smul_apply,
    identityTrace_mul_comm]

/-- For any unit `c : R`, `scaledIdentityTrace R G c` is a Frobenius functional on `R[G]`. -/
theorem isFrobeniusFunctional_scaledIdentityTrace {c : R} (hc : IsUnit c) :
    (scaledIdentityTrace R G c).IsFrobeniusFunctional := by
  rcases hc with ⟨u, rfl⟩
  refine LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · refine isFrobeniusFunctional_identityTrace.eq_zero_of_forall_left fun y ↦ ?_
    have h := congrArg (fun r : R ↦ (↑u⁻¹ : R) * r) (ha y)
    simpa [scaledIdentityTrace_apply, ← mul_assoc] using h
  · refine isFrobeniusFunctional_identityTrace.eq_zero_of_forall_right fun x ↦ ?_
    have h := congrArg (fun r : R ↦ (↑u⁻¹ : R) * r) (hb x)
    simpa [scaledIdentityTrace_apply, ← mul_assoc] using h

/-- For any unit `c : R`, `scaledIdentityTrace R G c` is a symmetric Frobenius functional on
`R[G]`. -/
theorem isSymmetricFrobeniusFunctional_scaledIdentityTrace {c : R} (hc : IsUnit c) :
    (scaledIdentityTrace R G c).IsSymmetricFrobeniusFunctional :=
  ⟨isFrobeniusFunctional_scaledIdentityTrace hc, scaledIdentityTrace_mul_comm c⟩

/-- Contrast witness: scaling by `c = 0` over any nontrivial semiring fails to be a Frobenius
functional on `R[G]`. -/
theorem not_isFrobeniusFunctional_scaledIdentityTrace_zero [Nontrivial R] :
    ¬ (scaledIdentityTrace R G (0 : R)).IsFrobeniusFunctional := by
  intro hFrob
  have h1 : (1 : MonoidAlgebra R G) = 0 :=
    hFrob.eq_zero_of_forall_left fun b ↦ by simp [scaledIdentityTrace_apply]
  exact one_ne_zero h1

end ScaledTraceGroup

section ScaledFrobeniusCoalgebra

variable (R G : Type*) [CommSemiring R] [Group G] [Fintype G]

/-- The `c`-scaled Frobenius comultiplication
`Δ_c(x) = ∑ g : G, (x * single g 1) ⊗ₜ[R] single g⁻¹ c⁻¹` on a finite-group algebra `R[G]` for a
unit `c : Rˣ`. -/
@[expose] noncomputable def scaledFrobeniusComul (c : Rˣ) :
    MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G ⊗[R] MonoidAlgebra R G where
  toFun x := ∑ g : G, (x * single g (1 : R)) ⊗ₜ[R] single g⁻¹ (↑c⁻¹ : R)
  map_add' x y := by
    simp only [add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply, smul_mul_assoc, TensorProduct.smul_tmul', Finset.smul_sum]

/-- Evaluation of `PaperLib.MonoidAlgebra.scaledFrobeniusComul` on an arbitrary element
`x : MonoidAlgebra R G`. -/
theorem scaledFrobeniusComul_apply (c : Rˣ) (x : MonoidAlgebra R G) :
    scaledFrobeniusComul R G c x =
      ∑ g : G, (x * single g (1 : R)) ⊗ₜ[R] single g⁻¹ (↑c⁻¹ : R) :=
  rfl

/-- Evaluation of `PaperLib.MonoidAlgebra.scaledFrobeniusComul` on a basis element
`single a r`. -/
theorem scaledFrobeniusComul_single (c : Rˣ) (a : G) (r : R) :
    scaledFrobeniusComul R G c (single a r) =
      ∑ g : G, single (a * g) r ⊗ₜ[R] single g⁻¹ (↑c⁻¹ : R) := by
  simp [scaledFrobeniusComul_apply, single_mul_single]

/-- The `c`-scaled Frobenius coalgebra structure on a finite-group algebra `R[G]` with counit
`scaledIdentityTrace R G c` and comultiplication `scaledFrobeniusComul R G c`.

This is defined as an explicit `def` rather than a global typeclass instance so as not to conflict
with Mathlib's standard group-like bialgebra coalgebra `MonoidAlgebra.instCoalgebra`. -/
@[expose, instance_reducible]
noncomputable def scaledFrobeniusCoalgebra (c : Rˣ) : Coalgebra R (MonoidAlgebra R G) where
  comul := scaledFrobeniusComul R G c
  counit := scaledIdentityTrace R G (c : R)
  coassoc := by
    classical
    refine MonoidAlgebra.lhom_ext' fun a ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_def,
      LinearMap.lTensor_def, lsingle_apply, scaledFrobeniusComul_single, map_sum,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.assoc_tmul,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, mul_assoc]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p : (_ : G) × G ↦ ⟨p.1 * p.2, p.1⟩)
      (fun q : (_ : G) × G ↦ ⟨q.2, q.2⁻¹ * q.1⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _) (fun p _ ↦ ?_) (fun q _ ↦ ?_) (fun p _ ↦ ?_)
    · simp
    · simp
    · simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rTensor_counit_comp_comul := by
    classical
    refine MonoidAlgebra.lhom_ext' fun a ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, scaledFrobeniusComul_single, map_sum,
      LinearMap.rTensor_tmul, scaledIdentityTrace_single, TensorProduct.mk_apply]
    rw [Finset.sum_eq_single a⁻¹]
    · simp only [mul_inv_cancel, ↓reduceIte, mul_one, inv_inv]
      rw [← mul_one (c : R), ← smul_eq_mul, TensorProduct.smul_tmul, smul_single', Units.mul_inv]
    · intro g _ hga
      have hne : a * g ≠ 1 := fun h ↦ hga (eq_inv_of_mul_eq_one_right h)
      simp [hne]
    · intro ha
      exact absurd (Finset.mem_univ a⁻¹) ha
  lTensor_counit_comp_comul := by
    classical
    refine MonoidAlgebra.lhom_ext' fun a ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, scaledFrobeniusComul_single, map_sum,
      LinearMap.lTensor_tmul, scaledIdentityTrace_single, LinearMap.flip_apply,
      TensorProduct.mk_apply]
    rw [Finset.sum_eq_single (1 : G)]
    · simp
    · intro g _ hg
      have hne : g⁻¹ ≠ 1 := by simpa using hg
      simp [hne]
    · intro h1
      exact absurd (Finset.mem_univ (1 : G)) h1

/-- The counit of `PaperLib.MonoidAlgebra.scaledFrobeniusCoalgebra R G c` is
`PaperLib.MonoidAlgebra.scaledIdentityTrace R G c`. -/
theorem scaledFrobeniusCoalgebra_counit (c : Rˣ) :
    let _ := scaledFrobeniusCoalgebra R G c
    Coalgebra.counit (R := R) (A := MonoidAlgebra R G) = scaledIdentityTrace R G (c : R) :=
  rfl

/-- The comultiplication of `PaperLib.MonoidAlgebra.scaledFrobeniusCoalgebra R G c` on
`single a r`. -/
theorem scaledFrobeniusCoalgebra_comul_single (c : Rˣ) (a : G) (r : R) :
    let _ := scaledFrobeniusCoalgebra R G c
    Coalgebra.comul (R := R) (single a r) =
      ∑ g : G, single (a * g) r ⊗ₜ[R] single g⁻¹ (↑c⁻¹ : R) :=
  scaledFrobeniusComul_single R G c a r

/-- For every finite group `G`, commutative semiring `R`, and unit `c : Rˣ`, the scaled
coalgebra `PaperLib.MonoidAlgebra.scaledFrobeniusCoalgebra R G c` satisfies the Frobenius
equations `Coalgebra.IsFrobenius`. -/
theorem isFrobenius_scaledFrobeniusCoalgebra (c : Rˣ) :
    let _ := scaledFrobeniusCoalgebra R G c
    Coalgebra.IsFrobenius R (MonoidAlgebra R G) := by
  intro _
  constructor
  refine TensorProduct.ext (MonoidAlgebra.lhom_ext' fun a ↦ LinearMap.ext_ring ?_)
  refine MonoidAlgebra.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, lsingle_apply,
    Coalgebra.IsFrobenius.left_def, Coalgebra.IsFrobenius.right_def, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    scaledFrobeniusCoalgebra_comul_single, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    map_sum, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, LinearMap.mul'_apply,
    single_mul_single, mul_one]
  refine Finset.sum_nbij' (fun h : G ↦ b⁻¹ * h) (fun g : G ↦ b * g)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun h _ ↦ by simp) (fun g _ ↦ by simp) (fun h _ ↦ by simp)

/-- The Euler element of `PaperLib.MonoidAlgebra.scaledFrobeniusCoalgebra R G c` is
`(|G| * c⁻¹) • 1`. -/
theorem eulerElem_scaledFrobeniusCoalgebra (c : Rˣ) :
    let _ := scaledFrobeniusCoalgebra R G c
    Coalgebra.eulerElem R (MonoidAlgebra R G) =
      single (1 : G) ((Fintype.card G : R) * (↑c⁻¹ : R)) := by
  intro _
  rw [Coalgebra.eulerElem_eq_mul_comul_one, one_def, scaledFrobeniusCoalgebra_comul_single]
  simp [single_mul_single, Finset.sum_const, nsmul_eq_mul]

/-- The genus-`g` closed-surface partition scalar of
`PaperLib.MonoidAlgebra.scaledFrobeniusCoalgebra R G c` is `c * (|G| * c⁻¹) ^ g`. -/
theorem surfaceScalar_scaledFrobeniusCoalgebra (c : Rˣ) (g : ℕ) :
    let _ := scaledFrobeniusCoalgebra R G c
    Coalgebra.surfaceScalar R (MonoidAlgebra R G) g =
      (c : R) * ((Fintype.card G : R) * (↑c⁻¹ : R)) ^ g := by
  intro _
  have : Coalgebra.IsFrobenius R (MonoidAlgebra R G) :=
    isFrobenius_scaledFrobeniusCoalgebra R G c
  rw [Coalgebra.surfaceScalar_eq_counit_eulerElem_pow, eulerElem_scaledFrobeniusCoalgebra,
    single_pow, one_pow, scaledFrobeniusCoalgebra_counit,
    scaledIdentityTrace_single_of_eq_one rfl]

/-- In modular characteristic where `(Fintype.card G : R) = 0`, the Euler element of
`PaperLib.MonoidAlgebra.scaledFrobeniusCoalgebra R G c` vanishes identically. -/
theorem eulerElem_scaledFrobeniusCoalgebra_of_card_eq_zero (c : Rˣ)
    (hcard : (Fintype.card G : R) = 0) :
    let _ := scaledFrobeniusCoalgebra R G c
    Coalgebra.eulerElem R (MonoidAlgebra R G) = 0 := by
  intro _
  rw [eulerElem_scaledFrobeniusCoalgebra, hcard, zero_mul, single_zero]

/-- In modular characteristic `(Fintype.card G : R) = 0`, every connected closed surface of genus
`g ≥ 1` evaluates to `0`. -/
theorem surfaceScalar_scaledFrobeniusCoalgebra_eq_zero_of_pos (c : Rˣ)
    (hcard : (Fintype.card G : R) = 0) {g : ℕ} (hg : 1 ≤ g) :
    let _ := scaledFrobeniusCoalgebra R G c
    Coalgebra.surfaceScalar R (MonoidAlgebra R G) g = 0 := by
  intro _
  rw [surfaceScalar_scaledFrobeniusCoalgebra, hcard, zero_mul,
    zero_pow (Nat.one_le_iff_ne_zero.mp hg), mul_zero]

/-- For `m` disjoint two-spheres, `PaperLib.MonoidAlgebra.scaledFrobeniusCoalgebra R G c`
evaluates to `(c : R) ^ m`. -/
theorem closedSurfaceMultisetScalar_scaledFrobeniusCoalgebra_spheres (c : Rˣ) (m : ℕ) :
    let _ := scaledFrobeniusCoalgebra R G c
    Coalgebra.closedSurfaceMultisetScalar R (MonoidAlgebra R G) (Multiset.replicate m 0) =
      (c : R) ^ m := by
  intro _
  rw [Coalgebra.closedSurfaceMultisetScalar_replicate_zero, scaledFrobeniusCoalgebra_counit,
    scaledIdentityTrace_one]

/-- In modular characteristic `(Fintype.card G : R) = 0`, any closed surface containing at least one
connected component of genus `≥ 1` evaluates to `0`. -/
theorem closedSurfaceMultisetScalar_scaledFrobeniusCoalgebra_eq_zero_of_exists_pos (c : Rˣ)
    (hcard : (Fintype.card G : R) = 0) {components : Multiset ℕ}
    (h : ∃ g ∈ components, 1 ≤ g) :
    let _ := scaledFrobeniusCoalgebra R G c
    Coalgebra.closedSurfaceMultisetScalar R (MonoidAlgebra R G) components = 0 := by
  intro _
  have : Coalgebra.IsFrobenius R (MonoidAlgebra R G) :=
    isFrobenius_scaledFrobeniusCoalgebra R G c
  exact Coalgebra.closedSurfaceMultisetScalar_eq_zero_of_exists_pos h
    (eulerElem_scaledFrobeniusCoalgebra_of_card_eq_zero R G c hcard)

end ScaledFrobeniusCoalgebra

section ScaledFrobeniusCoalgebraComm

variable (R : Type*) {G : Type*} [CommSemiring R] [CommGroup G] [Fintype G]

/-- When `G` is a finite commutative group,
`PaperLib.MonoidAlgebra.scaledFrobeniusCoalgebra R G c` is cocommutative. -/
theorem isCocomm_scaledFrobeniusCoalgebra (c : Rˣ) :
    let _ := scaledFrobeniusCoalgebra R G c
    Coalgebra.IsCocomm R (MonoidAlgebra R G) := by
  intro _
  constructor
  refine MonoidAlgebra.lhom_ext' fun a ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, LinearEquiv.coe_coe,
    scaledFrobeniusCoalgebra_comul_single, map_sum, TensorProduct.comm_tmul]
  refine Finset.sum_nbij' (fun g : G ↦ a⁻¹ * g⁻¹) (fun h : G ↦ a⁻¹ * h⁻¹)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun g _ ↦ by simp [mul_comm])
    (fun h _ ↦ by simp [mul_comm]) (fun g _ ↦ ?_)
  have h1 : a * (a⁻¹ * g⁻¹) = g⁻¹ := by simp
  have h2 : (a⁻¹ * g⁻¹)⁻¹ = a * g := by rw [mul_inv_rev, inv_inv, inv_inv, mul_comm]
  have hs1 : single g⁻¹ (↑c⁻¹ : R) = (↑c⁻¹ : R) • single g⁻¹ (1 : R) := by
    rw [smul_single', mul_one]
  have hs2 : single (a * g) (↑c⁻¹ : R) = (↑c⁻¹ : R) • single (a * g) (1 : R) := by
    rw [smul_single', mul_one]
  rw [h1, h2, hs1, hs2, TensorProduct.smul_tmul]

end ScaledFrobeniusCoalgebraComm

/-! ### Part 3: Prime-field sphere separation and the `𝔽₃₁[C₃₁]` TQFT -/

section PrimeField

/-- Over `ZMod p` for a prime `p`, if `c : (ZMod p)ˣ` has multiplicative order `p - 1` (i.e. `c`
is a primitive root modulo `p`), then the Frobenius coalgebra `scaledFrobeniusCoalgebra (ZMod p)
(Multiplicative (ZMod p)) c` assigns pairwise distinct scalars to `1, ..., p - 1` disjoint
two-spheres. -/
theorem closedSurfaceMultisetScalar_zmod_sphere_injOn (p : ℕ) [Fact p.Prime]
    (c : (ZMod p)ˣ) (hord : orderOf c = p - 1) :
    let _ := scaledFrobeniusCoalgebra (ZMod p) (Multiplicative (ZMod p)) c
    Set.InjOn
      (fun m : ℕ ↦ Coalgebra.closedSurfaceMultisetScalar (ZMod p)
        (MonoidAlgebra (ZMod p) (Multiplicative (ZMod p))) (Multiset.replicate m 0))
      (Set.Icc 1 (p - 1)) := by
  intro _ m₁ hm₁ m₂ hm₂ heq
  wlog hle : m₁ ≤ m₂ generalizing m₁ m₂ with H
  · exact (H hm₂ hm₁ heq.symm (le_of_not_ge hle)).symm
  simp only [closedSurfaceMultisetScalar_scaledFrobeniusCoalgebra_spheres] at heq
  have hunit : c ^ m₁ = c ^ m₂ := Units.ext (by simpa using heq)
  have hsub : c ^ (m₂ - m₁) = 1 := by
    rw [← mul_right_inj (c ^ m₁), ← pow_add, Nat.add_sub_of_le hle, mul_one, hunit]
  have hdvd : p - 1 ∣ m₂ - m₁ := hord ▸ orderOf_dvd_of_pow_eq_one hsub
  have hm₁_lo : 1 ≤ m₁ := hm₁.1
  have hm₂_hi : m₂ ≤ p - 1 := hm₂.2
  have hlt : m₂ - m₁ < p - 1 := by omega
  have hzero : m₂ - m₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  omega

/-- In `Multiplicative (ZMod p)`, the group cardinality vanishes in `ZMod p`. -/
private theorem card_multiplicative_zmod_eq_zero (p : ℕ) [NeZero p] :
    (Fintype.card (Multiplicative (ZMod p)) : ZMod p) = 0 := by
  rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card, ZMod.natCast_self]

/-- Over `ZMod p` for any prime `p`, the cyclic group `Multiplicative (ZMod p)` admits a primitive
root `c : (ZMod p)ˣ` of order `p - 1`, giving a commutative cocommutative Frobenius coalgebra on
`MonoidAlgebra (ZMod p) (Multiplicative (ZMod p))` that distinguishes `1, ..., p - 1` disjoint
two-spheres while annihilating every closed surface with a component of positive genus. -/
theorem exists_zmod_cyclicFrobenius_distinguishes_spheres (p : ℕ) [Fact p.Prime] :
    ∃ c : (ZMod p)ˣ,
      let _ := scaledFrobeniusCoalgebra (ZMod p) (Multiplicative (ZMod p)) c
      Coalgebra.IsFrobenius (ZMod p) (MonoidAlgebra (ZMod p) (Multiplicative (ZMod p))) ∧
      Coalgebra.IsCocomm (ZMod p) (MonoidAlgebra (ZMod p) (Multiplicative (ZMod p))) ∧
      Set.InjOn (fun m : ℕ ↦ Coalgebra.closedSurfaceMultisetScalar (ZMod p)
        (MonoidAlgebra (ZMod p) (Multiplicative (ZMod p))) (Multiset.replicate m 0))
        (Set.Icc 1 (p - 1)) ∧
      (∀ components : Multiset ℕ, (∃ g ∈ components, 1 ≤ g) →
        Coalgebra.closedSurfaceMultisetScalar (ZMod p)
          (MonoidAlgebra (ZMod p) (Multiplicative (ZMod p))) components = 0) := by
  obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf c = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hc, Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨c, isFrobenius_scaledFrobeniusCoalgebra (ZMod p) (Multiplicative (ZMod p)) c,
    isCocomm_scaledFrobeniusCoalgebra (ZMod p) c,
    closedSurfaceMultisetScalar_zmod_sphere_injOn p c hord,
    fun components h ↦
      closedSurfaceMultisetScalar_scaledFrobeniusCoalgebra_eq_zero_of_exists_pos (ZMod p)
        (Multiplicative (ZMod p)) c (card_multiplicative_zmod_eq_zero p) h⟩

/-- The primitive root `3` in `(ZMod 31)ˣ`, with explicit inverse `21` (`3 * 21 = 63 ≡ 1`). -/
@[expose] def f31PrimitiveRoot : (ZMod 31)ˣ :=
  ⟨3, 21, by decide, by decide⟩

/-- The underlying value of `PaperLib.MonoidAlgebra.f31PrimitiveRoot` in `ZMod 31` is `3`. -/
@[simp, grind =]
theorem coe_f31PrimitiveRoot : (f31PrimitiveRoot : ZMod 31) = 3 :=
  rfl

/-- The unit `3 ∈ (ZMod 31)ˣ` has multiplicative order `30`. -/
theorem orderOf_f31PrimitiveRoot : orderOf f31PrimitiveRoot = 30 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun q hq hdvd ↦ ?_
  have hle : q ≤ 30 := Nat.le_of_dvd (by decide) hdvd
  interval_cases q <;> first | contradiction | decide

/-- Concrete 2D TQFT Frobenius algebra over `𝔽₃₁` (Kock, *Frobenius Algebras and 2D Topological
Quantum Field Theories*, §1.4 / §2.2): the commutative group algebra `𝔽₃₁[C₃₁]` equipped with the
scaled Frobenius coalgebra for `c = 3 ∈ 𝔽₃₁ˣ` is a commutative cocommutative Frobenius algebra over
a field of characteristic `31` whose partition scalar distinguishes `1, 2, ..., 30` disjoint
two-spheres while vanishing identically on every closed oriented surface with a connected component
of genus `≥ 1`. -/
theorem f31CyclicFrobenius_distinguishes_thirty_spheres :
    let _ := scaledFrobeniusCoalgebra (ZMod 31) (Multiplicative (ZMod 31)) f31PrimitiveRoot
    CharP (ZMod 31) 31 ∧
    IsCyclic (Multiplicative (ZMod 31)) ∧
    Fintype.card (Multiplicative (ZMod 31)) = 31 ∧
    (scaledIdentityTrace (ZMod 31) (Multiplicative (ZMod 31))
      (f31PrimitiveRoot : ZMod 31)).IsSymmetricFrobeniusFunctional ∧
    Coalgebra.IsFrobenius (ZMod 31) (MonoidAlgebra (ZMod 31) (Multiplicative (ZMod 31))) ∧
    Coalgebra.IsCocomm (ZMod 31) (MonoidAlgebra (ZMod 31) (Multiplicative (ZMod 31))) ∧
    Set.InjOn (fun m : ℕ ↦ Coalgebra.closedSurfaceMultisetScalar (ZMod 31)
      (MonoidAlgebra (ZMod 31) (Multiplicative (ZMod 31))) (Multiset.replicate m 0))
      (Set.Icc 1 30) ∧
    (∀ components : Multiset ℕ, (∃ g ∈ components, 1 ≤ g) →
      Coalgebra.closedSurfaceMultisetScalar (ZMod 31)
        (MonoidAlgebra (ZMod 31) (Multiplicative (ZMod 31))) components = 0) := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  refine ⟨inferInstance, inferInstance, by simp [ZMod.card],
    isSymmetricFrobeniusFunctional_scaledIdentityTrace f31PrimitiveRoot.isUnit,
    isFrobenius_scaledFrobeniusCoalgebra (ZMod 31) (Multiplicative (ZMod 31)) f31PrimitiveRoot,
    isCocomm_scaledFrobeniusCoalgebra (ZMod 31) f31PrimitiveRoot,
    closedSurfaceMultisetScalar_zmod_sphere_injOn 31 f31PrimitiveRoot orderOf_f31PrimitiveRoot,
    fun components h ↦
      closedSurfaceMultisetScalar_scaledFrobeniusCoalgebra_eq_zero_of_exists_pos (ZMod 31)
        (Multiplicative (ZMod 31)) f31PrimitiveRoot (card_multiplicative_zmod_eq_zero 31) h⟩

/-- Negative contrast witness: with unit scaling `c = 1`, the Frobenius coalgebra on `𝔽₃₁[C₃₁]`
assigns `1` to every number of disjoint two-spheres and therefore fails to distinguish `1` sphere
from `2` disjoint spheres. -/
theorem f31CyclicFrobenius_unit_fails_to_distinguish_spheres :
    let _ := scaledFrobeniusCoalgebra (ZMod 31) (Multiplicative (ZMod 31)) 1
    Coalgebra.closedSurfaceMultisetScalar (ZMod 31)
      (MonoidAlgebra (ZMod 31) (Multiplicative (ZMod 31))) (Multiset.replicate 1 0) =
    Coalgebra.closedSurfaceMultisetScalar (ZMod 31)
      (MonoidAlgebra (ZMod 31) (Multiplicative (ZMod 31))) (Multiset.replicate 2 0) := by
  intro _
  rw [closedSurfaceMultisetScalar_scaledFrobeniusCoalgebra_spheres,
    closedSurfaceMultisetScalar_scaledFrobeniusCoalgebra_spheres]
  simp

/-- Sharpness contrast witness: in `𝔽₃₁[C₃₁]` with `c = 3`, `31` disjoint two-spheres evaluate to
the same scalar as `1` two-sphere because `3 ^ 31 = 3` in `𝔽₃₁`, so `30` is the sharp upper bound
for sphere separation over `𝔽₃₁`. -/
theorem f31CyclicFrobenius_thirtyOne_spheres_eq_one_sphere :
    let _ := scaledFrobeniusCoalgebra (ZMod 31) (Multiplicative (ZMod 31)) f31PrimitiveRoot
    Coalgebra.closedSurfaceMultisetScalar (ZMod 31)
      (MonoidAlgebra (ZMod 31) (Multiplicative (ZMod 31))) (Multiset.replicate 31 0) =
    Coalgebra.closedSurfaceMultisetScalar (ZMod 31)
      (MonoidAlgebra (ZMod 31) (Multiplicative (ZMod 31))) (Multiset.replicate 1 0) := by
  intro _
  rw [closedSurfaceMultisetScalar_scaledFrobeniusCoalgebra_spheres,
    closedSurfaceMultisetScalar_scaledFrobeniusCoalgebra_spheres, coe_f31PrimitiveRoot]
  decide

end PrimeField

end PaperLib.MonoidAlgebra

end ScaledTraceWrapper

module

public import PaperLib.RepresentationTheory.Semilinear.SkewAlgebra
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

import PaperLib.RepresentationTheory.Semilinear.Descent
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# Non-Abelian Hilbert's Theorem 90 and the Galois Skew-Algebra Isomorphism

Building on `PaperLib.RepresentationTheory.Semilinear.Descent`, this module applies
Hilbert–Speiser Galois descent to classify non-abelian `1`-cocycles and Galois skew group algebras
for a finite Galois group `G` of a field extension `L / k`:

1. **Speiser's `1`-cocycle theorem and non-abelian Hilbert's Theorem 90**:
   - Twisted `1`-cocycles `Representation.IsTwistedSemilinearCocycle` valued in `V ≃ₗ[L] V` relative
     to a baseline `L`-semilinear representation `ρ₀`, cocycle-twisted representations
     `Representation.twistBySemilinearCocycle`, exact equivalence between the cocycle law and the
     representation axioms for `g ↦ c g ∘ ρ₀ g`, and arbitrary-dimension coboundary triviality
     (`c g = B⁻¹ ∘ ρ₀ g ∘ B ∘ ρ₀ g⁻¹` and `c g = C ∘ ρ₀ g ∘ C⁻¹ ∘ ρ₀ g⁻¹`).
   - Matrix form `H¹(G, GL ι L) = 1`: `Representation.IsGLSemilinearCocycle` and its exact
     coboundary characterizations `U g = P⁻¹ * g(P)` and `U g = Q * g(Q)⁻¹` for finite `ι`.
2. **Dedekind faithfulness and the Galois skew-algebra isomorphism**:
   - The canonical `k`-algebra homomorphism `Representation.galoisSkewToEnd :
     SkewMonoidAlgebra L G →ₐ[k] Module.End k L` (`single g a ↦ (x ↦ a * (g • x))`), its
     injectivity under `[FaithfulSMul G L]` via Dedekind's linear independence of automorphisms,
     exact `k`-dimension identities `finrank k (SkewMonoidAlgebra L G) = finrank k L * Nat.card G =
     finrank k L ^ 2 = finrank k (Module.End k L)`, and the bundled `k`-algebra equivalence
     `Representation.galoisSkewAlgEquivEnd : SkewMonoidAlgebra L G ≃ₐ[k] Module.End k L`.
   - Concrete `[Nontrivial]` non-vacuity and non-tautology witnesses over `ℂ / ℝ` with
     `G = (ℂ ≃ₐ[ℝ] ℂ)` and `GL (Fin 2) ℂ`.

## Main declarations

* `Representation.IsTwistedSemilinearCocycle`, `Representation.twistBySemilinearCocycle`,
  `Representation.exists_aut_conj_inv_of_isTwistedSemilinearCocycle`,
  `Representation.exists_aut_conj_symm_of_isTwistedSemilinearCocycle`,
  `Representation.isTwistedSemilinearCocycle_iff_exists_conj_inv`,
  `Representation.isTwistedSemilinearCocycle_iff_exists_conj_symm`: Speiser's `1`-cocycle theorem
  on arbitrary `(k, L)`-vector spaces.
* `Representation.IsGLSemilinearCocycle`,
  `Representation.isGLSemilinearCocycle_iff_exists_inv_mul_map`,
  `Representation.isGLSemilinearCocycle_iff_exists_mul_map_inv`: matrix non-abelian Hilbert 90 for
  `GL ι L`.
* `Representation.galoisSkewToEnd`, `Representation.galoisSkewToEnd_injective`,
  `Representation.finrank_skewMonoidAlgebra_eq_mul_card`,
  `Representation.finrank_skewMonoidAlgebra_eq_sq`,
  `Representation.finrank_skewMonoidAlgebra_eq_finrank_end`,
  `Representation.galoisSkewAlgEquivEnd`: Dedekind faithfulness, dimension identities, and the
  Galois skew-algebra isomorphism `SkewMonoidAlgebra L G ≃ₐ[k] Module.End k L`.
-/

public section

open scoped MatrixGroups

namespace Representation

section TwistedCocycleDefs

variable {k G V : Type*} (L : Type*) [Semiring k] [Semiring L] [Group G]
  [AddCommMonoid V] [Module k V] [Module L V]

/-- Predicate asserting that a map `c : G → (V ≃ₗ[L] V)` satisfies the twisted `1`-cocycle law
`c (g * h) v = c g (ρ₀ g (c h (ρ₀ g⁻¹ v)))` relative to a baseline representation
`ρ₀ : Representation k G V`. -/
def IsTwistedSemilinearCocycle (ρ₀ : Representation k G V) (c : G → (V ≃ₗ[L] V)) : Prop :=
  ∀ (g h : G) (v : V), c (g * h) v = c g (ρ₀ g (c h (ρ₀ g⁻¹ v)))

/-- Definitional expansion of `Representation.IsTwistedSemilinearCocycle`. -/
theorem isTwistedSemilinearCocycle_def (ρ₀ : Representation k G V) (c : G → (V ≃ₗ[L] V)) :
    IsTwistedSemilinearCocycle L ρ₀ c =
      ∀ (g h : G) (v : V), c (g * h) v = c g (ρ₀ g (c h (ρ₀ g⁻¹ v))) :=
  (rfl)

/-- Unfolding equivalence for `Representation.IsTwistedSemilinearCocycle`. -/
@[simp, grind =]
theorem isTwistedSemilinearCocycle_iff (ρ₀ : Representation k G V) (c : G → (V ≃ₗ[L] V)) :
    IsTwistedSemilinearCocycle L ρ₀ c ↔
      ∀ (g h : G) (v : V), c (g * h) v = c g (ρ₀ g (c h (ρ₀ g⁻¹ v))) :=
  Iff.rfl

/-- Equivalent composition form of the twisted `1`-cocycle law:
`c (g * h) (ρ₀ (g * h) v) = c g (ρ₀ g (c h (ρ₀ h v)))` for all `g, h : G` and `v : V`. -/
theorem isTwistedSemilinearCocycle_iff_mul_apply (ρ₀ : Representation k G V)
    (c : G → (V ≃ₗ[L] V)) :
    IsTwistedSemilinearCocycle L ρ₀ c ↔
      ∀ (g h : G) (v : V), c (g * h) (ρ₀ (g * h) v) = c g (ρ₀ g (c h (ρ₀ h v))) := by
  constructor
  · intro hc g h v
    rw [hc g h (ρ₀ (g * h) v)]
    have hinv : ρ₀ g⁻¹ (ρ₀ (g * h) v) = ρ₀ h v := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_left]
    rw [hinv]
  · intro hc g h v
    have hspec := hc g h (ρ₀ (g * h)⁻¹ v)
    rw [ρ₀.self_inv_apply (g * h) v] at hspec
    have hinv : ρ₀ h (ρ₀ (g * h)⁻¹ v) = ρ₀ g⁻¹ v := by
      rw [mul_inv_rev, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    rwa [hinv] at hspec

variable {L} in
/-- Every twisted `1`-cocycle evaluates to the identity at `1 : G`. -/
theorem IsTwistedSemilinearCocycle.apply_one {ρ₀ : Representation k G V} {c : G → (V ≃ₗ[L] V)}
    (hc : IsTwistedSemilinearCocycle L ρ₀ c) (v : V) :
    c 1 v = v := by
  have h1 := hc 1 1 v
  simp only [mul_one, inv_one, map_one, one_apply_eq_self] at h1
  exact (c 1).injective h1.symm

variable {L} in
/-- Every twisted `1`-cocycle takes value `LinearEquiv.refl L V` at `1 : G`. -/
theorem IsTwistedSemilinearCocycle.one_eq_refl {ρ₀ : Representation k G V} {c : G → (V ≃ₗ[L] V)}
    (hc : IsTwistedSemilinearCocycle L ρ₀ c) :
    c 1 = LinearEquiv.refl L V :=
  LinearEquiv.ext hc.apply_one

variable {L} in
/-- Every `L`-linear coboundary `c g = B⁻¹ ∘ ρ₀ g ∘ B ∘ ρ₀ g⁻¹` satisfies
`IsTwistedSemilinearCocycle L ρ₀ c`. -/
theorem isTwistedSemilinearCocycle_of_conj_inv {ρ₀ : Representation k G V} {c : G → (V ≃ₗ[L] V)}
    (B : V ≃ₗ[L] V) (hB : ∀ (g : G) (v : V), c g v = B.symm (ρ₀ g (B (ρ₀ g⁻¹ v)))) :
    IsTwistedSemilinearCocycle L ρ₀ c := by
  rw [isTwistedSemilinearCocycle_iff_mul_apply]
  intro g h v
  simp [hB, ρ₀.inv_self_apply]

variable {L} in
/-- Every `L`-linear coboundary `c g = C ∘ ρ₀ g ∘ C⁻¹ ∘ ρ₀ g⁻¹` satisfies
`IsTwistedSemilinearCocycle L ρ₀ c`. -/
theorem isTwistedSemilinearCocycle_of_conj_symm {ρ₀ : Representation k G V} {c : G → (V ≃ₗ[L] V)}
    (C : V ≃ₗ[L] V) (hC : ∀ (g : G) (v : V), c g v = C (ρ₀ g (C.symm (ρ₀ g⁻¹ v)))) :
    IsTwistedSemilinearCocycle L ρ₀ c :=
  isTwistedSemilinearCocycle_of_conj_inv C.symm hC

variable {L} in
/-- Cocycle-twisted `k`-linear representation `ρ_c` defined by `ρ_c g v = c g (ρ₀ g v)` for a
twisted `1`-cocycle `c : G → (V ≃ₗ[L] V)`. -/
def twistBySemilinearCocycle [SMul k L] [IsScalarTower k L V] {ρ₀ : Representation k G V}
    {c : G → (V ≃ₗ[L] V)} (hc : IsTwistedSemilinearCocycle L ρ₀ c) :
    Representation k G V where
  toFun g := ((c g).toLinearMap.restrictScalars k).comp (ρ₀ g)
  map_one' := LinearMap.ext fun v ↦ by simp [hc.apply_one]
  map_mul' g h := LinearMap.ext fun v ↦
    (isTwistedSemilinearCocycle_iff_mul_apply L ρ₀ c).mp hc g h v

variable {L} in
/-- Definitional expansion of `Representation.twistBySemilinearCocycle`. -/
theorem twistBySemilinearCocycle_def [SMul k L] [IsScalarTower k L V]
    {ρ₀ : Representation k G V} {c : G → (V ≃ₗ[L] V)}
    (hc : IsTwistedSemilinearCocycle L ρ₀ c) (g : G) :
    twistBySemilinearCocycle hc g = ((c g).toLinearMap.restrictScalars k).comp (ρ₀ g) :=
  (rfl)

variable {L} in
/-- Pointwise action of `Representation.twistBySemilinearCocycle`. -/
@[simp, grind =]
theorem twistBySemilinearCocycle_apply [SMul k L] [IsScalarTower k L V]
    {ρ₀ : Representation k G V} {c : G → (V ≃ₗ[L] V)}
    (hc : IsTwistedSemilinearCocycle L ρ₀ c) (g : G) (v : V) :
    twistBySemilinearCocycle hc g v = c g (ρ₀ g v) :=
  (rfl)

/-- Twisting an `L`-semilinear representation `ρ₀` by an `L`-linear `1`-cocycle `c` preserves
`L`-semilinearity. -/
instance instIsSemilinearTwistBySemilinearCocycle [MulSemiringAction G L] [SMul k L]
    [IsScalarTower k L V] {ρ₀ : Representation k G V} [IsSemilinear L ρ₀]
    {c : G → (V ≃ₗ[L] V)} (hc : IsTwistedSemilinearCocycle L ρ₀ c) :
    IsSemilinear L (twistBySemilinearCocycle hc) where
  apply_smul g a v := by
    rw [twistBySemilinearCocycle_apply, IsSemilinear.apply_smul, map_smul,
      twistBySemilinearCocycle_apply]

/-- A map `c : G → (V ≃ₗ[L] V)` satisfies the twisted `1`-cocycle law if and only if
`g ↦ c g ∘ ρ₀ g` defines an `L`-semilinear `k`-representation of `G` on `V`. -/
theorem isTwistedSemilinearCocycle_iff_exists_isSemilinear [MulSemiringAction G L] [SMul k L]
    [IsScalarTower k L V] (ρ₀ : Representation k G V) [IsSemilinear L ρ₀]
    (c : G → (V ≃ₗ[L] V)) :
    IsTwistedSemilinearCocycle L ρ₀ c ↔
      ∃ ρ_c : Representation k G V, IsSemilinear L ρ_c ∧
        ∀ (g : G) (v : V), ρ_c g v = c g (ρ₀ g v) := by
  constructor
  · exact fun hc ↦ ⟨twistBySemilinearCocycle hc, inferInstance, fun _ _ ↦ rfl⟩
  · rintro ⟨ρ_c, _, hρ⟩
    rw [isTwistedSemilinearCocycle_iff_mul_apply]
    intro g h v
    rw [← hρ (g * h) v, map_mul, mul_apply_eq_comp, hρ g (ρ_c h v), hρ h v]

end TwistedCocycleDefs

section SpeiserCocycleTheorem

variable {k G V : Type*} (L : Type*) [Field k] [Group G] [Field L] [Algebra k L]
  [MulSemiringAction G L] [IsGaloisGroup G k L] [Finite G]
  [AddCommGroup V] [Module k V] [Module L V] [IsScalarTower k L V]

variable {L} in
/-- Speiser's `1`-cocycle theorem (`B⁻¹ ∘ ρ₀ g ∘ B ∘ ρ₀ g⁻¹` form): for a finite Galois group `G`
of `L / k` and any `L`-semilinear representation `ρ₀` on a `(k, L)`-vector space `V` of arbitrary
dimension, every twisted `1`-cocycle `c : G → (V ≃ₗ[L] V)` is a coboundary. -/
theorem exists_aut_conj_inv_of_isTwistedSemilinearCocycle {ρ₀ : Representation k G V}
    [IsSemilinear L ρ₀] {c : G → (V ≃ₗ[L] V)} (hc : IsTwistedSemilinearCocycle L ρ₀ c) :
    ∃ B : V ≃ₗ[L] V, ∀ (g : G) (v : V), c g v = B.symm (ρ₀ g (B (ρ₀ g⁻¹ v))) := by
  let ρ_c := twistBySemilinearCocycle hc
  obtain ⟨f⟩ := nonempty_invariants_linearEquiv L ρ_c ρ₀
  let e : SemilinearEquiv L ρ_c ρ₀ := semilinearEquivOfInvariantsEquiv L f
  refine ⟨e.toLinearEquiv, fun g v ↦ ?_⟩
  apply e.toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  have he := e.map_apply g (ρ₀ g⁻¹ v)
  simpa [ρ_c, ρ₀.self_inv_apply] using he

variable {L} in
/-- Speiser's `1`-cocycle theorem (`C ∘ ρ₀ g ∘ C⁻¹ ∘ ρ₀ g⁻¹` form): equivalent coboundary
trivialization obtained by setting `C = B.symm`. -/
theorem exists_aut_conj_symm_of_isTwistedSemilinearCocycle {ρ₀ : Representation k G V}
    [IsSemilinear L ρ₀] {c : G → (V ≃ₗ[L] V)} (hc : IsTwistedSemilinearCocycle L ρ₀ c) :
    ∃ C : V ≃ₗ[L] V, ∀ (g : G) (v : V), c g v = C (ρ₀ g (C.symm (ρ₀ g⁻¹ v))) := by
  obtain ⟨B, hB⟩ := exists_aut_conj_inv_of_isTwistedSemilinearCocycle hc
  exact ⟨B.symm, hB⟩

/-- Exact coboundary characterization (`B⁻¹` form) of `IsTwistedSemilinearCocycle` over a finite
Galois extension `L / k`. -/
theorem isTwistedSemilinearCocycle_iff_exists_conj_inv (ρ₀ : Representation k G V)
    [IsSemilinear L ρ₀] (c : G → (V ≃ₗ[L] V)) :
    IsTwistedSemilinearCocycle L ρ₀ c ↔
      ∃ B : V ≃ₗ[L] V, ∀ (g : G) (v : V), c g v = B.symm (ρ₀ g (B (ρ₀ g⁻¹ v))) :=
  ⟨exists_aut_conj_inv_of_isTwistedSemilinearCocycle,
    fun ⟨B, hB⟩ ↦ isTwistedSemilinearCocycle_of_conj_inv B hB⟩

/-- Exact coboundary characterization (`C` form) of `IsTwistedSemilinearCocycle` over a finite
Galois extension `L / k`. -/
theorem isTwistedSemilinearCocycle_iff_exists_conj_symm (ρ₀ : Representation k G V)
    [IsSemilinear L ρ₀] (c : G → (V ≃ₗ[L] V)) :
    IsTwistedSemilinearCocycle L ρ₀ c ↔
      ∃ C : V ≃ₗ[L] V, ∀ (g : G) (v : V), c g v = C (ρ₀ g (C.symm (ρ₀ g⁻¹ v))) :=
  ⟨exists_aut_conj_symm_of_isTwistedSemilinearCocycle,
    fun ⟨C, hC⟩ ↦ isTwistedSemilinearCocycle_of_conj_symm C hC⟩

end SpeiserCocycleTheorem

section MatrixHilbert90Defs

variable {G L ι : Type*} [Group G] [CommRing L] [MulSemiringAction G L]
  [Fintype ι] [DecidableEq ι]

/-- Predicate asserting that `U : G → GL ι L` is a semilinear `1`-cocycle with respect to the
entrywise action of `G` on `GL ι L`: `U (g * h) = U g * g(U h)` for all `g, h : G`. -/
def IsGLSemilinearCocycle (U : G → GL ι L) : Prop :=
  ∀ g h : G, U (g * h) =
    U g * Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) (U h)

/-- Definitional expansion of `Representation.IsGLSemilinearCocycle`. -/
theorem isGLSemilinearCocycle_def (U : G → GL ι L) :
    IsGLSemilinearCocycle U =
      ∀ g h : G, U (g * h) =
        U g * Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) (U h) :=
  (rfl)

/-- Unfolding equivalence for `Representation.IsGLSemilinearCocycle`. -/
@[simp, grind =]
theorem isGLSemilinearCocycle_iff (U : G → GL ι L) :
    IsGLSemilinearCocycle U ↔
      ∀ g h : G, U (g * h) =
        U g * Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) (U h) :=
  Iff.rfl

/-- Every `GL ι L`-valued semilinear `1`-cocycle evaluates to `1` at `1 : G`. -/
theorem IsGLSemilinearCocycle.apply_one {U : G → GL ι L} (hU : IsGLSemilinearCocycle U) :
    U 1 = 1 := by
  have h1 := hU 1 1
  have hmap : Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G L (1 : G)) (U 1) =
      U 1 := by
    ext i j
    simp
  rw [mul_one, hmap] at h1
  simpa using congrArg (fun x ↦ (U 1)⁻¹ * x) h1.symm

/-- Every matrix coboundary `U g = P⁻¹ * g(P)` satisfies `IsGLSemilinearCocycle U`. -/
theorem isGLSemilinearCocycle_of_inv_mul_map {U : G → GL ι L} (P : GL ι L)
    (hP : ∀ g : G, U g =
      P⁻¹ * Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) P) :
    IsGLSemilinearCocycle U := by
  intro g h
  have hmul : Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G L (g * h)) P =
      Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g)
        (Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G L h) P) := by
    ext i j
    simp [mul_smul]
  rw [hP (g * h), hP g, hP h, map_mul, map_inv, hmul]
  group

/-- Every matrix coboundary `U g = Q * g(Q)⁻¹` satisfies `IsGLSemilinearCocycle U`. -/
theorem isGLSemilinearCocycle_of_mul_map_inv {U : G → GL ι L} (Q : GL ι L)
    (hQ : ∀ g : G, U g =
      Q * (Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) Q)⁻¹) :
    IsGLSemilinearCocycle U := by
  refine isGLSemilinearCocycle_of_inv_mul_map Q⁻¹ fun g ↦ ?_
  rw [inv_inv, map_inv, hQ g]

end MatrixHilbert90Defs

section MatrixHilbert90Helpers

private lemma piBasisFun_toGL_symm_apply {L ι : Type*} [Field L] [Fintype ι] [DecidableEq ι]
    (M : GL ι L) (v : ι → L) :
    (Pi.basisFun L ι).toGL.symm M v = Matrix.mulVecLin (M : Matrix ι ι L) v := by
  let aut : (ι → L) ≃ₗ[L] (ι → L) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv L (ι → L))
      (Matrix.GeneralLinearGroup.toLin M)
  have haut : (Pi.basisFun L ι).toGL.symm M = aut := by
    apply (Pi.basisFun L ι).toGL.injective
    rw [MulEquiv.apply_symm_apply]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rw [Module.Basis.coe_toGL]
    simp [aut, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [haut]
  rfl

private lemma pi_ofMulSemiringAction_conj_toGL_symm (k : Type*) {G L ι : Type*}
    [Field k] [Group G] [Field L] [Algebra k L] [MulSemiringAction G L] [SMulCommClass G k L]
    [Fintype ι] [DecidableEq ι] (g : G) (M : GL ι L) (v : ι → L) :
    pi (fun _ : ι ↦ ofMulSemiringAction k G L) g
      ((Pi.basisFun L ι).toGL.symm M
        (pi (fun _ : ι ↦ ofMulSemiringAction k G L) g⁻¹ v)) =
      (Pi.basisFun L ι).toGL.symm
        (Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) M) v := by
  ext i
  rw [pi_apply, ofMulSemiringAction_apply, piBasisFun_toGL_symm_apply,
    piBasisFun_toGL_symm_apply]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, pi_apply,
    ofMulSemiringAction_apply, Matrix.GeneralLinearGroup.map_apply,
    MulSemiringAction.toRingHom_apply]
  change (MulSemiringAction.toRingHom G L g) (∑ x : ι, (M : Matrix ι ι L) i x * (g⁻¹ • v x)) =
    ∑ x : ι, (g • (M : Matrix ι ι L) i x) * v x
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, MulSemiringAction.toRingHom_apply, MulSemiringAction.toRingHom_apply,
    smul_inv_smul]

end MatrixHilbert90Helpers

section MatrixHilbert90

/-- Non-abelian Hilbert's Theorem 90 (`H¹(G, GL ι L) = 1`, `P⁻¹ * g(P)` form): for a finite Galois
group `G` of `L / k` and any finite index type `ι`, every `GL ι L`-valued `1`-cocycle `U` is of the
form `U g = P⁻¹ * g(P)` for some `P : GL ι L`. -/
theorem exists_inv_mul_map_of_isGLSemilinearCocycle (k : Type*) {G L ι : Type*}
    [Field k] [Group G] [Field L] [Algebra k L]
    [MulSemiringAction G L] [IsGaloisGroup G k L] [Finite G]
    [Fintype ι] [DecidableEq ι] {U : G → GL ι L}
    (hU : IsGLSemilinearCocycle U) :
    ∃ P : GL ι L, ∀ g : G, U g =
      P⁻¹ * Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) P := by
  let ρ₀ : Representation k G (ι → L) := pi fun _ : ι ↦ ofMulSemiringAction k G L
  let T : GL ι L ≃* ((ι → L) ≃ₗ[L] (ι → L)) := (Pi.basisFun L ι).toGL.symm
  let c : G → ((ι → L) ≃ₗ[L] (ι → L)) := fun g ↦ T (U g)
  have hc : IsTwistedSemilinearCocycle L ρ₀ c := by
    intro g h v
    change T (U (g * h)) v = T (U g) (ρ₀ g (T (U h) (ρ₀ g⁻¹ v)))
    rw [hU g h, map_mul, mul_apply_eq_comp,
      pi_ofMulSemiringAction_conj_toGL_symm k g (U h) v]
  obtain ⟨B, hB⟩ := exists_aut_conj_inv_of_isTwistedSemilinearCocycle hc
  let P : GL ι L := T.symm B
  have hBP : T P = B := T.apply_symm_apply B
  refine ⟨P, fun g ↦ T.injective <| LinearEquiv.ext fun v ↦ ?_⟩
  rw [map_mul, map_inv, mul_apply_eq_comp]
  change c g v = (T P)⁻¹ (T (Matrix.GeneralLinearGroup.map _ P) v)
  rw [← pi_ofMulSemiringAction_conj_toGL_symm k g P v, hBP]
  exact hB g v

/-- Non-abelian Hilbert's Theorem 90 (`Q * g(Q)⁻¹` form) for `GL ι L`. -/
theorem exists_mul_map_inv_of_isGLSemilinearCocycle (k : Type*) {G L ι : Type*}
    [Field k] [Group G] [Field L] [Algebra k L]
    [MulSemiringAction G L] [IsGaloisGroup G k L] [Finite G]
    [Fintype ι] [DecidableEq ι] {U : G → GL ι L}
    (hU : IsGLSemilinearCocycle U) :
    ∃ Q : GL ι L, ∀ g : G, U g =
      Q * (Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) Q)⁻¹ := by
  obtain ⟨P, hP⟩ := exists_inv_mul_map_of_isGLSemilinearCocycle k hU
  refine ⟨P⁻¹, fun g ↦ ?_⟩
  rw [map_inv, inv_inv, hP g]

/-- Exact coboundary characterization (`P⁻¹ * g(P)` form) of `IsGLSemilinearCocycle` over a finite
Galois extension `L / k`. -/
theorem isGLSemilinearCocycle_iff_exists_inv_mul_map (k : Type*) {G L ι : Type*}
    [Field k] [Group G] [Field L] [Algebra k L]
    [MulSemiringAction G L] [IsGaloisGroup G k L] [Finite G]
    [Fintype ι] [DecidableEq ι] (U : G → GL ι L) :
    IsGLSemilinearCocycle U ↔
      ∃ P : GL ι L, ∀ g : G, U g =
        P⁻¹ * Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) P :=
  ⟨exists_inv_mul_map_of_isGLSemilinearCocycle k,
    fun ⟨P, hP⟩ ↦ isGLSemilinearCocycle_of_inv_mul_map P hP⟩

/-- Exact coboundary characterization (`Q * g(Q)⁻¹` form) of `IsGLSemilinearCocycle` over a finite
Galois extension `L / k`. -/
theorem isGLSemilinearCocycle_iff_exists_mul_map_inv (k : Type*) {G L ι : Type*}
    [Field k] [Group G] [Field L] [Algebra k L]
    [MulSemiringAction G L] [IsGaloisGroup G k L] [Finite G]
    [Fintype ι] [DecidableEq ι] (U : G → GL ι L) :
    IsGLSemilinearCocycle U ↔
      ∃ Q : GL ι L, ∀ g : G, U g =
        Q * (Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) Q)⁻¹ :=
  ⟨exists_mul_map_inv_of_isGLSemilinearCocycle k,
    fun ⟨Q, hQ⟩ ↦ isGLSemilinearCocycle_of_mul_map_inv Q hQ⟩

end MatrixHilbert90

/-! ### 4. Dedekind faithfulness and the Galois skew-algebra isomorphism -/

section GaloisSkewToEnd

variable (k G L : Type*) [CommSemiring k] [Semiring L] [Algebra k L]
  [Monoid G] [MulSemiringAction G L] [SMulCommClass G k L]

/-- The canonical `k`-algebra homomorphism `SkewMonoidAlgebra L G →ₐ[k] Module.End k L` associated
to the tautological `L`-semilinear action of `G` on `L`, sending `single g a` to `x ↦ a * (g • x)`.
-/
noncomputable def galoisSkewToEnd : SkewMonoidAlgebra L G →ₐ[k] Module.End k L :=
  (ofMulSemiringAction k G L).toSkewAlgHom L

/-- Definitional expansion of `Representation.galoisSkewToEnd`. -/
theorem galoisSkewToEnd_def :
    galoisSkewToEnd k G L = (ofMulSemiringAction k G L).toSkewAlgHom L :=
  (rfl)

variable {k G L} in
/-- Action of `Representation.galoisSkewToEnd` on a basis monomial `SkewMonoidAlgebra.single g a`.
-/
@[simp, grind =]
theorem galoisSkewToEnd_single (g : G) (a x : L) :
    galoisSkewToEnd k G L (SkewMonoidAlgebra.single g a) x = a * (g • x) := by
  rw [galoisSkewToEnd_def, toSkewAlgHom_single, ofMulSemiringAction_apply, smul_eq_mul]

variable {k G L} in
/-- Pointwise evaluation of `galoisSkewToEnd k G L` as a finitely supported sum
`∑_{g ∈ G} a_g * (g • x)`. -/
theorem galoisSkewToEnd_apply (f : SkewMonoidAlgebra L G) (x : L) :
    galoisSkewToEnd k G L f x = f.coeff.sum fun g a ↦ a * (g • x) := by
  conv_lhs => rw [← SkewMonoidAlgebra.sum_coeff_single f]
  rw [map_finsuppSum]
  simp [Finsupp.sum]

end GaloisSkewToEnd

section DedekindFaithfulness

variable (k G L : Type*) [CommRing k] [Field L] [Algebra k L]
  [Monoid G] [MulSemiringAction G L] [SMulCommClass G k L] [FaithfulSMul G L]

/-- Dedekind faithfulness: when a monoid `G` acts faithfully by `k`-algebra endomorphisms on a
field `L`, the canonical `k`-algebra homomorphism
`galoisSkewToEnd k G L : SkewMonoidAlgebra L G →ₐ[k] Module.End k L` is injective. -/
theorem galoisSkewToEnd_injective : Function.Injective (galoisSkewToEnd k G L) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hli := (linearIndependent_monoidHom L L).comp
    (fun g : G ↦ (MulSemiringAction.toRingHom G L g : L →* L))
    fun g₁ g₂ hg ↦ eq_of_smul_eq_smul fun a ↦ DFunLike.congr_fun hg a
  have hcomb : Finsupp.linearCombination L
      (fun g : G ↦ ⇑(MulSemiringAction.toRingHom G L g : L →* L)) f.coeff = 0 := by
    ext x
    have hx := LinearMap.congr_fun hf x
    rw [galoisSkewToEnd_apply, LinearMap.zero_apply] at hx
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using hx
  exact SkewMonoidAlgebra.coeff_eq_zero.mp (linearIndependent_iff.mp hli f.coeff hcomb)

end DedekindFaithfulness

section GaloisSkewAlgEquiv

variable (k G L : Type*) [Field k] [Group G] [Field L] [Algebra k L]
  [MulSemiringAction G L] [IsGaloisGroup G k L] [Finite G]

/-- Finite-dimensionality of `SkewMonoidAlgebra L G` over `k` when `G` is a finite Galois group
for `L / k`. -/
instance instFiniteDimensionalSkewMonoidAlgebra :
    FiniteDimensional k (SkewMonoidAlgebra L G) := by
  have := IsGaloisGroup.finiteDimensional G k L
  let _ := Fintype.ofFinite G
  have : FiniteDimensional L (SkewMonoidAlgebra L G) :=
    LinearEquiv.finiteDimensional (SkewMonoidAlgebra.coeffLinearEquiv (S := L)).symm
  exact FiniteDimensional.trans k L (SkewMonoidAlgebra L G)

/-- Dimension formula `finrank k (SkewMonoidAlgebra L G) = finrank k L * Nat.card G`. -/
theorem finrank_skewMonoidAlgebra_eq_mul_card :
    Module.finrank k (SkewMonoidAlgebra L G) = Module.finrank k L * Nat.card G := by
  have := IsGaloisGroup.finiteDimensional G k L
  let _ := Fintype.ofFinite G
  rw [← Module.finrank_mul_finrank k L (SkewMonoidAlgebra L G),
    LinearEquiv.finrank_eq (SkewMonoidAlgebra.coeffLinearEquiv (S := L)),
    Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

/-- Dimension formula `finrank k (SkewMonoidAlgebra L G) = finrank k L ^ 2`. -/
theorem finrank_skewMonoidAlgebra_eq_sq :
    Module.finrank k (SkewMonoidAlgebra L G) = Module.finrank k L ^ 2 := by
  rw [finrank_skewMonoidAlgebra_eq_mul_card, IsGaloisGroup.card_eq_finrank G k L, sq]

/-- Dimension equality `finrank k (SkewMonoidAlgebra L G) = finrank k (Module.End k L)`. -/
theorem finrank_skewMonoidAlgebra_eq_finrank_end :
    Module.finrank k (SkewMonoidAlgebra L G) = Module.finrank k (Module.End k L) := by
  have := IsGaloisGroup.finiteDimensional G k L
  rw [finrank_skewMonoidAlgebra_eq_sq, Module.finrank_linearMap, sq]

/-- Bijectivity of `galoisSkewToEnd k G L : SkewMonoidAlgebra L G →ₐ[k] Module.End k L` for a
finite Galois group `G` of `L / k`. -/
theorem galoisSkewToEnd_bijective : Function.Bijective (galoisSkewToEnd k G L) := by
  have : FaithfulSMul G L := IsGaloisGroup.faithful k
  have := IsGaloisGroup.finiteDimensional G k L
  have hinj : Function.Injective (galoisSkewToEnd k G L).toLinearMap :=
    galoisSkewToEnd_injective k G L
  have hsurj : Function.Surjective (galoisSkewToEnd k G L).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_skewMonoidAlgebra_eq_finrank_end k G L)).mp hinj
  exact ⟨hinj, hsurj⟩

/-- The Galois skew-algebra isomorphism `SkewMonoidAlgebra L G ≃ₐ[k] Module.End k L` for a finite
Galois group `G` of `L / k`. -/
noncomputable def galoisSkewAlgEquivEnd : SkewMonoidAlgebra L G ≃ₐ[k] Module.End k L :=
  AlgEquiv.ofBijective (galoisSkewToEnd k G L) (galoisSkewToEnd_bijective k G L)

/-- Definitional expansion of `Representation.galoisSkewAlgEquivEnd`. -/
theorem galoisSkewAlgEquivEnd_def :
    galoisSkewAlgEquivEnd k G L =
      AlgEquiv.ofBijective (galoisSkewToEnd k G L) (galoisSkewToEnd_bijective k G L) :=
  (rfl)

/-- Underlying `k`-algebra homomorphism of `Representation.galoisSkewAlgEquivEnd`. -/
@[simp]
theorem galoisSkewAlgEquivEnd_toAlgHom :
    (galoisSkewAlgEquivEnd k G L).toAlgHom = galoisSkewToEnd k G L :=
  (rfl)

variable {k G L} in
/-- Action of `Representation.galoisSkewAlgEquivEnd` on a basis monomial
`SkewMonoidAlgebra.single g a`. -/
@[simp, grind =]
theorem galoisSkewAlgEquivEnd_single (g : G) (a x : L) :
    galoisSkewAlgEquivEnd k G L (SkewMonoidAlgebra.single g a) x = a * (g • x) :=
  galoisSkewToEnd_single g a x

variable {k G L} in
/-- Pointwise formula for `Representation.galoisSkewAlgEquivEnd`. -/
theorem galoisSkewAlgEquivEnd_apply (f : SkewMonoidAlgebra L G) (x : L) :
    galoisSkewAlgEquivEnd k G L f x = f.coeff.sum fun g a ↦ a * (g • x) :=
  galoisSkewToEnd_apply f x

end GaloisSkewAlgEquiv

/-! ### 5. Domain-authentic `[Nontrivial]` non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Active `[Nontrivial]` witness for the Galois skew-algebra isomorphism over `ℂ / ℝ`:
`SkewMonoidAlgebra ℂ (ℂ ≃ₐ[ℝ] ℂ) ≃ₐ[ℝ] Module.End ℝ ℂ` is a `4`-dimensional `ℝ`-algebra
isomorphism sending `single Complex.conjAe Complex.I` to `z ↦ I * star z`. -/
theorem exists_nontrivial_complex_galoisSkewAlgEquivEnd :
    Nontrivial (SkewMonoidAlgebra ℂ (ℂ ≃ₐ[ℝ] ℂ)) ∧
      Module.finrank ℝ (SkewMonoidAlgebra ℂ (ℂ ≃ₐ[ℝ] ℂ)) = 4 ∧
      ∃ e : SkewMonoidAlgebra ℂ (ℂ ≃ₐ[ℝ] ℂ) ≃ₐ[ℝ] Module.End ℝ ℂ,
        e (SkewMonoidAlgebra.single Complex.conjAe Complex.I) Complex.I = 1 := by
  refine ⟨inferInstance, ?_, galoisSkewAlgEquivEnd ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ, ?_⟩
  · rw [finrank_skewMonoidAlgebra_eq_sq, Complex.finrank_real_complex]
    norm_num
  · rw [galoisSkewAlgEquivEnd_single]
    change Complex.I * Complex.conjAe Complex.I = 1
    simp

/-- Active `[Nontrivial]` witness for non-abelian Hilbert 90 on `GL (Fin 2) ℂ`: there exists a
non-trivial `1`-cocycle `U : (ℂ ≃ₐ[ℝ] ℂ) → GL (Fin 2) ℂ` (`U Complex.conjAe ≠ 1`) together with its
explicit coboundary trivialization `U g = P⁻¹ * g(P)`. -/
theorem exists_nontrivial_isGLSemilinearCocycle_complex :
    ∃ U : (ℂ ≃ₐ[ℝ] ℂ) → GL (Fin 2) ℂ,
      Nontrivial (GL (Fin 2) ℂ) ∧
        IsGLSemilinearCocycle U ∧
        U Complex.conjAe ≠ 1 ∧
        ∃ P : GL (Fin 2) ℂ, ∀ g : ℂ ≃ₐ[ℝ] ℂ,
          U g = P⁻¹ * Matrix.GeneralLinearGroup.map
            (MulSemiringAction.toRingHom (ℂ ≃ₐ[ℝ] ℂ) ℂ g) P := by
  let P₀ : GL (Fin 2) ℂ :=
    Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 Complex.I Complex.I_ne_zero)
  let U : (ℂ ≃ₐ[ℝ] ℂ) → GL (Fin 2) ℂ := fun g ↦
    P₀⁻¹ * Matrix.GeneralLinearGroup.map (MulSemiringAction.toRingHom (ℂ ≃ₐ[ℝ] ℂ) ℂ g) P₀
  have hU : IsGLSemilinearCocycle U := isGLSemilinearCocycle_of_inv_mul_map P₀ (fun _ ↦ rfl)
  have hne : U Complex.conjAe ≠ 1 := by
    intro h1
    have h00 := congrArg (fun M : GL (Fin 2) ℂ ↦ (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h1
    have hcalc : ((U Complex.conjAe : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = -1 := by
      simp only [U, P₀, Matrix.GeneralLinearGroup.coe_mul, ← map_inv,
        Matrix.GeneralLinearGroup.coe_scalar]
      change (Matrix.scalar (Fin 2) ((Units.mk0 Complex.I Complex.I_ne_zero)⁻¹ : ℂ) *
        ((Matrix.GeneralLinearGroup.map
          (MulSemiringAction.toRingHom (ℂ ≃ₐ[ℝ] ℂ) ℂ Complex.conjAe)
            (Matrix.GeneralLinearGroup.scalar (Fin 2)
              (Units.mk0 Complex.I Complex.I_ne_zero)) : GL (Fin 2) ℂ) :
                Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = -1
      rw [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two]
      simp [Matrix.GeneralLinearGroup.map_apply]
    rw [hcalc, Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply_eq] at h00
    exact absurd (congrArg Complex.re h00) (by norm_num)
  exact ⟨U, ⟨⟨U Complex.conjAe, 1, hne⟩⟩, hU, hne,
    (isGLSemilinearCocycle_iff_exists_inv_mul_map ℝ U).mp hU⟩

/-- Non-tautology witness on `[Nontrivial (GL (Fin 2) ℂ)]`: there exists a map
`U : (ℂ ≃ₐ[ℝ] ℂ) → GL (Fin 2) ℂ` that fails `IsGLSemilinearCocycle`. -/
theorem exists_nontrivial_not_isGLSemilinearCocycle_complex :
    ∃ U : (ℂ ≃ₐ[ℝ] ℂ) → GL (Fin 2) ℂ,
      Nontrivial (GL (Fin 2) ℂ) ∧ ¬ IsGLSemilinearCocycle U := by
  obtain ⟨_, hnt, _, _, _⟩ := exists_nontrivial_isGLSemilinearCocycle_complex
  let U : (ℂ ≃ₐ[ℝ] ℂ) → GL (Fin 2) ℂ := fun _ ↦
    Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 Complex.I Complex.I_ne_zero)
  refine ⟨U, hnt, fun hU ↦ ?_⟩
  have h1 := congrArg (fun M : GL (Fin 2) ℂ ↦ (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hU.apply_one
  have hre := congrArg Complex.re h1
  simp [U] at hre

/-- Non-vacuity and non-tautology witnesses for `IsTwistedSemilinearCocycle` on nontrivial `ℂ`:
there exist both a non-identity twisted `1`-cocycle and a map failing the twisted `1`-cocycle law.
-/
theorem exists_nontrivial_twistedSemilinearCocycle_and_not_complex :
    Nontrivial ℂ ∧
      (∃ c : (ℂ ≃ₐ[ℝ] ℂ) → (ℂ ≃ₗ[ℂ] ℂ),
        IsTwistedSemilinearCocycle ℂ (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ) c ∧
          c Complex.conjAe ≠ LinearEquiv.refl ℂ ℂ) ∧
      (∃ c : (ℂ ≃ₐ[ℝ] ℂ) → (ℂ ≃ₗ[ℂ] ℂ),
        ¬ IsTwistedSemilinearCocycle ℂ (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ) c) := by
  let ρ₀ := ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ
  let B : ℂ ≃ₗ[ℂ] ℂ := LinearEquiv.smulOfUnit (Units.mk0 Complex.I Complex.I_ne_zero)
  let c₁ : (ℂ ≃ₐ[ℝ] ℂ) → (ℂ ≃ₗ[ℂ] ℂ) := fun g ↦
    LinearEquiv.ofLinearMap
      { toFun := fun z ↦ B.symm (ρ₀ g (B (ρ₀ g⁻¹ z)))
        map_add' := fun x y ↦ by simp
        map_smul' := fun a z ↦ by
          rw [RingHom.id_apply, ρ₀.apply_smul_of_isSemilinear ℂ g⁻¹ a z, map_smul,
            ρ₀.apply_smul_of_isSemilinear ℂ g (g⁻¹ • a), smul_inv_smul, map_smul] }
      { toFun := fun z ↦ ρ₀ g (B.symm (ρ₀ g⁻¹ (B z)))
        map_add' := fun x y ↦ by simp
        map_smul' := fun a z ↦ by
          rw [RingHom.id_apply, map_smul, ρ₀.apply_smul_of_isSemilinear ℂ g⁻¹ a (B z), map_smul,
            ρ₀.apply_smul_of_isSemilinear ℂ g (g⁻¹ • a), smul_inv_smul] }
      (LinearMap.ext fun z ↦ by simp [ρ₀.inv_self_apply, ρ₀.self_inv_apply])
      (LinearMap.ext fun z ↦ by simp [ρ₀.inv_self_apply, ρ₀.self_inv_apply])
  have hc₁_apply : ∀ (g : ℂ ≃ₐ[ℝ] ℂ) (z : ℂ), c₁ g z = B.symm (ρ₀ g (B (ρ₀ g⁻¹ z))) :=
    fun _ _ ↦ rfl
  refine ⟨inferInstance, ⟨c₁, isTwistedSemilinearCocycle_of_conj_inv B hc₁_apply, ?_⟩,
    ⟨fun _ ↦ B, ?_⟩⟩
  · intro hrefl
    have h1 := congrArg (fun e : ℂ ≃ₗ[ℂ] ℂ ↦ e 1) hrefl
    have hcalc : c₁ Complex.conjAe 1 = -1 := by
      rw [hc₁_apply]
      have hinv1 : ρ₀ Complex.conjAe⁻¹ (1 : ℂ) = 1 := by simp [ρ₀]
      have hB1 : B 1 = Complex.I := by simp [B, LinearEquiv.smulOfUnit_apply]
      have hconjI : ρ₀ Complex.conjAe Complex.I = -Complex.I := by simp [ρ₀]
      rw [hinv1, hB1, hconjI, map_neg, ← hB1, LinearEquiv.symm_apply_apply]
    rw [hcalc, LinearEquiv.refl_apply] at h1
    exact absurd (congrArg Complex.re h1) (by norm_num)
  · intro hc
    have h1 : B 1 = 1 := hc.apply_one 1
    have hB1 : B 1 = Complex.I := by simp [B, LinearEquiv.smulOfUnit_apply]
    rw [hB1] at h1
    exact absurd (congrArg Complex.im h1) (by norm_num)

end Witnesses

end Representation

module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.NormNum

/-!
# Weil-Deligne Representations and Automatic Nilpotency of Monodromy

This module develops the algebraic theory of Weil-Deligne representations `(r, N)` of a group `W`
over a field `K` with respect to a norm character `normChar : W →* Kˣ`, following:

* P. Deligne (1973), *Les constantes des equations fonctionnelles des fonctions L*, Lecture Notes
  in Mathematics, Vol. 349, pp. 501-597.
* J. Tate (1979), *Number theoretic background*, Automorphic Forms, Representations and
  L-functions, Proc. Sympos. Pure Math., Vol. 33, Part 2, pp. 3-26.
* A. Caraiani (2012), *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Mathematical Journal, Vol. 161, No. 12, pp. 2311-2413, Section 2.1.

## Main declarations

* `GaloisRepresentations.WeilDeligneRep`: linear group action `weilRep` paired with nilpotent
  `monodromy` satisfying `(weilRep w) ∘ N = normChar w • (N ∘ weilRep w)`.
* `GaloisRepresentations.WeilDeligneRep.frob_monodromy_pow`,
  `GaloisRepresentations.WeilDeligneRep.WeilDeligneSubmodule`,
  `GaloisRepresentations.WeilDeligneRep.WeilDeligneHom`, and
  `GaloisRepresentations.WeilDeligneRep.WeilDeligneEquiv`: iterated power laws, invariant
  kernel/image filtrations, morphisms, equivalences, and `monodromyNilpotencyIndex`.
* `GaloisRepresentations.WeilDeligneRep.weilDeligneTwist`,
  `GaloisRepresentations.WeilDeligneRep.weilDeligneDirectSum`, and
  `GaloisRepresentations.WeilDeligneRep.weilDeligneDual`: character twists, direct sums, and
  contragredients preserving `normChar`.
* `GaloisRepresentations.WeilDeligneRep.trace_monodromy_pow_eq_zero` and
  `GaloisRepresentations.WeilDeligneRep.monodromy_nilpotent_of_non_root_of_unity`: vanishing of
  positive power traces and sharp automatic nilpotency `N ^ finrank = 0`.
* `GaloisRepresentations.WeilDeligneRep.unramifiedWeilDeligne`,
  `GaloisRepresentations.WeilDeligneRep.steinbergBlock`,
  `GaloisRepresentations.WeilDeligneRep.scalar_frobenius_forces_zero_monodromy`,
  `GaloisRepresentations.WeilDeligneRep.root_of_unity_allows_invertible_intertwiner`, and
  `GaloisRepresentations.WeilDeligneRep.forall_intertwiner_nilpotent_iff_non_root_of_unity`:
  concrete ground producers, sharpness counterexamples, and non-root-of-unity characterization.

## Source correspondence

`def:wd-rep`, `prop:wd-basic-comm`, `prop:wd-frob-pow`, `prop:wd-ker-range-inv`,
`def:wd-submodule`, `def:wd-hom-equiv`, `prop:wd-nilpotency-index`, `def:wd-twist`,
`def:wd-direct-sum`, `prop:wd-direct-sum-index`, `def:wd-dual`, `prop:wd-dual-twist`,
`lem:wd-eigenvector-orbit`, `thm:wd-trace-pow-zero`, `thm:wd-automatic-nilpotency`,
`cor:wd-of-non-root`, `def:wd-unramified`, `def:wd-steinberg`, `thm:wd-steinberg-index`,
`ex:wd-padic-steinberg`, `thm:wd-scalar-frob`, `thm:wd-root-of-unity-counterexample`,
`thm:wd-non-root-iff`.
-/

@[expose] public section

namespace GaloisRepresentations

/-- A Weil-Deligne representation `(r, N)` of a group `W` on a `K`-vector space `V` with respect
to a multiplicative norm character `normChar : W →* Kˣ`, consisting of a linear group action
`weilRep : W →* (V ≃ₗ[K] V)` and a nilpotent monodromy endomorphism `monodromy : V →ₗ[K] V`
satisfying `(weilRep w) ∘ N = normChar w • (N ∘ weilRep w)` for every `w : W`. -/
structure WeilDeligneRep (W K V : Type*) [Group W] [Field K] [AddCommGroup V] [Module K V] where
  /-- The local norm character `w ↦ ‖w‖` valued in `Kˣ`. -/
  normChar : W →* Kˣ
  /-- The underlying group homomorphism from `W` into `K`-linear automorphisms of `V`. -/
  weilRep : W →* (V ≃ₗ[K] V)
  /-- The nilpotent monodromy operator `N : V →ₗ[K] V`. -/
  monodromy : V →ₗ[K] V
  /-- Nilpotency of the monodromy endomorphism `N`. -/
  nilpotent : IsNilpotent monodromy
  /-- Fundamental Frobenius-monodromy commutation law `r(w) ∘ N = ‖w‖ • (N ∘ r(w))`. -/
  frob_monodromy : ∀ w : W,
    (weilRep w).toLinearMap.comp monodromy =
      (normChar w : K) • (monodromy.comp (weilRep w).toLinearMap)

end GaloisRepresentations

namespace GaloisRepresentations.WeilDeligneRep

/-!
### 1. Basic Identities, Kernel/Image Filtrations, and Morphisms
-/

section BasicIdentities

variable {W K V : Type*} [Group W] [Field K] [AddCommGroup V] [Module K V]

/-- Two Weil-Deligne representations are equal when their norm characters, group representations,
and monodromy endomorphisms agree. -/
theorem ext {R₁ R₂ : WeilDeligneRep W K V} (hnorm : R₁.normChar = R₂.normChar)
    (hweil : R₁.weilRep = R₂.weilRep) (hmono : R₁.monodromy = R₂.monodromy) : R₁ = R₂ := by
  cases R₁
  cases R₂
  cases hnorm
  cases hweil
  cases hmono
  rfl

/-- The identity group element acts as the identity vector-space automorphism. -/
theorem weilRep_one_apply (R : WeilDeligneRep W K V) (v : V) : R.weilRep 1 v = v := by
  rw [map_one]
  rfl

/-- Group multiplication acts by composition of `K`-linear automorphisms. -/
theorem weilRep_mul_apply (R : WeilDeligneRep W K V) (w₁ w₂ : W) (v : V) :
    R.weilRep (w₁ * w₂) v = R.weilRep w₁ (R.weilRep w₂ v) := by
  rw [map_mul]
  rfl

/-- The inverse linear equivalence `(R.weilRep w).symm` agrees with `R.weilRep w⁻¹`. -/
theorem weilRep_symm_eq_inv (R : WeilDeligneRep W K V) (w : W) :
    (R.weilRep w).symm = R.weilRep w⁻¹ := by
  rw [map_inv]
  rfl

/-- Applying `w⁻¹` followed by `w` cancels to the identity on `V`. -/
theorem weilRep_mul_inv_apply (R : WeilDeligneRep W K V) (w : W) (v : V) :
    R.weilRep w (R.weilRep w⁻¹ v) = v := by
  rw [← R.weilRep_mul_apply, mul_inv_cancel, R.weilRep_one_apply]

/-- Applying `w` followed by `w⁻¹` cancels to the identity on `V`. -/
theorem weilRep_inv_mul_apply (R : WeilDeligneRep W K V) (w : W) (v : V) :
    R.weilRep w⁻¹ (R.weilRep w v) = v := by
  rw [← R.weilRep_mul_apply, inv_mul_cancel, R.weilRep_one_apply]

/-- Pointwise form of the Frobenius-monodromy relation:
`r(w)(N v) = ‖w‖ • N (r(w) v)`. -/
theorem weilRep_monodromy_apply (R : WeilDeligneRep W K V) (w : W) (v : V) :
    R.weilRep w (R.monodromy v) = (R.normChar w : K) • R.monodromy (R.weilRep w v) :=
  LinearMap.congr_fun (R.frob_monodromy w) v

/-- Inverse-Frobenius commutation identity:
`N (r(w⁻¹) v) = ‖w‖ • r(w⁻¹) (N v)`. -/
theorem monodromy_weilRep_inv_apply (R : WeilDeligneRep W K V) (w : W) (v : V) :
    R.monodromy (R.weilRep w⁻¹ v) = (R.normChar w : K) • R.weilRep w⁻¹ (R.monodromy v) := by
  have h := R.weilRep_monodromy_apply w (R.weilRep w⁻¹ v)
  rw [R.weilRep_mul_inv_apply] at h
  have h' := congrArg (R.weilRep w⁻¹) h
  rw [R.weilRep_inv_mul_apply, map_smul] at h'
  exact h'

/-- Conjugation form of the Frobenius-monodromy relation:
`r(w) ∘ₗ N ∘ₗ r(w⁻¹) = ‖w‖ • N`. -/
theorem conj_monodromy (R : WeilDeligneRep W K V) (w : W) :
    (R.weilRep w).toLinearMap.comp (R.monodromy.comp (R.weilRep w⁻¹).toLinearMap) =
      (R.normChar w : K) • R.monodromy := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply]
  rw [R.weilRep_monodromy_apply, R.weilRep_mul_inv_apply]

/-- Iterated Frobenius-monodromy power law: for every `w : W` and `k : ℕ`,
`r(w) ∘ N^k = ‖w‖^k • (N^k ∘ r(w))`. -/
theorem frob_monodromy_pow (R : WeilDeligneRep W K V) (w : W) (k : ℕ) :
    (R.weilRep w).toLinearMap.comp (R.monodromy ^ k) =
      ((R.normChar w : K) ^ k) • ((R.monodromy ^ k).comp (R.weilRep w).toLinearMap) := by
  induction k with
  | zero =>
    refine LinearMap.ext fun _ ↦ ?_
    rw [pow_zero, pow_zero, one_smul]
    rfl
  | succ k ih =>
    refine LinearMap.ext fun v ↦ ?_
    rw [pow_succ', pow_succ]
    change R.weilRep w (R.monodromy ((R.monodromy ^ k) v)) =
      ((R.normChar w : K) ^ k * (R.normChar w : K)) •
        R.monodromy ((R.monodromy ^ k) (R.weilRep w v))
    rw [R.weilRep_monodromy_apply]
    have ih_v := LinearMap.congr_fun ih v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] at ih_v
    rw [ih_v, map_smul, smul_smul, mul_comm]

/-- Pointwise iterated Frobenius-monodromy power law:
`r(w)(N^k v) = ‖w‖^k • N^k (r(w) v)`. -/
theorem weilRep_monodromy_pow_apply (R : WeilDeligneRep W K V) (w : W) (k : ℕ) (v : V) :
    R.weilRep w ((R.monodromy ^ k) v) =
      ((R.normChar w : K) ^ k) • (R.monodromy ^ k) (R.weilRep w v) :=
  LinearMap.congr_fun (R.frob_monodromy_pow w k) v

/-- Every kernel stage `ker (monodromy ^ k)` is preserved by `weilRep w` for all `w : W`. -/
theorem weilRep_mem_ker_monodromy_pow (R : WeilDeligneRep W K V) (w : W) (k : ℕ) {v : V}
    (hv : v ∈ LinearMap.ker (R.monodromy ^ k)) :
    R.weilRep w v ∈ LinearMap.ker (R.monodromy ^ k) := by
  rw [LinearMap.mem_ker] at hv ⊢
  have h := R.weilRep_monodromy_pow_apply w k v
  rw [hv, map_zero] at h
  have hunit : IsUnit ((R.normChar w : K) ^ k) := (R.normChar w).isUnit.pow k
  exact (smul_eq_zero.mp h.symm).resolve_left hunit.ne_zero

/-- Every image stage `range (monodromy ^ k)` is preserved by `weilRep w` for all `w : W`. -/
theorem weilRep_mem_range_monodromy_pow (R : WeilDeligneRep W K V) (w : W) (k : ℕ) {v : V}
    (hv : v ∈ LinearMap.range (R.monodromy ^ k)) :
    R.weilRep w v ∈ LinearMap.range (R.monodromy ^ k) := by
  rcases LinearMap.mem_range.mp hv with ⟨u, rfl⟩
  rw [R.weilRep_monodromy_pow_apply, ← map_smul]
  exact LinearMap.mem_range_self (R.monodromy ^ k) (((R.normChar w : K) ^ k) • R.weilRep w u)

end BasicIdentities

/-!
### 1B. Invariant Submodules, Subrepresentations, and Quotients
-/

section Submodules

variable {W K V : Type*} [Group W] [Field K] [AddCommGroup V] [Module K V]

/-- A `WeilDeligneSubmodule` of `R : WeilDeligneRep W K V` is a `K`-submodule of `V` invariant
under both `R.weilRep w` for all `w : W` and `R.monodromy`. -/
structure WeilDeligneSubmodule (R : WeilDeligneRep W K V) where
  /-- The underlying `K`-linear subspace of `V`. -/
  submodule : Submodule K V
  /-- Stability under `R.weilRep w` for every `w : W`. -/
  weilRep_mem : ∀ (w : W) {v : V}, v ∈ submodule → R.weilRep w v ∈ submodule
  /-- Stability under the monodromy operator `R.monodromy`. -/
  monodromy_mem : ∀ {v : V}, v ∈ submodule → R.monodromy v ∈ submodule

namespace WeilDeligneSubmodule

/-- Two `WeilDeligneSubmodule`s coincide when their underlying `K`-submodules coincide. -/
theorem ext {R : WeilDeligneRep W K V} {S₁ S₂ : WeilDeligneSubmodule R}
    (h : S₁.submodule = S₂.submodule) : S₁ = S₂ := by
  cases S₁
  cases S₂
  cases h
  rfl

private lemma restrictMonodromy_pow_val {R : WeilDeligneRep W K V} (S : WeilDeligneSubmodule R)
    (k : ℕ) (x : S.submodule) :
    (((R.monodromy.restrict (fun _ hv ↦ S.monodromy_mem hv)) ^ k) x).1 =
      (R.monodromy ^ k) x.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change R.monodromy (((R.monodromy.restrict (fun _ hv ↦ S.monodromy_mem hv)) ^ k) x).1 =
      R.monodromy ((R.monodromy ^ k) x.1)
    rw [ih]

/-- The subrepresentation of `R` induced on an invariant subspace `S`. -/
def restrict {R : WeilDeligneRep W K V} (S : WeilDeligneSubmodule R) :
    WeilDeligneRep W K S.submodule where
  normChar := R.normChar
  weilRep :=
    { toFun := fun w ↦
        { toFun := fun x ↦ ⟨R.weilRep w x.1, S.weilRep_mem w x.2⟩
          map_add' := fun x y ↦ Subtype.ext (map_add (R.weilRep w) x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (map_smul (R.weilRep w) c x.1)
          invFun := fun x ↦ ⟨R.weilRep w⁻¹ x.1, S.weilRep_mem w⁻¹ x.2⟩
          left_inv := fun x ↦ Subtype.ext (R.weilRep_inv_mul_apply w x.1)
          right_inv := fun x ↦ Subtype.ext (R.weilRep_mul_inv_apply w x.1) }
      map_one' := LinearEquiv.ext fun x ↦ Subtype.ext (R.weilRep_one_apply x.1)
      map_mul' := fun w₁ w₂ ↦ LinearEquiv.ext fun x ↦ Subtype.ext (R.weilRep_mul_apply w₁ w₂ x.1) }
  monodromy := R.monodromy.restrict (fun _ hv ↦ S.monodromy_mem hv)
  nilpotent := by
    rcases R.nilpotent with ⟨m, hm⟩
    refine ⟨m, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
    rw [S.restrictMonodromy_pow_val m x, hm]
    rfl
  frob_monodromy w := LinearMap.ext fun x ↦ Subtype.ext (R.weilRep_monodromy_apply w x.1)

end WeilDeligneSubmodule

/-- The `k`-th kernel stage `ker (monodromy ^ k)` packaged as a `WeilDeligneSubmodule`. -/
def kerMonodromyPowSubmodule (R : WeilDeligneRep W K V) (k : ℕ) : WeilDeligneSubmodule R where
  submodule := LinearMap.ker (R.monodromy ^ k)
  weilRep_mem := fun w _ hv ↦ R.weilRep_mem_ker_monodromy_pow w k hv
  monodromy_mem := fun {v} hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢
    have hEq : (R.monodromy ^ k) (R.monodromy v) = R.monodromy ((R.monodromy ^ k) v) := by
      change (R.monodromy ^ k * R.monodromy) v = (R.monodromy * R.monodromy ^ k) v
      rw [← pow_succ, ← pow_succ']
    rw [hEq, hv, map_zero]

/-- The `k`-th image stage `range (monodromy ^ k)` packaged as a `WeilDeligneSubmodule`. -/
def rangeMonodromyPowSubmodule (R : WeilDeligneRep W K V) (k : ℕ) : WeilDeligneSubmodule R where
  submodule := LinearMap.range (R.monodromy ^ k)
  weilRep_mem := fun w _ hv ↦ R.weilRep_mem_range_monodromy_pow w k hv
  monodromy_mem := fun {v} hv ↦ by
    rcases LinearMap.mem_range.mp hv with ⟨u, rfl⟩
    have hEq : R.monodromy ((R.monodromy ^ k) u) = (R.monodromy ^ k) (R.monodromy u) := by
      change (R.monodromy * R.monodromy ^ k) u = (R.monodromy ^ k * R.monodromy) u
      rw [← pow_succ', ← pow_succ]
    rw [hEq]
    exact LinearMap.mem_range_self (R.monodromy ^ k) (R.monodromy u)

end Submodules

/-!
### 1C. Morphisms, Equivalences, and Invariance of Nilpotency Index
-/

section Morphisms

variable {W K V₁ V₂ V₃ : Type*} [Group W] [Field K]
variable [AddCommGroup V₁] [Module K V₁]
variable [AddCommGroup V₂] [Module K V₂]
variable [AddCommGroup V₃] [Module K V₃]

/-- A morphism `WeilDeligneHom R₁ R₂` between Weil-Deligne representations over the same group `W`
and field `K` is a `K`-linear map intertwining both `weilRep w` and `monodromy`. -/
structure WeilDeligneHom (R₁ : WeilDeligneRep W K V₁) (R₂ : WeilDeligneRep W K V₂) where
  /-- The underlying `K`-linear map `V₁ →ₗ[K] V₂`. -/
  toLinearMap : V₁ →ₗ[K] V₂
  /-- Equivariance under the Weil group action. -/
  map_weilRep : ∀ (w : W) (v : V₁), toLinearMap (R₁.weilRep w v) = R₂.weilRep w (toLinearMap v)
  /-- Commutation with the monodromy endomorphisms. -/
  map_monodromy : ∀ v : V₁, toLinearMap (R₁.monodromy v) = R₂.monodromy (toLinearMap v)

namespace WeilDeligneHom

/-- `FunLike` structure on `WeilDeligneHom` via the underlying linear map. -/
instance instFunLike {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂} :
    FunLike (WeilDeligneHom R₁ R₂) V₁ V₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f
    cases g
    cases DFunLike.coe_injective h
    rfl

/-- Two `WeilDeligneHom`s are equal when they agree pointwise on `V₁`. -/
theorem ext {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂}
    {f g : WeilDeligneHom R₁ R₂} (h : ∀ v : V₁, f v = g v) : f = g :=
  DFunLike.ext f g h

/-- A `WeilDeligneHom` intertwines every power `monodromy ^ k`. -/
theorem map_monodromy_pow {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂}
    (f : WeilDeligneHom R₁ R₂) (k : ℕ) (v : V₁) :
    f ((R₁.monodromy ^ k) v) = (R₂.monodromy ^ k) (f v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change f.toLinearMap (R₁.monodromy ((R₁.monodromy ^ k) v)) =
      R₂.monodromy ((R₂.monodromy ^ k) (f v))
    rw [f.map_monodromy, ← ih]
    rfl

/-- The identity morphism on a Weil-Deligne representation. -/
def id (R : WeilDeligneRep W K V₁) : WeilDeligneHom R R where
  toLinearMap := LinearMap.id
  map_weilRep _ _ := rfl
  map_monodromy _ := rfl

/-- Evaluation of `WeilDeligneHom.id`. -/
@[scoped simp]
theorem id_apply (R : WeilDeligneRep W K V₁) (v : V₁) : WeilDeligneHom.id R v = v := rfl

/-- Composition of morphisms of Weil-Deligne representations. -/
def comp {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂} {R₃ : WeilDeligneRep W K V₃}
    (g : WeilDeligneHom R₂ R₃) (f : WeilDeligneHom R₁ R₂) : WeilDeligneHom R₁ R₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_weilRep w v := (congrArg g (f.map_weilRep w v)).trans (g.map_weilRep w (f v))
  map_monodromy v := (congrArg g (f.map_monodromy v)).trans (g.map_monodromy (f v))

/-- Evaluation of `WeilDeligneHom.comp`. -/
@[scoped simp]
theorem comp_apply {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂}
    {R₃ : WeilDeligneRep W K V₃} (g : WeilDeligneHom R₂ R₃) (f : WeilDeligneHom R₁ R₂)
    (v : V₁) : (g.comp f) v = g (f v) := rfl

/-- The kernel of a `WeilDeligneHom` is a `WeilDeligneSubmodule` of the domain. -/
def kerSubmodule {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂}
    (f : WeilDeligneHom R₁ R₂) : WeilDeligneSubmodule R₁ where
  submodule := LinearMap.ker f.toLinearMap
  weilRep_mem := fun w _ hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [f.map_weilRep, hv, map_zero]
  monodromy_mem := fun hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [f.map_monodromy, hv, map_zero]

/-- The range of a `WeilDeligneHom` is a `WeilDeligneSubmodule` of the codomain. -/
def rangeSubmodule {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂}
    (f : WeilDeligneHom R₁ R₂) : WeilDeligneSubmodule R₂ where
  submodule := LinearMap.range f.toLinearMap
  weilRep_mem := fun w _ hv ↦ by
    rcases LinearMap.mem_range.mp hv with ⟨u, rfl⟩
    rw [← f.map_weilRep]
    exact LinearMap.mem_range_self f.toLinearMap (R₁.weilRep w u)
  monodromy_mem := fun hv ↦ by
    rcases LinearMap.mem_range.mp hv with ⟨u, rfl⟩
    rw [← f.map_monodromy]
    exact LinearMap.mem_range_self f.toLinearMap (R₁.monodromy u)

end WeilDeligneHom

/-- An isomorphism `WeilDeligneEquiv R₁ R₂` of Weil-Deligne representations is a `K`-linear
equivalence intertwining both `weilRep w` (for all `w : W`) and `monodromy`. -/
structure WeilDeligneEquiv (R₁ : WeilDeligneRep W K V₁) (R₂ : WeilDeligneRep W K V₂) where
  /-- The underlying `K`-linear equivalence `V₁ ≃ₗ[K] V₂`. -/
  toLinearEquiv : V₁ ≃ₗ[K] V₂
  /-- Equivariance under the Weil group action. -/
  map_weilRep : ∀ (w : W) (v : V₁), toLinearEquiv (R₁.weilRep w v) = R₂.weilRep w (toLinearEquiv v)
  /-- Commutation with the monodromy endomorphisms. -/
  map_monodromy : ∀ v : V₁, toLinearEquiv (R₁.monodromy v) = R₂.monodromy (toLinearEquiv v)

namespace WeilDeligneEquiv

/-- `FunLike` structure on `WeilDeligneEquiv` via the underlying linear equivalence. -/
instance instFunLike {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂} :
    FunLike (WeilDeligneEquiv R₁ R₂) V₁ V₂ where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁
    cases e₂
    cases DFunLike.coe_injective h
    rfl

/-- Two `WeilDeligneEquiv`s are equal when they agree pointwise on `V₁`. -/
theorem ext {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂}
    {e₁ e₂ : WeilDeligneEquiv R₁ R₂} (h : ∀ v : V₁, e₁ v = e₂ v) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercion from a `WeilDeligneEquiv` to its underlying `WeilDeligneHom`. -/
def toWeilDeligneHom {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂}
    (e : WeilDeligneEquiv R₁ R₂) : WeilDeligneHom R₁ R₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_weilRep := e.map_weilRep
  map_monodromy := e.map_monodromy

/-- The identity equivalence on a Weil-Deligne representation. -/
def refl (R : WeilDeligneRep W K V₁) : WeilDeligneEquiv R R where
  toLinearEquiv := LinearEquiv.refl K V₁
  map_weilRep _ _ := rfl
  map_monodromy _ := rfl

/-- Evaluation of `WeilDeligneEquiv.refl`. -/
@[scoped simp]
theorem refl_apply (R : WeilDeligneRep W K V₁) (v : V₁) : WeilDeligneEquiv.refl R v = v := rfl

/-- Inverse of an isomorphism of Weil-Deligne representations. -/
def symm {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂}
    (e : WeilDeligneEquiv R₁ R₂) : WeilDeligneEquiv R₂ R₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_weilRep w u := e.toLinearEquiv.injective (by
    rw [e.toLinearEquiv.apply_symm_apply, e.map_weilRep, e.toLinearEquiv.apply_symm_apply])
  map_monodromy u := e.toLinearEquiv.injective (by
    rw [e.toLinearEquiv.apply_symm_apply, e.map_monodromy, e.toLinearEquiv.apply_symm_apply])

/-- Applying `e` then `e.symm` returns the original vector. -/
@[scoped simp]
theorem symm_apply_apply {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂}
    (e : WeilDeligneEquiv R₁ R₂) (v : V₁) : e.symm (e v) = v :=
  e.toLinearEquiv.symm_apply_apply v

/-- Applying `e.symm` then `e` returns the original vector. -/
@[scoped simp]
theorem apply_symm_apply {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂}
    (e : WeilDeligneEquiv R₁ R₂) (u : V₂) : e (e.symm u) = u :=
  e.toLinearEquiv.apply_symm_apply u

/-- Transitivity (composition) of Weil-Deligne equivalences. -/
def trans {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂} {R₃ : WeilDeligneRep W K V₃}
    (e₁ : WeilDeligneEquiv R₁ R₂) (e₂ : WeilDeligneEquiv R₂ R₃) : WeilDeligneEquiv R₁ R₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_weilRep w v := (congrArg e₂ (e₁.map_weilRep w v)).trans (e₂.map_weilRep w (e₁ v))
  map_monodromy v := (congrArg e₂ (e₁.map_monodromy v)).trans (e₂.map_monodromy (e₁ v))

/-- Evaluation of `WeilDeligneEquiv.trans`. -/
@[scoped simp]
theorem trans_apply {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂}
    {R₃ : WeilDeligneRep W K V₃} (e₁ : WeilDeligneEquiv R₁ R₂) (e₂ : WeilDeligneEquiv R₂ R₃)
    (v : V₁) : (e₁.trans e₂) v = e₂ (e₁ v) := rfl

/-- A `WeilDeligneEquiv` intertwines every power `monodromy ^ k`. -/
theorem map_monodromy_pow {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂}
    (e : WeilDeligneEquiv R₁ R₂) (k : ℕ) (v : V₁) :
    e ((R₁.monodromy ^ k) v) = (R₂.monodromy ^ k) (e v) :=
  e.toWeilDeligneHom.map_monodromy_pow k v

/-- Vanishing of `monodromy ^ k` is invariant under `WeilDeligneEquiv`. -/
theorem monodromy_pow_eq_zero_iff {R₁ : WeilDeligneRep W K V₁} {R₂ : WeilDeligneRep W K V₂}
    (e : WeilDeligneEquiv R₁ R₂) (k : ℕ) :
    R₁.monodromy ^ k = 0 ↔ R₂.monodromy ^ k = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun u ↦ ?_,
    fun h ↦ LinearMap.ext fun v ↦ e.toLinearEquiv.injective ?_⟩
  · have hu := e.map_monodromy_pow k (e.symm u)
    have hzero : e (0 : V₁) = 0 := map_zero e.toLinearEquiv
    rw [e.apply_symm_apply, h, LinearMap.zero_apply, hzero] at hu
    exact hu.symm
  · change e ((R₁.monodromy ^ k) v) = e 0
    rw [e.map_monodromy_pow, h, LinearMap.zero_apply]
    exact (map_zero e.toLinearEquiv).symm

end WeilDeligneEquiv

/-- The nilpotency index of `R : WeilDeligneRep W K V`, defined as the smallest natural number `k`
such that `R.monodromy ^ k = 0`. -/
noncomputable def monodromyNilpotencyIndex (R : WeilDeligneRep W K V₁) : ℕ := by
  classical
  exact Nat.find R.nilpotent

/-- Raising `monodromy` to `R.monodromyNilpotencyIndex` yields zero. -/
theorem monodromy_pow_monodromyNilpotencyIndex (R : WeilDeligneRep W K V₁) :
    R.monodromy ^ R.monodromyNilpotencyIndex = 0 := by
  classical
  exact Nat.find_spec R.nilpotent

/-- `R.monodromyNilpotencyIndex ≤ k` holds if and only if `R.monodromy ^ k = 0`. -/
theorem monodromyNilpotencyIndex_le_iff (R : WeilDeligneRep W K V₁) (k : ℕ) :
    R.monodromyNilpotencyIndex ≤ k ↔ R.monodromy ^ k = 0 := by
  classical
  constructor
  · intro hk
    have hspec : R.monodromy ^ R.monodromyNilpotencyIndex = 0 := Nat.find_spec R.nilpotent
    rw [(Nat.add_sub_of_le hk).symm, pow_add, hspec, zero_mul]
  · exact Nat.find_min' R.nilpotent

/-- Isomorphic Weil-Deligne representations have the exact same nilpotency index. -/
theorem WeilDeligneEquiv.nilpotencyIndex_eq {R₁ : WeilDeligneRep W K V₁}
    {R₂ : WeilDeligneRep W K V₂} (e : WeilDeligneEquiv R₁ R₂) :
    R₁.monodromyNilpotencyIndex = R₂.monodromyNilpotencyIndex := by
  apply le_antisymm
  · rw [R₁.monodromyNilpotencyIndex_le_iff, e.monodromy_pow_eq_zero_iff]
    exact R₂.monodromy_pow_monodromyNilpotencyIndex
  · rw [R₂.monodromyNilpotencyIndex_le_iff, ← e.monodromy_pow_eq_zero_iff]
    exact R₁.monodromy_pow_monodromyNilpotencyIndex

end Morphisms

/-!
### 2. Algebraic Constructions: Character Twists, Direct Sums, and Contragredients
-/

section Constructions

variable {W K V V₁ V₂ : Type*} [Group W] [Field K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup V₁] [Module K V₁]
variable [AddCommGroup V₂] [Module K V₂]

/-- Character twist `R.weilDeligneTwist χ` of a Weil-Deligne representation `R` by `χ : W →* Kˣ`:
scales `weilRep w` by `χ w` while keeping `monodromy` and `normChar` identical. -/
def weilDeligneTwist (R : WeilDeligneRep W K V) (χ : W →* Kˣ) : WeilDeligneRep W K V where
  normChar := R.normChar
  weilRep :=
    { toFun := fun w ↦
        { toLinearMap := (χ w : K) • (R.weilRep w).toLinearMap
          invFun := fun v ↦ (((χ w)⁻¹ : Kˣ) : K) • (R.weilRep w).symm v
          left_inv := fun v ↦ by
            change (((χ w)⁻¹ : Kˣ) : K) • (R.weilRep w).symm ((χ w : K) • R.weilRep w v) = v
            rw [map_smul, LinearEquiv.symm_apply_apply, smul_smul, ← Units.val_mul,
              inv_mul_cancel, Units.val_one, one_smul]
          right_inv := fun v ↦ by
            change (χ w : K) • R.weilRep w ((((χ w)⁻¹ : Kˣ) : K) • (R.weilRep w).symm v) = v
            rw [map_smul, LinearEquiv.apply_symm_apply, smul_smul, ← Units.val_mul,
              mul_inv_cancel, Units.val_one, one_smul] }
      map_one' := LinearEquiv.ext fun v ↦ by
        change ((χ 1 : Kˣ) : K) • R.weilRep 1 v = v
        rw [map_one, Units.val_one, one_smul, R.weilRep_one_apply]
      map_mul' := fun w₁ w₂ ↦ LinearEquiv.ext fun v ↦ by
        change ((χ (w₁ * w₂) : Kˣ) : K) • R.weilRep (w₁ * w₂) v =
          ((χ w₁ : Kˣ) : K) • R.weilRep w₁ (((χ w₂ : Kˣ) : K) • R.weilRep w₂ v)
        rw [map_mul, Units.val_mul, R.weilRep_mul_apply, map_smul, smul_smul] }
  monodromy := R.monodromy
  nilpotent := R.nilpotent
  frob_monodromy w := LinearMap.ext fun v ↦ by
    change ((χ w : Kˣ) : K) • R.weilRep w (R.monodromy v) =
      (R.normChar w : K) • R.monodromy (((χ w : Kˣ) : K) • R.weilRep w v)
    rw [R.weilRep_monodromy_apply, map_smul, smul_smul, smul_smul, mul_comm]

/-- Character twisting preserves `monodromy` identically. -/
@[scoped simp]
theorem twist_monodromy (R : WeilDeligneRep W K V) (χ : W →* Kˣ) :
    (R.weilDeligneTwist χ).monodromy = R.monodromy := rfl

/-- Character twisting preserves `normChar` identically. -/
@[scoped simp]
theorem twist_normChar (R : WeilDeligneRep W K V) (χ : W →* Kˣ) :
    (R.weilDeligneTwist χ).normChar = R.normChar := rfl

/-- Pointwise evaluation of `(R.weilDeligneTwist χ).weilRep`. -/
theorem twist_weilRep_apply (R : WeilDeligneRep W K V) (χ : W →* Kˣ) (w : W) (v : V) :
    (R.weilDeligneTwist χ).weilRep w v = (χ w : K) • R.weilRep w v := rfl

/-- Iterated character twists compose multiplicatively:
`(R.weilDeligneTwist χ₁).weilDeligneTwist χ₂ = R.weilDeligneTwist (χ₁ * χ₂)`. -/
theorem twist_twist (R : WeilDeligneRep W K V) (χ₁ χ₂ : W →* Kˣ) :
    (R.weilDeligneTwist χ₁).weilDeligneTwist χ₂ = R.weilDeligneTwist (χ₁ * χ₂) := by
  refine ext rfl ?_ rfl
  ext w v
  change (χ₂ w : K) • ((χ₁ w : K) • R.weilRep w v) = ((χ₁ w * χ₂ w : Kˣ) : K) • R.weilRep w v
  rw [smul_smul, Units.val_mul, mul_comm]

/-- Powers of a block-diagonal product endomorphism distribute componentwise:
`(LinearMap.prodMap f₁ f₂) ^ k = LinearMap.prodMap (f₁ ^ k) (f₂ ^ k)`. -/
theorem prodMap_pow (f₁ : V₁ →ₗ[K] V₁) (f₂ : V₂ →ₗ[K] V₂) (k : ℕ) :
    (LinearMap.prodMap f₁ f₂) ^ k = LinearMap.prodMap (f₁ ^ k) (f₂ ^ k) := by
  induction k with
  | zero => exact LinearMap.ext fun _ ↦ rfl
  | succ k ih =>
    rw [pow_succ', ih, pow_succ', pow_succ']
    exact LinearMap.ext fun _ ↦ rfl

/-- The block-diagonal product of two nilpotent linear endomorphisms is nilpotent. -/
theorem isNilpotent_prodMap {f₁ : V₁ →ₗ[K] V₁} {f₂ : V₂ →ₗ[K] V₂}
    (h₁ : IsNilpotent f₁) (h₂ : IsNilpotent f₂) :
    IsNilpotent (LinearMap.prodMap f₁ f₂) := by
  rcases h₁ with ⟨a, ha⟩
  rcases h₂ with ⟨b, hb⟩
  refine ⟨a + b, ?_⟩
  rw [prodMap_pow, pow_add, ha, zero_mul, add_comm a b, pow_add, hb, zero_mul]
  exact LinearMap.ext fun _ ↦ rfl

/-- Direct sum `R₁.weilDeligneDirectSum R₂ hnorm` on `V₁ × V₂` of two Weil-Deligne representations
sharing the same norm character `R₁.normChar = R₂.normChar`. -/
def weilDeligneDirectSum (R₁ : WeilDeligneRep W K V₁) (R₂ : WeilDeligneRep W K V₂)
    (hnorm : R₁.normChar = R₂.normChar) : WeilDeligneRep W K (V₁ × V₂) where
  normChar := R₁.normChar
  weilRep :=
    { toFun := fun w ↦ LinearEquiv.prodCongr (R₁.weilRep w) (R₂.weilRep w)
      map_one' := LinearEquiv.ext fun x ↦
        Prod.ext (R₁.weilRep_one_apply x.1) (R₂.weilRep_one_apply x.2)
      map_mul' := fun w₁ w₂ ↦ LinearEquiv.ext fun x ↦
        Prod.ext (R₁.weilRep_mul_apply w₁ w₂ x.1) (R₂.weilRep_mul_apply w₁ w₂ x.2) }
  monodromy := LinearMap.prodMap R₁.monodromy R₂.monodromy
  nilpotent := isNilpotent_prodMap R₁.nilpotent R₂.nilpotent
  frob_monodromy w := LinearMap.ext fun x ↦ Prod.ext (R₁.weilRep_monodromy_apply w x.1) (by
    change R₂.weilRep w (R₂.monodromy x.2) =
      (R₁.normChar w : K) • R₂.monodromy (R₂.weilRep w x.2)
    rw [hnorm]
    exact R₂.weilRep_monodromy_apply w x.2)

/-- Nilpotency index of a direct sum equals the maximum of the two summand nilpotency indices. -/
theorem nilpotencyIndex_directSum (R₁ : WeilDeligneRep W K V₁) (R₂ : WeilDeligneRep W K V₂)
    (hnorm : R₁.normChar = R₂.normChar) :
    (R₁.weilDeligneDirectSum R₂ hnorm).monodromyNilpotencyIndex =
      max R₁.monodromyNilpotencyIndex R₂.monodromyNilpotencyIndex := by
  apply le_antisymm
  · rw [monodromyNilpotencyIndex_le_iff]
    change (LinearMap.prodMap R₁.monodromy R₂.monodromy) ^
      (max R₁.monodromyNilpotencyIndex R₂.monodromyNilpotencyIndex) = 0
    rw [prodMap_pow, (R₁.monodromyNilpotencyIndex_le_iff _).mp (le_max_left _ _),
      (R₂.monodromyNilpotencyIndex_le_iff _).mp (le_max_right _ _)]
    exact LinearMap.ext fun _ ↦ rfl
  · rw [max_le_iff, R₁.monodromyNilpotencyIndex_le_iff, R₂.monodromyNilpotencyIndex_le_iff]
    have h := (R₁.weilDeligneDirectSum R₂ hnorm).monodromy_pow_monodromyNilpotencyIndex
    change (LinearMap.prodMap R₁.monodromy R₂.monodromy) ^
      (R₁.weilDeligneDirectSum R₂ hnorm).monodromyNilpotencyIndex = 0 at h
    rw [prodMap_pow] at h
    exact ⟨LinearMap.ext fun v₁ ↦ congrArg Prod.fst (LinearMap.congr_fun h (v₁, 0)),
      LinearMap.ext fun v₂ ↦ congrArg Prod.snd (LinearMap.congr_fun h (0, v₂))⟩

/-- Iterated powers of the signed transpose `- Module.Dual.transpose f`. -/
theorem neg_transpose_pow (f : V →ₗ[K] V) (k : ℕ) :
    (-Module.Dual.transpose f) ^ k = ((-1 : K) ^ k) • Module.Dual.transpose (f ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, one_smul]
    exact LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  | succ k ih =>
    rw [pow_succ', ih, pow_succ']
    refine LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ ?_
    change -((((-1 : K) ^ k) • Module.Dual.transpose (f ^ k)) φ (f v)) =
      ((-1 : K) * (-1 : K) ^ k) * φ ((f ^ (k + 1)) v)
    simp only [LinearMap.smul_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
    have hpow : (f ^ (k + 1)) v = (f ^ k) (f v) := by
      rw [pow_succ]
      rfl
    rw [hpow]
    ring

/-- If `f : V →ₗ[K] V` is nilpotent, then `-Module.Dual.transpose f` is nilpotent. -/
theorem isNilpotent_neg_transpose {f : V →ₗ[K] V} (hf : IsNilpotent f) :
    IsNilpotent (-Module.Dual.transpose f) := by
  rcases hf with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [neg_transpose_pow, hm, map_zero, smul_zero]

/-- Contragredient (dual) Weil-Deligne representation `R.weilDeligneDual` on `Module.Dual K V`,
carrying `(weilRep w⁻¹)^T`, monodromy `-monodromy^T`, and the exact same `normChar`. -/
def weilDeligneDual (R : WeilDeligneRep W K V) : WeilDeligneRep W K (Module.Dual K V) where
  normChar := R.normChar
  weilRep :=
    { toFun := fun w ↦
        { toLinearMap := Module.Dual.transpose (R.weilRep w).symm.toLinearMap
          invFun := Module.Dual.transpose (R.weilRep w).toLinearMap
          left_inv := fun φ ↦ LinearMap.ext fun v ↦ congrArg φ ((R.weilRep w).symm_apply_apply v)
          right_inv := fun φ ↦ LinearMap.ext fun v ↦ congrArg φ ((R.weilRep w).apply_symm_apply v) }
      map_one' := LinearEquiv.ext fun φ ↦ LinearMap.ext fun v ↦ by
        change φ ((R.weilRep 1).symm v) = φ v
        rw [R.weilRep_symm_eq_inv, inv_one, R.weilRep_one_apply]
      map_mul' := fun w₁ w₂ ↦ LinearEquiv.ext fun φ ↦ LinearMap.ext fun v ↦ by
        change φ ((R.weilRep (w₁ * w₂)).symm v) = φ ((R.weilRep w₂).symm ((R.weilRep w₁).symm v))
        rw [R.weilRep_symm_eq_inv, R.weilRep_symm_eq_inv, R.weilRep_symm_eq_inv,
          mul_inv_rev, R.weilRep_mul_apply] }
  monodromy := -Module.Dual.transpose R.monodromy
  nilpotent := isNilpotent_neg_transpose R.nilpotent
  frob_monodromy w := LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ by
    change -(φ (R.monodromy ((R.weilRep w).symm v))) =
      (R.normChar w : K) * (-(φ ((R.weilRep w).symm (R.monodromy v))))
    rw [R.weilRep_symm_eq_inv, R.monodromy_weilRep_inv_apply, map_smul, smul_eq_mul, mul_neg]

/-- The contragredient representation retains the exact same `normChar`. -/
@[scoped simp]
theorem dual_normChar (R : WeilDeligneRep W K V) : R.weilDeligneDual.normChar = R.normChar := rfl

/-- Compatibility of contragredient with character twisting:
`(R.weilDeligneTwist χ).weilDeligneDual = R.weilDeligneDual.weilDeligneTwist χ⁻¹`. -/
theorem dual_twist (R : WeilDeligneRep W K V) (χ : W →* Kˣ) :
    (R.weilDeligneTwist χ).weilDeligneDual = R.weilDeligneDual.weilDeligneTwist χ⁻¹ := by
  refine ext rfl ?_ rfl
  ext w φ v
  change φ (((R.weilDeligneTwist χ).weilRep w).symm v) =
    ((χ⁻¹ w : Kˣ) : K) * φ ((R.weilRep w).symm v)
  rw [weilRep_symm_eq_inv, weilRep_symm_eq_inv, twist_weilRep_apply, map_inv, map_smul,
    smul_eq_mul]
  rfl

end Constructions

/-!
### 3. Automatic Nilpotency Theorem (`monodromy_nilpotent_of_non_root_of_unity`)
-/

section AutomaticNilpotency

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Iterated commutation law for an invertible operator `A : V ≃ₗ[K] V` and endomorphism
`N : V →ₗ[K] V` satisfying `A ∘ N = q • (N ∘ A)`. -/
theorem intertwine_pow {A : V ≃ₗ[K] V} {N : V →ₗ[K] V} {q : Kˣ}
    (hcomm : A.toLinearMap.comp N = (q : K) • (N.comp A.toLinearMap)) (k : ℕ) :
    A.toLinearMap.comp (N ^ k) = ((q : K) ^ k) • ((N ^ k).comp A.toLinearMap) := by
  induction k with
  | zero =>
    refine LinearMap.ext fun _ ↦ ?_
    rw [pow_zero, pow_zero, one_smul]
    rfl
  | succ k ih =>
    refine LinearMap.ext fun v ↦ ?_
    rw [pow_succ', pow_succ]
    change A (N ((N ^ k) v)) = ((q : K) ^ k * (q : K)) • N ((N ^ k) (A v))
    have hc := LinearMap.congr_fun hcomm ((N ^ k) v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] at hc
    have hih := LinearMap.congr_fun ih v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] at hih
    rw [hc, hih, map_smul, smul_smul, mul_comm]

/-- Every eigenvalue of a `K`-linear equivalence `A : V ≃ₗ[K] V` is nonzero. -/
theorem eigenvalue_ne_zero_of_linearEquiv (A : V ≃ₗ[K] V) {μ : K}
    (hμ : Module.End.HasEigenvalue A.toLinearMap μ) : μ ≠ 0 := by
  rcases hμ.exists_hasEigenvector with ⟨v, hv⟩
  rcases Module.End.hasEigenvector_iff.mp hv with ⟨hmem, hv0⟩
  rw [Module.End.mem_eigenspace_iff] at hmem
  intro hzero
  rw [hzero, zero_smul] at hmem
  exact hv0 (A.injective (hmem.trans (map_zero A).symm))

/-- If `v` is an eigenvector of `A` with eigenvalue `μ` and `(N ^ k) v ≠ 0`, then `(N ^ k) v`
is an eigenvector of `A` with shifted eigenvalue `q ^ k * μ`. -/
theorem hasEigenvector_monodromy_pow {A : V ≃ₗ[K] V} {N : V →ₗ[K] V} {q : Kˣ}
    (hcomm : A.toLinearMap.comp N = (q : K) • (N.comp A.toLinearMap))
    {μ : K} {v : V} (hv : A.toLinearMap v = μ • v) {k : ℕ} (hnz : (N ^ k) v ≠ 0) :
    Module.End.HasEigenvector A.toLinearMap ((q : K) ^ k * μ) ((N ^ k) v) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, hnz⟩
  have hk := LinearMap.congr_fun (intertwine_pow hcomm k) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] at hk
  change A ((N ^ k) v) = ((q : K) ^ k * μ) • (N ^ k) v
  have hv' : A v = μ • v := hv
  rw [hk, hv', map_smul, smul_smul]

/-- When `q : Kˣ` is not a root of unity and `μ ≠ 0`, the scaled geometric progression
`k ↦ (q : K) ^ k * μ` is injective on `ℕ`. -/
theorem pow_mul_injective_of_non_root_of_unity {q : Kˣ}
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {μ : K} (hμ : μ ≠ 0) :
    Function.Injective (fun k : ℕ ↦ (q : K) ^ k * μ) := by
  intro i j hij
  have hunit : q ^ i = q ^ j := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact mul_right_cancel₀ hμ hij)
  rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
  · exfalso
    refine hq (j - i) (Nat.sub_pos_of_lt hij_lt) (mul_left_cancel (a := q ^ i) ?_)
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hij_lt), mul_one, hunit]
  · rfl
  · exfalso
    refine hq (i - j) (Nat.sub_pos_of_lt hji_lt) (mul_left_cancel (a := q ^ j) ?_)
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hji_lt), mul_one, ← hunit]

/-- If `(N ^ m) v ≠ 0`, then `(N ^ i) v ≠ 0` for every `i ≤ m`, and the orbit
`i ↦ (N ^ i) v` on `Fin (m + 1)` is `K`-linearly independent for any eigenvector `v` of `A`. -/
theorem linearIndependent_monodromy_pow_orbit {A : V ≃ₗ[K] V} {N : V →ₗ[K] V} {q : Kˣ}
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (hcomm : A.toLinearMap.comp N = (q : K) • (N.comp A.toLinearMap))
    {μ : K} {v : V} (hv : Module.End.HasEigenvector A.toLinearMap μ v)
    {m : ℕ} (hm : (N ^ m) v ≠ 0) :
    LinearIndependent K (fun i : Fin (m + 1) ↦ (N ^ (i : ℕ)) v) := by
  have hμ0 : μ ≠ 0 :=
    eigenvalue_ne_zero_of_linearEquiv A (Module.End.hasEigenvalue_of_hasEigenvector hv)
  rcases Module.End.hasEigenvector_iff.mp hv with ⟨hmem, _⟩
  rw [Module.End.mem_eigenspace_iff] at hmem
  have hinj : Function.Injective (fun i : Fin (m + 1) ↦ (q : K) ^ (i : ℕ) * μ) := fun i j hij ↦
    Fin.ext (pow_mul_injective_of_non_root_of_unity hq hμ0 hij)
  refine Module.End.eigenvectors_linearIndependent' A.toLinearMap
    (fun i : Fin (m + 1) ↦ (q : K) ^ (i : ℕ) * μ) hinj
    (fun i : Fin (m + 1) ↦ (N ^ (i : ℕ)) v) fun i ↦ hasEigenvector_monodromy_pow hcomm hmem ?_
  intro hzero
  apply hm
  rw [(Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)).symm, pow_add]
  change (N ^ (m - (i : ℕ))) ((N ^ (i : ℕ)) v) = 0
  rw [hzero, map_zero]

/-- On a finite-dimensional `K`-vector space `V`, `N ^ (Module.finrank K V)` annihilates every
eigenvector of `A` whenever `q` is not a root of unity. -/
theorem monodromy_pow_finrank_apply_eigenvector_eq_zero [FiniteDimensional K V]
    {A : V ≃ₗ[K] V} {N : V →ₗ[K] V} {q : Kˣ}
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (hcomm : A.toLinearMap.comp N = (q : K) • (N.comp A.toLinearMap))
    {μ : K} {v : V} (hv : Module.End.HasEigenvector A.toLinearMap μ v) :
    (N ^ Module.finrank K V) v = 0 := by
  by_contra hnz
  have hcard := (linearIndependent_monodromy_pow_orbit hq hcomm hv hnz).fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- Matrix power commutation identity: if `A * N = (q : K) • (N * A)`, then
`A * (N ^ k) = ((q : K) ^ k) • ((N ^ k) * A)` for every `k : ℕ`. -/
theorem matrix_intertwine_pow {n : ℕ} {A N : Matrix (Fin n) (Fin n) K} {q : Kˣ}
    (hcomm : A * N = (q : K) • (N * A)) (k : ℕ) :
    A * (N ^ k) = ((q : K) ^ k) • ((N ^ k) * A) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul, one_smul]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mul_assoc, hcomm, Matrix.smul_mul, Matrix.mul_assoc, ih,
      Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← pow_succ', pow_succ (q : K) k, mul_comm]

/-- Vanishing of all positive power traces: for any `n × n` matrices `A, N` over a field `K` with
`IsUnit A.det` and `A * N = (q : K) • (N * A)` where `q : Kˣ` is not a root of unity,
`Matrix.trace (N ^ k) = 0` for every `k ≥ 1`. -/
theorem trace_monodromy_pow_eq_zero {n : ℕ} {A N : Matrix (Fin n) (Fin n) K} {q : Kˣ}
    (hA : IsUnit A.det) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (hcomm : A * N = (q : K) • (N * A)) {k : ℕ} (hk : 0 < k) :
    Matrix.trace (N ^ k) = 0 := by
  have hconj : A * (N ^ k) * A⁻¹ = ((q : K) ^ k) • (N ^ k) := by
    rw [matrix_intertwine_pow hcomm k, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
  have htr : Matrix.trace (A * (N ^ k) * A⁻¹) = Matrix.trace (N ^ k) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
  rw [hconj, Matrix.trace_smul, smul_eq_mul] at htr
  have hsub : ((q : K) ^ k - 1) * Matrix.trace (N ^ k) = 0 := by
    rw [sub_mul, one_mul, htr, sub_self]
  rcases mul_eq_zero.mp hsub with hqk | htr0
  · exfalso
    refine hq k hk (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact sub_eq_zero.mp hqk
  · exact htr0

private lemma monodromy_pow_eq_zero_of_isAlgClosed_aux {L : Type*} [Field L] [IsAlgClosed L] :
    ∀ (n : ℕ) {W_sp : Type*} [AddCommGroup W_sp] [Module L W_sp] [FiniteDimensional L W_sp]
      (_hn : Module.finrank L W_sp = n) {A : W_sp ≃ₗ[L] W_sp} {N : W_sp →ₗ[L] W_sp} {q : Lˣ}
      (_hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
      (_hcomm : A.toLinearMap.comp N = (q : L) • (N.comp A.toLinearMap)),
      N ^ n = 0
  | 0, W_sp, _, _, _, hn, _, N, _, _, _ => by
    have hsub : Subsingleton W_sp := Module.finrank_zero_iff.mp hn
    exact LinearMap.ext fun x ↦ Subsingleton.elim ((N ^ 0) x) 0
  | n + 1, W_sp, _, _, _, hn, A, N, q, hq, hcomm => by
    classical
    have hpos : 0 < Module.finrank L W_sp := by
      rw [hn]
      exact Nat.succ_pos n
    have hnt : Nontrivial W_sp := Module.nontrivial_of_finrank_pos hpos
    rcases Module.End.exists_eigenvalue A.toLinearMap with ⟨μ, hμ⟩
    rcases hμ.exists_hasEigenvector with ⟨v, hv⟩
    have hv_ann : (N ^ (n + 1)) v = 0 := by
      rw [← hn]
      exact monodromy_pow_finrank_apply_eigenvector_eq_zero hq hcomm hv
    have hex : ∃ k : ℕ, (N ^ k) v = 0 := ⟨n + 1, hv_ann⟩
    let k₀ : ℕ := Nat.find hex
    have hk₀_spec : (N ^ k₀) v = 0 := Nat.find_spec hex
    rcases Module.End.hasEigenvector_iff.mp hv with ⟨hmem, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff] at hmem
    have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ hv_ne (by
      rw [h0, pow_zero] at hk₀_spec
      exact hk₀_spec)
    let m : ℕ := k₀ - 1
    have hm_succ : m + 1 = k₀ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₀_ne)
    let w : W_sp := (N ^ m) v
    have hw_ne : w ≠ 0 := Nat.find_min hex (by omega)
    have hNw : N w = 0 := by
      have h1 : (N ^ (m + 1)) v = 0 := hm_succ.symm ▸ hk₀_spec
      rw [pow_succ'] at h1
      exact h1
    have hw_eig : Module.End.HasEigenvector A.toLinearMap ((q : L) ^ m * μ) w :=
      hasEigenvector_monodromy_pow hcomm hmem hw_ne
    have hlam_ne : (q : L) ^ m * μ ≠ 0 :=
      eigenvalue_ne_zero_of_linearEquiv A (Module.End.hasEigenvalue_of_hasEigenvector hw_eig)
    rcases Module.End.hasEigenvector_iff.mp hw_eig with ⟨hw_mem, _⟩
    rw [Module.End.mem_eigenspace_iff] at hw_mem
    let U : Submodule L W_sp := Submodule.span L {w}
    have hQ_finrank : Module.finrank L (W_sp ⧸ U) = n := by
      have hadd := Submodule.finrank_quotient_add_finrank U
      have hU : Module.finrank L U = 1 := finrank_span_singleton hw_ne
      omega
    have hAU : ∀ x ∈ U, A.toLinearMap x ∈ U := fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c * ((q : L) ^ m * μ), by
        rw [map_smul, hw_mem, smul_smul]⟩
    have hAsymm_w : A.symm w = ((q : L) ^ m * μ)⁻¹ • w := A.injective (by
      rw [A.apply_symm_apply, map_smul]
      change w = ((q : L) ^ m * μ)⁻¹ • A.toLinearMap w
      rw [hw_mem, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul])
    have hAsymmU : ∀ x ∈ U, A.symm.toLinearMap x ∈ U := fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨c * ((q : L) ^ m * μ)⁻¹, ?_⟩
      rw [LinearEquiv.coe_coe, map_smul, hAsymm_w, smul_smul]
    have hNU_zero : ∀ x ∈ U, N x = 0 := fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [map_smul, hNw, smul_zero]
    have hNU : ∀ x ∈ U, N x ∈ U := fun x hx ↦ (hNU_zero x hx).symm ▸ U.zero_mem
    let Abar : (W_sp ⧸ U) ≃ₗ[L] (W_sp ⧸ U) :=
      { toLinearMap := Submodule.mapQ U U A.toLinearMap hAU
        invFun := Submodule.mapQ U U A.symm.toLinearMap hAsymmU
        left_inv := fun z ↦ Submodule.Quotient.induction_on _ z fun x ↦
          congrArg Submodule.Quotient.mk (A.symm_apply_apply x)
        right_inv := fun z ↦ Submodule.Quotient.induction_on _ z fun x ↦
          congrArg Submodule.Quotient.mk (A.apply_symm_apply x) }
    let Nbar : (W_sp ⧸ U) →ₗ[L] (W_sp ⧸ U) := Submodule.mapQ U U N hNU
    have hcomm_bar : Abar.toLinearMap.comp Nbar = (q : L) • (Nbar.comp Abar.toLinearMap) :=
      LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun x ↦ by
        have hx := LinearMap.congr_fun hcomm x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply] at hx
        change (Submodule.Quotient.mk (A (N x)) : W_sp ⧸ U) =
          (q : L) • (Submodule.Quotient.mk (N (A x)) : W_sp ⧸ U)
        rw [hx, Submodule.Quotient.mk_smul]
    have ih := monodromy_pow_eq_zero_of_isAlgClosed_aux n hQ_finrank hq hcomm_bar (N := Nbar)
    have hpow_mk : ∀ (r : ℕ) (x : W_sp),
        (Nbar ^ r) (Submodule.Quotient.mk x) = Submodule.Quotient.mk ((N ^ r) x) := fun r x ↦ by
      induction r with
      | zero => rfl
      | succ r ihr =>
        rw [pow_succ', pow_succ']
        exact congrArg Nbar (ihr)
    refine LinearMap.ext fun x ↦ ?_
    have hxU : (N ^ n) x ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero, ← hpow_mk n x, ih, LinearMap.zero_apply]
    rw [pow_succ']
    exact hNU_zero ((N ^ n) x) hxU

private lemma matrix_pow_eq_zero_of_non_root_aux {n : ℕ} {MA MA_inv MN : Matrix (Fin n) (Fin n) K}
    {q : Kˣ} (h1 : MA * MA_inv = 1) (h2 : MA_inv * MA = 1)
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (hcomm : MA * MN = (q : K) • (MN * MA)) :
    MN ^ n = 0 := by
  let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  let qL : (AlgebraicClosure K)ˣ := Units.map ι.toMonoidHom q
  have hqL : ∀ m : ℕ, 0 < m → qL ^ m ≠ 1 := by
    intro m hm hpow
    apply hq m hm
    apply Units.ext
    apply ι.injective
    rw [Units.val_one, map_one]
    rw [← map_pow] at hpow
    exact congrArg Units.val hpow
  have hAL1 : ι.mapMatrix MA * ι.mapMatrix MA_inv = 1 := by rw [← map_mul, h1, map_one]
  have hAL2 : ι.mapMatrix MA_inv * ι.mapMatrix MA = 1 := by rw [← map_mul, h2, map_one]
  let fA : (Fin n → AlgebraicClosure K) →ₗ[AlgebraicClosure K] (Fin n → AlgebraicClosure K) :=
    Matrix.toLinAlgEquiv' (ι.mapMatrix MA)
  let fAinv : (Fin n → AlgebraicClosure K) →ₗ[AlgebraicClosure K] (Fin n → AlgebraicClosure K) :=
    Matrix.toLinAlgEquiv' (ι.mapMatrix MA_inv)
  let AL : (Fin n → AlgebraicClosure K) ≃ₗ[AlgebraicClosure K] (Fin n → AlgebraicClosure K) :=
    { toLinearMap := fA
      invFun := fAinv
      left_inv := fun v ↦ by
        change (fAinv * fA) v = v
        rw [← map_mul, hAL2, map_one]
        rfl
      right_inv := fun v ↦ by
        change (fA * fAinv) v = v
        rw [← map_mul, hAL1, map_one]
        rfl }
  let NL := Matrix.toLinAlgEquiv' (ι.mapMatrix MN)
  have hMLcomm : ι.mapMatrix MA * ι.mapMatrix MN =
      (qL : AlgebraicClosure K) • (ι.mapMatrix MN * ι.mapMatrix MA) := by
    rw [← map_mul, ← map_mul, hcomm]
    exact Matrix.ext fun i j ↦ map_mul ι (q : K) ((MN * MA) i j)
  have hLcomm : AL.toLinearMap.comp NL = (qL : AlgebraicClosure K) • (NL.comp AL.toLinearMap) := by
    have hEq := congrArg Matrix.toLinAlgEquiv' hMLcomm
    rw [map_mul, map_smul, map_mul] at hEq
    exact hEq
  have hNL_zero : NL ^ n = 0 :=
    monodromy_pow_eq_zero_of_isAlgClosed_aux n
      (Module.finrank_fin_fun (R := AlgebraicClosure K)) hqL hLcomm
  have hMNL_zero : ι.mapMatrix (MN ^ n) = 0 := by
    rw [map_pow]
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_pow, map_zero]
    exact hNL_zero
  ext i j
  apply ι.injective
  rw [Matrix.zero_apply, map_zero]
  exact congrFun (congrFun hMNL_zero i) j

/-- Sharp automatic nilpotency on any finite-dimensional `K`-vector space `V` over an arbitrary
field `K`: if `A : V ≃ₗ[K] V` and `N : V →ₗ[K] V` satisfy `A ∘ N = q • (N ∘ A)` where `q : Kˣ` is
not a root of unity, then `N ^ (Module.finrank K V) = 0`. -/
theorem monodromy_pow_finrank_eq_zero [FiniteDimensional K V]
    {A : V ≃ₗ[K] V} {N : V →ₗ[K] V} {q : Kˣ}
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (hcomm : A.toLinearMap.comp N = (q : K) • (N.comp A.toLinearMap)) :
    N ^ Module.finrank K V = 0 := by
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis K V)
  have h1 : e A.toLinearMap * e A.symm.toLinearMap = 1 := by
    rw [← map_mul, show A.toLinearMap * A.symm.toLinearMap = 1 from
      LinearMap.ext A.apply_symm_apply, map_one]
  have h2 : e A.symm.toLinearMap * e A.toLinearMap = 1 := by
    rw [← map_mul, show A.symm.toLinearMap * A.toLinearMap = 1 from
      LinearMap.ext A.symm_apply_apply, map_one]
  have hMcomm : e A.toLinearMap * e N = (q : K) • (e N * e A.toLinearMap) := by
    rw [← LinearMap.toMatrixAlgEquiv_comp, ← LinearMap.toMatrixAlgEquiv_comp, ← map_smul, hcomm]
  apply e.injective
  rw [map_pow, map_zero]
  exact matrix_pow_eq_zero_of_non_root_aux h1 h2 hq hMcomm

/-- Automatic Nilpotency Theorem: on any finite-dimensional `K`-vector space `V`, if an invertible
linear operator `A : V ≃ₗ[K] V` and an endomorphism `N : V →ₗ[K] V` satisfy
`A.toLinearMap.comp N = (q : K) • (N.comp A.toLinearMap)` where `q : Kˣ` is not a root of unity,
then `N` is automatically nilpotent (`IsNilpotent N`). -/
theorem monodromy_nilpotent_of_non_root_of_unity [FiniteDimensional K V]
    {A : V ≃ₗ[K] V} {N : V →ₗ[K] V} {q : Kˣ}
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (hcomm : A.toLinearMap.comp N = (q : K) • (N.comp A.toLinearMap)) :
    IsNilpotent N :=
  ⟨Module.finrank K V, monodromy_pow_finrank_eq_zero hq hcomm⟩

/-- Constructor building a `WeilDeligneRep W K V` without assuming `IsNilpotent monodromy`
whenever `V` is finite-dimensional and some group element `w₀ : W` (such as a Frobenius lift)
has non-root-of-unity norm `normChar w₀`. -/
def ofNonRootOfUnity {W : Type*} [Group W] [FiniteDimensional K V]
    (normChar : W →* Kˣ) (weilRep : W →* (V ≃ₗ[K] V)) (monodromy : V →ₗ[K] V)
    (frob_monodromy : ∀ w : W,
      (weilRep w).toLinearMap.comp monodromy =
        (normChar w : K) • (monodromy.comp (weilRep w).toLinearMap))
    (w₀ : W) (hw₀ : ∀ m : ℕ, 0 < m → normChar w₀ ^ m ≠ 1) :
    WeilDeligneRep W K V where
  normChar := normChar
  weilRep := weilRep
  monodromy := monodromy
  nilpotent := monodromy_nilpotent_of_non_root_of_unity hw₀ (frob_monodromy w₀)
  frob_monodromy := frob_monodromy

/-- In characteristic zero, every natural number `d ≥ 2` (such as a residue cardinality `p^f`)
defines a unit in `Kˣ` that is not a root of unity. -/
theorem nat_unit_not_root_of_unity [CharZero K] {d : ℕ} (hd : 2 ≤ d) :
    ∀ m : ℕ, 0 < m →
      (Units.mk0 (d : K) (Nat.cast_ne_zero.mpr (by omega))) ^ m ≠ 1 := by
  intro m hm hpow
  have hval := congrArg Units.val hpow
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ← Nat.cast_pow, ← Nat.cast_one]
    at hval
  have hnat : d ^ m = 1 := Nat.cast_injective hval
  have hgt : 1 < d ^ m := one_lt_pow₀ (by omega) (by omega)
  omega

end AutomaticNilpotency

/-!
### 4. Concrete Ground Producers: Unramified and Steinberg Representations
-/

/-- Superdiagonal nilpotent shift operator `(N v) i = v (i + 1)` (zero at the last coordinate)
on `Fin n → K`. -/
def steinbergShiftEndo (n : ℕ) (K : Type*) [Field K] : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun v i := if h : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, h⟩ else 0
  map_add' u v := funext fun i ↦ by
    by_cases h : (i : ℕ) + 1 < n
    · simp only [h, ↓reduceDIte, Pi.add_apply]
    · simp only [h, ↓reduceDIte, Pi.add_apply, add_zero]
  map_smul' c v := funext fun i ↦ by
    by_cases h : (i : ℕ) + 1 < n
    · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
    · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply, smul_zero]

section GroundProducers

variable {W K V : Type*} [Group W] [Field K] [AddCommGroup V] [Module K V]

/-- Unramified-monodromy Weil-Deligne representation `(weilRep, 0)` associated to any group
representation `weilRep : W →* (V ≃ₗ[K] V)` and norm character `normChar : W →* Kˣ`. -/
def unramifiedWeilDeligne (normChar : W →* Kˣ) (weilRep : W →* (V ≃ₗ[K] V)) :
    WeilDeligneRep W K V where
  normChar := normChar
  weilRep := weilRep
  monodromy := 0
  nilpotent := ⟨1, pow_one 0⟩
  frob_monodromy _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, smul_zero,
      LinearMap.smul_apply]

/-- The monodromy of `unramifiedWeilDeligne` is identically zero. -/
@[scoped simp]
theorem unramifiedWeilDeligne_monodromy (normChar : W →* Kˣ) (weilRep : W →* (V ≃ₗ[K] V)) :
    (unramifiedWeilDeligne normChar weilRep).monodromy = 0 := rfl

/-- Diagonal `K`-linear automorphism `v i ↦ (normChar w⁻¹)^i * v i` on `Fin n → K` underlying
the `n`-dimensional Special (Steinberg) representation `Sp(n)`. -/
def steinbergWeilEquiv (n : ℕ) (normChar : W →* Kˣ) (w : W) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) where
  toFun v i := ((normChar w⁻¹ : K) ^ (i : ℕ)) * v i
  map_add' u v := funext fun i ↦ mul_add _ (u i) (v i)
  map_smul' c v := funext fun i ↦ by
    change ((normChar w⁻¹ : K) ^ (i : ℕ)) * (c * v i) = c * (((normChar w⁻¹ : K) ^ (i : ℕ)) * v i)
    ring
  invFun v i := ((normChar w : K) ^ (i : ℕ)) * v i
  left_inv v := funext fun i ↦ by
    have hmul : (normChar w : K) * (normChar w⁻¹ : K) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    calc
      ((normChar w : K) ^ (i : ℕ)) * (((normChar w⁻¹ : K) ^ (i : ℕ)) * v i)
          = (((normChar w : K) * (normChar w⁻¹ : K)) ^ (i : ℕ)) * v i := by ring
      _ = v i := by rw [hmul, one_pow, one_mul]
  right_inv v := funext fun i ↦ by
    have hmul : (normChar w⁻¹ : K) * (normChar w : K) = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    calc
      ((normChar w⁻¹ : K) ^ (i : ℕ)) * (((normChar w : K) ^ (i : ℕ)) * v i)
          = (((normChar w⁻¹ : K) * (normChar w : K)) ^ (i : ℕ)) * v i := by ring
      _ = v i := by rw [hmul, one_pow, one_mul]

/-- Explicit closed-form formula for all powers `steinbergShiftEndo n K ^ k`: shifts coordinates
by `k` positions and pads out-of-range coordinates by zero. -/
theorem steinbergShiftEndo_pow_apply (n k : ℕ) (v : Fin n → K) (i : Fin n) :
    ((steinbergShiftEndo n K ^ k) v) i =
      if h : (i : ℕ) + k < n then v ⟨(i : ℕ) + k, h⟩ else 0 := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, Nat.add_zero, i.isLt, ↓reduceDIte]
    rfl
  | succ k ih =>
    rw [pow_succ']
    change (if h1 : (i : ℕ) + 1 < n then ((steinbergShiftEndo n K ^ k) v) ⟨(i : ℕ) + 1, h1⟩
      else 0) = _
    by_cases h1 : (i : ℕ) + 1 < n
    · simp only [h1, ↓reduceDIte]
      rw [ih ⟨(i : ℕ) + 1, h1⟩]
      by_cases h2 : (i : ℕ) + 1 + k < n
      · have h2' : (i : ℕ) + (k + 1) < n := by omega
        simp only [h2, h2', ↓reduceDIte]
        congr 1
        ext
        change (i : ℕ) + 1 + k = (i : ℕ) + (k + 1)
        omega
      · have h2' : ¬ ((i : ℕ) + (k + 1) < n) := by omega
        simp only [h2, h2', ↓reduceDIte]
    · have h2' : ¬ ((i : ℕ) + (k + 1) < n) := by omega
      simp only [h1, h2', ↓reduceDIte]

/-- `steinbergShiftEndo n K ^ n = 0` for every dimension `n : ℕ`. -/
theorem steinbergShiftEndo_pow_self_eq_zero (n : ℕ) :
    steinbergShiftEndo n K ^ n = 0 := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  rw [steinbergShiftEndo_pow_apply]
  have hfalse : ¬ ((i : ℕ) + n < n) := by omega
  simp only [hfalse, ↓reduceDIte]
  rfl

/-- For `n ≥ 1`, `steinbergShiftEndo n K ^ (n - 1)` is nonzero on the last standard basis vector. -/
theorem steinbergShiftEndo_pow_pred_ne_zero {n : ℕ} (hn : 0 < n) :
    steinbergShiftEndo n K ^ (n - 1) ≠ 0 := by
  intro hzero
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  let firstIdx : Fin n := ⟨0, hn⟩
  have heval := congrFun (LinearMap.congr_fun hzero (Pi.single lastIdx (1 : K))) firstIdx
  rw [steinbergShiftEndo_pow_apply] at heval
  have hlt : (firstIdx : ℕ) + (n - 1) < n := by
    change 0 + (n - 1) < n
    omega
  simp only [hlt, ↓reduceDIte, LinearMap.zero_apply, Pi.zero_apply] at heval
  have hidx : (⟨(firstIdx : ℕ) + (n - 1), hlt⟩ : Fin n) = lastIdx := by
    ext
    change 0 + (n - 1) = n - 1
    omega
  rw [hidx, Pi.single_eq_same] at heval
  exact one_ne_zero heval

/-- The `n`-dimensional Special (Steinberg) Weil-Deligne representation `Sp(n)` on `Fin n → K`. -/
def steinbergBlock (n : ℕ) (normChar : W →* Kˣ) : WeilDeligneRep W K (Fin n → K) where
  normChar := normChar
  weilRep :=
    { toFun := steinbergWeilEquiv n normChar
      map_one' := LinearEquiv.ext fun v ↦ funext fun i ↦ by
        change ((normChar 1⁻¹ : K) ^ (i : ℕ)) * v i = v i
        rw [inv_one, map_one, Units.val_one, one_pow, one_mul]
      map_mul' := fun w₁ w₂ ↦ LinearEquiv.ext fun v ↦ funext fun i ↦ by
        change ((normChar (w₁ * w₂)⁻¹ : K) ^ (i : ℕ)) * v i =
          ((normChar w₁⁻¹ : K) ^ (i : ℕ)) * (((normChar w₂⁻¹ : K) ^ (i : ℕ)) * v i)
        rw [mul_inv_rev, map_mul, Units.val_mul]
        ring }
  monodromy := steinbergShiftEndo n K
  nilpotent := ⟨n, steinbergShiftEndo_pow_self_eq_zero n⟩
  frob_monodromy w := LinearMap.ext fun v ↦ funext fun i ↦ by
    change ((normChar w⁻¹ : K) ^ (i : ℕ)) *
        (if h : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, h⟩ else 0) =
      (normChar w : K) *
        (if h : (i : ℕ) + 1 < n then
          ((normChar w⁻¹ : K) ^ ((i : ℕ) + 1)) * v ⟨(i : ℕ) + 1, h⟩ else 0)
    by_cases h : (i : ℕ) + 1 < n
    · simp only [h, ↓reduceDIte]
      have hmul : (normChar w : K) * (normChar w⁻¹ : K) = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      calc
        ((normChar w⁻¹ : K) ^ (i : ℕ)) * v ⟨(i : ℕ) + 1, h⟩
            = ((normChar w : K) * (normChar w⁻¹ : K)) *
                (((normChar w⁻¹ : K) ^ (i : ℕ)) * v ⟨(i : ℕ) + 1, h⟩) := by rw [hmul, one_mul]
        _ = (normChar w : K) *
              (((normChar w⁻¹ : K) ^ ((i : ℕ) + 1)) * v ⟨(i : ℕ) + 1, h⟩) := by
              rw [pow_succ']
              ring
    · simp only [h, ↓reduceDIte, mul_zero]

/-- `steinbergBlock n normChar` carries `normChar` as its norm character. -/
@[scoped simp]
theorem steinbergBlock_normChar (n : ℕ) (normChar : W →* Kˣ) :
    (steinbergBlock n normChar).normChar = normChar := rfl

/-- The nilpotency index of `steinbergBlock n normChar` is identically `n` for every `n : ℕ`,
demonstrating that the bound `N ^ finrank = 0` in `monodromy_pow_finrank_eq_zero` is sharp. -/
theorem nilpotencyIndex_steinbergBlock (n : ℕ) (normChar : W →* Kˣ) :
    (steinbergBlock n normChar).monodromyNilpotencyIndex = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.le_zero.mp
      ((monodromyNilpotencyIndex_le_iff _ 0).mpr (steinbergShiftEndo_pow_self_eq_zero 0))]
  · apply le_antisymm
    · rw [monodromyNilpotencyIndex_le_iff]
      exact steinbergShiftEndo_pow_self_eq_zero n
    · by_contra hlt
      have hle : (steinbergBlock n normChar).monodromyNilpotencyIndex ≤ n - 1 := by omega
      exact steinbergShiftEndo_pow_pred_ne_zero hn
        (((steinbergBlock n normChar).monodromyNilpotencyIndex_le_iff (n - 1)).mp hle)

/-- Concrete arithmetic `p`-adic Steinberg Weil-Deligne representation over `ℚ` on `Fin n → ℚ`
for the cyclic Frobenius group `Multiplicative ℤ` and any prime `p`. -/
def pAdicSteinbergRep (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    WeilDeligneRep (Multiplicative ℤ) ℚ (Fin n → ℚ) :=
  steinbergBlock n
    { toFun := fun g ↦
        (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) ^ Multiplicative.toAdd g
      map_one' := zpow_zero _
      map_mul' := fun _ _ ↦ by rw [toAdd_mul, zpow_add] }

end GroundProducers

/-!
### 5. Sharpness Counterexamples and Complete Non-Root-of-Unity Characterization
-/

section Counterexamples

/-- Scalar-Frobenius obstruction: if `weilRep w₀` acts by a nonzero scalar `c : Kˣ` on `V` while
`normChar w₀ ≠ 1`, then `R.monodromy` is forced to be identically zero. -/
theorem scalar_frobenius_forces_zero_monodromy {W K V : Type*} [Group W] [Field K]
    [AddCommGroup V] [Module K V] (R : WeilDeligneRep W K V) {w₀ : W} {c : Kˣ}
    (hscalar : ∀ v : V, R.weilRep w₀ v = (c : K) • v) (hnorm : R.normChar w₀ ≠ 1) :
    R.monodromy = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  have h := R.weilRep_monodromy_apply w₀ v
  rw [hscalar (R.monodromy v), hscalar v, map_smul, smul_smul] at h
  have hdiff : ((1 - (R.normChar w₀ : K)) * (c : K)) • R.monodromy v = 0 := by
    rw [sub_mul, one_mul, sub_smul, h, mul_comm ((R.normChar w₀ : K)) (c : K), sub_self]
  have h1 : 1 - (R.normChar w₀ : K) ≠ 0 := fun hsub ↦ hnorm (Units.ext (by
    rw [Units.val_one]
    exact (sub_eq_zero.mp hsub).symm))
  exact (smul_eq_zero.mp hdiff).resolve_left (mul_ne_zero h1 c.ne_zero)

/-- Explicit `2 × 2` rational diagonal matrix `diag(1, -1)` for the `q = -1` sharpness witness. -/
def counterexampleFrobMatrix : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 0], ![0, -1]]

/-- Explicit `2 × 2` rational swap matrix `![![0, 1], ![1, 0]]` for the `q = -1` sharpness
witness. -/
def counterexampleMonodromyMatrix : Matrix (Fin 2) (Fin 2) ℚ := ![![0, 1], ![1, 0]]

/-- Sharpness of the non-root-of-unity hypothesis in `monodromy_nilpotent_of_non_root_of_unity`:
at the root of unity `q = -1 ∈ ℚˣ` (`q^2 = 1`), the invertible `2 × 2` matrices
`A = ![![1, 0], ![0, -1]]` and `N = ![![0, 1], ![1, 0]]` satisfy `A * N = (-1 : ℚ) • (N * A)`
while `N ^ 2 = 1` and `¬ IsNilpotent N`. -/
theorem root_of_unity_allows_invertible_intertwiner :
    (-1 : ℚˣ) ^ 2 = 1 ∧
      IsUnit counterexampleFrobMatrix.det ∧
      IsUnit counterexampleMonodromyMatrix.det ∧
      counterexampleFrobMatrix * counterexampleMonodromyMatrix =
        ((-1 : ℚˣ) : ℚ) • (counterexampleMonodromyMatrix * counterexampleFrobMatrix) ∧
      counterexampleMonodromyMatrix ^ 2 = 1 ∧
      ¬ IsNilpotent counterexampleMonodromyMatrix := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Units.ext (by norm_num)
  · rw [Matrix.det_fin_two]
    exact by
      change IsUnit ((1 : ℚ) * (-1) - 0 * 0)
      norm_num
  · rw [Matrix.det_fin_two]
    exact by
      change IsUnit ((0 : ℚ) * 0 - 1 * 1)
      norm_num
  · ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i
    · fin_cases j
      · norm_num [counterexampleFrobMatrix, counterexampleMonodromyMatrix]
      · norm_num [counterexampleFrobMatrix, counterexampleMonodromyMatrix]
    · fin_cases j
      · norm_num [counterexampleFrobMatrix, counterexampleMonodromyMatrix]
      · norm_num [counterexampleFrobMatrix, counterexampleMonodromyMatrix]
  · rw [sq]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i
    · fin_cases j
      · norm_num [counterexampleMonodromyMatrix]
      · norm_num [counterexampleMonodromyMatrix]
    · fin_cases j
      · norm_num [counterexampleMonodromyMatrix]
      · norm_num [counterexampleMonodromyMatrix]
  · rintro ⟨m, hm⟩
    have hdet : (counterexampleMonodromyMatrix ^ m).det = (-1 : ℚ) ^ m := by
      rw [Matrix.det_pow, Matrix.det_fin_two]
      norm_num [counterexampleMonodromyMatrix]
    rw [hm, Matrix.det_zero] at hdet
    exact pow_ne_zero m (by norm_num : (-1 : ℚ) ≠ 0) hdet.symm

private def cyclicShiftLinearMap (K : Type*) [Field K] {m : ℕ} (hm : 0 < m) :
    (Fin m → K) →ₗ[K] (Fin m → K) where
  toFun v i := v ⟨((i : ℕ) + 1) % m, Nat.mod_lt _ hm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma cyclicShiftLinearMap_pow_apply {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    (k : ℕ) (v : Fin m → K) (i : Fin m) :
    ((cyclicShiftLinearMap K hm ^ k) v) i = v ⟨((i : ℕ) + k) % m, Nat.mod_lt _ hm⟩ := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    rfl
  | succ k ih =>
    rw [pow_succ']
    change ((cyclicShiftLinearMap K hm ^ k) v) ⟨((i : ℕ) + 1) % m, Nat.mod_lt _ hm⟩ = _
    rw [ih]
    congr 1
    ext
    simp only [Nat.mod_add_mod]
    rw [show (i : ℕ) + 1 + k = (i : ℕ) + (k + 1) by omega]

/-- Complete characterization of the non-root-of-unity hypothesis: over any field `K`, a unit
`q : Kˣ` forces every finite-dimensional intertwiner `A ∘ N = q • (N ∘ A)` on `Fin n → K` to be
nilpotent if and only if `q` is not a root of unity. -/
theorem forall_intertwiner_nilpotent_iff_non_root_of_unity {K : Type*} [Field K] (q : Kˣ) :
    (∀ (n : ℕ) (A : (Fin n → K) ≃ₗ[K] (Fin n → K)) (N : (Fin n → K) →ₗ[K] (Fin n → K)),
      A.toLinearMap.comp N = (q : K) • (N.comp A.toLinearMap) → IsNilpotent N) ↔
      ∀ m : ℕ, 0 < m → q ^ m ≠ 1 := by
  constructor
  · intro hall m hm hqm
    let A := steinbergWeilEquiv m (MonoidHom.id Kˣ) q
    let N := cyclicShiftLinearMap K hm
    have hcomm : A.toLinearMap.comp N = (q : K) • (N.comp A.toLinearMap) := by
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      change (((q⁻¹ : Kˣ) : K) ^ (i : ℕ)) * v ⟨((i : ℕ) + 1) % m, Nat.mod_lt _ hm⟩ =
        (q : K) * ((((q⁻¹ : Kˣ) : K) ^ (((i : ℕ) + 1) % m)) *
          v ⟨((i : ℕ) + 1) % m, Nat.mod_lt _ hm⟩)
      by_cases hlt : (i : ℕ) + 1 < m
      · have hidx : (⟨((i : ℕ) + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨(i : ℕ) + 1, hlt⟩ := by
          ext
          exact Nat.mod_eq_of_lt hlt
        rw [hidx, Nat.mod_eq_of_lt hlt]
        have hmul : (q : K) * ((q⁻¹ : Kˣ) : K) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        calc
          (((q⁻¹ : Kˣ) : K) ^ (i : ℕ)) * v ⟨(i : ℕ) + 1, hlt⟩
              = ((q : K) * ((q⁻¹ : Kˣ) : K)) *
                  ((((q⁻¹ : Kˣ) : K) ^ (i : ℕ)) * v ⟨(i : ℕ) + 1, hlt⟩) := by rw [hmul, one_mul]
          _ = (q : K) * ((((q⁻¹ : Kˣ) : K) ^ ((i : ℕ) + 1)) * v ⟨(i : ℕ) + 1, hlt⟩) := by
                rw [pow_succ']
                ring
      · have heq : (i : ℕ) + 1 = m := by omega
        have hidx : (⟨((i : ℕ) + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := by
          ext
          change ((i : ℕ) + 1) % m = 0
          rw [heq, Nat.mod_self]
        have hmod : ((i : ℕ) + 1) % m = 0 := by rw [heq, Nat.mod_self]
        have hpow_q : (((q⁻¹ : Kˣ) : K) ^ (i : ℕ)) = (q : K) := by
          have hu : (q⁻¹) ^ (i : ℕ) = q := by
            apply mul_right_cancel (b := q⁻¹)
            rw [← pow_succ, heq, inv_pow, hqm, inv_one, mul_inv_cancel]
          exact (Units.val_pow_eq_pow_val (q⁻¹) (i : ℕ)).symm.trans (congrArg Units.val hu)
        rw [hidx, hmod, pow_zero, one_mul, hpow_q]
    rcases hall m A N hcomm with ⟨k, hk⟩
    have heval := congrFun (LinearMap.congr_fun hk (fun _ ↦ (1 : K))) ⟨0, hm⟩
    rw [cyclicShiftLinearMap_pow_apply] at heval
    exact one_ne_zero heval
  · intro hq n A N hcomm
    exact monodromy_nilpotent_of_non_root_of_unity hq hcomm

end Counterexamples

/-- Concrete dyadic rank-two Steinberg Weil-Deligne representation over `ℚ`. -/
def twoAdicSteinbergTwo : WeilDeligneRep (Multiplicative ℤ) ℚ (Fin 2 → ℚ) :=
  @pAdicSteinbergRep 2 ⟨by decide⟩ 2

/-- Concrete `3`-adic rank-three Steinberg Weil-Deligne representation over `ℚ`. -/
def threeAdicSteinbergThree : WeilDeligneRep (Multiplicative ℤ) ℚ (Fin 3 → ℚ) :=
  @pAdicSteinbergRep 3 ⟨by decide⟩ 3

/-- Monodromy kernel submodule `ker N` of `twoAdicSteinbergTwo`. -/
def twoAdicSteinbergKerOne : WeilDeligneSubmodule twoAdicSteinbergTwo :=
  kerMonodromyPowSubmodule twoAdicSteinbergTwo 1

/-- Monodromy image submodule `range N` of `threeAdicSteinbergThree`. -/
def threeAdicSteinbergRangeOne : WeilDeligneSubmodule threeAdicSteinbergThree :=
  rangeMonodromyPowSubmodule threeAdicSteinbergThree 1

/-- Identity `WeilDeligneHom` on `twoAdicSteinbergTwo`. -/
def twoAdicSteinbergIdHom : WeilDeligneHom twoAdicSteinbergTwo twoAdicSteinbergTwo :=
  WeilDeligneHom.id twoAdicSteinbergTwo

/-- Identity `WeilDeligneHom` on `threeAdicSteinbergThree`. -/
def threeAdicSteinbergIdHom : WeilDeligneHom threeAdicSteinbergThree threeAdicSteinbergThree :=
  WeilDeligneHom.id threeAdicSteinbergThree

/-- Reflexive `WeilDeligneEquiv` on `twoAdicSteinbergTwo`. -/
def twoAdicSteinbergReflEquiv : WeilDeligneEquiv twoAdicSteinbergTwo twoAdicSteinbergTwo :=
  WeilDeligneEquiv.refl twoAdicSteinbergTwo

/-- Reflexive `WeilDeligneEquiv` on `threeAdicSteinbergThree`. -/
def threeAdicSteinbergReflEquiv :
    WeilDeligneEquiv threeAdicSteinbergThree threeAdicSteinbergThree :=
  WeilDeligneEquiv.refl threeAdicSteinbergThree

end GaloisRepresentations.WeilDeligneRep

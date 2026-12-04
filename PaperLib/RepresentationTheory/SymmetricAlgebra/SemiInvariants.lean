module

public import PaperLib.RepresentationTheory.Unipotent.Basic
public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Molien
import Mathlib.RingTheory.IntegralDomain
import TauCeti.LinearAlgebra.SymmetricAlgebra.Trace

/-!
# Character-Twisted Semi-Invariants, Twisted Reynolds Operators, and Generalized Molien Series

For a representation `ρ : Representation R G M` of a monoid `G` on an `R`-module `M` and a
multiplicative character `χ : G →* Rˣ`, replacing `G`-fixed points in `SymmetricAlgebra R M` by
the `χ`-weight space cuts out the module of `χ`-semi-invariants (relative invariants of character
`χ`), forming a homogeneous module over the invariant subalgebra `ρ.symmetricAlgebraInvariants`.
When `G` is a finite group whose order `#G` is invertible in `R`, averaging with `(χ g)⁻¹`
defines the `χ`-twisted Reynolds retraction `ρ.symmetricAlgebraTwistedReynolds χ`, splitting
`SymmetricAlgebra R M` as an `A`-module direct sum of the `χ`-semi-invariants and the kernel of the
twisted Reynolds operator, descending `A`-projectivity, annihilating distinct character weight
spaces over integral domains, and yielding Stanley's character-twisted and isotypic intertwining
Molien formulas over fields.

## Main declarations

- `Representation.symmetricAlgebraSemiInvariants`,
  `Representation.symmetricAlgebraSemiInvariantsOver`,
  `Representation.symmetricAlgebraSemiInvariants_eq_invariants_charTwist`: the `R`-submodule and
  `ρ.symmetricAlgebraInvariants`-submodule of `SymmetricAlgebra R M` consisting of elements `p`
  satisfying `∀ g : G, ρ.symmetricAlgebra g p = (χ g : R) • p`, bridged to
  `Representation.charTwist`.
- `Representation.symmetricAlgebraTwistedReynolds`,
  `Representation.coe_symmetricAlgebraTwistedReynolds_eq_averageMap`: for a finite group `G` with
  `#G` invertible in `R`, the `ρ.symmetricAlgebraInvariants`-linear retraction onto
  `ρ.symmetricAlgebraSemiInvariantsOver χ`, bridged to `Representation.averageMap`.
- `Representation.symmetricAlgebraSemiInvariants_one`,
  `Representation.mul_mem_symmetricAlgebraSemiInvariants`,
  `Representation.pow_mem_symmetricAlgebraSemiInvariants`,
  `Representation.smul_invariants_mem_symmetricAlgebraSemiInvariants`: trivial-character recovery
  of `ρ.symmetricAlgebraInvariants` and character-graded multiplicative closure.
- `Representation.symmetricAlgebraSemiInvariants_comp_of_surjective`,
  `Representation.Equiv.symmetricAlgebraSemiInvariantsLinearEquiv`,
  `Representation.mem_symmetricAlgebraSemiInvariants_iff_of_closure_eq_top`: pullback invariance,
  `R`-linear equivalence transport, and subgroup-generator testing for semi-invariants.
- `Representation.isHomogeneous_symmetricAlgebraSemiInvariants`,
  `Representation.decompose_mem_symmetricAlgebraSemiInvariants_iff`: degree homogeneity of
  `ρ.symmetricAlgebraSemiInvariants χ`.
- `Representation.symmetricAlgebraTwistedReynolds_coe`,
  `Representation.symmetricAlgebraTwistedReynolds_surjective`,
  `Representation.symmetricAlgebraTwistedReynolds_idem`,
  `Representation.coe_symmetricAlgebraTwistedReynolds_mem_homogeneousSubmodule`,
  `Representation.isCompl_range_ker_symmetricAlgebraTwistedReynolds`,
  `Representation.isCompl_symmetricAlgebraSemiInvariantsOver_ker_twistedReynolds`,
  `Representation.symmetricAlgebraEquivProdSemiInvariantsOverKer`,
  `Representation.projective_symmetricAlgebraSemiInvariantsOver`: retraction, idempotence, degree
  preservation, `A`-module direct-sum decomposition, and `Module.Projective` descent.
- `Representation.symmetricAlgebraTwistedReynolds_eq_zero_of_mem_of_ne`: pairwise character
  orthogonality of twisted Reynolds operators over integral domains.
- `Representation.finrank_intertwiningMap_symmetricAlgebraHomogeneous`,
  `Representation.mk_finrank_intertwiningMap_symmetricAlgebraHomogeneous`,
`Representation.mk_finrank_intertwiningMap_symmetricAlgebraHomogeneous_eq_sum_inv_reverse_charpoly`,
  `Representation.intertwiningMapOfLinearCharacterSymmetricAlgebraHomogeneousEquiv`,
  `Representation.finrank_symmetricAlgebraSemiInvariants_inf_homogeneousSubmodule`,
  `Representation.mk_finrank_symmetricAlgebraSemiInvariants_inf_homogeneousSubmodule`,
  `Representation.mk_finrank_symmetricAlgebraSemiInvariants_eq_sum_inv_reverse_charpoly`: Stanley's
  isotypic intertwining and character-twisted degreewise and formal-power-series Molien formulas.
- `Representation.one_not_mem_zmodTwoSwapRep_semiInvariants`,
  `Representation.ι_antiDiag_mem_zmodTwoSwapRep_semiInvariants`,
  `Representation.finrank_zmodTwoSwapRep_semiInvariants_deg_zero`,
  `Representation.finrank_zmodTwoSwapRep_semiInvariants_deg_one`: `[Nontrivial]` separation
  witnesses on `ℚ × ℚ` under `Representation.zmodTwoSwapRep ℚ` and `TauCeti.cyclicTwoSign ℚˣ`.
-/

public section

open TauCeti.SymmetricAlgebra

namespace Representation

/-! ### 1. Character-Twisted Semi-Invariants over `R` and over the Invariant Subalgebra -/

section CommSemiring

variable {R G M : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid M] [Module R M]
variable (ρ : Representation R G M)

/-- The `R`-submodule of `χ`-semi-invariants (relative invariants of character `χ`) in
`SymmetricAlgebra R M`, consisting of all `p` transformed according to `χ g` by every `g : G`. -/
def symmetricAlgebraSemiInvariants (χ : G →* Rˣ) : Submodule R (SymmetricAlgebra R M) where
  carrier := { p | ∀ g : G, ρ.symmetricAlgebra g p = (χ g : R) • p }
  zero_mem' g := by simp
  add_mem' {p q} hp hq g := by
    change ρ.symmetricAlgebra g (p + q) = (χ g : R) • (p + q)
    rw [map_add, hp g, hq g, smul_add]
  smul_mem' r {p} hp g := by
    change ρ.symmetricAlgebra g (r • p) = (χ g : R) • (r • p)
    rw [map_smul, hp g, smul_comm]

/-- Defining carrier characterization of `Representation.symmetricAlgebraSemiInvariants`. -/
theorem symmetricAlgebraSemiInvariants_def (χ : G →* Rˣ) :
    (ρ.symmetricAlgebraSemiInvariants χ : Set (SymmetricAlgebra R M)) =
      { p | ∀ g : G, ρ.symmetricAlgebra g p = (χ g : R) • p } := (rfl)

/-- Membership criterion for `Representation.symmetricAlgebraSemiInvariants`. -/
@[simp, grind =]
theorem mem_symmetricAlgebraSemiInvariants (χ : G →* Rˣ) (p : SymmetricAlgebra R M) :
    p ∈ ρ.symmetricAlgebraSemiInvariants χ ↔
      ∀ g : G, ρ.symmetricAlgebra g p = (χ g : R) • p := Iff.rfl

/-- Multiplication by an element of the invariant subalgebra `ρ.symmetricAlgebraInvariants`
preserves `χ`-semi-invariants. -/
theorem smul_invariants_mem_symmetricAlgebraSemiInvariants {χ : G →* Rˣ}
    (a : ρ.symmetricAlgebraInvariants) {p : SymmetricAlgebra R M}
    (hp : p ∈ ρ.symmetricAlgebraSemiInvariants χ) :
    a • p ∈ ρ.symmetricAlgebraSemiInvariants χ := by
  rw [mem_symmetricAlgebraSemiInvariants]
  intro g
  have ha := (ρ.mem_symmetricAlgebraInvariants a).mp a.2 g
  rw [Subalgebra.smul_def, smul_eq_mul, symmetricAlgebra_apply, map_mul,
    ← symmetricAlgebra_apply, ha, ← symmetricAlgebra_apply, hp g, Algebra.mul_smul_comm]

/-- Left multiplication in `SymmetricAlgebra R M` by `a ∈ ρ.symmetricAlgebraInvariants`
preserves `ρ.symmetricAlgebraSemiInvariants χ`. -/
theorem mul_mem_symmetricAlgebraSemiInvariants_of_mem_invariants {χ : G →* Rˣ}
    {a p : SymmetricAlgebra R M} (ha : a ∈ ρ.symmetricAlgebraInvariants)
    (hp : p ∈ ρ.symmetricAlgebraSemiInvariants χ) :
    a * p ∈ ρ.symmetricAlgebraSemiInvariants χ :=
  ρ.smul_invariants_mem_symmetricAlgebraSemiInvariants ⟨a, ha⟩ hp

/-- The `ρ.symmetricAlgebraInvariants`-submodule of `χ`-semi-invariants in `SymmetricAlgebra R M`,
with the same underlying carrier as `ρ.symmetricAlgebraSemiInvariants χ`. -/
noncomputable def symmetricAlgebraSemiInvariantsOver (χ : G →* Rˣ) :
    Submodule ρ.symmetricAlgebraInvariants (SymmetricAlgebra R M) where
  carrier := { p | ∀ g : G, ρ.symmetricAlgebra g p = (χ g : R) • p }
  zero_mem' g := by simp
  add_mem' {p q} hp hq g := by
    change ρ.symmetricAlgebra g (p + q) = (χ g : R) • (p + q)
    rw [map_add, hp g, hq g, smul_add]
  smul_mem' a {p} hp := ρ.smul_invariants_mem_symmetricAlgebraSemiInvariants a hp

/-- Defining carrier characterization of `Representation.symmetricAlgebraSemiInvariantsOver`. -/
theorem symmetricAlgebraSemiInvariantsOver_def (χ : G →* Rˣ) :
    (ρ.symmetricAlgebraSemiInvariantsOver χ : Set (SymmetricAlgebra R M)) =
      { p | ∀ g : G, ρ.symmetricAlgebra g p = (χ g : R) • p } := (rfl)

/-- Membership criterion for `Representation.symmetricAlgebraSemiInvariantsOver`. -/
@[simp, grind =]
theorem mem_symmetricAlgebraSemiInvariantsOver (χ : G →* Rˣ) (p : SymmetricAlgebra R M) :
    p ∈ ρ.symmetricAlgebraSemiInvariantsOver χ ↔
      ∀ g : G, ρ.symmetricAlgebra g p = (χ g : R) • p := Iff.rfl

/-- Restricting scalars of `ρ.symmetricAlgebraSemiInvariantsOver χ` from
`ρ.symmetricAlgebraInvariants` to `R` recovers `ρ.symmetricAlgebraSemiInvariants χ`. -/
@[simp, grind =]
theorem restrictScalars_symmetricAlgebraSemiInvariantsOver (χ : G →* Rˣ) :
    (ρ.symmetricAlgebraSemiInvariantsOver χ).restrictScalars R =
      ρ.symmetricAlgebraSemiInvariants χ := (rfl)

/-- A degree-one generator `ι R M m` is `χ`-semi-invariant if and only if `m` is a `χ`-weight
vector of `ρ`. -/
@[grind =]
theorem ι_mem_symmetricAlgebraSemiInvariants_iff (χ : G →* Rˣ) (m : M) :
    SymmetricAlgebra.ι R M m ∈ ρ.symmetricAlgebraSemiInvariants χ ↔
      ∀ g : G, ρ g m = (χ g : R) • m := by
  simp only [mem_symmetricAlgebraSemiInvariants, symmetricAlgebra_ι, ← map_smul,
    (SymmetricAlgebra.ι_injective R M).eq_iff]

/-- Scalar constants `algebraMap R (SymmetricAlgebra R M) r` transform trivially under `G`, so
`algebraMap R _ r` is `χ`-semi-invariant iff `r = (χ g : R) * r` for every `g : G`. -/
theorem algebraMap_mem_symmetricAlgebraSemiInvariants_iff (χ : G →* Rˣ) (r : R) :
    algebraMap R (SymmetricAlgebra R M) r ∈ ρ.symmetricAlgebraSemiInvariants χ ↔
      ∀ g : G, r = (χ g : R) * r := by
  simp only [mem_symmetricAlgebraSemiInvariants, symmetricAlgebra_apply, AlgHom.commutes,
    Algebra.smul_def, ← map_mul, (SymmetricAlgebra.algebraMap_leftInverse M).injective.eq_iff]

/-! ### 2. Multiplicative Character Grading, Functorial Transport, and Homogeneity -/

/-- For the trivial character `1 : G →* Rˣ`, the `1`-semi-invariant submodule equals the
invariant subalgebra `ρ.symmetricAlgebraInvariants` viewed as an `R`-submodule. -/
@[simp, grind =]
theorem symmetricAlgebraSemiInvariants_one :
    ρ.symmetricAlgebraSemiInvariants 1 = Subalgebra.toSubmodule ρ.symmetricAlgebraInvariants := by
  ext p; simp

/-- The product of a `χ`-semi-invariant and a `ψ`-semi-invariant in `SymmetricAlgebra R M` is a
`(χ * ψ)`-semi-invariant. -/
theorem mul_mem_symmetricAlgebraSemiInvariants {χ ψ : G →* Rˣ} {p q : SymmetricAlgebra R M}
    (hp : p ∈ ρ.symmetricAlgebraSemiInvariants χ)
    (hq : q ∈ ρ.symmetricAlgebraSemiInvariants ψ) :
    p * q ∈ ρ.symmetricAlgebraSemiInvariants (χ * ψ) := by
  rw [mem_symmetricAlgebraSemiInvariants]
  intro g
  have hpg := (ρ.mem_symmetricAlgebraSemiInvariants χ p).mp hp g
  have hqg := (ρ.mem_symmetricAlgebraSemiInvariants ψ q).mp hq g
  rw [symmetricAlgebra_apply, map_mul, ← symmetricAlgebra_apply, ← symmetricAlgebra_apply,
    hpg, hqg, smul_mul_smul_comm, MonoidHom.mul_apply, Units.val_mul]

/-- The `k`-th power of a `χ`-semi-invariant in `SymmetricAlgebra R M` is a
`(χ ^ k)`-semi-invariant. -/
theorem pow_mem_symmetricAlgebraSemiInvariants {χ : G →* Rˣ} {p : SymmetricAlgebra R M}
    (hp : p ∈ ρ.symmetricAlgebraSemiInvariants χ) (k : ℕ) :
    p ^ k ∈ ρ.symmetricAlgebraSemiInvariants (χ ^ k) := by
  rw [mem_symmetricAlgebraSemiInvariants]
  intro g
  rw [symmetricAlgebra_apply, map_pow, ← symmetricAlgebra_apply,
    (ρ.mem_symmetricAlgebraSemiInvariants χ p).mp hp g, smul_pow, MonoidHom.pow_apply,
    Units.val_pow_eq_pow_val]

variable {ρ} in
/-- An intertwining map `f : M →ₗ[R] N` carries `χ`-semi-invariants of `ρ` to
`χ`-semi-invariants of `ρ'` under `SymmetricAlgebra.map R f`. -/
theorem map_mem_symmetricAlgebraSemiInvariants {N : Type*} [AddCommMonoid N] [Module R N]
    {ρ' : Representation R G N} {f : M →ₗ[R] N} (hf : IsIntertwiningMap ρ ρ' f)
    {χ : G →* Rˣ} {p : SymmetricAlgebra R M} (hp : p ∈ ρ.symmetricAlgebraSemiInvariants χ) :
    SymmetricAlgebra.map R f p ∈ ρ'.symmetricAlgebraSemiInvariants χ := by
  rw [mem_symmetricAlgebraSemiInvariants]
  intro g
  rw [← AlgHom.toLinearMap_apply, ← hf.symmetricAlgebraMap.isIntertwining,
    (ρ.mem_symmetricAlgebraSemiInvariants χ p).mp hp g, AlgHom.toLinearMap_apply, map_smul]
  rfl

/-- Pulling back a representation and character along a surjective monoid homomorphism
`f : H →* G` leaves the submodule of semi-invariants unchanged. -/
theorem symmetricAlgebraSemiInvariants_comp_of_surjective {H : Type*} [Monoid H]
    (f : H →* G) (hf : Function.Surjective f) (χ : G →* Rˣ) :
    Representation.symmetricAlgebraSemiInvariants (ρ.comp f) (χ.comp f) =
      ρ.symmetricAlgebraSemiInvariants χ := by
  ext p
  simp only [mem_symmetricAlgebraSemiInvariants, symmetricAlgebra_comp_apply, MonoidHom.comp_apply]
  exact ⟨fun hp g ↦ by obtain ⟨h, rfl⟩ := hf g; exact hp h, fun hp h ↦ hp (f h)⟩

/-- Every `χ`-semi-invariant submodule `ρ.symmetricAlgebraSemiInvariants χ` is homogeneous with
respect to the canonical degree grading `homogeneousSubmodule R M` of `SymmetricAlgebra R M`. -/
theorem isHomogeneous_symmetricAlgebraSemiInvariants (χ : G →* Rˣ) :
    DirectSum.SetLike.IsHomogeneous (homogeneousSubmodule R M)
      (ρ.symmetricAlgebraSemiInvariants χ) := by
  intro n p hp
  rw [mem_symmetricAlgebraSemiInvariants]
  intro g
  rw [← decompose_symmetricAlgebra, (ρ.mem_symmetricAlgebraSemiInvariants χ p).mp hp g,
    ← DirectSum.decomposeLinearEquiv_apply, map_smul, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.smul_apply, Submodule.coe_smul]

/-- An element `p : SymmetricAlgebra R M` belongs to `ρ.symmetricAlgebraSemiInvariants χ` if and
only if its homogeneous component of degree `n` belongs to `ρ.symmetricAlgebraSemiInvariants χ`
for every `n : ℕ`. -/
theorem decompose_mem_symmetricAlgebraSemiInvariants_iff (χ : G →* Rˣ)
    (p : SymmetricAlgebra R M) :
    p ∈ ρ.symmetricAlgebraSemiInvariants χ ↔
      ∀ n : ℕ, (DirectSum.decompose (homogeneousSubmodule R M) p n : SymmetricAlgebra R M) ∈
        ρ.symmetricAlgebraSemiInvariants χ := by
  classical
  refine ⟨fun hp n ↦ ρ.isHomogeneous_symmetricAlgebraSemiInvariants χ n hp, fun hp ↦ ?_⟩
  rw [← DirectSum.sum_support_decompose (homogeneousSubmodule R M) p]
  exact Submodule.sum_mem _ fun n _ ↦ hp n

end CommSemiring

namespace Equiv

variable {R G M N : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] {ρ : Representation R G M} {σ : Representation R G N}

/-- An equivalence of representations `e : ρ.Equiv σ` induces an `R`-linear isomorphism between
their `χ`-semi-invariant submodules in `SymmetricAlgebra R M` and `SymmetricAlgebra R N`. -/
noncomputable def symmetricAlgebraSemiInvariantsLinearEquiv (e : ρ.Equiv σ) (χ : G →* Rˣ) :
    ρ.symmetricAlgebraSemiInvariants χ ≃ₗ[R] σ.symmetricAlgebraSemiInvariants χ where
  toFun p := ⟨SymmetricAlgebra.mapEquiv R e.toLinearEquiv p, by
    rw [SymmetricAlgebra.mapEquiv_apply]
    exact map_mem_symmetricAlgebraSemiInvariants
      ⟨IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap⟩ p.2⟩
  invFun q := ⟨(SymmetricAlgebra.mapEquiv R e.toLinearEquiv).symm q, by
    rw [SymmetricAlgebra.mapEquiv_symm, SymmetricAlgebra.mapEquiv_apply]
    exact map_mem_symmetricAlgebraSemiInvariants
      ⟨IntertwiningMap.isIntertwining σ ρ e.symm.toIntertwiningMap⟩ q.2⟩
  left_inv p := Subtype.ext <|
    (SymmetricAlgebra.mapEquiv R e.toLinearEquiv).symm_apply_apply (p : SymmetricAlgebra R M)
  right_inv q := Subtype.ext <|
    (SymmetricAlgebra.mapEquiv R e.toLinearEquiv).apply_symm_apply (q : SymmetricAlgebra R N)
  map_add' p₁ p₂ := Subtype.ext <|
    map_add (SymmetricAlgebra.mapEquiv R e.toLinearEquiv) (p₁ : SymmetricAlgebra R M) p₂
  map_smul' r p := Subtype.ext <|
    map_smul (SymmetricAlgebra.mapEquiv R e.toLinearEquiv) r (p : SymmetricAlgebra R M)

/-- Coercing `e.symmetricAlgebraSemiInvariantsLinearEquiv χ p` to `SymmetricAlgebra R N` applies
`SymmetricAlgebra.mapEquiv R e.toLinearEquiv`. -/
@[simp, grind =]
theorem coe_symmetricAlgebraSemiInvariantsLinearEquiv_apply (e : ρ.Equiv σ) (χ : G →* Rˣ)
    (p : ρ.symmetricAlgebraSemiInvariants χ) :
    (e.symmetricAlgebraSemiInvariantsLinearEquiv χ p : SymmetricAlgebra R N) =
      SymmetricAlgebra.mapEquiv R e.toLinearEquiv p := (rfl)

/-- Coercing `(e.symmetricAlgebraSemiInvariantsLinearEquiv χ).symm q` to `SymmetricAlgebra R M`
applies `(SymmetricAlgebra.mapEquiv R e.toLinearEquiv).symm`. -/
@[simp, grind =]
theorem coe_symmetricAlgebraSemiInvariantsLinearEquiv_symm_apply (e : ρ.Equiv σ) (χ : G →* Rˣ)
    (q : σ.symmetricAlgebraSemiInvariants χ) :
    ((e.symmetricAlgebraSemiInvariantsLinearEquiv χ).symm q : SymmetricAlgebra R M) =
      (SymmetricAlgebra.mapEquiv R e.toLinearEquiv).symm q := (rfl)

end Equiv

section GroupClosure

variable {R G M : Type*} [CommSemiring R] [Group G] [AddCommMonoid M] [Module R M]
variable (ρ : Representation R G M)

/-- Semi-invariance of `p : SymmetricAlgebra R M` under `χ : G →* Rˣ` may be tested on any subset
`s ⊆ G` whose subgroup closure is `⊤`. -/
theorem mem_symmetricAlgebraSemiInvariants_iff_of_closure_eq_top {s : Set G}
    (hs : Subgroup.closure s = ⊤) (χ : G →* Rˣ) (p : SymmetricAlgebra R M) :
    p ∈ ρ.symmetricAlgebraSemiInvariants χ ↔
      ∀ g ∈ s, ρ.symmetricAlgebra g p = (χ g : R) • p := by
  rw [mem_symmetricAlgebraSemiInvariants]
  refine ⟨fun h g _ ↦ h g, fun h g ↦ ?_⟩
  induction hs.ge (Subgroup.mem_top g) using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => simp
  | mul g g' _ _ hg hg' =>
    rw [map_mul, mul_apply_eq_comp, hg', map_smul, hg, smul_smul, χ.map_mul, Units.val_mul,
      mul_comm]
  | inv g _ hg =>
    calc
      ρ.symmetricAlgebra g⁻¹ p = ρ.symmetricAlgebra g⁻¹ ((1 : R) • p) := by rw [one_smul]
      _ = ρ.symmetricAlgebra g⁻¹ ((((χ g⁻¹ : Rˣ) * χ g : Rˣ) : R) • p) := by
        rw [χ.map_inv, inv_mul_cancel, Units.val_one]
      _ = (χ g⁻¹ : R) • ρ.symmetricAlgebra g⁻¹ ((χ g : R) • p) := by
        rw [Units.val_mul, mul_smul, map_smul]
      _ = (χ g⁻¹ : R) • p := by
        rw [← hg, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

end GroupClosure

/-! ### 3. Character-Twisted Reynolds Operator, Splitting, Projectivity, and Orthogonality -/

section CharTwistBridge

variable {R G M : Type*} [CommRing R] [Group G] [AddCommMonoid M] [Module R M]
variable (ρ : Representation R G M)

/-- Over a commutative ring `R` and group `G`, the `R`-submodule of `χ`-semi-invariants in
`SymmetricAlgebra R M` coincides with the `G`-invariant subspace of the character twist
`charTwist χ⁻¹ ρ.symmetricAlgebra`. -/
theorem symmetricAlgebraSemiInvariants_eq_invariants_charTwist (χ : G →* Rˣ) :
    ρ.symmetricAlgebraSemiInvariants χ = (charTwist χ⁻¹ ρ.symmetricAlgebra).invariants := by
  ext p
  simp only [mem_symmetricAlgebraSemiInvariants, mem_invariants, charTwist_apply_apply,
    MonoidHom.inv_apply]
  refine ⟨fun hp g ↦ ?_, fun hp g ↦ ?_⟩
  · rw [hp g, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  · have h := congrArg ((χ g : R) • ·) (hp g)
    rwa [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul] at h

end CharTwistBridge

section TwistedReynolds

variable {R G M : Type*} [CommRing R] [Group G] [Fintype G] [Invertible (Fintype.card G : R)]
  [AddCommMonoid M] [Module R M]
variable (ρ : Representation R G M)

/-- Normalized character-twisted group averages belong to
`ρ.symmetricAlgebraSemiInvariantsOver χ`. -/
theorem twistedReynoldsSum_mem_symmetricAlgebraSemiInvariantsOver (χ : G →* Rˣ)
    (p : SymmetricAlgebra R M) :
    ⅟(Fintype.card G : R) • ∑ g : G, (((χ g)⁻¹ : Rˣ) : R) • ρ.symmetricAlgebra g p ∈
      ρ.symmetricAlgebraSemiInvariantsOver χ := by
  rw [mem_symmetricAlgebraSemiInvariantsOver]
  intro h
  rw [map_smul, map_sum, smul_comm (χ h : R) (⅟(Fintype.card G : R))]
  congr 1
  set f : G → SymmetricAlgebra R M := fun x ↦ (((χ x)⁻¹ : Rˣ) : R) • ρ.symmetricAlgebra x p
  have hlhs : (∑ g : G, (ρ.symmetricAlgebra h) (f g)) = ∑ g : G, (χ h : R) • f (h * g) := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    dsimp only [f]
    rw [map_smul, ← mul_apply_eq_comp, ← ρ.symmetricAlgebra.map_mul, χ.map_mul, mul_inv_rev,
      Units.val_mul, smul_smul, ← mul_assoc, mul_comm (χ h : R) (((χ g)⁻¹ : Rˣ) : R),
      mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [hlhs, ← Finset.smul_sum, (Group.mulLeft_bijective h).sum_comp f]

/-- The `χ`-twisted Reynolds operator
`p ↦ ⅟(#G : R) • ∑ g : G, ((χ g)⁻¹ : Rˣ) • ρ.symmetricAlgebra g p`, bundled as a
`ρ.symmetricAlgebraInvariants`-linear map onto `ρ.symmetricAlgebraSemiInvariantsOver χ`. -/
noncomputable def symmetricAlgebraTwistedReynolds (χ : G →* Rˣ) :
    SymmetricAlgebra R M →ₗ[ρ.symmetricAlgebraInvariants]
      ρ.symmetricAlgebraSemiInvariantsOver χ where
  toFun p :=
    let s := ∑ g : G, (((χ g)⁻¹ : Rˣ) : R) • ρ.symmetricAlgebra g p
    ⟨⅟(Fintype.card G : R) • s,
      ρ.twistedReynoldsSum_mem_symmetricAlgebraSemiInvariantsOver χ p⟩
  map_add' p q := Subtype.ext <| by
    simp only [Submodule.coe_add, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a p := Subtype.ext <| by
    have ha := (ρ.mem_symmetricAlgebraInvariants a).mp a.2
    simp only [RingHom.id_apply, SetLike.val_smul, Subalgebra.smul_def, smul_eq_mul]
    rw [Algebra.mul_smul_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [symmetricAlgebra_apply, map_mul, ← symmetricAlgebra_apply, ha g,
      ← symmetricAlgebra_apply, Algebra.mul_smul_comm]

/-- Defining formula for `Representation.symmetricAlgebraTwistedReynolds`. -/
theorem symmetricAlgebraTwistedReynolds_def (χ : G →* Rˣ) (p : SymmetricAlgebra R M) :
    ρ.symmetricAlgebraTwistedReynolds χ p =
      ⟨⅟(Fintype.card G : R) • ∑ g : G, (((χ g)⁻¹ : Rˣ) : R) • ρ.symmetricAlgebra g p,
        ρ.twistedReynoldsSum_mem_symmetricAlgebraSemiInvariantsOver χ p⟩ := (rfl)

/-- Underlying value of `ρ.symmetricAlgebraTwistedReynolds χ p` in `SymmetricAlgebra R M`. -/
@[simp, grind =]
theorem coe_symmetricAlgebraTwistedReynolds_apply (χ : G →* Rˣ) (p : SymmetricAlgebra R M) :
    (ρ.symmetricAlgebraTwistedReynolds χ p : SymmetricAlgebra R M) =
      ⅟(Fintype.card G : R) • ∑ g : G, (((χ g)⁻¹ : Rˣ) : R) • ρ.symmetricAlgebra g p := (rfl)

/-- At the trivial character `1`, the twisted Reynolds operator agrees in `SymmetricAlgebra R M`
with the untwisted Reynolds operator `ρ.symmetricAlgebraReynolds`. -/
@[grind =]
theorem coe_symmetricAlgebraTwistedReynolds_one_apply (p : SymmetricAlgebra R M) :
    (ρ.symmetricAlgebraTwistedReynolds 1 p : SymmetricAlgebra R M) =
      ρ.symmetricAlgebraReynolds p := by
  rw [coe_symmetricAlgebraTwistedReynolds_apply, coe_symmetricAlgebraReynolds_eq_sum]
  simp

/-- In `SymmetricAlgebra R M`, the `χ`-twisted Reynolds operator agrees with
`Representation.averageMap` of `charTwist χ⁻¹ ρ.symmetricAlgebra`. -/
theorem coe_symmetricAlgebraTwistedReynolds_eq_averageMap (χ : G →* Rˣ)
    (p : SymmetricAlgebra R M) :
    (ρ.symmetricAlgebraTwistedReynolds χ p : SymmetricAlgebra R M) =
      (charTwist χ⁻¹ ρ.symmetricAlgebra).averageMap p := by
  rw [coe_symmetricAlgebraTwistedReynolds_apply, averageMap, GroupAlgebra.average, map_smul,
    map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [asAlgebraHom_of, charTwist_apply_apply, MonoidHom.inv_apply]

/-- The `χ`-twisted Reynolds operator restricts to the identity on `χ`-semi-invariants. -/
@[simp, grind =]
theorem symmetricAlgebraTwistedReynolds_coe (χ : G →* Rˣ)
    (p : ρ.symmetricAlgebraSemiInvariantsOver χ) :
    ρ.symmetricAlgebraTwistedReynolds χ p = p := by
  apply Subtype.ext
  rw [coe_symmetricAlgebraTwistedReynolds_apply]
  have hsum : (∑ g : G, (((χ g)⁻¹ : Rˣ) : R) • ρ.symmetricAlgebra g p) =
      (Fintype.card G : R) • (p : SymmetricAlgebra R M) := by
    calc
      (∑ g : G, (((χ g)⁻¹ : Rˣ) : R) • ρ.symmetricAlgebra g p) =
          ∑ _g : G, (p : SymmetricAlgebra R M) := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [p.2 g, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = (Fintype.card G : R) • (p : SymmetricAlgebra R M) := by
        rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, invOf_mul_self, one_smul]

/-- If `p ∈ ρ.symmetricAlgebraSemiInvariants χ`, then the `χ`-twisted Reynolds operator fixes
`p` in `SymmetricAlgebra R M`. -/
theorem coe_symmetricAlgebraTwistedReynolds_eq_self_of_mem {χ : G →* Rˣ}
    {p : SymmetricAlgebra R M} (hp : p ∈ ρ.symmetricAlgebraSemiInvariants χ) :
    (ρ.symmetricAlgebraTwistedReynolds χ p : SymmetricAlgebra R M) = p :=
  congrArg Subtype.val (ρ.symmetricAlgebraTwistedReynolds_coe χ ⟨p, hp⟩)

/-- The `χ`-twisted Reynolds operator maps onto `ρ.symmetricAlgebraSemiInvariantsOver χ`. -/
theorem symmetricAlgebraTwistedReynolds_surjective (χ : G →* Rˣ) :
    Function.Surjective (ρ.symmetricAlgebraTwistedReynolds χ) :=
  fun p ↦ ⟨p, ρ.symmetricAlgebraTwistedReynolds_coe χ p⟩

/-- Range of the `χ`-twisted Reynolds operator equals `⊤` inside
`ρ.symmetricAlgebraSemiInvariantsOver χ`. -/
@[simp, grind =]
theorem range_symmetricAlgebraTwistedReynolds (χ : G →* Rˣ) :
    LinearMap.range (ρ.symmetricAlgebraTwistedReynolds χ) = ⊤ :=
  LinearMap.range_eq_of_proj (ρ.symmetricAlgebraTwistedReynolds_coe χ)

/-- Range of the `χ`-twisted Reynolds endomorphism composed with `Submodule.subtype` equals
`ρ.symmetricAlgebraSemiInvariantsOver χ`. -/
@[simp, grind =]
theorem range_subtype_comp_symmetricAlgebraTwistedReynolds (χ : G →* Rˣ) :
    LinearMap.range
        ((ρ.symmetricAlgebraSemiInvariantsOver χ).subtype ∘ₗ
          ρ.symmetricAlgebraTwistedReynolds χ) =
      ρ.symmetricAlgebraSemiInvariantsOver χ := by
  rw [LinearMap.range_comp, range_symmetricAlgebraTwistedReynolds, Submodule.map_top,
    Submodule.range_subtype]

/-- Idempotence of the `χ`-twisted Reynolds operator: applying it twice equals applying it once. -/
@[grind =]
theorem symmetricAlgebraTwistedReynolds_idem (χ : G →* Rˣ) (p : SymmetricAlgebra R M) :
    ρ.symmetricAlgebraTwistedReynolds χ (ρ.symmetricAlgebraTwistedReynolds χ p) =
      ρ.symmetricAlgebraTwistedReynolds χ p :=
  ρ.symmetricAlgebraTwistedReynolds_coe χ (ρ.symmetricAlgebraTwistedReynolds χ p)

/-- Equivariance of the `χ`-twisted Reynolds operator under the induced `G`-action: applying
`ρ.symmetricAlgebra g` before `symmetricAlgebraTwistedReynolds χ` scales the result by `χ g`. -/
@[grind =]
theorem symmetricAlgebraTwistedReynolds_symmetricAlgebra (χ : G →* Rˣ) (g : G)
    (p : SymmetricAlgebra R M) :
    (ρ.symmetricAlgebraTwistedReynolds χ (ρ.symmetricAlgebra g p) : SymmetricAlgebra R M) =
      (χ g : R) • (ρ.symmetricAlgebraTwistedReynolds χ p : SymmetricAlgebra R M) := by
  rw [coe_symmetricAlgebraTwistedReynolds_apply, coe_symmetricAlgebraTwistedReynolds_apply,
    smul_comm (χ g : R) (⅟(Fintype.card G : R))]
  congr 1
  set f : G → SymmetricAlgebra R M := fun x ↦ (((χ x)⁻¹ : Rˣ) : R) • ρ.symmetricAlgebra x p
  have hlhs : (∑ h : G, (((χ h)⁻¹ : Rˣ) : R) • ρ.symmetricAlgebra h (ρ.symmetricAlgebra g p)) =
      ∑ h : G, (χ g : R) • f (h * g) := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    dsimp only [f]
    rw [← mul_apply_eq_comp, ← ρ.symmetricAlgebra.map_mul, χ.map_mul, mul_inv_rev,
      Units.val_mul, smul_smul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul]
  rw [hlhs, ← Finset.smul_sum, (Group.mulRight_bijective g).sum_comp f]

/-- The `χ`-twisted Reynolds operator preserves every homogeneous submodule
`homogeneousSubmodule R M n`. -/
theorem coe_symmetricAlgebraTwistedReynolds_mem_homogeneousSubmodule (χ : G →* Rˣ) {n : ℕ}
    {p : SymmetricAlgebra R M} (hp : p ∈ homogeneousSubmodule R M n) :
    (ρ.symmetricAlgebraTwistedReynolds χ p : SymmetricAlgebra R M) ∈
      homogeneousSubmodule R M n := by
  rw [coe_symmetricAlgebraTwistedReynolds_apply]
  exact Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun g _ ↦
    Submodule.smul_mem _ _ (ρ.symmetricAlgebra_mem_homogeneousSubmodule g hp)

/-- `ρ.symmetricAlgebraInvariants`-module direct-sum decomposition of `SymmetricAlgebra R M`
into `ρ.symmetricAlgebraSemiInvariantsOver χ` and the kernel of
`ρ.symmetricAlgebraTwistedReynolds χ`. -/
theorem isCompl_symmetricAlgebraSemiInvariantsOver_ker_twistedReynolds (χ : G →* Rˣ) :
    IsCompl (ρ.symmetricAlgebraSemiInvariantsOver χ)
      (LinearMap.ker (ρ.symmetricAlgebraTwistedReynolds χ)) :=
  LinearMap.isCompl_of_proj (ρ.symmetricAlgebraTwistedReynolds_coe χ)

/-- `ρ.symmetricAlgebraInvariants`-module direct-sum decomposition of `SymmetricAlgebra R M` into
the range and kernel of the `χ`-twisted Reynolds endomorphism. -/
theorem isCompl_range_ker_symmetricAlgebraTwistedReynolds (χ : G →* Rˣ) :
    IsCompl
      (LinearMap.range
        ((ρ.symmetricAlgebraSemiInvariantsOver χ).subtype ∘ₗ
          ρ.symmetricAlgebraTwistedReynolds χ))
      (LinearMap.ker (ρ.symmetricAlgebraTwistedReynolds χ)) := by
  rw [range_subtype_comp_symmetricAlgebraTwistedReynolds]
  exact ρ.isCompl_symmetricAlgebraSemiInvariantsOver_ker_twistedReynolds χ

/-- Explicit `ρ.symmetricAlgebraInvariants`-linear splitting equivalence
`SymmetricAlgebra R M ≃ (Sym_R(M)^χ × ker R_χ)` via `p ↦ (R_χ p, p - R_χ p)`. -/
noncomputable def symmetricAlgebraEquivProdSemiInvariantsOverKer (χ : G →* Rˣ) :
    SymmetricAlgebra R M ≃ₗ[ρ.symmetricAlgebraInvariants]
      ρ.symmetricAlgebraSemiInvariantsOver χ ×
        LinearMap.ker (ρ.symmetricAlgebraTwistedReynolds χ) where
  toFun p := (ρ.symmetricAlgebraTwistedReynolds χ p,
    ⟨p - (ρ.symmetricAlgebraTwistedReynolds χ p : SymmetricAlgebra R M), by
      rw [LinearMap.mem_ker, map_sub, ρ.symmetricAlgebraTwistedReynolds_idem χ p, sub_self]⟩)
  invFun xy := (xy.1 : SymmetricAlgebra R M) + (xy.2 : SymmetricAlgebra R M)
  left_inv p := add_sub_cancel (ρ.symmetricAlgebraTwistedReynolds χ p : SymmetricAlgebra R M) p
  right_inv xy := Prod.ext (by
      dsimp only
      rw [map_add, ρ.symmetricAlgebraTwistedReynolds_coe χ xy.1,
        LinearMap.mem_ker.mp xy.2.2, add_zero])
    (Subtype.ext <| by
      dsimp only
      rw [map_add, ρ.symmetricAlgebraTwistedReynolds_coe χ xy.1,
        LinearMap.mem_ker.mp xy.2.2, Submodule.coe_add, Submodule.coe_zero, add_zero,
        add_sub_cancel_left])
  map_add' p q := Prod.ext (map_add _ p q) (Subtype.ext <| by
    dsimp only [Prod.snd_add]
    rw [Submodule.coe_add, map_add, Submodule.coe_add]
    exact add_sub_add_comm p q _ _)
  map_smul' a p := Prod.ext (map_smul _ a p) (Subtype.ext <| by
    dsimp only [RingHom.id_apply, Prod.smul_snd]
    rw [SetLike.val_smul, map_smul, SetLike.val_smul, smul_sub])

/-- Defining pair formula for `Representation.symmetricAlgebraEquivProdSemiInvariantsOverKer`. -/
theorem symmetricAlgebraEquivProdSemiInvariantsOverKer_def (χ : G →* Rˣ)
    (p : SymmetricAlgebra R M) :
    ρ.symmetricAlgebraEquivProdSemiInvariantsOverKer χ p =
      (ρ.symmetricAlgebraTwistedReynolds χ p,
        ⟨p - (ρ.symmetricAlgebraTwistedReynolds χ p : SymmetricAlgebra R M), by
          rw [LinearMap.mem_ker, map_sub, ρ.symmetricAlgebraTwistedReynolds_idem χ p, sub_self]⟩) :=
  (rfl)

/-- First component of `ρ.symmetricAlgebraEquivProdSemiInvariantsOverKer χ p` is
`ρ.symmetricAlgebraTwistedReynolds χ p`. -/
@[simp, grind =]
theorem fst_symmetricAlgebraEquivProdSemiInvariantsOverKer_apply (χ : G →* Rˣ)
    (p : SymmetricAlgebra R M) :
    (ρ.symmetricAlgebraEquivProdSemiInvariantsOverKer χ p).1 =
      ρ.symmetricAlgebraTwistedReynolds χ p := (rfl)

/-- Coercion of the second component of `ρ.symmetricAlgebraEquivProdSemiInvariantsOverKer χ p` to
`SymmetricAlgebra R M`. -/
@[simp, grind =]
theorem coe_snd_symmetricAlgebraEquivProdSemiInvariantsOverKer_apply (χ : G →* Rˣ)
    (p : SymmetricAlgebra R M) :
    ((ρ.symmetricAlgebraEquivProdSemiInvariantsOverKer χ p).2 : SymmetricAlgebra R M) =
      p - (ρ.symmetricAlgebraTwistedReynolds χ p : SymmetricAlgebra R M) := (rfl)

/-- Inverse of `ρ.symmetricAlgebraEquivProdSemiInvariantsOverKer χ` sums the two components in
`SymmetricAlgebra R M`. -/
@[simp, grind =]
theorem symmetricAlgebraEquivProdSemiInvariantsOverKer_symm_apply (χ : G →* Rˣ)
    (xy : ρ.symmetricAlgebraSemiInvariantsOver χ ×
      LinearMap.ker (ρ.symmetricAlgebraTwistedReynolds χ)) :
    (ρ.symmetricAlgebraEquivProdSemiInvariantsOverKer χ).symm xy =
      (xy.1 : SymmetricAlgebra R M) + (xy.2 : SymmetricAlgebra R M) := (rfl)

/-- Whenever `SymmetricAlgebra R M` is a projective module over `ρ.symmetricAlgebraInvariants`,
every `χ`-semi-invariant module `ρ.symmetricAlgebraSemiInvariantsOver χ` is also projective over
`ρ.symmetricAlgebraInvariants`. -/
theorem projective_symmetricAlgebraSemiInvariantsOver (χ : G →* Rˣ)
    [Module.Projective ρ.symmetricAlgebraInvariants (SymmetricAlgebra R M)] :
    Module.Projective ρ.symmetricAlgebraInvariants (ρ.symmetricAlgebraSemiInvariantsOver χ) :=
  Module.Projective.of_split (ρ.symmetricAlgebraSemiInvariantsOver χ).subtype
    (ρ.symmetricAlgebraTwistedReynolds χ)
    (LinearMap.ext <| ρ.symmetricAlgebraTwistedReynolds_coe χ)

/-- **Character orthogonality of twisted Reynolds projections:** over an integral domain `R`, for
distinct characters `χ ≠ ψ`, the `χ`-twisted Reynolds operator annihilates every
`ψ`-semi-invariant `q ∈ ρ.symmetricAlgebraSemiInvariants ψ`. -/
theorem symmetricAlgebraTwistedReynolds_eq_zero_of_mem_of_ne [IsDomain R] {χ ψ : G →* Rˣ}
    (hne : χ ≠ ψ) {q : SymmetricAlgebra R M} (hq : q ∈ ρ.symmetricAlgebraSemiInvariants ψ) :
    ρ.symmetricAlgebraTwistedReynolds χ q = 0 := by
  apply Subtype.ext
  rw [coe_symmetricAlgebraTwistedReynolds_apply, Submodule.coe_zero]
  let f : G →* R := (Units.coeHom R).comp (χ⁻¹ * ψ)
  have hf : f ≠ 1 := fun h ↦ hne <| MonoidHom.ext fun g ↦
    inv_mul_eq_one.mp <| Units.ext <| congrArg (· g) h
  have hrew : (∑ g : G, (((χ g)⁻¹ : Rˣ) : R) • ρ.symmetricAlgebra g q) =
      (∑ g : G, f g) • q := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [(ρ.mem_symmetricAlgebraSemiInvariants ψ q).mp hq g, smul_smul, MonoidHom.comp_apply,
      Units.coeHom_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
  rw [hrew, sum_hom_units_eq_zero f hf, zero_smul, smul_zero]

end TwistedReynolds

/-! ### 4. Stanley's Character-Twisted and Isotypic Intertwining Molien Formulas -/

section LinearCharacterIntertwining

variable {K G M : Type*} [Field K] [Group G] [AddCommMonoid M] [Module K M]
variable (ρ : Representation K G M)

/-- Canonical `K`-linear isomorphism identifying intertwining maps from the one-dimensional
character representation `ofLinearCharacter χ` into `ρ.symmetricAlgebraHomogeneous n` with the
degree-`n` piece `↥(ρ.symmetricAlgebraSemiInvariants χ ⊓ homogeneousSubmodule K M n)` via
evaluation at `1 : K`. -/
noncomputable def intertwiningMapOfLinearCharacterSymmetricAlgebraHomogeneousEquiv
    (χ : G →* Kˣ) (n : ℕ) :
    IntertwiningMap (ofLinearCharacter χ) (ρ.symmetricAlgebraHomogeneous n) ≃ₗ[K]
      ↥(ρ.symmetricAlgebraSemiInvariants χ ⊓ homogeneousSubmodule K M n) where
  toFun f := ⟨(f 1 : SymmetricAlgebra K M), ⟨(ρ.mem_symmetricAlgebraSemiInvariants χ _).mpr
    fun g ↦ by
      have h := congrArg Subtype.val
        (IntertwiningMap.isIntertwining
          (ofLinearCharacter χ) (ρ.symmetricAlgebraHomogeneous n) f g 1)
      have hf1 : (f ((ofLinearCharacter χ g) 1) : SymmetricAlgebra K M) =
          (χ g : K) • (f 1 : SymmetricAlgebra K M) := by
        rw [ofLinearCharacter_apply, ← smul_eq_mul, map_smul, Submodule.coe_smul]
      rw [coe_symmetricAlgebraHomogeneous_apply, hf1] at h
      exact h.symm, (f 1).2⟩⟩
  invFun p :=
    (LinearMap.toSpanSingleton K (homogeneousSubmodule K M n)
      ⟨p.1, p.2.2⟩).intertwiningMap_of_isIntertwiningMap _ _ fun g c ↦ by
      apply Subtype.ext
      rw [ofLinearCharacter_apply, LinearMap.toSpanSingleton_apply,
        LinearMap.toSpanSingleton_apply, coe_symmetricAlgebraHomogeneous_apply,
        Submodule.coe_smul, Submodule.coe_smul, map_smul,
        (ρ.mem_symmetricAlgebraSemiInvariants χ p.1).mp p.2.1 g, smul_smul, mul_comm]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := IntertwiningMap.ext <| LinearMap.ext_ring <| one_smul K (f 1)
  right_inv p := Subtype.ext <| by
    have h1 : ((1 : K) • (⟨p.1, p.2.2⟩ : homogeneousSubmodule K M n) :
        SymmetricAlgebra K M) = p.1 := one_smul K p.1
    exact h1

/-- Coercing `ρ.intertwiningMapOfLinearCharacterSymmetricAlgebraHomogeneousEquiv χ n f` to
`SymmetricAlgebra K M` evaluates `f` at `1 : K`. -/
@[simp, grind =]
theorem coe_intertwiningMapOfLinearCharacterSymmetricAlgebraHomogeneousEquiv_apply
    (χ : G →* Kˣ) (n : ℕ)
    (f : IntertwiningMap (ofLinearCharacter χ) (ρ.symmetricAlgebraHomogeneous n)) :
    (ρ.intertwiningMapOfLinearCharacterSymmetricAlgebraHomogeneousEquiv χ n f :
        SymmetricAlgebra K M) = (f 1 : SymmetricAlgebra K M) := (rfl)

/-- Inverse of `ρ.intertwiningMapOfLinearCharacterSymmetricAlgebraHomogeneousEquiv χ n` sends `p`
to the scalar-multiplication intertwining map `c ↦ c • p`. -/
@[simp, grind =]
theorem coe_intertwiningMapOfLinearCharacterSymmetricAlgebraHomogeneousEquiv_symm_apply
    (χ : G →* Kˣ) (n : ℕ)
    (p : ↥(ρ.symmetricAlgebraSemiInvariants χ ⊓ homogeneousSubmodule K M n)) (c : K) :
    (((ρ.intertwiningMapOfLinearCharacterSymmetricAlgebraHomogeneousEquiv χ n).symm p) c :
        SymmetricAlgebra K M) = c • (p : SymmetricAlgebra K M) := (rfl)

end LinearCharacterIntertwining

section TwistedMolien

variable {K G M : Type*} [Field K] [Group G] [Fintype G] [Invertible (Fintype.card G : K)]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (ρ : Representation K G M)

/-- **Isotypic intertwining Molien formula, degreewise:** for any finite-dimensional representation
`σ : Representation K G W` and degree `n : ℕ`, the dimension of the intertwining space
`IntertwiningMap σ (ρ.symmetricAlgebraHomogeneous n)`, cast into `K`, equals
`⅟(#G : K) * ∑ g : G, σ.character g⁻¹ * tr_K(Sym^n(ρ g))`. -/
theorem finrank_intertwiningMap_symmetricAlgebraHomogeneous {W : Type*} [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (σ : Representation K G W) (n : ℕ) :
    (Module.finrank K (IntertwiningMap σ (ρ.symmetricAlgebraHomogeneous n)) : K) =
      ⅟(Fintype.card G : K) *
        ∑ g : G, σ.character g⁻¹ *
          LinearMap.trace K _ (homogeneousSubmoduleMapₛₗ (ρ g) n) := by
  have : Invertible (Nat.card G : K) := by rwa [Nat.card_eq_fintype_card]
  have h := σ.card_inv_mul_sum_char_mul_char_eq_finrank (ρ.symmetricAlgebraHomogeneous n)
  rw [← h, Nat.card_eq_fintype_card, invOf_eq_inv]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have htr : (ρ.symmetricAlgebraHomogeneous n).character g =
      LinearMap.trace K _ (homogeneousSubmoduleMapₛₗ (ρ g) n) :=
    congrArg (LinearMap.trace K _) (ρ.symmetricAlgebraHomogeneous_apply n g)
  rw [mul_comm, htr]

/-- **Isotypic intertwining Molien formula, trace series form:** generating series in
`PowerSeries K` for `dim_K Hom_G(σ, Sym^n(ρ))` in terms of graded traces on `Sym^n M`. -/
theorem mk_finrank_intertwiningMap_symmetricAlgebraHomogeneous {W : Type*} [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (σ : Representation K G W) :
    PowerSeries.mk (fun n ↦
        (Module.finrank K (IntertwiningMap σ (ρ.symmetricAlgebraHomogeneous n)) : K)) =
      ⅟(Fintype.card G : K) •
        ∑ g : G, σ.character g⁻¹ • PowerSeries.mk fun n ↦
          LinearMap.trace K _ (homogeneousSubmoduleMapₛₗ (ρ g) n) := by
  ext n
  rw [PowerSeries.coeff_mk, ρ.finrank_intertwiningMap_symmetricAlgebraHomogeneous σ n,
    PowerSeries.coeff_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul]

/-- **Isotypic intertwining Molien formula, determinant form:** in `PowerSeries K`, the generating
series for `dim_K Hom_G(σ, Sym^n(ρ))` (cast into `K`) equals
`⅟(#G : K) • ∑ g : G, σ.character g⁻¹ • det(1 - t ρ(g))⁻¹`, where `det(1 - t ρ(g))` is the
reverse of the characteristic polynomial `(ρ g).charpoly`. -/
theorem mk_finrank_intertwiningMap_symmetricAlgebraHomogeneous_eq_sum_inv_reverse_charpoly
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (σ : Representation K G W) :
    PowerSeries.mk (fun n ↦
        (Module.finrank K (IntertwiningMap σ (ρ.symmetricAlgebraHomogeneous n)) : K)) =
      ⅟(Fintype.card G : K) •
        ∑ g : G, σ.character g⁻¹ • ((ρ g).charpoly.reverse : PowerSeries K)⁻¹ := by
  rw [ρ.mk_finrank_intertwiningMap_symmetricAlgebraHomogeneous σ]
  refine congrArg _ (Finset.sum_congr rfl fun g _ ↦ congrArg (σ.character g⁻¹ • ·) ?_)
  rw [PowerSeries.eq_inv_iff_mul_eq_one]
  · refine Module.End.mk_trace_homogeneousSubmoduleMapₛₗ_mul_reverse_charpoly_of_pow_eq_one
      (Invertible.ne_zero (Fintype.card G : K)) ?_
    rw [← map_pow, pow_card_eq_one, map_one]
  · simp [Polynomial.coeff_zero_reverse, (LinearMap.charpoly_monic (ρ g)).leadingCoeff]

/-- **Stanley's character-twisted Molien formula, degreewise:** for any multiplicative character
`χ : G →* Kˣ` and degree `n : ℕ`, the dimension of `Sym_K(M)^χ ∩ Sym_K^n(M)` cast into `K`
equals `⅟(#G : K) * ∑ g : G, ((χ g)⁻¹ : K) * tr_K(Sym^n(ρ g))`. -/
theorem finrank_symmetricAlgebraSemiInvariants_inf_homogeneousSubmodule
    (χ : G →* Kˣ) (n : ℕ) :
    (Module.finrank K
        ↥(ρ.symmetricAlgebraSemiInvariants χ ⊓ homogeneousSubmodule K M n) : K) =
      ⅟(Fintype.card G : K) *
        ∑ g : G, ((χ g)⁻¹ : K) *
          LinearMap.trace K _ (homogeneousSubmoduleMapₛₗ (ρ g) n) := by
  have heq := (ρ.intertwiningMapOfLinearCharacterSymmetricAlgebraHomogeneousEquiv χ n).finrank_eq
  rw [← heq, ρ.finrank_intertwiningMap_symmetricAlgebraHomogeneous (ofLinearCharacter χ) n]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [char_ofLinearCharacter, map_inv, Units.val_inv_eq_inv_val]

/-- **Stanley's character-twisted Molien formula, trace series form:** generating series in
`PowerSeries K` for `dim_K (Sym_K(M)^χ ∩ Sym_K^n(M))` in terms of graded traces on `Sym^n M`. -/
theorem mk_finrank_symmetricAlgebraSemiInvariants_inf_homogeneousSubmodule (χ : G →* Kˣ) :
    PowerSeries.mk (fun n ↦ (Module.finrank K
        ↥(ρ.symmetricAlgebraSemiInvariants χ ⊓ homogeneousSubmodule K M n) : K)) =
      ⅟(Fintype.card G : K) •
        ∑ g : G, ((χ g)⁻¹ : K) • PowerSeries.mk fun n ↦
          LinearMap.trace K _ (homogeneousSubmoduleMapₛₗ (ρ g) n) := by
  ext n
  rw [PowerSeries.coeff_mk, ρ.finrank_symmetricAlgebraSemiInvariants_inf_homogeneousSubmodule χ n,
    PowerSeries.coeff_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul]

/-- **Stanley's character-twisted Molien formula, determinant form:** in `PowerSeries K`, the
Hilbert series of `χ`-semi-invariants (with dimensions cast into `K`) equals
`⅟(#G : K) • ∑ g : G, ((χ g)⁻¹ : K) • det(1 - t ρ(g))⁻¹`, where `det(1 - t ρ(g))` is
the reverse of `(ρ g).charpoly`. -/
theorem mk_finrank_symmetricAlgebraSemiInvariants_eq_sum_inv_reverse_charpoly (χ : G →* Kˣ) :
    PowerSeries.mk (fun n ↦ (Module.finrank K
        ↥(ρ.symmetricAlgebraSemiInvariants χ ⊓ homogeneousSubmodule K M n) : K)) =
      ⅟(Fintype.card G : K) •
        ∑ g : G, ((χ g)⁻¹ : K) •
          ((ρ g).charpoly.reverse : PowerSeries K)⁻¹ := by
  have heq : (fun n ↦ (Module.finrank K
        ↥(ρ.symmetricAlgebraSemiInvariants χ ⊓ homogeneousSubmodule K M n) : K)) =
      fun n ↦ (Module.finrank K
        (IntertwiningMap (ofLinearCharacter χ) (ρ.symmetricAlgebraHomogeneous n)) : K) := by
    ext n
    exact congrArg Nat.cast
      (ρ.intertwiningMapOfLinearCharacterSymmetricAlgebraHomogeneousEquiv χ n).symm.finrank_eq
  rw [heq,
    ρ.mk_finrank_intertwiningMap_symmetricAlgebraHomogeneous_eq_sum_inv_reverse_charpoly
      (ofLinearCharacter χ)]
  refine congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
  rw [char_ofLinearCharacter, map_inv, Units.val_inv_eq_inv_val]

end TwistedMolien

/-! ### 5. Coordinate-Swap Separation Witness on `ℚ × ℚ` over `Multiplicative (ZMod 2)` -/

section ZModTwoWitness

/-- **Negative semi-invariant witness:** the nonzero constant `1` in
`SymmetricAlgebra ℚ (ℚ × ℚ)` does not belong to
`(zmodTwoSwapRep ℚ).symmetricAlgebraSemiInvariants (TauCeti.cyclicTwoSign ℚˣ)`. -/
theorem one_not_mem_zmodTwoSwapRep_semiInvariants :
    (1 : SymmetricAlgebra ℚ (ℚ × ℚ)) ∉
      (zmodTwoSwapRep ℚ).symmetricAlgebraSemiInvariants (TauCeti.cyclicTwoSign ℚˣ) := by
  rw [← map_one (algebraMap ℚ (SymmetricAlgebra ℚ (ℚ × ℚ))),
    algebraMap_mem_symmetricAlgebraSemiInvariants_iff]
  intro h
  have h1 := h (Multiplicative.ofAdd (1 : ZMod 2))
  simp only [TauCeti.cyclicTwoSign_ofAdd_one, Units.val_neg, Units.val_one] at h1
  norm_num at h1

/-- **Positive semi-invariant witness:** the nonzero degree-`1` anti-diagonal generator
`ι ℚ (ℚ × ℚ) (1, -1)` belongs to
`(zmodTwoSwapRep ℚ).symmetricAlgebraSemiInvariants (TauCeti.cyclicTwoSign ℚˣ)`. -/
theorem ι_antiDiag_mem_zmodTwoSwapRep_semiInvariants :
    SymmetricAlgebra.ι ℚ (ℚ × ℚ) (1, -1) ∈
      (zmodTwoSwapRep ℚ).symmetricAlgebraSemiInvariants (TauCeti.cyclicTwoSign ℚˣ) := by
  rw [ι_mem_symmetricAlgebraSemiInvariants_iff]
  intro g
  rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
  · simp
  · ext <;> simp

/-- In degree `0`, the sign-twisted semi-invariant space of `zmodTwoSwapRep ℚ` on `ℚ × ℚ`
has dimension `0`. -/
theorem finrank_zmodTwoSwapRep_semiInvariants_deg_zero :
    Module.finrank ℚ
      ↥((zmodTwoSwapRep ℚ).symmetricAlgebraSemiInvariants (TauCeti.cyclicTwoSign ℚˣ) ⊓
        homogeneousSubmodule ℚ (ℚ × ℚ) 0) = 0 := by
  have hzero : ∀ r ∈ (zmodTwoSwapRep ℚ).symmetricAlgebraSemiInvariants (TauCeti.cyclicTwoSign ℚˣ) ⊓
      homogeneousSubmodule ℚ (ℚ × ℚ) 0, r = 0 := by
    rintro r ⟨hrχ, hr0⟩
    have hc : algebraMap ℚ (SymmetricAlgebra ℚ (ℚ × ℚ))
        (homogeneousSubmoduleZeroEquiv ℚ (ℚ × ℚ) ⟨r, hr0⟩) = r :=
      algebraMap_homogeneousSubmoduleZeroEquiv_apply ℚ (ℚ × ℚ) ⟨r, hr0⟩
    set c := homogeneousSubmoduleZeroEquiv ℚ (ℚ × ℚ) ⟨r, hr0⟩
    have hcχ : algebraMap ℚ (SymmetricAlgebra ℚ (ℚ × ℚ)) c ∈
        (zmodTwoSwapRep ℚ).symmetricAlgebraSemiInvariants (TauCeti.cyclicTwoSign ℚˣ) := by
      rwa [hc]
    rw [algebraMap_mem_symmetricAlgebraSemiInvariants_iff] at hcχ
    have h1 := hcχ (Multiplicative.ofAdd (1 : ZMod 2))
    simp only [TauCeti.cyclicTwoSign_ofAdd_one, Units.val_neg, Units.val_one] at h1
    have hc0 : c = 0 := by linarith
    rw [← hc, hc0, map_zero]
  have : Subsingleton
      ↥((zmodTwoSwapRep ℚ).symmetricAlgebraSemiInvariants (TauCeti.cyclicTwoSign ℚˣ) ⊓
        homogeneousSubmodule ℚ (ℚ × ℚ) 0) :=
    ⟨fun x y ↦ Subtype.ext ((hzero x.1 x.2).trans (hzero y.1 y.2).symm)⟩
  exact Module.finrank_eq_zero_of_subsingleton ℚ _

/-- In degree `1`, the sign-twisted semi-invariant space of `zmodTwoSwapRep ℚ` on `ℚ × ℚ` is
spanned by `ι ℚ (ℚ × ℚ) (1, -1)` and has dimension `1`. -/
theorem finrank_zmodTwoSwapRep_semiInvariants_deg_one :
    Module.finrank ℚ
      ↥((zmodTwoSwapRep ℚ).symmetricAlgebraSemiInvariants (TauCeti.cyclicTwoSign ℚˣ) ⊓
        homogeneousSubmodule ℚ (ℚ × ℚ) 1) = 1 := by
  let v₀ : ↥((zmodTwoSwapRep ℚ).symmetricAlgebraSemiInvariants (TauCeti.cyclicTwoSign ℚˣ) ⊓
      homogeneousSubmodule ℚ (ℚ × ℚ) 1) :=
    ⟨SymmetricAlgebra.ι ℚ (ℚ × ℚ) (1, -1),
      ⟨ι_antiDiag_mem_zmodTwoSwapRep_semiInvariants,
        ι_mem_homogeneousSubmodule ℚ (ℚ × ℚ) (1, -1)⟩⟩
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    have hι : SymmetricAlgebra.ι ℚ (ℚ × ℚ) (1, -1) = 0 := congrArg Subtype.val h0
    rw [← map_zero (SymmetricAlgebra.ι ℚ (ℚ × ℚ))] at hι
    have hp : ((1 : ℚ), (-1 : ℚ)) = (0, 0) := SymmetricAlgebra.ι_injective ℚ (ℚ × ℚ) hι
    have h10 : (1 : ℚ) = 0 := congrArg Prod.fst hp
    norm_num at h10
  refine finrank_eq_one v₀ hv₀ fun w ↦ ?_
  have hw1 : SymmetricAlgebra.ι ℚ (ℚ × ℚ)
      (homogeneousSubmoduleOneEquiv ℚ (ℚ × ℚ) ⟨w.1, w.2.2⟩) = w.1 :=
    ι_homogeneousSubmoduleOneEquiv_apply ℚ (ℚ × ℚ) ⟨w.1, w.2.2⟩
  set u := homogeneousSubmoduleOneEquiv ℚ (ℚ × ℚ) ⟨w.1, w.2.2⟩
  have hu : SymmetricAlgebra.ι ℚ (ℚ × ℚ) u ∈
      (zmodTwoSwapRep ℚ).symmetricAlgebraSemiInvariants (TauCeti.cyclicTwoSign ℚˣ) := by
    rw [hw1]
    exact w.2.1
  rw [ι_mem_symmetricAlgebraSemiInvariants_iff] at hu
  have hswap := hu (Multiplicative.ofAdd (1 : ZMod 2))
  rw [zmodTwoSwapRep_ofAdd_one_apply, TauCeti.cyclicTwoSign_ofAdd_one, Units.val_neg,
    Units.val_one, neg_one_smul] at hswap
  have hy : u.2 = -u.1 := congrArg Prod.fst hswap
  refine ⟨u.1, Subtype.ext ?_⟩
  change u.1 • SymmetricAlgebra.ι ℚ (ℚ × ℚ) (1, -1) = w.1
  rw [← hw1, ← map_smul]
  congr 1
  ext <;> simp [hy]

end ZModTwoWitness

end Representation

end

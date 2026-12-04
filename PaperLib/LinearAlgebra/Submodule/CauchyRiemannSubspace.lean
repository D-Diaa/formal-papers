module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.Complex.Module
public import TauCeti.LinearAlgebra.TotallyReal.Basic
public import TauCeti.LinearAlgebra.TotallyReal.Complex

import TauCeti.LinearAlgebra.Complex.Finrank

/-!
# Complex Cores, Complex Hulls, and Cauchy--Riemann Linear Subspaces

For a submodule `M` of a module `E` equipped with `J : E →ₗ[R] E`, its interaction with `J` is
governed by its **`J`-complex core** `PaperLib.Submodule.complexCore J M = M ⊓ M.map J`, its
**`J`-complex hull** `PaperLib.Submodule.complexHull J M = M ⊔ M.map J`, and **`J`-genericity**
`PaperLib.Submodule.IsGenericSubspace J M` (`Codisjoint M (M.map J)`):

1. **Lattice calculus and orthogonal duality**: semiring/ring lattice laws, bridges to
   `TauCeti.IsTotallyReal` and `TauCeti.IsMaximalTotallyReal`, interior/closure universal
   properties and four-way `J`-invariance (`List.TFAE`) under `J ∘ₗ J = -LinearMap.id`, and
   core--hull duality under `J`-invariant bilinear forms (`B.orthogonal`).
2. **Complex upgrading and CR dimension formulas**: `PaperLib.Submodule.ofMapISmulLe` upgrades
   `I`-stable real subspaces to `ℂ`-subspaces, giving `PaperLib.Submodule.complexCoreSubspace`,
   `PaperLib.Submodule.complexHullSubspace`, `PaperLib.Submodule.IsComplexGeneric`,
   `PaperLib.Submodule.crFinrank`, and the exact Grassmannian CR dimension identities and sharp
   bounds on `[FiniteDimensional ℂ V]`.
3. **Real hyperplanes and witnesses**: `PaperLib.LinearMap.complexifyRealDual`
   (`v ↦ φ v - I * φ (I • v)`) identifies `ker (complexifyRealDual φ) = complexCoreSubspace
   (ker φ)`, proves genericity of every real hyperplane `ker φ` (`φ ≠ 0`), computes
   `dim_ℝ = 2n - 1` and `dim_CR = n - 1`, and exhibits separating witnesses on `ℂ × ℂ` and `ℤ × ℤ`.

## Main declarations

* `PaperLib.Submodule.complexCore`, `PaperLib.Submodule.complexHull`,
  `PaperLib.Submodule.IsGenericSubspace`: `J`-complex core, `J`-complex hull, and `J`-generic
  submodule predicate over arbitrary scalar semirings.
* `PaperLib.Submodule.isTotallyReal_iff_complexCore_eq_bot`,
  `PaperLib.Submodule.isMaximalTotallyReal_iff_isTotallyReal_and_isGenericSubspace`,
  `PaperLib.Submodule.isMaximalTotallyReal_iff_complexCore_eq_bot_and_complexHull_eq_top`: bridges
  to `TauCeti.IsTotallyReal` and `TauCeti.IsMaximalTotallyReal`.
* `PaperLib.Submodule.le_complexCore_iff`, `PaperLib.Submodule.complexHull_le_iff`,
  `PaperLib.Submodule.tfae_map_le_of_sq_eq_neg`: interior/closure universality and four-way
  `J`-invariance characterization under `J ∘ₗ J = -LinearMap.id`.
* `PaperLib.LinearMap.BilinForm.orthogonal_complexHull`,
  `PaperLib.LinearMap.BilinForm.orthogonal_complexCore`,
  `PaperLib.LinearMap.BilinForm.isTotallyReal_iff_isGenericSubspace_orthogonal`,
  `PaperLib.LinearMap.BilinForm.isGenericSubspace_iff_isTotallyReal_orthogonal`,
  `PaperLib.LinearMap.BilinForm.isMaximalTotallyReal_orthogonal_iff`: orthogonal core--hull
  duality.
* `PaperLib.Submodule.ofMapISmulLe`, `PaperLib.Submodule.complexCoreSubspace`,
  `PaperLib.Submodule.complexHullSubspace`, `PaperLib.Submodule.IsComplexGeneric`,
  `PaperLib.Submodule.crFinrank`: `ℂ`-subspace upgrading and CR invariants.
* `PaperLib.Submodule.finrank_real_eq_crFinrank_add_finrank_complexHullSubspace`,
  `PaperLib.Submodule.crFinrank_add_finrank_complex_eq`,
  `PaperLib.Submodule.finrank_quotient_complexCore_add_crFinrank`,
  `PaperLib.Submodule.finrank_real_eq_finrank_complex_add_crFinrank_iff_isComplexGeneric`,
  `PaperLib.Submodule.two_mul_crFinrank_eq_finrank_real_iff`: exact CR rank formulas and sharp
  bounds.
* `PaperLib.LinearMap.complexifyRealDual`, `PaperLib.LinearMap.ker_complexifyRealDual`,
  `PaperLib.LinearMap.isComplexGeneric_ker`, `PaperLib.LinearMap.crFinrank_ker_add_one`:
  complexified real duals and Levi tangent hyperplanes.
* `PaperLib.Submodule.fstReZeroSubspace`,
  `PaperLib.Submodule.exists_isComplexGeneric_and_crFinrank_eq_one_and_not_isTotallyReal`:
  nontrivial separation witness on `ℂ × ℂ`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005,
  doi:10.1007/b137952.
* Raymond O. Wells, *Differential Analysis on Complex Manifolds*, Springer, 2008 (orig. 1980),
  doi:10.1007/978-0-387-73892-5.
* Nicolas Bourbaki, *Algebra. I. Chapters 1–3*, Springer, 1998 (orig. 1989),
  ISBN 3-540-64243-9.
-/

public section

namespace PaperLib

/-! ### Part 1: Module-Theoretic Complex Core, Complex Hull, and Generic Submodules -/

section Semiring

variable {R E F : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid F] [Module R F]

namespace Submodule

/-- The `J`-complex core `M ⊓ M.map J` (holomorphic tangent submodule) of `M` for `J`. -/
@[expose] def complexCore (J : E →ₗ[R] E) (M : _root_.Submodule R E) : _root_.Submodule R E :=
  M ⊓ M.map J

/-- Explicit lattice formula for `PaperLib.Submodule.complexCore`. -/
theorem complexCore_def (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    complexCore J M = M ⊓ M.map J := by rfl

/-- Membership characterization for `PaperLib.Submodule.complexCore`. -/
@[grind =] theorem mem_complexCore_iff {J : E →ₗ[R] E} {M : _root_.Submodule R E} {v : E} :
    v ∈ complexCore J M ↔ v ∈ M ∧ v ∈ M.map J := Iff.rfl

/-- The `J`-complex core is monotone in the submodule. -/
theorem complexCore_mono {J : E →ₗ[R] E} {M N : _root_.Submodule R E} (h : M ≤ N) :
    complexCore J M ≤ complexCore J N := inf_le_inf h (_root_.Submodule.map_mono h)

/-- The `J`-complex core of `M` is contained in `M`. -/
theorem complexCore_le (J : E →ₗ[R] E) (M : _root_.Submodule R E) : complexCore J M ≤ M :=
  inf_le_left

/-- The `J`-complex core of `M` is contained in `M.map J`. -/
theorem complexCore_le_map (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    complexCore J M ≤ M.map J := inf_le_right

/-- The `J`-complex core of the zero submodule `⊥` is `⊥`. -/
@[simp] theorem complexCore_bot (J : E →ₗ[R] E) :
    complexCore J (⊥ : _root_.Submodule R E) = ⊥ := by
  simp [complexCore_def]

/-- The `J`-complex hull `M ⊔ M.map J` of an `R`-submodule `M` for `J : E →ₗ[R] E`. -/
@[expose] def complexHull (J : E →ₗ[R] E) (M : _root_.Submodule R E) : _root_.Submodule R E :=
  M ⊔ M.map J

/-- Explicit lattice formula for `PaperLib.Submodule.complexHull`. -/
theorem complexHull_def (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    complexHull J M = M ⊔ M.map J := by rfl

/-- Membership characterization for `PaperLib.Submodule.complexHull`. -/
theorem mem_complexHull_iff {J : E →ₗ[R] E} {M : _root_.Submodule R E} {v : E} :
    v ∈ complexHull J M ↔ ∃ m ∈ M, ∃ n ∈ M, m + J n = v := by
  rw [complexHull_def, _root_.Submodule.mem_sup]
  constructor
  · rintro ⟨m, hm, _, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨m, hm, n, hn, rfl⟩
  · rintro ⟨m, hm, n, hn, rfl⟩; exact ⟨m, hm, J n, ⟨n, hn, rfl⟩, rfl⟩

/-- The `J`-complex hull is monotone in the submodule. -/
theorem complexHull_mono {J : E →ₗ[R] E} {M N : _root_.Submodule R E} (h : M ≤ N) :
    complexHull J M ≤ complexHull J N := sup_le_sup h (_root_.Submodule.map_mono h)

/-- Every submodule `M` is contained in its `J`-complex hull. -/
theorem le_complexHull (J : E →ₗ[R] E) (M : _root_.Submodule R E) : M ≤ complexHull J M :=
  le_sup_left

/-- The `J`-image `M.map J` is contained in the `J`-complex hull of `M`. -/
theorem map_le_complexHull (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    M.map J ≤ complexHull J M := le_sup_right

/-- The `J`-complex hull of the zero submodule `⊥` is `⊥`. -/
@[simp] theorem complexHull_bot (J : E →ₗ[R] E) :
    complexHull J (⊥ : _root_.Submodule R E) = ⊥ := by
  simp [complexHull_def]

/-- The `J`-complex hull of the full module `⊤` is `⊤`. -/
@[simp] theorem complexHull_top (J : E →ₗ[R] E) :
    complexHull J (⊤ : _root_.Submodule R E) = ⊤ :=
  eq_top_iff.mpr (le_complexHull J ⊤)

/-- A submodule `M` is `J`-generic if `M` and `M.map J` are codisjoint (`M ⊔ M.map J = ⊤`). -/
@[expose] def IsGenericSubspace (J : E →ₗ[R] E) (M : _root_.Submodule R E) : Prop :=
  Codisjoint M (M.map J)

/-- Explicit definition of `PaperLib.Submodule.IsGenericSubspace`. -/
theorem isGenericSubspace_def (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    IsGenericSubspace J M = Codisjoint M (M.map J) := by rfl

/-- Unfolding equivalence for `PaperLib.Submodule.IsGenericSubspace`. -/
@[simp, grind =] theorem isGenericSubspace_iff (J : E →ₗ[R] E) (M : _root_.Submodule R E) :
    IsGenericSubspace J M ↔ Codisjoint M (M.map J) := Iff.rfl

/-- A submodule `M` is `J`-generic if and only if its `J`-complex hull is `⊤`. -/
theorem isGenericSubspace_iff_complexHull_eq_top {J : E →ₗ[R] E} {M : _root_.Submodule R E} :
    IsGenericSubspace J M ↔ complexHull J M = ⊤ := by
  rw [isGenericSubspace_iff, complexHull_def, codisjoint_iff]

namespace IsGenericSubspace

variable {J : E →ₗ[R] E} {M N : _root_.Submodule R E}

/-- A `J`-generic submodule is codisjoint from its `J`-image. -/
theorem codisjoint (hM : IsGenericSubspace J M) : Codisjoint M (M.map J) := hM

/-- The `J`-complex hull of a `J`-generic submodule is `⊤`. -/
theorem complexHull_eq_top (hM : IsGenericSubspace J M) : complexHull J M = ⊤ :=
  isGenericSubspace_iff_complexHull_eq_top.mp hM

/-- The supremum `M ⊔ M.map J` of a `J`-generic submodule is `⊤`. -/
theorem sup_eq_top (hM : IsGenericSubspace J M) : M ⊔ M.map J = ⊤ := hM.codisjoint.eq_top

/-- The ambient submodule `⊤` is `J`-generic for any `J`. -/
theorem top (J : E →ₗ[R] E) : IsGenericSubspace J (⊤ : _root_.Submodule R E) := codisjoint_top_left

/-- Any submodule containing a `J`-generic submodule is `J`-generic. -/
theorem mono (hM : IsGenericSubspace J M) (hMN : M ≤ N) : IsGenericSubspace J N :=
  hM.codisjoint.mono hMN (_root_.Submodule.map_mono hMN)

/-- Products of generic submodules are generic for `LinearMap.prodMap`. -/
theorem prod {K : F →ₗ[R] F} {L : _root_.Submodule R F}
    (hM : IsGenericSubspace J M) (hL : IsGenericSubspace K L) :
    IsGenericSubspace (_root_.LinearMap.prodMap J K) (M.prod L) := by
  rw [isGenericSubspace_iff, _root_.LinearMap.prodMap_map_prod, codisjoint_iff,
    _root_.Submodule.prod_sup_prod, hM.sup_eq_top, hL.sup_eq_top, _root_.Submodule.prod_top]

/-- Surjective linear maps intertwining `J` and `K` preserve generic submodules. -/
theorem map {K : F →ₗ[R] F} (hM : IsGenericSubspace J M) {f : E →ₗ[R] F}
    (hf : Function.Surjective f) (hfJ : f ∘ₗ J = K ∘ₗ f) :
    IsGenericSubspace K (M.map f) := by
  rw [isGenericSubspace_iff, ← _root_.Submodule.map_comp, ← hfJ, _root_.Submodule.map_comp]
  exact _root_.Submodule.codisjoint_map hf hM.codisjoint

end IsGenericSubspace

/-- A submodule is `J`-totally real if and only if its `J`-complex core is `⊥`. -/
theorem isTotallyReal_iff_complexCore_eq_bot {J : E →ₗ[R] E} {M : _root_.Submodule R E} :
    _root_.TauCeti.IsTotallyReal J M ↔ complexCore J M = ⊥ := by
  rw [_root_.TauCeti.isTotallyReal_iff, complexCore_def, disjoint_iff]

/-- Every maximal totally real submodule is `J`-generic. -/
theorem IsMaximalTotallyReal.isGenericSubspace {J : E →ₗ[R] E} {M : _root_.Submodule R E}
    (hM : _root_.TauCeti.IsMaximalTotallyReal J M) : IsGenericSubspace J M := hM.codisjoint

/-- `M` is `J`-maximal totally real iff it is both `J`-totally real and `J`-generic. -/
theorem isMaximalTotallyReal_iff_isTotallyReal_and_isGenericSubspace
    {J : E →ₗ[R] E} {M : _root_.Submodule R E} :
    _root_.TauCeti.IsMaximalTotallyReal J M ↔
      _root_.TauCeti.IsTotallyReal J M ∧ IsGenericSubspace J M := by
  rw [_root_.TauCeti.isMaximalTotallyReal_iff, _root_.TauCeti.isTotallyReal_iff,
    isGenericSubspace_iff, isCompl_iff]

/-- `M` is `J`-maximal totally real iff `complexCore J M = ⊥` and `complexHull J M = ⊤`. -/
theorem isMaximalTotallyReal_iff_complexCore_eq_bot_and_complexHull_eq_top
    {J : E →ₗ[R] E} {M : _root_.Submodule R E} :
    _root_.TauCeti.IsMaximalTotallyReal J M ↔
      complexCore J M = ⊥ ∧ complexHull J M = ⊤ := by
  rw [isMaximalTotallyReal_iff_isTotallyReal_and_isGenericSubspace,
    isTotallyReal_iff_complexCore_eq_bot, isGenericSubspace_iff_complexHull_eq_top]

end Submodule

namespace LinearEquiv

/-- A linear equivalence intertwining `J` and `K` preserves and reflects generic submodules. -/
theorem isGenericSubspace_map_iff {J : E →ₗ[R] E} {K : F →ₗ[R] F}
    {M : _root_.Submodule R E} (e : E ≃ₗ[R] F) (he : K ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ J) :
    Submodule.IsGenericSubspace K (M.map e.toLinearMap) ↔ Submodule.IsGenericSubspace J M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.surjective he.symm⟩
  have he' : e.symm.toLinearMap ∘ₗ K = J ∘ₗ e.symm.toLinearMap := by
    ext x; apply e.injective; simpa using _root_.LinearMap.congr_fun he (e.symm x)
  simpa only [← _root_.Submodule.map_comp, _root_.LinearEquiv.symm_comp,
    _root_.Submodule.map_id] using h.map e.symm.surjective he'

end LinearEquiv

end Semiring

section Ring

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
variable {J : E →ₗ[R] E} {M N : _root_.Submodule R E}

namespace Submodule

/-- Under `J ∘ₗ J = -LinearMap.id`, applying `J` twice to a submodule returns `M`. -/
theorem map_map_eq_self_of_sq_eq_neg (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (M : _root_.Submodule R E) : (M.map J).map J = M := by
  rw [← _root_.Submodule.map_comp, hJ, _root_.Submodule.map_neg, _root_.Submodule.map_id]

/-- Under `J ∘ₗ J = -LinearMap.id`, a vector `v` lies in `complexCore J M` if and only if both `v`
and `J v` lie in `M`. -/
theorem mem_complexCore_iff_of_sq_eq_neg (hJ : J ∘ₗ J = -_root_.LinearMap.id) {v : E} :
    v ∈ complexCore J M ↔ v ∈ M ∧ J v ∈ M := by
  rw [mem_complexCore_iff]
  refine ⟨fun ⟨hv, m, hm, hJm⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hJv⟩ ↦ ⟨hv, -J v, neg_mem hJv, ?_⟩⟩
  · rw [← hJm, show J (J m) = -m from _root_.LinearMap.congr_fun hJ m]; exact neg_mem hm
  · rw [map_neg, show J (J v) = -v from _root_.LinearMap.congr_fun hJ v, neg_neg]

/-- Under `J ∘ₗ J = -LinearMap.id`, the `J`-complex core of `M` is `J`-invariant. -/
theorem map_complexCore_of_sq_eq_neg (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (M : _root_.Submodule R E) : (complexCore J M).map J = complexCore J M := by
  rw [complexCore_def,
    _root_.Submodule.map_inf J
      (Function.LeftInverse.injective (g := -J) fun x ↦ by
        simp [← _root_.LinearMap.comp_apply, hJ]),
    map_map_eq_self_of_sq_eq_neg hJ, inf_comm]

/-- Under `J ∘ₗ J = -LinearMap.id`, the `J`-complex hull of `M` is `J`-invariant. -/
theorem map_complexHull_of_sq_eq_neg (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (M : _root_.Submodule R E) : (complexHull J M).map J = complexHull J M := by
  rw [complexHull_def, _root_.Submodule.map_sup, map_map_eq_self_of_sq_eq_neg hJ, sup_comm]

/-- Under `J ∘ₗ J = -LinearMap.id`, `complexCore J (M.map J) = complexCore J M`. -/
theorem complexCore_map_of_sq_eq_neg (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (M : _root_.Submodule R E) : complexCore J (M.map J) = complexCore J M := by
  rw [complexCore_def, complexCore_def, map_map_eq_self_of_sq_eq_neg hJ, inf_comm]

/-- Under `J ∘ₗ J = -LinearMap.id`, `complexHull J (M.map J) = complexHull J M`. -/
theorem complexHull_map_of_sq_eq_neg (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (M : _root_.Submodule R E) : complexHull J (M.map J) = complexHull J M := by
  rw [complexHull_def, complexHull_def, map_map_eq_self_of_sq_eq_neg hJ, sup_comm]

/-- **Interior universality of the complex core.** Under `J ∘ₗ J = -LinearMap.id`,
`complexCore J M` is the largest `J`-invariant submodule contained in `M`. -/
theorem le_complexCore_iff (hJ : J ∘ₗ J = -_root_.LinearMap.id) (hN : N.map J ≤ N) :
    N ≤ complexCore J M ↔ N ≤ M := by
  refine ⟨fun h ↦ h.trans (complexCore_le J M), fun h x hx ↦ ?_⟩
  rw [mem_complexCore_iff_of_sq_eq_neg hJ]
  exact ⟨h hx, h (hN ⟨x, hx, rfl⟩)⟩

/-- **Closure universality of the complex hull.** For any `J`-invariant submodule `N`
(`N.map J ≤ N`), `complexHull J M ≤ N` if and only if `M ≤ N`. -/
theorem complexHull_le_iff (hN : N.map J ≤ N) :
    complexHull J M ≤ N ↔ M ≤ N :=
  ⟨fun h ↦ (le_complexHull J M).trans h,
    fun h ↦ sup_le h ((_root_.Submodule.map_mono h).trans hN)⟩

/-- Under `J ∘ₗ J = -LinearMap.id`, `PaperLib.Submodule.complexCore` is idempotent. -/
theorem complexCore_complexCore_of_sq_eq_neg (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (M : _root_.Submodule R E) : complexCore J (complexCore J M) = complexCore J M :=
  le_antisymm (complexCore_le J _)
    ((le_complexCore_iff hJ (map_complexCore_of_sq_eq_neg hJ M).le).mpr le_rfl)

/-- Under `J ∘ₗ J = -LinearMap.id`, `PaperLib.Submodule.complexHull` is idempotent. -/
theorem complexHull_complexHull_of_sq_eq_neg (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (M : _root_.Submodule R E) : complexHull J (complexHull J M) = complexHull J M :=
  le_antisymm ((complexHull_le_iff (map_complexHull_of_sq_eq_neg hJ M).le).mpr le_rfl)
    (le_complexHull J _)

/-- Under `J ∘ₗ J = -LinearMap.id`, `M.map J = M` if and only if `M.map J ≤ M`. -/
theorem map_eq_self_iff_map_le_of_sq_eq_neg (hJ : J ∘ₗ J = -_root_.LinearMap.id) :
    M.map J = M ↔ M.map J ≤ M := by
  refine ⟨le_of_eq, fun h ↦ le_antisymm h ?_⟩
  calc
    M = (M.map J).map J := (map_map_eq_self_of_sq_eq_neg hJ M).symm
    _ ≤ M.map J := _root_.Submodule.map_mono h

/-- Under `J ∘ₗ J = -LinearMap.id`, `complexCore J M = M` if and only if `M.map J ≤ M`. -/
theorem complexCore_eq_self_iff_of_sq_eq_neg (hJ : J ∘ₗ J = -_root_.LinearMap.id) :
    complexCore J M = M ↔ M.map J ≤ M := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm (complexCore_le J M)
    ((le_complexCore_iff hJ h).mpr le_rfl)⟩
  rw [← h, map_complexCore_of_sq_eq_neg hJ]

/-- `complexHull J M = M` holds if and only if `M.map J ≤ M`. -/
theorem complexHull_eq_self_iff : complexHull J M = M ↔ M.map J ≤ M :=
  ⟨fun h ↦ (map_le_complexHull J M).trans h.le,
    fun h ↦ le_antisymm ((complexHull_le_iff h).mpr le_rfl) (le_complexHull J M)⟩

/-- **Four-way characterization of `J`-invariance.** Under `J ∘ₗ J = -LinearMap.id`, the conditions
(1) `M.map J ≤ M`, (2) `M.map J = M`, (3) `complexCore J M = M`, and (4) `complexHull J M = M`
are equivalent. -/
theorem tfae_map_le_of_sq_eq_neg (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (M : _root_.Submodule R E) :
    List.TFAE [M.map J ≤ M, M.map J = M, complexCore J M = M, complexHull J M = M] := by
  tfae_have 1 ↔ 2 := (map_eq_self_iff_map_le_of_sq_eq_neg hJ).symm
  tfae_have 1 ↔ 3 := (complexCore_eq_self_iff_of_sq_eq_neg hJ).symm
  tfae_have 1 ↔ 4 := complexHull_eq_self_iff.symm
  tfae_finish

/-- Under `J ∘ₗ J = -LinearMap.id`, `M.map J` is `J`-generic whenever `M` is `J`-generic. -/
theorem IsGenericSubspace.image (hM : IsGenericSubspace J M)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) : IsGenericSubspace J (M.map J) := by
  rw [isGenericSubspace_iff_complexHull_eq_top, complexHull_map_of_sq_eq_neg hJ]
  exact hM.complexHull_eq_top

/-- Under `J ∘ₗ J = -LinearMap.id`, `M.map J` is `J`-generic if and only if `M` is `J`-generic. -/
theorem isGenericSubspace_map_iff (hJ : J ∘ₗ J = -_root_.LinearMap.id) :
    IsGenericSubspace J (M.map J) ↔ IsGenericSubspace J M := by
  rw [isGenericSubspace_iff_complexHull_eq_top, isGenericSubspace_iff_complexHull_eq_top,
    complexHull_map_of_sq_eq_neg hJ]

end Submodule

end Ring

/-! ### Part 2: Orthogonal Core--Hull Duality -/

section OrthogonalCommRing

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
variable {B : _root_.LinearMap.BilinForm R E} {J : E →ₗ[R] E} {M : _root_.Submodule R E}

namespace LinearMap.BilinForm

/-- For any `J`-invariant bilinear form `B` (`∀ v w, B (J v) (J w) = B v w`) and endomorphism `J`
with `J ∘ₗ J = -LinearMap.id`, the orthogonal of `M.map J` equals `(B.orthogonal M).map J`. -/
theorem orthogonal_map_of_sq_eq_neg (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (hBJ : ∀ v w, B (J v) (J w) = B v w) (M : _root_.Submodule R E) :
    B.orthogonal (M.map J) = (B.orthogonal M).map J := by
  ext v
  simp only [_root_.LinearMap.BilinForm.mem_orthogonal_iff, _root_.Submodule.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro hv
    refine ⟨-J v, fun m hm ↦ ?_, ?_⟩
    · have h1 := hv m hm
      rw [← hBJ (J m) v, show J (J m) = -m from _root_.LinearMap.congr_fun hJ m, map_neg,
        _root_.LinearMap.neg_apply, neg_eq_zero] at h1
      simpa [map_neg] using h1
    · rw [map_neg, show J (J v) = -v from _root_.LinearMap.congr_fun hJ v, neg_neg]
  · rintro ⟨w, hw, rfl⟩ m hm
    rw [hBJ m w]
    exact hw m hm

/-- **Orthogonal core--hull duality (hull to core).** Under `J ∘ₗ J = -LinearMap.id` and
`J`-invariance of `B`, the orthogonal of the `J`-complex hull of `M` is the `J`-complex core of
`B.orthogonal M`. -/
theorem orthogonal_complexHull (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (hBJ : ∀ v w, B (J v) (J w) = B v w) (M : _root_.Submodule R E) :
    B.orthogonal (Submodule.complexHull J M) = Submodule.complexCore J (B.orthogonal M) := by
  have horth_sup : B.orthogonal (M ⊔ M.map J) = B.orthogonal M ⊓ B.orthogonal (M.map J) :=
    _root_.Submodule.orthogonalBilin_sup M (M.map J)
  rw [Submodule.complexHull_def, horth_sup, orthogonal_map_of_sq_eq_neg hJ hBJ,
    Submodule.complexCore_def]

end LinearMap.BilinForm

end OrthogonalCommRing

section OrthogonalField

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {B : _root_.LinearMap.BilinForm K E} {J : E →ₗ[K] E} {M : _root_.Submodule K E}

namespace LinearMap.BilinForm

/-- **Orthogonal core--hull duality (core to hull).** Over a finite-dimensional vector space with a
nondegenerate reflexive `J`-invariant bilinear form `B`, the orthogonal of `complexCore J M` is
`complexHull J (B.orthogonal M)`. -/
theorem orthogonal_complexCore (hB_refl : B.IsRefl) (hB_nondeg : B.Nondegenerate)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (hBJ : ∀ v w, B (J v) (J w) = B v w)
    (M : _root_.Submodule K E) :
    B.orthogonal (Submodule.complexCore J M) = Submodule.complexHull J (B.orthogonal M) := by
  have h1 := orthogonal_complexHull hJ hBJ (B.orthogonal M)
  rw [B.orthogonal_orthogonal hB_nondeg hB_refl M] at h1
  have h2 := congrArg B.orthogonal h1
  rwa [B.orthogonal_orthogonal hB_nondeg hB_refl (Submodule.complexHull J (B.orthogonal M)),
    eq_comm] at h2

/-- Over a finite-dimensional vector space with a nondegenerate reflexive `J`-invariant bilinear
form `B`, `M` is `J`-totally real if and only if `B.orthogonal M` is `J`-generic. -/
theorem isTotallyReal_iff_isGenericSubspace_orthogonal (hB_refl : B.IsRefl)
    (hB_nondeg : B.Nondegenerate) (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (hBJ : ∀ v w, B (J v) (J w) = B v w) :
    _root_.TauCeti.IsTotallyReal J M ↔ Submodule.IsGenericSubspace J (B.orthogonal M) := by
  rw [Submodule.isTotallyReal_iff_complexCore_eq_bot,
    Submodule.isGenericSubspace_iff_complexHull_eq_top,
    ← orthogonal_complexCore hB_refl hB_nondeg hJ hBJ M]
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  have h' := congrArg B.orthogonal h
  rwa [B.orthogonal_orthogonal hB_nondeg hB_refl (Submodule.complexCore J M),
    B.orthogonal_top_eq_bot hB_nondeg] at h'

/-- Over a finite-dimensional vector space with a nondegenerate reflexive `J`-invariant bilinear
form `B`, `M` is `J`-generic if and only if `B.orthogonal M` is `J`-totally real. -/
theorem isGenericSubspace_iff_isTotallyReal_orthogonal (hB_refl : B.IsRefl)
    (hB_nondeg : B.Nondegenerate) (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (hBJ : ∀ v w, B (J v) (J w) = B v w) :
    Submodule.IsGenericSubspace J M ↔ _root_.TauCeti.IsTotallyReal J (B.orthogonal M) := by
  have h := isTotallyReal_iff_isGenericSubspace_orthogonal (M := B.orthogonal M) hB_refl hB_nondeg
    hJ hBJ
  rwa [B.orthogonal_orthogonal hB_nondeg hB_refl M, iff_comm] at h

/-- Over a finite-dimensional vector space with a nondegenerate reflexive `J`-invariant bilinear
form `B`, `M` is `J`-maximal totally real if and only if `B.orthogonal M` is `J`-maximal totally
real. -/
theorem isMaximalTotallyReal_orthogonal_iff (hB_refl : B.IsRefl) (hB_nondeg : B.Nondegenerate)
    (hJ : J ∘ₗ J = -_root_.LinearMap.id) (hBJ : ∀ v w, B (J v) (J w) = B v w) :
    _root_.TauCeti.IsMaximalTotallyReal J (B.orthogonal M) ↔
      _root_.TauCeti.IsMaximalTotallyReal J M := by
  rw [Submodule.isMaximalTotallyReal_iff_isTotallyReal_and_isGenericSubspace,
    Submodule.isMaximalTotallyReal_iff_isTotallyReal_and_isGenericSubspace,
    ← isGenericSubspace_iff_isTotallyReal_orthogonal hB_refl hB_nondeg hJ hBJ,
    ← isTotallyReal_iff_isGenericSubspace_orthogonal hB_refl hB_nondeg hJ hBJ, and_comm]

end LinearMap.BilinForm

end OrthogonalField

/-! ### Part 3: Complex-Subspace Upgrading, Cauchy--Riemann Rank, and Real Hyperplanes -/

section ComplexVectorSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]

namespace Submodule

/-- An `ℝ`-subspace `N : Submodule ℝ V` closed under multiplication by `Complex.I` upgrades
canonically to a `ℂ`-subspace of `V`. -/
@[expose] def ofMapISmulLe (N : _root_.Submodule ℝ V) (hN : ∀ v ∈ N, Complex.I • v ∈ N) :
    _root_.Submodule ℂ V where
  carrier := N
  add_mem' := N.add_mem
  zero_mem' := N.zero_mem
  smul_mem' c v hv := by
    rw [← Complex.re_smul_add_im_smul c v]
    exact N.add_mem (N.smul_mem c.re hv) (N.smul_mem c.im (hN v hv))

/-- Underlying set identity for `PaperLib.Submodule.ofMapISmulLe`. -/
theorem ofMapISmulLe_def (N : _root_.Submodule ℝ V) (hN : ∀ v ∈ N, Complex.I • v ∈ N) :
    (ofMapISmulLe N hN : Set V) = (N : Set V) := by rfl

/-- Membership in `PaperLib.Submodule.ofMapISmulLe` agrees with the underlying real subspace. -/
@[simp, grind =] theorem mem_ofMapISmulLe {N : _root_.Submodule ℝ V}
    {hN : ∀ v ∈ N, Complex.I • v ∈ N} {v : V} : v ∈ ofMapISmulLe N hN ↔ v ∈ N := Iff.rfl

/-- Scalar restriction of `PaperLib.Submodule.ofMapISmulLe` recovers the original real subspace. -/
@[simp] theorem restrictScalars_ofMapISmulLe (N : _root_.Submodule ℝ V)
    (hN : ∀ v ∈ N, Complex.I • v ∈ N) :
    (ofMapISmulLe N hN).restrictScalars ℝ = N := SetLike.ext fun _ ↦ Iff.rfl

/-- Upgrading the scalar restriction of a `ℂ`-subspace recovers the `ℂ`-subspace. -/
@[simp] theorem ofMapISmulLe_restrictScalars (P : _root_.Submodule ℂ V)
    (hP : ∀ v ∈ P.restrictScalars ℝ, Complex.I • v ∈ P.restrictScalars ℝ :=
      fun _ hv ↦ P.smul_mem Complex.I hv) :
    ofMapISmulLe (P.restrictScalars ℝ) hP = P := SetLike.ext fun _ ↦ Iff.rfl

/-- The **complex core** (or holomorphic tangent `ℂ`-subspace) `H_ℂ(M) = M ∩ I • M` of an
`ℝ`-subspace `M : Submodule ℝ V`, equipped with its canonical `ℂ`-subspace structure. -/
@[expose] def complexCoreSubspace (M : _root_.Submodule ℝ V) : _root_.Submodule ℂ V :=
  ofMapISmulLe (complexCore ((_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) M)
    fun v hv ↦
      (map_complexCore_of_sq_eq_neg (_root_.TauCeti.lsmul_I_comp_lsmul_I V) M).le ⟨v, hv, rfl⟩

/-- The underlying real subspace of `complexCoreSubspace M` equals `complexCore (I • ·) M`. -/
@[simp] theorem restrictScalars_complexCoreSubspace (M : _root_.Submodule ℝ V) :
    (complexCoreSubspace M).restrictScalars ℝ =
      complexCore ((_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) M :=
  restrictScalars_ofMapISmulLe _ _

/-- Membership characterization for `PaperLib.Submodule.complexCoreSubspace`: `v ∈ M` and
`I • v ∈ M`. -/
@[simp, grind =] theorem mem_complexCoreSubspace {M : _root_.Submodule ℝ V} {v : V} :
    v ∈ complexCoreSubspace M ↔ v ∈ M ∧ Complex.I • v ∈ M := by
  change v ∈ complexCore ((_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) M ↔ _
  simpa using mem_complexCore_iff_of_sq_eq_neg (M := M) (_root_.TauCeti.lsmul_I_comp_lsmul_I V)
    (v := v)

/-- `complexCoreSubspace M` is the largest `ℂ`-subspace of `V` whose underlying `ℝ`-subspace is
contained in `M`. -/
theorem le_complexCoreSubspace_iff {M : _root_.Submodule ℝ V} {P : _root_.Submodule ℂ V} :
    P ≤ complexCoreSubspace M ↔ P.restrictScalars ℝ ≤ M := by
  rw [← _root_.Submodule.restrictScalars_le ℝ, restrictScalars_complexCoreSubspace]
  refine le_complexCore_iff (_root_.TauCeti.lsmul_I_comp_lsmul_I V) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact P.smul_mem Complex.I hx

/-- The **complex hull** `S_ℂ(M) = M + I • M` of an `ℝ`-subspace `M : Submodule ℝ V`, equipped
with its canonical `ℂ`-subspace structure. -/
@[expose] def complexHullSubspace (M : _root_.Submodule ℝ V) : _root_.Submodule ℂ V :=
  ofMapISmulLe (complexHull ((_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) M)
    fun v hv ↦
      (map_complexHull_of_sq_eq_neg (_root_.TauCeti.lsmul_I_comp_lsmul_I V) M).le ⟨v, hv, rfl⟩

/-- The underlying real subspace of `complexHullSubspace M` equals `complexHull (I • ·) M`. -/
theorem restrictScalars_complexHullSubspace (M : _root_.Submodule ℝ V) :
    (complexHullSubspace M).restrictScalars ℝ =
      complexHull ((_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) M :=
  restrictScalars_ofMapISmulLe _ _

/-- Membership characterization for `PaperLib.Submodule.complexHullSubspace`. -/
theorem mem_complexHullSubspace_iff {M : _root_.Submodule ℝ V} {v : V} :
    v ∈ complexHullSubspace M ↔ ∃ m ∈ M, ∃ n ∈ M, m + Complex.I • n = v := by
  change v ∈ complexHull ((_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) M ↔ _
  simpa using mem_complexHull_iff (J := (_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ)
    (M := M) (v := v)

/-- The complex hull `M + I • M` coincides with `Submodule.span ℂ (M : Set V)`. -/
@[simp] theorem complexHullSubspace_eq_span (M : _root_.Submodule ℝ V) :
    complexHullSubspace M = _root_.Submodule.span ℂ (M : Set V) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨m, hm, n, hn, rfl⟩ := mem_complexHullSubspace_iff.mp hv
    exact add_mem (_root_.Submodule.subset_span hm)
      (_root_.Submodule.smul_mem _ Complex.I (_root_.Submodule.subset_span hn))
  · rw [_root_.Submodule.span_le]
    exact fun m hm ↦ mem_complexHullSubspace_iff.mpr ⟨m, hm, 0, M.zero_mem, by simp⟩

/-- An `ℝ`-subspace `M : Submodule ℝ V` is **generic** in `V` if `M + I • M = V`. -/
@[expose] def IsComplexGeneric (M : _root_.Submodule ℝ V) : Prop :=
  IsGenericSubspace ((_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) M

/-- Definitional unfolding of `PaperLib.Submodule.IsComplexGeneric`. -/
theorem isComplexGeneric_def (M : _root_.Submodule ℝ V) :
    IsComplexGeneric M =
      IsGenericSubspace ((_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) M := by
  rfl

/-- Characterization of `PaperLib.Submodule.IsComplexGeneric` as codisjointness of `M` and
`I • M`. -/
@[simp, grind =] theorem isComplexGeneric_iff {M : _root_.Submodule ℝ V} :
    IsComplexGeneric M ↔
      Codisjoint M (M.map ((_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ)) := Iff.rfl

/-- An `ℝ`-subspace `M` is generic in `V` if and only if `complexHullSubspace M = ⊤`. -/
theorem isComplexGeneric_iff_complexHullSubspace_eq_top {M : _root_.Submodule ℝ V} :
    IsComplexGeneric M ↔ complexHullSubspace M = ⊤ := by
  rw [isComplexGeneric_def, isGenericSubspace_iff_complexHull_eq_top,
    ← restrictScalars_complexHullSubspace, _root_.Submodule.restrictScalars_eq_top_iff]

/-- An `ℝ`-subspace `M` is generic in `V` if and only if `Submodule.span ℂ (M : Set V) = ⊤`. -/
theorem isComplexGeneric_iff_span_eq_top {M : _root_.Submodule ℝ V} :
    IsComplexGeneric M ↔ _root_.Submodule.span ℂ (M : Set V) = ⊤ := by
  rw [isComplexGeneric_iff_complexHullSubspace_eq_top, complexHullSubspace_eq_span]

/-- The **Cauchy--Riemann dimension** `dim_CR(M) := dim_ℂ H_ℂ(M)` of a real subspace
`M : Submodule ℝ V`. -/
@[expose] noncomputable def crFinrank (M : _root_.Submodule ℝ V) : ℕ :=
  Module.finrank ℂ (complexCoreSubspace M)

/-- Explicit definition of `PaperLib.Submodule.crFinrank`. -/
theorem crFinrank_def (M : _root_.Submodule ℝ V) :
    crFinrank M = Module.finrank ℂ (complexCoreSubspace M) := by rfl

private lemma finrank_real_restrictScalars_eq_two_mul (P : _root_.Submodule ℂ V) :
    Module.finrank ℝ (P.restrictScalars ℝ) = 2 * Module.finrank ℂ P := by
  rw [((_root_.Submodule.restrictScalarsEquiv ℝ ℂ V P).restrictScalars ℝ).finrank_eq,
    _root_.TauCeti.finrank_real_eq_two_mul_finrank_complex]

section FiniteDimensional

variable [FiniteDimensional ℂ V]

/-- **Cauchy--Riemann Grassmannian dimension formula.** For any real subspace `M` of a
finite-dimensional complex vector space `V`, `dim_ℝ M = dim_CR(M) + dim_ℂ S_ℂ(M)`. -/
theorem finrank_real_eq_crFinrank_add_finrank_complexHullSubspace (M : _root_.Submodule ℝ V) :
    Module.finrank ℝ M = crFinrank M + Module.finrank ℂ (complexHullSubspace M) := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  set J : V →ₗ[ℝ] V := (_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ
  have hJinj : Function.Injective J :=
    Function.LeftInverse.injective (g := -J) fun x ↦ by simp [J, smul_smul]
  have hmap : Module.finrank ℝ (M.map J) = Module.finrank ℝ M :=
    (_root_.Submodule.equivMapOfInjective J hJinj M).finrank_eq.symm
  have hgrass := _root_.Submodule.finrank_sup_add_finrank_inf_eq M (M.map J)
  have hcore : Module.finrank ℝ (M ⊓ M.map J : _root_.Submodule ℝ V) = 2 * crFinrank M := by
    rw [← complexCore_def, ← restrictScalars_complexCoreSubspace,
      finrank_real_restrictScalars_eq_two_mul, ← crFinrank_def]
  have hhull :
      Module.finrank ℝ (M ⊔ M.map J : _root_.Submodule ℝ V) =
        2 * Module.finrank ℂ (complexHullSubspace M) := by
    rw [← complexHull_def, ← restrictScalars_complexHullSubspace,
      finrank_real_restrictScalars_eq_two_mul]
  omega

/-- **Ambient Cauchy--Riemann codimension identity.** On a finite-dimensional complex vector space
`V`, `dim_CR(M) + dim_ℂ V = dim_ℝ M + dim_ℂ (V ⧸ complexHullSubspace M)`. -/
theorem crFinrank_add_finrank_complex_eq (M : _root_.Submodule ℝ V) :
    crFinrank M + Module.finrank ℂ V =
      Module.finrank ℝ M + Module.finrank ℂ (V ⧸ complexHullSubspace M) := by
  have h1 := finrank_real_eq_crFinrank_add_finrank_complexHullSubspace M
  have h2 := (complexHullSubspace M).finrank_quotient_add_finrank
  omega

/-- **Quotient Cauchy--Riemann dimension identity.** On a finite-dimensional complex vector space
`V`, `dim_ℝ (M ⧸ H_J(M)) + dim_CR(M) = dim_ℂ S_ℂ(M)`. -/
theorem finrank_quotient_complexCore_add_crFinrank (M : _root_.Submodule ℝ V) :
    Module.finrank ℝ
        (M ⧸ (complexCore ((_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) M).comap
          M.subtype) +
      crFinrank M = Module.finrank ℂ (complexHullSubspace M) := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  set C := complexCore ((_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) M
  have hle : C ≤ _root_.LinearMap.range M.subtype := by
    rw [_root_.Submodule.range_subtype]; exact complexCore_le _ M
  have hcomap_map : (C.comap M.subtype).map M.subtype = C :=
    _root_.Submodule.map_comap_eq_self hle
  have hcomap_dim : Module.finrank ℝ (C.comap M.subtype) = 2 * crFinrank M := by
    have hinj :=
      (_root_.Submodule.equivMapOfInjective M.subtype M.subtype_injective
        (C.comap M.subtype)).finrank_eq
    rw [hinj, hcomap_map]
    change Module.finrank ℝ
      (complexCore ((_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) M) = 2 * crFinrank M
    rw [← restrictScalars_complexCoreSubspace, finrank_real_restrictScalars_eq_two_mul,
      ← crFinrank_def]
  have hquot := (C.comap M.subtype).finrank_quotient_add_finrank
  have hgrass := finrank_real_eq_crFinrank_add_finrank_complexHullSubspace M
  omega

/-- **Cauchy--Riemann lower bound on CR rank:** `dim_ℝ M ≤ dim_ℂ V + dim_CR(M)`. -/
theorem finrank_real_le_finrank_complex_add_crFinrank (M : _root_.Submodule ℝ V) :
    Module.finrank ℝ M ≤ Module.finrank ℂ V + crFinrank M := by
  have h := crFinrank_add_finrank_complex_eq M
  omega

/-- Equality `dim_ℝ M = dim_ℂ V + dim_CR(M)` holds if and only if `M` is generic in `V`. -/
theorem finrank_real_eq_finrank_complex_add_crFinrank_iff_isComplexGeneric
    (M : _root_.Submodule ℝ V) :
    Module.finrank ℝ M = Module.finrank ℂ V + crFinrank M ↔ IsComplexGeneric M := by
  rw [isComplexGeneric_iff_complexHullSubspace_eq_top]
  have h1 := finrank_real_eq_crFinrank_add_finrank_complexHullSubspace M
  refine ⟨fun h ↦ _root_.Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_top]; omega),
    fun h ↦ by rw [h, finrank_top] at h1; omega⟩

/-- **Upper bound on CR rank:** `2 * dim_CR(M) ≤ dim_ℝ M`. -/
theorem two_mul_crFinrank_le_finrank_real (M : _root_.Submodule ℝ V) :
    2 * crFinrank M ≤ Module.finrank ℝ M := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have hle : (complexCoreSubspace M).restrictScalars ℝ ≤ M := by
    rw [restrictScalars_complexCoreSubspace]; exact complexCore_le _ M
  have hmono := _root_.Submodule.finrank_mono hle
  rwa [finrank_real_restrictScalars_eq_two_mul, ← crFinrank_def] at hmono

/-- Equality `2 * dim_CR(M) = dim_ℝ M` holds if and only if `M` is `I`-invariant. -/
theorem two_mul_crFinrank_eq_finrank_real_iff (M : _root_.Submodule ℝ V) :
    2 * crFinrank M = Module.finrank ℝ M ↔ ∀ v ∈ M, Complex.I • v ∈ M := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  set J : V →ₗ[ℝ] V := (_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ
  have hmap_iff : (∀ v ∈ M, Complex.I • v ∈ M) ↔ M.map J ≤ M := by
    constructor
    · rintro h _ ⟨v, hv, rfl⟩; exact h v hv
    · intro h v hv; exact h ⟨v, hv, rfl⟩
  rw [hmap_iff, ← complexCore_eq_self_iff_of_sq_eq_neg (_root_.TauCeti.lsmul_I_comp_lsmul_I V)]
  have hdim_core : Module.finrank ℝ (complexCore J M) = 2 * crFinrank M := by
    rw [← restrictScalars_complexCoreSubspace, finrank_real_restrictScalars_eq_two_mul,
      ← crFinrank_def]
  exact ⟨fun h ↦ _root_.Submodule.eq_of_le_of_finrank_eq (complexCore_le J M) (hdim_core.trans h),
    fun h ↦ by rw [← hdim_core, h]⟩

end FiniteDimensional

end Submodule

namespace LinearMap

/-- The canonical `ℂ`-linear functional `v ↦ φ v - I * φ (I • v)` extending a real linear
functional `φ : V →ₗ[ℝ] ℝ` via `Re(Λ v) = φ v`. -/
@[expose] noncomputable def complexifyRealDual (φ : V →ₗ[ℝ] ℝ) : V →ₗ[ℂ] ℂ where
  toFun v := (φ v : ℂ) - Complex.I * (φ (Complex.I • v) : ℂ)
  map_add' x y := by
    simp only [smul_add, map_add, Complex.ofReal_add]
    ring
  map_smul' c v := by
    rw [← Complex.re_smul_add_im_smul c v]
    simp only [smul_add, smul_comm Complex.I, smul_smul, Complex.I_mul_I, neg_smul, one_smul,
      map_add, map_smul, map_neg, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg, RingHom.id_apply]
    refine Complex.ext ?_ ?_
    · simp [sub_eq_add_neg]
    · simp; ring

/-- Explicit evaluation formula for `PaperLib.LinearMap.complexifyRealDual`. -/
theorem complexifyRealDual_def (φ : V →ₗ[ℝ] ℝ) :
    ⇑(complexifyRealDual φ) = fun v ↦ (φ v : ℂ) - Complex.I * (φ (Complex.I • v) : ℂ) := by rfl

/-- Evaluation formula for `PaperLib.LinearMap.complexifyRealDual`. -/
@[simp, grind =] theorem complexifyRealDual_apply (φ : V →ₗ[ℝ] ℝ) (v : V) :
    complexifyRealDual φ v = (φ v : ℂ) - Complex.I * (φ (Complex.I • v) : ℂ) := by rfl

/-- Real part of `complexifyRealDual φ v`. -/
theorem re_complexifyRealDual_apply (φ : V →ₗ[ℝ] ℝ) (v : V) :
    (complexifyRealDual φ v).re = φ v := by simp

/-- Imaginary part of `complexifyRealDual φ v`. -/
theorem im_complexifyRealDual_apply (φ : V →ₗ[ℝ] ℝ) (v : V) :
    (complexifyRealDual φ v).im = -φ (Complex.I • v) := by simp

/-- `complexifyRealDual φ` vanishes if and only if `φ = 0`. -/
@[simp] theorem complexifyRealDual_eq_zero_iff {φ : V →ₗ[ℝ] ℝ} :
    complexifyRealDual φ = 0 ↔ φ = 0 := by
  refine ⟨fun h ↦ _root_.LinearMap.ext fun v ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrArg Complex.re (_root_.LinearMap.congr_fun h v)
  · ext v; simp [h]

/-- The kernel of `complexifyRealDual φ` is `complexCoreSubspace (LinearMap.ker φ)`. -/
@[simp] theorem ker_complexifyRealDual (φ : V →ₗ[ℝ] ℝ) :
    _root_.LinearMap.ker (complexifyRealDual φ) =
      Submodule.complexCoreSubspace (_root_.LinearMap.ker φ) := by
  ext v
  simp only [_root_.LinearMap.mem_ker, Submodule.mem_complexCoreSubspace]
  rw [Complex.ext_iff]
  simp [neg_eq_zero]

/-- For every nonzero real linear functional `φ : V →ₗ[ℝ] ℝ` (without assuming finite
dimensionality), its real hyperplane kernel `LinearMap.ker φ` is generic in `V`. -/
theorem isComplexGeneric_ker {φ : V →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) :
    Submodule.IsComplexGeneric (_root_.LinearMap.ker φ) := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, φ v₀ ≠ 0 := by
    by_contra! h; exact hφ (_root_.LinearMap.ext h)
  set a : ℝ := φ v₀
  set b : ℝ := φ (Complex.I • v₀)
  set w₀ : V := Complex.I • v₀ - (b / a) • v₀
  have hw₀ : w₀ ∈ _root_.LinearMap.ker φ := by
    simp only [_root_.LinearMap.mem_ker, w₀, map_sub, map_smul, smul_eq_mul]
    field_simp [hv₀]; ring
  set e : V := Complex.I • w₀
  have he_im :
      e ∈ (_root_.LinearMap.ker φ).map
        ((_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) :=
    ⟨w₀, hw₀, rfl⟩
  have he_val : φ e ≠ 0 := by
    have he_eq : e = -v₀ - (b / a) • (Complex.I • v₀) := by
      simp only [e, w₀, smul_sub, smul_comm Complex.I (b / a), smul_smul, Complex.I_mul_I,
        neg_smul, one_smul]
    rw [he_eq, map_sub, map_neg, map_smul, smul_eq_mul]
    have hpos : 0 < a ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv₀) (sq_nonneg b)
    intro hzero
    have hcalc : -(a ^ 2 + b ^ 2) / a = 0 := by
      calc
        -(a ^ 2 + b ^ 2) / a = -a - b / a * b := by field_simp [hv₀]; ring
        _ = 0 := hzero
    have hnum : -(a ^ 2 + b ^ 2) = 0 := (div_eq_zero_iff.mp hcalc).resolve_right hv₀
    linarith
  rw [Submodule.isComplexGeneric_iff, _root_.Submodule.codisjoint_iff_exists_add_eq]
  intro x
  refine ⟨x - (φ x / φ e) • e, (φ x / φ e) • e, ?_, _root_.Submodule.smul_mem _ _ he_im,
    sub_add_cancel _ _⟩
  simp only [_root_.LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
  field_simp [he_val]; ring

section FiniteDimensional

variable [FiniteDimensional ℂ V]

/-- For a nonzero real linear functional `φ : V →ₗ[ℝ] ℝ` on a finite-dimensional complex space `V`,
`dim_ℝ (ker φ) + 1 = 2 * dim_ℂ V`. -/
theorem finrank_real_ker_add_one {φ : V →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) :
    Module.finrank ℝ (_root_.LinearMap.ker φ) + 1 = 2 * Module.finrank ℂ V := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, φ v₀ ≠ 0 := by
    by_contra! h; exact hφ (_root_.LinearMap.ext h)
  have hsurj : Function.Surjective φ := fun r ↦ ⟨(r / φ v₀) • v₀, by simp [div_mul_cancel₀ _ hv₀]⟩
  have hrange : Module.finrank ℝ (_root_.LinearMap.range φ) = 1 := by
    rw [_root_.LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hrn := φ.finrank_range_add_finrank_ker
  have hV : Module.finrank ℝ V = 2 * Module.finrank ℂ V :=
    _root_.TauCeti.finrank_real_eq_two_mul_finrank_complex
  omega

/-- For a nonzero real linear functional `φ : V →ₗ[ℝ] ℝ` on a finite-dimensional complex space `V`,
`dim_CR(ker φ) + 1 = dim_ℂ V`. -/
theorem crFinrank_ker_add_one {φ : V →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) :
    Submodule.crFinrank (_root_.LinearMap.ker φ) + 1 = Module.finrank ℂ V := by
  have hcr :=
    (Submodule.finrank_real_eq_finrank_complex_add_crFinrank_iff_isComplexGeneric
      (_root_.LinearMap.ker φ)).mpr (isComplexGeneric_ker hφ)
  have hreal := finrank_real_ker_add_one hφ
  omega

/-- For a nonzero real linear functional `φ : V →ₗ[ℝ] ℝ` on a finite-dimensional complex space `V`,
`dim_ℝ (ker φ) = 2 * dim_ℂ V - 1`. -/
theorem finrank_real_ker_eq {φ : V →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) :
    Module.finrank ℝ (_root_.LinearMap.ker φ) = 2 * Module.finrank ℂ V - 1 := by
  have h := finrank_real_ker_add_one hφ
  omega

/-- For a nonzero real linear functional `φ : V →ₗ[ℝ] ℝ` on a finite-dimensional complex space `V`,
`dim_CR(ker φ) = dim_ℂ V - 1`. -/
theorem crFinrank_ker_eq {φ : V →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) :
    Submodule.crFinrank (_root_.LinearMap.ker φ) = Module.finrank ℂ V - 1 := by
  have h := crFinrank_ker_add_one hφ
  omega

end FiniteDimensional

end LinearMap

end ComplexVectorSpace

/-! ### Part 4: Non-Vacuity and Separation Witnesses on `ℂ × ℂ` and `ℤ × ℤ` -/

section Witnesses

namespace Submodule

/-- The real `3`-dimensional hyperplane `{(z, w) ∈ ℂ × ℂ | z.re = 0}` inside `ℂ × ℂ`. -/
@[expose] noncomputable def fstReZeroSubspace : _root_.Submodule ℝ (ℂ × ℂ) :=
  _root_.LinearMap.ker (Complex.reLm.comp (_root_.LinearMap.fst ℝ ℂ ℂ))

/-- Definitional expansion of `PaperLib.Submodule.fstReZeroSubspace`. -/
theorem fstReZeroSubspace_def :
    fstReZeroSubspace = _root_.LinearMap.ker (Complex.reLm.comp (_root_.LinearMap.fst ℝ ℂ ℂ)) := by
  rfl

/-- Membership characterization for `PaperLib.Submodule.fstReZeroSubspace`. -/
@[simp, grind =] theorem mem_fstReZeroSubspace {p : ℂ × ℂ} :
    p ∈ fstReZeroSubspace ↔ p.1.re = 0 := Iff.rfl

private lemma fstReLm_ne_zero :
    (Complex.reLm.comp (_root_.LinearMap.fst ℝ ℂ ℂ) : (ℂ × ℂ) →ₗ[ℝ] ℝ) ≠ 0 := by
  intro h
  have h1 := _root_.LinearMap.congr_fun h (1, 0)
  norm_num at h1

/-- `PaperLib.Submodule.fstReZeroSubspace` is generic in `ℂ × ℂ`. -/
theorem isComplexGeneric_fstReZeroSubspace : IsComplexGeneric fstReZeroSubspace :=
  LinearMap.isComplexGeneric_ker fstReLm_ne_zero

/-- `PaperLib.Submodule.fstReZeroSubspace` has real dimension `3`. -/
theorem finrank_real_fstReZeroSubspace : Module.finrank ℝ fstReZeroSubspace = 3 := by
  rw [fstReZeroSubspace_def, LinearMap.finrank_real_ker_eq fstReLm_ne_zero,
    Module.finrank_prod, Module.finrank_self]

/-- `PaperLib.Submodule.fstReZeroSubspace` has Cauchy--Riemann dimension `1`. -/
theorem crFinrank_fstReZeroSubspace : crFinrank fstReZeroSubspace = 1 := by
  rw [fstReZeroSubspace_def, LinearMap.crFinrank_ker_eq fstReLm_ne_zero,
    Module.finrank_prod, Module.finrank_self]

/-- `PaperLib.Submodule.fstReZeroSubspace` is not closed under multiplication by `Complex.I`. -/
theorem not_map_I_le_fstReZeroSubspace :
    ¬ ∀ p ∈ fstReZeroSubspace, Complex.I • p ∈ fstReZeroSubspace := by
  intro h
  have hImem := h (Complex.I, 0) (by simp)
  simp at hImem

/-- `PaperLib.Submodule.fstReZeroSubspace` is not totally real in `ℂ × ℂ`. -/
theorem not_isTotallyReal_fstReZeroSubspace :
    ¬ _root_.TauCeti.IsTotallyReal ((_root_.LinearMap.lsmul ℂ (ℂ × ℂ) Complex.I).restrictScalars ℝ)
      fstReZeroSubspace := by
  rw [isTotallyReal_iff_complexCore_eq_bot]
  intro hbot
  have hmem : ((0 : ℂ), (1 : ℂ)) ∈ complexCoreSubspace fstReZeroSubspace := by
    rw [mem_complexCoreSubspace]; simp
  have hmem' : ((0 : ℂ), (1 : ℂ)) ∈
      complexCore ((_root_.LinearMap.lsmul ℂ (ℂ × ℂ) Complex.I).restrictScalars ℝ)
        fstReZeroSubspace := by
    rw [← restrictScalars_complexCoreSubspace]; exact hmem
  rw [hbot, _root_.Submodule.mem_bot] at hmem'
  exact one_ne_zero (congrArg Prod.snd hmem')

/-- **Nontrivial CR separation witness on `ℂ × ℂ`:** there exists a generic real `3`-plane in
`ℂ × ℂ` of CR dimension `1` that is neither `I`-invariant nor totally real. -/
theorem exists_isComplexGeneric_and_crFinrank_eq_one_and_not_isTotallyReal :
    ∃ M : _root_.Submodule ℝ (ℂ × ℂ),
      IsComplexGeneric M ∧
      Module.finrank ℝ M = 3 ∧
      crFinrank M = 1 ∧
      (¬ ∀ p ∈ M, Complex.I • p ∈ M) ∧
      ¬ _root_.TauCeti.IsTotallyReal
        ((_root_.LinearMap.lsmul ℂ (ℂ × ℂ) Complex.I).restrictScalars ℝ) M :=
  ⟨fstReZeroSubspace, isComplexGeneric_fstReZeroSubspace, finrank_real_fstReZeroSubspace,
    crFinrank_fstReZeroSubspace, not_map_I_le_fstReZeroSubspace,
    not_isTotallyReal_fstReZeroSubspace⟩

/-- Both positive and negative witnesses exist for `PaperLib.Submodule.IsComplexGeneric` on
`ℂ × ℂ`. -/
theorem exists_isComplexGeneric_and_exists_not_isComplexGeneric :
    (∃ M : _root_.Submodule ℝ (ℂ × ℂ), IsComplexGeneric M) ∧
      ∃ N : _root_.Submodule ℝ (ℂ × ℂ), ¬ IsComplexGeneric N := by
  refine ⟨⟨fstReZeroSubspace, isComplexGeneric_fstReZeroSubspace⟩, ⟨⊥, ?_⟩⟩
  rw [isComplexGeneric_iff_span_eq_top]
  simp

/-- Both positive and negative witnesses exist for `PaperLib.Submodule.IsGenericSubspace` on
`ℤ × ℤ` under the standard skew-swap complex structure `(a, b) ↦ (-b, a)`. -/
theorem exists_isGenericSubspace_and_exists_not_isGenericSubspace_int_prod :
    (∃ M : _root_.Submodule ℤ (ℤ × ℤ),
      IsGenericSubspace (_root_.LinearEquiv.skewSwap ℤ ℤ ℤ).toLinearMap M) ∧
    ∃ N : _root_.Submodule ℤ (ℤ × ℤ),
      ¬ IsGenericSubspace (_root_.LinearEquiv.skewSwap ℤ ℤ ℤ).toLinearMap N := by
  refine ⟨⟨(⊤ : _root_.Submodule ℤ ℤ).prod (⊥ : _root_.Submodule ℤ ℤ),
    IsMaximalTotallyReal.isGenericSubspace
      _root_.TauCeti.Submodule.isMaximalTotallyReal_prod_top_bot_skewSwap⟩, ⟨⊥, ?_⟩⟩
  rw [isGenericSubspace_iff_complexHull_eq_top, complexHull_bot]
  intro h
  have hmem : ((1 : ℤ), (0 : ℤ)) ∈ (⊥ : _root_.Submodule ℤ (ℤ × ℤ)) := by rw [h]; trivial
  rw [_root_.Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.fst hmem)

end Submodule

end Witnesses

end PaperLib

end

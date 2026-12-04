module

public import TauCeti.LinearAlgebra.ExteriorPower.Basis

import TauCeti.LinearAlgebra.Multilinear.Span

/-!
# Coordinate Bases, Grassmann Minor Expansions, and Rank Formulas for Alternating Maps

Given a basis `b : Module.Basis I R M` of an `R`-module `M` over a commutative ring `R` indexed by
a linearly ordered type `I`, every `n`-element subset `s : Set.powersetCard I n` determines a
strictly increasing basis tuple `b.alternatingTuple s : Fin n → M` and an elementary coordinate
alternating `n`-form `b.alternatingElem n s : M [⋀^Fin n]→ₗ[R] R` whose value on `v : Fin n → M`
is the `n × n` minor `det (b.coord (s_j) (v i))` of `b`-coordinates.

Building on `exteriorPower.ιMultiDual`, `Module.Basis.exteriorPower`, and
`Set.powersetCard.ofFinEmbEquiv` from `Mathlib.LinearAlgebra.ExteriorPower.Basis`, top-degree
exterior-power determinant formulas from `TauCeti.LinearAlgebra.ExteriorPower.Basis`, and
multilinear span vanishing from `TauCeti.LinearAlgebra.Multilinear.Span`, this module develops:

1. **Elementary coordinate alternating forms and minor biorthogonality**: the ordered basis tuples
   `Module.Basis.alternatingTuple`, the elementary coordinate forms `Module.Basis.alternatingElem`,
   compatibility with `exteriorPower.alternatingMapLinearEquiv` and `Module.Basis.exteriorPower`,
   determinant evaluation in `b.coord` and `b.repr`, biorthogonality (`alternatingElem_self`,
   `alternatingElem_ne`), low-degree specializations (`n = 0`, `n = 1`), and top-degree agreement
   with `Module.Basis.det` for `I = Fin n` (`alternatingElem_fin_top`).
2. **Grassmann–Cauchy–Binet minor expansion and ordered-basis extensionality**: for arbitrary
   vector-valued alternating maps `f : M [⋀^Fin n]→ₗ[R] N` over any linearly ordered index type `I`
   (without finiteness assumptions on `I`), the finitely supported `Finsupp.sum` expansion of `f v`
   along `b.exteriorPower n`, sharp extensionality on strictly increasing basis `n`-tuples
   (`Module.Basis.ext_alternatingTuple`), and—when `[Fintype I]` holds—the finite sum expansions
   `Module.Basis.alternatingMap_apply_eq_sum_alternatingElem`,
   `Module.Basis.alternatingMap_apply_eq_sum_det`, and
   `Module.Basis.eq_sum_alternatingElem_smulRight`.
3. **Coordinate isomorphism, canonical basis of scalar alternating forms, and rank/vanishing**:
   the `S`-linear coordinate equivalence
   `Module.Basis.alternatingMapCoordEquiv : (M [⋀^Fin n]→ₗ[R] N) ≃ₗ[S] (Set.powersetCard I n → N)`
   with explicit inverse `c ↦ ∑ s, (b.alternatingElem n s).smulRight (c s)`, its functoriality in
   the codomain, the canonical `R`-basis `Module.Basis.alternatingMapBasis` of
   `M [⋀^Fin n]→ₗ[R] R` with dual relation to `b.exteriorPower n`, guarded `Module.finrank`
   binomial formulas (`Module.Basis.finrank_alternatingMap`, `AlternatingMap.finrank_eq_choose`,
   `AlternatingMap.finrank_vector_eq_choose_mul`), high-degree vanishing over arbitrary semirings
   when the basis cardinality or rank is strictly smaller than `n`
   (`AlternatingMap.subsingleton_of_card_basis_lt`, `AlternatingMap.eq_zero_of_card_basis_lt`,
   `AlternatingMap.subsingleton_of_finrank_lt`), and concrete `[Nontrivial]` witnesses on
   `Fin 3 → ℤ`.

## Main declarations

* `Module.Basis.alternatingTuple`, `Module.Basis.alternatingTuple_def`,
  `Module.Basis.alternatingTuple_apply`, `Module.Basis.exteriorPower_ιMulti_alternatingTuple`,
  `Module.Basis.alternatingTuple_fin_top`: ordered `n`-tuples of basis vectors indexed by
  `Set.powersetCard I n`.
* `Module.Basis.alternatingElem`, `Module.Basis.alternatingElem_def`,
  `Module.Basis.alternatingMapLinearEquiv_alternatingElem`, `Module.Basis.alternatingElem_apply`,
  `Module.Basis.alternatingElem_apply_repr`, `Module.Basis.alternatingElem_self`,
  `Module.Basis.alternatingElem_ne`, `Module.Basis.alternatingElem_apply_alternatingTuple`,
  `Module.Basis.alternatingElem_zero_apply`, `Module.Basis.alternatingElem_one_apply`,
  `Module.Basis.alternatingElem_one_ofSingleton_apply`, `Module.Basis.alternatingElem_fin_top`:
  elementary coordinate alternating `n`-forms, minor determinant formulas, biorthogonality, and
  degree `0`, `1`, and top-degree specializations.
* `Module.Basis.alternatingMap_apply_eq_finsuppSum`,
  `Module.Basis.alternatingMap_apply_eq_finsuppSum_alternatingElem`,
  `Module.Basis.ext_alternatingTuple`, `Module.Basis.ext_alternatingTuple_of_eq`,
  `Module.Basis.alternatingMap_apply_eq_sum_alternatingElem`,
  `Module.Basis.alternatingMap_apply_eq_sum_det`,
  `Module.Basis.eq_sum_alternatingElem_smulRight`: Grassmann–Cauchy–Binet minor expansions and
  ordered-tuple extensionality for vector-valued alternating maps.
* `Module.Basis.alternatingMapCoordEquiv`, `Module.Basis.alternatingMapCoordEquiv_def`,
  `Module.Basis.alternatingMapCoordEquiv_apply`,
  `Module.Basis.alternatingMapCoordEquiv_symm_apply`,
  `Module.Basis.alternatingMapCoordEquiv_compAlternatingMap`,
  `Module.Basis.alternatingMapBasis`, `Module.Basis.alternatingMapBasis_def`,
  `Module.Basis.alternatingMapBasis_apply`, `Module.Basis.alternatingMapBasis_repr_apply`,
  `Module.Basis.alternatingMapLinearEquiv_alternatingMapBasis`: coordinate isomorphism for
  vector-valued alternating maps and canonical basis of scalar alternating `n`-forms.
* `AlternatingMap.instModuleFree`, `AlternatingMap.instModuleFinite`,
  `Module.Basis.finrank_alternatingMap`, `Module.Basis.finrank_alternatingMap_vector`,
  `AlternatingMap.finrank_eq_choose`, `AlternatingMap.finrank_vector_eq_choose_mul`,
  `AlternatingMap.subsingleton_of_card_basis_lt`, `AlternatingMap.eq_zero_of_card_basis_lt`,
  `AlternatingMap.subsingleton_of_finrank_lt`, `AlternatingMap.eq_zero_of_finrank_lt`,
  `AlternatingMap.exists_alternatingElem_ne_zero`,
  `AlternatingMap.exists_alternatingMap_fin_three_top_and_vanish_four`: rank formulas, high-degree
  vanishing over semirings and commutative rings, and non-vacuity witnesses over `ℤ`.
-/

@[expose] public section

namespace Module.Basis

/-! ### 1. Elementary Coordinate Alternating Forms and Minor Biorthogonality -/

section ElementaryForms

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]

/-- Given a basis `b : Module.Basis I R M` indexed by a linearly ordered type `I` and an `n`-element
subset `s : Set.powersetCard I n`, `b.alternatingTuple s : Fin n → M` is the tuple of basis vectors
`j ↦ b (s_j)` enumerated in strictly increasing order via `Set.powersetCard.ofFinEmbEquiv.symm s`.
-/
noncomputable def alternatingTuple (b : Module.Basis I R M) {n : ℕ}
    (s : Set.powersetCard I n) : Fin n → M :=
  b ∘ Set.powersetCard.ofFinEmbEquiv.symm s

/-- Definitional characterization of `Module.Basis.alternatingTuple` as composition of `b` with
`Set.powersetCard.ofFinEmbEquiv.symm s`. -/
theorem alternatingTuple_def (b : Module.Basis I R M) {n : ℕ} (s : Set.powersetCard I n) :
    b.alternatingTuple s = b ∘ Set.powersetCard.ofFinEmbEquiv.symm s :=
  rfl

/-- Entrywise evaluation of `Module.Basis.alternatingTuple`: the `j`-th vector of
`b.alternatingTuple s` is `b` applied to the `j`-th element of `s` in strictly increasing order. -/
@[simp, grind =]
theorem alternatingTuple_apply (b : Module.Basis I R M) {n : ℕ} (s : Set.powersetCard I n)
    (j : Fin n) :
    b.alternatingTuple s j = b (Set.powersetCard.ofFinEmbEquiv.symm s j) :=
  rfl

/-- Applying the universal wedge map `exteriorPower.ιMulti R n` to the ordered basis tuple
`b.alternatingTuple s` recovers the exterior-power basis vector `b.exteriorPower n s`. -/
@[simp]
theorem exteriorPower_ιMulti_alternatingTuple (b : Module.Basis I R M) {n : ℕ}
    (s : Set.powersetCard I n) :
    exteriorPower.ιMulti R n (b.alternatingTuple s) = b.exteriorPower n s := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, alternatingTuple_def]

/-- Given a basis `b : Module.Basis I R M` indexed by a linearly ordered type `I` and an `n`-element
subset `s : Set.powersetCard I n`, `b.alternatingElem n s : M [⋀^Fin n]→ₗ[R] R` is the elementary
coordinate alternating `n`-form obtained by pulling back the dual exterior-power functional
`exteriorPower.ιMultiDual R n b s` along `exteriorPower.ιMulti R n`. -/
noncomputable def alternatingElem (b : Module.Basis I R M) (n : ℕ)
    (s : Set.powersetCard I n) : M [⋀^Fin n]→ₗ[R] R :=
  (exteriorPower.ιMultiDual R n b s).compAlternatingMap (exteriorPower.ιMulti R n)

/-- Definitional characterization of `Module.Basis.alternatingElem` via
`exteriorPower.ιMultiDual` and `exteriorPower.ιMulti`. -/
theorem alternatingElem_def (b : Module.Basis I R M) (n : ℕ) (s : Set.powersetCard I n) :
    b.alternatingElem n s =
      (exteriorPower.ιMultiDual R n b s).compAlternatingMap (exteriorPower.ιMulti R n) :=
  rfl

/-- Under the universal exterior-power equivalence `exteriorPower.alternatingMapLinearEquiv`, the
elementary coordinate alternating `n`-form `b.alternatingElem n s` corresponds to the linear form
`exteriorPower.ιMultiDual R n b s` on `⋀[R]^n M`. -/
@[simp]
theorem alternatingMapLinearEquiv_alternatingElem (b : Module.Basis I R M) (n : ℕ)
    (s : Set.powersetCard I n) :
    exteriorPower.alternatingMapLinearEquiv (b.alternatingElem n s) =
      exteriorPower.ιMultiDual R n b s := by
  ext v
  simp [alternatingElem_def]

/-- Evaluating `b.alternatingElem n s` on an `n`-tuple `v : Fin n → M` computes the `n × n` minor
`det (b.coord (s_j) (v i))` of coordinates of the vectors `v i` along the ordered subset `s`. -/
@[simp, grind =]
theorem alternatingElem_apply (b : Module.Basis I R M) (n : ℕ) (s : Set.powersetCard I n)
    (v : Fin n → M) :
    b.alternatingElem n s v =
      (Matrix.of fun i j : Fin n ↦
        b.coord (Set.powersetCard.ofFinEmbEquiv.symm s j) (v i)).det := by
  simp [alternatingElem_def]

/-- Coordinate-representation form of `Module.Basis.alternatingElem_apply`: `b.alternatingElem n s`
evaluates `v` to `det (b.repr (v i) (s_j))`. -/
theorem alternatingElem_apply_repr (b : Module.Basis I R M) (n : ℕ) (s : Set.powersetCard I n)
    (v : Fin n → M) :
    b.alternatingElem n s v =
      (Matrix.of fun i j : Fin n ↦
        b.repr (v i) (Set.powersetCard.ofFinEmbEquiv.symm s j)).det := by
  simp

/-- Diagonal biorthogonality: `b.alternatingElem n s` evaluates to `1` on its own ordered basis
tuple `b.alternatingTuple s`. -/
@[simp high]
theorem alternatingElem_self (b : Module.Basis I R M) (n : ℕ) (s : Set.powersetCard I n) :
    b.alternatingElem n s (b.alternatingTuple s) = 1 := by
  simpa [alternatingElem_def, alternatingTuple_def, exteriorPower.ιMulti_family] using
    exteriorPower.ιMultiDual_apply_diag R n b s

/-- Off-diagonal biorthogonality: for distinct `n`-element subsets `s ≠ t`, `b.alternatingElem n s`
vanishes on the ordered basis tuple `b.alternatingTuple t`. -/
@[simp high]
theorem alternatingElem_ne (b : Module.Basis I R M) (n : ℕ) {s t : Set.powersetCard I n}
    (hst : s ≠ t) :
    b.alternatingElem n s (b.alternatingTuple t) = 0 := by
  simpa [alternatingElem_def, alternatingTuple_def, exteriorPower.ιMulti_family] using
    exteriorPower.ιMultiDual_apply_nondiag R n b s t hst

/-- Kronecker-delta biorthogonality of `b.alternatingElem n s` against `b.alternatingTuple t`. -/
theorem alternatingElem_apply_alternatingTuple (b : Module.Basis I R M) (n : ℕ)
    (s t : Set.powersetCard I n) :
    b.alternatingElem n s (b.alternatingTuple t) = if s = t then 1 else 0 := by
  split_ifs with hst
  · subst hst
    exact b.alternatingElem_self n s
  · exact b.alternatingElem_ne n hst

/-- In degree `0`, every elementary coordinate alternating `0`-form is identically `1`. -/
theorem alternatingElem_zero_apply (b : Module.Basis I R M) (s : Set.powersetCard I 0)
    (v : Fin 0 → M) :
    b.alternatingElem 0 s v = 1 := by
  simp

/-- In degree `1`, `b.alternatingElem 1 s` evaluates `v : Fin 1 → M` to the coordinate functional
`b.coord` at the unique element of `s`. -/
theorem alternatingElem_one_apply (b : Module.Basis I R M) (s : Set.powersetCard I 1)
    (v : Fin 1 → M) :
    b.alternatingElem 1 s v = b.coord (Set.powersetCard.ofFinEmbEquiv.symm s 0) (v 0) := by
  simp

/-- In degree `1` at a singleton `{i}` (`Set.powersetCard.ofSingleton i`), `b.alternatingElem 1`
evaluates `v : Fin 1 → M` directly to `b.coord i (v 0)`. -/
@[simp high]
theorem alternatingElem_one_ofSingleton_apply (b : Module.Basis I R M) (i : I) (v : Fin 1 → M) :
    b.alternatingElem 1 (Set.powersetCard.ofSingleton i) v = b.coord i (v 0) := by
  have hi : Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofSingleton i) 0 = i := by
    change ({i} : Finset I).orderEmbOfFin (Finset.card_singleton i) 0 = i
    exact Finset.orderEmbOfFin_singleton i 0
  rw [b.alternatingElem_one_apply, hi]

end ElementaryForms

section TopDegree

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

private lemma coe_ofFinEmbEquiv_symm_fin_univ :
    (Set.powersetCard.ofFinEmbEquiv.symm
        (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin n) n) : Fin n → Fin n) = id := by
  symm
  exact Finset.orderEmbOfFin_unique (by simp) (fun i ↦ Finset.mem_univ i) strictMono_id

/-- For a basis `b : Module.Basis (Fin n) R M`, the ordered basis tuple indexed by the full subset
`Finset.univ` is `b` itself. -/
@[simp]
theorem alternatingTuple_fin_top (b : Module.Basis (Fin n) R M) :
    b.alternatingTuple (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin n) n) = b := by
  ext i
  have hid := congrFun (coe_ofFinEmbEquiv_symm_fin_univ (n := n)) i
  simp only [id_eq] at hid
  rw [alternatingTuple_apply, hid]

/-- For a basis `b : Module.Basis (Fin n) R M`, the top-degree elementary alternating `n`-form at
the full index subset `Finset.univ` coincides with `b.det`. -/
@[simp]
theorem alternatingElem_fin_top (b : Module.Basis (Fin n) R M) :
    b.alternatingElem n ⟨Finset.univ, by simp⟩ = b.det := by
  ext v
  rw [b.alternatingElem_apply_repr, b.det_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  have hid := congrFun (coe_ofFinEmbEquiv_symm_fin_univ (n := n)) i
  simp only [id_eq] at hid
  simp [hid, Module.Basis.toMatrix_apply]

end TopDegree

/-! ### 2. Grassmann–Cauchy–Binet Minor Expansion for Vector-Valued Alternating Maps -/

section GrassmannExpansion

variable {R M N I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [LinearOrder I]

/-- **Finitely supported Grassmann expansion** over an arbitrary linearly ordered basis index type
`I` (without assuming `Fintype I`): for any vector-valued alternating map
`f : M [⋀^Fin n]→ₗ[R] N` and `v : Fin n → M`, expanding `exteriorPower.ιMulti R n v` in the induced
basis `b.exteriorPower n` expresses `f v` as a `Finsupp.sum` over `n`-element subsets `s` of `I`
weighted by `f (b.alternatingTuple s)`. -/
theorem alternatingMap_apply_eq_finsuppSum (b : Module.Basis I R M) {n : ℕ}
    (f : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) :
    f v = ((b.exteriorPower n).repr (exteriorPower.ιMulti R n v)).sum
      fun s c ↦ c • f (b.alternatingTuple s) := by
  rw [← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti f v]
  conv_lhs => rw [← (b.exteriorPower n).linearCombination_repr (exteriorPower.ιMulti R n v)]
  rw [Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun s _ ↦ ?_
  rw [map_smul, ← b.exteriorPower_ιMulti_alternatingTuple,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

/-- Variant of `Module.Basis.alternatingMap_apply_eq_finsuppSum` identifying each coordinate in the
support of `(b.exteriorPower n).repr (exteriorPower.ιMulti R n v)` with `b.alternatingElem n s v`.
-/
theorem alternatingMap_apply_eq_finsuppSum_alternatingElem (b : Module.Basis I R M) {n : ℕ}
    (f : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) :
    f v = ∑ s ∈ ((b.exteriorPower n).repr (exteriorPower.ιMulti R n v)).support,
      b.alternatingElem n s v • f (b.alternatingTuple s) := by
  rw [b.alternatingMap_apply_eq_finsuppSum f v, Finsupp.sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [exteriorPower.basis_repr_apply, alternatingElem_def, LinearMap.compAlternatingMap_apply]

/-- **Sharp ordered-basis extensionality for alternating maps**: over any commutative ring `R` and
any linearly ordered basis index type `I` (even infinite), two vector-valued alternating `n`-maps
`f, g : M [⋀^Fin n]→ₗ[R] N` are equal if and only if they agree on all strictly increasing
`n`-tuples `b.alternatingTuple s` of basis vectors. -/
theorem ext_alternatingTuple (b : Module.Basis I R M) {n : ℕ}
    {f g : M [⋀^Fin n]→ₗ[R] N} :
    f = g ↔ ∀ s : Set.powersetCard I n, f (b.alternatingTuple s) = g (b.alternatingTuple s) := by
  refine ⟨fun h s ↦ by rw [h], fun h ↦ ?_⟩
  ext v
  rw [b.alternatingMap_apply_eq_finsuppSum f v, b.alternatingMap_apply_eq_finsuppSum g v]
  exact Finsupp.sum_congr fun s _ ↦ by rw [h s]

/-- Implications-only form of `Module.Basis.ext_alternatingTuple` convenient for `apply` / `refine`.
-/
theorem ext_alternatingTuple_of_eq (b : Module.Basis I R M) {n : ℕ}
    {f g : M [⋀^Fin n]→ₗ[R] N}
    (h : ∀ s : Set.powersetCard I n, f (b.alternatingTuple s) = g (b.alternatingTuple s)) :
    f = g :=
  (b.ext_alternatingTuple).mpr h

section Fintype

variable [Fintype I]

/-- **Grassmann–Cauchy–Binet expansion** in terms of elementary alternating `n`-forms: for a finite
linearly ordered basis `b : Module.Basis I R M`, every vector-valued alternating map
`f : M [⋀^Fin n]→ₗ[R] N` satisfies
`f v = ∑ s : Set.powersetCard I n, b.alternatingElem n s v • f (b.alternatingTuple s)`. -/
theorem alternatingMap_apply_eq_sum_alternatingElem (b : Module.Basis I R M) {n : ℕ}
    (f : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) :
    f v = ∑ s : Set.powersetCard I n, b.alternatingElem n s v • f (b.alternatingTuple s) := by
  rw [b.alternatingMap_apply_eq_finsuppSum f v,
    Finsupp.sum_fintype _ (fun s c ↦ c • f (b.alternatingTuple s)) (fun _ ↦ zero_smul R _)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [exteriorPower.basis_repr_apply, alternatingElem_def, LinearMap.compAlternatingMap_apply]

/-- **Grassmann–Cauchy–Binet minor expansion**: for a finite linearly ordered basis
`b : Module.Basis I R M`, every vector-valued alternating map `f : M [⋀^Fin n]→ₗ[R] N` expands on
`v : Fin n → M` as the sum over `n`-element subsets `s` of `I` of the `n × n` coordinate minors
`det (b.repr (v i) (s_j))` acting on `f (b.alternatingTuple s)`. -/
theorem alternatingMap_apply_eq_sum_det (b : Module.Basis I R M) {n : ℕ}
    (f : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) :
    f v = ∑ s : Set.powersetCard I n,
      (Matrix.of fun i j : Fin n ↦
        b.repr (v i) (Set.powersetCard.ofFinEmbEquiv.symm s j)).det •
          f (b.alternatingTuple s) := by
  simp_rw [← b.alternatingElem_apply_repr, ← b.alternatingMap_apply_eq_sum_alternatingElem]

/-- Bundled operator decomposition of any vector-valued alternating map `f : M [⋀^Fin n]→ₗ[R] N`
along a finite linearly ordered basis `b : Module.Basis I R M`:
`f = ∑ s, (b.alternatingElem n s).smulRight (f (b.alternatingTuple s))`. -/
theorem eq_sum_alternatingElem_smulRight (b : Module.Basis I R M) {n : ℕ}
    (f : M [⋀^Fin n]→ₗ[R] N) :
    f = ∑ s : Set.powersetCard I n,
      (b.alternatingElem n s).smulRight (f (b.alternatingTuple s)) := by
  ext v
  rw [sum_apply, b.alternatingMap_apply_eq_sum_alternatingElem f v]
  rfl

end Fintype

end GrassmannExpansion

/-! ### 3. Coordinate Isomorphism, Canonical Basis of Scalar Forms, and Rank Formulas -/

section CoordEquivAndBasis

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I] [Fintype I]

/-- Given a finite linearly ordered basis `b : Module.Basis I R M` and an `(R, S)`-bimodule `N`
(`[SMulCommClass R S N]`), `b.alternatingMapCoordEquiv N S n` is the `S`-linear isomorphism
`(M [⋀^Fin n]→ₗ[R] N) ≃ₗ[S] (Set.powersetCard I n → N)` evaluating an alternating map on the
strictly increasing basis tuples `b.alternatingTuple s`, with explicit inverse
`c ↦ ∑ s, (b.alternatingElem n s).smulRight (c s)`. -/
noncomputable def alternatingMapCoordEquiv (b : Module.Basis I R M) (N S : Type*)
    [AddCommGroup N] [Module R N] [Semiring S] [Module S N] [SMulCommClass R S N] (n : ℕ) :
    (M [⋀^Fin n]→ₗ[R] N) ≃ₗ[S] (Set.powersetCard I n → N) where
  toFun f s := f (b.alternatingTuple s)
  invFun c := ∑ s : Set.powersetCard I n, (b.alternatingElem n s).smulRight (c s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := (b.eq_sum_alternatingElem_smulRight f).symm
  right_inv c := by
    ext t
    change (∑ s : Set.powersetCard I n, (b.alternatingElem n s).smulRight (c s))
      (b.alternatingTuple t) = c t
    rw [sum_apply, Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      simp [b.alternatingElem_ne n hst]
    · intro ht
      exact absurd (Finset.mem_univ t) ht

/-- Underlying forward function of `Module.Basis.alternatingMapCoordEquiv`. -/
theorem alternatingMapCoordEquiv_def (b : Module.Basis I R M) (N S : Type*)
    [AddCommGroup N] [Module R N] [Semiring S] [Module S N] [SMulCommClass R S N] (n : ℕ)
    (f : M [⋀^Fin n]→ₗ[R] N) :
    b.alternatingMapCoordEquiv N S n f = fun s ↦ f (b.alternatingTuple s) :=
  rfl

/-- Evaluating `b.alternatingMapCoordEquiv N S n f` at `s` returns `f (b.alternatingTuple s)`. -/
@[simp, grind =]
theorem alternatingMapCoordEquiv_apply (b : Module.Basis I R M) (N S : Type*)
    [AddCommGroup N] [Module R N] [Semiring S] [Module S N] [SMulCommClass R S N] (n : ℕ)
    (f : M [⋀^Fin n]→ₗ[R] N) (s : Set.powersetCard I n) :
    b.alternatingMapCoordEquiv N S n f s = f (b.alternatingTuple s) :=
  rfl

/-- Applying the inverse of `b.alternatingMapCoordEquiv N S n` to a coordinate family `c`
produces `∑ s, (b.alternatingElem n s).smulRight (c s)`. -/
@[simp]
theorem alternatingMapCoordEquiv_symm_apply (b : Module.Basis I R M) (N S : Type*)
    [AddCommGroup N] [Module R N] [Semiring S] [Module S N] [SMulCommClass R S N] (n : ℕ)
    (c : Set.powersetCard I n → N) :
    (b.alternatingMapCoordEquiv N S n).symm c =
      ∑ s : Set.powersetCard I n, (b.alternatingElem n s).smulRight (c s) :=
  rfl

/-- Naturality of `Module.Basis.alternatingMapCoordEquiv` with respect to post-composition by an
`R`-linear map `g : N →ₗ[R] N'`. -/
theorem alternatingMapCoordEquiv_compAlternatingMap (b : Module.Basis I R M)
    {N N' : Type*} (S : Type*) [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    [Semiring S] [Module S N] [Module S N'] [SMulCommClass R S N] [SMulCommClass R S N']
    (n : ℕ) (g : N →ₗ[R] N') (f : M [⋀^Fin n]→ₗ[R] N) :
    b.alternatingMapCoordEquiv N' S n (g.compAlternatingMap f) =
      g ∘ b.alternatingMapCoordEquiv N S n f :=
  rfl

/-- **Canonical basis of scalar alternating `n`-forms**: for a finite linearly ordered basis
`b : Module.Basis I R M`, the family of elementary coordinate alternating `n`-forms
`s ↦ b.alternatingElem n s` indexed by `Set.powersetCard I n` forms an `R`-basis of
`M [⋀^Fin n]→ₗ[R] R`. -/
noncomputable def alternatingMapBasis (b : Module.Basis I R M) (n : ℕ) :
    Module.Basis (Set.powersetCard I n) R (M [⋀^Fin n]→ₗ[R] R) :=
  Module.Basis.ofEquivFun (b.alternatingMapCoordEquiv R R n)

/-- Definitional characterization of `Module.Basis.alternatingMapBasis` via
`Module.Basis.ofEquivFun` and `Module.Basis.alternatingMapCoordEquiv`. -/
theorem alternatingMapBasis_def (b : Module.Basis I R M) (n : ℕ) :
    b.alternatingMapBasis n = Module.Basis.ofEquivFun (b.alternatingMapCoordEquiv R R n) :=
  rfl

/-- The `s`-th basis vector of `b.alternatingMapBasis n` is `b.alternatingElem n s`. -/
@[simp]
theorem alternatingMapBasis_apply (b : Module.Basis I R M) (n : ℕ)
    (s : Set.powersetCard I n) :
    b.alternatingMapBasis n s = b.alternatingElem n s := by
  classical
  have hcoe := congrFun (Module.Basis.coe_ofEquivFun (b.alternatingMapCoordEquiv R R n)) s
  rw [alternatingMapBasis_def, hcoe, b.alternatingMapCoordEquiv_symm_apply,
    Finset.sum_eq_single s]
  · ext v
    simp
  · intro t _ hts
    ext v
    simp [Pi.single_eq_of_ne hts]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- The `s`-th coordinate of `f : M [⋀^Fin n]→ₗ[R] R` with respect to `b.alternatingMapBasis n`
is `f (b.alternatingTuple s)`. -/
@[simp]
theorem alternatingMapBasis_repr_apply (b : Module.Basis I R M) (n : ℕ)
    (f : M [⋀^Fin n]→ₗ[R] R) (s : Set.powersetCard I n) :
    (b.alternatingMapBasis n).repr f s = f (b.alternatingTuple s) :=
  rfl

/-- Under `exteriorPower.alternatingMapLinearEquiv`, the canonical basis `b.alternatingMapBasis n`
of `M [⋀^Fin n]→ₗ[R] R` maps elementwise to the coordinate functionals `(b.exteriorPower n).coord`
of the induced exterior-power basis `b.exteriorPower n`. -/
theorem alternatingMapLinearEquiv_alternatingMapBasis (b : Module.Basis I R M) (n : ℕ)
    (s : Set.powersetCard I n) :
    exteriorPower.alternatingMapLinearEquiv (b.alternatingMapBasis n s) =
      (b.exteriorPower n).coord s := by
  rw [b.alternatingMapBasis_apply, b.alternatingMapLinearEquiv_alternatingElem,
    exteriorPower.basis_coord]

/-- Over a nontrivial commutative ring `R`, the `R`-module of scalar alternating `n`-forms on a
module `M` equipped with a finite linearly ordered basis `b : Module.Basis I R M` is finite free of
rank `(Fintype.card I).choose n`. -/
theorem finrank_alternatingMap (b : Module.Basis I R M) [Nontrivial R] (n : ℕ) :
    Module.finrank R (M [⋀^Fin n]→ₗ[R] R) = (Fintype.card I).choose n := by
  rw [Module.finrank_eq_card_basis (b.alternatingMapBasis n), ← Nat.card_eq_fintype_card,
    Set.powersetCard.card, Nat.card_eq_fintype_card]

/-- Over a nontrivial commutative ring `R`, for a module `M` with finite linearly ordered basis
`b : Module.Basis I R M` and a finite free `R`-module `N`, the module of `N`-valued alternating
`n`-maps has rank `(Fintype.card I).choose n * Module.finrank R N`. -/
theorem finrank_alternatingMap_vector (b : Module.Basis I R M) (N : Type*)
    [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N] [Nontrivial R] (n : ℕ) :
    Module.finrank R (M [⋀^Fin n]→ₗ[R] N) =
      (Fintype.card I).choose n * Module.finrank R N := by
  rw [(b.alternatingMapCoordEquiv N R n).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Set.powersetCard.card, Nat.card_eq_fintype_card]

end CoordEquivAndBasis

end Module.Basis

namespace AlternatingMap

/-! ### 4. Basis-Free Rank Formulas, High-Degree Vanishing, and Concrete Witnesses -/

section SemiringVanishing

variable {R M N I : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [Fintype I]

/-- **High-degree vanishing over arbitrary semirings**: if an `R`-module `M` over any semiring `R`
admits a finite basis `b : Module.Basis I R M` with `Fintype.card I < n`, then the space of
`N`-valued alternating `n`-maps `M [⋀^Fin n]→ₗ[R] N` is a subsingleton. -/
theorem subsingleton_of_card_basis_lt (b : Module.Basis I R M) {n : ℕ}
    (hn : Fintype.card I < n) :
    Subsingleton (M [⋀^Fin n]→ₗ[R] N) := by
  refine ⟨fun f g ↦ ?_⟩
  ext v
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hspan : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      v i ∈ Submodule.span R (Set.range (b ∘ e.symm)) := by
    intro i _
    have hrange : Set.range (b ∘ e.symm) = Set.range b := by
      ext x
      simp [e.symm.surjective.exists]
    rw [hrange, b.span_eq]
    exact Submodule.mem_top
  have hcard : Fintype.card I < (Finset.univ : Finset (Fin n)).card := by simpa using hn
  rw [f.map_eq_zero_of_mem_span (b ∘ e.symm) hcard hspan,
    g.map_eq_zero_of_mem_span (b ∘ e.symm) hcard hspan]

/-- Every `N`-valued alternating `n`-map on a module `M` over a semiring `R` with a basis `b` of
cardinality strictly less than `n` is identically zero. -/
theorem eq_zero_of_card_basis_lt (b : Module.Basis I R M) {n : ℕ}
    (hn : Fintype.card I < n) (f : M [⋀^Fin n]→ₗ[R] N) :
    f = 0 :=
  have := subsingleton_of_card_basis_lt (N := N) b hn
  Subsingleton.elim f 0

end SemiringVanishing

section FiniteFree

section Instances

variable {R M N S : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module.Free R M] [Module.Finite R M]
  [Semiring S] [Module S N] [SMulCommClass R S N]

/-- If `M` is a finite free `R`-module and `N` is a free `S`-module (with commuting `R`- and
`S`-scalar actions), then `M [⋀^Fin n]→ₗ[R] N` is a free `S`-module. In particular, for `S = R`,
`M [⋀^Fin n]→ₗ[R] R` and `M [⋀^Fin n]→ₗ[R] N` (for free `N`) are free `R`-modules. -/
instance instModuleFree [Module.Free S N] (n : ℕ) :
    Module.Free S (M [⋀^Fin n]→ₗ[R] N) := by
  classical
  let : LinearOrder (Module.Free.ChooseBasisIndex R M) := linearOrderOfSTO WellOrderingRel
  let b := Module.Free.chooseBasis R M
  exact Module.Free.of_equiv (b.alternatingMapCoordEquiv N S n).symm

/-- If `M` is a finite free `R`-module and `N` is a finite `S`-module (with commuting `R`- and
`S`-scalar actions), then `M [⋀^Fin n]→ₗ[R] N` is a finite `S`-module. In particular, for `S = R`,
`M [⋀^Fin n]→ₗ[R] R` and `M [⋀^Fin n]→ₗ[R] N` (for finite `N`) are finite `R`-modules. -/
instance instModuleFinite [Module.Finite S N] (n : ℕ) :
    Module.Finite S (M [⋀^Fin n]→ₗ[R] N) := by
  classical
  let : LinearOrder (Module.Free.ChooseBasisIndex R M) := linearOrderOfSTO WellOrderingRel
  let b := Module.Free.chooseBasis R M
  exact Module.Finite.equiv (b.alternatingMapCoordEquiv N S n).symm

end Instances

variable (R M N : Type*) [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module.Free R M] [Module.Finite R M]

/-- Basis-free binomial rank formula: over a nontrivial commutative ring `R`, for any finite free
`R`-module `M`, the module of scalar alternating `n`-forms `M [⋀^Fin n]→ₗ[R] R` has `Module.finrank`
equal to `(Module.finrank R M).choose n`. -/
@[simp]
theorem finrank_eq_choose [Nontrivial R] (n : ℕ) :
    Module.finrank R (M [⋀^Fin n]→ₗ[R] R) = (Module.finrank R M).choose n := by
  classical
  let : LinearOrder (Module.Free.ChooseBasisIndex R M) := linearOrderOfSTO WellOrderingRel
  let b := Module.Free.chooseBasis R M
  rw [b.finrank_alternatingMap n, Module.finrank_eq_card_basis b]

/-- Basis-free rank formula for vector-valued alternating maps: over a nontrivial commutative ring
`R`, for finite free `R`-modules `M` and `N`, `Module.finrank R (M [⋀^Fin n]→ₗ[R] N)` equals
`(Module.finrank R M).choose n * Module.finrank R N`. -/
theorem finrank_vector_eq_choose_mul [Module.Free R N] [Module.Finite R N] [Nontrivial R]
    (n : ℕ) :
    Module.finrank R (M [⋀^Fin n]→ₗ[R] N) =
      (Module.finrank R M).choose n * Module.finrank R N := by
  classical
  let : LinearOrder (Module.Free.ChooseBasisIndex R M) := linearOrderOfSTO WellOrderingRel
  let b := Module.Free.chooseBasis R M
  rw [b.finrank_alternatingMap_vector N n, Module.finrank_eq_card_basis b]

variable {R M N}

/-- Basis-free high-degree vanishing: over a nontrivial commutative ring `R`, if `M` is finite free
and `Module.finrank R M < n`, then `M [⋀^Fin n]→ₗ[R] N` is a subsingleton. -/
theorem subsingleton_of_finrank_lt [Nontrivial R] {n : ℕ}
    (hn : Module.finrank R M < n) :
    Subsingleton (M [⋀^Fin n]→ₗ[R] N) := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [Module.finrank_eq_card_basis b] at hn
  exact subsingleton_of_card_basis_lt b hn

/-- Basis-free vanishing: over a nontrivial commutative ring `R`, if `M` is finite free and
`Module.finrank R M < n`, every `f : M [⋀^Fin n]→ₗ[R] N` is zero. -/
theorem eq_zero_of_finrank_lt [Nontrivial R] {n : ℕ}
    (hn : Module.finrank R M < n) (f : M [⋀^Fin n]→ₗ[R] N) :
    f = 0 :=
  have := subsingleton_of_finrank_lt (N := N) hn
  Subsingleton.elim f 0

end FiniteFree

section Witnesses

/-- Concrete non-vacuity and non-tautology witness on the free `ℤ`-module `Fin 3 → ℤ` in degree
`n = 2`: there exist a `2`-element subset `s : Set.powersetCard (Fin 3) 2` and explicit integer
pairs `v, w : Fin 2 → Fin 3 → ℤ` such that the elementary `2`-form
`(Pi.basisFun ℤ (Fin 3)).alternatingElem 2 s` evaluates to `5` on `v` (`2 × 2` minor
`2 * 4 - 1 * 3 = 5`), vanishes on `w`, and is nonzero in `(Fin 3 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ`. -/
theorem exists_alternatingElem_ne_zero :
    ∃ (s : Set.powersetCard (Fin 3) 2) (v w : Fin 2 → Fin 3 → ℤ),
      (Pi.basisFun ℤ (Fin 3)).alternatingElem 2 s v = 5 ∧
      (Pi.basisFun ℤ (Fin 3)).alternatingElem 2 s w = 0 ∧
      (Pi.basisFun ℤ (Fin 3)).alternatingElem 2 s ≠ 0 := by
  let e : Fin 2 ↪o Fin 3 :=
    OrderEmbedding.ofStrictMono ![0, 2]
      (Fin.strictMono_iff_lt_succ.2 fun i ↦ by
        rw [Subsingleton.elim i 0]
        decide)
  let e' : Fin 2 ↪o Fin 3 :=
    OrderEmbedding.ofStrictMono ![0, 1]
      (Fin.strictMono_iff_lt_succ.2 fun i ↦ by
        rw [Subsingleton.elim i 0]
        decide)
  let s : Set.powersetCard (Fin 3) 2 := Set.powersetCard.ofFinEmbEquiv e
  let t : Set.powersetCard (Fin 3) 2 := Set.powersetCard.ofFinEmbEquiv e'
  let b := Pi.basisFun ℤ (Fin 3)
  let v : Fin 2 → Fin 3 → ℤ := fun i ↦ if i = 0 then ![2, 5, 1] else ![3, 7, 4]
  have h5 : b.alternatingElem 2 s v = 5 := by
    rw [b.alternatingElem_apply_repr, Equiv.symm_apply_apply, Matrix.det_fin_two]
    simp [b, v, e]
  have hst : s ≠ t := by
    intro h
    have he := Set.powersetCard.ofFinEmbEquiv.injective h
    have h1 := congrArg (fun f : Fin 2 ↪o Fin 3 ↦ f 1) he
    simp [e, e'] at h1
  refine ⟨s, v, b.alternatingTuple t, h5, b.alternatingElem_ne 2 hst, fun hzero ↦ ?_⟩
  have hv0 : b.alternatingElem 2 s v = 0 := by rw [hzero, zero_apply]
  omega

/-- Concrete rank-transition witness on `Fin 3 → ℤ`: the top-degree module
`(Fin 3 → ℤ) [⋀^Fin 3]→ₗ[ℤ] ℤ` is nontrivial of `ℤ`-rank `1` (witnessed by
`(Pi.basisFun ℤ (Fin 3)).det`), whereas in degree `4 > 3` the module
`(Fin 3 → ℤ) [⋀^Fin 4]→ₗ[ℤ] ℤ` is a subsingleton. -/
theorem exists_alternatingMap_fin_three_top_and_vanish_four :
    Nontrivial ((Fin 3 → ℤ) [⋀^Fin 3]→ₗ[ℤ] ℤ) ∧
      Module.finrank ℤ ((Fin 3 → ℤ) [⋀^Fin 3]→ₗ[ℤ] ℤ) = 1 ∧
      Subsingleton ((Fin 3 → ℤ) [⋀^Fin 4]→ₗ[ℤ] ℤ) := by
  let b := Pi.basisFun ℤ (Fin 3)
  have hnt : Nontrivial ((Fin 3 → ℤ) [⋀^Fin 3]→ₗ[ℤ] ℤ) :=
    ⟨⟨b.det, 0, b.det_ne_zero⟩⟩
  have hrank : Module.finrank ℤ ((Fin 3 → ℤ) [⋀^Fin 3]→ₗ[ℤ] ℤ) = 1 := by
    rw [b.finrank_alternatingMap 3, Fintype.card_fin, Nat.choose_self]
  have hsub : Subsingleton ((Fin 3 → ℤ) [⋀^Fin 4]→ₗ[ℤ] ℤ) :=
    subsingleton_of_card_basis_lt b (by simp)
  exact ⟨hnt, hrank, hsub⟩

end Witnesses

end AlternatingMap

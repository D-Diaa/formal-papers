module

public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.LinearAlgebra.Finsupp.CoordinateInclusion
public import TauCeti.LinearAlgebra.Finsupp.Supported

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Supported Submodules, Predicate Filtering, and Finite Coordinate Stages

This module develops the structural linear algebra of the supported submodules
`Finsupp.supported M R s` inside `α →₀ M` over a semiring `R`. All results are proved
unconditionally under standard Lean axioms.

1. **Algebra of relative predicate filtering (`PaperLib.Finsupp`)**: identity, zero,
   submodule-inclusion specialization, conjunction composition, and idempotence laws for
   `TauCeti.Finsupp.filterSupported`.
2. **Complementary supported submodules and product decompositions (`PaperLib.Finsupp`)**: kernel
   of `Finsupp.restrictDom`, lattice complementarity of `supported M R s` and `supported M R sᶜ`
   (together with the sharp `IsCompl` criterion under `[Nontrivial M]`), and the canonical linear
   equivalence
   `PaperLib.Finsupp.supportedComplProdEquiv : (α →₀ M) ≃ₗ[R] supported M R s × supported M R sᶜ`
   constructed without negation on `M`.
3. **Module-valued finite coordinate stages (`PaperLib.Finsupp`, `PaperLib.Submodule`)**: the
   module-valued finite coordinate inclusion
   `PaperLib.Finsupp.lcoordinateInclusion : (Fin n → M) →ₗ[R] (ℕ →₀ M)` and prefix projection
   `PaperLib.Finsupp.coordinateProjection : (ℕ →₀ M) →ₗ[R] (Fin n → M)`, split exactness,
   truncation semigroup law, the stage equivalence
   `PaperLib.Finsupp.lcoordinateEquivSupported : (Fin n → M) ≃ₗ[R] supported M R (Set.Iio n)`,
   stage exhaustion `⨆ n, supported M R (Set.Iio n) = ⊤`, and the sharp Noetherian
   finite-generation characterization `PaperLib.Submodule.fg_iff_exists_le_supported_Iio`.

## Main definitions

* `PaperLib.Finsupp.supportedComplProdEquiv`: canonical `R`-linear decomposition
  `(α →₀ M) ≃ₗ[R] supported M R s × supported M R sᶜ`.
* `PaperLib.Finsupp.lcoordinateInclusion`, `PaperLib.Finsupp.coordinateProjection`,
  `PaperLib.Finsupp.lcoordinateEquivSupported`: module-valued finite coordinate inclusions, prefix
  projections, and stage equivalences.

## Main results

* `PaperLib.Finsupp.filterSupported_true`, `PaperLib.Finsupp.filterSupported_false`,
  `PaperLib.Finsupp.filterSupported_eq_inclusion`, `PaperLib.Finsupp.filterSupported_comp`,
  `PaperLib.Finsupp.filterSupported_idem`,
  `PaperLib.Finsupp.isIdempotentElem_filterSupported`: functorial and idempotent laws of relative
  predicate filtering.
* `PaperLib.Finsupp.ker_restrictDom`, `PaperLib.Finsupp.isCompl_supported_compl`,
  `PaperLib.Finsupp.isCompl_supported_supported_iff`: kernel of `restrictDom` and complementary
  supported submodules.
* `PaperLib.Finsupp.coordinateProjection_comp_lcoordinateInclusion`,
  `PaperLib.Finsupp.range_lcoordinateInclusion`, `PaperLib.Finsupp.ker_coordinateProjection`,
  `PaperLib.Finsupp.lcoordinateInclusion_coordinateProjection_comp`,
  `PaperLib.Finsupp.iSup_supported_Iio`, `PaperLib.Finsupp.iSup_range_lcoordinateInclusion`,
  `PaperLib.Finsupp.iSup_range_coordinateInclusion`: split exactness, truncation semigroup law, and
  stage exhaustion.
* `PaperLib.Submodule.fg_iff_exists_le_supported_Iio`,
  `PaperLib.Submodule.fg_supported_int_Iio_two`,
  `PaperLib.Submodule.not_fg_top_finsupp_nat_int`: over a left Noetherian ring `R` and finitely
  generated left `R`-module `M`, a submodule of `ℕ →₀ M` is finitely generated if and only if it is
  supported on `{0, ..., n - 1}` for some `n : ℕ`, with positive and negative witnesses over `ℤ`.

## References

* N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, vol. 189,
  Springer-Verlag, New York, 1999.

## Tags

finsupp, supported submodule, coordinate inclusion, projection, Noetherian module
-/

public section

noncomputable section

namespace PaperLib

namespace Finsupp

open _root_.Finsupp

section FilterSupported

variable {α M R : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Filtering `Finsupp.supported M R s` by the identically true predicate yields the identity
linear map. -/
@[scoped simp, scoped grind =]
theorem filterSupported_true {s : Set α} :
    _root_.TauCeti.Finsupp.filterSupported (M := M) (R := R) (s := s) (t := s)
        (fun _ ↦ True) (fun _ ha _ ↦ ha) =
      LinearMap.id := by
  ext f a
  simp

/-- Filtering `Finsupp.supported M R s` by the identically false predicate yields the zero
linear map into `Finsupp.supported M R t`. -/
@[scoped simp, scoped grind =]
theorem filterSupported_false {s t : Set α}
    (h : ∀ a ∈ s, False → a ∈ t) :
    _root_.TauCeti.Finsupp.filterSupported (M := M) (R := R) (s := s) (t := t)
        (fun _ ↦ False) h =
      0 := by
  ext f a
  simp

/-- When `s ⊆ t` and `p` holds at every point of `s`, relative predicate filtering agrees with the
canonical submodule inclusion `Finsupp.supported M R s →ₗ[R] Finsupp.supported M R t`. -/
theorem filterSupported_eq_inclusion {s t : Set α} (p : α → Prop) [DecidablePred p]
    (hs : s ⊆ t) (hp : ∀ a ∈ s, p a) :
    _root_.TauCeti.Finsupp.filterSupported (M := M) (R := R) p (fun _ ha _ ↦ hs ha) =
      _root_.Submodule.inclusion (supported_mono hs) := by
  ext f a
  by_cases ha : a ∈ s
  · simp [hp a ha]
  · have hfa : (f : α →₀ M) a = 0 := (mem_supported' R f.1).1 f.2 a ha
    simp [filter_apply, hfa]

/-- Composing two compatible relative predicate filters filters by the conjunction of the two
predicates. -/
@[scoped simp, scoped grind =]
theorem filterSupported_comp {s t u : Set α} (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred fun a ↦ p a ∧ q a] (hp : ∀ a ∈ s, p a → a ∈ t)
    (hq : ∀ a ∈ t, q a → a ∈ u) :
    (_root_.TauCeti.Finsupp.filterSupported (M := M) (R := R) q hq).comp
        (_root_.TauCeti.Finsupp.filterSupported p hp) =
      _root_.TauCeti.Finsupp.filterSupported (fun a ↦ p a ∧ q a)
        (fun a ha hpq ↦ hq a (hp a ha hpq.1) hpq.2) := by
  ext f a
  simp only [LinearMap.coe_comp, Function.comp_apply,
    _root_.TauCeti.Finsupp.filterSupported_apply, filter_apply]
  by_cases hqa : q a <;> by_cases hpa : p a <;> simp [hpa, hqa]

/-- Filtering `Finsupp.supported M R s` twice by the same predicate `p` is idempotent under linear
map composition. -/
@[scoped grind =]
theorem filterSupported_idem {s : Set α} (p : α → Prop) [DecidablePred p] :
    (_root_.TauCeti.Finsupp.filterSupported (M := M) (R := R) (s := s) (t := s) p
          (fun _ ha _ ↦ ha)).comp
        (_root_.TauCeti.Finsupp.filterSupported p (fun _ ha _ ↦ ha)) =
      _root_.TauCeti.Finsupp.filterSupported p (fun _ ha _ ↦ ha) := by
  ext f a
  by_cases hpa : p a <;> simp [hpa]

/-- Relative predicate filtering on `Finsupp.supported M R s` is an idempotent element of the
endomorphism semiring `Module.End R (Finsupp.supported M R s)`. -/
theorem isIdempotentElem_filterSupported {s : Set α} (p : α → Prop) [DecidablePred p] :
    IsIdempotentElem
      (_root_.TauCeti.Finsupp.filterSupported (M := M) (R := R) (s := s) (t := s) p
        (fun _ ha _ ↦ ha)) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp]
  exact filterSupported_idem p

end FilterSupported

section Complements

variable {α M R : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The kernel of domain restriction `Finsupp.restrictDom M R s` onto `s` is the submodule of
finitely supported functions supported on the complement `sᶜ`. -/
@[scoped simp, scoped grind =]
theorem ker_restrictDom (s : Set α) [DecidablePred (· ∈ s)] :
    LinearMap.ker (restrictDom M R s) = supported M R sᶜ := by
  ext f
  simp only [LinearMap.mem_ker, Subtype.ext_iff, restrictDom_apply, ZeroMemClass.coe_zero,
    filter_eq_zero_iff, mem_supported', Set.mem_compl_iff, Decidable.not_not]

/-- For every subset `s : Set α`, the supported submodules on `s` and `sᶜ` are lattice complements
in `Submodule R (α →₀ M)`. -/
theorem isCompl_supported_compl (s : Set α) :
    IsCompl (supported M R s) (supported M R sᶜ) :=
  ⟨disjoint_supported_supported disjoint_compl_right,
    codisjoint_supported_supported isCompl_compl.codisjoint⟩

/-- Over a nontrivial `R`-module `M`, two supported submodules `supported M R s` and
`supported M R t` are lattice complements in `Submodule R (α →₀ M)` if and only if `s` and `t` are
complementary subsets of `α`. -/
@[scoped simp, scoped grind =]
theorem isCompl_supported_supported_iff [Nontrivial M] {s t : Set α} :
    IsCompl (supported M R s) (supported M R t) ↔ IsCompl s t := by
  rw [isCompl_iff, isCompl_iff, disjoint_supported_supported_iff,
    codisjoint_supported_supported_iff]

private theorem restrictDom_add_eq_left {s : Set α} [DecidablePred (· ∈ s)]
    (u : supported M R s) (v : supported M R sᶜ) :
    restrictDom M R s ((u : α →₀ M) + (v : α →₀ M)) = u :=
  Subtype.ext <| _root_.Finsupp.ext fun a ↦ by
    by_cases ha : a ∈ s
    · have hv : (v : α →₀ M) a = 0 := (mem_supported' R v.1).1 v.2 a (by simp [ha])
      simp [ha, hv]
    · have hu : (u : α →₀ M) a = 0 := (mem_supported' R u.1).1 u.2 a ha
      simp [ha, hu]

variable (M R) in
/-- Canonical `R`-linear equivalence decomposing `α →₀ M` as the direct product of the submodule
supported on `s` and the submodule supported on `sᶜ`, constructed via domain restrictions and
addition without requiring negation on `M`. -/
def supportedComplProdEquiv (s : Set α) :
    (α →₀ M) ≃ₗ[R] supported M R s × supported M R sᶜ := by
  classical
  exact LinearEquiv.ofLinearMap
    ((restrictDom M R s).prod (restrictDom M R sᶜ))
    ((supported M R s).subtype.coprod (supported M R sᶜ).subtype)
    (LinearMap.ext fun p ↦ Prod.ext
      (restrictDom_add_eq_left p.1 p.2)
      (by
        change restrictDom M R sᶜ ((p.1 : α →₀ M) + (p.2 : α →₀ M)) = p.2
        have h := restrictDom_add_eq_left (s := sᶜ) p.2 ⟨p.1.1, by
          simpa only [compl_compl] using p.1.2⟩
        simpa only [add_comm] using h))
    (LinearMap.ext fun f ↦ _root_.Finsupp.ext fun a ↦ by simp)

/-- The first component of `PaperLib.Finsupp.supportedComplProdEquiv M R s f` is
`Finsupp.restrictDom M R s f`. -/
@[simp, grind =]
theorem supportedComplProdEquiv_apply_fst (s : Set α) [DecidablePred (· ∈ s)] (f : α →₀ M) :
    (supportedComplProdEquiv M R s f).1 = restrictDom M R s f := by
  ext a
  simp [supportedComplProdEquiv, filter_apply]

/-- The second component of `PaperLib.Finsupp.supportedComplProdEquiv M R s f` is
`Finsupp.restrictDom M R sᶜ f`. -/
@[simp, grind =]
theorem supportedComplProdEquiv_apply_snd (s : Set α) [DecidablePred (· ∈ sᶜ)] (f : α →₀ M) :
    (supportedComplProdEquiv M R s f).2 = restrictDom M R sᶜ f := by
  ext a
  simp [supportedComplProdEquiv, filter_apply]

/-- The inverse of `PaperLib.Finsupp.supportedComplProdEquiv M R s` adds the two supported
components. -/
@[simp, grind =]
theorem supportedComplProdEquiv_symm_apply (s : Set α)
    (p : supported M R s × supported M R sᶜ) :
    (supportedComplProdEquiv M R s).symm p = (p.1 : α →₀ M) + (p.2 : α →₀ M) := by
  simp [supportedComplProdEquiv]

end Complements

section CoordinateStages

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- The `R`-linear finite coordinate inclusion `(Fin n → M) →ₗ[R] (ℕ →₀ M)` extending an `n`-tuple
of vectors in `M` by zero at coordinates `k ≥ n`. -/
def lcoordinateInclusion (n : ℕ) : (Fin n → M) →ₗ[R] (ℕ →₀ M) :=
  lmapDomain M R Fin.val ∘ₗ (linearEquivFunOnFinite R M (Fin n)).symm.toLinearMap

/-- `PaperLib.Finsupp.lcoordinateInclusion R M n` sends `Pi.single i m` to
`Finsupp.single (i : ℕ) m`. -/
@[simp, grind =]
theorem lcoordinateInclusion_single (n : ℕ) [DecidableEq (Fin n)] (i : Fin n) (m : M) :
    lcoordinateInclusion R M n (Pi.single i m) = single (i : ℕ) m := by
  simp [lcoordinateInclusion]

/-- Evaluating `PaperLib.Finsupp.lcoordinateInclusion R M n v` at an index `i : Fin n` recovers
`v i`. -/
@[simp, grind =]
theorem lcoordinateInclusion_apply_val {n : ℕ} (v : Fin n → M) (i : Fin n) :
    lcoordinateInclusion R M n v i = v i := by
  simp [lcoordinateInclusion, mapDomain_apply_of_injective Fin.val_injective]

/-- `PaperLib.Finsupp.lcoordinateInclusion R M n v` vanishes at every coordinate `i ≥ n`. -/
theorem lcoordinateInclusion_apply_of_le {n : ℕ} (v : Fin n → M) {i : ℕ} (hi : n ≤ i) :
    lcoordinateInclusion R M n v i = 0 := by
  simp only [lcoordinateInclusion, LinearMap.coe_comp, Function.comp_apply, lmapDomain_apply]
  exact mapDomain_of_notMem_range _ _ (by simpa [Fin.range_val] using hi)

/-- When `M = R`, `PaperLib.Finsupp.lcoordinateInclusion R R n` recovers
`Finsupp.coordinateInclusion n`. -/
@[simp, grind =]
theorem lcoordinateInclusion_self (n : ℕ) :
    lcoordinateInclusion R R n = coordinateInclusion n := by
  refine LinearMap.pi_ext fun i a ↦ ?_
  simp

/-- `PaperLib.Finsupp.lcoordinateInclusion R M n` is injective for every `n : ℕ`. -/
theorem lcoordinateInclusion_injective (n : ℕ) :
    Function.Injective (lcoordinateInclusion R M n) :=
  (mapDomain_injective Fin.val_injective).comp
    (linearEquivFunOnFinite R M (Fin n)).symm.injective

/-- The kernel of `PaperLib.Finsupp.lcoordinateInclusion R M n` is trivial. -/
@[simp, grind =]
theorem ker_lcoordinateInclusion (n : ℕ) :
    LinearMap.ker (lcoordinateInclusion R M n) = ⊥ :=
  (_root_.Submodule.eq_bot_iff _).2 fun _ hv ↦
    lcoordinateInclusion_injective (R := R) (M := M) n (hv.trans (map_zero _).symm)

/-- The image of `PaperLib.Finsupp.lcoordinateInclusion R M n` is the submodule of functions
supported on the initial segment `Set.Iio n = {0, ..., n - 1}`. -/
theorem range_lcoordinateInclusion (n : ℕ) :
    LinearMap.range (lcoordinateInclusion R M n) = supported M R (Set.Iio n) := by
  simpa [lcoordinateInclusion, LinearMap.range_comp, Fin.range_val] using
    lmapDomain_supported M R (Fin.val : Fin n → ℕ) Set.univ

/-- Module-valued coordinate inclusions commute with linear extension by zero along
`Fin.castLE h : Fin m → Fin n` for `m ≤ n`. -/
@[simp, grind =]
theorem lcoordinateInclusion_comp_extendByZero_castLE {m n : ℕ} (h : m ≤ n) :
    lcoordinateInclusion R M n ∘ₗ Function.ExtendByZero.linearMap R M (Fin.castLE h) =
      lcoordinateInclusion R M m := by
  refine LinearMap.pi_ext fun i a ↦ ?_
  simp [Function.ExtendByZero.linearMap_single R (Fin.castLE_injective h),
    lcoordinateInclusion_single]

variable (R M) in
/-- The `R`-linear prefix coordinate projection `(ℕ →₀ M) →ₗ[R] (Fin n → M)` restricting a finitely
supported sequence to its first `n` coordinates `f ↦ fun i : Fin n ↦ f i`. -/
def coordinateProjection (n : ℕ) : (ℕ →₀ M) →ₗ[R] (Fin n → M) where
  toFun f i := f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `PaperLib.Finsupp.coordinateProjection R M n f` at `i : Fin n` yields `f i`. -/
@[simp, grind =]
theorem coordinateProjection_apply {n : ℕ} (f : ℕ →₀ M) (i : Fin n) :
    coordinateProjection R M n f i = f i := by
  exact Eq.refl (coordinateProjection R M n f i)

/-- For `k < n`, `PaperLib.Finsupp.coordinateProjection R M n` sends `Finsupp.single k m` to
`Pi.single ⟨k, hk⟩ m`. -/
theorem coordinateProjection_single_of_lt {n k : ℕ} (hk : k < n) (m : M) :
    coordinateProjection R M n (single k m) = Pi.single (⟨k, hk⟩ : Fin n) m := by
  ext i
  simp [single_apply, Pi.single_apply, Fin.ext_iff, eq_comm]

/-- For `n ≤ k`, `PaperLib.Finsupp.coordinateProjection R M n` annihilates
`Finsupp.single k m`. -/
theorem coordinateProjection_single_of_le {n k : ℕ} (hk : n ≤ k) (m : M) :
    coordinateProjection R M n (single k m) = 0 := by
  ext i
  have hne : (i : ℕ) ≠ k := (lt_of_lt_of_le i.isLt hk).ne
  simp only [coordinateProjection_apply, Pi.zero_apply]
  exact single_eq_of_ne hne

/-- Projecting onto the first `n` coordinates is a left inverse to finite coordinate inclusion. -/
@[simp, grind =]
theorem coordinateProjection_comp_lcoordinateInclusion (n : ℕ) :
    coordinateProjection R M n ∘ₗ lcoordinateInclusion R M n = LinearMap.id := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  simp

/-- Projecting onto the first `n` coordinates is a left inverse to scalar
`Finsupp.coordinateInclusion n`. -/
@[simp, grind =]
theorem coordinateProjection_comp_coordinateInclusion (n : ℕ) :
    coordinateProjection R R n ∘ₗ coordinateInclusion n = LinearMap.id := by
  rw [← lcoordinateInclusion_self, coordinateProjection_comp_lcoordinateInclusion]

/-- Pointwise left-inverse identity
`coordinateProjection R M n (lcoordinateInclusion R M n v) = v`. -/
theorem leftInverse_coordinateProjection_lcoordinateInclusion (n : ℕ) :
    Function.LeftInverse (coordinateProjection R M n) (lcoordinateInclusion R M n) :=
  LinearMap.congr_fun (coordinateProjection_comp_lcoordinateInclusion (R := R) (M := M) n)

/-- `PaperLib.Finsupp.coordinateProjection R M n` is surjective for every `n : ℕ`. -/
theorem coordinateProjection_surjective (n : ℕ) :
    Function.Surjective (coordinateProjection R M n) :=
  (leftInverse_coordinateProjection_lcoordinateInclusion (R := R) (M := M) n).surjective

/-- The range of `PaperLib.Finsupp.coordinateProjection R M n` is `⊤`. -/
@[simp, grind =]
theorem range_coordinateProjection (n : ℕ) :
    LinearMap.range (coordinateProjection R M n) = ⊤ :=
  LinearMap.range_eq_top.2 (coordinateProjection_surjective (R := R) (M := M) n)

/-- The kernel of `PaperLib.Finsupp.coordinateProjection R M n` consists of the finitely supported
sequences vanishing on `{0, ..., n - 1}`, i.e. supported on `Set.Ici n = {k | n ≤ k}`. -/
@[simp, grind =]
theorem ker_coordinateProjection (n : ℕ) :
    LinearMap.ker (coordinateProjection R M n) = supported M R (Set.Ici n) := by
  ext f
  simp only [LinearMap.mem_ker, funext_iff, coordinateProjection_apply, Pi.zero_apply,
    mem_supported', Set.mem_Ici, not_le]
  exact ⟨fun h k hk ↦ h ⟨k, hk⟩, fun h i ↦ h i.1 i.2⟩

/-- Applying the stage-`n` truncation endomorphism `lcoordinateInclusion R M n ∘ₗ
coordinateProjection R M n` keeps coordinates `< n` and zeroes coordinates `≥ n`. -/
theorem lcoordinateInclusion_coordinateProjection_apply (n : ℕ) (f : ℕ →₀ M) (k : ℕ) :
    lcoordinateInclusion R M n (coordinateProjection R M n f) k = if k < n then f k else 0 := by
  by_cases hk : k < n
  · simpa [hk] using lcoordinateInclusion_apply_val (coordinateProjection R M n f) ⟨k, hk⟩
  · simpa [hk] using
      lcoordinateInclusion_apply_of_le (coordinateProjection R M n f) (Nat.le_of_not_lt hk)

/-- Semigroup law for finite-stage truncation endomorphisms on `ℕ →₀ M`: composing truncations at
stages `m` and `n` yields truncation at `min m n`. -/
@[simp, grind =]
theorem lcoordinateInclusion_coordinateProjection_comp (m n : ℕ) :
    (lcoordinateInclusion R M m ∘ₗ coordinateProjection R M m) ∘ₗ
        (lcoordinateInclusion R M n ∘ₗ coordinateProjection R M n) =
      lcoordinateInclusion R M (min m n) ∘ₗ coordinateProjection R M (min m n) := by
  refine LinearMap.ext fun f ↦ _root_.Finsupp.ext fun k ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply,
    lcoordinateInclusion_coordinateProjection_apply, lt_min_iff]
  split_ifs <;> tauto

variable (R M) in
/-- Canonical `R`-linear equivalence `(Fin n → M) ≃ₗ[R] Finsupp.supported M R (Set.Iio n)` between
`n`-tuples in `M` and finitely supported sequences supported on `{0, ..., n - 1}`. -/
def lcoordinateEquivSupported (n : ℕ) :
    (Fin n → M) ≃ₗ[R] supported M R (Set.Iio n) :=
  LinearEquiv.ofLinearMap
    ((lcoordinateInclusion R M n).codRestrict (supported M R (Set.Iio n)) fun v ↦ by
      rw [← range_lcoordinateInclusion (R := R) (M := M) n]
      exact LinearMap.mem_range_self _ v)
    (coordinateProjection R M n ∘ₗ (supported M R (Set.Iio n)).subtype)
    (LinearMap.ext fun f ↦ Subtype.ext <| _root_.Finsupp.ext fun k ↦ by
      change lcoordinateInclusion R M n (coordinateProjection R M n f.1) k = f.1 k
      rw [lcoordinateInclusion_coordinateProjection_apply]
      by_cases hk : k < n
      · simp [hk]
      · simpa [hk] using ((mem_supported' R f.1).1 f.2 k hk).symm)
    (coordinateProjection_comp_lcoordinateInclusion n)

/-- Coercing `PaperLib.Finsupp.lcoordinateEquivSupported R M n v` to `ℕ →₀ M` yields
`PaperLib.Finsupp.lcoordinateInclusion R M n v`. -/
@[simp, grind =]
theorem lcoordinateEquivSupported_apply_coe {n : ℕ} (v : Fin n → M) :
    (lcoordinateEquivSupported R M n v : ℕ →₀ M) = lcoordinateInclusion R M n v := by
  exact Eq.refl ((lcoordinateEquivSupported R M n v : ℕ →₀ M))

/-- Evaluating `(PaperLib.Finsupp.lcoordinateEquivSupported R M n).symm` applies
`PaperLib.Finsupp.coordinateProjection R M n`. -/
@[simp, grind =]
theorem lcoordinateEquivSupported_symm_apply {n : ℕ} (f : supported M R (Set.Iio n)) :
    (lcoordinateEquivSupported R M n).symm f = coordinateProjection R M n f.1 := by
  exact Eq.refl ((lcoordinateEquivSupported R M n).symm f)

/-- Stage exhaustion of `ℕ →₀ M`: the ascending supremum of initial-segment submodules
`Finsupp.supported M R (Set.Iio n)` equals the whole module `⊤`. -/
@[scoped simp, scoped grind =]
theorem iSup_supported_Iio :
    (⨆ n : ℕ, supported M R (Set.Iio n)) = ⊤ := by
  have hU : (⋃ n : ℕ, Set.Iio n) = Set.univ :=
    Set.eq_univ_of_forall fun k ↦ Set.mem_iUnion.2 ⟨k + 1, Nat.lt_succ_self k⟩
  rw [← supported_iUnion, hU, supported_univ]

/-- The ascending supremum of the ranges of `PaperLib.Finsupp.lcoordinateInclusion R M n` exhausts
`ℕ →₀ M`. -/
@[simp, grind =]
theorem iSup_range_lcoordinateInclusion :
    (⨆ n : ℕ, LinearMap.range (lcoordinateInclusion R M n)) = ⊤ := by
  simp_rw [range_lcoordinateInclusion, iSup_supported_Iio]

/-- The ascending supremum of the ranges of `Finsupp.coordinateInclusion n` exhausts `ℕ →₀ R`. -/
@[scoped simp, scoped grind =]
theorem iSup_range_coordinateInclusion :
    (⨆ n : ℕ, LinearMap.range (coordinateInclusion (R := R) n)) = ⊤ := by
  simp_rw [← lcoordinateInclusion_self, iSup_range_lcoordinateInclusion]

end CoordinateStages

end Finsupp

namespace Submodule

/-- **Sharp Noetherian finite-generation criterion in `ℕ →₀ M`**: over a left Noetherian ring `R`
and a finitely generated left `R`-module `M`, an `R`-submodule `V` of `ℕ →₀ M` is finitely
generated if and only if `V ≤ Finsupp.supported M R (Set.Iio n)` for some `n : ℕ`. -/
theorem fg_iff_exists_le_supported_Iio {R M : Type*} [Ring R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {V : _root_.Submodule R (ℕ →₀ M)} :
    V.FG ↔ ∃ n : ℕ, V ≤ _root_.Finsupp.supported M R (Set.Iio n) := by
  refine ⟨_root_.Submodule.FG.exists_le_supported_Iio, ?_⟩
  rintro ⟨n, hn⟩
  have hNoethStage : IsNoetherian R (_root_.Finsupp.supported M R (Set.Iio n)) :=
    isNoetherian_of_linearEquiv (Finsupp.lcoordinateEquivSupported R M n)
  exact @_root_.Submodule.FG.of_le_of_isNoetherian R (ℕ →₀ M) _ _ _ V
    (_root_.Finsupp.supported M R (Set.Iio n)) hNoethStage hn

/-- Concrete positive witness on `ℕ →₀ ℤ`: the initial-segment submodule
`Finsupp.supported ℤ ℤ (Set.Iio 2)` is finitely generated over `ℤ`. -/
theorem fg_supported_int_Iio_two :
    (_root_.Finsupp.supported ℤ ℤ (Set.Iio 2)).FG :=
  fg_iff_exists_le_supported_Iio.2 ⟨2, le_rfl⟩

/-- Concrete negative witness on `ℕ →₀ ℤ`: the full countable free module `⊤ : Submodule ℤ (ℕ →₀ ℤ)`
is not finitely generated over `ℤ`. -/
theorem not_fg_top_finsupp_nat_int :
    ¬ (⊤ : _root_.Submodule ℤ (ℕ →₀ ℤ)).FG := by
  rw [fg_iff_exists_le_supported_Iio]
  rintro ⟨n, hn⟩
  have hmem : _root_.Finsupp.single n (1 : ℤ) ∈ _root_.Finsupp.supported ℤ ℤ (Set.Iio n) :=
    hn trivial
  have hlt : n < n :=
    (_root_.Finsupp.mem_supported ℤ _).1 hmem
      ((_root_.Finsupp.mem_support_single n n (1 : ℤ)).2 ⟨rfl, one_ne_zero⟩)
  exact lt_irrefl n hlt

end Submodule

end PaperLib

end


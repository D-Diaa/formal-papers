module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Cohomology.Spec
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Koszul Complexes, Locality, and Filtered Euler Characteristics

This module establishes the homological and Koszul-complex tools needed to relate the vanishing of
a global section of a vector bundle to an alternating sum of Euler characteristics:

1. **Finite cohomology and Euler characteristic**: `HasFiniteCohomBelow`, `HasFiniteCohom`, and
   `eulerChar` with 2-out-of-3 closure on short exact sequences, additivity, and vanishing of the
   alternating sum along any finite exact sequence.
2. **Locality on a scheme**: exactness, short exactness, monomorphisms, epimorphisms, zero maps,
   and local affine splittings of extensions by an invertible sheaf are local on open covers.
3. **Koszul complexes of global sections**: global `koszulDiff`, `exteriorContract`, and
   `koszulContract` built from sectionwise exterior-power maps; contracting-homotopy exactness
   for locally split sections; vanishing of `⋀^k E` above the rank; and vanishing of the twisted
   Koszul alternating Euler characteristic.

## Main declarations

* `HasFiniteCohomBelow`, `HasFiniteCohom`, `eulerChar`, `eulerChar_eq_add`,
  `eulerChar_exact_seq_eq_zero`: finite cohomology and additive Euler characteristics.
* `exact_iff_of_iSup_eq_top`, `mono_iff_of_iSup_eq_top`, `epi_iff_of_iSup_eq_top`,
  `shortExact_iff_of_iSup_eq_top`, `eq_zero_iff_of_iSup_eq_top`, `exists_affineOpen_splitting`:
  open-cover locality and local affine splittings of line-bundle extensions.
* `moduleKoszulDiff`, `moduleExteriorContract`, `moduleKoszulContract`, `presheafKoszulDiff`,
  `presheafExteriorContract`, `siteKoszulDiff`, `siteExteriorContract`, `siteKoszulContract`,
  `koszulDiff`, `exteriorContract`, `koszulContract`: module-, presheaf-, site-, and sheaf-level
  Koszul differentials, exterior contractions, and contracting homotopies.
* `IsLocallySplitSection`, `isZero_exteriorPower_of_rank_lt`, `exact_tensorLeft_koszulDiff`,
  `eulerChar_koszul_eq_zero`: exactness of the twisted Koszul complex for a locally split section
  and vanishing of its alternating Euler characteristic.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherModuli.KoszulComplex

open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped BigOperators

universe u

noncomputable section

/-! ### Section 1: Finite cohomology and Euler characteristics -/

section EulerChar

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- `HasFiniteCohomBelow k X N M` means `H^i(X, M)` is finite-dimensional over `k` for `i < N`
and vanishes (`Subsingleton`) for `i ≥ N`. -/
def HasFiniteCohomBelow (N : ℕ) (M : X.Modules) : Prop :=
  (∀ i < N, FiniteDimensional k (Cohomology M i)) ∧ (∀ i ≥ N, Subsingleton (Cohomology M i))
/-- Definitional unfolding of `HasFiniteCohomBelow`. -/
lemma hasFiniteCohomBelow_def (N : ℕ) (M : X.Modules) :
    HasFiniteCohomBelow k X N M =
      ((∀ i < N, FiniteDimensional k (Cohomology M i)) ∧
        (∀ i ≥ N, Subsingleton (Cohomology M i))) := rfl
/-- Characterization of `HasFiniteCohomBelow`. -/
lemma hasFiniteCohomBelow_iff (N : ℕ) (M : X.Modules) :
    HasFiniteCohomBelow k X N M ↔
      (∀ i < N, FiniteDimensional k (Cohomology M i)) ∧
        (∀ i ≥ N, Subsingleton (Cohomology M i)) := Iff.rfl
/-- `HasFiniteCohom k X M` means `M` has finite-dimensional cohomology in all degrees, vanishing
above some degree. -/
def HasFiniteCohom (M : X.Modules) : Prop :=
  ∃ N : ℕ, HasFiniteCohomBelow k X N M
/-- Definitional unfolding of `HasFiniteCohom`. -/
lemma hasFiniteCohom_def (M : X.Modules) :
    HasFiniteCohom k X M = ∃ N : ℕ, HasFiniteCohomBelow k X N M := rfl
/-- Characterization of `HasFiniteCohom` as `HasFiniteCohomBelow` for some cutoff degree `N`. -/
lemma hasFiniteCohom_iff (M : X.Modules) :
    HasFiniteCohom k X M ↔ ∃ N : ℕ, HasFiniteCohomBelow k X N M := Iff.rfl
/-- The Euler characteristic of a sheaf of modules on a scheme over `k`, computed as
`eulerCharBelow k X M N` for any degree `N` above which cohomology vanishes. -/
def eulerChar (M : X.Modules) : ℤ := by
  classical
  exact if h : HasFiniteCohom k X M then eulerCharBelow k X M h.choose else 0

variable {X}

private lemma finiteDimensional_of_subsingleton {V : Type*} [AddCommGroup V] [Module k V]
    (hV : Subsingleton V) : FiniteDimensional k V :=
  let : Finite V := Finite.of_subsingleton; Module.Finite.of_finite
/-- A sheaf with finite cohomology below `N` has finite-dimensional cohomology in every degree. -/
lemma HasFiniteCohomBelow.finiteDimensional {N : ℕ} {M : X.Modules}
    (hM : HasFiniteCohomBelow k X N M) (i : ℕ) : FiniteDimensional k (Cohomology M i) :=
  if hi : i < N then hM.1 i hi
  else finiteDimensional_of_subsingleton k (hM.2 i (Nat.le_of_not_lt hi))
/-- `HasFiniteCohomBelow` is monotone in the vanishing degree bound `N`. -/
lemma HasFiniteCohomBelow.mono {N₁ N₂ : ℕ} {M : X.Modules} (h12 : N₁ ≤ N₂)
    (hM : HasFiniteCohomBelow k X N₁ M) : HasFiniteCohomBelow k X N₂ M :=
  ⟨fun i _ ↦ hM.finiteDimensional k i, fun i hi ↦ hM.2 i (le_trans h12 hi)⟩
/-- `eulerCharBelow` is independent of the cutoff `N₂ ≥ N₁` once cohomology vanishes from `N₁`. -/
lemma eulerCharBelow_eq_of_le {N₁ N₂ : ℕ} {M : X.Modules} (h12 : N₁ ≤ N₂)
    (hM : ∀ i ≥ N₁, Subsingleton (Cohomology M i)) :
    eulerCharBelow k X M N₂ = eulerCharBelow k X M N₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, eulerCharBelow_succ, ih (Nat.le_add_right N₁ d)]
    have : Subsingleton (Cohomology M (N₁ + d)) := hM (N₁ + d) (Nat.le_add_right N₁ d)
    rw [Module.finrank_zero_of_subsingleton]; simp
/-- If `M` has finite cohomology below `N`, then `eulerChar k X M = eulerCharBelow k X M N`. -/
lemma eulerChar_eq_eulerCharBelow {N : ℕ} {M : X.Modules}
    (hM : HasFiniteCohomBelow k X N M) :
    eulerChar k X M = eulerCharBelow k X M N := by
  classical
  have h : HasFiniteCohom k X M := ⟨N, hM⟩
  simp only [eulerChar, h, ↓reduceDIte]
  exact (eulerCharBelow_eq_of_le k (le_max_right N h.choose) h.choose_spec.2).symm.trans
    (eulerCharBelow_eq_of_le k (le_max_left N h.choose) hM.2)
/-- `HasFiniteCohomBelow` is invariant under isomorphism of `𝒪_X`-modules. -/
lemma hasFiniteCohomBelow_congr {N : ℕ} {M₁ M₂ : X.Modules} (e : M₁ ≅ M₂) :
    HasFiniteCohomBelow k X N M₁ ↔ HasFiniteCohomBelow k X N M₂ := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ (finiteDimensional_cohomology_congr k e i).1 (h.1 i hi), fun i hi ↦
      let := h.2 i hi; (cohomologyBaseLinearEquivOfIso k e i).symm.toEquiv.subsingleton⟩,
    fun h ↦ ⟨fun i hi ↦ (finiteDimensional_cohomology_congr k e i).2 (h.1 i hi), fun i hi ↦
      let := h.2 i hi; (cohomologyBaseLinearEquivOfIso k e i).toEquiv.subsingleton⟩⟩
/-- `HasFiniteCohom` is invariant under isomorphism of `𝒪_X`-modules. -/
lemma hasFiniteCohom_congr {M₁ M₂ : X.Modules} (e : M₁ ≅ M₂) :
    HasFiniteCohom k X M₁ ↔ HasFiniteCohom k X M₂ :=
  exists_congr fun _ ↦ hasFiniteCohomBelow_congr k e
/-- Positive witness: `𝒪_{Spec k}` has finite cohomology below `1` over `k`. -/
lemma hasFiniteCohomBelow_spec_trivial :
    HasFiniteCohomBelow k (Spec (.of k)) 1 (InvertibleSheaf.trivial (Spec (.of k))).obj :=
  ⟨fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact (cohomologyZeroTrivialSpecLinearEquiv k (.of k)).symm.finiteDimensional,
    fun i hi ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_comm]; exact subsingleton_cohomology_succ_of_isAffine _ j⟩
/-- Positive witness: `𝒪_{Spec k}` has finite cohomology over `k`. -/
lemma hasFiniteCohom_spec_trivial :
    HasFiniteCohom k (Spec (.of k)) (InvertibleSheaf.trivial (Spec (.of k))).obj :=
  ⟨1, hasFiniteCohomBelow_spec_trivial k⟩
/-- Negative witness: `𝒪_{Spec k[X]}` does not have finite cohomology over `k`. -/
lemma not_hasFiniteCohom_spec_polynomial :
    ¬ HasFiniteCohom k (Spec (.of (Polynomial k)))
        (InvertibleSheaf.trivial (Spec (.of (Polynomial k)))).obj := by
  rintro ⟨N, hN⟩
  have := hN.finiteDimensional k 0
  exact Polynomial.not_finite
    (cohomologyZeroTrivialSpecLinearEquiv k (.of (Polynomial k))).finiteDimensional

/-- Isomorphic `𝒪_X`-modules have equal Euler characteristics. -/
lemma eulerChar_congr {M₁ M₂ : X.Modules} (e : M₁ ≅ M₂) :
    eulerChar k X M₁ = eulerChar k X M₂ := by
  classical
  by_cases h₁ : HasFiniteCohom k X M₁
  · obtain ⟨N, hN⟩ := h₁
    rw [eulerChar_eq_eulerCharBelow k hN,
      eulerChar_eq_eulerCharBelow k ((hasFiniteCohomBelow_congr k e).1 hN),
      eulerCharBelow_congr k e N]
  · have h₂ : ¬ HasFiniteCohom k X M₂ := fun h ↦ h₁ ((hasFiniteCohom_congr k e).2 h)
    simp only [eulerChar, h₁, h₂, ↓reduceDIte]
/-- A zero `𝒪_X`-module has subsingleton cohomology in every degree. -/
lemma subsingleton_cohomology_of_isZero {M : X.Modules} (hM : IsZero M) (i : ℕ) :
    Subsingleton (Cohomology M i) :=
  let h1 : (𝟙 ((cohomologyFunctor X i).obj M)) = 0 :=
    ((cohomologyFunctor X i).map_isZero hM).eq_of_src _ _
  ⟨fun a b ↦ (ConcreteCategory.congr_hom h1 a).trans (ConcreteCategory.congr_hom h1 b).symm⟩
/-- A zero `𝒪_X`-module satisfies `HasFiniteCohomBelow` for every degree bound `N`. -/
lemma hasFiniteCohomBelow_of_isZero {M : X.Modules} (hM : IsZero M) (N : ℕ) :
    HasFiniteCohomBelow k X N M :=
  ⟨fun i _ ↦ finiteDimensional_of_subsingleton k (subsingleton_cohomology_of_isZero hM i),
    fun i _ ↦ subsingleton_cohomology_of_isZero hM i⟩
/-- A zero `𝒪_X`-module has finite cohomology. -/
lemma hasFiniteCohom_of_isZero {M : X.Modules} (hM : IsZero M) : HasFiniteCohom k X M :=
  ⟨0, hasFiniteCohomBelow_of_isZero k hM 0⟩
/-- A zero `𝒪_X`-module has Euler characteristic zero. -/
lemma eulerChar_of_isZero {M : X.Modules} (hM : IsZero M) : eulerChar k X M = 0 := by
  rw [eulerChar_eq_eulerCharBelow k (hasFiniteCohomBelow_of_isZero k hM 0), eulerCharBelow_zero]
/-- In a short exact sequence, `HasFiniteCohomBelow` on `X₁` and `X₃` implies it on `X₂`. -/
lemma hasFiniteCohomBelow_of_shortExact_mid {N : ℕ} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₁ : HasFiniteCohomBelow k X N S.X₁)
    (h₃ : HasFiniteCohomBelow k X N S.X₃) : HasFiniteCohomBelow k X N S.X₂ :=
  ⟨fun i hi ↦ let := h₁.1 i hi; let := h₃.1 i hi; finiteDimensional_cohomology_X₂ k X hS i,
    fun i hi ↦ subsingleton_cohomology_X₂ hS i (h₁.2 i hi) (h₃.2 i hi)⟩
/-- In a short exact sequence, `HasFiniteCohomBelow` on `X₁` and `X₂` implies it on `X₃`. -/
lemma hasFiniteCohomBelow_of_shortExact_right {N : ℕ} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₁ : HasFiniteCohomBelow k X N S.X₁)
    (h₂ : HasFiniteCohomBelow k X N S.X₂) : HasFiniteCohomBelow k X N S.X₃ :=
  ⟨fun i hi ↦ let := h₂.1 i hi; let := h₁.finiteDimensional k (i + 1)
    TauCeti.finiteDimensional_of_exact
      (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k X hS i),
    fun i hi ↦ subsingleton_cohomology_X₃ hS i (i + 1) rfl (h₂.2 i hi) (h₁.2 (i + 1) (by omega))⟩
/-- Short exactness transfers `HasFiniteCohomBelow` at `N` from `X₂`, `X₃` to `N + 1` on `X₁`. -/
lemma hasFiniteCohomBelow_of_shortExact_left {N : ℕ} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (h₂ : HasFiniteCohomBelow k X N S.X₂)
    (h₃ : HasFiniteCohomBelow k X N S.X₃) : HasFiniteCohomBelow k X (N + 1) S.X₁ := by
  refine ⟨fun i _ ↦ ?_, fun i hi ↦ ?_⟩
  · cases i with
    | zero =>
      let := hS.mono_f; let := h₂.finiteDimensional k 0
      exact finiteDimensional_cohomology_zero_of_mono k X S.f
    | succ j =>
      let := h₃.finiteDimensional k j; let := h₂.finiteDimensional k (j + 1)
      exact finiteDimensional_cohomology_X₁ k X hS j (j + 1) rfl
  · cases i with
    | zero => omega
    | succ j =>
      exact subsingleton_cohomology_X₁ hS j (j + 1) rfl (h₃.2 j (by omega))
        (h₂.2 (j + 1) (by omega))
/-- In a short exact sequence, finite cohomology on `X₁` and `X₃` implies it on `X₂`. -/
lemma hasFiniteCohom_of_shortExact_mid {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : HasFiniteCohom k X S.X₁) (h₃ : HasFiniteCohom k X S.X₃) : HasFiniteCohom k X S.X₂ :=
  let ⟨N₁, hN₁⟩ := h₁; let ⟨N₃, hN₃⟩ := h₃
  ⟨max N₁ N₃, hasFiniteCohomBelow_of_shortExact_mid k hS
    (hN₁.mono k (le_max_left _ _)) (hN₃.mono k (le_max_right _ _))⟩
/-- In a short exact sequence, finite cohomology on `X₁` and `X₂` implies it on `X₃`. -/
lemma hasFiniteCohom_of_shortExact_right {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : HasFiniteCohom k X S.X₁) (h₂ : HasFiniteCohom k X S.X₂) : HasFiniteCohom k X S.X₃ :=
  let ⟨N₁, hN₁⟩ := h₁; let ⟨N₂, hN₂⟩ := h₂
  ⟨max N₁ N₂, hasFiniteCohomBelow_of_shortExact_right k hS
    (hN₁.mono k (le_max_left _ _)) (hN₂.mono k (le_max_right _ _))⟩

/-- In a short exact sequence, finite cohomology on `X₂` and `X₃` implies it on `X₁`. -/
lemma hasFiniteCohom_of_shortExact_left {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₂ : HasFiniteCohom k X S.X₂) (h₃ : HasFiniteCohom k X S.X₃) : HasFiniteCohom k X S.X₁ :=
  let ⟨N₂, hN₂⟩ := h₂; let ⟨N₃, hN₃⟩ := h₃
  ⟨max N₂ N₃ + 1, hasFiniteCohomBelow_of_shortExact_left k hS
    (hN₂.mono k (le_max_left _ _)) (hN₃.mono k (le_max_right _ _))⟩
/-- The Euler characteristic is additive on short exact sequences with finite cohomology. -/
lemma eulerChar_eq_add {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : HasFiniteCohom k X S.X₁) (h₂ : HasFiniteCohom k X S.X₂)
    (h₃ : HasFiniteCohom k X S.X₃) :
    eulerChar k X S.X₂ = eulerChar k X S.X₁ + eulerChar k X S.X₃ := by
  obtain ⟨N₁, hN₁⟩ := h₁; obtain ⟨N₂, hN₂⟩ := h₂; obtain ⟨N₃, hN₃⟩ := h₃
  let N := max N₁ (max N₂ N₃)
  have h1 : HasFiniteCohomBelow k X N S.X₁ := hN₁.mono k (le_max_left _ _)
  have h2 : HasFiniteCohomBelow k X N S.X₂ :=
    hN₂.mono k (le_trans (le_max_left _ _) (le_max_right _ _))
  have h3 : HasFiniteCohomBelow k X N S.X₃ :=
    hN₃.mono k (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [eulerChar_eq_eulerCharBelow k h2, eulerChar_eq_eulerCharBelow k h1,
    eulerChar_eq_eulerCharBelow k h3]
  exact eulerCharBelow_eq_add k hS N (fun i hi _ ↦ h1.1 i hi) (fun i hi ↦ h2.1 i hi) (h1.2 N le_rfl)
/-- Finite cohomology is closed under binary biproducts. -/
lemma hasFiniteCohom_biprod {M₁ M₂ : X.Modules}
    (h₁ : HasFiniteCohom k X M₁) (h₂ : HasFiniteCohom k X M₂) : HasFiniteCohom k X (M₁ ⊞ M₂) :=
  hasFiniteCohom_of_shortExact_mid k (ShortComplex.Splitting.ofHasBinaryBiproduct M₁ M₂).shortExact
    h₁ h₂
/-- The Euler characteristic is additive on binary biproducts with finite cohomology. -/
lemma eulerChar_biprod {M₁ M₂ : X.Modules}
    (h₁ : HasFiniteCohom k X M₁) (h₂ : HasFiniteCohom k X M₂) :
    eulerChar k X (M₁ ⊞ M₂) = eulerChar k X M₁ + eulerChar k X M₂ :=
  eulerChar_eq_add k (ShortComplex.Splitting.ofHasBinaryBiproduct M₁ M₂).shortExact
    h₁ (hasFiniteCohom_biprod k h₁ h₂) h₂

/-- Telescoping alternating sum of Euler characteristics along a finite exact sequence
`0 → F 0 → F 1 → ... → F n → 0`. -/
lemma eulerChar_exact_seq_eq_zero {n : ℕ} (F : ℕ → X.Modules) (d : ∀ i, F i ⟶ F (i + 1))
    (hd : ∀ i, d i ≫ d (i + 1) = 0) (hmono : Mono (d 0))
    (hex : ∀ i, i + 1 ≤ n → (ShortComplex.mk (d i) (d (i + 1)) (hd i)).Exact)
    (hzero : IsZero (F (n + 1))) (hfin : ∀ i ≤ n, HasFiniteCohom k X (F i)) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * eulerChar k X (F i) = 0 := by
  suffices h : ∀ m ≤ n, HasFiniteCohom k X (image (d m)) ∧
      ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * eulerChar k X (F i) =
        (-1 : ℤ) ^ m * eulerChar k X (image (d m)) by
    obtain ⟨_, hsum⟩ := h n le_rfl
    have hzero_im : IsZero (image (d n)) :=
      Limits.IsZero.of_mono_eq_zero (image.ι (d n)) (hzero.eq_of_tgt _ _)
    rw [hsum, eulerChar_of_isZero k hzero_im, mul_zero]
  intro m hm
  induction m with
  | zero =>
    have : Mono (factorThruImage (d 0)) := mono_of_mono_fac (image.fac (d 0))
    have : IsIso (factorThruImage (d 0)) := isIso_of_mono_of_epi _
    have h0 : F 0 ≅ image (d 0) := asIso (factorThruImage (d 0))
    refine ⟨(hasFiniteCohom_congr k h0).1 (hfin 0 (Nat.zero_le _)), ?_⟩
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, one_mul]
    exact eulerChar_congr k h0
  | succ m ih =>
    obtain ⟨hfin_im, hsum⟩ := ih (Nat.le_of_succ_le hm)
    have hcomp : image.ι (d m) ≫ d (m + 1) = 0 := by
      rw [← cancel_epi (factorThruImage (d m)), image.fac_assoc, hd m, comp_zero]
    let S_im : ShortComplex X.Modules := ShortComplex.mk (image.ι (d m)) (d (m + 1)) hcomp
    have hS_im_ex : S_im.Exact :=
      (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
        (⟨factorThruImage (d m), 𝟙 _, 𝟙 _, by simp [S_im], by simp [S_im]⟩ :
          ShortComplex.mk (d m) (d (m + 1)) (hd m) ⟶ S_im)).1 (hex m hm)
    have hSE : (ShortComplex.mk (image.ι (d m)) (factorThruImage (d (m + 1)))
        (comp_factorThruImage_eq_zero hcomp)).ShortExact := hS_im_ex.shortExact_factorThruImage
    have hfin_next : HasFiniteCohom k X (image (d (m + 1))) :=
      hasFiniteCohom_of_shortExact_right k hSE hfin_im (hfin (m + 1) hm)
    have hadd : eulerChar k X (F (m + 1)) =
        eulerChar k X (image (d m)) + eulerChar k X (image (d (m + 1))) :=
      eulerChar_eq_add k hSE hfin_im (hfin (m + 1) hm) hfin_next
    exact ⟨hfin_next, by rw [Finset.sum_range_succ, hsum, hadd]; ring⟩

end EulerChar

/-! ### Section 2: Locality on open covers and local affine splittings -/

section Locality

variable {X : Scheme.{u}}

private instance restrictFunctor_preservesFiniteLimits {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] : PreservesFiniteLimits (restrictFunctor f) := inferInstance

private instance restrictFunctor_preservesFiniteColimits {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] : PreservesFiniteColimits (restrictFunctor f) :=
  have := (restrictAdjunction f).leftAdjoint_preservesColimits
  PreservesColimits.preservesFiniteColimits (restrictFunctor f)

private instance restrictFunctor_preservesHomology {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] : (restrictFunctor f).PreservesHomology := {}

/-- Exactness of a short complex of `𝒪_X`-modules is local on any open cover. -/
lemma exact_iff_of_iSup_eq_top {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (S : ShortComplex X.Modules) :
    S.Exact ↔ ∀ i, (S.map (restrictFunctor (U i).ι)).Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, isZero_iff_of_iSup_eq_top U hU]
  refine forall_congr' fun i ↦ ?_
  rw [ShortComplex.exact_iff_isZero_homology]
  exact ⟨fun h ↦ h.of_iso (S.mapHomologyIso (restrictFunctor (U i).ι)),
    fun h ↦ h.of_iso (S.mapHomologyIso (restrictFunctor (U i).ι)).symm⟩

/-- Being a monomorphism of `𝒪_X`-modules is local on any open cover. -/
lemma mono_iff_of_iSup_eq_top {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    {M N : X.Modules} (f : M ⟶ N) :
    Mono f ↔ ∀ i, Mono ((restrictFunctor (U i).ι).map f) := by
  have h1 : Mono f ↔ IsZero (kernel f) :=
    ⟨fun _ ↦ Limits.isZero_kernel_of_mono f, fun h ↦ Abelian.mono_of_kernel_ι_eq_zero f
      (h.eq_of_src _ _)⟩
  rw [h1, isZero_iff_of_iSup_eq_top U hU]
  refine forall_congr' fun i ↦ ?_
  have e : (restrictFunctor (U i).ι).obj (kernel f) ≅ kernel ((restrictFunctor (U i).ι).map f) :=
    PreservesKernel.iso (restrictFunctor (U i).ι) f
  exact ⟨fun h ↦ Abelian.mono_of_kernel_ι_eq_zero _ ((h.of_iso e.symm).eq_of_src _ _),
    fun _ ↦ (Limits.isZero_kernel_of_mono _).of_iso e⟩

/-- Being an epimorphism of `𝒪_X`-modules is local on any open cover. -/
lemma epi_iff_of_iSup_eq_top {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    {M N : X.Modules} (f : M ⟶ N) :
    Epi f ↔ ∀ i, Epi ((restrictFunctor (U i).ι).map f) := by
  have h1 : Epi f ↔ IsZero (cokernel f) :=
    ⟨fun _ ↦ Limits.isZero_cokernel_of_epi f, fun h ↦ Abelian.epi_of_cokernel_π_eq_zero f
      (h.eq_of_tgt _ _)⟩
  rw [h1, isZero_iff_of_iSup_eq_top U hU]
  refine forall_congr' fun i ↦ ?_
  have e : (restrictFunctor (U i).ι).obj (cokernel f) ≅
      cokernel ((restrictFunctor (U i).ι).map f) :=
    PreservesCokernel.iso (restrictFunctor (U i).ι) f
  exact ⟨fun h ↦ Abelian.epi_of_cokernel_π_eq_zero _ ((h.of_iso e.symm).eq_of_tgt _ _),
    fun _ ↦ (Limits.isZero_cokernel_of_epi _).of_iso e⟩

/-- Short exactness of a short complex of `𝒪_X`-modules is local on any open cover. -/
lemma shortExact_iff_of_iSup_eq_top {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (S : ShortComplex X.Modules) :
    S.ShortExact ↔ ∀ i, (S.map (restrictFunctor (U i).ι)).ShortExact :=
  ⟨fun hS i ↦ hS.map_of_exact (restrictFunctor (U i).ι), fun h ↦
    ShortComplex.ShortExact.mk' ((exact_iff_of_iSup_eq_top U hU S).2 fun i ↦ (h i).exact)
      ((mono_iff_of_iSup_eq_top U hU S.f).2 fun i ↦ (h i).mono_f)
      ((epi_iff_of_iSup_eq_top U hU S.g).2 fun i ↦ (h i).epi_g)⟩

/-- Vanishing of a morphism of `𝒪_X`-modules is local on any open cover. -/
lemma eq_zero_iff_of_iSup_eq_top {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    {M N : X.Modules} (f : M ⟶ N) :
    f = 0 ↔ ∀ i, (restrictFunctor (U i).ι).map f = 0 := by
  constructor
  · rintro rfl i; exact Functor.map_zero (restrictFunctor (U i).ι) _ _
  · intro h
    have hzero_im : IsZero (image f) := by
      rw [isZero_iff_of_iSup_eq_top U hU]; intro i
      have : Epi ((restrictFunctor (U i).ι).map (factorThruImage f)) :=
        (restrictFunctor (U i).ι).map_epi (factorThruImage f)
      have : Mono ((restrictFunctor (U i).ι).map (image.ι f)) :=
        (restrictFunctor (U i).ι).map_mono (image.ι f)
      have hcomp : (restrictFunctor (U i).ι).map (factorThruImage f) ≫
          (restrictFunctor (U i).ι).map (image.ι f) = 0 := by
        rw [← (restrictFunctor (U i).ι).map_comp, image.fac, h i]
      exact Limits.IsZero.of_mono_eq_zero _ ((cancel_epi _).1 (by rw [hcomp, comp_zero]))
    rw [← image.fac f, hzero_im.eq_of_src (image.ι f) 0, comp_zero]

/-- Around every point `x : X`, a short exact sequence `0 → A → B → L → 0` of quasicoherent
sheaves with `L` invertible admits an affine open neighborhood `U` of `x` on which `L|_U ≅ 𝒪_U`
and the sequence splits. -/
lemma exists_affineOpen_splitting {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U),
      Nonempty (S.X₃.restrict U.ι ≅ 𝟙_ (U : Scheme).Modules) ∧
      Nonempty (ShortComplex.Splitting (S.map (restrictFunctor U.ι))) := by
  obtain ⟨ι, W, hW, he⟩ :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mp hL
  obtain ⟨i, hxi⟩ := hW.exists_mem x
  obtain ⟨_, ⟨U₀, hU, rfl⟩, hxU, hUW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxi (W i).isOpen
  let U : X.Opens := U₀; have hle : U ≤ W i := hUW
  let j : (U : Scheme) ⟶ (W i : Scheme) := X.homOfLE hle
  let eW : 𝟙_ (W i : Scheme).Modules ≅ S.X₃.restrict (W i).ι := (he i).some
  let eU : S.X₃.restrict U.ι ≅ 𝟙_ (U : Scheme).Modules :=
    ((restrictFunctorCongr (X.homOfLE_ι hle)).symm.app S.X₃ ≪≫
      (restrictFunctorComp j (W i).ι).app S.X₃ ≪≫
      (restrictFunctor j).mapIso eW.symm ≪≫ restrictUnitIso j)
  have : S.X₃.IsQuasicoherent :=
    let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj ⟨S.X₃, hL⟩
    inferInstanceAs E.obj.IsQuasicoherent
  have : Epi S.g := hS.epi_g
  let genU : Γ(S.X₃.restrict U.ι, ⊤) := (S.X₃.restrict U.ι).unitHomEquivTop eU.inv
  have hUtop : U.ι ''ᵁ (⊤ : (U : Scheme).Opens) = U := by simp
  let genX : Γ(S.X₃, U) :=
    S.X₃.presheaf.map (homOfLE hUtop.ge).op ((S.X₃.restrictAppIso U.ι ⊤).hom genU)
  obtain ⟨bX, hbX⟩ := Hom.app_surjective_of_epi_of_isAffineOpen S.g U hU genX
  let bU : Γ(S.X₂.restrict U.ι, ⊤) :=
    (S.X₂.restrictAppIso U.ι ⊤).inv (S.X₂.presheaf.map (homOfLE hUtop.le).op bX)
  let bMap : 𝟙_ (U : Scheme).Modules ⟶ S.X₂.restrict U.ι :=
    (S.X₂.restrict U.ι).unitHomEquivTop.symm bU
  let secU : S.X₃.restrict U.ι ⟶ S.X₂.restrict U.ι := eU.hom ≫ bMap
  have hsec : secU ≫ (restrictFunctor U.ι).map S.g = 𝟙 (S.X₃.restrict U.ι) := by
    rw [← cancel_epi eU.inv, Category.comp_id, ← Category.assoc, Iso.inv_hom_id_assoc eU bMap]
    apply (S.X₃.restrict U.ι).unitHomEquivTop.injective
    change (S.X₃.restrict U.ι).unitHomEquivTop
        ((S.X₂.restrict U.ι).unitHomEquivTop.symm bU ≫ (restrictFunctor U.ι).map S.g) =
      (S.X₃.restrict U.ι).unitHomEquivTop eU.inv
    rw [unitHomEquivTop_comp, Equiv.apply_symm_apply]
    change (S.X₃.restrictAppIso U.ι ⊤).inv
      (S.g.app (U.ι ''ᵁ ⊤) (S.X₂.presheaf.map (homOfLE hUtop.le).op bX)) = genU
    have h1 : S.g.app (U.ι ''ᵁ ⊤) (S.X₂.presheaf.map (homOfLE hUtop.le).op bX) =
        S.X₃.presheaf.map (homOfLE hUtop.le).op (S.g.app U bX) :=
      ConcreteCategory.congr_hom (S.g.mapPresheaf.naturality (homOfLE hUtop.le).op) bX
    rw [h1, hbX]
    dsimp only [genX]
    rw [← Functor.map_comp_apply,
      Subsingleton.elim ((homOfLE hUtop.ge).op ≫ (homOfLE hUtop.le).op) (𝟙 _),
      CategoryTheory.Functor.map_id]
    exact (S.X₃.restrictAppIso U.ι ⊤).hom_inv_id_apply genU
  have hSU : (S.map (restrictFunctor U.ι)).ShortExact := hS.map_of_exact (restrictFunctor U.ι)
  exact ⟨U, hxU, hU, ⟨eU⟩,
    ⟨ShortComplex.Splitting.ofExactOfSection _ hSU.exact secU hsec hSU.mono_f⟩⟩

end Locality

/-! ### Section 3: Koszul complex and exterior contraction -/

section ModuleKoszul

variable {R : Type u} [CommRing R]

private lemma extPow_mk_update_add {M : ModuleCat.{u} R} {n : ℕ} [DecidableEq (Fin n)]
    (v : Fin n → M) (i : Fin n) (x y : M) :
    ModuleCat.exteriorPower.mk (Function.update v i (x + y)) =
      ModuleCat.exteriorPower.mk (Function.update v i x) +
        ModuleCat.exteriorPower.mk (Function.update v i y) :=
  (ModuleCat.exteriorPower.mk :
    _root_.AlternatingMap R M (M.exteriorPower n) (Fin n)).map_update_add v i x y

private lemma extPow_mk_update_smul {M : ModuleCat.{u} R} {n : ℕ} [DecidableEq (Fin n)]
    (v : Fin n → M) (i : Fin n) (r : R) (x : M) :
    ModuleCat.exteriorPower.mk (Function.update v i (r • x)) =
      r • ModuleCat.exteriorPower.mk (Function.update v i x) :=
  (ModuleCat.exteriorPower.mk :
    _root_.AlternatingMap R M (M.exteriorPower n) (Fin n)).map_update_smul v i r x

/-- The alternating map `m ↦ s ∧ m₀ ∧ ⋯ ∧ m_{k-1}` into `⋀^{k+1} M`. -/
def moduleKoszulDiffAlt {M : ModuleCat.{u} R} (s : M) (k : ℕ) :
    M.AlternatingMap (M.exteriorPower (k + 1)) k where
  toFun m := ModuleCat.exteriorPower.mk (Fin.cons s m)
  map_update_add' := @fun inst m i x y ↦ by
    cases Subsingleton.elim inst (instDecidableEqFin k)
    rw [Fin.cons_update, Fin.cons_update, Fin.cons_update]
    exact extPow_mk_update_add (Fin.cons s m) i.succ x y
  map_update_smul' := @fun inst m i r x ↦ by
    cases Subsingleton.elim inst (instDecidableEqFin k)
    rw [Fin.cons_update, Fin.cons_update]
    exact extPow_mk_update_smul (Fin.cons s m) i.succ r x
  map_eq_zero_of_eq' m i j hm hij := by
    refine ModuleCat.exteriorPower.mk.map_eq_zero_of_eq (Fin.cons s m)
      (i := i.succ) (j := j.succ) ?_ ((Fin.succ_injective _).ne hij)
    simpa using hm

/-- Left exterior multiplication by `s : M`, as a morphism `⋀^k M ⟶ ⋀^{k+1} M`. -/
def moduleKoszulDiff {M : ModuleCat.{u} R} (s : M) (k : ℕ) :
    M.exteriorPower k ⟶ M.exteriorPower (k + 1) :=
  ModuleCat.exteriorPower.desc (moduleKoszulDiffAlt s k)

/-- Evaluating `moduleKoszulDiff s k` on a generator `mk m` prepends `s`. -/
@[simp]
lemma moduleKoszulDiff_mk {M : ModuleCat.{u} R} (s : M) (k : ℕ) (m : Fin k → M) :
    moduleKoszulDiff s k (ModuleCat.exteriorPower.mk m) =
      ModuleCat.exteriorPower.mk (Fin.cons s m) :=
  ModuleCat.exteriorPower.desc_mk (moduleKoszulDiffAlt s k) m

/-- Consecutive module-level Koszul differentials compose to zero. -/
lemma moduleKoszulDiff_comp {M : ModuleCat.{u} R} (s : M) (k : ℕ) :
    moduleKoszulDiff s k ≫ moduleKoszulDiff s (k + 1) = 0 := by
  apply ModuleCat.exteriorPower.hom_ext; ext m
  change moduleKoszulDiff s (k + 1) (moduleKoszulDiff s k (ModuleCat.exteriorPower.mk m)) = 0
  rw [moduleKoszulDiff_mk, moduleKoszulDiff_mk]
  exact ModuleCat.exteriorPower.mk.map_eq_zero_of_eq (Fin.cons s (Fin.cons s m))
    (i := 0) (j := 1) (by simp) Fin.zero_ne_one

/-- Swapping `m a = m b` across `b - 1 - a` positions relates `m ∘ a.succAbove` to
`m ∘ b.succAbove` with sign `(-1)^(b - 1 - a)`. -/
private lemma mk_succAbove_eq_of_lt_of_eq {M : ModuleCat.{u} R} {k : ℕ}
    (m : Fin (k + 1) → M) {a b : Fin (k + 1)} (hab : a < b) (hm : m a = m b) :
    ModuleCat.exteriorPower.mk (m ∘ a.succAbove) =
      ((-1 : ℤ) ^ (b.val - 1 - a.val)) • ModuleCat.exteriorPower.mk (m ∘ b.succAbove) := by
  let f : ∀ (t : ℕ), t ≤ b.val - 1 - a.val → Fin k → M := fun t _ j ↦
    if h1 : j.val < a.val then m ⟨j.val, by omega⟩
    else if h2 : j.val < a.val + t then m ⟨j.val + 1, by omega⟩
    else if h3 : j.val = a.val + t then m a
    else if h4 : j.val < b.val then m ⟨j.val, by omega⟩
    else m ⟨j.val + 1, by omega⟩
  have hf0 : f 0 (Nat.zero_le _) = m ∘ b.succAbove := by
    funext j
    simp only [f, Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> first | omega | (congr 1; apply Fin.ext; simp; omega) | rfl
  have hfend : f (b.val - 1 - a.val) le_rfl = m ∘ a.succAbove := by
    funext j
    simp only [f, Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> first | omega | (congr 1; apply Fin.ext; simp; omega) |
      (rw [hm]; congr 1; apply Fin.ext; simp; omega) | rfl
  have hstep : ∀ (t : ℕ) (ht : t ≤ b.val - 1 - a.val),
      ModuleCat.exteriorPower.mk (f t ht) =
        ((-1 : ℤ) ^ t) • ModuleCat.exteriorPower.mk (f 0 (Nat.zero_le _)) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      let i₁ : Fin k := ⟨a.val + t, by omega⟩
      let i₂ : Fin k := ⟨a.val + t + 1, by omega⟩
      have hne : i₁ ≠ i₂ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
      have hswap : f (t + 1) ht = f t (by omega) ∘ Equiv.swap i₁ i₂ := by
        funext j
        by_cases hj1 : j = i₁
        · subst hj1; simp only [Function.comp_apply, Equiv.swap_apply_left, f, i₁, i₂]
          split_ifs <;> first | omega | rfl
        · by_cases hj2 : j = i₂
          · subst hj2; simp only [Function.comp_apply, Equiv.swap_apply_right, f, i₁, i₂]
            split_ifs <;> first | omega | rfl
          · have hj1v : j.val ≠ a.val + t := fun h ↦ hj1 (Fin.ext h)
            have hj2v : j.val ≠ a.val + t + 1 := fun h ↦ hj2 (Fin.ext h)
            simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hj1 hj2, f]
            split_ifs <;> first | omega | rfl
      have hmkswap : ModuleCat.exteriorPower.mk (f (t + 1) ht) =
          -ModuleCat.exteriorPower.mk (f t (by omega)) := by
        rw [hswap]
        exact AlternatingMap.map_swap (g := (ModuleCat.exteriorPower.mk :
          _root_.AlternatingMap R M (M.exteriorPower k) (Fin k))) (v := f t (by omega)) hne
      rw [hmkswap, ih (by omega), pow_succ, mul_neg_one, neg_zsmul]
  rw [← hfend, hstep _ le_rfl, hf0]

/-- The alternating contraction map `m ↦ ∑ i, (-1)^i (m_0 ∧ ⋯ ∧ m̂_i ∧ ⋯ ∧ m_k) ⊗ g(m_i)`. -/
def moduleExteriorContractAlt {M N : ModuleCat.{u} R} (g : M ⟶ N) (k : ℕ) :
    M.AlternatingMap (M.exteriorPower k ⊗ N) (k + 1) where
  toFun m := ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) •
    (ModuleCat.exteriorPower.mk (m ∘ i.succAbove) ⊗ₜ[R] g (m i))
  map_update_add' := @fun inst m j x y ↦ by
    cases Subsingleton.elim inst (instDecidableEqFin (k + 1))
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_add]; congr 1; by_cases hij : i = j
    · subst hij
      have hcomp (z : M) : Function.update m i z ∘ i.succAbove = m ∘ i.succAbove :=
        funext fun t ↦ Function.update_of_ne (Fin.succAbove_ne i t) _ _
      rw [hcomp (x + y), hcomp x, hcomp y, Function.update_self, Function.update_self,
        Function.update_self, map_add, TensorProduct.tmul_add]
    · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
      have hup (z : M) : Function.update m j z ∘ i.succAbove =
          Function.update (m ∘ i.succAbove) t z := by
        funext u; by_cases hu : u = t
        · subst hu; simp [ht]
        · rw [← ht]; simp [hu, Fin.succAbove_right_injective.ne hu]
      rw [hup (x + y), hup x, hup y, Function.update_of_ne hij, Function.update_of_ne hij,
        Function.update_of_ne hij, extPow_mk_update_add, TensorProduct.add_tmul]
  map_update_smul' := @fun inst m j r x ↦ by
    cases Subsingleton.elim inst (instDecidableEqFin (k + 1))
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm]; congr 1; by_cases hij : i = j
    · subst hij
      have hcomp (z : M) : Function.update m i z ∘ i.succAbove = m ∘ i.succAbove :=
        funext fun t ↦ Function.update_of_ne (Fin.succAbove_ne i t) _ _
      rw [hcomp (r • x), hcomp x, Function.update_self, Function.update_self, _root_.map_smul,
        TensorProduct.tmul_smul, RingHom.id_apply]
    · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
      have hup (z : M) : Function.update m j z ∘ i.succAbove =
          Function.update (m ∘ i.succAbove) t z := by
        funext u; by_cases hu : u = t
        · subst hu; simp [ht]
        · rw [← ht]; simp [hu, Fin.succAbove_right_injective.ne hu]
      rw [hup (r • x), hup x, Function.update_of_ne hij, Function.update_of_ne hij,
        extPow_mk_update_smul, TensorProduct.smul_tmul', RingHom.id_apply]
  map_eq_zero_of_eq' m a b hm hab := by
    wlog hlt : a < b generalizing a b
    · exact this b a hm.symm hab.symm (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)
    have hzero : ∀ i : Fin (k + 1), i ∉ ({a, b} : Finset (Fin (k + 1))) →
        ((-1 : ℤ) ^ (i : ℕ)) •
          (ModuleCat.exteriorPower.mk (m ∘ i.succAbove) ⊗ₜ[R] g (m i)) = 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq (Ne.symm hi.1)
      obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq (Ne.symm hi.2)
      have hne' : a' ≠ b' := fun h ↦ hab (by rw [← ha', ← hb', h])
      have hmk : ModuleCat.exteriorPower.mk (m ∘ i.succAbove) = 0 :=
        ModuleCat.exteriorPower.mk.map_eq_zero_of_eq _ (i := a') (j := b')
          (by simp [ha', hb', hm]) hne'
      rw [hmk, TensorProduct.zero_tmul, smul_zero]
    have hz (z : ℤ) (x : M.exteriorPower k) : (z • x) ⊗ₜ[R] g (m b) = z • (x ⊗ₜ[R] g (m b)) :=
      map_zsmul ((TensorProduct.mk R (M.exteriorPower k) N).flip (g (m b))) z x
    rw [← Finset.sum_subset (Finset.subset_univ {a, b}) (fun i _ hi ↦ hzero i hi),
      Finset.sum_pair hab, hm, mk_succAbove_eq_of_lt_of_eq m hlt hm, hz, smul_smul, ← add_smul]
    have hsign : (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ (b.val - 1 - a.val) + (-1 : ℤ) ^ b.val = 0 := by
      have hb : b.val = (b.val - 1) + 1 := by omega
      rw [← pow_add, show a.val + (b.val - 1 - a.val) = b.val - 1 by omega]
      conv_lhs => rhs; rw [hb, pow_succ]
      ring
    rw [hsign, zero_smul]

/-- Exterior contraction `⋀^{k+1} M ⟶ ⋀^k M ⊗ N` along a morphism `g : M ⟶ N`. -/
def moduleExteriorContract {M N : ModuleCat.{u} R} (g : M ⟶ N) (k : ℕ) :
    M.exteriorPower (k + 1) ⟶ M.exteriorPower k ⊗ N :=
  ModuleCat.exteriorPower.desc (moduleExteriorContractAlt g k)

/-- Evaluating `moduleExteriorContract g k` on `mk m` gives the alternating contraction sum. -/
@[simp]
lemma moduleExteriorContract_mk {M N : ModuleCat.{u} R} (g : M ⟶ N) (k : ℕ)
    (m : Fin (k + 1) → M) :
    moduleExteriorContract g k (ModuleCat.exteriorPower.mk m) =
      ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) •
        (ModuleCat.exteriorPower.mk (m ∘ i.succAbove) ⊗ₜ[R] g (m i)) :=
  ModuleCat.exteriorPower.desc_mk (moduleExteriorContractAlt g k) m

/-- Contracting homotopy `⋀^{k+1} M ⟶ ⋀^k M` induced by a linear functional `r : M ⟶ R`. -/
def moduleKoszulContract {M : ModuleCat.{u} R} (r : M ⟶ 𝟙_ (ModuleCat.{u} R)) (k : ℕ) :
    M.exteriorPower (k + 1) ⟶ M.exteriorPower k :=
  moduleExteriorContract r k ≫ (ρ_ (M.exteriorPower k)).hom

/-- Evaluating `moduleKoszulContract r k` on `mk m` gives the alternating contraction sum. -/
lemma moduleKoszulContract_mk {M : ModuleCat.{u} R} (r : M ⟶ 𝟙_ (ModuleCat.{u} R)) (k : ℕ)
    (m : Fin (k + 1) → M) :
    moduleKoszulContract r k (ModuleCat.exteriorPower.mk m) =
      ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) •
        ((r (m i) : R) • ModuleCat.exteriorPower.mk (m ∘ i.succAbove)) := by
  simp only [moduleKoszulContract, ModuleCat.comp_apply, moduleExteriorContract_mk, map_sum,
    map_zsmul]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- When `r s = 1`, `moduleKoszulContract r 0` is a left inverse to `moduleKoszulDiff s 0`. -/
lemma moduleKoszulDiff_comp_contract_zero {M : ModuleCat.{u} R} (s : M)
    (r : M ⟶ 𝟙_ (ModuleCat.{u} R)) (hsr : r s = (1 : R)) :
    moduleKoszulDiff s 0 ≫ moduleKoszulContract r 0 = 𝟙 (M.exteriorPower 0) := by
  apply ModuleCat.exteriorPower.hom_ext; ext m
  simp only [ModuleCat.AlternatingMap.postcomp_apply, ModuleCat.comp_apply,
    moduleKoszulDiff_mk, moduleKoszulContract_mk, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.val_zero, pow_zero, Fin.cons_zero, hsr, one_smul, ModuleCat.id_apply]
  congr 1

/-- When `r s = 1`, `moduleKoszulContract r` is a contracting homotopy for `moduleKoszulDiff s`. -/
lemma moduleKoszul_homotopy {M : ModuleCat.{u} R} (s : M)
    (r : M ⟶ 𝟙_ (ModuleCat.{u} R)) (hsr : r s = (1 : R)) (k : ℕ) :
    moduleKoszulDiff s (k + 1) ≫ moduleKoszulContract r (k + 1) +
      moduleKoszulContract r k ≫ moduleKoszulDiff s k = 𝟙 (M.exteriorPower (k + 1)) := by
  apply ModuleCat.exteriorPower.hom_ext; ext m
  change moduleKoszulContract r (k + 1)
      (moduleKoszulDiff s (k + 1) (ModuleCat.exteriorPower.mk m)) +
      moduleKoszulDiff s k (moduleKoszulContract r k (ModuleCat.exteriorPower.mk m)) =
      ModuleCat.exteriorPower.mk m
  simp only [moduleKoszulDiff_mk, moduleKoszulContract_mk, map_sum, map_zsmul, _root_.map_smul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.cons_zero, hsr, one_smul,
    Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul, Fin.cons_succ]
  have hhead : Fin.cons s m ∘ Fin.succAbove (0 : Fin (k + 2)) = m := by funext j; simp
  have htail (i : Fin (k + 1)) :
      Fin.cons s m ∘ i.succ.succAbove = Fin.cons s (m ∘ i.succAbove) := by
    funext j; refine Fin.cases (by simp [Fin.succAbove]) (fun u ↦ ?_) j
    have hsu : i.succ.succAbove u.succ = (i.succAbove u).succ := by
      ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
    simp [hsu]
  rw [hhead]; simp_rw [htail, ← moduleKoszulDiff_mk s k]
  rw [Finset.sum_neg_distrib, add_assoc, neg_add_cancel, add_zero]

end ModuleKoszul

section PresheafKoszul

variable {C : Type u} [SmallCategory C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- The presheaf-level Koszul differential `⋀^k M ⟶ ⋀^{k+1} M` associated to a global section
`s : 𝟙_ _ ⟶ M`. -/
def presheafKoszulDiff {M : PresheafOfModulesOfCommRing.{u} R}
    (s : PresheafOfModulesOfCommRing.unit R ⟶ M) (k : ℕ) :
    (PresheafOfModulesOfCommRing.exteriorPower (R := R) k).obj M ⟶
      (PresheafOfModulesOfCommRing.exteriorPower (R := R) (k + 1)).obj M :=
  PresheafOfModulesOfCommRing.homMk
    (fun U ↦ moduleKoszulDiff (s.app' U (1 : R.obj U)) k)
    (fun {U V} f ↦ ModuleCat.exteriorPower.hom_ext (by
      ext m
      let mV : Fin k → M.obj V := fun j ↦ M.map f (m j)
      have hs : (M.map f (s.app' U (1 : R.obj U)) : M.obj V) = s.app' V (1 : R.obj V) :=
        (PresheafOfModulesOfCommRing.naturality_apply s f (1 : R.obj U)).symm.trans
          (congrArg (s.app' V) (PresheafOfModules.unit_map_one _ f))
      refine (congrArg (moduleKoszulDiff (s.app' V (1 : R.obj V)) k)
        (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk k M f m)).trans ?_
      refine (moduleKoszulDiff_mk _ k mV).trans ?_
      refine Eq.trans ?_ ((congrArg
        (((PresheafOfModulesOfCommRing.exteriorPower (R := R) (k + 1)).obj M).map f)
        (moduleKoszulDiff_mk _ k m)).trans
        (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk (k + 1) M f _)).symm
      exact congrArg ModuleCat.exteriorPower.mk (funext (Fin.cases hs.symm fun _ ↦ rfl))))

/-- The presheaf-level exterior contraction `⋀^{k+1} M ⟶ ⋀^k M ⊗ N` along `g : M ⟶ N`. -/
def presheafExteriorContract {M N : PresheafOfModulesOfCommRing.{u} R} (g : M ⟶ N) (k : ℕ) :
    (PresheafOfModulesOfCommRing.exteriorPower (R := R) (k + 1)).obj M ⟶
      (PresheafOfModulesOfCommRing.exteriorPower (R := R) k).obj M ⊗ N :=
  PresheafOfModulesOfCommRing.homMk
    (fun U ↦ moduleExteriorContract (g.app' U) k)
    (fun {U V} f ↦ ModuleCat.exteriorPower.hom_ext (by
      ext m
      let mV : Fin (k + 1) → M.obj V := fun j ↦ M.map f (m j)
      let φ := (((PresheafOfModulesOfCommRing.exteriorPower (R := R) k).obj M ⊗ N).map f).hom
      refine (congrArg (moduleExteriorContract (g.app' V) k)
        (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk (k + 1) M f m)).trans
        ((moduleExteriorContract_mk (g.app' V) k mV).trans ?_)
      refine Eq.trans ?_ ((congrArg φ (moduleExteriorContract_mk (g.app' U) k m)).trans
        (map_sum φ _ Finset.univ)).symm
      refine Finset.sum_congr rfl fun i _ ↦ Eq.trans ?_ (map_zsmul φ _ _).symm
      congr 1
      refine Eq.trans ?_ (PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul
        (M₁ := (PresheafOfModulesOfCommRing.exteriorPower (R := R) k).obj M) (M₂ := N) f
        (ModuleCat.exteriorPower.mk (m ∘ i.succAbove)) (g.app' U (m i))).symm
      exact congrArg₂ (· ⊗ₜ[R.obj V] ·)
        (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk k M f (m ∘ i.succAbove)).symm
        (PresheafOfModulesOfCommRing.naturality_apply g f (m i))))

end PresheafKoszul

section SiteKoszul

open TauCeti.SheafOfModules (ringCatSheaf)

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {R : Sheaf J CommRingCat.{u}}

/-- Site-level Koszul differential `⋀^k M ⟶ ⋀^{k+1} M` of a global section `s : 𝟙_ _ ⟶ M`. -/
def siteKoszulDiff {M : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    (s : 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)) ⟶ M) (k : ℕ) :
    (_root_.SheafOfModules.exteriorPower R k).obj M ⟶
      (_root_.SheafOfModules.exteriorPower R (k + 1)).obj M :=
  (_root_.SheafOfModules.exteriorPowerIso k M).hom ≫
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
      (presheafKoszulDiff (R := R.obj) s.val k) ≫
    (_root_.SheafOfModules.exteriorPowerIso (k + 1) M).inv

private lemma sheafificationForgetAdjunction_unit_app
    (P : PresheafOfModules.{u} (ringCatSheaf R).obj) :
    (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app P =
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app P := by
  let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  let adj₁ := TauCeti.SheafOfModules.sheafificationForgetAdjunction R
  let adj₂ := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 (ringCatSheaf R).obj)
  have h1 : (adj₁.homEquiv P (L.obj P)).symm (adj₁.unit.app P) = 𝟙 (L.obj P) := by
    rw [Adjunction.homEquiv_counit]; exact adj₁.left_triangle_components P
  have h2 : (adj₁.homEquiv P (L.obj P)).symm (adj₂.unit.app P) = 𝟙 (L.obj P) :=
    (adj₁.homEquiv_counit (X := P) (Y := L.obj P) (adj₂.unit.app P)).trans <|
      (congrArg (L.map (adj₂.unit.app P) ≫ ·)
        ((TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app R (L.obj P)).trans
          (TauCeti.SheafOfModules.sheafificationIso_hom (ringCatSheaf R) (L.obj P)))).trans
        (adj₂.left_triangle_components P)
  exact (adj₁.homEquiv P (L.obj P)).symm.injective (h1.trans h2.symm)

private lemma unit_comp_forget_map_sheafify
    (P P₁ : PresheafOfModules.{u} (ringCatSheaf R).obj)
    {Q : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    (f : P ⟶ P₁)
    (e : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj P₁ ⟶ Q) :
    let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit
    η.app P ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map (L.map f ≫ e) =
      f ≫ η.app P₁ ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map e := by
  dsimp only
  let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  let adj₁ := TauCeti.SheafOfModules.sheafificationForgetAdjunction R
  have hnat : adj₁.unit.app P ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map (L.map f) =
      f ≫ adj₁.unit.app P₁ := (adj₁.unit.naturality f).symm
  have h₁ : adj₁.unit.app P ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map (L.map f ≫ e) =
      f ≫ adj₁.unit.app P₁ ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map e := by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hnat, Category.assoc]
  exact (congrArg (· ≫ _) (sheafificationForgetAdjunction_unit_app (R := R) P)).symm.trans
    (h₁.trans (congrArg (fun x ↦ f ≫ x ≫ _)
      (sheafificationForgetAdjunction_unit_app (R := R) P₁)))

/-- Evaluating `siteKoszulDiff s k` on a sheafified generator `mk m` prepends `s(1)`. -/
lemma siteKoszulDiff_val_app_mk {M : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    (s : 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)) ⟶ M) (k : ℕ) (U : Cᵒᵖ)
    (m : Fin k → PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) :
    (siteKoszulDiff s k).val.app U ((_root_.SheafOfModules.exteriorPowerIso k M).inv.val.app U
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) k).obj M.val)).app U
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) m))) =
    (_root_.SheafOfModules.exteriorPowerIso (k + 1) M).inv.val.app U
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) (k + 1)).obj M.val)).app U
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U)
            (Fin.cons (s.val.app' U (1 : R.obj.obj U)) m))) := by
  let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  let P : PresheafOfModules.{u} (ringCatSheaf R).obj :=
    (PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) k).obj M.val
  let P₁ : PresheafOfModules.{u} (ringCatSheaf R).obj :=
    (PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) (k + 1)).obj M.val
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit
  let f : P ⟶ P₁ := presheafKoszulDiff (R := R.obj) s.val k
  have h1 : (_root_.SheafOfModules.exteriorPowerIso k M).inv ≫ siteKoszulDiff s k =
      L.map f ≫ (_root_.SheafOfModules.exteriorPowerIso (k + 1) M).inv :=
    Iso.inv_hom_id_assoc (_root_.SheafOfModules.exteriorPowerIso k M) _
  have hcomp : η.app P ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map
      ((_root_.SheafOfModules.exteriorPowerIso k M).inv ≫ siteKoszulDiff s k) =
      f ≫ η.app P₁ ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map
        (_root_.SheafOfModules.exteriorPowerIso (k + 1) M).inv :=
    (congrArg (fun α ↦ η.app P ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map α) h1).trans
      (unit_comp_forget_map_sheafify (R := R) P P₁ f
        (_root_.SheafOfModules.exteriorPowerIso (k + 1) M).inv)
  have hev := ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app U) hcomp)
    (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) m)
  refine hev.trans ?_
  exact congrArg ((η.app P₁ ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map
    (_root_.SheafOfModules.exteriorPowerIso (k + 1) M).inv).app U)
    (moduleKoszulDiff_mk (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U)
      (s.val.app' U (1 : R.obj.obj U)) k m)

/-- Consecutive site-level Koszul differentials compose to zero. -/
lemma siteKoszulDiff_comp {M : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    (s : 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)) ⟶ M) (k : ℕ) :
    siteKoszulDiff s k ≫ siteKoszulDiff s (k + 1) = 0 := by
  let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  let f : ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) k).obj M.val :
      PresheafOfModules (ringCatSheaf R).obj) ⟶
      ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) (k + 1)).obj M.val :
        PresheafOfModules (ringCatSheaf R).obj) :=
    presheafKoszulDiff (R := R.obj) s.val k
  let g : ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) (k + 1)).obj M.val :
      PresheafOfModules (ringCatSheaf R).obj) ⟶
      ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) (k + 2)).obj M.val :
        PresheafOfModules (ringCatSheaf R).obj) :=
    presheafKoszulDiff (R := R.obj) s.val (k + 1)
  have hpre : f ≫ g = 0 := by ext U : 1; exact moduleKoszulDiff_comp _ k
  have hL : L.map f ≫ L.map g = 0 :=
    ((L.map_comp f g).symm.trans (congrArg L.map hpre)).trans (L.map_zero _ _)
  change ((_root_.SheafOfModules.exteriorPowerIso k M).hom ≫ L.map f ≫
      (_root_.SheafOfModules.exteriorPowerIso (k + 1) M).inv) ≫
    ((_root_.SheafOfModules.exteriorPowerIso (k + 1) M).hom ≫ L.map g ≫
      (_root_.SheafOfModules.exteriorPowerIso (k + 2) M).inv) = 0
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (L.map f), hL, zero_comp, comp_zero]

/-- Site-level exterior contraction `⋀^{k+1} M ⟶ ⋀^k M ⊗ N` along `g : M ⟶ N`. -/
def siteExteriorContract {M N : _root_.SheafOfModules.{u} (ringCatSheaf R)} (g : M ⟶ N) (k : ℕ) :
    (_root_.SheafOfModules.exteriorPower R (k + 1)).obj M ⟶
      (_root_.SheafOfModules.exteriorPower R k).obj M ⊗ N :=
  (_root_.SheafOfModules.exteriorPowerIso (k + 1) M).hom ≫
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
      (presheafExteriorContract (R := R.obj) g.val k) ≫
    Functor.OplaxMonoidal.δ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))
      ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) k).obj M.val) N.val ≫
    ((_root_.SheafOfModules.exteriorPowerIso k M).inv ⊗ₘ
      (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) N).hom)

/-- Site-level contracting homotopy `⋀^{k+1} M ⟶ ⋀^k M` along `r : M ⟶ 𝟙_ _`. -/
def siteKoszulContract {M : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    (r : M ⟶ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) (k : ℕ) :
    (_root_.SheafOfModules.exteriorPower R (k + 1)).obj M ⟶
      (_root_.SheafOfModules.exteriorPower R k).obj M :=
  siteExteriorContract r k ≫ (ρ_ _).hom

private lemma δ_comp_tensor_sheafificationIso_rightUnitor
    (P : PresheafOfModules.{u} (ringCatSheaf R).obj)
    {Q : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    (e : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj P ⟶ Q) :
    Functor.OplaxMonoidal.δ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)) P (𝟙_ _) ≫
      (e ⊗ₘ (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (𝟙_ _)).hom) ≫
      (ρ_ Q).hom =
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map (ρ_ P).hom ≫ e := by
  let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  have hunit : (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (𝟙_ _)).hom =
      Functor.OplaxMonoidal.η L :=
    (TauCeti.SheafOfModules.sheafificationIso_hom _ _).trans
      ((TauCeti.SheafOfModules.sheafificationUnitIso_hom R).symm.trans
        (TauCeti.SheafOfModules.sheafification_η R).symm)
  rw [hunit, tensorHom_def', Category.assoc, rightUnitor_naturality,
    ← Functor.OplaxMonoidal.right_unitality_hom L P, Category.assoc, Category.assoc]

/-- Expresses `siteKoszulContract r k` as sheafification of presheaf contraction with `ρ`. -/
lemma siteKoszulContract_eq {M : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    (r : M ⟶ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) (k : ℕ) :
    siteKoszulContract r k =
      (_root_.SheafOfModules.exteriorPowerIso (k + 1) M).hom ≫
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          (presheafExteriorContract (R := R.obj) r.val k ≫
            (ρ_ ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) k).obj M.val)).hom) ≫
        (_root_.SheafOfModules.exteriorPowerIso k M).inv := by
  let P : PresheafOfModules.{u} (ringCatSheaf R).obj :=
    (PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) k).obj M.val
  let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  let c := presheafExteriorContract (R := R.obj) r.val k
  have hρ := δ_comp_tensor_sheafificationIso_rightUnitor (R := R) P
    (_root_.SheafOfModules.exteriorPowerIso k M).inv
  have hstep1 : siteKoszulContract r k =
      (_root_.SheafOfModules.exteriorPowerIso (k + 1) M).hom ≫ L.map c ≫
        (Functor.OplaxMonoidal.δ L P (𝟙_ _) ≫
          ((_root_.SheafOfModules.exteriorPowerIso k M).inv ⊗ₘ
            (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (𝟙_ _)).hom) ≫
          (ρ_ _).hom) := by
    simp only [siteKoszulContract, siteExteriorContract, Category.assoc]; rfl
  refine hstep1.trans ((congrArg (fun x ↦ (_root_.SheafOfModules.exteriorPowerIso (k + 1) M).hom ≫
    L.map c ≫ x) hρ).trans ?_)
  exact (congrArg ((_root_.SheafOfModules.exteriorPowerIso (k + 1) M).hom ≫ ·)
    (Category.assoc (L.map c) (L.map (ρ_ P).hom) _).symm).trans
    (congrArg (fun x ↦ (_root_.SheafOfModules.exteriorPowerIso (k + 1) M).hom ≫ x ≫
      (_root_.SheafOfModules.exteriorPowerIso k M).inv) (L.map_comp c (ρ_ P).hom).symm)

/-- When `s ≫ r = 𝟙 _`, `siteKoszulContract r 0` retracts `siteKoszulDiff s 0`. -/
lemma siteKoszulDiff_comp_contract_zero {M : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    (s : 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)) ⟶ M)
    (r : M ⟶ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) (hsr : s ≫ r = 𝟙 _) :
    siteKoszulDiff s 0 ≫ siteKoszulContract r 0 = 𝟙 _ := by
  let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  let f : ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) 0).obj M.val :
      PresheafOfModules (ringCatSheaf R).obj) ⟶
      ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) 1).obj M.val :
        PresheafOfModules (ringCatSheaf R).obj) :=
    presheafKoszulDiff (R := R.obj) s.val 0
  let g : ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) 1).obj M.val :
      PresheafOfModules (ringCatSheaf R).obj) ⟶
      ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) 0).obj M.val :
        PresheafOfModules (ringCatSheaf R).obj) :=
    presheafExteriorContract (R := R.obj) r.val 0 ≫
      (ρ_ ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) 0).obj M.val)).hom
  have hpre : f ≫ g = 𝟙 _ := by
    ext U : 1
    let oneU : (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))).val.obj U := (1 : R.obj.obj U)
    have hr : (r.val.app' U) (s.val.app' U (1 : R.obj.obj U)) = (1 : R.obj.obj U) :=
      ConcreteCategory.congr_hom (congrArg (fun α ↦ α.val.app U) hsr) oneU
    exact moduleKoszulDiff_comp_contract_zero _ _ hr
  have hL : L.map f ≫ L.map g = 𝟙 _ :=
    ((L.map_comp f g).symm.trans (congrArg L.map hpre)).trans (L.map_id _)
  rw [siteKoszulContract_eq]
  change ((_root_.SheafOfModules.exteriorPowerIso 0 M).hom ≫ L.map f ≫
      (_root_.SheafOfModules.exteriorPowerIso 1 M).inv) ≫
    ((_root_.SheafOfModules.exteriorPowerIso 1 M).hom ≫ L.map g ≫
      (_root_.SheafOfModules.exteriorPowerIso 0 M).inv) = 𝟙 _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (L.map f), hL, Category.id_comp, Iso.hom_inv_id]

private lemma sheafification_map_add
    {P P₁ : PresheafOfModules.{u} (ringCatSheaf R).obj} (f g : P ⟶ P₁) :
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map (f + g) =
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map f +
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map g := by
  let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction R
  apply (adj.homEquiv P _).injective
  simp only [Adjunction.homEquiv_unit]
  have hadd : (_root_.SheafOfModules.forget (ringCatSheaf R)).map (L.map f + L.map g) =
      (_root_.SheafOfModules.forget (ringCatSheaf R)).map (L.map f) +
        (_root_.SheafOfModules.forget (ringCatSheaf R)).map (L.map g) := rfl
  have hnat (h : P ⟶ P₁) : adj.unit.app P ≫
      (_root_.SheafOfModules.forget (ringCatSheaf R)).map (L.map h) =
      h ≫ adj.unit.app P₁ := (adj.unit.naturality h).symm
  rw [hadd, Preadditive.comp_add, hnat (f + g), hnat f, hnat g, Preadditive.add_comp]

/-- When `s ≫ r = 𝟙 _`, `siteKoszulContract r` is a contracting homotopy for `siteKoszulDiff s`. -/
lemma siteKoszul_homotopy {M : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    (s : 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R)) ⟶ M)
    (r : M ⟶ 𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))) (hsr : s ≫ r = 𝟙 _) (k : ℕ) :
    siteKoszulDiff s (k + 1) ≫ siteKoszulContract r (k + 1) +
      siteKoszulContract r k ≫ siteKoszulDiff s k = 𝟙 _ := by
  let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  let E (j : ℕ) : PresheafOfModules.{u} (ringCatSheaf R).obj :=
    (PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) j).obj M.val
  let d₁ : E (k + 1) ⟶ E (k + 2) := presheafKoszulDiff (R := R.obj) s.val (k + 1)
  let c₁ : E (k + 2) ⟶ E (k + 1) :=
    presheafExteriorContract (R := R.obj) r.val (k + 1) ≫ (ρ_ (E (k + 1))).hom
  let c₀ : E (k + 1) ⟶ E k := presheafExteriorContract (R := R.obj) r.val k ≫ (ρ_ (E k)).hom
  let d₀ : E k ⟶ E (k + 1) := presheafKoszulDiff (R := R.obj) s.val k
  have hpre : d₁ ≫ c₁ + c₀ ≫ d₀ = 𝟙 _ := by
    ext U : 1
    let oneU : (𝟙_ (_root_.SheafOfModules.{u} (ringCatSheaf R))).val.obj U := (1 : R.obj.obj U)
    have hr : (r.val.app' U) (s.val.app' U (1 : R.obj.obj U)) = (1 : R.obj.obj U) :=
      ConcreteCategory.congr_hom (congrArg (fun α ↦ α.val.app U) hsr) oneU
    exact moduleKoszul_homotopy _ _ hr k
  have hL : L.map d₁ ≫ L.map c₁ + L.map c₀ ≫ L.map d₀ = 𝟙 _ :=
    (((congrArg₂ (· + ·) (L.map_comp d₁ c₁).symm (L.map_comp c₀ d₀).symm).trans
      (sheafification_map_add (R := R) _ _).symm).trans (congrArg L.map hpre)).trans (L.map_id _)
  let iso (j : ℕ) := _root_.SheafOfModules.exteriorPowerIso j M
  rw [siteKoszulContract_eq, siteKoszulContract_eq]
  change ((iso (k + 1)).hom ≫ L.map d₁ ≫ (iso (k + 2)).inv) ≫
      ((iso (k + 2)).hom ≫ L.map c₁ ≫ (iso (k + 1)).inv) +
    ((iso (k + 1)).hom ≫ L.map c₀ ≫ (iso k).inv) ≫
      ((iso k).hom ≫ L.map d₀ ≫ (iso (k + 1)).inv) = 𝟙 _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (L.map d₁), ← Category.assoc (L.map c₀), ← Preadditive.comp_add,
    ← Preadditive.add_comp, hL, Category.id_comp, Iso.hom_inv_id]

private lemma unit_comp_forget_map_δ_tensor
    (P P₁ : PresheafOfModules.{u} (ringCatSheaf R).obj)
    {Q N : _root_.SheafOfModules.{u} (ringCatSheaf R)} (c : P₁ ⟶ P ⊗ N.val)
    (e : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj P ⟶ Q) :
    let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit
    η.app P₁ ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map
        (L.map c ≫ Functor.OplaxMonoidal.δ L P N.val ≫
          (e ⊗ₘ (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) N).hom)) =
      c ≫ ((η.app P ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map e) ▷ N.val) ≫
        Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) Q N := by
  dsimp only
  let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction R
  let F := _root_.SheafOfModules.forget (ringCatSheaf R)
  have h₁ : adj.unit.app P₁ ≫ F.map (L.map c ≫ Functor.OplaxMonoidal.δ L P N.val ≫
        (e ⊗ₘ (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) N).hom)) =
      c ≫ ((adj.unit.app P ≫ F.map e) ▷ N.val) ≫ Functor.LaxMonoidal.μ F Q N := by
    have hnatc : adj.unit.app P₁ ≫ F.map (L.map c) = c ≫ adj.unit.app (P ⊗ N.val) :=
      (adj.unit.naturality c).symm
    have htri : adj.unit.app N.val ≫
        F.map (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) N).hom = 𝟙 N.val := by
      rw [← TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app]
      exact adj.right_triangle_components N
    have hμ : adj.unit.app (P ⊗ N.val) ≫ F.map (Functor.OplaxMonoidal.δ L P N.val) =
        (adj.unit.app P ⊗ₘ adj.unit.app N.val) ≫
          Functor.LaxMonoidal.μ F (L.obj P) (L.obj N.val) := by
      have hδ : L.map (adj.unit.app P ⊗ₘ adj.unit.app N.val) ≫
          ((L.obj P).tensorUnderlyingIso (L.obj N.val)).inv =
          Functor.OplaxMonoidal.δ L P N.val := by
        have h1 : Functor.OplaxMonoidal.δ L P N.val ≫
            (L.map (adj.unit.app P) ⊗ₘ L.map (adj.unit.app N.val)) =
            L.map (adj.unit.app P ⊗ₘ adj.unit.app N.val) ≫
              Functor.OplaxMonoidal.δ L (L.obj P).val (L.obj N.val).val :=
          Functor.OplaxMonoidal.δ_natural L (adj.unit.app P) (adj.unit.app N.val)
        have htri' (A : PresheafOfModules.{u} (ringCatSheaf R).obj) : L.map (adj.unit.app A) ≫
            (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) (L.obj A)).hom =
            𝟙 (L.obj A) :=
          (congrArg (L.map (adj.unit.app A) ≫ ·)
            (TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app R (L.obj A)).symm
          ).trans (adj.left_triangle_components A)
        refine ((congrArg (L.map (adj.unit.app P ⊗ₘ adj.unit.app N.val) ≫ ·)
          (_root_.SheafOfModules.tensorUnderlyingIso_inv (L.obj P) (L.obj N.val))).trans
          (Category.assoc _ _ _).symm).trans ?_
        refine (congrArg (· ≫ _) h1.symm).trans ?_
        exact (Category.assoc _ _ _).trans <|
          (congrArg (Functor.OplaxMonoidal.δ L P N.val ≫ ·)
            ((tensorHom_comp_tensorHom _ _ _ _).trans <|
              (congrArg₂ (· ⊗ₘ ·) (htri' P) (htri' N.val)).trans <|
                (tensorHom_id _ _).trans (id_whiskerRight _ _))).trans
            (Category.comp_id _)
      have hnatμ : (adj.unit.app P ⊗ₘ adj.unit.app N.val) ≫
          adj.unit.app (F.obj (L.obj P) ⊗ F.obj (L.obj N.val)) =
          adj.unit.app (P ⊗ N.val) ≫ F.map (L.map (adj.unit.app P ⊗ₘ adj.unit.app N.val)) :=
        adj.unit.naturality _
      have hfg : Functor.LaxMonoidal.μ F (L.obj P) (L.obj N.val) =
          adj.unit.app (F.obj (L.obj P) ⊗ F.obj (L.obj N.val)) ≫
            F.map ((L.obj P).tensorUnderlyingIso (L.obj N.val)).inv :=
        TauCeti.SheafOfModules.forget_μ R (L.obj P) (L.obj N.val)
      have hmap : F.map (L.map (adj.unit.app P ⊗ₘ adj.unit.app N.val)) ≫
          F.map ((L.obj P).tensorUnderlyingIso (L.obj N.val)).inv =
          F.map (Functor.OplaxMonoidal.δ L P N.val) :=
        (CategoryTheory.Functor.map_comp F (L.map (adj.unit.app P ⊗ₘ adj.unit.app N.val))
          ((L.obj P).tensorUnderlyingIso (L.obj N.val)).inv).symm.trans (congrArg F.map hδ)
      exact (congrArg (adj.unit.app (P ⊗ N.val) ≫ ·) hmap.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hnatμ.symm).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hfg.symm))))
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← Category.assoc,
      ← Category.assoc, hnatc, Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc, hμ, Category.assoc, ← Functor.LaxMonoidal.μ_natural F,
      tensorHom_comp_tensorHom_assoc, htri]
    exact congrArg (· ≫ Functor.LaxMonoidal.μ F Q N) (tensorHom_id _ _)
  exact (congrArg (· ≫ _) (sheafificationForgetAdjunction_unit_app (R := R) P₁)).symm.trans
    (h₁.trans (congrArg (fun x ↦ c ≫ ((x ≫ F.map e) ▷ N.val) ≫ Functor.LaxMonoidal.μ F Q N)
      (sheafificationForgetAdjunction_unit_app (R := R) P)))

/-- Evaluating `siteExteriorContract g k` on a sheafified `mk m` gives the alternating sum. -/
lemma siteExteriorContract_val_app_mk {M N : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    (g : M ⟶ N) (k : ℕ) (U : Cᵒᵖ)
    (m : Fin (k + 1) → PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) :
    (siteExteriorContract g k).val.app U
      ((_root_.SheafOfModules.exteriorPowerIso (k + 1) M).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) (k + 1)).obj M.val)).app U
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) m))) =
    ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) •
      ((Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R))
        ((_root_.SheafOfModules.exteriorPower R k).obj M) N).app U
          (((_root_.SheafOfModules.exteriorPowerIso k M).inv.val.app U
            (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
              ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) k).obj M.val)).app U
                (ModuleCat.exteriorPower.mk
                  (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U)
                  (m ∘ i.succAbove))) :
              PresheafOfModulesOfCommRing.obj (R := R.obj)
                ((_root_.SheafOfModules.exteriorPower R k).obj M).val U) ⊗ₜ[R.obj.obj U]
            (g.val.app' U (m i) : PresheafOfModulesOfCommRing.obj (R := R.obj) N.val U))) := by
  let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
  let P : PresheafOfModules.{u} (ringCatSheaf R).obj :=
    (PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) k).obj M.val
  let P₁ : PresheafOfModules.{u} (ringCatSheaf R).obj :=
    (PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) (k + 1)).obj M.val
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit
  have h1 : (_root_.SheafOfModules.exteriorPowerIso (k + 1) M).inv ≫ siteExteriorContract g k =
      L.map (presheafExteriorContract (R := R.obj) g.val k) ≫
        Functor.OplaxMonoidal.δ L P N.val ≫
        ((_root_.SheafOfModules.exteriorPowerIso k M).inv ⊗ₘ
          (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) N).hom) :=
    Iso.inv_hom_id_assoc (_root_.SheafOfModules.exteriorPowerIso (k + 1) M) _
  have hcomp : η.app P₁ ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map
      ((_root_.SheafOfModules.exteriorPowerIso (k + 1) M).inv ≫ siteExteriorContract g k) =
      presheafExteriorContract (R := R.obj) g.val k ≫
        ((η.app P ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map
          (_root_.SheafOfModules.exteriorPowerIso k M).inv) ▷ N.val) ≫
        Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R))
          ((_root_.SheafOfModules.exteriorPower R k).obj M) N :=
    (congrArg (fun α ↦ η.app P₁ ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map α) h1).trans
      (unit_comp_forget_map_δ_tensor (R := R) P P₁ (presheafExteriorContract (R := R.obj) g.val k)
        (_root_.SheafOfModules.exteriorPowerIso k M).inv)
  let ψ := (((((η.app P ≫ (_root_.SheafOfModules.forget (ringCatSheaf R)).map
      (_root_.SheafOfModules.exteriorPowerIso k M).inv) ▷ N.val) ≫
    Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R))
      ((_root_.SheafOfModules.exteriorPower R k).obj M) N).app U)).hom
  refine (ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app U) hcomp)
    (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) m)
    ).trans ((congrArg ψ (moduleExteriorContract_mk (g.val.app' U) k m)).trans ?_)
  exact (map_sum ψ _ Finset.univ).trans (Finset.sum_congr rfl fun _ _ ↦ map_zsmul ψ _ _)

end SiteKoszul

section SheafKoszul

variable {X : Scheme.{u}}

/-- The sheaf-level Koszul differential `⋀^k M ⟶ ⋀^{k+1} M` of a global section `s : 𝒪_X ⟶ M`. -/
def koszulDiff {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) (k : ℕ) :
    (_root_.SheafOfModules.exteriorPower X.sheaf k).obj M ⟶
      (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj M :=
  siteKoszulDiff (R := X.sheaf) s k

/-- Evaluating `koszulDiff s k` on a sheafified generator `mk m` prepends `s(1)`. -/
lemma koszulDiff_val_app_mk {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) (k : ℕ) (U : X.Opensᵒᵖ)
    (m : Fin k → PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val U) :
    (koszulDiff s k).val.app U ((_root_.SheafOfModules.exteriorPowerIso k M).inv.val.app U
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) k).obj M.val)).app U
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val U) m))) =
    (_root_.SheafOfModules.exteriorPowerIso (k + 1) M).inv.val.app U
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) (k + 1)).obj M.val)).app U
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val U)
            (Fin.cons (s.val.app' U (1 : X.sheaf.obj.obj U)) m))) :=
  siteKoszulDiff_val_app_mk (R := X.sheaf) s k U m

/-- Consecutive sheaf-level Koszul differentials compose to zero. -/
lemma koszulDiff_comp {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) (k : ℕ) :
    koszulDiff s k ≫ koszulDiff s (k + 1) = 0 :=
  siteKoszulDiff_comp (R := X.sheaf) s k

/-- The sheaf-level exterior contraction `⋀^{k+1} M ⟶ ⋀^k M ⊗ N` along `g : M ⟶ N`. -/
def exteriorContract {M N : X.Modules} (g : M ⟶ N) (k : ℕ) :
    (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj M ⟶
      (_root_.SheafOfModules.exteriorPower X.sheaf k).obj M ⊗ N :=
  siteExteriorContract (R := X.sheaf) g k

/-- The sheaf-level contracting homotopy `⋀^{k+1} M ⟶ ⋀^k M` along `r : M ⟶ 𝒪_X`. -/
def koszulContract {M : X.Modules} (r : M ⟶ 𝟙_ X.Modules) (k : ℕ) :
    (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj M ⟶
      (_root_.SheafOfModules.exteriorPower X.sheaf k).obj M :=
  siteKoszulContract (R := X.sheaf) r k

/-- When `s ≫ r = 𝟙 _`, `koszulContract r 0` retracts `koszulDiff s 0`. -/
lemma koszulDiff_comp_contract_zero {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M)
    (r : M ⟶ 𝟙_ X.Modules) (hsr : s ≫ r = 𝟙 (𝟙_ X.Modules)) :
    koszulDiff s 0 ≫ koszulContract r 0 = 𝟙 _ :=
  siteKoszulDiff_comp_contract_zero (R := X.sheaf) s r hsr

/-- When `s ≫ r = 𝟙 _`, `koszulContract r` is a contracting homotopy for `koszulDiff s`. -/
lemma koszul_homotopy {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M)
    (r : M ⟶ 𝟙_ X.Modules) (hsr : s ≫ r = 𝟙 (𝟙_ X.Modules)) (k : ℕ) :
    koszulDiff s (k + 1) ≫ koszulContract r (k + 1) +
      koszulContract r k ≫ koszulDiff s k = 𝟙 _ :=
  siteKoszul_homotopy (R := X.sheaf) s r hsr k

private lemma exact_of_homotopy {C : Type*} [Category* C] [Abelian C] (S : ShortComplex C)
    (h₁ : S.X₂ ⟶ S.X₁) (h₂ : S.X₃ ⟶ S.X₂) (h : h₁ ≫ S.f + S.g ≫ h₂ = 𝟙 S.X₂) :
    S.Exact := by
  rw [ShortComplex.exact_iff_epi_toCycles]
  have hsec : (S.iCycles ≫ h₁) ≫ S.toCycles = 𝟙 S.cycles := by
    rw [← cancel_mono S.iCycles, Category.assoc, S.toCycles_i, Category.id_comp]
    calc (S.iCycles ≫ h₁) ≫ S.f
        = S.iCycles ≫ (h₁ ≫ S.f + S.g ≫ h₂) := by
          rw [Category.assoc, Preadditive.comp_add, S.iCycles_g_assoc, zero_comp, add_zero]
      _ = S.iCycles := by rw [h, Category.comp_id]
  exact epi_of_epi_fac hsec

/-- Evaluating `exteriorContract g k` on a sheafified wedge `mk m` yields the alternating sum of
pure tensors in `⋀^k M ⊗ N`. -/
lemma exteriorContract_val_app_mk {M N : X.Modules} (g : M ⟶ N) (k : ℕ) (U : X.Opensᵒᵖ)
    (m : Fin (k + 1) → PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val U) :
    (exteriorContract g k).val.app U
      ((_root_.SheafOfModules.exteriorPowerIso (k + 1) M).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) (k + 1)).obj M.val)).app U
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val U) m))) =
    ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) •
      ((Functor.LaxMonoidal.μ
        (_root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
        ((_root_.SheafOfModules.exteriorPower X.sheaf k).obj M) N).app U
          (((_root_.SheafOfModules.exteriorPowerIso k M).inv.val.app U
            (((PresheafOfModules.sheafificationAdjunction
              (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
              ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) k).obj M.val)).app U
                (ModuleCat.exteriorPower.mk
                  (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val U)
                  (m ∘ i.succAbove))) :
              PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj)
                ((_root_.SheafOfModules.exteriorPower X.sheaf k).obj M).val U) ⊗ₜ[X.sheaf.obj.obj U]
            (g.val.app' U (m i) : PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) N.val U))) :=
  siteExteriorContract_val_app_mk (R := X.sheaf) g k U m

/-- Evaluates `(restrictExteriorPowerIso j k).hom` on a sheafified generator `mk m`. -/
lemma restrictExteriorPowerIso_hom_app_val_app_mk {U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (k : ℕ) (M : X.Modules) (W : U.Opensᵒᵖ)
    (m : Fin k → PresheafOfModulesOfCommRing.obj (R := U.sheaf.obj) (M.restrict j).val W) :
    ((restrictExteriorPowerIso j k).hom.app M).val.app W
      ((_root_.SheafOfModules.exteriorPowerIso k (M.restrict j)).inv.val.app W
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf U.sheaf).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := U.sheaf.obj) k).obj
            (M.restrict j).val)).app W
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := U.sheaf.obj) (M.restrict j).val W) m))) =
      (_root_.SheafOfModules.exteriorPowerIso k M).inv.val.app (j.opensFunctor.op.obj W)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) k).obj M.val)).app
          (j.opensFunctor.op.obj W)
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) M.val
              (j.opensFunctor.op.obj W)) m)) := by
  rw [restrictExteriorPowerIso_hom_app]
  exact _root_.SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    (restrictRingCatSheafHom j) k M W m

/-- `koszulDiff` commutes with restriction along an open immersion. -/
lemma restrictExteriorPowerIso_comp_koszulDiff {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) (k : ℕ) :
    (restrictExteriorPowerIso j k).hom.app M ≫ (restrictFunctor j).map (koszulDiff s k) =
      koszulDiff ((restrictUnitIso j).inv ≫ (restrictFunctor j).map s) k ≫
        (restrictExteriorPowerIso j (k + 1)).hom.app M := by
  apply TauCeti.SheafOfModules.exteriorPower_hom_ext k (M.restrict j)
  intro W m
  have hs1 : (((restrictUnitIso j).inv ≫ (restrictFunctor j).map s).val.app' W)
      (1 : U.sheaf.obj.obj W) =
      s.val.app' (j.opensFunctor.op.obj W) (1 : X.sheaf.obj.obj (j.opensFunctor.op.obj W)) := by
    change s.val.app (j.opensFunctor.op.obj W) ((j.appIso W.unop).inv (1 : Γ(U, W.unop))) = _
    rw [map_one]
  refine (congrArg (((restrictFunctor j).map (koszulDiff s k)).val.app W)
    (restrictExteriorPowerIso_hom_app_val_app_mk j k M W m)).trans
    ((koszulDiff_val_app_mk s k (j.opensFunctor.op.obj W) _).trans ?_)
  refine Eq.trans ?_
    ((congrArg (((restrictExteriorPowerIso j (k + 1)).hom.app M).val.app W)
      (koszulDiff_val_app_mk ((restrictUnitIso j).inv ≫ (restrictFunctor j).map s) k W m)).trans
      (restrictExteriorPowerIso_hom_app_val_app_mk j (k + 1) M W _)).symm
  congr 3; exact funext (Fin.cases hs1.symm fun _ ↦ rfl)

/-- Exterior powers of a finite locally free sheaf vanish above its rank. -/
lemma isZero_exteriorPower_of_rank_lt (E : FiniteLocallyFreeSheaf X) {r k : ℕ}
    (hr : ∀ x : X, E.rank x ≤ r) (hk : r < k) :
    IsZero ((_root_.SheafOfModules.exteriorPower X.sheaf k).obj E.obj) := by
  let Ek := (FiniteLocallyFreeSheaf.exteriorPower X k).obj E
  have hrank : ∀ x : X, Ek.rank x = 0 := fun x ↦ by
    rw [FiniteLocallyFreeSheaf.rank_exteriorPower_apply,
      Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (hr x) hk)]
  choose U hU σ hσ hI using Ek.exists_generatingSections
  have hcov : iSup U = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hU x⟩
  rw [← FiniteLocallyFreeSheaf.exteriorPower_obj_obj k E]
  refine (isZero_iff_of_iSup_eq_top (M := Ek.obj) U hcov).mpr fun x ↦ ?_
  have hcard : Nat.card (σ x).I = 0 := by
    have := hσ x; rw [← Ek.rank_apply_eq_natCard (hU x) (σ x), hrank x]
  have hempty : IsEmpty (σ x).I := by
    by_contra h; rw [not_isEmpty_iff] at h; have := hI x; exact Nat.card_pos.ne' hcard
  have hfree0 : IsZero (_root_.SheafOfModules.free (R := X.ringCatSheaf.over (U x)) (σ x).I) :=
    (IsZero.iff_id_eq_zero _).mpr (Limits.Sigma.hom_ext _ _ fun i ↦ hempty.elim i)
  have hσiso : _root_.SheafOfModules.free (R := X.ringCatSheaf.over (U x)) (σ x).I ≅
      Ek.obj.over (U x) := @asIso _ _ _ _ (σ x).π (hσ x)
  exact ((overEquiv (U x)).functor.map_isZero (hfree0.of_iso hσiso.symm)).of_iso
    ((overFunctorEquiv (U x)).app Ek.obj).symm

/-- A global section `s : 𝒪_X ⟶ E` is locally split if around every point there is an open
neighborhood `U` on which `s|_U` has a retraction `r_U : E|_U ⟶ 𝒪_U`. -/
def IsLocallySplitSection {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (r : M.restrict U.ι ⟶ 𝟙_ (U : Scheme).Modules),
    (restrictUnitIso U.ι).inv ≫ (restrictFunctor U.ι).map s ≫ r = 𝟙 (𝟙_ (U : Scheme).Modules)

/-- Definitional characterization of `IsLocallySplitSection`. -/
lemma isLocallySplitSection_def {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) :
    IsLocallySplitSection s =
      (∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (r : M.restrict U.ι ⟶ 𝟙_ (U : Scheme).Modules),
        (restrictUnitIso U.ι).inv ≫ (restrictFunctor U.ι).map s ≫ r =
          𝟙 (𝟙_ (U : Scheme).Modules)) := rfl

/-- Equivalence characterization of `IsLocallySplitSection`. -/
lemma isLocallySplitSection_iff {M : X.Modules} {s : 𝟙_ X.Modules ⟶ M} :
    IsLocallySplitSection s ↔
      ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (r : M.restrict U.ι ⟶ 𝟙_ (U : Scheme).Modules),
        (restrictUnitIso U.ι).inv ≫ (restrictFunctor U.ι).map s ≫ r =
          𝟙 (𝟙_ (U : Scheme).Modules) := Iff.rfl

/-- Positive witness: the identity section `𝟙 (𝟙_ X.Modules)` is locally split on any scheme. -/
lemma isLocallySplitSection_id : IsLocallySplitSection (𝟙 (𝟙_ X.Modules)) := fun _ ↦
  ⟨⊤, trivial, (restrictUnitIso (⊤ : X.Opens).ι).hom,
    (congrArg (fun f ↦ (restrictUnitIso (⊤ : X.Opens).ι).inv ≫ f ≫
        (restrictUnitIso (⊤ : X.Opens).ι).hom)
      ((restrictFunctor (⊤ : X.Opens).ι).map_id (𝟙_ X.Modules))).trans
      ((congrArg ((restrictUnitIso (⊤ : X.Opens).ι).inv ≫ ·) (Category.id_comp _)).trans
        (restrictUnitIso (⊤ : X.Opens).ι).inv_hom_id)⟩

/-- Negative witness: the zero section `0 : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules` is not locally split on any
nonempty scheme. -/
lemma not_isLocallySplitSection_zero [Nonempty X] :
    ¬ IsLocallySplitSection (0 : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) := by
  intro hs
  obtain ⟨U, hxU, r, hr⟩ := hs (Classical.arbitrary X)
  have hzero : (𝟙 (𝟙_ (U : Scheme).Modules) : 𝟙_ (U : Scheme).Modules ⟶ 𝟙_ (U : Scheme).Modules) =
      0 :=
    hr.symm.trans ((congrArg (fun f ↦ (restrictUnitIso U.ι).inv ≫ f ≫ r)
      ((restrictFunctor U.ι).map_zero (X := 𝟙_ X.Modules) (Y := 𝟙_ X.Modules))).trans
      ((congrArg ((restrictUnitIso U.ι).inv ≫ ·) Limits.zero_comp).trans Limits.comp_zero))
  have h10 : (1 : Γ(U, ⊤)) = 0 := congrArg (fun α ↦ (α.val.app (op ⊤)).hom (1 : Γ(U, ⊤))) hzero
  have : Nonempty (⊤ : (U : Scheme).Opens) := ⟨⟨⟨Classical.arbitrary X, hxU⟩, trivial⟩⟩
  exact one_ne_zero (α := Γ(U, ⊤)) h10

/-- Consecutive left-tensored Koszul differentials `G ◁ koszulDiff s k` compose to zero. -/
lemma whiskerLeft_koszulDiff_comp {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) (G : X.Modules) (k : ℕ) :
    (G ◁ koszulDiff s k) ≫ (G ◁ koszulDiff s (k + 1)) = 0 :=
  (whiskerLeft_comp G (koszulDiff s k) (koszulDiff s (k + 1))).symm.trans
    ((congrArg (G ◁ ·) (koszulDiff_comp s k)).trans
      (@MonoidalPreadditive.whiskerLeft_zero _ _ _ _
        (TauCeti.SheafOfModules.monoidalPreadditive X.sheaf) G _ _))

private lemma whiskerLeft_restrict_comm {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (G : X.Modules) {A B : X.Modules} {A' B' : U.Modules}
    (eA : A' ≅ A.restrict j) (eB : B' ≅ B.restrict j) (f : A ⟶ B) (f' : A' ⟶ B')
    (hf : eA.hom ≫ (restrictFunctor j).map f = f' ≫ eB.hom) :
    ((Iso.refl ((restrictFunctor j).obj G) ⊗ᵢ eA) ≪≫
        @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor j) G A)
          (isIso_restrictFunctor_μ j G A)).hom ≫
        (restrictFunctor j).map (G ◁ f) =
      ((restrictFunctor j).obj G ◁ f') ≫
        ((Iso.refl ((restrictFunctor j).obj G) ⊗ᵢ eB) ≪≫
          @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor j) G B)
            (isIso_restrictFunctor_μ j G B)).hom := by
  simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, asIso_hom, Category.assoc]
  rw [← id_tensorHom, ← Functor.LaxMonoidal.μ_natural (restrictFunctor j) (𝟙 G) f,
    CategoryTheory.Functor.map_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, hf]
  simp only [id_tensorHom, whiskerLeft_comp_assoc]

/-- **Koszul exactness**: if `s : 𝒪_X ⟶ E` is a locally split global section, then the twisted
Koszul complex `0 → G ⊗ ⋀^0 E → G ⊗ ⋀^1 E → ⋯` is exact everywhere for any sheaf `G`. -/
lemma exact_tensorLeft_koszulDiff {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M)
    (hs : IsLocallySplitSection s) (G : X.Modules) :
    Mono (G ◁ koszulDiff s 0) ∧
      ∀ k : ℕ, (ShortComplex.mk (G ◁ koszulDiff s k) (G ◁ koszulDiff s (k + 1))
        (whiskerLeft_koszulDiff_comp s G k)).Exact := by
  choose U hU r hr using hs
  have hcov : iSup U = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hU x⟩
  let sU (x : X) : 𝟙_ (U x : Scheme).Modules ⟶ M.restrict (U x).ι :=
    (restrictUnitIso (U x).ι).inv ≫ (restrictFunctor (U x).ι).map s
  have hsr (x : X) : sU x ≫ r x = 𝟙 _ := by simpa only [sU, Category.assoc] using hr x
  let eG (x : X) (k : ℕ) := (Iso.refl _ ⊗ᵢ (restrictExteriorPowerIso (U x).ι k).app M) ≪≫
    @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor (U x).ι) G
      ((_root_.SheafOfModules.exteriorPower X.sheaf k).obj M))
      (isIso_restrictFunctor_μ (U x).ι G ((_root_.SheafOfModules.exteriorPower X.sheaf k).obj M))
  have hcomm (x : X) (k : ℕ) : (eG x k).hom ≫ (restrictFunctor (U x).ι).map (G ◁ koszulDiff s k) =
      (G.restrict (U x).ι ◁ koszulDiff (sU x) k) ≫ (eG x (k + 1)).hom :=
    whiskerLeft_restrict_comm (U x).ι G ((restrictExteriorPowerIso (U x).ι k).app M)
      ((restrictExteriorPowerIso (U x).ι (k + 1)).app M) (koszulDiff s k) (koszulDiff (sU x) k)
      (restrictExteriorPowerIso_comp_koszulDiff (U x).ι s k)
  constructor
  · rw [mono_iff_of_iSup_eq_top U hcov]; intro x
    have h0 : (restrictFunctor (U x).ι).map (G ◁ koszulDiff s 0) =
        (eG x 0).inv ≫ (G.restrict (U x).ι ◁ koszulDiff (sU x) 0) ≫ (eG x 1).hom :=
      (Iso.eq_inv_comp (eG x 0)).mpr (hcomm x 0)
    let f0 := (restrictFunctor (U x).ι).map (G ◁ koszulDiff s 0)
    let l := (eG x 1).inv ≫ (G.restrict (U x).ι ◁ koszulContract (r x) 0) ≫ (eG x 0).hom
    have hl : f0 ≫ l = 𝟙 _ := by
      have hdc : (G.restrict (U x).ι ◁ koszulDiff (sU x) 0) ≫
          (G.restrict (U x).ι ◁ koszulContract (r x) 0) = 𝟙 _ :=
        (whiskerLeft_comp _ _ _).symm.trans ((congrArg (G.restrict (U x).ι ◁ ·)
          (koszulDiff_comp_contract_zero (sU x) (r x) (hsr x))).trans (whiskerLeft_id _ _))
      have hm : (G.restrict (U x).ι ◁ koszulDiff (sU x) 0 ≫ (eG x 1).hom) ≫ l = (eG x 0).hom :=
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc (eG x 1) _)).trans <|
            (Category.assoc _ _ _).symm.trans <|
              (congrArg (· ≫ (eG x 0).hom) hdc).trans (Category.id_comp _)
      exact (congrArg (· ≫ l) h0).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg ((eG x 0).inv ≫ ·) hm).trans (Iso.inv_hom_id (eG x 0))
    exact ⟨fun a b hab ↦
      ((Category.comp_id a).symm.trans ((congrArg (a ≫ ·) hl.symm).trans
        (Category.assoc a f0 l).symm)).trans <|
      (congrArg (· ≫ l) hab).trans <|
      (Category.assoc b f0 l).trans ((congrArg (b ≫ ·) hl).trans (Category.comp_id b))⟩
  · intro k; rw [exact_iff_of_iSup_eq_top U hcov]; intro x
    let SU : ShortComplex (U x : Scheme).Modules := ShortComplex.mk
      (G.restrict (U x).ι ◁ koszulDiff (sU x) k) (G.restrict (U x).ι ◁ koszulDiff (sU x) (k + 1))
      (whiskerLeft_koszulDiff_comp (sU x) (G.restrict (U x).ι) k)
    have hSU : SU.Exact := exact_of_homotopy SU (G.restrict (U x).ι ◁ koszulContract (r x) k)
      (G.restrict (U x).ι ◁ koszulContract (r x) (k + 1)) (by
        dsimp only [SU]
        refine ((congrArg₂ (· + ·) (whiskerLeft_comp _ _ _).symm
          (whiskerLeft_comp _ _ _).symm).trans ?_).trans (whiskerLeft_id _ _)
        have hhom : koszulContract (r x) k ≫ koszulDiff (sU x) k +
            koszulDiff (sU x) (k + 1) ≫ koszulContract (r x) (k + 1) = 𝟙 _ :=
          (add_comm _ _).trans (koszul_homotopy (sU x) (r x) (hsr x) k)
        exact (@MonoidalPreadditive.whiskerLeft_add _ _ _ _
          (TauCeti.SheafOfModules.monoidalPreadditive (U x : Scheme).sheaf)
          (G.restrict (U x).ι) _ _ _ _).symm.trans (congrArg (G.restrict (U x).ι ◁ ·) hhom))
    exact ShortComplex.exact_of_iso (ShortComplex.isoMk (eG x k) (eG x (k + 1)) (eG x (k + 2))
      (hcomm x k) (hcomm x (k + 1))) hSU

/-- **Vanishing of the twisted Koszul Euler characteristic**: for a locally split global section
`s : 𝒪_X ⟶ E` of a bundle `E` of rank `≤ r`, `∑_{k=0}^r (-1)^k χ(G ⊗ ⋀^k E) = 0`. -/
theorem eulerChar_koszul_eq_zero (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (E : FiniteLocallyFreeSheaf X) {r : ℕ} (hr : ∀ x : X, E.rank x ≤ r)
    (s : 𝟙_ X.Modules ⟶ E.obj) (hs : IsLocallySplitSection s) (G : X.Modules)
    (hfin : ∀ j ≤ r, HasFiniteCohom k X
      (G ⊗ (_root_.SheafOfModules.exteriorPower X.sheaf j).obj E.obj)) :
    ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j *
      eulerChar k X (G ⊗ (_root_.SheafOfModules.exteriorPower X.sheaf j).obj E.obj) = 0 := by
  obtain ⟨hmono, hex⟩ := exact_tensorLeft_koszulDiff s hs G
  exact eulerChar_exact_seq_eq_zero k
    (fun j ↦ G ⊗ (_root_.SheafOfModules.exteriorPower X.sheaf j).obj E.obj)
    (fun j ↦ G ◁ koszulDiff s j) (fun j ↦ whiskerLeft_koszulDiff_comp s G j) hmono
    (fun j _ ↦ hex j) ((tensorLeft G).map_isZero
      (isZero_exteriorPower_of_rank_lt E hr (Nat.lt_succ_self r))) hfin

end SheafKoszul
end
end AlgebraicGeometry.BrillNoetherModuli.KoszulComplex

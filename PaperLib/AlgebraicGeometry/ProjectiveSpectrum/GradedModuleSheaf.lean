module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

import Mathlib.Algebra.Module.LocalizedModule.Away
import TauCeti.AlgebraicGeometry.Modules.Localization

/-!
# Sheaves associated with `ℤ`-graded modules on `Proj`

Let `A = ⨁ᵢ 𝒜 i` be an `ℕ`-graded commutative ring and `M = ⨁ₖ ℳ k` be a `ℤ`-graded `A`-module,
meaning `a • m ∈ ℳ (i + k)` whenever `a ∈ 𝒜 i` and `m ∈ ℳ k`. This file constructs the associated
sheaf of `𝒪_{Proj A}`-modules `AlgebraicGeometry.Proj.gradedModuleSheaf 𝒜 ℳ` on `Proj A`,
generalizing `AlgebraicGeometry.Proj.twistingSheaf` from `A(n)` to arbitrary `ℤ`-graded `A`-modules.

When `ℳ` carries `[DirectSum.Decomposition ℳ]`, sections over `D₊(f)` (`f ∈ 𝒜 d`, `d > 0`) are
fractions `m / fᵏ` (`m ∈ ℳ (k * d)`), two fractions agree on `D₊(g)` iff they agree in `M_g`, and
`gradedModuleSheaf 𝒜 ℳ` is quasi-coherent. Without requiring `[DirectSum.Decomposition ℳ]`,
degree-preserving `A`-linear maps induce sheaf morphisms `gradedModuleSheaf.map`, and sectionwise
multiplication by `𝒪(n)` induces `𝒪(n) ⊗ M~ ≅ M(n)~` when degree-one standard opens cover `Proj A`.

## Main declarations

* `AlgebraicGeometry.ProjectiveSpectrum.GradedModuleAction`: compatibility `𝒜 i • ℳ k ≤ ℳ (i + k)`.
* `AlgebraicGeometry.ProjectiveSpectrum.shiftGrading`: the `n`-shifted grading `k ↦ ℳ (k + n)`.
* `AlgebraicGeometry.ProjectiveSpectrum.GradedModuleSheaf.IsFraction`,
  `AlgebraicGeometry.ProjectiveSpectrum.GradedModuleSheaf.isLocallyFraction`: local-fraction
  predicates for sections into `Mₓ`.
* `AlgebraicGeometry.Proj.gradedModuleSheaf`: the associated sheaf `M~` as an `𝒪_{Proj A}`-module.
* `AlgebraicGeometry.Proj.gradedModuleSheaf.const`,
  `AlgebraicGeometry.Proj.gradedModuleSheaf.const_eq_zero_iff`,
  `AlgebraicGeometry.Proj.gradedModuleSheaf.exists_eq_const_basicOpen`: fraction sections and
  their characterization on standard opens.
* `AlgebraicGeometry.Proj.isQuasicoherent_gradedModuleSheaf`: quasi-coherence of `M~`.
* `AlgebraicGeometry.Proj.gradedModuleSheaf.twistingMul`,
  `AlgebraicGeometry.Proj.gradedModuleSheaf.tensorTwistingIso`: the canonical isomorphism
  `𝒪(n) ⊗ M~ ≅ M(n)~` when degree-one standard opens cover `Proj A`.
* `AlgebraicGeometry.Proj.gradedModuleSheaf.map`,
  `AlgebraicGeometry.Proj.gradedModuleSheaf.mapIso`: functoriality in degree-zero `A`-linear maps.
-/

@[expose] public section

noncomputable section

namespace AlgebraicGeometry

open TopCat TopologicalSpace CategoryTheory Opposite

namespace ProjectiveSpectrum

/-- Compatibility of scalar multiplication by an `ℕ`-graded family `𝒜` on a `ℤ`-graded family `ℳ`:
multiplying a degree-`k` element by a degree-`i` scalar lands in degree `i + k`. -/
class GradedModuleAction {A M σ τ : Type*} [SetLike σ A] [SetLike τ M] [SMul A M]
    (𝒜 : ℕ → σ) (ℳ : ℤ → τ) : Prop where
  /-- Scalar multiplication shifts degrees additively. -/
  smul_mem : ∀ ⦃i : ℕ⦄ ⦃k : ℤ⦄ {a : A} {m : M}, a ∈ 𝒜 i → m ∈ ℳ k → a • m ∈ ℳ ((i : ℤ) + k)

/-- The `n`-shifted `ℤ`-grading of a family `ℳ : ℤ → τ`, whose degree-`k` piece is `ℳ (k + n)`. -/
def shiftGrading {τ : Type*} (ℳ : ℤ → τ) (n : ℤ) : ℤ → τ := fun k ↦ ℳ (k + n)

@[simp]
theorem shiftGrading_apply {τ : Type*} (ℳ : ℤ → τ) (n k : ℤ) :
    shiftGrading ℳ n k = ℳ (k + n) := (rfl)

@[simp]
theorem shiftGrading_zero {τ : Type*} (ℳ : ℤ → τ) : shiftGrading ℳ 0 = ℳ := by
  funext k; simp [shiftGrading]

@[simp]
theorem shiftGrading_shiftGrading {τ : Type*} (ℳ : ℤ → τ) (m n : ℤ) :
    shiftGrading (shiftGrading ℳ m) n = shiftGrading ℳ (n + m) := by
  funext k; simp [shiftGrading, add_assoc]

/-- Shifting a `ℤ`-graded module preserves compatibility with the graded ring action. -/
instance instGradedModuleActionShiftGrading {A M σ τ : Type*} [SetLike σ A] [SetLike τ M]
    [SMul A M] (𝒜 : ℕ → σ) (ℳ : ℤ → τ) [GradedModuleAction 𝒜 ℳ] (n : ℤ) :
    GradedModuleAction 𝒜 (shiftGrading ℳ n) where
  smul_mem {_ _ _ _} ha hm := by
    rw [shiftGrading_apply, add_assoc]; exact GradedModuleAction.smul_mem ha hm

/-- Lift an `ℕ`-grading `𝒜` on an additive group `A` to a `ℤ`-grading by setting negative degrees
to `⊥`. -/
def natToIntGrading {A σ : Type*} [AddCommGroup A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) : ℤ → AddSubgroup A := fun k ↦
  if 0 ≤ k then { carrier := 𝒜 k.toNat, zero_mem' := zero_mem _, add_mem' := add_mem,
                  neg_mem' := neg_mem } else ⊥

@[simp]
theorem mem_natToIntGrading_natCast {A σ : Type*} [AddCommGroup A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) (n : ℕ) (a : A) :
    a ∈ natToIntGrading 𝒜 n ↔ a ∈ 𝒜 n := by simp [natToIntGrading]

/-- At a negative degree `k < 0`, `natToIntGrading 𝒜 k` consists only of `0`. -/
theorem mem_natToIntGrading_of_neg {A σ : Type*} [AddCommGroup A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) {k : ℤ} (hk : k < 0) (a : A) :
    a ∈ natToIntGrading 𝒜 k ↔ a = 0 := by simp [natToIntGrading, not_le.2 hk]

/-- Any `ℕ`-graded ring acts compatibly on its `ℤ`-graded extension `natToIntGrading 𝒜`. -/
instance instGradedModuleActionNatToIntGrading {A σ : Type*} [Ring A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [SetLike.GradedMul 𝒜] :
    GradedModuleAction 𝒜 (natToIntGrading 𝒜) where
  smul_mem {i k a m} ha hm := by
    by_cases hk : 0 ≤ k
    · simp only [natToIntGrading, hk, ↓reduceIte, AddSubgroup.mem_mk] at hm
      have hik : 0 ≤ (i : ℤ) + k := by omega
      have htoNat : ((i : ℤ) + k).toNat = i + k.toNat := by omega
      simp only [natToIntGrading, hik, ↓reduceIte, AddSubgroup.mem_mk, smul_eq_mul, htoNat]
      exact SetLike.mul_mem_graded ha hm
    · simp only [natToIntGrading, hk, ↓reduceIte, AddSubgroup.mem_bot] at hm; simp [hm]

section Decomposition

variable {A M σ τ : Type*} [CommRing A] [SetLike σ A] (𝒜 : ℕ → σ)
  [AddCommGroup M] [Module A M] [SetLike τ M] [AddSubgroupClass τ M] (ℳ : ℤ → τ)
  [DirectSum.Decomposition ℳ] [GradedModuleAction 𝒜 ℳ]

private theorem coe_decompose_smul_add_of_left_mem {a : A} {i : ℕ} {k : ℤ} {m : M}
    (ha : a ∈ 𝒜 i) :
    (DirectSum.decompose ℳ (a • m) ((i : ℤ) + k) : M) =
      a • (DirectSum.decompose ℳ m k : M) := by
  classical
  conv_lhs =>
    rw [← DirectSum.sum_support_decompose ℳ m, Finset.smul_sum, DirectSum.decompose_sum,
      DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
  rw [Finset.sum_eq_single k]
  · by_cases hk : k ∈ (DirectSum.decompose ℳ m).support
    · rw [DirectSum.decompose_of_mem_same ℳ (GradedModuleAction.smul_mem ha (SetLike.coe_mem _))]
    · rw [DFinsupp.notMem_support_iff.1 hk]; simp
  · intro l _ hlk
    have hmem := GradedModuleAction.smul_mem ha (SetLike.coe_mem (DirectSum.decompose ℳ m l))
    rw [DirectSum.decompose_of_mem_ne ℳ hmem (by omega)]
  · intro hk; rw [DFinsupp.notMem_support_iff.1 hk]; simp

variable [AddSubgroupClass σ A] [GradedRing 𝒜]

private theorem coe_decompose_smul_add_of_right_mem {a : A} {i : ℕ} {k : ℤ} {m : M}
    (hm : m ∈ ℳ k) :
    (DirectSum.decompose ℳ (a • m) ((i : ℤ) + k) : M) =
      (DirectSum.decompose 𝒜 a i : A) • m := by
  classical
  conv_lhs =>
    rw [← DirectSum.sum_support_decompose 𝒜 a, Finset.sum_smul, DirectSum.decompose_sum,
      DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
  rw [Finset.sum_eq_single i]
  · by_cases hi : i ∈ (DirectSum.decompose 𝒜 a).support
    · rw [DirectSum.decompose_of_mem_same ℳ (GradedModuleAction.smul_mem (SetLike.coe_mem _) hm)]
    · rw [DFinsupp.notMem_support_iff.1 hi]; simp
  · intro j _ hji
    have hmem := GradedModuleAction.smul_mem (SetLike.coe_mem (DirectSum.decompose 𝒜 a j)) hm
    rw [DirectSum.decompose_of_mem_ne ℳ hmem (by omega)]
  · intro hi; rw [DFinsupp.notMem_support_iff.1 hi]; simp

variable {𝒜 ℳ}

/-- Let `g` lie in the irrelevant ideal and `m` be homogeneous. If at every point `x` of `D₊(g)`
`m` is annihilated by an element outside `x`, then `m` is annihilated by a power of `g`. -/
theorem exists_pow_smul_eq_zero {g : A} {k : ℤ} {m : M}
    (hg : g ∈ HomogeneousIdeal.irrelevant 𝒜) (hm : m ∈ ℳ k)
    (h : ∀ x : _root_.ProjectiveSpectrum 𝒜, g ∉ x.asHomogeneousIdeal →
      ∃ c ∉ x.asHomogeneousIdeal, c • m = 0) :
    ∃ N, g ^ N • m = 0 := by
  classical
  let I := (Submodule.span A {m}).annihilator.homogeneousCore 𝒜
  suffices g ∈ I.toIdeal.radical from this.imp fun N hN ↦
    (Submodule.mem_annihilator_span_singleton _ _).1 (Ideal.toIdeal_homogeneousCore_le 𝒜 _ hN)
  refine _root_.ProjectiveSpectrum.mem_radical_of_zeroLocus_subset I.isHomogeneous hg fun x hx ↦ ?_
  rw [_root_.ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  by_contra hgx
  obtain ⟨c, hcx, hc⟩ := h x hgx
  obtain ⟨i, hi⟩ : ∃ i, (DirectSum.decompose 𝒜 c i : A) ∉ x.asHomogeneousIdeal := by
    by_contra! H; exact hcx ((x.asHomogeneousIdeal.isHomogeneous.mem_iff 𝒜).2 H)
  refine hi (hx (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨i, SetLike.coe_mem _⟩
    ((Submodule.mem_annihilator_span_singleton _ _).2 ?_)))
  simpa [hc] using (coe_decompose_smul_add_of_right_mem 𝒜 ℳ (a := c) (i := i) hm).symm

/-- **Gluing homogeneous module fractions.** Let `f ∈ 𝒜 d` (`d > 0`), and let `r x / g x` be
fractions with `r x ∈ ℳ (i x)` and `g x ∈ 𝒜 (i x)` whose standard opens cover `D₊(f)` and satisfy
`g x • r z = g z • r x`. Then some `R ∈ ℳ (k * d)` satisfies `g x • R = fᵏ • r x` for all `x`. -/
theorem exists_smul_eq_pow_smul {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) {ι : Type*}
    {i : ι → ℕ} {r : ι → M} {g : ι → A} (hr : ∀ x, r x ∈ ℳ (i x : ℤ)) (hg : ∀ x, g x ∈ 𝒜 (i x))
    (hcover : ∀ y : _root_.ProjectiveSpectrum 𝒜, f ∉ y.asHomogeneousIdeal →
      ∃ x, g x ∉ y.asHomogeneousIdeal)
    (hcompat : ∀ x z, g x • r z = g z • r x) :
    ∃ (k : ℕ) (R : M), R ∈ ℳ ((k * d : ℕ) : ℤ) ∧ ∀ x, g x • R = f ^ k • r x := by
  obtain ⟨k, hk⟩ : f ∈ (Ideal.span (Set.range g)).radical := by
    refine _root_.ProjectiveSpectrum.mem_radical_of_zeroLocus_subset (Ideal.homogeneous_span _ _ ?_)
      (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hf) fun y hy ↦ ?_
    · rintro _ ⟨x, rfl⟩; exact ⟨_, hg x⟩
    rw [_root_.ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    by_contra hfy; obtain ⟨x, hx⟩ := hcover y hfy; exact hx (hy (Ideal.subset_span ⟨x, rfl⟩))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hk
  refine ⟨k, _, SetLike.coe_mem (DirectSum.decompose ℳ (c.sum fun z a ↦ a • r z) (k * d : ℕ)),
    fun x ↦ ?_⟩
  have hmem : f ^ k • r x ∈ ℳ ((i x : ℤ) + ((k * d : ℕ) : ℤ)) := by
    convert GradedModuleAction.smul_mem (SetLike.pow_mem_graded k hf) (hr x) using 2
    simp only [smul_eq_mul]; omega
  have hsum : g x • (c.sum fun z a ↦ a • r z) = f ^ k • r x := by
    calc g x • (c.sum fun z a ↦ a • r z)
        = ∑ z ∈ c.support, c z • (g x • r z) := by
          rw [Finsupp.sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
      _ = (∑ z ∈ c.support, c z * g z) • r x := by
          rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun z _ ↦ by rw [hcompat x z, mul_smul]
      _ = f ^ k • r x := by rw [← hc, Finsupp.sum]; rfl
  rw [← coe_decompose_smul_add_of_left_mem 𝒜 ℳ (hg x), hsum,
    DirectSum.decompose_of_mem_same ℳ hmem]

end Decomposition

namespace GradedModuleSheaf

universe u

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable (M : Type u) {τ : Type*} [AddCommGroup M] [Module A M] [SetLike τ M]

/-- The localization of `M` at the homogeneous prime ideal of a point of `Proj A`. -/
abbrev Localizations (x : _root_.ProjectiveSpectrum 𝒜) : Type u :=
  LocalizedModule x.asHomogeneousIdeal.toIdeal.primeCompl M

variable {M} (ℳ : ℤ → τ)

/-- A dependent function on `U` is a *fraction* of `ℳ` if it equals `m / s` (`m ∈ ℳ i`, `s ∈ 𝒜 i`).
-/
def IsFraction {U : Opens (_root_.ProjectiveSpectrum.top 𝒜)}
    (f : ∀ x : U, Localizations 𝒜 M x.1) : Prop :=
  ∃ (i : ℕ) (m : ℳ (i : ℤ)) (s : 𝒜 i) (hs : ∀ x : U, (s : A) ∉ x.1.asHomogeneousIdeal.toIdeal),
    ∀ x : U, f x = LocalizedModule.mk m.1 ⟨s.1, hs x⟩

/-- Unfolding lemma for `IsFraction`. -/
theorem isFraction_def {U : Opens (_root_.ProjectiveSpectrum.top 𝒜)}
    (f : ∀ x : U, Localizations 𝒜 M x.1) :
    IsFraction 𝒜 ℳ f ↔ ∃ (i : ℕ) (m : ℳ (i : ℤ)) (s : 𝒜 i)
      (hs : ∀ x : U, (s : A) ∉ x.1.asHomogeneousIdeal.toIdeal),
      ∀ x : U, f x = LocalizedModule.mk m.1 ⟨s.1, hs x⟩ := (Iff.rfl)

/-- Being a fraction of `ℳ` is preserved by restriction to smaller opens. -/
def isFractionPrelocal :
    PrelocalPredicate fun x : _root_.ProjectiveSpectrum.top 𝒜 ↦ Localizations 𝒜 M x where
  pred f := IsFraction 𝒜 ℳ f
  res := by rintro V U i f ⟨a, m, s, hs, w⟩; exact ⟨a, m, s, (hs <| i ·), (w <| i ·)⟩

/-- The local predicate of being locally a fraction of `ℳ`. -/
def isLocallyFraction :
    LocalPredicate fun x : _root_.ProjectiveSpectrum.top 𝒜 ↦ Localizations 𝒜 M x :=
  (isFractionPrelocal 𝒜 ℳ).sheafify

variable {𝒜 ℳ}

/-- Pointwise scalar multiplication of a local fraction of `ℳ` by a local fraction of degree `n`
yields a local fraction of `shiftGrading ℳ n`. -/
theorem isLocallyFraction_smul_twisting [GradedModuleAction 𝒜 ℳ] {n : ℤ}
    {U : Opens (_root_.ProjectiveSpectrum.top 𝒜)}
    {f : ∀ x : U, TwistingSheaf.Localizations 𝒜 x.1} {g : ∀ x : U, Localizations 𝒜 M x.1}
    (hf : (TwistingSheaf.isLocallyFraction 𝒜 n).pred f)
    (hg : (isLocallyFraction 𝒜 ℳ).pred g) :
    (isLocallyFraction 𝒜 (shiftGrading ℳ n)).pred (fun x ↦ f x • g x) := fun x ↦ by
  obtain ⟨Va, ma, ia, ia', ja, hja, ra, sa, hsa, wa⟩ := hf x
  obtain ⟨Vb, mb, ib, ib', mb', sb, hsb, wb⟩ := hg x
  exact ⟨Va ⊓ Vb, ⟨ma, mb⟩, Opens.infLELeft _ _ ≫ ia, ia' + ib',
    ⟨ra.1 • mb'.1, by
      rw [shiftGrading_apply]; convert GradedModuleAction.smul_mem ra.2 mb'.2 using 2; omega⟩,
    ⟨sa.1 * sb.1, SetLike.mul_mem_graded sa.2 sb.2⟩,
    fun y h ↦ (y.1.isPrime.mem_or_mem h).elim (hsa ⟨y.1, y.2.1⟩) (hsb ⟨y.1, y.2.2⟩),
    fun y ↦ (congrArg₂ (· • ·) (wa ⟨y.1, y.2.1⟩) (wb ⟨y.1, y.2.2⟩)).trans
      (LocalizedModule.mk_smul_mk ..)⟩

variable [AddSubgroupClass τ M]

/-- The zero function is locally a fraction of `ℳ`. -/
theorem isLocallyFraction_zero (U : Opens (_root_.ProjectiveSpectrum.top 𝒜)) :
    (isLocallyFraction 𝒜 ℳ).pred (0 : ∀ x : U, Localizations 𝒜 M x.1) := fun x ↦
  ⟨U, x.2, 𝟙 U, 0, 0, ⟨1, SetLike.GradedOne.one_mem⟩, fun y ↦ y.1.isPrime.one_notMem,
    fun _ ↦ (LocalizedModule.zero_mk _).symm⟩

/-- The sum of two local fractions of `ℳ` is a local fraction of `ℳ`. -/
theorem isLocallyFraction_add [GradedModuleAction 𝒜 ℳ] {U : Opens (_root_.ProjectiveSpectrum.top 𝒜)}
    {f g : ∀ x : U, Localizations 𝒜 M x.1} (hf : (isLocallyFraction 𝒜 ℳ).pred f)
    (hg : (isLocallyFraction 𝒜 ℳ).pred g) : (isLocallyFraction 𝒜 ℳ).pred (f + g) := fun x ↦ by
  obtain ⟨Va, ma_mem, ia, ia', ma, sa, hsa, wa⟩ := hf x
  obtain ⟨Vb, mb_mem, ib, ib', mb, sb, hsb, wb⟩ := hg x
  exact ⟨Va ⊓ Vb, ⟨ma_mem, mb_mem⟩, Opens.infLELeft _ _ ≫ ia, ia' + ib',
    ⟨sb.1 • ma.1 + sa.1 • mb.1, add_mem
      (by simpa [add_comm] using GradedModuleAction.smul_mem sb.2 ma.2)
      (by simpa [Nat.cast_add] using GradedModuleAction.smul_mem sa.2 mb.2)⟩,
    ⟨sa.1 * sb.1, SetLike.mul_mem_graded sa.2 sb.2⟩,
    fun y h ↦ (y.1.isPrime.mem_or_mem h).elim (hsa ⟨y.1, y.2.1⟩) (hsb ⟨y.1, y.2.2⟩),
    fun y ↦ (congrArg₂ (· + ·) (wa ⟨y.1, y.2.1⟩) (wb ⟨y.1, y.2.2⟩)).trans
      (by rw [LocalizedModule.mk_add_mk]; rfl)⟩

/-- The negation of a local fraction of `ℳ` is a local fraction of `ℳ`. -/
theorem isLocallyFraction_neg {U : Opens (_root_.ProjectiveSpectrum.top 𝒜)}
    {f : ∀ x : U, Localizations 𝒜 M x.1} (hf : (isLocallyFraction 𝒜 ℳ).pred f) :
    (isLocallyFraction 𝒜 ℳ).pred (-f) := fun x ↦ by
  obtain ⟨V, m, i, a, r, s, hs, w⟩ := hf x
  exact ⟨V, m, i, a, -r, s, hs, fun y ↦ (congrArg Neg.neg (w y)).trans LocalizedModule.mk_neg.symm⟩

variable (𝒜 ℳ) [GradedModuleAction 𝒜 ℳ]

/-- The local fractions of `ℳ` on `U`, as an additive subgroup of dependent functions into `Mₓ`. -/
def sectionsAddSubgroup (U : Opens (_root_.ProjectiveSpectrum.top 𝒜)) :
    AddSubgroup (∀ x : U, Localizations 𝒜 M x.1) where
  carrier := {f | (isLocallyFraction 𝒜 ℳ).pred f}
  zero_mem' := isLocallyFraction_zero U
  add_mem' := isLocallyFraction_add
  neg_mem' := isLocallyFraction_neg

/-- Sections of the structure sheaf of `Proj` act on local fractions of `ℳ` pointwise. -/
instance sectionsAddSubgroup.smul (U : Opens (_root_.ProjectiveSpectrum.top 𝒜)) :
    SMul Γ(Proj 𝒜, U) (sectionsAddSubgroup 𝒜 ℳ U) where
  smul a f := ⟨fun x ↦ (a.1 x).val • f.1 x, by
    have h := isLocallyFraction_smul_twisting (TwistingSheaf.isLocallyFraction_val a) f.2
    rw [shiftGrading_zero] at h; exact h⟩

/-- The local fractions of `ℳ` on `U` form a module over `Γ(Proj 𝒜, U)`. -/
instance sectionsAddSubgroup.module (U : Opens (_root_.ProjectiveSpectrum.top 𝒜)) :
    Module Γ(Proj 𝒜, U) (sectionsAddSubgroup 𝒜 ℳ U) where
  one_smul f := Subtype.ext <| funext fun x ↦
    (congrArg (· • f.1 x) HomogeneousLocalization.val_one).trans (one_smul _ _)
  mul_smul _ _ f := Subtype.ext <| funext fun x ↦
    (congrArg (· • f.1 x) (HomogeneousLocalization.val_mul _ _)).trans (mul_smul _ _ _)
  smul_zero _ := Subtype.ext <| funext fun _ ↦ smul_zero _
  smul_add _ _ _ := Subtype.ext <| funext fun _ ↦ smul_add _ _ _
  add_smul _ _ f := Subtype.ext <| funext fun x ↦
    (congrArg (· • f.1 x) (HomogeneousLocalization.val_add _ _)).trans (add_smul _ _ _)
  zero_smul f := Subtype.ext <| funext fun x ↦
    (congrArg (· • f.1 x) HomogeneousLocalization.val_zero).trans (zero_smul _ _)

/-- The associated sheaf `M~` as a sheaf of types. -/
def gradedModuleSheafInType : Sheaf (Type u) (_root_.ProjectiveSpectrum.top 𝒜) :=
  subsheafToTypes (isLocallyFraction 𝒜 ℳ)

/-- The associated presheaf `M~` as a presheaf of abelian groups. -/
def gradedModulePresheafInAb : (Opens (_root_.ProjectiveSpectrum.top 𝒜))ᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (sectionsAddSubgroup 𝒜 ℳ U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun f := ⟨fun x ↦ f.1 (i.unop x), (isLocallyFraction 𝒜 ℳ).res i.unop f.1 f.2⟩
      map_zero' := rfl, map_add' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The presheaf of abelian groups `M~` has `gradedModuleSheafInType` as underlying presheaf. -/
def gradedModulePresheafInAbCompForget :
    gradedModulePresheafInAb 𝒜 ℳ ⋙ forget Ab ≅ (gradedModuleSheafInType 𝒜 ℳ).obj :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- The associated presheaf `M~` as a presheaf of modules over the structure sheaf of `Proj`. -/
def gradedModulePresheaf : PresheafOfModules.{u} (Proj 𝒜).ringCatSheaf.obj :=
  let (U : (Proj 𝒜).Opensᵒᵖ) :
      Module ((Proj 𝒜).ringCatSheaf.obj.obj U) ((gradedModulePresheafInAb 𝒜 ℳ).obj U) :=
    sectionsAddSubgroup.module 𝒜 ℳ U.unop
  .ofPresheaf (gradedModulePresheafInAb 𝒜 ℳ) fun _ _ _ _ _ ↦ rfl

end GradedModuleSheaf

end ProjectiveSpectrum

open _root_.AlgebraicGeometry.ProjectiveSpectrum
open _root_.AlgebraicGeometry.ProjectiveSpectrum.GradedModuleSheaf

namespace Proj

universe u

variable {A M : Type u} {σ τ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable [AddCommGroup M] [Module A M] [SetLike τ M] [AddSubgroupClass τ M] (ℳ : ℤ → τ)
variable [GradedModuleAction 𝒜 ℳ]

/-- The **sheaf associated with a `ℤ`-graded module** `M = ⨁ₖ ℳ k` on `Proj A`: the sheaf of
`𝒪_{Proj A}`-modules whose sections over `U` are the dependent functions `x ↦ f x ∈ Mₓ` on `U`
which are locally fractions `m / s` with `m ∈ ℳ i` and `s ∈ 𝒜 i`. -/
def gradedModuleSheaf : (Proj 𝒜).Modules where
  val := gradedModulePresheaf 𝒜 ℳ
  isSheaf := (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).2
    (TopCat.Presheaf.isSheaf_of_iso (gradedModulePresheafInAbCompForget 𝒜 ℳ).symm
      (gradedModuleSheafInType 𝒜 ℳ).2)

namespace gradedModuleSheaf

variable {𝒜 ℳ} {U V : (Proj 𝒜).Opens}

/-- A section of `M~` is determined by its values in the localizations. -/
@[ext]
theorem ext {s t : Γ(gradedModuleSheaf 𝒜 ℳ, U)} (h : ∀ x : U, s.1 x = t.1 x) : s = t :=
  Subtype.ext (funext h)

@[simp]
theorem res_apply (i : V ⟶ U) (s : Γ(gradedModuleSheaf 𝒜 ℳ, U)) (x : V) :
    ((gradedModuleSheaf 𝒜 ℳ).presheaf.map i.op s).1 x = s.1 (i x) := (rfl)

@[simp]
theorem zero_apply (x : U) : (0 : Γ(gradedModuleSheaf 𝒜 ℳ, U)).1 x = 0 := (rfl)

@[simp]
theorem add_apply (s t : Γ(gradedModuleSheaf 𝒜 ℳ, U)) (x : U) : (s + t).1 x = s.1 x + t.1 x := (rfl)

@[simp]
theorem neg_apply (s : Γ(gradedModuleSheaf 𝒜 ℳ, U)) (x : U) : (-s).1 x = -s.1 x := (rfl)

@[simp]
theorem sub_apply (s t : Γ(gradedModuleSheaf 𝒜 ℳ, U)) (x : U) : (s - t).1 x = s.1 x - t.1 x := (rfl)

/-- Sections of the structure sheaf act on sections of `M~` pointwise, through `A_{(x)} → A_x`. -/
@[simp]
theorem smul_apply (a : Γ(Proj 𝒜, U)) (s : Γ(gradedModuleSheaf 𝒜 ℳ, U)) (x : U) :
    (a • s).1 x = (a.1 x).val • s.1 x := (rfl)

/-- The section `m / s` of `M~` on an open `U ≤ basicOpen 𝒜 s`, for `m ∈ ℳ i` and `s ∈ 𝒜 i`. -/
def const {i : ℕ} (m : M) (s : A) (hm : m ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i)
    (U : (Proj 𝒜).Opens) (hU : U ≤ basicOpen 𝒜 s) : Γ(gradedModuleSheaf 𝒜 ℳ, U) :=
  ⟨fun x ↦ LocalizedModule.mk m ⟨s, hU x.2⟩,
    fun x ↦ ⟨U, x.2, 𝟙 U, i, ⟨m, hm⟩, ⟨s, hs⟩, fun y ↦ hU y.2, fun _ ↦ rfl⟩⟩

@[simp]
theorem const_apply {i : ℕ} (m : M) (s : A) (hm : m ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i)
    (hU : U ≤ basicOpen 𝒜 s) (x : U) :
    (const m s hm hs U hU).1 x = LocalizedModule.mk m ⟨s, hU x.2⟩ := (rfl)

@[simp]
theorem res_const {i : ℕ} (m : M) (s : A) (hm : m ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i)
    (hU : U ≤ basicOpen 𝒜 s) (iVU : V ⟶ U) :
    (gradedModuleSheaf 𝒜 ℳ).presheaf.map iVU.op (const m s hm hs U hU) =
      const m s hm hs V (iVU.le.trans hU) := (rfl)

@[simp]
theorem const_zero {i : ℕ} (s : A) (hm : (0 : M) ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i)
    (hU : U ≤ basicOpen 𝒜 s) : const 0 s hm hs U hU = 0 := ext fun _ ↦ LocalizedModule.zero_mk _

@[simp]
theorem neg_const {i : ℕ} (m : M) (s : A) (hm : m ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i)
    (hU : U ≤ basicOpen 𝒜 s) : -const m s hm hs U hU = const (-m) s (neg_mem hm) hs U hU :=
  ext fun _ ↦ LocalizedModule.mk_neg.symm

/-- Sections `m / s` and `m' / s` with the same denominator add up to `(m + m') / s`. -/
@[simp]
theorem const_add {i : ℕ} (m m' : M) (s : A) (hm : m ∈ ℳ (i : ℤ)) (hm' : m' ∈ ℳ (i : ℤ))
    (hs : s ∈ 𝒜 i) (hU : U ≤ basicOpen 𝒜 s) :
    const m s hm hs U hU + const m' s hm' hs U hU = const (m + m') s (add_mem hm hm') hs U hU :=
  ext fun _ ↦ by
    rw [add_apply, const_apply, const_apply, const_apply, LocalizedModule.mk_add_mk]
    exact LocalizedModule.mk_eq.2 ⟨1, by simp [Submonoid.smul_def, mul_smul, smul_add]⟩

/-- The difference of `m / s` and `m' / s'` is `(s' • m - s • m') / (s * s')`. -/
theorem const_sub_const {i i' : ℕ} {m m' : M} {s s' : A} (hm : m ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i)
    (hm' : m' ∈ ℳ (i' : ℤ)) (hs' : s' ∈ 𝒜 i') (hU : U ≤ basicOpen 𝒜 s)
    (hU' : U ≤ basicOpen 𝒜 s') :
    const m s hm hs U hU - const m' s' hm' hs' U hU' =
      const (i := i + i') (s' • m - s • m') (s * s')
        (sub_mem (by simpa [add_comm] using GradedModuleAction.smul_mem hs' hm)
          (by simpa [Nat.cast_add] using GradedModuleAction.smul_mem hs hm'))
        (SetLike.mul_mem_graded hs hs') U
        (fun x hx ↦ by simpa [basicOpen_mul] using And.intro (hU hx) (hU' hx)) :=
  ext fun _ ↦ by
    rw [sub_apply, sub_eq_add_neg, const_apply, const_apply, const_apply, ← LocalizedModule.mk_neg,
      LocalizedModule.mk_add_mk, smul_neg, ← sub_eq_add_neg]; rfl

/-- The sections `m / s` and `m' / s'` agree if `s' • m = s • m'`. -/
theorem const_ext {i i' : ℕ} {m m' : M} {s s' : A} (hm : m ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i)
    (hm' : m' ∈ ℳ (i' : ℤ)) (hs' : s' ∈ 𝒜 i') (hU : U ≤ basicOpen 𝒜 s)
    (hU' : U ≤ basicOpen 𝒜 s') (e : s' • m = s • m') :
    const m s hm hs U hU = const m' s' hm' hs' U hU' :=
  ext fun _ ↦ by
    rw [const_apply, const_apply, LocalizedModule.mk_eq]; exact ⟨1, by simp [Submonoid.smul_def, e]⟩

/-- Every section of `M~` is locally of the form `m / s`. -/
theorem exists_const (s : Γ(gradedModuleSheaf 𝒜 ℳ, U)) (x : Proj 𝒜) (hx : x ∈ U) :
    ∃ (V : (Proj 𝒜).Opens) (_ : x ∈ V) (iVU : V ⟶ U) (i : ℕ)
      (m : M) (t : A) (hm : m ∈ ℳ (i : ℤ)) (ht : t ∈ 𝒜 i) (hV : V ≤ basicOpen 𝒜 t),
      (gradedModuleSheaf 𝒜 ℳ).presheaf.map iVU.op s = const m t hm ht V hV := by
  obtain ⟨V, hxV, iVU, i, m, t, ht, w⟩ := s.2 ⟨x, hx⟩
  exact ⟨V, hxV, iVU, i, m, t, m.2, t.2, fun y hy ↦ ht ⟨y, hy⟩, ext fun y ↦ w y⟩

/-- Every section of `M~` is, near each point `x`, a fraction `m / g` on `D₊(g) ∋ x` (`deg g > 0`).
-/
theorem locally_const_basicOpen (s : Γ(gradedModuleSheaf 𝒜 ℳ, U)) (x : Proj 𝒜) (hx : x ∈ U) :
    ∃ (i : ℕ) (m : M) (g : A) (hm : m ∈ ℳ (i : ℤ)) (hg : g ∈ 𝒜 i)
      (iU : basicOpen 𝒜 g ⟶ U), 0 < i ∧ x ∈ basicOpen 𝒜 g ∧
        (gradedModuleSheaf 𝒜 ℳ).presheaf.map iU.op s = const m g hm hg _ le_rfl := by
  obtain ⟨V, hxV, iVU, i, m, t, hm, ht, hV, hs⟩ := exists_const s x hx
  obtain ⟨_, ⟨a, rfl⟩, hxa, haV⟩ := Opens.isBasis_iff_nbhd.1 (isBasis_basicOpen 𝒜) hxV
  obtain ⟨k, hk⟩ : ∃ k, x ∈ basicOpen 𝒜 (GradedRing.proj 𝒜 k a) := by
    simpa [basicOpen_eq_iSup_proj 𝒜 a] using hxa
  obtain ⟨l, hl, p, hp, hpx⟩ := _root_.ProjectiveSpectrum.exists_le_mem_notMem (𝒜 := 𝒜) x 1
  have hproj : GradedRing.proj 𝒜 k a ∈ 𝒜 k := SetLike.coe_mem _
  have hg : t * GradedRing.proj 𝒜 k a * p ∈ 𝒜 (i + k + l) :=
    SetLike.mul_mem_graded (SetLike.mul_mem_graded ht hproj) hp
  have hgV : basicOpen 𝒜 (t * GradedRing.proj 𝒜 k a * p) ≤ V := fun y hy ↦ by
    simp only [basicOpen_mul, Opens.mem_inf] at hy
    exact haV ((basicOpen_eq_iSup_proj 𝒜 a).ge (Opens.mem_iSup.2 ⟨k, hy.1.2⟩))
  have hm' : (GradedRing.proj 𝒜 k a * p) • m ∈ ℳ ((i + k + l : ℕ) : ℤ) := by
    convert GradedModuleAction.smul_mem (SetLike.mul_mem_graded hproj hp) hm using 2
    push_cast; omega
  refine ⟨i + k + l, (GradedRing.proj 𝒜 k a * p) • m, _, hm', hg, homOfLE hgV ≫ iVU,
    by omega, by simpa [basicOpen_mul] using ⟨⟨hV hxV, hk⟩, hpx⟩, ?_⟩
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hs, res_const]
  exact const_ext _ _ _ _ _ _ (by rw [← mul_smul]; congr 1; ring)

section BasicOpen

variable {g : A}

/-- **Fractions vanishing on a standard open.** For `g` in the irrelevant ideal, `m / s` vanishes on
`D₊(g)` iff `m` is killed by a power of `g`. -/
theorem const_eq_zero_iff [DirectSum.Decomposition ℳ]
    (hg : g ∈ HomogeneousIdeal.irrelevant 𝒜) {i : ℕ} {m : M} {s : A}
    (hm : m ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i) (hU : basicOpen 𝒜 g ≤ basicOpen 𝒜 s) :
    const m s hm hs (basicOpen 𝒜 g) hU = 0 ↔ ∃ N, g ^ N • m = 0 := by
  refine ⟨fun h0 ↦ exists_pow_smul_eq_zero hg hm fun x hx ↦ ?_, fun ⟨N, hN⟩ ↦ ext fun x ↦ ?_⟩
  · have e := (const_apply m s hm hs hU ⟨x, hx⟩).symm.trans
      (congr($h0.1 ⟨x, hx⟩).trans (zero_apply _))
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at e
    obtain ⟨⟨c, hc⟩, hcm⟩ := e
    exact ⟨c, hc, by simpa [Submonoid.smul_def] using hcm⟩
  · refine (const_apply m s hm hs hU x).trans (Eq.trans ?_ (zero_apply x).symm)
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
    exact ⟨⟨g ^ N, fun hgN ↦ x.2 (x.1.isPrime.mem_of_pow_mem N hgN)⟩,
      by simp [Submonoid.smul_def, hN]⟩

/-- **Equality of fractions on a standard open.** For `g` in the irrelevant ideal, `m / s` and
`m' / s'` agree on `D₊(g)` iff `s' • m - s • m'` is killed by a power of `g`. -/
theorem const_eq_const_iff [DirectSum.Decomposition ℳ]
    (hg : g ∈ HomogeneousIdeal.irrelevant 𝒜) {i i' : ℕ} {m m' : M} {s s' : A}
    (hm : m ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i) (hm' : m' ∈ ℳ (i' : ℤ)) (hs' : s' ∈ 𝒜 i')
    (hU : basicOpen 𝒜 g ≤ basicOpen 𝒜 s) (hU' : basicOpen 𝒜 g ≤ basicOpen 𝒜 s') :
    const m s hm hs (basicOpen 𝒜 g) hU = const m' s' hm' hs' (basicOpen 𝒜 g) hU' ↔
      ∃ N, g ^ N • (s' • m - s • m') = 0 := by
  rw [← sub_eq_zero, const_sub_const, const_eq_zero_iff hg]

/-- **Sections of `M~` over a standard open.** For `f ∈ 𝒜 d` (`d > 0`), every section of `M~` over
`D₊(f)` is a fraction `m / fᵏ` with `m ∈ ℳ (k * d)`. -/
theorem exists_eq_const_basicOpen [DirectSum.Decomposition ℳ] {f : A} {d : ℕ} (hf : f ∈ 𝒜 d)
    (hd : 0 < d) (s : Γ(gradedModuleSheaf 𝒜 ℳ, basicOpen 𝒜 f)) :
    ∃ (k : ℕ) (m : M) (hm : m ∈ ℳ ((k * d : ℕ) : ℤ)),
      s = const m (f ^ k) hm (by simpa [mul_comm] using SetLike.pow_mem_graded k hf)
        (basicOpen 𝒜 f) (fun x hx hfk ↦ hx (x.isPrime.mem_of_pow_mem k hfk)) := by
  choose i r g hr hg iU hi hxg H using fun x : basicOpen 𝒜 f ↦ locally_const_basicOpen s x.1 x.2
  have hN (x y : basicOpen 𝒜 f) : ∃ N, (g x * g y) ^ N • (g y • r x - g x • r y) = 0 := by
    have hle := (basicOpen_mul 𝒜 (g x) (g y)).le
    have e : (gradedModuleSheaf 𝒜 ℳ).presheaf.map (homOfLE (hle.trans inf_le_left)).op
        ((gradedModuleSheaf 𝒜 ℳ).presheaf.map (iU x).op s) =
        (gradedModuleSheaf 𝒜 ℳ).presheaf.map (homOfLE (hle.trans inf_le_right)).op
          ((gradedModuleSheaf 𝒜 ℳ).presheaf.map (iU y).op s) := ext fun _ ↦ rfl
    rwa [H x, H y, res_const, res_const, const_eq_const_iff
      (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (by have := hi x; omega)
        (SetLike.mul_mem_graded (hg x) (hg y)))] at e
  choose N hN using hN
  obtain ⟨t, ht⟩ := (isAffineOpen_basicOpen 𝒜 f hf hd).isCompact.elim_finite_subcover
    (fun x ↦ (basicOpen 𝒜 (g x) : Set (Proj 𝒜))) (fun _ ↦ (basicOpen 𝒜 _).2)
    (fun x hx ↦ Set.mem_iUnion_of_mem ⟨x, hx⟩ (hxg _))
  have hcover (y : basicOpen 𝒜 f) : ∃ x : t, y.1 ∈ basicOpen 𝒜 (g x) := by
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (ht y.2); exact ⟨⟨x, hxt⟩, hyx⟩
  let M₀ := (t ×ˢ t).sup fun p ↦ N p.1 p.2
  have hnorm (x z : t) :
      g x ^ (M₀ + 1) • (g z ^ M₀ • r z) = g z ^ (M₀ + 1) • (g x ^ M₀ • r x) := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le
      ((t ×ˢ t).le_sup (f := fun p ↦ N p.1 p.2) (b := ⟨z, x⟩) (by simp))
    have hc' : c + N z x = M₀ := by have hM : M₀ = N z x + c := hc; omega
    have hkill := congrArg ((g z * g x) ^ c • ·) (hN z x)
    rw [smul_zero, ← mul_smul, ← pow_add, hc', smul_sub, sub_eq_zero, mul_pow] at hkill
    calc g x ^ (M₀ + 1) • (g z ^ M₀ • r z)
        = (g z ^ M₀ * g x ^ M₀) • (g x • r z) := by
          rw [pow_succ', ← mul_smul, ← mul_smul]; congr 1; ring
      _ = (g z ^ M₀ * g x ^ M₀) • (g z • r x) := by rw [hkill]
      _ = g z ^ (M₀ + 1) • (g x ^ M₀ • r x) := by
          rw [pow_succ', ← mul_smul, ← mul_smul]; congr 1; ring
  obtain ⟨k, R, hR, hgR⟩ := exists_smul_eq_pow_smul hf hd (ι := t)
    (i := fun x ↦ (M₀ + 1) * i x) (r := fun x ↦ g x ^ M₀ • r x) (g := fun x ↦ g x ^ (M₀ + 1))
    (fun x ↦ by
      simpa [add_mul, mul_comm M₀, Nat.cast_add, Nat.cast_mul] using
        GradedModuleAction.smul_mem (SetLike.pow_mem_graded M₀ (hg x)) (hr x))
    (fun x ↦ by simpa using SetLike.pow_mem_graded (M₀ + 1) (hg x))
    (fun y hfy ↦ (hcover ⟨y, hfy⟩).imp fun x hx hgx ↦ hx (y.isPrime.mem_of_pow_mem _ hgx)) hnorm
  refine ⟨k, R, hR, ext fun y ↦ ?_⟩
  obtain ⟨x, hyx⟩ := hcover y
  have e := res_apply (iU x) s ⟨y.1, hyx⟩
  rw [H x, const_apply] at e
  refine e.symm.trans (Eq.trans ?_ (const_apply R (f ^ k) hR _ _ y).symm)
  rw [LocalizedModule.mk_eq]
  refine ⟨⟨g x ^ M₀, fun hgM ↦ hyx (y.1.isPrime.mem_of_pow_mem M₀ hgM)⟩, ?_⟩
  simp only [Submonoid.smul_def]
  rw [smul_comm (g x ^ M₀) (f ^ k), ← hgR x, ← mul_smul, ← pow_succ]

end BasicOpen

section Quasicoherent

private theorem smul_basicOpen_apply {U : (Proj 𝒜).Opens} (b c : Γ(Proj 𝒜, U))
    (t : Γ(gradedModuleSheaf 𝒜 ℳ, (Proj 𝒜).basicOpen b)) (x : (Proj 𝒜).basicOpen b) :
    (c • t).1 x = (c.1 ⟨x.1, (Proj 𝒜).basicOpen_le b x.2⟩).val • t.1 x := (rfl)

variable {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) {k : ℕ} {g : A} (hg : g ∈ 𝒜 (k • d))

private theorem val_awayToSection_mk_pow_apply (N : ℕ) (y : basicOpen 𝒜 f) :
    (((awayToSection 𝒜 f (HomogeneousLocalization.Away.mk 𝒜 hf k g hg)) ^ N).1 y).val =
      Localization.mk g ⟨f ^ k, fun h ↦ y.2 (y.1.isPrime.mem_of_pow_mem k h)⟩ ^ N :=
  (congrArg HomogeneousLocalization.val (Proj.pow_apply _ _ _ N)).trans
    ((HomogeneousLocalization.val_pow _ _).trans
      (congrArg (· ^ N) (val_awayToSection_mk_apply ..)))

private theorem exists_pow_smul_eq_basicOpenRestrict [DirectSum.Decomposition ℳ] (hd : 0 < d)
    (t : Γ(gradedModuleSheaf 𝒜 ℳ,
      (Proj 𝒜).basicOpen (awayToSection 𝒜 f (HomogeneousLocalization.Away.mk 𝒜 hf k g hg)))) :
    ∃ (m : ℕ) (s : Γ(gradedModuleSheaf 𝒜 ℳ, basicOpen 𝒜 f)),
      awayToSection 𝒜 f (HomogeneousLocalization.Away.mk 𝒜 hf k g hg) ^ m • t =
        (gradedModuleSheaf 𝒜 ℳ).basicOpenRestrict
          (awayToSection 𝒜 f (HomogeneousLocalization.Away.mk 𝒜 hf k g hg)) s := by
  have hV := basicOpen_awayToSection_mk hf k g hg
  obtain ⟨m, R, hR, ht⟩ := exists_eq_const_basicOpen (SetLike.mul_mem_graded hf hg) (by omega)
    ((gradedModuleSheaf 𝒜 ℳ).presheaf.map (homOfLE hV.ge).op t)
  have hR' : R ∈ ℳ (((m * (k + 1)) • d : ℕ) : ℤ) := by
    convert hR using 2; simp only [smul_eq_mul]; push_cast; ring
  refine ⟨m, const R (f ^ (m * (k + 1))) hR' (SetLike.pow_mem_graded _ hf) _
    (fun x hx h ↦ hx (x.isPrime.mem_of_pow_mem _ h)), ?_⟩
  refine Eq.trans ?_ ((Scheme.Modules.basicOpenRestrict_apply _ _ _).trans (res_const ..)).symm
  refine ext fun x ↦ ?_
  have hx : x.1 ∈ basicOpen 𝒜 (f * g) := hV ▸ x.2
  have e : t.1 x = _ := (res_apply _ t ⟨x.1, hx⟩).symm.trans
    (congr($ht.1 ⟨x.1, hx⟩).trans (const_apply ..))
  refine (smul_basicOpen_apply _ _ t x).trans (Eq.trans ?_ (const_apply ..).symm)
  refine (congrArg₂ (· • ·)
    (val_awayToSection_mk_pow_apply hf hg m ⟨x.1, (Proj 𝒜).basicOpen_le _ x.2⟩) e).trans ?_
  rw [Localization.mk_pow, LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  simp only [Submonoid.smul_def, one_smul, ← mul_smul]
  congr 1; change f ^ (m * (k + 1)) * g ^ m = (f ^ k) ^ m * (f * g) ^ m; ring

private theorem exists_pow_smul_eq_zero_basicOpen [DirectSum.Decomposition ℳ] (hd : 0 < d)
    (s : Γ(gradedModuleSheaf 𝒜 ℳ, basicOpen 𝒜 f))
    (hs : (gradedModuleSheaf 𝒜 ℳ).basicOpenRestrict
      (awayToSection 𝒜 f (HomogeneousLocalization.Away.mk 𝒜 hf k g hg)) s = 0) :
    ∃ N : ℕ, awayToSection 𝒜 f (HomogeneousLocalization.Away.mk 𝒜 hf k g hg) ^ N • s = 0 := by
  have hV := basicOpen_awayToSection_mk hf k g hg
  obtain ⟨m, R, hR, hs'⟩ := exists_eq_const_basicOpen hf hd s
  have hfm : f ^ m ∈ 𝒜 (m * d) := by simpa [mul_comm] using SetLike.pow_mem_graded m hf
  have hfgf : basicOpen 𝒜 (f * g) ≤ basicOpen 𝒜 f := hV.ge.trans ((Proj 𝒜).basicOpen_le _)
  have h0 : const R (f ^ m) hR hfm (basicOpen 𝒜 (f * g))
      (fun x hx h ↦ hfgf hx (x.isPrime.mem_of_pow_mem m h)) = 0 := by
    refine (res_const R (f ^ m) hR hfm _ (homOfLE hfgf)).symm.trans
      ((congrArg _ hs'.symm).trans ?_)
    have := congr((gradedModuleSheaf 𝒜 ℳ).presheaf.map (homOfLE hV.ge).op $hs)
    rwa [Scheme.Modules.basicOpenRestrict_apply, map_zero, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← op_comp] at this
  obtain ⟨N, hN⟩ := (const_eq_zero_iff (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜
    (by omega) (SetLike.mul_mem_graded hf hg)) ..).1 h0
  refine ⟨N, ext fun x ↦ ?_⟩
  have e : s.1 x = _ := congr($hs'.1 x).trans (const_apply ..)
  refine (smul_apply _ _ x).trans ((congrArg₂ (· • ·)
    (val_awayToSection_mk_pow_apply hf hg N x) e).trans (Eq.trans ?_ (zero_apply x).symm))
  rw [Localization.mk_pow, LocalizedModule.mk_smul_mk, ← LocalizedModule.zero_mk 1,
    LocalizedModule.mk_eq]
  exact ⟨⟨f ^ N, fun h ↦ x.2 (x.1.isPrime.mem_of_pow_mem N h)⟩,
    by simp only [Submonoid.smul_def, one_smul, smul_zero, ← mul_smul, ← mul_pow, hN]⟩

private theorem isLocalizedModule_basicOpenRestrict [DirectSum.Decomposition ℳ]
    (hf : f ∈ 𝒜 d) (hd : 0 < d) (a : Γ(Proj 𝒜, basicOpen 𝒜 f)) :
    IsLocalizedModule.Away a ((gradedModuleSheaf 𝒜 ℳ).basicOpenRestrict a) := by
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (basicOpenIsoAway 𝒜 f hf hd).hom).2 a
  obtain ⟨k, g, hg, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hf a
  rw [basicOpenIsoAway_hom]
  exact .mk_of_addCommGroup (Scheme.Modules.isUnit_algebraMap_end_basicOpen _ _)
    (exists_pow_smul_eq_basicOpenRestrict hf hg hd) (exists_pow_smul_eq_zero_basicOpen hf hg hd)

end Quasicoherent

end gradedModuleSheaf

/-- **The associated sheaf `M~` of a `ℤ`-graded `A`-module is quasi-coherent.** -/
instance isQuasicoherent_gradedModuleSheaf [DirectSum.Decomposition ℳ] :
    (gradedModuleSheaf 𝒜 ℳ).IsQuasicoherent :=
  Scheme.Modules.isQuasicoherent_of_isLocalizedModule (ι := {p : A × ℕ // 0 < p.2 ∧ p.1 ∈ 𝒜 p.2})
    _ (fun p ↦ basicOpen 𝒜 p.1.1) (fun p ↦ isAffineOpen_basicOpen 𝒜 p.1.1 p.2.2 p.2.1)
    (eq_top_iff.2 fun x _ ↦ by
      obtain ⟨i, hi, f, hf, hfx⟩ := _root_.ProjectiveSpectrum.exists_le_mem_notMem (𝒜 := 𝒜) x 1
      exact Opens.mem_iSup.2 ⟨⟨(f, i), by omega, hf⟩, hfx⟩)
    fun p a ↦ gradedModuleSheaf.isLocalizedModule_basicOpenRestrict p.2.2 p.2.1 a

namespace gradedModuleSheaf

variable {𝒜 ℳ}

section Functoriality

variable {N : Type u} {τ' : Type*} [AddCommGroup N] [Module A N] [SetLike τ' N]
  [AddSubgroupClass τ' N] {𝒩 : ℤ → τ'} [GradedModuleAction 𝒜 𝒩]

/-- Localization of an `A`-linear map `φ : M →ₗ[A] N` at a point `x : Proj A`. -/
def localizedMap (x : _root_.ProjectiveSpectrum 𝒜) (φ : M →ₗ[A] N) :
    Localizations 𝒜 M x →ₗ[A] Localizations 𝒜 N x :=
  IsLocalizedModule.map x.asHomogeneousIdeal.toIdeal.primeCompl
    (LocalizedModule.mkLinearMap _ M) (LocalizedModule.mkLinearMap _ N) φ

@[simp]
theorem localizedMap_mk (x : _root_.ProjectiveSpectrum 𝒜) (φ : M →ₗ[A] N) (m : M)
    (s : x.asHomogeneousIdeal.toIdeal.primeCompl) :
    localizedMap x φ (LocalizedModule.mk m s) = LocalizedModule.mk (φ m) s :=
  IsLocalizedModule.map_LocalizedModules _ φ m s

private theorem localizedMap_id_apply (x : _root_.ProjectiveSpectrum 𝒜) (z : Localizations 𝒜 M x) :
    localizedMap x LinearMap.id z = z := by
  induction z using LocalizedModule.induction_on with
  | h m t => rw [localizedMap_mk, LinearMap.id_apply]

private theorem localizedMap_comp_apply {P : Type u} [AddCommGroup P] [Module A P]
    (x : _root_.ProjectiveSpectrum 𝒜) (φ : M →ₗ[A] N) (ψ : N →ₗ[A] P) (z : Localizations 𝒜 M x) :
    localizedMap x (ψ.comp φ) z = localizedMap x ψ (localizedMap x φ z) := by
  induction z using LocalizedModule.induction_on with
  | h m t => simp only [localizedMap_mk, LinearMap.comp_apply]

/-- `localizedMap x φ` is linear over the stalk ring `Localization.AtPrime x`. -/
theorem localizedMap_smul (x : _root_.ProjectiveSpectrum 𝒜) (φ : M →ₗ[A] N)
    (r : Localization.AtPrime x.asHomogeneousIdeal.toIdeal) (z : Localizations 𝒜 M x) :
    localizedMap x φ (r • z) = r • localizedMap x φ z := by
  induction r using Localization.induction_on with
  | H a =>
    induction z using LocalizedModule.induction_on with
    | h m t => simp only [LocalizedModule.mk_smul_mk, localizedMap_mk, map_smul]

/-- Action of a degree-zero homogeneous `A`-linear map `φ : M →ₗ[A] N` on sections over `U`. -/
def mapSection (φ : M →ₗ[A] N) (hφ : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → φ m ∈ 𝒩 k)
    (U : (Proj 𝒜).Opens) :
    Γ(gradedModuleSheaf 𝒜 ℳ, U) →ₗ[Γ(Proj 𝒜, U)] Γ(gradedModuleSheaf 𝒜 𝒩, U) where
  toFun s := ⟨fun x ↦ localizedMap x.1 φ (s.1 x), fun x ↦ by
    obtain ⟨V, hxV, iVU, i, m, t, ht, w⟩ := s.2 x
    exact ⟨V, hxV, iVU, i, ⟨φ m.1, hφ m.2⟩, t, ht, fun y ↦
      (congrArg (localizedMap y.1 φ) (w y)).trans (localizedMap_mk y.1 φ m.1 ⟨t.1, ht y⟩)⟩⟩
  map_add' _ _ := ext fun x ↦ map_add (localizedMap x.1 φ) _ _
  map_smul' a s := ext fun x ↦ localizedMap_smul x.1 φ (a.1 x).val (s.1 x)

@[simp]
theorem mapSection_apply (φ : M →ₗ[A] N) (hφ : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → φ m ∈ 𝒩 k)
    (U : (Proj 𝒜).Opens) (s : Γ(gradedModuleSheaf 𝒜 ℳ, U)) (x : U) :
    (mapSection φ hφ U s).1 x = localizedMap x.1 φ (s.1 x) := (rfl)

variable (𝒜 ℳ 𝒩) in
/-- A degree-zero homogeneous `A`-linear map `φ : M →ₗ[A] N` induces a morphism of
`𝒪_{Proj A}`-modules `M~ ⟶ N~`. -/
def map (φ : M →ₗ[A] N) (hφ : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → φ m ∈ 𝒩 k) :
    gradedModuleSheaf 𝒜 ℳ ⟶ gradedModuleSheaf 𝒜 𝒩 where
  val := { app U := ModuleCat.ofHom (X := (gradedModuleSheaf 𝒜 ℳ).val.obj U)
                      (Y := (gradedModuleSheaf 𝒜 𝒩).val.obj U) (mapSection φ hφ U.unop)
           naturality _ := rfl }

@[simp]
theorem map_app (φ : M →ₗ[A] N) (hφ : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → φ m ∈ 𝒩 k)
    (U : (Proj 𝒜).Opens) :
    Scheme.Modules.Hom.app (map 𝒜 ℳ 𝒩 φ hφ) U =
      AddCommGrpCat.ofHom (mapSection φ hφ U).toAddMonoidHom := (rfl)

@[simp]
theorem mapSection_const (φ : M →ₗ[A] N) (hφ : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → φ m ∈ 𝒩 k)
    {i : ℕ} (m : M) (s : A) (hm : m ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i) (U : (Proj 𝒜).Opens)
    (hU : U ≤ basicOpen 𝒜 s) :
    mapSection φ hφ U (const m s hm hs U hU) = const (φ m) s (hφ hm) hs U hU :=
  ext fun x ↦ localizedMap_mk x.1 φ m ⟨s, hU x.2⟩

theorem map_const (φ : M →ₗ[A] N) (hφ : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → φ m ∈ 𝒩 k)
    {i : ℕ} (m : M) (s : A) (hm : m ∈ ℳ (i : ℤ)) (hs : s ∈ 𝒜 i) (U : (Proj 𝒜).Opens)
    (hU : U ≤ basicOpen 𝒜 s) :
    Scheme.Modules.Hom.app (map 𝒜 ℳ 𝒩 φ hφ) U (const m s hm hs U hU) =
      const (φ m) s (hφ hm) hs U hU :=
  mapSection_const φ hφ m s hm hs U hU

@[simp]
theorem map_id : map 𝒜 ℳ ℳ LinearMap.id (fun _ _ hm ↦ hm) = 𝟙 (gradedModuleSheaf 𝒜 ℳ) := by
  ext U s : 3; exact ext fun x ↦ localizedMap_id_apply x.1 (s.1 x)

@[simp]
theorem map_comp {P : Type u} {τ'' : Type*} [AddCommGroup P] [Module A P] [SetLike τ'' P]
    [AddSubgroupClass τ'' P] (𝒢 : ℤ → τ'') [GradedModuleAction 𝒜 𝒢]
    (φ : M →ₗ[A] N) (hφ : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k → φ m ∈ 𝒩 k)
    (ψ : N →ₗ[A] P) (hψ : ∀ ⦃k : ℤ⦄ {n : N}, n ∈ 𝒩 k → ψ n ∈ 𝒢 k) :
    map 𝒜 ℳ 𝒢 (ψ.comp φ) (fun _ _ hm ↦ hψ (hφ hm)) = map 𝒜 ℳ 𝒩 φ hφ ≫ map 𝒜 𝒩 𝒢 ψ hψ := by
  ext U s : 3; exact ext fun x ↦ localizedMap_comp_apply x.1 φ ψ (s.1 x)

variable (𝒜 ℳ 𝒩) in
/-- A degree-zero homogeneous `A`-linear equivalence `e : M ≃ₗ[A] N` induces an isomorphism of
`𝒪_{Proj A}`-modules `M~ ≅ N~`. -/
def mapIso (e : M ≃ₗ[A] N) (he : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k ↔ e m ∈ 𝒩 k) :
    gradedModuleSheaf 𝒜 ℳ ≅ gradedModuleSheaf 𝒜 𝒩 where
  hom := map 𝒜 ℳ 𝒩 e.toLinearMap fun _ _ hm ↦ he.1 hm
  inv := map 𝒜 𝒩 ℳ e.symm.toLinearMap fun _ _ hn ↦ he.2 (by simpa using hn)
  hom_inv_id := by
    rw [← gradedModuleSheaf.map_comp]
    convert gradedModuleSheaf.map_id (𝒜 := 𝒜) (ℳ := ℳ); ext; simp
  inv_hom_id := by
    rw [← gradedModuleSheaf.map_comp]
    convert gradedModuleSheaf.map_id (𝒜 := 𝒜) (ℳ := 𝒩); ext; simp

@[simp]
theorem mapIso_hom (e : M ≃ₗ[A] N) (he : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k ↔ e m ∈ 𝒩 k) :
    (mapIso 𝒜 ℳ 𝒩 e he).hom = map 𝒜 ℳ 𝒩 e.toLinearMap fun _ _ hm ↦ he.1 hm := (rfl)

@[simp]
theorem mapIso_inv (e : M ≃ₗ[A] N) (he : ∀ ⦃k : ℤ⦄ {m : M}, m ∈ ℳ k ↔ e m ∈ 𝒩 k) :
    (mapIso 𝒜 ℳ 𝒩 e he).inv =
      map 𝒜 𝒩 ℳ e.symm.toLinearMap fun _ _ hn ↦ he.2 (by simpa using hn) := (rfl)

end Functoriality

section Twisting

open MonoidalCategory

variable (𝒜 ℳ) in
/-- Pointwise scalar action of sections of `𝒪(n)` on sections of `M~` over `U`, landing in `M(n)~`,
bilinear over `Γ(Proj 𝒜, U)`. -/
def twistingMul (U : (Proj 𝒜).Opens) (n : ℤ) :
    Γ(twistingSheaf 𝒜 n, U) →ₗ[Γ(Proj 𝒜, U)] Γ(gradedModuleSheaf 𝒜 ℳ, U) →ₗ[Γ(Proj 𝒜, U)]
      Γ(gradedModuleSheaf 𝒜 (shiftGrading ℳ n), U) :=
  LinearMap.mk₂ Γ(Proj 𝒜, U)
    (fun s t ↦ ⟨fun x ↦ s.1 x • t.1 x, isLocallyFraction_smul_twisting s.2 t.2⟩)
    (fun _ _ _ ↦ ext fun _ ↦ add_smul _ _ _)
    (fun r s t ↦ ext fun x ↦ mul_smul (r.1 x).val (s.1 x) (t.1 x))
    (fun _ _ _ ↦ ext fun _ ↦ smul_add _ _ _)
    (fun r s t ↦ ext fun x ↦ smul_comm (s.1 x) (r.1 x).val (t.1 x))

@[simp]
theorem twistingMul_apply {U : (Proj 𝒜).Opens} {n : ℤ} (s : Γ(twistingSheaf 𝒜 n, U))
    (t : Γ(gradedModuleSheaf 𝒜 ℳ, U)) (x : U) :
    (twistingMul 𝒜 ℳ U n s t).1 x = s.1 x • t.1 x := (rfl)

@[simp]
theorem res_twistingMul {U V : (Proj 𝒜).Opens} (i : V ⟶ U) (n : ℤ)
    (s : Γ(twistingSheaf 𝒜 n, U)) (t : Γ(gradedModuleSheaf 𝒜 ℳ, U)) :
    (gradedModuleSheaf 𝒜 (shiftGrading ℳ n)).presheaf.map i.op (twistingMul 𝒜 ℳ U n s t) =
      twistingMul 𝒜 ℳ V n ((twistingSheaf 𝒜 n).presheaf.map i.op s)
        ((gradedModuleSheaf 𝒜 ℳ).presheaf.map i.op t) := (rfl)

section Chart

variable (n : ℤ) {f : A} {U : (Proj 𝒜).Opens}

private def shiftChartLinearEquiv (hf : f ∈ 𝒜 1) (hU : U ≤ basicOpen 𝒜 f) :
    Γ(gradedModuleSheaf 𝒜 ℳ, U) ≃ₗ[Γ(Proj 𝒜, U)] Γ(gradedModuleSheaf 𝒜 (shiftGrading ℳ n), U) where
  __ := twistingMul 𝒜 ℳ U n (twistingSheaf.chartGenerator n f hf U hU)
  invFun u := ⟨fun x ↦ (twistingSheaf.chartGenerator (-n) f hf U hU).1 x • u.1 x, by
    have h := isLocallyFraction_smul_twisting (twistingSheaf.chartGenerator (-n) f hf U hU).2 u.2
    rw [shiftGrading_shiftGrading, neg_add_cancel, shiftGrading_zero] at h; exact h⟩
  left_inv t := ext fun x ↦ by
    change (twistingSheaf.chartGenerator (-n) f hf U hU).1 x •
      ((twistingSheaf.chartGenerator n f hf U hU).1 x • t.1 x) = t.1 x
    rw [← mul_smul, mul_comm,
      twistingSheaf.chartGenerator_apply_mul_chartGenerator_neg_apply n f hf U hU x, one_smul]
  right_inv u := ext fun x ↦ by
    change (twistingSheaf.chartGenerator n f hf U hU).1 x •
      ((twistingSheaf.chartGenerator (-n) f hf U hU).1 x • u.1 x) = u.1 x
    rw [← mul_smul,
      twistingSheaf.chartGenerator_apply_mul_chartGenerator_neg_apply n f hf U hU x, one_smul]

private def chartTensorLinearEquiv (hf : f ∈ 𝒜 1) (hU : U ≤ basicOpen 𝒜 f) :
    TensorProduct Γ(Proj 𝒜, U) Γ(twistingSheaf 𝒜 n, U) Γ(gradedModuleSheaf 𝒜 ℳ, U) ≃ₗ[Γ(Proj 𝒜, U)]
      Γ(gradedModuleSheaf 𝒜 (shiftGrading ℳ n), U) :=
  TensorProduct.congr (twistingSheaf.chartSectionsLinearEquiv n f hf U hU).symm
      (LinearEquiv.refl Γ(Proj 𝒜, U) Γ(gradedModuleSheaf 𝒜 ℳ, U)) ≪≫ₗ
    TensorProduct.lid Γ(Proj 𝒜, U) Γ(gradedModuleSheaf 𝒜 ℳ, U) ≪≫ₗ shiftChartLinearEquiv n hf hU

private theorem chartTensorLinearEquiv_tmul (hf : f ∈ 𝒜 1) (hU : U ≤ basicOpen 𝒜 f)
    (s : Γ(twistingSheaf 𝒜 n, U)) (t : Γ(gradedModuleSheaf 𝒜 ℳ, U)) :
    chartTensorLinearEquiv n hf hU (TensorProduct.tmul _ s t) = twistingMul 𝒜 ℳ U n s t := by
  set a := (twistingSheaf.chartSectionsLinearEquiv n f hf U hU).symm s
  have hs : s = a • twistingSheaf.chartGenerator n f hf U hU :=
    ((twistingSheaf.chartSectionsLinearEquiv n f hf U hU).apply_symm_apply s).symm.trans
      (twistingSheaf.chartSectionsLinearEquiv_apply ..)
  calc chartTensorLinearEquiv n hf hU (TensorProduct.tmul _ s t)
      = shiftChartLinearEquiv n hf hU (a • t) := by
        simp only [chartTensorLinearEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
          LinearEquiv.refl_apply, TensorProduct.lid_tmul, a]
    _ = twistingMul 𝒜 ℳ U n (twistingSheaf.chartGenerator n f hf U hU) (a • t) := rfl
    _ = twistingMul 𝒜 ℳ U n s t := by rw [hs, LinearMap.map_smul₂, LinearMap.map_smul]

/-- On an open `U ≤ D₊(f)` for `f ∈ 𝒜 1`, `twistingMul` induces a bijection
`Γ(U, 𝒪(n)) ⊗ Γ(U, M~) → Γ(U, M(n)~)`. -/
theorem bijective_lift_twistingMul_of_le_basicOpen (hf : f ∈ 𝒜 1) (hU : U ≤ basicOpen 𝒜 f) :
    Function.Bijective (TensorProduct.lift (twistingMul 𝒜 ℳ U n)) := by
  have h : TensorProduct.lift (twistingMul 𝒜 ℳ U n) =
      (chartTensorLinearEquiv n hf hU).toLinearMap :=
    TensorProduct.ext' fun s t ↦ (chartTensorLinearEquiv_tmul n hf hU s t).symm
  rw [h]; exact (chartTensorLinearEquiv n hf hU).bijective

end Chart

variable (𝒜 ℳ) in
/-- Scalar action of `𝒪(n)` on `M~` as a presheaf-of-modules morphism from the sectionwise tensor
product to `M(n)~`. -/
def tensorTwistingPresheafHom (n : ℤ) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := (Proj 𝒜).sheaf.obj)
      (twistingSheaf 𝒜 n).val (gradedModuleSheaf 𝒜 ℳ).val ⟶
      (gradedModuleSheaf 𝒜 (shiftGrading ℳ n)).val where
  app U := ModuleCat.MonoidalCategory.tensorLift (fun s t ↦ twistingMul 𝒜 ℳ U.unop n s t)
    (fun s s' t ↦ (twistingMul 𝒜 ℳ U.unop n).map_add₂ s s' t)
    (fun r s t ↦ (twistingMul 𝒜 ℳ U.unop n).map_smul₂ r s t)
    (fun s t t' ↦ (twistingMul 𝒜 ℳ U.unop n s).map_add t t')
    (fun r s t ↦ (twistingMul 𝒜 ℳ U.unop n s).map_smul r t)
  naturality i := ModuleCat.MonoidalCategory.tensor_ext fun s t ↦
    (res_twistingMul i.unop n s t).symm

@[simp]
theorem tensorTwistingPresheafHom_app (n : ℤ) (U : (Proj 𝒜).Opens) :
    ModuleCat.Hom.hom (R := (Proj 𝒜).sheaf.obj.obj (op U))
        ((tensorTwistingPresheafHom 𝒜 ℳ n).app (op U)) =
      TensorProduct.lift (twistingMul 𝒜 ℳ U n) :=
  TensorProduct.ext' fun _ _ ↦ rfl

private theorem tensorTwistingPresheafHom_app_apply (n : ℤ) (U : (Proj 𝒜).Opens)
    (w : TensorProduct Γ(Proj 𝒜, U) Γ(twistingSheaf 𝒜 n, U) Γ(gradedModuleSheaf 𝒜 ℳ, U)) :
    (tensorTwistingPresheafHom 𝒜 ℳ n).app (op U) w = TensorProduct.lift (twistingMul 𝒜 ℳ U n) w :=
  congrArg (fun φ ↦ φ w) (tensorTwistingPresheafHom_app n U)

section Cover

private theorem exists_mem_inf_basicOpen {ι : Type*} (f : ι → A)
    (hcover : ⨆ i, basicOpen 𝒜 (f i) = ⊤) {U : (Proj 𝒜).Opens} {x : Proj 𝒜} (hx : x ∈ U) :
    ∃ i, x ∈ U ⊓ basicOpen 𝒜 (f i) :=
  let ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.ge (Set.mem_univ x)); ⟨i, hx, hi⟩

variable (ℳ) in
private theorem isLocallySurjective_tensorTwistingPresheafHom
    {ι : Type*} (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1) (hcover : ⨆ i, basicOpen 𝒜 (f i) = ⊤) (n : ℤ) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (Proj 𝒜))
      ((PresheafOfModules.toPresheaf (Proj 𝒜).ringCatSheaf.obj).map
        (tensorTwistingPresheafHom 𝒜 ℳ n)) where
  imageSieve_mem {U} s x hx := by
    obtain ⟨i, hxV⟩ := exists_mem_inf_basicOpen f hcover hx
    obtain ⟨w, hw⟩ := (bijective_lift_twistingMul_of_le_basicOpen (ℳ := ℳ) n (hf i)
      (inf_le_right : U ⊓ basicOpen 𝒜 (f i) ≤ _)).2
      ((gradedModuleSheaf 𝒜 (shiftGrading ℳ n)).presheaf.map (homOfLE inf_le_left).op s)
    exact ⟨_, homOfLE inf_le_left,
      ⟨w, (tensorTwistingPresheafHom_app_apply n _ w).trans hw⟩, hxV⟩

variable (ℳ) in
private theorem isLocallyInjective_tensorTwistingPresheafHom
    {ι : Type*} (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1) (hcover : ⨆ i, basicOpen 𝒜 (f i) = ⊤) (n : ℤ) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology (Proj 𝒜))
      ((PresheafOfModules.toPresheaf (Proj 𝒜).ringCatSheaf.obj).map
        (tensorTwistingPresheafHom 𝒜 ℳ n)) where
  equalizerSieve_mem {U} z z' h x hx := by
    obtain ⟨i, hxV⟩ := exists_mem_inf_basicOpen f hcover hx
    refine ⟨_, homOfLE inf_le_left, (bijective_lift_twistingMul_of_le_basicOpen (ℳ := ℳ) n (hf i)
      (inf_le_right : U.unop ⊓ basicOpen 𝒜 (f i) ≤ _)).1 ?_, hxV⟩
    refine (tensorTwistingPresheafHom_app_apply n _ _).symm.trans
      (Eq.trans ?_ (tensorTwistingPresheafHom_app_apply n _ _))
    exact (PresheafOfModules.naturality_apply (tensorTwistingPresheafHom 𝒜 ℳ n)
        (homOfLE inf_le_left).op z).trans
      ((congrArg ((gradedModuleSheaf 𝒜 (shiftGrading ℳ n)).val.map
          (homOfLE inf_le_left).op) h).trans
        (PresheafOfModules.naturality_apply (tensorTwistingPresheafHom 𝒜 ℳ n)
          (homOfLE inf_le_left).op z').symm)

variable (𝒜 ℳ) in
/-- When degree-one opens `D₊(f i)` cover `Proj A`, `tensorTwistingPresheafHom` becomes an
isomorphism after sheafification. -/
theorem isIso_sheafification_map_tensorTwistingPresheafHom {ι : Type*} (f : ι → A)
    (hf : ∀ i, f i ∈ 𝒜 1) (hcover : ⨆ i, basicOpen 𝒜 (f i) = ⊤) (n : ℤ) :
    IsIso ((PresheafOfModules.sheafification (R := (Proj 𝒜).ringCatSheaf)
      (𝟙 (Proj 𝒜).ringCatSheaf.obj)).map (tensorTwistingPresheafHom 𝒜 ℳ n)) := by
  have := isLocallySurjective_tensorTwistingPresheafHom ℳ f hf hcover n
  have := isLocallyInjective_tensorTwistingPresheafHom ℳ f hf hcover n
  change ((MorphismProperty.isomorphisms _).inverseImage
    (PresheafOfModules.sheafification (R := (Proj 𝒜).ringCatSheaf)
      (𝟙 (Proj 𝒜).ringCatSheaf.obj))) (tensorTwistingPresheafHom 𝒜 ℳ n)
  rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms]
  exact (Opens.grothendieckTopology (Proj 𝒜)).W_of_isLocallyBijective _

variable (𝒜 ℳ) in
/-- **Twisting isomorphism for a general degree-one cover.** When the standard opens `D₊(f i)`
of a family of degree-one elements cover `Proj A`, tensoring with `𝒪(n)` shifts the grading:
`𝒪(n) ⊗ M~ ≅ M(n)~`. -/
def tensorTwistingIsoOfCover {ι : Type*} (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : ⨆ i, basicOpen 𝒜 (f i) = ⊤) (n : ℤ) :
    twistingSheaf 𝒜 n ⊗ gradedModuleSheaf 𝒜 ℳ ≅ gradedModuleSheaf 𝒜 (shiftGrading ℳ n) :=
  (twistingSheaf 𝒜 n).tensorUnderlyingIso (gradedModuleSheaf 𝒜 ℳ) ≪≫
    @asIso _ _ _ _ _ (isIso_sheafification_map_tensorTwistingPresheafHom 𝒜 ℳ f hf hcover n) ≪≫
    TauCeti.SheafOfModules.sheafificationIso (Proj 𝒜).ringCatSheaf _

/-- On a pure tensor `s ⊗ₜ t` of sections over `U`, sent into `𝒪(n) ⊗ M~` via the monoidal
comparison of `Scheme.Modules.sectionsFunctor U`, `tensorTwistingIsoOfCover` acts by
`twistingMul`. -/
theorem tensorTwistingIsoOfCover_hom_tmul {ι : Type*} (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : ⨆ i, basicOpen 𝒜 (f i) = ⊤) (n : ℤ) (U : (Proj 𝒜).Opens)
    (s : Γ(twistingSheaf 𝒜 n, U)) (t : Γ(gradedModuleSheaf 𝒜 ℳ, U)) :
    Scheme.Modules.Hom.app (tensorTwistingIsoOfCover 𝒜 ℳ f hf hcover n).hom U
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
        (twistingSheaf 𝒜 n) (gradedModuleSheaf 𝒜 ℳ) (TensorProduct.tmul _ s t)) =
      twistingMul 𝒜 ℳ U n s t := by
  let F := PresheafOfModules.sheafification (R := (Proj 𝒜).ringCatSheaf)
    (𝟙 (Proj 𝒜).ringCatSheaf.obj)
  let M' : SheafOfModules (Proj 𝒜).ringCatSheaf := twistingSheaf 𝒜 n
  let N' : SheafOfModules (Proj 𝒜).ringCatSheaf := gradedModuleSheaf 𝒜 ℳ
  let L' : SheafOfModules (Proj 𝒜).ringCatSheaf := gradedModuleSheaf 𝒜 (shiftGrading ℳ n)
  let p : (M' ⊗ N' : SheafOfModules (Proj 𝒜).ringCatSheaf) ⟶ L' :=
    (tensorTwistingIsoOfCover 𝒜 ℳ f hf hcover n).hom
  let φ : F.obj (M'.val ⊗ N'.val) ⟶ L' :=
    F.map (tensorTwistingPresheafHom 𝒜 ℳ n) ≫
      (TauCeti.SheafOfModules.sheafificationIso (Proj 𝒜).ringCatSheaf L').hom
  have hp : (M'.tensorUnderlyingIso N').inv ≫ p = φ := by
    change (M'.tensorUnderlyingIso N').inv ≫ ((M'.tensorUnderlyingIso N').hom ≫ φ) = φ
    exact Iso.inv_hom_id_assoc _ φ
  have hhom : (TauCeti.SheafOfModules.sheafificationForgetAdjunction (Proj 𝒜).sheaf).homEquiv
      (M'.val ⊗ N'.val) L' φ = tensorTwistingPresheafHom 𝒜 ℳ n := by
    apply ((TauCeti.SheafOfModules.sheafificationForgetAdjunction (Proj 𝒜).sheaf).homEquiv_apply_eq
      _ _).2
    exact congrArg (fun g ↦ F.map (tensorTwistingPresheafHom 𝒜 ℳ n) ≫ g)
      (TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app (Proj 𝒜).sheaf L').symm
  have hcomp :
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (_root_.SheafOfModules.forget (Proj 𝒜).ringCatSheaf)
          (TauCeti.SheafOfModules.forgetLaxMonoidal (Proj 𝒜).sheaf) M' N') ≫
        (_root_.SheafOfModules.forget (Proj 𝒜).ringCatSheaf).map p =
      tensorTwistingPresheafHom 𝒜 ℳ n :=
    (TauCeti.SheafOfModules.forget_μ_comp_map (R := (Proj 𝒜).sheaf) p).trans
      ((congrArg _ hp).trans hhom)
  exact congrArg (fun g ↦ g.app (op U) (TensorProduct.tmul _ s t)) hcomp

end Cover

variable (𝒜 ℳ) in
/-- **Twisting isomorphism.** When the standard opens of degree-one elements cover `Proj A`,
tensoring with `𝒪(n)` shifts the grading: `𝒪(n) ⊗ M~ ≅ M(n)~`. -/
def tensorTwistingIso (hcover : ⨆ f : {f : A // f ∈ 𝒜 1}, basicOpen 𝒜 f.1 = ⊤) (n : ℤ) :
    twistingSheaf 𝒜 n ⊗ gradedModuleSheaf 𝒜 ℳ ≅ gradedModuleSheaf 𝒜 (shiftGrading ℳ n) :=
  tensorTwistingIsoOfCover 𝒜 ℳ (fun f : {f : A // f ∈ 𝒜 1} ↦ f.1) (fun f ↦ f.2) hcover n

theorem tensorTwistingIso_hom_tmul
    (hcover : ⨆ f : {f : A // f ∈ 𝒜 1}, basicOpen 𝒜 f.1 = ⊤) (n : ℤ) (U : (Proj 𝒜).Opens)
    (s : Γ(twistingSheaf 𝒜 n, U)) (t : Γ(gradedModuleSheaf 𝒜 ℳ, U)) :
    Scheme.Modules.Hom.app (tensorTwistingIso 𝒜 ℳ hcover n).hom U
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
        (twistingSheaf 𝒜 n) (gradedModuleSheaf 𝒜 ℳ) (TensorProduct.tmul _ s t)) =
      twistingMul 𝒜 ℳ U n s t :=
  tensorTwistingIsoOfCover_hom_tmul (fun f : {f : A // f ∈ 𝒜 1} ↦ f.1) (fun f ↦ f.2) hcover n U s t

end Twisting

end gradedModuleSheaf

end Proj

section Witnesses

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Positive and negative witnesses for `GradedModuleAction` on `MvPolynomial (Fin 2) ℚ`. -/
theorem exists_and_not_gradedModuleAction_mvPoly_fin2 :
    ProjectiveSpectrum.GradedModuleAction
        (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)
        (ProjectiveSpectrum.natToIntGrading (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) ∧
      ¬ ProjectiveSpectrum.GradedModuleAction
        (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)
        (fun k : ℤ ↦ if k = 0 then (⊤ : AddSubgroup (MvPolynomial (Fin 2) ℚ)) else ⊥) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∈
      MvPolynomial.homogeneousSubmodule (Fin 2) ℚ 1 := MvPolynomial.isHomogeneous_X ℚ 0
  have hm : (1 : MvPolynomial (Fin 2) ℚ) ∈
      (if (0 : ℤ) = 0 then (⊤ : AddSubgroup (MvPolynomial (Fin 2) ℚ)) else ⊥) := by simp
  have hsmul := h.smul_mem h1 hm
  simp only [Nat.cast_one, add_zero, one_ne_zero, ↓reduceIte, AddSubgroup.mem_bot,
    smul_eq_mul, mul_one] at hsmul
  exact MvPolynomial.X_ne_zero 0 hsmul

private noncomputable def evalFirstCoordHom :
    MvPolynomial.homogeneousSubmodule (Fin 2) ℚ →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 1) ℚ where
  __ := (MvPolynomial.aeval
    (fun j : Fin 2 ↦ if j = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) else 0)).toRingHom
  map_mem {n p} hp := by
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
    have h := MvPolynomial.IsHomogeneous.aeval hp
      (fun j : Fin 2 ↦ if j = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) else 0)
      (n := 1) fun j ↦ by
        by_cases hj : j = 0
        · simp only [hj, ↓reduceIte]; exact MvPolynomial.isHomogeneous_X ℚ 0
        · simp only [hj, ↓reduceIte]; exact MvPolynomial.isHomogeneous_zero (Fin 1) ℚ 1
    rwa [one_mul] at h

private noncomputable def projLinePointZero :
    _root_.ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) where
  asHomogeneousIdeal :=
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)).comap evalFirstCoordHom
  isPrime := by
    have _ : ((⊥ : HomogeneousIdeal
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)).toIdeal).IsPrime := Ideal.isPrime_bot
    exact Ideal.IsPrime.comap evalFirstCoordHom.toRingHom
  not_irrelevant_le h := by
    have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∈
        HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (MvPolynomial.isHomogeneous_X ℚ 0)
    have h0 : evalFirstCoordHom (MvPolynomial.X 0) = 0 := h hX
    have hX' : evalFirstCoordHom (MvPolynomial.X 0) = MvPolynomial.X 0 := by
      simp [evalFirstCoordHom]
    exact MvPolynomial.X_ne_zero 0 (hX' ▸ h0)

/-- **Non-vacuity witness:** For `A = MvPolynomial (Fin 2) ℚ` and `M = A`, the associated sheaf
`gradedModuleSheaf 𝒜 ℳ` has a nonzero section on `basicOpen 𝒜 (MvPolynomial.X 0)`. -/
theorem nonempty_nonzero_section_gradedModuleSheaf_mvPoly_fin2 :
    ∃ s : Γ(Proj.gradedModuleSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)
        (ProjectiveSpectrum.natToIntGrading (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)),
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) (MvPolynomial.X 0)),
      s ≠ 0 := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) ℚ
  let ℳ := ProjectiveSpectrum.natToIntGrading 𝒜
  refine ⟨Proj.gradedModuleSheaf.const (ℳ := ℳ) (i := 0) (1 : MvPolynomial (Fin 2) ℚ) 1
    ((ProjectiveSpectrum.mem_natToIntGrading_natCast 𝒜 0 1).2 (MvPolynomial.isHomogeneous_one _ _))
    SetLike.GradedOne.one_mem _ (by simp [Proj.basicOpen_one]), fun h ↦ ?_⟩
  have hx : projLinePointZero ∈ Proj.basicOpen 𝒜 (MvPolynomial.X 0) := fun hmem ↦ by
    have h0 : evalFirstCoordHom (MvPolynomial.X 0) = 0 := hmem
    have hX : evalFirstCoordHom (MvPolynomial.X 0) = MvPolynomial.X 0 := by
      simp [evalFirstCoordHom]
    exact MvPolynomial.X_ne_zero 0 (hX ▸ h0)
  have hv := congr($h.1 ⟨projLinePointZero, hx⟩)
  change LocalizedModule.mk (1 : MvPolynomial (Fin 2) ℚ) ⟨1, _⟩ = 0 at hv
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hv
  obtain ⟨⟨c, hc⟩, hcm⟩ := hv
  simp only [Submonoid.smul_def, Submonoid.coe_one, smul_eq_mul, mul_one, mul_zero] at hcm
  exact hc (hcm ▸ Ideal.zero_mem _)

end Witnesses

end AlgebraicGeometry

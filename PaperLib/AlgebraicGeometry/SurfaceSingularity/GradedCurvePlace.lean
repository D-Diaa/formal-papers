module

public import PaperLib.AlgebraicGeometry.SurfaceSingularity.GradedAffineChart
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring

import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.FieldTheory.FunctionField.Place.Adic
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.GradedAlgebra.FiniteType
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Places of the Degree-Zero Curve of a Graded Normal Surface Domain

For a finite-type normal `ℕ`-graded domain `A = ⨁_{ℓ ≥ 0} 𝒜_ℓ` of Krull dimension `2` over a
field `k` with `𝒜 0 = span k {1}` and effective grading, this module constructs the canonical
bijection between the homogeneous height-one prime ideals `𝔭 ⊂ A` and the places `P` of the
degree-zero function field `K₀ / k`.

Specifically, each homogeneous height-one prime `𝔭` gives a discrete valuation ring `A_𝔭` in
`Frac(A)` whose intersection `K₀ ∩ A_𝔭` is the valuation ring of a place `P_𝔭` of `K₀ / k`.
Separating distinct primes by homogeneous ratios establishes injectivity, while choosing a minimal
homogeneous generator `x₀` for `P` and lifting the resulting maximal ideal of the Dedekind affine
chart `(A[x₀⁻¹])₀` (`GradedAffineChart`) yields surjectivity.

## Main declarations

* `AlgebraicGeometry.GradedSurfaceCurve.homHeightOnePrimeToPlace`: the place `P_𝔭` of
  `degreeZeroField 𝒜 / k` attached to a homogeneous height-one prime `𝔭` of `A`.
* `AlgebraicGeometry.GradedSurfaceCurve.mem_integers_homHeightOnePrimeToPlace_iff`: characterization
  `z ∈ P_𝔭.integers ↔ (z : Frac(A)) ∈ A_𝔭`.
* `AlgebraicGeometry.GradedSurfaceCurve.homHeightOnePrimeToPlace_injective`: distinct homogeneous
  height-one primes give distinct places of `degreeZeroField 𝒜 / k`.
* `AlgebraicGeometry.GradedSurfaceCurve.homHeightOnePrimeToPlace_surjective`: every place of
  `degreeZeroField 𝒜 / k` arises from a homogeneous height-one prime of `A`.
* `AlgebraicGeometry.GradedSurfaceCurve.homHeightOnePrimeEquivPlace`: equivalence
  `{𝔭 : Ideal A // IsHomHeightOnePrime 𝒜 𝔭} ≃ TauCeti.Place k (degreeZeroField 𝒜)`.
-/

@[expose] public section

open DirectSum Ideal

open scoped nonZeroDivisors WithZero

namespace AlgebraicGeometry.GradedSurfaceCurve

noncomputable section

universe u v

section Helpers

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]

private lemma eq_zero_of_grade_zero_mem (𝒜 : ℕ → Submodule k A)
    (hzero : 𝒜 0 = Submodule.span k {(1 : A)}) {𝔭 : Ideal A} (h𝔭 : 𝔭 ≠ ⊤)
    {y : A} (hy0 : y ∈ 𝒜 0) (hy𝔭 : y ∈ 𝔭) : y = 0 := by
  rw [hzero, Submodule.mem_span_singleton] at hy0
  obtain ⟨c, rfl⟩ := hy0
  by_contra hc0
  have hc : c ≠ 0 := fun h ↦ hc0 (by rw [h, zero_smul])
  apply h𝔭
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : A) = c⁻¹ • (c • (1 : A)) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [h1, Algebra.smul_def]
  exact 𝔭.mul_mem_left _ hy𝔭

private lemma decompose_zero_of_mem_irrelevant (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    {w : A} (hw : w ∈ irrelevantIdeal 𝒜) : (decompose 𝒜 w 0 : A) = 0 := by
  classical
  have hproj : GradedRing.projZeroRingHom' 𝒜 w = 0 := by
    rw [irrelevantIdeal_def] at hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hw
    rintro y ⟨d, hd, hy⟩
    ext
    simp only [GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply,
      decompose_of_mem_ne 𝒜 hy hd.ne', ZeroMemClass.coe_zero]
  exact congrArg Subtype.val hproj

private lemma le_irrelevant_of_isHomogeneous (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (hzero : 𝒜 0 = Submodule.span k {(1 : A)}) {𝔭 : Ideal A} (hhom : 𝔭.IsHomogeneous 𝒜)
    (hne : 𝔭 ≠ ⊤) : 𝔭 ≤ irrelevantIdeal 𝒜 := by
  classical
  intro z hz
  rw [← sum_support_decompose 𝒜 z]
  refine Ideal.sum_mem _ fun d _ ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 := eq_zero_of_grade_zero_mem 𝒜 hzero hne (decompose 𝒜 z 0).2 (hhom 0 hz)
    rw [h0]
    exact (irrelevantIdeal 𝒜).zero_mem
  · rw [irrelevantIdeal_def]
    exact Ideal.subset_span ⟨d, hd, (decompose 𝒜 z d).2⟩

private lemma adjoin_k_top_of_gradeZero (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (hzero : 𝒜 0 = Submodule.span k {(1 : A)}) {s : Finset A}
    (hgen : Algebra.adjoin (𝒜 0) (s : Set A) = ⊤) {t : Finset A}
    (hst : ∀ y ∈ s, y = 0 ∨ y ∈ t) :
    Algebra.adjoin k (t : Set A) = ⊤ := by
  rw [eq_top_iff]
  intro b _
  have hb : b ∈ Algebra.adjoin (𝒜 0) (s : Set A) := hgen ▸ trivial
  refine Algebra.adjoin_induction ?_ ?_ (fun _ _ _ _ h1 h2 ↦ add_mem h1 h2)
    (fun _ _ _ _ h1 h2 ↦ mul_mem h1 h2) hb
  · intro y hy
    rcases hst y hy with rfl | hyt
    · exact zero_mem _
    · exact Algebra.subset_adjoin hyt
  · intro ⟨c, hc⟩
    rw [hzero, Submodule.mem_span_singleton] at hc
    obtain ⟨r, rfl⟩ := hc
    change r • (1 : A) ∈ Algebra.adjoin k (t : Set A)
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Subalgebra.algebraMap_mem _ r

end Helpers

section HomogeneousHeightOneToPlace

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
variable (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

private lemma algebraMap_ne_zero {x : A} (hx : x ≠ 0) :
    algebraMap A (FractionRing A) x ≠ 0 :=
  mt (FaithfulSMul.algebraMap_eq_zero_iff A (FractionRing A)).mp hx

omit [IsDomain A] in
private lemma pow_mem_graded {d : ℕ} {x : A} (hx : x ∈ 𝒜 d) (m : ℕ) : x ^ m ∈ 𝒜 (m * d) := by
  simpa only [smul_eq_mul] using SetLike.pow_mem_graded m hx

omit [IsDomain A] in
private lemma pow_mem_graded' {d : ℕ} {x : A} (hx : x ∈ 𝒜 d) (m : ℕ) : x ^ m ∈ 𝒜 (d * m) := by
  rw [mul_comm]
  exact pow_mem_graded 𝒜 hx m

omit [IsDomain A] in
private lemma exists_hom_mem_notMem_of_ne {𝔭₁ 𝔭₂ : Ideal A} (h₁ : IsHomHeightOnePrime 𝒜 𝔭₁)
    (h₂ : IsHomHeightOnePrime 𝒜 𝔭₂) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (hdim : ringKrullDim A = 2) (hne : 𝔭₁ ≠ 𝔭₂) :
    ∃ (d : ℕ) (x : A), 0 < d ∧ x ∈ 𝒜 d ∧ x ∈ 𝔭₁ ∧ x ∉ 𝔭₂ := by
  classical
  have : FiniteRingKrullDim A := finiteRingKrullDim_iff_ne_bot_and_top.mpr (by rw [hdim]; decide)
  have h1 : 𝔭₁.IsPrime := h₁.1
  have h2 : 𝔭₂.IsPrime := h₂.1
  have hnle : ¬ (𝔭₁ ≤ 𝔭₂) := fun hle ↦ by
    have hlt_ht := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hle hne)
    rw [h₁.2.2, h₂.2.2] at hlt_ht
    exact lt_irrefl _ hlt_ht
  obtain ⟨a, ha1, ha2⟩ := IsConcreteLE.not_le_iff_exists.mp hnle
  have hex : ∃ d ∈ (decompose 𝒜 a).support, (decompose 𝒜 a d : A) ∉ 𝔭₂ := by
    by_contra! hall
    apply ha2
    rw [← sum_support_decompose 𝒜 a]
    exact Ideal.sum_mem _ hall
  obtain ⟨d, _, hxd⟩ := hex
  have hx1 : (decompose 𝒜 a d : A) ∈ 𝔭₁ := h₁.2.1 d ha1
  refine ⟨d, (decompose 𝒜 a d : A), ?_, (decompose 𝒜 a d).2, hx1, hxd⟩
  by_contra! hd0
  have hd : d = 0 := Nat.le_zero.mp hd0
  subst hd
  have h0 := eq_zero_of_grade_zero_mem 𝒜 hzero h₁.1.ne_top (decompose 𝒜 a 0).2 hx1
  exact hxd (h0 ▸ 𝔭₂.zero_mem)

/-- The valuation subring `degreeZeroField 𝒜 ∩ A_𝔭` attached to a homogeneous height-one prime
ideal `𝔭` of `A`. -/
def homHeightOneValuationSubring [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (𝔭 : Ideal A) (h𝔭 : IsHomHeightOnePrime 𝒜 𝔭) :
    ValuationSubring (degreeZeroField 𝒜) where
  carrier :=
    {z : degreeZeroField 𝒜 |
      let : 𝔭.IsPrime := h𝔭.1
      (z : FractionRing A) ∈ Set.range (algebraMap (Localization.AtPrime 𝔭) (FractionRing A))}
  zero_mem' := by
    let : 𝔭.IsPrime := h𝔭.1
    exact ⟨0, map_zero _⟩
  one_mem' := by
    let : 𝔭.IsPrime := h𝔭.1
    exact ⟨1, map_one _⟩
  add_mem' := by
    let : 𝔭.IsPrime := h𝔭.1
    rintro x y ⟨rx, hrx⟩ ⟨ry, hry⟩
    exact ⟨rx + ry, by rw [map_add, hrx, hry]; rfl⟩
  neg_mem' := by
    let : 𝔭.IsPrime := h𝔭.1
    rintro x ⟨rx, hrx⟩
    exact ⟨-rx, by rw [map_neg, hrx]; rfl⟩
  mul_mem' := by
    let : 𝔭.IsPrime := h𝔭.1
    rintro x y ⟨rx, hrx⟩ ⟨ry, hry⟩
    exact ⟨rx * ry, by rw [map_mul, hrx, hry]; rfl⟩
  mem_or_inv_mem' z := by
    let : 𝔭.IsPrime := h𝔭.1
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    let Aₚ := Localization.AtPrime 𝔭
    have : IsDomain Aₚ := IsLocalization.isDomain_localization 𝔭.primeCompl_le_nonZeroDivisors
    have : IsDiscreteValuationRing Aₚ :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭.2.2 Aₚ
    let w := (IsDiscreteValuationRing.maximalIdeal Aₚ).valuation (FractionRing A)
    rcases le_total (w (z : FractionRing A)) 1 with hz | hz
    · left
      exact IsDiscreteValuationRing.exists_lift_of_le_one hz
    · right
      have hwinv : w ((z⁻¹ : degreeZeroField 𝒜) : FractionRing A) ≤ 1 := by
        change w ((z : FractionRing A)⁻¹) ≤ 1
        rw [map_inv₀]
        rcases eq_or_ne (w (z : FractionRing A)) 0 with hw0 | hwne
        · rw [hw0] at hz; simp at hz
        · exact inv_le_one_of_one_le₀ hz
      exact IsDiscreteValuationRing.exists_lift_of_le_one hwinv

/-- The valuation subring `degreeZeroField 𝒜 ∩ A_𝔭` is proper (`≠ ⊤`). -/
theorem homHeightOneValuationSubring_ne_top [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (𝔭 : Ideal A) (h𝔭 : IsHomHeightOnePrime 𝒜 𝔭) :
    homHeightOneValuationSubring 𝒜 𝔭 h𝔭 ≠ ⊤ := by
  classical
  let : 𝔭.IsPrime := h𝔭.1
  have : FiniteRingKrullDim A := finiteRingKrullDim_iff_ne_bot_and_top.mpr (by rw [hdim]; decide)
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := Ideal.ne_bot_of_height_eq_one h𝔭.2.2
  have ⟨y, hy𝔭, hy0⟩ : ∃ y ∈ 𝔭, y ≠ 0 := by
    by_contra! hall
    exact h𝔭_ne_bot (Submodule.eq_bot_iff _ |>.mpr hall)
  have hex_x : ∃ n ∈ (decompose 𝒜 y).support, (decompose 𝒜 y n : A) ≠ 0 := by
    by_contra! hall
    apply hy0
    rw [← sum_support_decompose 𝒜 y]
    exact Finset.sum_eq_zero hall
  obtain ⟨n, _, hx0⟩ := hex_x
  set x : A := (decompose 𝒜 y n : A)
  have hx𝔭 : x ∈ 𝔭 := h𝔭.2.1 n hy𝔭
  have hxn : x ∈ 𝒜 n := (decompose 𝒜 y n).2
  have hn_pos : 0 < n := by
    by_contra! hn0
    have hn : n = 0 := Nat.le_zero.mp hn0
    subst hn
    exact hx0 (eq_zero_of_grade_zero_mem 𝒜 hzero h𝔭.1.ne_top hxn hx𝔭)
  have hirr_max : (irrelevantIdeal 𝒜).IsMaximal := irrelevantIdeal_isMaximal 𝒜 hzero
  have hirr_prime : (irrelevantIdeal 𝒜).IsPrime := hirr_max.isPrime
  have hle_irr : 𝔭 ≤ irrelevantIdeal 𝒜 :=
    le_irrelevant_of_isHomogeneous 𝒜 hzero h𝔭.2.1 h𝔭.1.ne_top
  have hlt_irr : 𝔭 < irrelevantIdeal 𝒜 := by
    refine lt_of_le_of_ne hle_irr fun heq ↦ ?_
    have hτ : ((irrelevantIdeal 𝒜).height : WithBot ℕ∞) = 2 := by
      have h1 := TauCeti.height_eq_ringKrullDim_of_isMaximal k (irrelevantIdeal 𝒜)
      rwa [hdim] at h1
    have h2 : (irrelevantIdeal 𝒜).height = 2 := WithBot.coe_inj.mp hτ
    rw [← heq, h𝔭.2.2] at h2
    norm_num at h2
  obtain ⟨w, hw_irr, hw_nmem⟩ := IsConcreteLE.not_le_iff_exists.mp hlt_irr.not_ge
  have hex_t : ∃ m ∈ (decompose 𝒜 w).support, (decompose 𝒜 w m : A) ∉ 𝔭 := by
    by_contra! hall
    apply hw_nmem
    rw [← sum_support_decompose 𝒜 w]
    exact Ideal.sum_mem _ hall
  obtain ⟨m, _, ht_nmem⟩ := hex_t
  set t : A := (decompose 𝒜 w m : A)
  have htm : t ∈ 𝒜 m := (decompose 𝒜 w m).2
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm : m = 0 := Nat.le_zero.mp hm0
    subst hm
    have h0 := decompose_zero_of_mem_irrelevant 𝒜 hw_irr
    dsimp [t] at ht_nmem
    rw [h0] at ht_nmem
    exact ht_nmem 𝔭.zero_mem
  have hxm_mem : x ^ m ∈ 𝒜 (n * m) := pow_mem_graded' 𝒜 hxn m
  have htn_mem : t ^ n ∈ 𝒜 (n * m) := pow_mem_graded 𝒜 htm n
  have hxm0 : x ^ m ≠ 0 := pow_ne_zero m hx0
  let z : degreeZeroField 𝒜 :=
    ⟨algebraMap A (FractionRing A) (t ^ n) / algebraMap A (FractionRing A) (x ^ m),
      (mem_degreeZeroField_iff 𝒜 _).mpr ⟨n * m, t ^ n, x ^ m, htn_mem, hxm_mem, hxm0, rfl⟩⟩
  intro htop
  obtain ⟨r, hr⟩ := (htop ▸ ValuationSubring.mem_top z :
    z ∈ homHeightOneValuationSubring 𝒜 𝔭 h𝔭)
  obtain ⟨⟨c, ⟨s, hs⟩⟩, hr_eq⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl r
  rw [← hr_eq] at hr
  have hK : algebraMap A (FractionRing A) (s * t ^ n) =
      algebraMap A (FractionRing A) (c * x ^ m) := by
    have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (𝔭.primeCompl_le_nonZeroDivisors hs)
    have hsK : algebraMap A (FractionRing A) s ≠ 0 := algebraMap_ne_zero hs0
    have hxmK : algebraMap A (FractionRing A) (x ^ m) ≠ 0 := algebraMap_ne_zero hxm0
    have hspec : algebraMap (Localization.AtPrime 𝔭) (FractionRing A)
          (IsLocalization.mk' (Localization.AtPrime 𝔭) c ⟨s, hs⟩) =
        algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) s := by
      refine (eq_div_iff hsK).mpr ?_
      rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime 𝔭) (FractionRing A), ← map_mul,
        mul_comm, IsLocalization.mk'_spec' (Localization.AtPrime 𝔭) c ⟨s, hs⟩,
        ← IsScalarTower.algebraMap_apply A (Localization.AtPrime 𝔭) (FractionRing A)]
    rw [hspec] at hr
    have heq := (div_eq_div_iff hsK hxmK).mp hr
    rw [map_mul, map_mul, mul_comm (algebraMap A (FractionRing A) s)]
    exact heq.symm
  have hA : s * t ^ n = c * x ^ m := IsFractionRing.injective A (FractionRing A) hK
  have hstn : s * t ^ n ∈ 𝔭 := hA ▸ 𝔭.mul_mem_left c (𝔭.pow_mem_of_mem hx𝔭 m hm_pos)
  rcases h𝔭.1.mem_or_mem hstn with hs𝔭 | ht_pow
  · exact hs hs𝔭
  · exact ht_nmem (h𝔭.1.mem_of_pow_mem n ht_pow)

/-- The place of `degreeZeroField 𝒜 / k` attached to a homogeneous height-one prime ideal `𝔭`
of a finite-type normal `ℕ`-graded surface domain `A`, obtained from the valuation ring
`degreeZeroField 𝒜 ∩ A_𝔭`. -/
def homHeightOnePrimeToPlace [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (𝔭 : Ideal A) (h𝔭 : IsHomHeightOnePrime 𝒜 𝔭) :
    TauCeti.Place k (degreeZeroField 𝒜) :=
  TauCeti.Place.ofValuationSubring (A := homHeightOneValuationSubring 𝒜 𝔭 h𝔭)
    (isFunctionField_degreeZeroField 𝒜 hdim hzero heff)
    (fun c ↦ by
      let : 𝔭.IsPrime := h𝔭.1
      refine ⟨algebraMap A (Localization.AtPrime 𝔭) (algebraMap k A c), ?_⟩
      rw [← IsScalarTower.algebraMap_apply A (Localization.AtPrime 𝔭) (FractionRing A),
        ← IsScalarTower.algebraMap_apply k A (FractionRing A)]
      rfl)
    (homHeightOneValuationSubring_ne_top 𝒜 hdim hzero 𝔭 h𝔭)

/-- Membership in `(homHeightOnePrimeToPlace 𝒜 ... 𝔭 h𝔭).integers` characterizes elements of
`degreeZeroField 𝒜` lying in `A_𝔭 ⊆ Frac(A)`. -/
theorem mem_integers_homHeightOnePrimeToPlace_iff [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (𝔭 : Ideal A) (h𝔭 : IsHomHeightOnePrime 𝒜 𝔭) (z : degreeZeroField 𝒜) :
    z ∈ (homHeightOnePrimeToPlace 𝒜 hdim hzero heff 𝔭 h𝔭).integers ↔
      let : 𝔭.IsPrime := h𝔭.1
      (z : FractionRing A) ∈ Set.range (algebraMap (Localization.AtPrime 𝔭) (FractionRing A)) := by
  rw [homHeightOnePrimeToPlace,
    TauCeti.Place.integers_ofValuationSubring (A := homHeightOneValuationSubring 𝒜 𝔭 h𝔭)]
  rfl

/-- Distinct homogeneous height-one prime ideals of `A` induce distinct places of
`degreeZeroField 𝒜 / k`. -/
theorem homHeightOnePrimeToPlace_injective [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ) :
    Function.Injective fun p : {𝔭 : Ideal A // IsHomHeightOnePrime 𝒜 𝔭} ↦
      homHeightOnePrimeToPlace 𝒜 hdim hzero heff p.1 p.2 := by
  rintro ⟨𝔭₁, h₁⟩ ⟨𝔭₂, h₂⟩ heq
  apply Subtype.ext
  by_contra hne
  obtain ⟨d₁, x, hd₁, hxd₁, hx1, hx2⟩ := exists_hom_mem_notMem_of_ne 𝒜 h₁ h₂ hzero hdim hne
  obtain ⟨d₂, y, hd₂, hyd₂, hy2, hy1⟩ :=
    exists_hom_mem_notMem_of_ne 𝒜 h₂ h₁ hzero hdim (Ne.symm hne)
  have hx0 : x ≠ 0 := fun h ↦ hx2 (h ▸ 𝔭₂.zero_mem)
  have hxd₂_mem : x ^ d₂ ∈ 𝒜 (d₁ * d₂) := pow_mem_graded' 𝒜 hxd₁ d₂
  have hyd₁_mem : y ^ d₁ ∈ 𝒜 (d₁ * d₂) := pow_mem_graded 𝒜 hyd₂ d₁
  have hxd₂0 : x ^ d₂ ≠ 0 := pow_ne_zero d₂ hx0
  let z : degreeZeroField 𝒜 :=
    ⟨algebraMap A (FractionRing A) (y ^ d₁) / algebraMap A (FractionRing A) (x ^ d₂),
      (mem_degreeZeroField_iff 𝒜 _).mpr ⟨d₁ * d₂, y ^ d₁, x ^ d₂, hyd₁_mem, hxd₂_mem, hxd₂0, rfl⟩⟩
  have hz2 : z ∈ (homHeightOnePrimeToPlace 𝒜 hdim hzero heff 𝔭₂ h₂).integers := by
    rw [mem_integers_homHeightOnePrimeToPlace_iff]
    let : 𝔭₂.IsPrime := h₂.1
    have hxd₂_nmem : x ^ d₂ ∈ 𝔭₂.primeCompl := fun hm ↦ hx2 (h₂.1.mem_of_pow_mem d₂ hm)
    refine ⟨IsLocalization.mk' (Localization.AtPrime 𝔭₂) (y ^ d₁)
      (⟨x ^ d₂, hxd₂_nmem⟩ : 𝔭₂.primeCompl), ?_⟩
    have hxd₂K : algebraMap A (FractionRing A) (x ^ d₂) ≠ 0 := algebraMap_ne_zero hxd₂0
    refine (eq_div_iff hxd₂K).mpr ?_
    rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime 𝔭₂) (FractionRing A), ← map_mul,
      mul_comm, IsLocalization.mk'_spec' (Localization.AtPrime 𝔭₂) (y ^ d₁) ⟨x ^ d₂, hxd₂_nmem⟩,
      ← IsScalarTower.algebraMap_apply A (Localization.AtPrime 𝔭₂) (FractionRing A)]
  have hz1 : z ∈ (homHeightOnePrimeToPlace 𝒜 hdim hzero heff 𝔭₁ h₁).integers := by
    simpa only [heq] using hz2
  rw [mem_integers_homHeightOnePrimeToPlace_iff] at hz1
  let : 𝔭₁.IsPrime := h₁.1
  obtain ⟨r, hr⟩ := hz1
  obtain ⟨⟨c, ⟨s, hs⟩⟩, hr_eq⟩ := IsLocalization.mk'_surjective 𝔭₁.primeCompl r
  rw [← hr_eq] at hr
  have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (𝔭₁.primeCompl_le_nonZeroDivisors hs)
  have hsK : algebraMap A (FractionRing A) s ≠ 0 := algebraMap_ne_zero hs0
  have hxd₂K : algebraMap A (FractionRing A) (x ^ d₂) ≠ 0 := algebraMap_ne_zero hxd₂0
  have hr' : algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) s =
      algebraMap A (FractionRing A) (y ^ d₁) / algebraMap A (FractionRing A) (x ^ d₂) := by
    change _ = (z : FractionRing A)
    rw [← hr]
    refine (div_eq_iff hsK).mpr ?_
    simp only [IsScalarTower.algebraMap_apply A (Localization.AtPrime 𝔭₁) (FractionRing A),
      ← map_mul]
    rw [mul_comm, IsLocalization.mk'_spec' (Localization.AtPrime 𝔭₁) c ⟨s, hs⟩]
  have hA : s * y ^ d₁ = c * x ^ d₂ := by
    refine IsFractionRing.injective A (FractionRing A) ?_
    have heq' := (div_eq_div_iff hsK hxd₂K).mp hr'
    rw [map_mul, map_mul, mul_comm (algebraMap A (FractionRing A) s)]
    exact heq'.symm
  have hsy : s * y ^ d₁ ∈ 𝔭₁ := hA ▸ 𝔭₁.mul_mem_left c (𝔭₁.pow_mem_of_mem hx1 d₂ hd₂)
  rcases h₁.1.mem_or_mem hsy with hs1 | hy_pow
  · exact hs hs1
  · exact hy1 (h₁.1.mem_of_pow_mem d₁ hy_pow)

end HomogeneousHeightOneToPlace

section Surjectivity

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
variable (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

private lemma val_pow_sum_le {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {d₀ : ℕ}
    (hd₀ : 0 < d₀) {B : ℤᵐ⁰} {ι : Type*} (s : Finset ι) (g : ι → F)
    (hg : ∀ i ∈ s, v (g i) ^ d₀ ≤ B) :
    v (∑ i ∈ s, g i) ^ d₀ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hd₀.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have haB : v (g a) ^ d₀ ≤ B := hg a (Finset.mem_insert_self a s)
    have hsB : v (∑ i ∈ s, g i) ^ d₀ ≤ B := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hadd := v.map_add (g a) (∑ i ∈ s, g i)
    rcases le_total (v (g a)) (v (∑ i ∈ s, g i)) with hle | hle
    · rw [max_eq_right hle] at hadd
      exact (pow_le_pow_left' hadd d₀).trans hsB
    · rw [max_eq_left hle] at hadd
      exact (pow_le_pow_left' hadd d₀).trans haB

private lemma pow_le_one_of_pow_le_one {x : ℤᵐ⁰} {n : ℕ} (hn : 0 < n) (hx : x ^ n ≤ 1) :
    x ≤ 1 := by
  by_contra! hlt
  exact not_lt.mpr hx (one_lt_pow₀ hlt hn.ne')

private lemma val_pow_graded_proj_le {M : ℕ} {u v : A} (hu : u ∈ 𝒜 (M + 1)) (hu0 : u ≠ 0)
    (hv : v ∈ 𝒜 M) (hv0 : v ≠ 0) (t : Finset A) (ht_adjoin : Algebra.adjoin k (t : Set A) = ⊤)
    (d : ↥t → ℕ) (hd_mem : ∀ x : ↥t, x.1 ∈ 𝒜 (d x))
    (P : TauCeti.Place k (degreeZeroField 𝒜)) (x₀ : ↥t) (hd₀ : 0 < d x₀)
    (hmin : ∀ x : ↥t,
      P.valuation ⟨algebraMap A (FractionRing A) x.1 /
          (algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v) ^ (d x),
        (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 (d x) x.1).mp (hd_mem x)⟩ ^ (d x₀) ≤
      P.valuation ⟨algebraMap A (FractionRing A) x₀.1 /
          (algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v) ^ (d x₀),
        (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 (d x₀) x₀.1).mp
          (hd_mem x₀)⟩ ^ (d x))
    (a : A) (n : ℕ) :
    P.valuation ⟨algebraMap A (FractionRing A) (decompose 𝒜 a n : A) /
          (algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v) ^ n,
        (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 n _).mp
          (decompose 𝒜 a n).2⟩ ^ (d x₀) ≤
      P.valuation ⟨algebraMap A (FractionRing A) x₀.1 /
          (algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v) ^ (d x₀),
        (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 (d x₀) x₀.1).mp
          (hd_mem x₀)⟩ ^ n := by
  classical
  let K₀ := degreeZeroField 𝒜
  let T : FractionRing A := algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v
  let fx₀ : K₀ := ⟨algebraMap A (FractionRing A) x₀.1 / T ^ (d x₀),
    (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 (d x₀) x₀.1).mp (hd_mem x₀)⟩
  let g : ℕ → A → K₀ := fun m z ↦
    ⟨algebraMap A (FractionRing A) (decompose 𝒜 z m : A) / T ^ m,
      (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 m _).mp (decompose 𝒜 z m).2⟩
  change P.valuation (g n a) ^ (d x₀) ≤ P.valuation fx₀ ^ n
  have ha_mem : a ∈ Algebra.adjoin k (t : Set A) := ht_adjoin ▸ trivial
  revert n
  refine Algebra.adjoin_induction
    (p := fun z _ ↦ ∀ m : ℕ, P.valuation (g m z) ^ (d x₀) ≤ P.valuation fx₀ ^ m)
    ?_ ?_ ?_ ?_ ha_mem
  · intro x hx m
    let x' : ↥t := ⟨x, hx⟩
    by_cases hm : m = d x'
    · subst hm
      have heq : g (d x') x =
          ⟨algebraMap A (FractionRing A) x'.1 / T ^ (d x'),
            (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 (d x') x'.1).mp (hd_mem x')⟩ := by
        apply Subtype.ext
        dsimp only [g, x']
        rw [decompose_of_mem_same 𝒜 (hd_mem x')]
      rw [heq]
      exact hmin x'
    · have h0 : (decompose 𝒜 x m : A) = 0 := decompose_of_mem_ne 𝒜 (hd_mem x') (Ne.symm hm)
      have heq : g m x = 0 := Subtype.ext (by dsimp only [g]; rw [h0, map_zero, zero_div]; rfl)
      rw [heq, map_zero, zero_pow hd₀.ne']
      exact zero_le
  · intro r m
    by_cases hm : m = 0
    · subst hm
      have heq : g 0 (algebraMap k A r) = algebraMap k K₀ r := by
        apply Subtype.ext
        dsimp only [g]
        rw [decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r), pow_zero, div_one,
          ← IsScalarTower.algebraMap_apply k A (FractionRing A)]
        rfl
      rw [heq, pow_zero]
      have hkle : P.valuation (algebraMap k K₀ r) ≤ 1 := by
        rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · exact le_of_eq (P.isTrivialOn.eq_one r hr0)
      exact pow_le_one' hkle (d x₀)
    · have h0 : (decompose 𝒜 (algebraMap k A r) m : A) = 0 :=
        decompose_of_mem_ne 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r) (Ne.symm hm)
      have heq : g m (algebraMap k A r) = 0 :=
        Subtype.ext (by dsimp only [g]; rw [h0, map_zero, zero_div]; rfl)
      rw [heq, map_zero, zero_pow hd₀.ne']
      exact zero_le
  · intro x y _ _ ihx ihy m
    have heq : g m (x + y) = g m x + g m y := by
      apply Subtype.ext
      change algebraMap A (FractionRing A) (decompose 𝒜 (x + y) m : A) / T ^ m =
        algebraMap A (FractionRing A) (decompose 𝒜 x m : A) / T ^ m +
        algebraMap A (FractionRing A) (decompose 𝒜 y m : A) / T ^ m
      rw [decompose_add, DirectSum.add_apply, AddSubmonoid.coe_add, map_add, add_div]
    rw [heq]
    have hadd := P.valuation.map_add (g m x) (g m y)
    rcases le_total (P.valuation (g m x)) (P.valuation (g m y)) with hle | hle
    · rw [max_eq_right hle] at hadd
      exact (pow_le_pow_left' hadd (d x₀)).trans (ihy m)
    · rw [max_eq_left hle] at hadd
      exact (pow_le_pow_left' hadd (d x₀)).trans (ihx m)
  · intro x y _ _ ihx ihy m
    have hT0 : T ≠ 0 := div_ne_zero (algebraMap_ne_zero hu0) (algebraMap_ne_zero hv0)
    have hmul : (decompose 𝒜 (x * y) m : A) =
        ∑ i ∈ (decompose 𝒜 x).support, ∑ j ∈ (decompose 𝒜 y).support,
          if i + j = m then (decompose 𝒜 x i : A) * (decompose 𝒜 y j : A) else 0 := by
      have hprod : x * y = ∑ i ∈ (decompose 𝒜 x).support, ∑ j ∈ (decompose 𝒜 y).support,
          (decompose 𝒜 x i : A) * (decompose 𝒜 y j : A) := by
        conv_lhs => rw [← sum_support_decompose 𝒜 x, ← sum_support_decompose 𝒜 y]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      have hdec := congrArg (fun z ↦ (decompose 𝒜 z m : A)) hprod
      rw [decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum] at hdec
      rw [hdec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i + j = m
      · rw [ite_eq_left hij, ← hij,
          decompose_of_mem_same 𝒜
            (SetLike.mul_mem_graded (decompose 𝒜 x i).2 (decompose 𝒜 y j).2)]
      · rw [ite_eq_right hij,
          decompose_of_mem_ne 𝒜
            (SetLike.mul_mem_graded (decompose 𝒜 x i).2 (decompose 𝒜 y j).2) hij]
    have heq : g m (x * y) =
        ∑ i ∈ (decompose 𝒜 x).support, ∑ j ∈ (decompose 𝒜 y).support,
          if i + j = m then g i x * g j y else 0 := by
      apply Subtype.ext
      dsimp only [g]
      rw [hmul, map_sum, div_eq_mul_inv, Finset.sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i + j = m
      · rw [ite_eq_left hij, ite_eq_left hij, ← div_eq_mul_inv, ← hij, pow_add]
        change algebraMap A (FractionRing A) ((decompose 𝒜 x i : A) * (decompose 𝒜 y j : A)) /
            (T ^ i * T ^ j) =
          (algebraMap A (FractionRing A) (decompose 𝒜 x i : A) / T ^ i) *
            (algebraMap A (FractionRing A) (decompose 𝒜 y j : A) / T ^ j)
        rw [map_mul]
        field_simp [hT0]
      · rw [ite_eq_right hij, ite_eq_right hij]
        simp
    rw [heq]
    refine val_pow_sum_le P.valuation hd₀ _ _ fun i _ ↦ ?_
    refine val_pow_sum_le P.valuation hd₀ _ _ fun j _ ↦ ?_
    by_cases hij : i + j = m
    · rw [ite_eq_left hij, map_mul, mul_pow]
      calc P.valuation (g i x) ^ d x₀ * P.valuation (g j y) ^ d x₀
          ≤ P.valuation fx₀ ^ i * P.valuation fx₀ ^ j := mul_le_mul' (ihx i) (ihy j)
        _ = P.valuation fx₀ ^ (i + j) := (pow_add _ _ _).symm
        _ = P.valuation fx₀ ^ m := by rw [hij]
    · rw [ite_eq_right hij, map_zero, zero_pow hd₀.ne']
      exact zero_le

private lemma exists_chart_subalgebra_le_integers [Algebra.FiniteType k A]
    (hzero : 𝒜 0 = Submodule.span k {(1 : A)}) {M : ℕ} {u v : A}
    (hu : u ∈ 𝒜 (M + 1)) (hu0 : u ≠ 0) (hv : v ∈ 𝒜 M) (hv0 : v ≠ 0)
    (P : TauCeti.Place k (degreeZeroField 𝒜)) :
    ∃ (d₀ : ℕ) (_ : 0 < d₀) (x₀ : A) (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0),
      ∀ b : degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne, (b : degreeZeroField 𝒜) ∈ P.integers := by
  classical
  let K₀ := degreeZeroField 𝒜
  let T : FractionRing A := algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v
  have hT0 : T ≠ 0 := div_ne_zero (algebraMap_ne_zero hu0) (algebraMap_ne_zero hv0)
  let : Algebra.FiniteType (𝒜 0) A := TauCeti.GradedAlgebra.finiteType_gradeZero_left 𝒜
  obtain ⟨s, hs_gen, hs_deg⟩ :=
    TauCeti.GradedAlgebra.exists_finset_adjoin_eq_top_and_mem_grade_ne_zero 𝒜
  let t : Finset A := insert u (s.filter (· ≠ 0))
  have ht_spec : ∀ x : ↥t, ∃ d : ℕ, 0 < d ∧ x.1 ∈ 𝒜 d := by
    rintro ⟨x, hx⟩
    rw [Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨hxs, _⟩
    · exact ⟨M + 1, Nat.succ_pos M, hu⟩
    · obtain ⟨n, hn, hmem⟩ := hs_deg x hxs
      exact ⟨n, Nat.pos_of_ne_zero hn, hmem⟩
  let d : ↥t → ℕ := fun x ↦ (ht_spec x).choose
  have hd_pos : ∀ x : ↥t, 0 < d x := fun x ↦ (ht_spec x).choose_spec.1
  have hd_mem : ∀ x : ↥t, x.1 ∈ 𝒜 (d x) := fun x ↦ (ht_spec x).choose_spec.2
  have hx_ne : ∀ x : ↥t, x.1 ≠ 0 := by
    rintro ⟨x, hx⟩
    rw [Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨_, hx0⟩
    · exact hu0
    · exact hx0
  have ht_adjoin : Algebra.adjoin k (t : Set A) = ⊤ :=
    adjoin_k_top_of_gradeZero 𝒜 hzero hs_gen fun y hy ↦ by
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy, hy0⟩))
  let fx : ↥t → K₀ := fun x ↦
    ⟨algebraMap A (FractionRing A) x.1 / T ^ (d x),
      (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 (d x) x.1).mp (hd_mem x)⟩
  have hfx0 : ∀ x : ↥t, fx x ≠ 0 := fun x h ↦ by
    have hval := congrArg Subtype.val h
    change algebraMap A (FractionRing A) x.1 / T ^ (d x) = 0 at hval
    exact div_ne_zero (algebraMap_ne_zero (hx_ne x)) (pow_ne_zero (d x) hT0) hval
  let u₀ : ↥t := ⟨u, Finset.mem_insert_self u _⟩
  obtain ⟨x₀, _, hx₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (↥t))
    (fun x ↦ (P.ord (fx x) : ℚ) / (d x : ℚ)) ⟨u₀, Finset.mem_univ u₀⟩
  let d₀ : ℕ := d x₀
  have hd₀_pos : 0 < d₀ := hd_pos x₀
  have hx₀_ne : x₀.1 ≠ 0 := hx_ne x₀
  have hx₀_mem : x₀.1 ∈ 𝒜 d₀ := hd_mem x₀
  have hval_min : ∀ x : ↥t, P.valuation (fx x) ^ d₀ ≤ P.valuation (fx x₀) ^ (d x) := fun x ↦ by
    have hq := hx₀_min x (Finset.mem_univ x)
    have hd₀Q : (0 : ℚ) < (d₀ : ℚ) := Nat.cast_pos.mpr hd₀_pos
    have hdxQ : (0 : ℚ) < (d x : ℚ) := Nat.cast_pos.mpr (hd_pos x)
    have hmulQ : (P.ord (fx x₀) : ℚ) * (d x : ℚ) ≤ (P.ord (fx x) : ℚ) * (d₀ : ℚ) :=
      (div_le_div_iff₀ hd₀Q hdxQ).mp hq
    have hmulZ : P.ord (fx x₀) * (d x : ℤ) ≤ P.ord (fx x) * (d₀ : ℤ) := by exact_mod_cast hmulQ
    rw [P.valuation_eq_exp_neg_ord (hfx0 x), P.valuation_eq_exp_neg_ord (hfx0 x₀),
      ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_le_exp]
    simp only [nsmul_eq_mul]
    rw [mul_neg, mul_neg, neg_le_neg_iff, mul_comm (d₀ : ℤ), mul_comm (d x : ℤ)]
    exact hmulZ
  refine ⟨d₀, hd₀_pos, x₀.1, hx₀_mem, hx₀_ne, ?_⟩
  rintro ⟨z, hz_mem⟩
  obtain ⟨m, a, ha, hz⟩ := (mem_degreeZeroAwaySubalgebra_iff 𝒜 hx₀_mem hx₀_ne z).mp hz_mem
  have hz_eq : z =
      ⟨algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) (x₀.1 ^ m),
        (mem_degreeZeroField_iff 𝒜 _).mpr
          ⟨m * d₀, a, x₀.1 ^ m, ha, pow_mem_graded 𝒜 hx₀_mem m,
            pow_ne_zero m hx₀_ne, rfl⟩⟩ :=
    Subtype.ext hz
  have hbound := val_pow_graded_proj_le 𝒜 hu hu0 hv hv0 t ht_adjoin d hd_mem P x₀ hd₀_pos
    hval_min a (m * d₀)
  have hsame : (decompose 𝒜 a (m * d₀) : A) = a := decompose_of_mem_same 𝒜 ha
  have hmul_eq : z * fx x₀ ^ m =
      ⟨algebraMap A (FractionRing A) (decompose 𝒜 a (m * d₀) : A) / T ^ (m * d₀),
        (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 (m * d₀) _).mp
          (decompose 𝒜 a (m * d₀)).2⟩ := by
    apply Subtype.ext
    rw [hz_eq]
    change (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) (x₀.1 ^ m)) *
        (algebraMap A (FractionRing A) x₀.1 / T ^ d₀) ^ m =
      algebraMap A (FractionRing A) (decompose 𝒜 a (m * d₀) : A) / T ^ (m * d₀)
    rw [hsame, div_pow, ← map_pow, ← pow_mul, mul_comm d₀ m]
    have hx₀mK : algebraMap A (FractionRing A) (x₀.1 ^ m) ≠ 0 :=
      algebraMap_ne_zero (pow_ne_zero m hx₀_ne)
    field_simp [hx₀mK, hT0]
  rw [← hmul_eq, map_mul, mul_pow, map_pow, ← pow_mul] at hbound
  change P.valuation z ^ d₀ * P.valuation (fx x₀) ^ (m * d₀) ≤
    P.valuation (fx x₀) ^ (m * d₀) at hbound
  have hfxm_pos : 0 < P.valuation (fx x₀) ^ (m * d₀) :=
    zero_lt_iff.mpr (pow_ne_zero _ (P.valuation.ne_zero_iff.mpr (hfx0 x₀)))
  have hpow1 : P.valuation z ^ d₀ ≤ 1 :=
    le_of_mul_le_mul_right (by simpa only [one_mul] using hbound) hfxm_pos
  exact P.mem_integers_iff.mpr (pow_le_one_of_pow_le_one hd₀_pos hpow1)

end Surjectivity

section PlaceOfPrimeHelpers

private lemma mul_inv_mem_integers {F R : Type*} [Field F] [CommRing R] [Algebra R F]
    {O : ValuationSubring F} (hR : ∀ r : R, algebraMap R F r ∈ O)
    (r s : R) (hs_unit : IsUnit ((algebraMap R F).codRestrict O hR s)) :
    ∃ y : O, (y : F) * algebraMap R F s = algebraMap R F r := by
  let iR : R →+* O := (algebraMap R F).codRestrict O hR
  let uinv : O := ((hs_unit.unit⁻¹ : Oˣ) : O)
  refine ⟨iR r * uinv, ?_⟩
  have hmul : uinv * hs_unit.unit = (1 : O) := by exact_mod_cast hs_unit.unit.inv_mul
  have hval : (uinv : F) * ((hs_unit.unit : O) : F) = 1 :=
    congrArg (fun x : O ↦ (x : F)) hmul
  rw [IsUnit.unit_spec] at hval
  have hsF : ((iR s : O) : F) = algebraMap R F s := rfl
  have hrF : ((iR r : O) : F) = algebraMap R F r := rfl
  calc ((iR r * uinv : O) : F) * algebraMap R F s
      = (iR r : F) * ((uinv : F) * algebraMap R F s) := by
          change ((iR r : F) * (uinv : F)) * algebraMap R F s = _
          ring
    _ = algebraMap R F r * 1 := by rw [← hrF, ← hsF, hval]
    _ = algebraMap R F r := mul_one _

private lemma exists_mk'_of_mem_integers_ofPrime {k' F R : Type*} [Field k'] [Field F] [CommRing R]
    [IsDedekindDomain R] [Algebra k' R] [Algebra R F] [IsFractionRing R F] [Algebra k' F]
    [IsScalarTower k' R F] (q₀_spec : IsDedekindDomain.HeightOneSpectrum R)
    {z : F} (hz : z ∈ (TauCeti.Place.ofPrime k' F q₀_spec).integers) :
    ∃ r s : R, s ∉ q₀_spec.asIdeal ∧ z * algebraMap R F s = algebraMap R F r := by
  let O := (TauCeti.Place.ofPrime k' F q₀_spec).integers
  obtain ⟨⟨r, ⟨s, hs⟩⟩, hz_eq⟩ := IsLocalization.mk'_surjective q₀_spec.asIdeal.primeCompl
    (S := O) ⟨z, hz⟩
  have hspec : (⟨z, hz⟩ : O) * algebraMap R O s = algebraMap R O r := by
    rw [← hz_eq, mul_comm]
    exact IsLocalization.mk'_spec' O r ⟨s, hs⟩
  refine ⟨r, s, hs, ?_⟩
  exact congrArg (fun x : O ↦ (x : F)) hspec

private lemma eq_ofPrime_of_subring_le_integers {k' F R : Type*} [Field k'] [Field F] [CommRing R]
    [IsDedekindDomain R] [Algebra k' R] [Algebra R F] [IsFractionRing R F] [Algebra k' F]
    [IsScalarTower k' R F] (P : TauCeti.Place k' F)
    (hR : ∀ r : R, algebraMap R F r ∈ P.integers)
    (𝔮₀ : Ideal R) (h𝔮₀ : 𝔮₀ = (IsLocalRing.maximalIdeal P.integers).comap
      ((algebraMap R F).codRestrict P.integers hR)) :
    ∃ (h𝔮₀_prime : 𝔮₀.IsPrime) (h𝔮₀_ne_bot : 𝔮₀ ≠ ⊥),
      TauCeti.Place.ofPrime k' F ⟨𝔮₀, h𝔮₀_prime, h𝔮₀_ne_bot⟩ = P := by
  let iR : R →+* P.integers := (algebraMap R F).codRestrict P.integers hR
  have h𝔮₀_prime : 𝔮₀.IsPrime := h𝔮₀ ▸ Ideal.IsPrime.comap iR
  have h𝔮₀_ne_bot : 𝔮₀ ≠ ⊥ := by
    intro hbot
    apply P.integers_ne_top
    rw [eq_top_iff]
    intro z _
    rcases eq_or_ne z 0 with rfl | _
    · exact zero_mem _
    · obtain ⟨r, s, hs_nzd, hrs⟩ := IsFractionRing.div_surjective (A := R) z
      have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs_nzd
      have hs_nmem : s ∉ 𝔮₀ := by rw [hbot, Ideal.mem_bot]; exact hs0
      have hs_nmem' : iR s ∉ IsLocalRing.maximalIdeal P.integers := by
        simpa only [h𝔮₀, Ideal.mem_comap] using hs_nmem
      have hs_unit : IsUnit (iR s) := IsLocalRing.notMem_maximalIdeal.mp hs_nmem'
      obtain ⟨y, hy_mul⟩ := mul_inv_mem_integers hR r s hs_unit
      have hsF0 : algebraMap R F s ≠ 0 := IsFractionRing.to_map_eq_zero_iff.ne.mpr hs0
      have hy_eq : (y : F) = z := by
        rw [← hrs, eq_div_iff hsF0]
        exact hy_mul
      exact hy_eq ▸ y.2
  let q₀_spec : IsDedekindDomain.HeightOneSpectrum R := ⟨𝔮₀, h𝔮₀_prime, h𝔮₀_ne_bot⟩
  refine ⟨h𝔮₀_prime, h𝔮₀_ne_bot, TauCeti.Place.eq_of_integers_le fun z hz ↦ ?_⟩
  obtain ⟨r, s, hs_nmem, hmul⟩ := exists_mk'_of_mem_integers_ofPrime q₀_spec hz
  have hs_nmem0 : s ∉ 𝔮₀ := hs_nmem
  have hs_nmem' : iR s ∉ IsLocalRing.maximalIdeal P.integers := by
    simpa only [h𝔮₀, Ideal.mem_comap] using hs_nmem0
  have hs_unit : IsUnit (iR s) := IsLocalRing.notMem_maximalIdeal.mp hs_nmem'
  obtain ⟨y, hy_mul⟩ := mul_inv_mem_integers hR r s hs_unit
  have hs0 : s ≠ 0 := fun h ↦ hs_nmem0 (h ▸ 𝔮₀.zero_mem)
  have hsF0 : algebraMap R F s ≠ 0 := IsFractionRing.to_map_eq_zero_iff.ne.mpr hs0
  have hy_eq : (y : F) = z := mul_right_cancel₀ hsF0 (hy_mul.trans hmul.symm)
  exact hy_eq ▸ y.2

end PlaceOfPrimeHelpers

section Surjectivity2

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
variable (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-- Every place `P` of `degreeZeroField 𝒜 / k` is induced by a homogeneous height-one prime
ideal `𝔭` of `A` under `homHeightOnePrimeToPlace`. -/
theorem homHeightOnePrimeToPlace_surjective [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (P : TauCeti.Place k (degreeZeroField 𝒜)) :
    ∃ (𝔭 : Ideal A) (h𝔭 : IsHomHeightOnePrime 𝒜 𝔭),
      homHeightOnePrimeToPlace 𝒜 hdim hzero heff 𝔭 h𝔭 = P := by
  classical
  let K₀ := degreeZeroField 𝒜
  obtain ⟨M, u, v, hu, hu0, hv, hv0⟩ := exists_unit_grade_one 𝒜 heff
  obtain ⟨d₀, hd₀_pos, x₀, hx₀_mem, hx₀_ne, hB₀_le_P⟩ :=
    exists_chart_subalgebra_le_integers 𝒜 hzero hu hu0 hv hv0 P
  let B₀ := degreeZeroAwaySubalgebra 𝒜 hx₀_mem hx₀_ne
  have hB₀_frac : IsFractionRing B₀ K₀ :=
    isFractionRing_degreeZeroAwaySubalgebra 𝒜 hd₀_pos hx₀_mem hx₀_ne
  have hB₀_ded : IsDedekindDomain B₀ :=
    isDedekindDomain_degreeZeroAwaySubalgebra 𝒜 hdim hzero heff hd₀_pos hx₀_mem hx₀_ne
  let iB : B₀ →+* P.integers := (algebraMap B₀ K₀).codRestrict P.integers hB₀_le_P
  let 𝔮₀ : Ideal B₀ := (IsLocalRing.maximalIdeal P.integers).comap iB
  obtain ⟨h𝔮₀_prime, h𝔮₀_ne_bot, hQP⟩ :=
    eq_ofPrime_of_subring_le_integers P hB₀_le_P 𝔮₀ rfl
  let q₀_spec : IsDedekindDomain.HeightOneSpectrum B₀ := ⟨𝔮₀, h𝔮₀_prime, h𝔮₀_ne_bot⟩
  obtain ⟨𝔭, h𝔭, hx₀_nmem_𝔭, hlift_iff⟩ :=
    exists_homHeightOnePrime_over_prime 𝒜 hdim hzero heff hd₀_pos hx₀_mem hx₀_ne
      𝔮₀ h𝔮₀_prime h𝔮₀_ne_bot
  refine ⟨𝔭, h𝔭, ?_⟩
  symm
  rw [← hQP]
  refine TauCeti.Place.eq_of_integers_le fun z hz ↦ ?_
  rw [mem_integers_homHeightOnePrimeToPlace_iff]
  let : 𝔭.IsPrime := h𝔭.1
  obtain ⟨r, s, hs, hvalK⟩ := exists_mk'_of_mem_integers_ofPrime q₀_spec hz
  rcases r with ⟨rz, hr_mem⟩
  obtain ⟨mr, ar, har, hrz⟩ := (mem_degreeZeroAwaySubalgebra_iff 𝒜 hx₀_mem hx₀_ne rz).mp hr_mem
  rcases s with ⟨sz, hs_mem⟩
  obtain ⟨ms, as, has, hsz⟩ := (mem_degreeZeroAwaySubalgebra_iff 𝒜 hx₀_mem hx₀_ne sz).mp hs_mem
  have hms_mk : (⟨⟨algebraMap A (FractionRing A) as / algebraMap A (FractionRing A) (x₀ ^ ms),
        (mem_degreeZeroField_iff 𝒜 _).mpr
          ⟨ms * d₀, as, x₀ ^ ms, has, pow_mem_graded 𝒜 hx₀_mem ms,
            pow_ne_zero ms hx₀_ne, rfl⟩⟩,
      ⟨ms, as, has, rfl⟩⟩ : B₀) = ⟨sz, hs_mem⟩ := by
    apply Subtype.ext; apply Subtype.ext
    exact hsz.symm
  have has_nmem_𝔭 : as ∉ 𝔭 := fun has_mem ↦
    hs (hms_mk ▸ (hlift_iff ms has).mp has_mem)
  have has_pow_nmem : as * x₀ ^ mr ∈ 𝔭.primeCompl := fun hm ↦ by
    rcases h𝔭.1.mem_or_mem hm with ha | hxpow
    · exact has_nmem_𝔭 ha
    · exact hx₀_nmem_𝔭 (h𝔭.1.mem_of_pow_mem mr hxpow)
  have has0 : as ≠ 0 := fun h ↦ has_nmem_𝔭 (h ▸ 𝔭.zero_mem)
  have hsK0 : sz.1 ≠ 0 := by
    rw [hsz]
    exact div_ne_zero (algebraMap_ne_zero has0) (algebraMap_ne_zero (pow_ne_zero ms hx₀_ne))
  have hz_frac : (z : FractionRing A) =
      algebraMap A (FractionRing A) (ar * x₀ ^ ms) /
        algebraMap A (FractionRing A) (as * x₀ ^ mr) := by
    have hvalF := congrArg Subtype.val hvalK
    change (z : FractionRing A) * sz.1 = rz.1 at hvalF
    rw [eq_div_of_mul_eq hsK0 hvalF, hrz, hsz]
    simp only [map_mul, map_pow]
    have hx₀K : algebraMap A (FractionRing A) x₀ ≠ 0 := algebraMap_ne_zero hx₀_ne
    have hasK : algebraMap A (FractionRing A) as ≠ 0 := algebraMap_ne_zero has0
    field_simp [hx₀K, hasK]
  refine ⟨IsLocalization.mk' (Localization.AtPrime 𝔭) (ar * x₀ ^ ms)
    (⟨as * x₀ ^ mr, has_pow_nmem⟩ : 𝔭.primeCompl), ?_⟩
  rw [hz_frac]
  have hdenK : algebraMap A (FractionRing A) (as * x₀ ^ mr) ≠ 0 :=
    algebraMap_ne_zero (mul_ne_zero has0 (pow_ne_zero mr hx₀_ne))
  refine (eq_div_iff hdenK).mpr ?_
  rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime 𝔭) (FractionRing A), ← map_mul,
    mul_comm,
    IsLocalization.mk'_spec' (Localization.AtPrime 𝔭) (ar * x₀ ^ ms)
      ⟨as * x₀ ^ mr, has_pow_nmem⟩,
    ← IsScalarTower.algebraMap_apply A (Localization.AtPrime 𝔭) (FractionRing A)]

/-- Canonical bijection `{𝔭 : Ideal A // IsHomHeightOnePrime 𝒜 𝔭} ≃ TauCeti.Place k K₀`
between homogeneous height-one prime ideals of `A` and places of `degreeZeroField 𝒜 / k`. -/
def homHeightOnePrimeEquivPlace [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ) :
    {𝔭 : Ideal A // IsHomHeightOnePrime 𝒜 𝔭} ≃ TauCeti.Place k (degreeZeroField 𝒜) :=
  Equiv.ofBijective
    (fun p ↦ homHeightOnePrimeToPlace 𝒜 hdim hzero heff p.1 p.2)
    ⟨homHeightOnePrimeToPlace_injective 𝒜 hdim hzero heff, fun P ↦ by
      obtain ⟨𝔭, h𝔭, hP⟩ := homHeightOnePrimeToPlace_surjective 𝒜 hdim hzero heff P
      exact ⟨⟨𝔭, h𝔭⟩, hP⟩⟩

@[simp]
theorem homHeightOnePrimeEquivPlace_apply [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (p : {𝔭 : Ideal A // IsHomHeightOnePrime 𝒜 𝔭}) :
    homHeightOnePrimeEquivPlace 𝒜 hdim hzero heff p =
      homHeightOnePrimeToPlace 𝒜 hdim hzero heff p.1 p.2 := rfl

end Surjectivity2

end

end AlgebraicGeometry.GradedSurfaceCurve

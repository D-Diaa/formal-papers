module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.NormOrder
public import PaperLib.AlgebraicGeometry.ChowGroup.OrderOfVanishing
public import PaperLib.AlgebraicGeometry.ChowGroup.ProperPushforward
public import PaperLib.AlgebraicGeometry.ChowGroup.RationalEquivalence
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import PaperLib.AlgebraicGeometry.IntersectionTheory.CartierCommutativity
public import PaperLib.AlgebraicGeometry.IntersectionTheory.CartierIntersection
public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem
import PaperLib.AlgebraicGeometry.IntersectionTheory.CartierProjection
import PaperLib.AlgebraicGeometry.Normalization.Absolute
import PaperLib.AlgebraicGeometry.Picard.Basic
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Scheme.Regular
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.OrderOfVanishing
import TauCeti.RingTheory.UniversallyJapanese

/-!
# Cartier Divisor Descent and Two-Dimensional Normal Local Reciprocity

Following Fulton's *Intersection Theory* (Theorem 2.4, Lemma A.2.6) and Stacks Project Tag 02R9,
this module establishes consecutive-degree homogeneous prime avoidance over arbitrary commutative
rings, two-dimensional normal local domain coprime factorization and divisor-order reciprocity,
and Cartier–principal cycle vanishing `c₁([𝒪_W(I)]) ∩_cyc div_W(r) = 0` on normal schemes.

## Main declarations

- `AlgebraicGeometry.Chow.exists_consecutive_degree_mem_basicOpen`: consecutive-degree homogeneous
  prime avoidance on `Proj 𝒜` over an arbitrary commutative ring.
- `IsLocalRing.krullDimLE_one_localizationAtPrime`, `IsLocalRing.ordFracAddAtPrime`,
  `IsLocalRing.ordFracAddAtPrime_def`, `IsLocalRing.ordFracAddAtPrime_zero`,
  `IsLocalRing.ordFracAddAtPrime_one`, `IsLocalRing.ordFracAddAtPrime_mul`,
  `IsLocalRing.ordFracAddAtPrime_inv`, `IsLocalRing.ordFracAddAtPrime_div`,
  `IsLocalRing.ordFracAddAtPrime_algebraMap`: additive order at height-one primes.
- `IsLocalRing.exists_unit_algebraMap_eq_of_ordFracAdd_eq_zero`,
  `IsLocalRing.exists_div_coprime_of_ordFracAdd_eq_zero`,
  `IsLocalRing.krullDimLE_one_quotient_of_height_eq_one`,
  `IsLocalRing.localizationToFractionQuotient`,
  `IsLocalRing.localizationToFractionQuotient_algebraMap`,
  `IsLocalRing.residueAtPrime`, `IsLocalRing.residueAtPrime_eq_div`,
  `IsLocalRing.sum_ordFracAddAtPrime_mul_ord_quotient_eq_div`,
  `IsLocalRing.sum_ordFracAdd_mul_ord_quotient_eq`: coprime factorization and two-dimensional
  normal local reciprocity.
- `AlgebraicGeometry.Chow.intersectCycle_principalCycle_eq_zero_of_disjoint`: Cartier–principal
  cycle vanishing on normal schemes.
-/

public section

open AlgebraicGeometry CategoryTheory Order Topology TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

universe u

/-! ### 1. Consecutive-Degree Homogeneous Prime Avoidance -/

namespace AlgebraicGeometry.Chow

section HomogeneousPrimeAvoidance

private lemma prod_mem_graded {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] {α : Type*} (s : Finset α)
    (d : α → ℕ) (g : α → A) (hg : ∀ a ∈ s, g a ∈ 𝒜 (d a)) :
    (∏ a ∈ s, g a) ∈ 𝒜 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty] using SetLike.GradedOne.one_mem (A := 𝒜)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact SetLike.GradedMul.mul_mem (hg a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma exists_homogeneous_mem_notMem {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {x y : Proj 𝒜} (hxy : ¬ y.asHomogeneousIdeal ≤ x.asHomogeneousIdeal) :
    ∃ (k : ℕ) (h : 𝒜 k), (h : A) ∈ y.asHomogeneousIdeal ∧ (h : A) ∉ x.asHomogeneousIdeal := by
  classical
  have hle : ¬ y.asHomogeneousIdeal.toIdeal ≤ x.asHomogeneousIdeal.toIdeal := hxy
  rw [IsConcreteLE.not_le_iff_exists] at hle
  obtain ⟨a, hay, hax⟩ := hle
  have hnot_all : ¬ ∀ k ∈ (DirectSum.decompose 𝒜 a).support,
      (DirectSum.decompose 𝒜 a k : A) ∈ x.asHomogeneousIdeal.toIdeal := fun hall ↦
    hax (by rw [← DirectSum.sum_support_decompose 𝒜 a]; exact Ideal.sum_mem _ hall)
  push Not at hnot_all
  obtain ⟨k, _, hkx⟩ := hnot_all
  exact ⟨k, DirectSum.decompose 𝒜 a k, y.asHomogeneousIdeal.isHomogeneous k hay, hkx⟩

private lemma exists_maximal_ideal_le {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (T : Finset (Proj 𝒜)) {z : Proj 𝒜} (hz : z ∈ T) :
    ∃ x ∈ T, z.asHomogeneousIdeal ≤ x.asHomogeneousIdeal ∧
      ∀ y ∈ T, x.asHomogeneousIdeal ≤ y.asHomogeneousIdeal → y = x := by
  classical
  let s : Finset (HomogeneousIdeal 𝒜) := T.image ProjectiveSpectrum.asHomogeneousIdeal
  have hne : (s.filter (z.asHomogeneousIdeal ≤ ·)).Nonempty :=
    ⟨z.asHomogeneousIdeal, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz, le_rfl⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := (s.filter (z.asHomogeneousIdeal ≤ ·)).exists_maximal hne
  obtain ⟨hIs, hzI⟩ := Finset.mem_filter.mp hI_mem
  obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hIs
  refine ⟨x, hxT, hzI, fun y hyT hxy ↦ ?_⟩
  have hy_mem : y.asHomogeneousIdeal ∈ s.filter (z.asHomogeneousIdeal ≤ ·) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hyT, hzI.trans hxy⟩
  exact ProjectiveSpectrum.ext (le_antisymm (hI_max hy_mem hxy) hxy)

/-- **Consecutive-degree homogeneous prime avoidance.** Let `𝒜` be an `ℕ`-graded commutative ring
such that `Proj 𝒜` is covered by standard opens `D₊(f i)` of homogeneous elements `f i ∈ 𝒜 1`.
For every finite set `T : Finset (Proj 𝒜)`, there exist `d : ℕ`, `r₁ ∈ 𝒜 d`, and `r₂ ∈ 𝒜 (d + 1)`
such that every `x ∈ T` lies in both `Proj.basicOpen 𝒜 r₁` and `Proj.basicOpen 𝒜 r₂`. This holds
over arbitrary commutative rings (in particular, over finite fields). -/
theorem exists_consecutive_degree_mem_basicOpen {A : Type u} {σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {ι : Type*} (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (f i) = ⊤) (T : Finset (Proj 𝒜)) :
    ∃ (d : ℕ) (r₁ : 𝒜 d) (r₂ : 𝒜 (d + 1)),
      ∀ x ∈ T, x ∈ Proj.basicOpen 𝒜 (r₁ : A) ∧ x ∈ Proj.basicOpen 𝒜 (r₂ : A) := by
  classical
  by_cases hT : T = ∅
  · subst hT
    exact ⟨0, ⟨1, SetLike.GradedOne.one_mem⟩, ⟨0, zero_mem _⟩,
      fun x hx ↦ (Finset.notMem_empty x hx).elim⟩
  let S : Finset (Proj 𝒜) :=
    T.filter fun x ↦ ∀ y ∈ T, x.asHomogeneousIdeal ≤ y.asHomogeneousIdeal → y = x
  have hS_sub : S ⊆ T := Finset.filter_subset _ _
  have hT_le_S : ∀ z ∈ T, ∃ x ∈ S, z.asHomogeneousIdeal ≤ x.asHomogeneousIdeal := fun z hz ↦ by
    obtain ⟨x, hxT, hzx, hmax⟩ := exists_maximal_ideal_le T hz
    exact ⟨x, Finset.mem_filter.mpr ⟨hxT, hmax⟩, hzx⟩
  have hi_ex : ∀ x : Proj 𝒜, ∃ i : ι, f i ∉ x.asHomogeneousIdeal := fun x ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.symm ▸ Opens.mem_top x); exact ⟨i, hi⟩
  choose idx hidx using hi_ex
  have hh_ex : ∀ x ∈ S, ∀ y ∈ S.erase x,
      ∃ (k : ℕ) (h : 𝒜 k), (h : A) ∈ y.asHomogeneousIdeal ∧ (h : A) ∉ x.asHomogeneousIdeal :=
    fun x hx y hy ↦ exists_homogeneous_mem_notMem fun hle ↦
      (Finset.ne_of_mem_erase hy).symm
        ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2 x (hS_sub hx) hle)
  let degXY (x y : Proj 𝒜) : ℕ :=
    if h : x ∈ S ∧ y ∈ S.erase x then (hh_ex x h.1 y h.2).choose else 0
  let elemXY (x y : Proj 𝒜) : A :=
    if h : x ∈ S ∧ y ∈ S.erase x then ((hh_ex x h.1 y h.2).choose_spec.choose : A) else 1
  let dX (x : Proj 𝒜) : ℕ := 1 + ∑ y ∈ S.erase x, degXY x y
  let gX (x : Proj 𝒜) : A := f (idx x) * ∏ y ∈ S.erase x, elemXY x y
  have hdX_pos (x : Proj 𝒜) : 0 < dX x := Nat.add_pos_left one_pos _
  have hgX_mem (x : Proj 𝒜) (hx : x ∈ S) : gX x ∈ 𝒜 (dX x) :=
    SetLike.GradedMul.mul_mem (hf (idx x)) <| prod_mem_graded (S.erase x) (degXY x) (elemXY x)
      fun y hy ↦ by
        have hxy : x ∈ S ∧ y ∈ S.erase x := ⟨hx, hy⟩
        simp only [elemXY, degXY, dite_eq_left hxy]; exact (hh_ex x hx y hy).choose_spec.choose.2
  have hgX_not_x (x : Proj 𝒜) (hx : x ∈ S) : gX x ∉ x.asHomogeneousIdeal := fun hmem ↦ by
    rcases x.isPrime.mem_or_mem hmem with h1 | h2
    · exact hidx x h1
    · rw [x.isPrime.prod_mem_iff] at h2
      obtain ⟨y, hy, hyx⟩ := h2
      have hxy : x ∈ S ∧ y ∈ S.erase x := ⟨hx, hy⟩
      simp only [elemXY, dite_eq_left hxy] at hyx
      exact (hh_ex x hx y hy).choose_spec.choose_spec.2 hyx
  have hgX_in_y (x : Proj 𝒜) (hx : x ∈ S) (y : Proj 𝒜) (hy : y ∈ S) (hxy : x ≠ y) :
      gX x ∈ y.asHomogeneousIdeal := by
    have hy_er : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Finset.mul_prod_erase _ _ hy_er]
    refine Ideal.mul_mem_right _ _ ?_
    have hcond : x ∈ S ∧ y ∈ S.erase x := ⟨hx, hy_er⟩
    simp only [elemXY, dite_eq_left hcond]
    exact (hh_ex x hx y hy_er).choose_spec.choose_spec.1
  let D : ℕ := ∏ x ∈ S, dX x
  have hD_pos : 0 < D := Finset.prod_pos fun x _ ↦ hdX_pos x
  have hdX_dvd (x : Proj 𝒜) (hx : x ∈ S) : dX x ∣ D := Finset.dvd_prod_of_mem dX hx
  have hexp_pos (x : Proj 𝒜) (hx : x ∈ S) : 0 < D / dX x :=
    Nat.div_pos (Nat.le_of_dvd hD_pos (hdX_dvd x hx)) (hdX_pos x)
  have hpow_mem (x : Proj 𝒜) (hx : x ∈ S) : gX x ^ (D / dX x) ∈ 𝒜 D := by
    have hmul : (D / dX x) * dX x = D := Nat.div_mul_cancel (hdX_dvd x hx)
    simpa only [smul_eq_mul, hmul] using SetLike.pow_mem_graded (D / dX x) (hgX_mem x hx)
  let r₁A : A := ∑ x ∈ S, gX x ^ (D / dX x)
  let r₂A : A := ∑ x ∈ S, f (idx x) * gX x ^ (D / dX x)
  have hr₁_not_S (x : Proj 𝒜) (hx : x ∈ S) : r₁A ∉ x.asHomogeneousIdeal := fun hmem ↦ by
    have hsplit : r₁A = gX x ^ (D / dX x) + ∑ y ∈ S.erase x, gX y ^ (D / dX y) :=
      (Finset.add_sum_erase S (fun y ↦ gX y ^ (D / dX y)) hx).symm
    have hrest : (∑ y ∈ S.erase x, gX y ^ (D / dX y)) ∈ x.asHomogeneousIdeal :=
      Ideal.sum_mem _ fun y hy ↦ Ideal.pow_mem_of_mem _
        (hgX_in_y y (Finset.mem_of_mem_erase hy) x hx (Finset.ne_of_mem_erase hy)) _
        (hexp_pos y (Finset.mem_of_mem_erase hy))
    rw [hsplit] at hmem
    exact hgX_not_x x hx (x.isPrime.mem_of_pow_mem _ ((Ideal.add_mem_iff_left _ hrest).mp hmem))
  have hr₂_not_S (x : Proj 𝒜) (hx : x ∈ S) : r₂A ∉ x.asHomogeneousIdeal := fun hmem ↦ by
    have hsplit : r₂A = f (idx x) * gX x ^ (D / dX x) +
        ∑ y ∈ S.erase x, f (idx y) * gX y ^ (D / dX y) :=
      (Finset.add_sum_erase S (fun y ↦ f (idx y) * gX y ^ (D / dX y)) hx).symm
    have hrest : (∑ y ∈ S.erase x, f (idx y) * gX y ^ (D / dX y)) ∈ x.asHomogeneousIdeal :=
      Ideal.sum_mem _ fun y hy ↦ Ideal.mul_mem_left _ _ <| Ideal.pow_mem_of_mem _
        (hgX_in_y y (Finset.mem_of_mem_erase hy) x hx (Finset.ne_of_mem_erase hy)) _
        (hexp_pos y (Finset.mem_of_mem_erase hy))
    rw [hsplit] at hmem
    rcases x.isPrime.mem_or_mem ((Ideal.add_mem_iff_left _ hrest).mp hmem) with h1 | h2
    · exact hidx x h1
    · exact hgX_not_x x hx (x.isPrime.mem_of_pow_mem _ h2)
  refine ⟨D, ⟨r₁A, sum_mem fun x hx ↦ hpow_mem x hx⟩, ⟨r₂A, sum_mem fun x hx ↦ by
    have h := SetLike.GradedMul.mul_mem (hf (idx x)) (hpow_mem x hx); rwa [add_comm] at h⟩,
    fun z hz ↦ ?_⟩
  obtain ⟨x, hxS, hzx⟩ := hT_le_S z hz
  exact ⟨fun hz1 ↦ hr₁_not_S x hxS (hzx hz1), fun hz2 ↦ hr₂_not_S x hxS (hzx hz2)⟩

end HomogeneousPrimeAvoidance

end AlgebraicGeometry.Chow

/-! ### 2. Two-Dimensional Normal Local Domain Coprime Factorization and Reciprocity -/

namespace IsLocalRing

section OrdFracAtPrime

/-- The localization of any commutative ring `R` at a height-one prime `p` has Krull dimension at
most `1`. -/
theorem krullDimLE_one_localizationAtPrime {R : Type*} [CommRing R]
    (p : Ideal R) [p.IsPrime] (hp : p.height = 1) :
    Ring.KrullDimLE 1 (Localization.AtPrime p) := by
  rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p),
    hp]; rfl

private lemma mem_minimalPrimes_span_iff_height_eq_one {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {a : R} (ha : a ≠ 0) (p : Ideal R) :
    p ∈ (Ideal.span {a}).minimalPrimes ↔ p.IsPrime ∧ p.height = 1 ∧ a ∈ p := by
  have hne0 : ∀ {q : Ideal R} [q.IsPrime], a ∈ q → q.height ≠ 0 := fun {q} _ haq h0 ↦ by
    have hq0 := Ideal.height_eq_zero_iff.mp h0
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hq0
    exact ha (by rwa [hq0, Ideal.mem_bot] at haq)
  refine ⟨fun hp ↦ ?_, fun ⟨hp, hht, hap⟩ ↦ ?_⟩
  · have : p.IsPrime := hp.1.1
    have hap : a ∈ p := (Ideal.span_singleton_le_iff_mem p).mp hp.1.2
    exact ⟨this, le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp)
      (Order.one_le_iff_ne_zero.mpr (hne0 hap)), hap⟩
  · obtain ⟨q, hq, hqp⟩ :=
      Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem p).mpr hap)
    have : q.IsPrime := hq.1.1
    have haq : a ∈ q := (Ideal.span_singleton_le_iff_mem q).mp hq.1.2
    exact (eq_of_le_of_not_lt hqp fun hlt ↦
      not_le.mpr (Ideal.height_strict_mono_of_isPrime_of_isPrime hlt)
        (hht.le.trans (Order.one_le_iff_ne_zero.mpr (hne0 haq)))) ▸ hq

private lemma notMem_of_ord_loc_eq_zero {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {p : Ideal R} [p.IsPrime] (hp : p.height = 1) {a : R} (ha : a ≠ 0)
    (h0 : (Ring.ord (Localization.AtPrime p) (algebraMap R (Localization.AtPrime p) a)).toNat = 0) :
    a ∉ p := fun hap ↦ by
  have : Ring.KrullDimLE 1 (Localization.AtPrime p) := krullDimLE_one_localizationAtPrime p hp
  have haL : algebraMap R (Localization.AtPrime p) a ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime p)
      p.primeCompl_le_nonZeroDivisors)).mpr ha
  have hua : IsUnit (algebraMap R (Localization.AtPrime p) a) :=
    (TauCeti.Ring.ord_eq_zero_iff _).mp ((ENat.toNat_eq_zero.mp h0).resolve_right
      (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero haL)))
  exact (IsLocalRing.notMem_maximalIdeal.mpr hua)
    ((IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)) ▸
      Ideal.mem_map_of_mem _ hap)

variable {R K : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Additive `ℤ`-valued order of vanishing at a height-one prime `p` of a Noetherian integral
domain `R`, evaluated on elements of a fraction field `K` via `Localization.AtPrime p`. -/
noncomputable def ordFracAddAtPrime (p : Ideal R) [p.IsPrime] (hp : p.height = 1) (x : K) : ℤ :=
  let _ : Algebra (Localization.AtPrime p) K :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p) K p.primeCompl
      (nonZeroDivisors R) p.primeCompl_le_nonZeroDivisors
  have : IsScalarTower R (Localization.AtPrime p) K :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime p) K
      p.primeCompl (nonZeroDivisors R) p.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime p) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl
      (Localization.AtPrime p) K
  have : Ring.KrullDimLE 1 (Localization.AtPrime p) := krullDimLE_one_localizationAtPrime p hp
  Ring.ordFracAdd (Localization.AtPrime p) x

private lemma ordFracAddAtPrime_with (p : Ideal R) [p.IsPrime] (hp : p.height = 1)
    {P : (K → ℤ) → Prop}
    (h : ∀ [Algebra (Localization.AtPrime p) K] [IsScalarTower R (Localization.AtPrime p) K]
      [IsFractionRing (Localization.AtPrime p) K] [Ring.KrullDimLE 1 (Localization.AtPrime p)],
      P (Ring.ordFracAdd (Localization.AtPrime p))) :
    P (ordFracAddAtPrime (R := R) p hp) := by
  let _ : Algebra (Localization.AtPrime p) K :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p) K p.primeCompl
      (nonZeroDivisors R) p.primeCompl_le_nonZeroDivisors
  have : IsScalarTower R (Localization.AtPrime p) K :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime p) K
      p.primeCompl (nonZeroDivisors R) p.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime p) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl
      (Localization.AtPrime p) K
  have : Ring.KrullDimLE 1 (Localization.AtPrime p) := krullDimLE_one_localizationAtPrime p hp
  exact h

/-- Definitional characterization of `ordFracAddAtPrime` via `Ring.ordFracAdd`. -/
theorem ordFracAddAtPrime_def (p : Ideal R) [p.IsPrime] (hp : p.height = 1) (x : K) :
    ordFracAddAtPrime (R := R) p hp x =
      (let _ : Algebra (Localization.AtPrime p) K :=
        IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p) K p.primeCompl
          (nonZeroDivisors R) p.primeCompl_le_nonZeroDivisors
      have : IsScalarTower R (Localization.AtPrime p) K :=
        IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime p) K
          p.primeCompl (nonZeroDivisors R) p.primeCompl_le_nonZeroDivisors
      have : IsFractionRing (Localization.AtPrime p) K :=
        IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl
          (Localization.AtPrime p) K
      have : Ring.KrullDimLE 1 (Localization.AtPrime p) := krullDimLE_one_localizationAtPrime p hp
      Ring.ordFracAdd (Localization.AtPrime p) x) := by rfl

@[simp, grind =]
theorem ordFracAddAtPrime_zero (p : Ideal R) [p.IsPrime] (hp : p.height = 1) :
    ordFracAddAtPrime (R := R) p hp (0 : K) = 0 :=
  ordFracAddAtPrime_with (R := R) (K := K) p hp (P := fun f ↦ f 0 = 0) (Ring.ordFracAdd_zero _)

@[simp, grind =]
theorem ordFracAddAtPrime_one (p : Ideal R) [p.IsPrime] (hp : p.height = 1) :
    ordFracAddAtPrime (R := R) p hp (1 : K) = 0 :=
  ordFracAddAtPrime_with (R := R) (K := K) p hp (P := fun f ↦ f 1 = 0) (Ring.ordFracAdd_one _)

/-- Additivity of `ordFracAddAtPrime` on products of nonzero elements of `K`. -/
theorem ordFracAddAtPrime_mul (p : Ideal R) [p.IsPrime] (hp : p.height = 1)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordFracAddAtPrime (R := R) p hp (x * y) =
      ordFracAddAtPrime (R := R) p hp x + ordFracAddAtPrime (R := R) p hp y :=
  ordFracAddAtPrime_with (R := R) (K := K) p hp (P := fun f ↦ f (x * y) = f x + f y)
    (Ring.ordFracAdd_mul _ hx hy)

@[simp, grind =]
theorem ordFracAddAtPrime_inv (p : Ideal R) [p.IsPrime] (hp : p.height = 1) (x : K) :
    ordFracAddAtPrime (R := R) p hp x⁻¹ = -ordFracAddAtPrime (R := R) p hp x :=
  ordFracAddAtPrime_with (R := R) (K := K) p hp (P := fun f ↦ f x⁻¹ = -f x)
    (Ring.ordFracAdd_inv _ x)

/-- Subtraction law of `ordFracAddAtPrime` on quotients of nonzero elements of `K`. -/
theorem ordFracAddAtPrime_div (p : Ideal R) [p.IsPrime] (hp : p.height = 1)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordFracAddAtPrime (R := R) p hp (x / y) =
      ordFracAddAtPrime (R := R) p hp x - ordFracAddAtPrime (R := R) p hp y :=
  ordFracAddAtPrime_with (R := R) (K := K) p hp (P := fun f ↦ f (x / y) = f x - f y)
    (Ring.ordFracAdd_div _ hx hy)

/-- On a nonzero element `a ∈ R`, `ordFracAddAtPrime p hp (algebraMap R K a)` equals
`(Ring.ord (Localization.AtPrime p) (algebraMap R _ a)).toNat`. -/
theorem ordFracAddAtPrime_algebraMap (p : Ideal R) [p.IsPrime] (hp : p.height = 1)
    {a : R} (ha : a ≠ 0) :
    ordFracAddAtPrime (R := R) p hp (algebraMap R K a) =
      (Ring.ord (Localization.AtPrime p) (algebraMap R (Localization.AtPrime p) a)).toNat :=
  ordFracAddAtPrime_with (R := R) (K := K) p hp
    (P := fun f ↦ f (algebraMap R K a) =
      (Ring.ord (Localization.AtPrime p) (algebraMap R (Localization.AtPrime p) a)).toNat) <| by
    intro _ _ _ _
    have hap : algebraMap R (Localization.AtPrime p) a ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime p)
        p.primeCompl_le_nonZeroDivisors)).mpr ha
    rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime p) K a]
    exact Ring.ordFracAdd_algebraMap (Localization.AtPrime p) hap

end OrdFracAtPrime

section NormalCoprimeFactorization

/-- In any discrete valuation ring `D` with fraction field `K`, a nonzero element `x ∈ K` with
`Ring.ordFracAdd D x = 0` is the image of a unit of `D`. -/
theorem exists_unit_algebraMap_eq_of_ordFracAdd_eq_zero {D K : Type*} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] [Field K] [Algebra D K] [IsFractionRing D K]
    {x : K} (hx : x ≠ 0) (hord : Ring.ordFracAdd D x = 0) :
    ∃ u : Dˣ, algebraMap D K (u : D) = x := by
  have hinj := IsFractionRing.injective D K
  obtain ⟨a, b, hb, hdiv⟩ := IsFractionRing.div_surjective (A := D) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := fun h0 ↦ hx (by rw [← hdiv, h0, map_zero, zero_div])
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hϖ
  obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb0 hϖ
  have ha_eq : a = ϖ ^ m * (u⁻¹ : Dˣ) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  have hb_eq : b = ϖ ^ n * (v⁻¹ : Dˣ) := by rw [← hv, mul_assoc, Units.mul_inv, mul_one]
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  have hϖ_ord : 0 < (Ring.ord D ϖ).toNat := Nat.pos_of_ne_zero fun h0 ↦
    hϖ.not_isUnit ((TauCeti.Ring.ord_eq_zero_iff ϖ).mp ((ENat.toNat_eq_zero.mp h0).resolve_right
      (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hϖ0))))
  have hpow_ord (k : ℕ) (w : Dˣ) :
      Ring.ordFracAdd D (algebraMap D K (ϖ ^ k * (w : D))) = (k : ℤ) * (Ring.ord D ϖ).toNat := by
    rw [map_mul, Ring.ordFracAdd_mul D ((map_ne_zero_iff _ hinj).mpr (pow_ne_zero k hϖ0))
      ((map_ne_zero_iff _ hinj).mpr w.ne_zero), Ring.ordFracAdd_algebraMap D w.ne_zero,
      Ring.ord_of_isUnit w.isUnit, ENat.toNat_zero, Nat.cast_zero, add_zero]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, map_mul, Ring.ordFracAdd_mul D
        ((map_ne_zero_iff _ hinj).mpr (pow_ne_zero k hϖ0)) ((map_ne_zero_iff _ hinj).mpr hϖ0),
        ih, Ring.ordFracAdd_algebraMap D hϖ0]; push_cast; ring
  have hsub : ((m : ℤ) - (n : ℤ)) * ((Ring.ord D ϖ).toNat : ℤ) = 0 := by
    rw [← hdiv, Ring.ordFracAdd_div D ((map_ne_zero_iff _ hinj).mpr ha0)
      ((map_ne_zero_iff _ hinj).mpr hb0), ha_eq, hb_eq, hpow_ord m u⁻¹, hpow_ord n v⁻¹] at hord
    linarith
  have hmn : m = n := by
    have h0 : (m : ℤ) - (n : ℤ) = 0 :=
      (mul_eq_zero.mp hsub).resolve_right (by exact_mod_cast hϖ_ord.ne')
    omega
  refine ⟨u⁻¹ * v, ?_⟩
  rw [← hdiv, ha_eq, hb_eq, hmn, map_mul, map_mul,
    mul_div_mul_left _ _ ((map_ne_zero_iff _ hinj).mpr (pow_ne_zero n hϖ0)), Units.val_mul,
    map_mul, eq_div_iff ((map_ne_zero_iff _ hinj).mpr v⁻¹.ne_zero), mul_assoc, ← map_mul,
    Units.mul_inv, map_one, mul_one]

/-- **Normal domain coprime factorization.** Let `R` be a Noetherian integrally closed integral
domain with fraction field `K`, `f : R` nonzero, and `r : Kˣ` a rational function having zero order
at every height-one prime containing `f`. Then `r = a / b` for nonzero `a, b : R` neither of which
lies in any height-one prime containing `f`. -/
theorem exists_div_coprime_of_ordFracAdd_eq_zero {R K : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    {f : R} (hf : f ≠ 0) (r : Kˣ)
    (hr : ∀ (p : Ideal R) [p.IsPrime] (hp : p.height = 1), f ∈ p →
      ordFracAddAtPrime (R := R) p hp (r : K) = 0) :
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ (r : K) = algebraMap R K a / algebraMap R K b ∧
      ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → f ∈ p → a ∉ p ∧ b ∉ p := by
  classical
  have hinj := IsFractionRing.injective R K
  by_cases hfu : IsUnit f
  · obtain ⟨a, b, hb, hdiv⟩ := IsFractionRing.div_surjective (A := R) (r : K)
    exact ⟨a, b, fun h0 ↦ r.ne_zero (by rw [← hdiv, h0, map_zero, zero_div]),
      nonZeroDivisors.ne_zero hb, hdiv.symm,
      fun p hp _ hfp ↦ (hp.ne_top (Ideal.eq_top_of_isUnit_mem p hfp hfu)).elim⟩
  let S : Set (Ideal R) := (Ideal.span {f}).minimalPrimes
  have hS_fin : S.Finite := (Ideal.span {f}).finite_minimalPrimes_of_isNoetherianRing
  have hS_ne : S.Nonempty := by
    obtain ⟨m, _, hle⟩ := Ideal.exists_le_maximal (Ideal.span {f})
      fun h ↦ hfu (Ideal.span_singleton_eq_top.mp h)
    obtain ⟨p, hp, _⟩ := Ideal.exists_minimalPrimes_le hle; exact ⟨p, hp⟩
  let T : Submonoid R :=
    { carrier := {s : R | ∀ p ∈ S, s ∉ p}
      one_mem' := fun p hp h1 ↦ hp.1.1.ne_top (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one)
      mul_mem' := fun hx hy p hp hxy ↦ (hp.1.1.mem_or_mem hxy).elim (hx p hp) (hy p hp) }
  have hT_le : T ≤ nonZeroDivisors R := fun s hs ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
    obtain ⟨p, hp⟩ := hS_ne; exact hs p hp (h0 ▸ p.zero_mem)
  let A := Localization T
  let _ : Algebra A K := IsLocalization.localizationAlgebraOfSubmonoidLe A K T _ hT_le
  have : IsScalarTower R A K :=
    IsLocalization.localization_isScalarTower_of_submonoid_le A K T _ hT_le
  have : IsFractionRing A K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization T A K
  let J : Ideal A :=
    { carrier := {x : A | algebraMap A K x * (r : K) ∈ Set.range (algebraMap A K)}
      add_mem' := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, by rw [map_add, hu, hv, map_add, add_mul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c _ ⟨u, hu⟩ ↦ ⟨c * u, by simp only [smul_eq_mul, map_mul, mul_assoc, hu]⟩ }
  have hJ_top : J = ⊤ := by
    by_contra hne
    obtain ⟨q, hq_max, hJq⟩ := Ideal.exists_le_maximal J hne
    have : q.IsPrime := hq_max.isPrime
    let p : Ideal R := q.comap (algebraMap R A)
    have hdisj : Disjoint (T : Set R) (p : Set R) := Set.disjoint_left.mpr fun s hsT hsp ↦
      hq_max.ne_top (Ideal.eq_top_of_isUnit_mem q hsp (IsLocalization.map_units A ⟨s, hsT⟩))
    obtain ⟨P, hPS_fin, hpP⟩ :=
      (Ideal.subset_union_prime (s := hS_fin.toFinset) (f := id) ⊥ ⊥ fun P hP _ _ ↦
        (hS_fin.mem_toFinset.mp hP).1.1).mp fun s hs ↦ by
          have hsT : ¬ ∀ P ∈ S, s ∉ P := fun hT ↦ Set.disjoint_left.mp hdisj hT hs
          push Not at hsT; obtain ⟨P, hPS, hsP⟩ := hsT
          exact Set.mem_biUnion (hS_fin.mem_toFinset.mpr hPS) hsP
    have hPS : P ∈ S := hS_fin.mem_toFinset.mp hPS_fin
    have hP_info := (mem_minimalPrimes_span_iff_height_eq_one hf P).mp hPS
    have : P.IsPrime := hP_info.1
    have hdisjP : Disjoint (T : Set R) (P : Set R) :=
      Set.disjoint_left.mpr fun s hsT hsP ↦ hsT P hPS hsP
    have hq_eq : q = P.map (algebraMap R A) :=
      hq_max.eq_of_le (IsLocalization.isPrime_of_isPrime_disjoint T A P ‹P.IsPrime› hdisjP).ne_top
        (by rw [← IsLocalization.map_under T A q]; exact Ideal.map_mono hpP)
    have hp_eq : p = P := by
      change q.comap (algebraMap R A) = P
      rw [hq_eq]; exact IsLocalization.under_map_of_isPrime_disjoint T A ‹P.IsPrime› hdisjP
    have : IsDiscreteValuationRing (Localization.AtPrime P) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hP_info.2.1 _
    obtain ⟨c, s, hmulK⟩ := ordFracAddAtPrime_with (R := R) (K := K) P hP_info.2.1
      (P := fun fn ↦ fn (r : K) = 0 →
        ∃ (c : R) (s : P.primeCompl), algebraMap R K (s : R) * (r : K) = algebraMap R K c)
      (fun hordP ↦ by
        obtain ⟨u, hu⟩ := exists_unit_algebraMap_eq_of_ordFracAdd_eq_zero r.ne_zero hordP
        obtain ⟨⟨c, s⟩, hcs⟩ :=
          IsLocalization.mk'_surjective P.primeCompl (u : Localization.AtPrime P)
        refine ⟨c, s, ?_⟩
        have h1 : algebraMap R (Localization.AtPrime P) (s : R) * (u : _) =
            algebraMap R (Localization.AtPrime P) c := by
          rw [← hcs, mul_comm]; exact IsLocalization.mk'_spec (Localization.AtPrime P) c s
        have h2 := congrArg (algebraMap (Localization.AtPrime P) K) h1
        rwa [map_mul, hu, ← IsScalarTower.algebraMap_apply R _ K,
          ← IsScalarTower.algebraMap_apply R _ K] at h2)
      (hr P hP_info.2.1 hP_info.2.2)
    have hsJ : algebraMap R A (s : R) ∈ J := ⟨algebraMap R A c, by
      show algebraMap A K (algebraMap R A c) = algebraMap A K (algebraMap R A (s : R)) * (r : K)
      rw [← IsScalarTower.algebraMap_apply R A K, ← IsScalarTower.algebraMap_apply R A K, hmulK]⟩
    exact s.2 (hp_eq ▸ (hJq hsJ : (s : R) ∈ p))
  obtain ⟨z, hz⟩ : (1 : A) ∈ J := hJ_top ▸ Submodule.mem_top
  rw [map_one, one_mul] at hz
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective T z
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero (hT_le b.2)
  have hdiv : (r : K) = algebraMap R K a / algebraMap R K (b : R) := by
    have h2 := congrArg (algebraMap A K) (show z * algebraMap R A (b : R) = algebraMap R A a by
      rw [← hab]; exact IsLocalization.mk'_spec A a b)
    rw [map_mul, hz, ← IsScalarTower.algebraMap_apply R A K,
      ← IsScalarTower.algebraMap_apply R A K] at h2
    exact (eq_div_iff ((map_ne_zero_iff _ hinj).mpr hb0)).mpr h2
  have ha0 : a ≠ 0 := fun h0 ↦ r.ne_zero (by rw [hdiv, h0, map_zero, zero_div])
  refine ⟨a, b.1, ha0, hb0, hdiv, fun p hp hht hfp ↦ ?_⟩
  have hbp : (b : R) ∉ p :=
    b.2 p ((mem_minimalPrimes_span_iff_height_eq_one hf p).mpr ⟨hp, hht, hfp⟩)
  refine ⟨notMem_of_ord_loc_eq_zero hht ha0 (Int.natCast_eq_zero.mp ?_), hbp⟩
  have hord_eq := hr p hht hfp
  rwa [hdiv, ordFracAddAtPrime_div p hht ((map_ne_zero_iff _ hinj).mpr ha0)
    ((map_ne_zero_iff _ hinj).mpr hb0), ordFracAddAtPrime_algebraMap p hht ha0,
    ordFracAddAtPrime_algebraMap p hht hb0, Ring.ord_of_isUnit (IsLocalization.map_units
      (Localization.AtPrime p) ⟨b.1, Ideal.mem_primeCompl_iff.mpr hbp⟩),
    ENat.toNat_zero, Nat.cast_zero, sub_zero] at hord_eq

end NormalCoprimeFactorization

section TwoDimReciprocity

/-- Over a two-dimensional integral domain `R`, the quotient `R ⧸ q` by a height-one prime `q`
has Krull dimension at most `1`. -/
theorem krullDimLE_one_quotient_of_height_eq_one {R : Type*} [CommRing R] [IsDomain R]
    (hd : ringKrullDim R = 2) {q : Ideal R} [q.IsPrime] (hq : q.height = 1) :
    Ring.KrullDimLE 1 (R ⧸ q) := by
  rw [Ring.krullDimLE_iff, ringKrullDim, Order.krullDim]
  have hq_ne : q ≠ ⊥ := fun h0 ↦ one_ne_zero <| hq.symm.trans <| Ideal.height_eq_zero_iff.mpr <|
    by rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff]; exact h0
  have hlt : (⊥ : PrimeSpectrum R) < ⟨q, inferInstance⟩ :=
    lt_of_le_of_ne bot_le fun heq ↦ hq_ne (congrArg PrimeSpectrum.asIdeal heq).symm
  have hstrict : StrictMono (PrimeSpectrum.comap (Ideal.Quotient.mk q)) := fun P Q hPQ ↦
    lt_of_le_of_ne (Ideal.comap_mono hPQ.le) fun heq ↦ hPQ.ne <| PrimeSpectrum.ext <| by
      have h1 : Ideal.map (Ideal.Quotient.mk q) (Ideal.comap (Ideal.Quotient.mk q) P.asIdeal) =
          Ideal.map (Ideal.Quotient.mk q) (Ideal.comap (Ideal.Quotient.mk q) Q.asIdeal) :=
        congrArg (Ideal.map (Ideal.Quotient.mk q)) (congrArg PrimeSpectrum.asIdeal heq)
      rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P.asIdeal,
        Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q.asIdeal] at h1
  refine iSup_le fun c ↦ ?_
  let c' : LTSeries (PrimeSpectrum R) :=
    (c.map (PrimeSpectrum.comap (Ideal.Quotient.mk q)) hstrict).cons ⊥ (lt_of_lt_of_le hlt
      fun x hx ↦ by
        change Ideal.Quotient.mk q x ∈ (c 0).asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact (c 0).asIdeal.zero_mem)
  have hle : (c'.length : WithBot ℕ∞) ≤ ringKrullDim R :=
    le_iSup (fun s : LTSeries (PrimeSpectrum R) ↦ (s.length : WithBot ℕ∞)) c'
  rw [hd] at hle
  have hlen : c'.length ≤ 2 := by exact_mod_cast hle
  exact_mod_cast (show c.length ≤ 1 by simp [c'] at hlen; omega)

/-- The canonical specialization homomorphism `Localization.AtPrime q →+* FractionRing (R ⧸ q)`
extending `R → R ⧸ q → FractionRing (R ⧸ q)`. -/
noncomputable def localizationToFractionQuotient {R : Type*} [CommRing R]
    (q : Ideal R) [q.IsPrime] : Localization.AtPrime q →+* FractionRing (R ⧸ q) :=
  IsLocalization.lift (M := q.primeCompl)
    (g := (algebraMap (R ⧸ q) (FractionRing (R ⧸ q))).comp (Ideal.Quotient.mk q)) fun y ↦
      isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective (R ⧸ q) _)).mpr
        fun h0 ↦ y.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0))

@[simp, grind =]
theorem localizationToFractionQuotient_algebraMap {R : Type*} [CommRing R]
    (q : Ideal R) [q.IsPrime] (a : R) :
    localizationToFractionQuotient q (algebraMap R (Localization.AtPrime q) a) =
      algebraMap (R ⧸ q) (FractionRing (R ⧸ q)) (Ideal.Quotient.mk q a) :=
  IsLocalization.lift_eq _ a

/-- The residue `residueAtPrime q hq r hord ∈ FractionRing (R ⧸ q)` of a rational function `r : Kˣ`
having order zero at a height-one prime `q` of a Noetherian integrally closed domain `R`. -/
noncomputable def residueAtPrime {R K : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    (q : Ideal R) [q.IsPrime] (hq : q.height = 1) (r : Kˣ)
    (hord : ordFracAddAtPrime (R := R) q hq (r : K) = 0) : FractionRing (R ⧸ q) :=
  let _ : Algebra (Localization.AtPrime q) K := IsLocalization.localizationAlgebraOfSubmonoidLe _ K
    q.primeCompl (nonZeroDivisors R) q.primeCompl_le_nonZeroDivisors
  have : IsScalarTower R (Localization.AtPrime q) K :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ K q.primeCompl _
      q.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime q) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl _ K
  have : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hq _
  localizationToFractionQuotient q
    ((exists_unit_algebraMap_eq_of_ordFracAdd_eq_zero r.ne_zero hord).choose : _)

/-- Evaluating `residueAtPrime q hq r hord` on a coprime presentation `r = a / b` with `b ∉ q`. -/
theorem residueAtPrime_eq_div {R K : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    (q : Ideal R) [q.IsPrime] (hq : q.height = 1) (r : Kˣ)
    (hord : ordFracAddAtPrime (R := R) q hq (r : K) = 0)
    {a b : R} (hbq : b ∉ q) (hdiv : (r : K) = algebraMap R K a / algebraMap R K b) :
    residueAtPrime q hq r hord =
      algebraMap (R ⧸ q) (FractionRing (R ⧸ q)) (Ideal.Quotient.mk q a) /
        algebraMap (R ⧸ q) (FractionRing (R ⧸ q)) (Ideal.Quotient.mk q b) := by
  dsimp only [residueAtPrime]
  let _ : Algebra (Localization.AtPrime q) K := IsLocalization.localizationAlgebraOfSubmonoidLe _ K
    q.primeCompl (nonZeroDivisors R) q.primeCompl_le_nonZeroDivisors
  have : IsScalarTower R (Localization.AtPrime q) K :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ K q.primeCompl _
      q.primeCompl_le_nonZeroDivisors
  have : IsFractionRing (Localization.AtPrime q) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl _ K
  have : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hq _
  set u := (exists_unit_algebraMap_eq_of_ordFracAdd_eq_zero r.ne_zero hord).choose
  have hu : algebraMap (Localization.AtPrime q) K (u : _) = (r : K) :=
    (exists_unit_algebraMap_eq_of_ordFracAdd_eq_zero r.ne_zero hord).choose_spec
  have hb0 : b ≠ 0 := fun h0 ↦ hbq (h0 ▸ q.zero_mem)
  have hmul : (u : Localization.AtPrime q) * algebraMap R (Localization.AtPrime q) b =
      algebraMap R (Localization.AtPrime q) a :=
    IsFractionRing.injective (Localization.AtPrime q) K <| by
      rw [map_mul, hu, ← IsScalarTower.algebraMap_apply R _ K,
        ← IsScalarTower.algebraMap_apply R _ K, hdiv,
        div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0)]
  have hbqK : algebraMap (R ⧸ q) (FractionRing (R ⧸ q)) (Ideal.Quotient.mk q b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (R ⧸ q) _)).mpr
      fun h0 ↦ hbq (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hmap := congrArg (localizationToFractionQuotient q) hmul
  rw [map_mul, localizationToFractionQuotient_algebraMap,
    localizationToFractionQuotient_algebraMap] at hmap
  exact (eq_div_iff hbqK).mpr hmap

/-- **Coprime-presentation divisor-order reciprocity.** On a two-dimensional Noetherian local domain
`(R, 𝔪)` with fraction field `K`, if `f, a, b : R` are nonzero and neither `a` nor `b` shares a
height-one prime with `f`, then for `r = a / b`:
`∑_{ht p = 1} ord_{R_p}(r) * ord_{R/p}(f)` equals
`∑_{ht q = 1} ord_{R_q}(f) * (ord_{R/q}(a) - ord_{R/q}(b))`. -/
theorem sum_ordFracAddAtPrime_mul_ord_quotient_eq_div {R K : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hd : ringKrullDim R = 2) {f a b : R} (hf : f ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → f ∈ p → a ∉ p ∧ b ∉ p) :
    ∑ᶠ p : {p : Ideal R | p.IsPrime ∧ p.height = 1},
      (have : p.1.IsPrime := p.2.1
      ordFracAddAtPrime (R := R) p.1 p.2.2 (algebraMap R K a / algebraMap R K b) *
        ((Ring.ord (R ⧸ p.1) (Ideal.Quotient.mk p.1 f)).toNat : ℤ)) =
    ∑ᶠ q : {q : Ideal R | q.IsPrime ∧ q.height = 1},
      (have : q.1.IsPrime := q.2.1
      ((Ring.ord (Localization.AtPrime q.1)
          (algebraMap R (Localization.AtPrime q.1) f)).toNat : ℤ) *
        (((Ring.ord (R ⧸ q.1) (Ideal.Quotient.mk q.1 a)).toNat : ℤ) -
         ((Ring.ord (R ⧸ q.1) (Ideal.Quotient.mk q.1 b)).toNat : ℤ))) := by
  classical
  have hcomm_a := sum_ord_mul_ord_quotient_comm hd ha hf fun p _ hht ⟨hap, hfp⟩ ↦
    (hcop p hht hfp).1 hap
  have hcomm_b := sum_ord_mul_ord_quotient_comm hd hb hf fun p _ hht ⟨hbp, hfp⟩ ↦
    (hcop p hht hfp).2 hbp
  let Ht1 := {p : Ideal R | p.IsPrime ∧ p.height = 1}
  have hfin_supp {c : R} (hc : c ≠ 0) (g : Ht1 → ℤ) :
      (Function.support fun p : Ht1 ↦ have : p.1.IsPrime := p.2.1
        ((Ring.ord (Localization.AtPrime p.1)
            (algebraMap R (Localization.AtPrime p.1) c)).toNat : ℤ) * g p).Finite :=
    ((Ideal.span {c}).finite_minimalPrimes_of_isNoetherianRing.preimage
      (Subtype.val_injective (p := fun p : Ideal R ↦ p.IsPrime ∧ p.height = 1)).injOn).subset
      fun p hp ↦ by
        simp only [Function.mem_support, ne_eq] at hp; have : p.1.IsPrime := p.2.1
        refine (mem_minimalPrimes_span_iff_height_eq_one hc p.1).mpr ⟨p.2.1, p.2.2, ?_⟩
        by_contra hcp
        exact hp (by simp [Ring.ord_of_isUnit (IsLocalization.map_units (Localization.AtPrime p.1)
          ⟨c, Ideal.mem_primeCompl_iff.mpr hcp⟩)])
  have hsub := congrArg₂ (· - ·) hcomm_a hcomm_b
  rw [← finsum_sub_distrib (hfin_supp ha _) (hfin_supp hb _),
    ← finsum_sub_distrib (hfin_supp hf _) (hfin_supp hf _)] at hsub
  have haK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha
  have hbK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb
  convert hsub using 1
  · refine finsum_congr fun p ↦ ?_
    have : p.1.IsPrime := p.2.1; dsimp only
    rw [ordFracAddAtPrime_div p.1 p.2.2 haK hbK, ordFracAddAtPrime_algebraMap p.1 p.2.2 ha,
      ordFracAddAtPrime_algebraMap p.1 p.2.2 hb, sub_mul]
  · refine finsum_congr fun q ↦ ?_
    have : q.1.IsPrime := q.2.1; dsimp only; rw [mul_sub]

/-- **Two-dimensional normal local domain divisor-order reciprocity (Fulton Lemma A.2.6 /
Stacks 02R9).** On a two-dimensional integrally closed Noetherian local domain `(R, 𝔪)` with
fraction field `K`, for nonzero `f : R` and `r : Kˣ` having zero order at every height-one prime
containing `f`:
`∑_{ht p = 1} ord_{R_p}(r) * ord_{R/p}(f)` equals
`∑_{ht q = 1, f ∈ q} ord_{R_q}(f) * ordFracAdd_{R/q}(residue_q r)`. -/
theorem sum_ordFracAdd_mul_ord_quotient_eq {R K : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (hd : ringKrullDim R = 2) {f : R} (hf : f ≠ 0) (r : Kˣ)
    (hr : ∀ (p : Ideal R) [p.IsPrime] (hp : p.height = 1), f ∈ p →
      ordFracAddAtPrime (R := R) p hp (r : K) = 0) :
    ∑ᶠ p : {p : Ideal R | p.IsPrime ∧ p.height = 1},
      (have : p.1.IsPrime := p.2.1
      ordFracAddAtPrime (R := R) p.1 p.2.2 (r : K) *
        ((Ring.ord (R ⧸ p.1) (Ideal.Quotient.mk p.1 f)).toNat : ℤ)) =
    ∑ᶠ q : {q : Ideal R | q.IsPrime ∧ q.height = 1 ∧ f ∈ q},
      (have : q.1.IsPrime := q.2.1
      have : Ring.KrullDimLE 1 (R ⧸ q.1) := krullDimLE_one_quotient_of_height_eq_one hd q.2.2.1
      ((Ring.ord (Localization.AtPrime q.1)
          (algebraMap R (Localization.AtPrime q.1) f)).toNat : ℤ) *
        Ring.ordFracAdd (R ⧸ q.1)
          (residueAtPrime q.1 q.2.2.1 r (hr q.1 q.2.2.1 q.2.2.2))) := by
  classical
  obtain ⟨a, b, ha, hb, hdiv, hcop⟩ := exists_div_coprime_of_ordFracAdd_eq_zero hf r hr
  have hmain := sum_ordFracAddAtPrime_mul_ord_quotient_eq_div (K := K) hd hf ha hb hcop
  rw [← hdiv] at hmain; rw [hmain]
  let Ht1 := {q : Ideal R | q.IsPrime ∧ q.height = 1}
  let Ht1f := {q : Ideal R | q.IsPrime ∧ q.height = 1 ∧ f ∈ q}
  set F : Ht1 → ℤ := fun q ↦ have : q.1.IsPrime := q.2.1
    ((Ring.ord (Localization.AtPrime q.1)
        (algebraMap R (Localization.AtPrime q.1) f)).toNat : ℤ) *
      (((Ring.ord (R ⧸ q.1) (Ideal.Quotient.mk q.1 a)).toNat : ℤ) -
       ((Ring.ord (R ⧸ q.1) (Ideal.Quotient.mk q.1 b)).toNat : ℤ))
  have hsupp : Function.support F ⊆ {q : Ht1 | f ∈ q.1} := fun q hq ↦ by
    simp only [Function.mem_support, ne_eq, F] at hq; have : q.1.IsPrime := q.2.1
    by_contra hfq
    exact hq (by simp [Ring.ord_of_isUnit (IsLocalization.map_units (Localization.AtPrime q.1)
      ⟨f, Ideal.mem_primeCompl_iff.mpr hfq⟩)])
  have hfin : ({q : Ht1 | f ∈ q.1}).Finite :=
    ((Ideal.span {f}).finite_minimalPrimes_of_isNoetherianRing.preimage
      (Subtype.val_injective (p := fun q : Ideal R ↦ q.IsPrime ∧ q.height = 1)).injOn).subset
      fun q hfq ↦ (mem_minimalPrimes_span_iff_height_eq_one hf q.1).mpr ⟨q.2.1, q.2.2, hfq⟩
  have hfin2 : Finite Ht1f := Set.finite_univ_iff.mp <|
    (hfin.preimage (show Function.Injective (fun q : Ht1f ↦ (⟨q.1, q.2.1, q.2.2.1⟩ : Ht1)) from
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : Ht1 ↦ x.1) h)).injOn).subset fun q _ ↦ q.2.2.2
  let _ : Fintype Ht1f := Fintype.ofFinite Ht1f
  rw [finsum_eq_sum_of_support_subset F (hsupp.trans fun _ h ↦ hfin.mem_toFinset.mpr h),
    finsum_eq_sum_of_fintype]
  refine Finset.sum_bij (fun q hq ↦ (⟨q.1, q.2.1, q.2.2, hfin.mem_toFinset.mp hq⟩ : Ht1f))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : Ht1f ↦ x.1) h))
    (fun q _ ↦ ⟨⟨q.1, q.2.1, q.2.2.1⟩, hfin.mem_toFinset.mpr q.2.2.2, rfl⟩) fun q hq ↦ ?_
  have : q.1.IsPrime := q.2.1; have hfq : f ∈ q.1 := hfin.mem_toFinset.mp hq
  have : Ring.KrullDimLE 1 (R ⧸ q.1) := krullDimLE_one_quotient_of_height_eq_one hd q.2.2
  have haq : Ideal.Quotient.mk q.1 a ≠ 0 :=
    fun h0 ↦ (hcop q.1 q.2.2 hfq).1 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hbq : Ideal.Quotient.mk q.1 b ≠ 0 :=
    fun h0 ↦ (hcop q.1 q.2.2 hfq).2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  dsimp only [F]
  rw [residueAtPrime_eq_div q.1 q.2.2 r (hr q.1 q.2.2 hfq) (hcop q.1 q.2.2 hfq).2 hdiv,
    Ring.ordFracAdd_div (R ⧸ q.1)
      ((map_ne_zero_iff _ (IsFractionRing.injective (R ⧸ q.1) _)).mpr haq)
      ((map_ne_zero_iff _ (IsFractionRing.injective (R ⧸ q.1) _)).mpr hbq),
    Ring.ordFracAdd_algebraMap (R ⧸ q.1) haq, Ring.ordFracAdd_algebraMap (R ⧸ q.1) hbq]

end TwoDimReciprocity

end IsLocalRing

/-! ### 3. Normal Scheme Cartier–Principal Cycle Vanishing -/

namespace AlgebraicGeometry.Chow

section NormalCartierVanishing

private noncomputable abbrev closureSub (X : Scheme.{u}) (x : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩

private lemma height_eq_of_coheight_eq (k : Type u) [Field k] {W : Scheme.{u}}
    [IrreducibleSpace W] [W.Over (Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))]
    {d c m : ℕ} (hdim : topologicalKrullDim W = d) {w : W} (hw : coheight w = c)
    (hcm : c + m = d) : height w = m := by
  have h := coheight_add_height_eq_topologicalKrullDim k w
  rw [hdim, hw] at h
  have h' : (c : ℕ∞) + height w = (d : ℕ∞) := WithBot.coe_inj.mp h
  cases hht : height w with
  | top => simp [hht] at h'
  | coe r =>
    rw [hht] at h'; have hr : c + r = d := by exact_mod_cast h'
    exact congrArg Nat.cast (by omega)

private lemma comap_stalkSpecializes_fromSpecStalk {W : Scheme.{u}} (w : W)
    (q : PrimeSpectrum (W.presheaf.stalk w)) :
    ∃ h : W.fromSpecStalk w q ⤳ w,
      (IsLocalRing.maximalIdeal (W.presheaf.stalk (W.fromSpecStalk w q))).comap
        (W.presheaf.stalkSpecializes h).hom = q.asIdeal := by
  have hspec : W.fromSpecStalk w q ⤳ w :=
    ((IsLocalRing.specializes_closedPoint q).map (W.fromSpecStalk w).continuous).trans
      (specializes_of_eq Scheme.fromSpecStalk_closedPoint)
  refine ⟨hspec, ?_⟩
  obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top w)
  have hqU : W.fromSpecStalk w q ∈ U := hspec.mem_open U.isOpen hwU
  let _ := W.presheaf.algebra_section_stalk ⟨w, hwU⟩
  let _ := W.presheaf.algebra_section_stalk ⟨W.fromSpecStalk w q, hqU⟩
  have := hU.isLocalization_stalk ⟨w, hwU⟩
  have := hU.isLocalization_stalk ⟨W.fromSpecStalk w q, hqU⟩
  rw [← IsLocalization.map_under (hU.primeIdealOf ⟨w, hwU⟩).asIdeal.primeCompl (W.presheaf.stalk w)
      ((IsLocalRing.maximalIdeal _).comap (W.presheaf.stalkSpecializes hspec).hom),
    ← IsLocalization.map_under (hU.primeIdealOf ⟨w, hwU⟩).asIdeal.primeCompl (W.presheaf.stalk w)
      q.asIdeal]
  congr 1
  change Ideal.comap (W.presheaf.germ U w hwU).hom _ =
    Ideal.comap (W.presheaf.germ U w hwU).hom q.asIdeal
  rw [TauCeti.AlgebraicGeometry.Scheme.comap_germ_comap_stalkSpecializes_maximalIdeal hU hwU hspec,
    show hU.primeIdealOf ⟨W.fromSpecStalk w q, hqU⟩ = Spec.map (W.presheaf.germ U w hwU) q from
      hU.fromSpec.isOpenEmbedding.injective ((hU.fromSpec_primeIdealOf _).trans
        (congrArg (fun φ : Spec (W.presheaf.stalk w) ⟶ W ↦ φ q)
          (hU.fromSpecStalk_eq_fromSpecStalk hwU)).symm)]
  rfl

private lemma fromSpecStalk_comap_stalkSpecializes {W : Scheme.{u}} {η w : W} (h : η ⤳ w) :
    W.fromSpecStalk w ⟨(IsLocalRing.maximalIdeal (W.presheaf.stalk η)).comap
      (W.presheaf.stalkSpecializes h).hom, inferInstance⟩ = η := by
  obtain ⟨hspec, hq_eq⟩ := comap_stalkSpecializes_fromSpecStalk w
    ⟨(IsLocalRing.maximalIdeal (W.presheaf.stalk η)).comap (W.presheaf.stalkSpecializes h).hom,
      inferInstance⟩
  exact ((TauCeti.AlgebraicGeometry.Scheme.specializes_of_comap_stalkSpecializes_maximalIdeal_le
      hspec h hq_eq.le).antisymm
    (TauCeti.AlgebraicGeometry.Scheme.specializes_of_comap_stalkSpecializes_maximalIdeal_le
      h hspec hq_eq.ge)).eq

private lemma coheight_preimage_closureSub (k : Type u) [Field k] {W : Scheme.{u}}
    [IsIntegral W] [W.Over (Spec (.of k))]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] {d : ℕ} (hd2 : 2 ≤ d)
    (hdim : topologicalKrullDim W = (d : ℕ)) {η w : W} (hη : coheight η = 1) (hw2 : coheight w = 2)
    {v : (closureSub W η).subscheme} (hv : (closureSub W η).subschemeι v = w) :
    coheight v = 1 := by
  let _ : (closureSub W η).subscheme.Over (Spec (.of k)) :=
    ⟨(closureSub W η).subschemeι ≫ (W ↘ Spec (.of k))⟩
  have : LocallyOfFiniteType ((closureSub W η).subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType ((closureSub W η).subschemeι ≫ (W ↘ Spec (.of k))))
  have hht_gen : height (genericPoint (closureSub W η).subscheme) = ((d - 1 : ℕ) : ℕ∞) := by
    rw [← Scheme.Hom.height_apply_eq_height (closureSub W η).subschemeι,
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton]
    exact height_eq_of_coheight_eq k hdim hη (by omega)
  have hVη_dim : topologicalKrullDim (closureSub W η).subscheme =
      (((d - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    have hgen :=
      coheight_add_height_eq_topologicalKrullDim k (genericPoint (closureSub W η).subscheme)
    rw [coheight_eq_zero.mpr Scheme.isMax_genericPoint, hht_gen, WithBot.coe_zero, zero_add] at hgen
    exact hgen.symm
  have hc := coheight_add_height_eq_topologicalKrullDim k v
  have hcm : 2 + (d - 2) = d := by omega
  rw [hVη_dim, ← Scheme.Hom.height_apply_eq_height (closureSub W η).subschemeι, hv,
    height_eq_of_coheight_eq k hdim hw2 hcm] at hc
  have hc' : coheight v + ((d - 2 : ℕ) : ℕ∞) = ((d - 1 : ℕ) : ℕ∞) := WithBot.coe_inj.mp hc
  cases hcv : coheight v with
  | top => rw [hcv] at hc'; exact absurd hc' (WithTop.top_ne_coe)
  | coe r =>
    rw [hcv] at hc'; have hr : r + (d - 2) = d - 1 := by exact_mod_cast hc'
    have hr1 : r = 1 := by omega
    exact congrArg Nat.cast hr1

private lemma ordFracAddAtPrime_stalk_eq_ord {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
    {w η : W} (hη : coheight η = 1) (hspec : η ⤳ w)
    (hht : ((IsLocalRing.maximalIdeal (W.presheaf.stalk η)).comap
      (W.presheaf.stalkSpecializes hspec).hom).height = 1) (r : W.functionFieldˣ) :
    IsLocalRing.ordFracAddAtPrime (R := W.presheaf.stalk w)
      ((IsLocalRing.maximalIdeal (W.presheaf.stalk η)).comap
        (W.presheaf.stalkSpecializes hspec).hom) hht (r : W.functionField) =
      W.ord (r : W.functionField) η := by
  set R := W.presheaf.stalk w
  set p := (IsLocalRing.maximalIdeal (W.presheaf.stalk η)).comap
    (W.presheaf.stalkSpecializes hspec).hom
  obtain ⟨a, b, hb, hdiv⟩ := IsFractionRing.div_surjective (A := R) (r : W.functionField)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := fun h0 ↦ r.ne_zero (by rw [← hdiv, h0, map_zero, zero_div])
  have hinj := IsFractionRing.injective R W.functionField
  let _ : Algebra R (W.presheaf.stalk η) := (W.presheaf.stalkSpecializes hspec).hom.toAlgebra
  have : IsLocalization.AtPrime (W.presheaf.stalk η) p :=
    TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hspec
  let eLoc := IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (W.presheaf.stalk η)
  have hord_eq (c : R) :
      Ring.ord (Localization.AtPrime p) (algebraMap R (Localization.AtPrime p) c) =
        Ring.ord (W.presheaf.stalk η) ((W.presheaf.stalkSpecializes hspec).hom c) := by
    rw [show (W.presheaf.stalkSpecializes hspec).hom c =
      eLoc.toRingEquiv (algebraMap R (Localization.AtPrime p) c) from (eLoc.commutes c).symm]
    exact (TauCeti.Ring.ord_ringEquiv eLoc.toRingEquiv _).symm
  rw [← hdiv, IsLocalRing.ordFracAddAtPrime_div p hht ((map_ne_zero_iff _ hinj).mpr ha0)
      ((map_ne_zero_iff _ hinj).mpr hb0),
    IsLocalRing.ordFracAddAtPrime_algebraMap p hht ha0,
    IsLocalRing.ordFracAddAtPrime_algebraMap p hht hb0, hord_eq a, hord_eq b, div_eq_mul_inv,
    W.ord_mul ((map_ne_zero_iff _ hinj).mpr ha0) (inv_ne_zero ((map_ne_zero_iff _ hinj).mpr hb0)),
    AlgebraicGeometry.Scheme.ord_inv,
    TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_of_specializes hη hspec a,
    TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_of_specializes hη hspec b, sub_eq_add_neg]

private lemma map_subschemeCycle_comap_apply (k : Type u) [Field k] {W : Scheme.{u}}
    [IsIntegral W] [IsNoetherian W] [W.Over (Spec (.of k))]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] {d : ℕ} (hd2 : 2 ≤ d)
    (hdim : topologicalKrullDim W = (d : ℕ)) {I : W.IdealSheafData} (hI : I.IsEffectiveCartier)
    {U : W.affineOpens} {w : W} (hwU : w ∈ U.1) (hw2 : coheight w = 2)
    {f₀ : Γ(W, U)} (hf₀U : I.ideal U = Ideal.span {f₀})
    {η : W} (hη : coheight η = 1) (hηI : η ∉ (I.support : Set W)) (hspec : η ⤳ w) :
    AlgebraicCycle.map (closureSub W η).subschemeι height height
        (AlgebraicCycle.subschemeCycle (I.comap (closureSub W η).subschemeι)) w =
      (Ring.ord (W.presheaf.stalk w ⧸
          (IsLocalRing.maximalIdeal (W.presheaf.stalk η)).comap
            (W.presheaf.stalkSpecializes hspec).hom)
        (Ideal.Quotient.mk _ (W.presheaf.germ U.1 w hwU f₀))).toNat := by
  set Vη := closureSub W η
  have hIV := hI.comap_subschemeι_vanishingIdeal_closure_singleton hηI
  obtain ⟨v, hv⟩ : w ∈ Set.range Vη.subschemeι := by
    rw [Vη.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk]
    exact specializes_iff_mem_closure.mp hspec
  have hvU : v ∈ Vη.subschemeι ⁻¹ᵁ U.1 := by change Vη.subschemeι v ∈ U.1; rwa [hv]
  let UV : Vη.subscheme.affineOpens := ⟨Vη.subschemeι ⁻¹ᵁ U.1, U.2.preimage Vη.subschemeι⟩
  have hidV : (I.comap Vη.subschemeι).ideal UV = Ideal.span {(Vη.subschemeι.app U.1).hom f₀} := by
    rw [I.ideal_comap_of_le Vη.subschemeι U UV le_rfl, hf₀U, Ideal.map_span, Set.image_singleton]
    simp [Scheme.Hom.appLE, UV]
  have hv_coht : coheight v = 1 := coheight_preimage_closureSub k hd2 hdim hη hw2 hv
  subst hv
  rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion Vη.subschemeι _ v]
  set Pη := (IsLocalRing.maximalIdeal (W.presheaf.stalk η)).comap
    (W.presheaf.stalkSpecializes hspec).hom
  have hkerV : RingHom.ker (Vη.subschemeι.stalkMap v).hom = Pη := by
    rw [Scheme.IdealSheafData.ker_subschemeι_stalkMap Vη U.2 v hwU,
      Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes hwU hspec]
  let eV := (Ideal.quotEquivOfEq hkerV.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Vη.subschemeι.stalkMap_surjective v))
  rw [← TauCeti.Ring.ord_ringEquiv eV,
    show eV (Ideal.Quotient.mk Pη (W.presheaf.germ U.1 (Vη.subschemeι v) hwU f₀)) =
      Vη.subscheme.presheaf.germ UV.1 v hvU ((Vη.subschemeι.app U.1).hom f₀) from
      Scheme.Hom.germ_stalkMap_apply Vη.subschemeι U.1 v hwU f₀]
  by_cases hvI : v ∈ ((I.comap Vη.subschemeι).support : Set Vη.subscheme)
  · obtain ⟨u, rfl⟩ : v ∈ Set.range (I.comap Vη.subschemeι).subschemeι := by
      rwa [(I.comap Vη.subschemeι).range_subschemeι]
    have hu0 : coheight u = 0 := by
      have h0 := (hIV.coheight_subschemeι_eq_one_iff u).mp hv_coht
      rw [ringKrullDim_stalk_eq_coheight] at h0; exact_mod_cast h0
    rw [AlgebraicCycle.subschemeCycle_apply_subschemeι,
      Scheme.geometricMultiplicity_of_coheight_eq_zero hu0,
      Scheme.IdealSheafData.length_stalk_subscheme_eq (I.comap Vη.subschemeι) UV.2 u hvU,
      hidV, Ideal.map_span, Set.image_singleton, Ring.ord]
  · rw [AlgebraicCycle.subschemeCycle_apply_of_notMem_support _ hvI,
      (TauCeti.Ring.ord_eq_zero_iff _).mpr
        (Scheme.IdealSheafData.isUnit_germ_of_notMem_support (U := UV) hvU hidV hvI),
      ENat.toNat_zero, Nat.cast_zero]

private lemma coeff_toWeilDivisor_eq_ord_localization {W : Scheme.{u}} [IsIntegral W]
    [IsNoetherian W] {I : W.IdealSheafData} (hI : I.IsEffectiveCartier)
    {U : W.affineOpens} {w : W} (hwU : w ∈ U.1) {f₀ : Γ(W, U)} (hf₀U : I.ideal U = Ideal.span {f₀})
    (q : CodimensionOnePoint W) (hqw : (q : W) ⤳ w) :
    WeilDivisor.coeff (Scheme.CartierDivisor.toWeilDivisor hI.toCartierDivisor) q =
      ((Ring.ord (Localization.AtPrime
          ((IsLocalRing.maximalIdeal (W.presheaf.stalk (q : W))).comap
            (W.presheaf.stalkSpecializes hqw).hom))
        (algebraMap (W.presheaf.stalk w) _ (W.presheaf.germ U.1 w hwU f₀))).toNat : ℤ) := by
  have hqU : (q : W) ∈ U.1 := hqw.mem_open U.1.isOpen hwU
  have : Nonempty U.1 := ⟨⟨w, hwU⟩⟩
  let ff : W.functionFieldˣ := Units.mk0 (W.germToFunctionField U.1 f₀)
    (hI.germToFunctionField_ne_zero_of_ideal_eq_span hf₀U)
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord hI.toCartierDivisor q hqU ff
    (hI.toCartierDivisor_restrict_of_ideal_eq_span U hf₀U).symm,
    show (ff : W.functionField) = algebraMap _ _ (W.presheaf.germ U.1 (q : W) hqU f₀) from
      (W.algebraMap_germ_eq_germToFunctionField hqU f₀).symm,
    TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk q.2]
  set Pq := (IsLocalRing.maximalIdeal (W.presheaf.stalk (q : W))).comap
    (W.presheaf.stalkSpecializes hqw).hom
  let _ : Algebra (W.presheaf.stalk w) (W.presheaf.stalk (q : W)) :=
    (W.presheaf.stalkSpecializes hqw).hom.toAlgebra
  have : IsLocalization.AtPrime (W.presheaf.stalk (q : W)) Pq :=
    TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hqw
  let eLoc := IsLocalization.algEquiv Pq.primeCompl (Localization.AtPrime Pq)
    (W.presheaf.stalk (q : W))
  have heLoc : eLoc.toRingEquiv (algebraMap (W.presheaf.stalk w) (Localization.AtPrime Pq)
      (W.presheaf.germ U.1 w hwU f₀)) = W.presheaf.germ U.1 (q : W) hqU f₀ :=
    (eLoc.commutes _).trans
      (ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes W.presheaf hwU hqw) f₀)
  rw [← heLoc, TauCeti.Ring.ord_ringEquiv eLoc.toRingEquiv]

private lemma map_div_closureSub_apply (k : Type u) [Field k] {W : Scheme.{u}}
    [IsIntegral W] [IsNoetherian W] [W.Over (Spec (.of k))]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] {d : ℕ} (hd2 : 2 ≤ d)
    (hdim : topologicalKrullDim W = (d : ℕ)) {U : W.affineOpens} {w : W} (hwU : w ∈ U.1)
    (hw2 : coheight w = 2) (q : CodimensionOnePoint W) (hsp : (q : W) ⤳ w)
    (r : W.functionFieldˣ) (u : (W.presheaf.stalk (q : W))ˣ)
    (hu : algebraMap (W.presheaf.stalk (q : W)) W.functionField (u : _) = (r : W.functionField))
    {a b : W.presheaf.stalk w} (hb0 : b ≠ 0)
    (hdiv : (r : W.functionField) =
      algebraMap (W.presheaf.stalk w) W.functionField a /
        algebraMap (W.presheaf.stalk w) W.functionField b)
    (hbP : b ∉ (IsLocalRing.maximalIdeal (W.presheaf.stalk (q : W))).comap
      (W.presheaf.stalkSpecializes hsp).hom) :
    let Vq := closureSub W (q : W)
    let φ : W.presheaf.stalk (q : W) →+* Vq.subscheme.functionField :=
      (Vq.subschemeι.stalkMap (genericPoint _)).hom.comp
        (W.presheaf.stalkSpecializes (specializes_of_eq
          (Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton _))).hom
    have : IsLocallyNoetherian Vq.subscheme :=
      (isNoetherian_of_closedImmersion Vq.subschemeι).toIsLocallyNoetherian
    let Pq := (IsLocalRing.maximalIdeal (W.presheaf.stalk (q : W))).comap
      (W.presheaf.stalkSpecializes hsp).hom
    AlgebraicCycle.map Vq.subschemeι height height
        (TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map φ.toMonoidHom u)) w =
      ((Ring.ord (W.presheaf.stalk w ⧸ Pq) (Ideal.Quotient.mk Pq a)).toNat : ℤ) -
        ((Ring.ord (W.presheaf.stalk w ⧸ Pq) (Ideal.Quotient.mk Pq b)).toNat : ℤ) := by
  intro Vq φ _ Pq
  obtain ⟨z, hz⟩ : w ∈ Set.range Vq.subschemeι := by
    rw [Vq.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk]
    exact specializes_iff_mem_closure.mp hsp
  have hz_coht : coheight z = 1 := coheight_preimage_closureSub k hd2 hdim q.2 hw2 hz
  subst hz
  rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion Vq.subschemeι _ z,
    TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply]
  have hmul_q : (u : W.presheaf.stalk (q : W)) * (W.presheaf.stalkSpecializes hsp).hom b =
      (W.presheaf.stalkSpecializes hsp).hom a :=
    IsFractionRing.injective (W.presheaf.stalk (q : W)) W.functionField <| by
      rw [map_mul, hu, TauCeti.AlgebraicGeometry.Scheme.algebraMap_stalkSpecializes hsp,
        TauCeti.AlgebraicGeometry.Scheme.algebraMap_stalkSpecializes hsp, hdiv,
        div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0)]
  have hφ_comp (x : W.presheaf.stalk (Vq.subschemeι z)) :
      φ ((W.presheaf.stalkSpecializes hsp).hom x) =
        algebraMap (Vq.subscheme.presheaf.stalk z) Vq.subscheme.functionField
          ((Vq.subschemeι.stalkMap z).hom x) := by
    have hgen_z : genericPoint Vq.subscheme ⤳ z := genericPoint_specializes z
    change (Vq.subschemeι.stalkMap (genericPoint Vq.subscheme))
      ((W.presheaf.stalkSpecializes hsp ≫ W.presheaf.stalkSpecializes _) x) = _
    rw [TopCat.Presheaf.stalkSpecializes_comp]
    exact Scheme.Hom.stalkSpecializes_stalkMap_apply Vq.subschemeι _ z hgen_z x
  have hmul_V : ((Units.map φ.toMonoidHom u : _) : Vq.subscheme.functionField) *
      algebraMap (Vq.subscheme.presheaf.stalk z) Vq.subscheme.functionField
        ((Vq.subschemeι.stalkMap z).hom b) =
      algebraMap (Vq.subscheme.presheaf.stalk z) Vq.subscheme.functionField
        ((Vq.subschemeι.stalkMap z).hom a) := by
    have hmap := congrArg φ hmul_q; rwa [map_mul, hφ_comp b, hφ_comp a] at hmap
  have hkerV : RingHom.ker (Vq.subschemeι.stalkMap z).hom = Pq := by
    rw [Scheme.IdealSheafData.ker_subschemeι_stalkMap Vq U.2 z hwU,
      Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes hwU hsp]
  let eV := (Ideal.quotEquivOfEq hkerV.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Vq.subschemeι.stalkMap_surjective z))
  have hbK : algebraMap (Vq.subscheme.presheaf.stalk z) Vq.subscheme.functionField
      ((Vq.subschemeι.stalkMap z).hom b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ by
      apply hbP
      change b ∈ Pq
      rw [← hkerV]; exact RingHom.mem_ker.mpr h0
  have hord_mul := congrArg (fun x ↦ Vq.subscheme.ord x z) hmul_V
  rw [Vq.subscheme.ord_mul (Units.map φ.toMonoidHom u).ne_zero hbK,
    TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk hz_coht,
    TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk hz_coht] at hord_mul
  have hord_tr (x : W.presheaf.stalk (Vq.subschemeι z)) :
      Ring.ord (Vq.subscheme.presheaf.stalk z) ((Vq.subschemeι.stalkMap z).hom x) =
        Ring.ord (W.presheaf.stalk (Vq.subschemeι z) ⧸ Pq) (Ideal.Quotient.mk Pq x) := by
    rw [show (Vq.subschemeι.stalkMap z).hom x = eV (Ideal.Quotient.mk Pq x) from rfl,
      TauCeti.Ring.ord_ringEquiv eV]
  rw [hord_tr b, hord_tr a] at hord_mul; omega

private lemma sum_specializes_eq_finsum_ht1 {W : Scheme.{u}}
    {α : Type u} (toW : α → W) (hinj : Function.Injective toW)
    (w : W) (T : Finset α) (hT_coht : ∀ v ∈ T, coheight (toW v) = 1)
    (g : ∀ v ∈ T, ℤ) (hzero : ∀ (v : α) (hv : v ∈ T), ¬ (toW v ⤳ w) → g v hv = 0)
    (F : {p : Ideal (W.presheaf.stalk w) | p.IsPrime ∧ p.height = 1} → ℤ)
    (hsupp : ∀ p : {p : Ideal (W.presheaf.stalk w) | p.IsPrime ∧ p.height = 1},
      F p ≠ 0 → ∃ v ∈ T, toW v = W.fromSpecStalk w ⟨p.1, p.2.1⟩)
    (hval : ∀ (v : α) (hv : v ∈ T) (hsp : toW v ⤳ w)
      (hht : ((IsLocalRing.maximalIdeal (W.presheaf.stalk (toW v))).comap
        (W.presheaf.stalkSpecializes hsp).hom).height = 1),
      g v hv = F ⟨(IsLocalRing.maximalIdeal (W.presheaf.stalk (toW v))).comap
        (W.presheaf.stalkSpecializes hsp).hom, inferInstance, hht⟩) :
    ∑ v ∈ T.attach, g v.1 v.2 = ∑ᶠ p, F p := by
  classical
  let Ht1 := {p : Ideal (W.presheaf.stalk w) | p.IsPrime ∧ p.height = 1}
  set Tw := T.attach.filter fun v ↦ toW v.1 ⤳ w
  have hht_of_sp : ∀ {η : W} (hη : coheight η = 1) (hsp : η ⤳ w),
      ((IsLocalRing.maximalIdeal (W.presheaf.stalk η)).comap
        (W.presheaf.stalkSpecializes hsp).hom).height = 1 := fun {η} hη hsp ↦ by
    have h1 := W.height_eq_ringKrullDim_fromSpecStalk w
      ⟨(IsLocalRing.maximalIdeal (W.presheaf.stalk η)).comap
        (W.presheaf.stalkSpecializes hsp).hom, inferInstance⟩
    rw [fromSpecStalk_comap_stalkSpecializes hsp, ringKrullDim_stalk_eq_coheight, hη] at h1
    exact_mod_cast WithBot.coe_inj.mp h1
  have hfilt : (∑ v ∈ T.attach, g v.1 v.2) = ∑ v ∈ Tw, g v.1 v.2 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot ↦
      hzero v.1 v.2 fun h ↦ hnot (Finset.mem_filter.mpr ⟨hv, h⟩)).symm
  rw [hfilt]
  let toP (v : Tw) : Ht1 :=
    ⟨(IsLocalRing.maximalIdeal (W.presheaf.stalk (toW v.1.1))).comap
      (W.presheaf.stalkSpecializes (Finset.mem_filter.mp v.2).2).hom, inferInstance,
      hht_of_sp (hT_coht v.1.1 v.1.2) (Finset.mem_filter.mp v.2).2⟩
  let P_img : Finset Ht1 := Tw.attach.image toP
  have hsupp_sub : Function.support F ⊆ (P_img : Set Ht1) := fun p hp ↦ by
    obtain ⟨v, hvT, hv_eq⟩ := hsupp p hp
    obtain ⟨hspec, hpeq⟩ := comap_stalkSpecializes_fromSpecStalk w ⟨p.1, p.2.1⟩
    have hsp' : toW v ⤳ w := hv_eq.symm ▸ hspec
    have hv_mem : ⟨v, hvT⟩ ∈ Tw := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hsp'⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨⟨⟨v, hvT⟩, hv_mem⟩, Finset.mem_attach _ _, Subtype.ext ?_⟩
    dsimp only [toP]
    have hcongr : ∀ {y₁ y₂ : W} (h₁ : y₁ ⤳ w) (h₂ : y₂ ⤳ w), y₁ = y₂ →
        (IsLocalRing.maximalIdeal (W.presheaf.stalk y₁)).comap
          (W.presheaf.stalkSpecializes h₁).hom =
        (IsLocalRing.maximalIdeal (W.presheaf.stalk y₂)).comap
          (W.presheaf.stalkSpecializes h₂).hom := by rintro _ _ _ _ rfl; rfl
    exact (hcongr _ hspec hv_eq).trans hpeq
  rw [finsum_eq_sum_of_support_subset F hsupp_sub]
  refine Finset.sum_bij (fun (v : {x // x ∈ T}) (hv : v ∈ Tw) ↦ toP ⟨v, hv⟩)
    (fun v hv ↦ Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ Subtype.ext <| hinj <| by
      have h1 := congrArg (fun p : Ht1 ↦ W.fromSpecStalk w ⟨p.1, p.2.1⟩) heq
      dsimp only [toP] at h1
      rwa [fromSpecStalk_comap_stalkSpecializes (Finset.mem_filter.mp hv₁).2,
        fromSpecStalk_comap_stalkSpecializes (Finset.mem_filter.mp hv₂).2] at h1)
    (fun p hp ↦ by
      obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_image.mp hp; exact ⟨v, hv, rfl⟩)
    fun v hv ↦ hval v.1 v.2 (Finset.mem_filter.mp hv).2
      (hht_of_sp (hT_coht v.1 v.2) (Finset.mem_filter.mp hv).2)

/-- **Cartier–principal cycle vanishing on a normal scheme (Fulton Thm. 2.4 / Stacks 02R9).**
Let `W` be a Noetherian normal integral scheme locally of finite type over `Spec k` of dimension
`m + 1`, let `I : W.IdealSheafData` be an effective Cartier divisor, and let `r : W.functionFieldˣ`
have zero order at every codimension-one point in `I.support`. Then
`c₁([𝒪_W(I)]) ∩_cyc div_W(r) = 0` in `ChowGroup W (m - 1)`. -/
theorem intersectCycle_principalCycle_eq_zero_of_disjoint
    (k : Type u) [Field k] {W : Scheme.{u}} [IsNoetherian W] [IsIntegral W]
    [IsNormalScheme W] [W.Over (Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))]
    {m : ℤ} (hW : genericPoint W ∈ pointsOfDimension W (m + 1))
    {I : W.IdealSheafData} (hI : I.IsEffectiveCartier) (r : W.functionFieldˣ)
    (hdisj : ∀ v : W, Order.coheight v = 1 → v ∈ (I.support : Set W) →
      W.ord (r : W.functionField) v = 0) :
    LineBundleClass.intersectCycle k (LineBundleClass.mk hI.divisorLineBundle) m
      (principalCycle k hW r) = 0 := by
  classical
  by_cases hm : m ≤ 0
  · have : Subsingleton (ChowGroup W (m - 1)) := ChowGroup.subsingleton_of_neg W (by omega)
    exact Subsingleton.elim _ _
  push Not at hm
  obtain ⟨d, hd_ht, hd_eq⟩ := mem_pointsOfDimension.mp hW
  have hd2 : 2 ≤ d := by omega
  have hdim : topologicalKrullDim W = (d : ℕ) := by
    have h0 : Order.coheight (genericPoint W) = 0 :=
      Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
    simpa [h0, hd_ht] using (coheight_add_height_eq_topologicalKrullDim k (genericPoint W)).symm
  have hmem_m (v : W) (hv : coheight v = 1) : v ∈ pointsOfDimension W m :=
    mem_pointsOfDimension.mpr ⟨d - 1, height_eq_of_coheight_eq k hdim hv (by omega), by omega⟩
  have hgen_sub (v : W) (hv : coheight v = 1) :
      genericPoint (closureSub W v).subscheme ∈ pointsOfDimension (closureSub W v).subscheme m := by
    rw [mem_pointsOfDimension, ← Scheme.Hom.height_apply_eq_height (closureSub W v).subschemeι,
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton,
      ← mem_pointsOfDimension]
    exact hmem_m v hv
  obtain ⟨S₀, _, hα₀⟩ := exists_finset_eq_sum_primeCycle (principalCycle k hW r)
  let S : Finset W := S₀.filter fun v ↦ (principalCycle k hW r : AlgebraicCycle W ℤ) v ≠ 0
  have hS_ord (v : W) (hv : v ∈ S) : W.ord (r : W.functionField) v ≠ 0 := by
    have h := (Finset.mem_filter.mp hv).2; rwa [principalCycle_apply] at h
  have hS_coht (v : W) (hv : v ∈ S) : coheight v = 1 := by
    by_contra hne; exact hS_ord v hv (W.ord_eq_zero_of_coheight_neq_one hne _)
  have hS_not_I (v : W) (hv : v ∈ S) : v ∉ (I.support : Set W) := fun hvI ↦
    hS_ord v hv (hdisj v (hS_coht v hv) hvI)
  have hmem_S_of_ord {η : W} (hord : W.ord (r : W.functionField) η ≠ 0) : η ∈ S :=
    Finset.mem_filter.mpr ⟨by
      by_contra hnot
      have hval := congrArg (fun c : cyclesOfDimension W m ↦ (c : AlgebraicCycle W ℤ) η) hα₀
      rw [principalCycle_apply] at hval
      refine hord (hval.trans ?_)
      change ((cyclesOfDimension W m).subtype (∑ x ∈ S₀.attach, _)) η = 0
      rw [map_sum, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp only [AddSubgroup.subtype_apply, AddSubgroup.coe_zsmul,
        Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, smul_eq_mul]
      rw [AlgebraicCycle.primeCycle_apply_of_ne (fun (h : η = x.1) ↦ hnot (h ▸ x.2)), mul_zero],
      by rwa [principalCycle_apply]⟩
  have hα_S : principalCycle k hW r =
      ∑ v ∈ S.attach, W.ord (r : W.functionField) v.1 • ⟨AlgebraicCycle.primeCycle v.1,
        AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr
          (hmem_m v.1 (hS_coht v.1 v.2))⟩ := by
    apply Subtype.ext; ext x
    have hx₀ := congrArg (fun c : cyclesOfDimension W m ↦ (c : AlgebraicCycle W ℤ) x) hα₀
    rw [hx₀]; change ((cyclesOfDimension W m).subtype _) x = ((cyclesOfDimension W m).subtype _) x
    simp only [map_sum, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply,
      AddSubgroup.subtype_apply, AddSubgroup.coe_zsmul, Function.locallyFinsuppWithin.coe_zsmul,
      Pi.smul_apply, smul_eq_mul, principalCycle_apply]
    rw [Finset.sum_attach S₀
        (fun v ↦ W.ord (r : W.functionField) v * AlgebraicCycle.primeCycle v x),
      Finset.sum_attach S
        (fun v ↦ W.ord (r : W.functionField) v * AlgebraicCycle.primeCycle v x)]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun v hv0 hnot ↦ by
      have h0 : W.ord (r : W.functionField) v = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hv0, by rwa [principalCycle_apply]⟩)
      rw [h0, zero_mul]).symm
  set LHS : cyclesOfDimension W (m - 1) :=
    ∑ v ∈ S.attach, W.ord (r : W.functionField) v.1 •
      cyclesPushforward (closureSub W v.1).subschemeι
        ⟨AlgebraicCycle.subschemeCycle (I.comap (closureSub W v.1).subschemeι),
          (hI.comap_subschemeι_vanishingIdeal_closure_singleton
            (hS_not_I v.1 v.2)).subschemeCycle_mem_cyclesOfDimension k _
            (hgen_sub v.1 (hS_coht v.1 v.2))⟩
  have hLHS_cap : LineBundleClass.intersectCycle k (LineBundleClass.mk hI.divisorLineBundle) m
      (principalCycle k hW r) = cycleClass LHS := by
    rw [hI.mk_divisorLineBundle, hα_S, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have : IsLocallyNoetherian (closureSub W v.1).subscheme :=
      (isNoetherian_of_closedImmersion (closureSub W v.1).subschemeι).toIsLocallyNoetherian
    rw [map_zsmul, map_zsmul, LineBundleClass.intersectCycle_primeCycle k _
        (hmem_m v.1 (hS_coht v.1 v.2)),
      LineBundleClass.intersectIntegralSubscheme_inv_mk_toInvertibleSheaf k _ hI
        (hI.comap_subschemeι_vanishingIdeal_closure_singleton (hS_not_I v.1 v.2))
        (hgen_sub v.1 (hS_coht v.1 v.2))]
  set DI : SchemeWeilDivisor W := Scheme.CartierDivisor.toWeilDivisor hI.toCartierDivisor
  have hDI_supp_I (q : CodimensionOnePoint W) (hq : q ∈ DI.support) :
      (q : W) ∈ (I.support : Set W) := by
    by_contra hnot
    have hne : AlgebraicCycle.subschemeCycle I (q : W) ≠ 0 := by
      rw [hI.subschemeCycle_eq_toAlgebraicCycle_toWeilDivisor,
        SchemeWeilDivisor.toAlgebraicCycle_apply]
      exact Finsupp.mem_support_iff.mp hq
    exact hne (AlgebraicCycle.subschemeCycle_apply_of_notMem_support I hnot)
  have hu_ex (q : CodimensionOnePoint W) (hq : q ∈ DI.support) : ∃ u : (W.presheaf.stalk (q : W))ˣ,
      algebraMap (W.presheaf.stalk (q : W)) W.functionField (u : _) = (r : W.functionField) := by
    have : IsDiscreteValuationRing (W.presheaf.stalk (q : W)) :=
      IsNormalScheme.isDiscreteValuationRing_stalk (q : W) q.2
    have h0 : W.ord (r : W.functionField) (q : W) = 0 := hdisj (q : W) q.2 (hDI_supp_I q hq)
    obtain ⟨g, hg⟩ := Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg (x := (q : W))
      (f := (r : W.functionField)) (by omega)
    obtain ⟨h, hh⟩ := Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg (x := (q : W))
      (f := (r⁻¹ : W.functionFieldˣ)) (by
        rw [Units.val_inv_eq_inv_val, AlgebraicGeometry.Scheme.ord_inv]; omega)
    have hgh : g * h = 1 := IsFractionRing.injective (W.presheaf.stalk (q : W)) W.functionField <|
      by rw [map_mul, hg, hh, Units.val_inv_eq_inv_val, mul_inv_cancel₀ r.ne_zero, map_one]
    exact ⟨⟨g, h, hgh, mul_comm g h ▸ hgh⟩, hg⟩
  let φ_q (q : CodimensionOnePoint W) :
      W.presheaf.stalk (q : W) →+* (closureSub W (q : W)).subscheme.functionField :=
    ((closureSub W (q : W)).subschemeι.stalkMap (genericPoint _)).hom.comp
      (W.presheaf.stalkSpecializes (specializes_of_eq
        (Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton _))).hom
  let r_q (q : {q // q ∈ DI.support}) : (closureSub W (q.1 : W)).subscheme.functionFieldˣ :=
    Units.map (φ_q q.1).toMonoidHom (hu_ex q.1 q.2).choose
  have hgen_q (q : CodimensionOnePoint W) :
      genericPoint (closureSub W (q : W)).subscheme ∈
        pointsOfDimension (closureSub W (q : W)).subscheme ((m - 1) + 1) := by
    rw [sub_add_cancel]; exact hgen_sub (q : W) q.2
  have _ (q : CodimensionOnePoint W) : IsLocallyNoetherian (closureSub W (q : W)).subscheme :=
    (isNoetherian_of_closedImmersion (closureSub W (q : W)).subschemeι).toIsLocallyNoetherian
  let _ (q : CodimensionOnePoint W) : (closureSub W (q : W)).subscheme.Over (Spec (.of k)) :=
    ⟨(closureSub W (q : W)).subschemeι ≫ (W ↘ Spec (.of k))⟩
  have _ (q : CodimensionOnePoint W) :
      LocallyOfFiniteType ((closureSub W (q : W)).subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType ((closureSub W (q : W)).subschemeι ≫ (W ↘ Spec (.of k))))
  set RHS : cyclesOfDimension W (m - 1) :=
    ∑ q ∈ DI.support.attach, DI q.1 •
      cyclesPushforward (closureSub W (q.1 : W)).subschemeι (principalCycle k (hgen_q q.1) (r_q q))
  have hRHS_rat : RHS ∈ RatEquiv W (m - 1) :=
    AddSubgroup.sum_mem _ fun q _ ↦ AddSubgroup.zsmul_mem _
      (cyclesPushforward_mem_ratEquiv (i := (closureSub W (q.1 : W)).subschemeι)
        (principalCycle_mem_ratEquiv k (hgen_q q.1) (r_q q))) _
  suffices hEq : LHS = RHS by rw [hLHS_cap, hEq, cycleClass_eq_zero_iff]; exact hRHS_rat
  apply Subtype.ext; ext w
  by_cases hw2 : coheight w = 2
  · obtain ⟨U, hwU, f₀, -, hf₀U⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI w
    set R := W.presheaf.stalk w
    have hR_norm := (TauCeti.AlgebraicGeometry.isNormalScheme_iff_forall_stalk.mp ‹_›) w
    have : IsDomain R := hR_norm.1; have : IsIntegrallyClosed R := hR_norm.2
    have hR_dim : ringKrullDim R = 2 := by rw [ringKrullDim_stalk_eq_coheight, hw2]; rfl
    set f : R := W.presheaf.germ U.1 w hwU f₀
    have : Nonempty U.1 := ⟨⟨w, hwU⟩⟩
    have hf0 : f ≠ 0 := fun h0 ↦ hI.germToFunctionField_ne_zero_of_ideal_eq_span hf₀U <| by
      have := W.algebraMap_germ_eq_germToFunctionField hwU f₀
      rw [show W.presheaf.germ U.1 w hwU f₀ = f from rfl, h0, map_zero] at this; exact this.symm
    have hfrom_coht (p : Ideal R) [p.IsPrime] (hp : p.height = 1) :
        coheight (W.fromSpecStalk w ⟨p, inferInstance⟩) = 1 := by
      have h1 := W.height_eq_ringKrullDim_fromSpecStalk w ⟨p, inferInstance⟩
      rw [ringKrullDim_stalk_eq_coheight, hp] at h1
      exact_mod_cast (WithBot.coe_inj.mp h1).symm
    have hcongr_ord : ∀ {q₁ q₂ : Ideal R} [q₁.IsPrime] [q₂.IsPrime] (hq₁ : q₁.height = 1)
        (hq₂ : q₂.height = 1), q₁ = q₂ →
        IsLocalRing.ordFracAddAtPrime (R := R) q₁ hq₁ (r : W.functionField) =
          IsLocalRing.ordFracAddAtPrime (R := R) q₂ hq₂ (r : W.functionField) := by
      rintro _ _ _ _ _ _ rfl; rfl
    have hr_vanish (p : Ideal R) [p.IsPrime] (hp : p.height = 1) (hfp : f ∈ p) :
        IsLocalRing.ordFracAddAtPrime (R := R) p hp (r : W.functionField) = 0 := by
      obtain ⟨hspec, hpeq⟩ := comap_stalkSpecializes_fromSpecStalk w ⟨p, inferInstance⟩
      have hη1 : coheight (W.fromSpecStalk w ⟨p, inferInstance⟩) = 1 := hfrom_coht p hp
      have hηI : W.fromSpecStalk w ⟨p, inferInstance⟩ ∈ (I.support : Set W) := by
        rw [← Scheme.IdealSheafData.germ_mem_maximalIdeal_iff_mem_support
            (hspec.mem_open U.1.isOpen hwU) hf₀U,
          ← ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes W.presheaf hwU hspec)
            f₀]
        change (W.presheaf.stalkSpecializes hspec).hom f ∈ _
        rw [← Ideal.mem_comap, hpeq]; exact hfp
      rw [hcongr_ord hp (hpeq ▸ hp) hpeq.symm, ordFracAddAtPrime_stalk_eq_ord hη1 hspec _ r]
      exact hdisj _ hη1 hηI
    obtain ⟨a, b, ha0, hb0, hdiv, hcop⟩ :=
      IsLocalRing.exists_div_coprime_of_ordFracAdd_eq_zero hf0 r hr_vanish
    have hrec := IsLocalRing.sum_ordFracAddAtPrime_mul_ord_quotient_eq_div
      (K := W.functionField) hR_dim hf0 ha0 hb0 hcop
    rw [← hdiv] at hrec
    have hnot_range {η : W} (hns : ¬ (η ⤳ w)) : w ∉ Set.range (closureSub W η).subschemeι :=
      fun hr ↦ by
        rw [Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk] at hr
        exact hns (specializes_iff_mem_closure.mpr hr)
    have hLHS_eq : (LHS : AlgebraicCycle W ℤ) w =
        ∑ᶠ p : {p : Ideal R | p.IsPrime ∧ p.height = 1}, (have : p.1.IsPrime := p.2.1
          IsLocalRing.ordFracAddAtPrime (R := R) p.1 p.2.2 (r : W.functionField) *
            ((Ring.ord (R ⧸ p.1) (Ideal.Quotient.mk p.1 f)).toNat : ℤ)) := by
      change ((cyclesOfDimension W (m - 1)).subtype LHS) w = _
      rw [map_sum, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
      simp only [AddSubgroup.subtype_apply, AddSubgroup.coe_zsmul,
        Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, smul_eq_mul, coe_cyclesPushforward]
      refine sum_specializes_eq_finsum_ht1 (fun v ↦ v) Function.injective_id w S hS_coht
        (fun v _ ↦ W.ord (r : W.functionField) v *
          AlgebraicCycle.map (closureSub W v).subschemeι height height
            (AlgebraicCycle.subschemeCycle (I.comap (closureSub W v).subschemeι)) w)
        (fun v _ hns ↦ by rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _
          (hnot_range hns), mul_zero])
        _ (fun p hp ↦ ?_) (fun v hv hsp hht ↦ ?_)
      · have : p.1.IsPrime := p.2.1
        obtain ⟨hspec, hpeq⟩ := comap_stalkSpecializes_fromSpecStalk w ⟨p.1, inferInstance⟩
        refine ⟨W.fromSpecStalk w ⟨p.1, inferInstance⟩, hmem_S_of_ord fun h0 ↦ hp ?_, rfl⟩
        rw [hcongr_ord p.2.2 (hpeq ▸ p.2.2) hpeq.symm,
          ordFracAddAtPrime_stalk_eq_ord (hfrom_coht p.1 p.2.2) hspec _ r, h0, zero_mul]
      · rw [map_subschemeCycle_comap_apply k hd2 hdim hI hwU hw2 hf₀U (hS_coht v hv)
          (hS_not_I v hv) hsp, ordFracAddAtPrime_stalk_eq_ord (hS_coht v hv) hsp hht r]
    have hRHS_eq : (RHS : AlgebraicCycle W ℤ) w =
        ∑ᶠ q : {q : Ideal R | q.IsPrime ∧ q.height = 1}, (have : q.1.IsPrime := q.2.1
          ((Ring.ord (Localization.AtPrime q.1)
              (algebraMap R (Localization.AtPrime q.1) f)).toNat : ℤ) *
            (((Ring.ord (R ⧸ q.1) (Ideal.Quotient.mk q.1 a)).toNat : ℤ) -
             ((Ring.ord (R ⧸ q.1) (Ideal.Quotient.mk q.1 b)).toNat : ℤ))) := by
      change ((cyclesOfDimension W (m - 1)).subtype RHS) w = _
      rw [map_sum, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
      simp only [AddSubgroup.subtype_apply, AddSubgroup.coe_zsmul,
        Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, smul_eq_mul, coe_cyclesPushforward,
        coe_principalCycle]
      refine sum_specializes_eq_finsum_ht1 Subtype.val Subtype.val_injective w DI.support
        (fun q _ ↦ q.2)
        (fun q hq ↦ DI q * AlgebraicCycle.map (closureSub W (q : W)).subschemeι height height
          (TauCeti.AlgebraicGeometry.AlgebraicCycle.div (r_q ⟨q, hq⟩)) w)
        (fun q _ hns ↦ by rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _
          (hnot_range hns), mul_zero])
        _ (fun q hq ↦ ?_) (fun q hq hsp hht ↦ ?_)
      · have : q.1.IsPrime := q.2.1
        have hfq : f ∈ q.1 := by
          by_contra hnot
          have hu : IsUnit (algebraMap R (Localization.AtPrime q.1) f) :=
            IsLocalization.map_units (Localization.AtPrime q.1)
              ⟨f, Ideal.mem_primeCompl_iff.mpr hnot⟩
          exact hq (by rw [Ring.ord_of_isUnit hu, ENat.toNat_zero, Nat.cast_zero, zero_mul])
        obtain ⟨hspec, hqeq⟩ := comap_stalkSpecializes_fromSpecStalk w ⟨q.1, inferInstance⟩
        refine ⟨⟨W.fromSpecStalk w ⟨q.1, inferInstance⟩, hfrom_coht q.1 q.2.2⟩, ?_, rfl⟩
        rw [Finsupp.mem_support_iff]; change WeilDivisor.coeff DI _ ≠ 0
        rw [coeff_toWeilDivisor_eq_ord_localization hI hwU hf₀U _ hspec]
        have hcongr : ∀ {p₁ p₂ : Ideal R} [p₁.IsPrime] [p₂.IsPrime], p₁ = p₂ →
            Ring.ord (Localization.AtPrime p₁) (algebraMap R (Localization.AtPrime p₁) f) =
              Ring.ord (Localization.AtPrime p₂) (algebraMap R (Localization.AtPrime p₂) f) := by
          rintro _ _ _ _ rfl; rfl
        rw [hcongr hqeq]
        exact fun h0 ↦ IsLocalRing.notMem_of_ord_loc_eq_zero q.2.2 hf0
          (Int.natCast_eq_zero.mp h0) hfq
      · dsimp only; change WeilDivisor.coeff DI q * _ = _
        rw [coeff_toWeilDivisor_eq_ord_localization hI hwU hf₀U q hsp]; congr 1
        have hf_Pq : f ∈ (IsLocalRing.maximalIdeal (W.presheaf.stalk (q : W))).comap
            (W.presheaf.stalkSpecializes hsp).hom := by
          rw [Ideal.mem_comap]
          change (W.presheaf.stalkSpecializes hsp).hom (W.presheaf.germ U.1 w hwU f₀) ∈ _
          rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes,
            Scheme.IdealSheafData.germ_mem_maximalIdeal_iff_mem_support
              (hsp.mem_open U.1.isOpen hwU) hf₀U]
          exact hDI_supp_I q hq
        exact map_div_closureSub_apply k hd2 hdim hwU hw2 q hsp r (hu_ex q hq).choose
          (hu_ex q hq).choose_spec hb0 hdiv (hcop _ hht hf_Pq).2
    rw [hLHS_eq, hRHS_eq, hrec]
  · have hw_not : w ∉ pointsOfDimension W (m - 1) := fun hwm ↦ by
      obtain ⟨r₀, hr₀, hr₀_eq⟩ := mem_pointsOfDimension.mp hwm
      have hc := coheight_add_height_eq_topologicalKrullDim k w
      rw [hdim, hr₀] at hc
      have hc' : coheight w + (r₀ : ℕ∞) = (d : ℕ∞) := WithBot.coe_inj.mp hc
      cases hcw : coheight w with
      | top => simp [hcw] at hc'
      | coe c =>
        rw [hcw] at hc' hw2; have hcr : c + r₀ = d := by exact_mod_cast hc'
        have hc2 : c = 2 := by omega
        exact hw2 (by exact_mod_cast hc2)
    rw [Function.notMem_support.mp fun hs ↦ hw_not (mem_cyclesOfDimension_iff.mp LHS.2 hs),
      Function.notMem_support.mp fun hs ↦ hw_not (mem_cyclesOfDimension_iff.mp RHS.2 hs)]

end NormalCartierVanishing

end AlgebraicGeometry.Chow

end


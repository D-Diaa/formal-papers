module

public import PaperLib.AlgebraicGeometry.RegularLocus.Basic
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MarkedIdeal
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.TangentCone.Basic

import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# Scheme-Theoretic Power Rescaling and Commensurable Marked Ideals

This module develops scalar power rescaling (`rescalePow`), multiplicity-homogenized addition
(`homogAdd`), and commensurable equivalence (`MarkedEquivalent`) of marked ideals on arbitrary
schemes `X : Scheme.{u}`, proves stalk-order multiplicativity and singular-locus invariance on
regular loci and regular schemes, and establishes exact commutation of `markedTransform` with
graded multiplication, power rescaling, same-multiplicity addition, homogenized addition, and
commensurable equivalence under effective Cartier divisibility.

## Main declarations

* `AlgebraicGeometry.MaximalContactBlowup.MarkedRescaling.rescalePow`: scalar power rescaling
  `M ↦ (M.ideal ^ k, k * M.mult)`.
* `AlgebraicGeometry.MaximalContactBlowup.MarkedRescaling.homogAdd`: homogenized binary sum
  `(I, μ) ⊞ (J, ν) = (I^ν ⊔ J^μ, μ * ν)`.
* `AlgebraicGeometry.MaximalContactBlowup.MarkedRescaling.MarkedEquivalent`: commensurable
  equivalence `∃ k l > 0, rescalePow M k = rescalePow N l`.
* `AlgebraicGeometry.MaximalContactBlowup.MarkedRescaling.singularLocus_rescalePow`,
  `isResolved_rescalePow_iff`, `singularLocus_homogAdd`: invariance of singular loci and
  resolution on regular schemes.
* `AlgebraicGeometry.MaximalContactBlowup.MarkedRescaling.colon_sup_of_isEffectiveCartier`,
  `markedTransform_mul_of_totalTransform_le`, `markedTransform_rescalePow_of_totalTransform_le`,
  `markedTransform_hadd_of_totalTransform_le`, `markedTransform_homogAdd_of_totalTransform_le`,
  `MarkedEquivalent.markedTransform_of_totalTransform_le`: exact Cartier blowup transform
  commutation on arbitrary schemes.
* Concrete witnesses on `Spec (.of ℤ)` and `𝔸²_ℚ` and sharpness counterexamples on
  `Spec (.of (TrivSqZeroExt ℚ ℚ))` and `𝔸³_ℚ`.
-/

@[expose] public section
universe u
open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.Localization
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.MaximalContactBlowup.MarkedRescaling

/-! ### 1. Power Rescaling, Homogenized Addition, and Commensurable Equivalence -/
section RescalingAndEquivalence
variable {X Y : Scheme.{u}}

private lemma pow_mono_idealSheaf {I J : X.IdealSheafData} (h : I ≤ J) (k : ℕ) : I ^ k ≤ J ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact fun U ↦ Ideal.mul_mono (ih U) (h U)

private lemma mul_sup_idealSheaf (D K₁ K₂ : X.IdealSheafData) :
    D * (K₁ ⊔ K₂) = D * K₁ ⊔ D * K₂ := by
  rw [mul_comm D (K₁ ⊔ K₂), (Scheme.IdealSheafData.gc_mul_colon D).l_sup, mul_comm K₁ D,
    mul_comm K₂ D]

private lemma natCast_mul_le_nsmul_enat_iff {k : ℕ} (hk : 0 < k) (b : ℕ) (o : ℕ∞) :
    ((k * b : ℕ) : ℕ∞) ≤ k • o ↔ (b : ℕ∞) ≤ o := by
  by_cases ho : o = ⊤
  · subst ho
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [succ_nsmul, add_top]
    exact ⟨fun _ ↦ le_top, fun _ ↦ le_top⟩
  · obtain ⟨c, rfl⟩ := ENat.ne_top_iff_exists.mp ho
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.cast_le, Nat.cast_le]
    exact mul_le_mul_iff_right₀ hk

/-- Scalar power rescaling `rescalePow (I, μ) k = (I^k, k * μ)` of a marked ideal on `X`
(Włodarczyk 2005, §3.2, Kollár 2007, Lemma 3.63). -/
def rescalePow (M : MarkedIdeal X) (k : ℕ) : MarkedIdeal X := ⟨M.ideal ^ k, k * M.mult⟩

/-- Definitional unfolding of `rescalePow`. -/
theorem rescalePow_def (M : MarkedIdeal X) (k : ℕ) :
    rescalePow M k = ⟨M.ideal ^ k, k * M.mult⟩ := rfl

/-- The underlying ideal sheaf of `rescalePow M k` is `M.ideal ^ k`. -/
@[simp, grind =] theorem rescalePow_ideal (M : MarkedIdeal X) (k : ℕ) :
    (rescalePow M k).ideal = M.ideal ^ k := rfl

/-- The marking multiplicity of `rescalePow M k` is `k * M.mult`. -/
@[simp, grind =] theorem rescalePow_mult (M : MarkedIdeal X) (k : ℕ) :
    (rescalePow M k).mult = k * M.mult := rfl

/-- `rescalePow M k` agrees with the monoid power `M ^ k` in `MarkedIdeal X`. -/
theorem rescalePow_eq_pow (M : MarkedIdeal X) (k : ℕ) : rescalePow M k = M ^ k := rfl

/-- Rescaling a marked ideal by `0` produces the identity marked ideal `1 = (⊤, 0)`. -/
@[simp] theorem rescalePow_zero (M : MarkedIdeal X) : rescalePow M 0 = 1 :=
  MarkedIdeal.ext (by simp [Scheme.IdealSheafData.one_eq_top]) (by simp)

/-- Rescaling a marked ideal by `1` is the identity. -/
@[simp] theorem rescalePow_one (M : MarkedIdeal X) : rescalePow M 1 = M :=
  MarkedIdeal.ext (by simp) (by simp)

/-- Iterated power rescaling multiplies the rescaling exponents. -/
theorem rescalePow_mul (M : MarkedIdeal X) (k l : ℕ) :
    rescalePow (rescalePow M k) l = rescalePow M (l * k) :=
  MarkedIdeal.ext (by simp [mul_comm l k, pow_mul]) (by simp [Nat.mul_assoc])

/-- Pulling back a rescaled marked ideal along `g : Y ⟶ X` commutes with `rescalePow`. -/
@[simp] theorem comap_rescalePow (M : MarkedIdeal X) (k : ℕ) (g : Y ⟶ X) :
    (rescalePow M k).comap g = rescalePow (M.comap g) k :=
  MarkedIdeal.ext (by simp [Scheme.IdealSheafData.comap_pow]) rfl

/-- Multiplicity-homogenized addition `(I, μ) ⊞ (J, ν) := (I^ν ⊔ J^μ, μ * ν)` of marked ideals
(Włodarczyk 2005, §3.2, Kollár 2007, Definition 3.53). -/
def homogAdd (M N : MarkedIdeal X) : MarkedIdeal X :=
  ⟨M.ideal ^ N.mult ⊔ N.ideal ^ M.mult, M.mult * N.mult⟩

/-- Definitional unfolding of `homogAdd`. -/
theorem homogAdd_def (M N : MarkedIdeal X) :
    homogAdd M N = ⟨M.ideal ^ N.mult ⊔ N.ideal ^ M.mult, M.mult * N.mult⟩ := rfl

/-- The underlying ideal sheaf of `homogAdd M N` is `M.ideal ^ N.mult ⊔ N.ideal ^ M.mult`. -/
@[simp, grind =] theorem homogAdd_ideal (M N : MarkedIdeal X) :
    (homogAdd M N).ideal = M.ideal ^ N.mult ⊔ N.ideal ^ M.mult := rfl

/-- The marking multiplicity of `homogAdd M N` is `M.mult * N.mult`. -/
@[simp, grind =] theorem homogAdd_mult (M N : MarkedIdeal X) :
    (homogAdd M N).mult = M.mult * N.mult := rfl

/-- `homogAdd` is commutative on `MarkedIdeal X`. -/
theorem homogAdd_comm (M N : MarkedIdeal X) : homogAdd M N = homogAdd N M :=
  MarkedIdeal.ext (by simp [sup_comm]) (by simp [Nat.mul_comm])

/-- Adding `M` to itself via `homogAdd` equals `rescalePow M M.mult`. -/
theorem homogAdd_self (M : MarkedIdeal X) : homogAdd M M = rescalePow M M.mult :=
  MarkedIdeal.ext (by simp) rfl

/-- Pulling back `homogAdd M N` along `g : Y ⟶ X` commutes with `homogAdd`. -/
@[simp] theorem comap_homogAdd (M N : MarkedIdeal X) (g : Y ⟶ X) :
    (homogAdd M N).comap g = homogAdd (M.comap g) (N.comap g) :=
  MarkedIdeal.ext (by simp [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_pow]) rfl

/-- Two marked ideals `M, N : MarkedIdeal X` are *commensurably equivalent* (`MarkedEquivalent M N`)
if they share a common positive power rescaling `rescalePow M k = rescalePow N l` (`0 < k, l`). -/
def MarkedEquivalent (M N : MarkedIdeal X) : Prop :=
  ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ rescalePow M k = rescalePow N l

/-- Definitional unfolding of `MarkedEquivalent`. -/
theorem markedEquivalent_def (M N : MarkedIdeal X) :
    MarkedEquivalent M N = (∃ k l : ℕ, 0 < k ∧ 0 < l ∧ rescalePow M k = rescalePow N l) := rfl

/-- Characterization of `MarkedEquivalent`. -/
@[grind =] theorem markedEquivalent_iff {M N : MarkedIdeal X} :
    MarkedEquivalent M N ↔ ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ rescalePow M k = rescalePow N l := Iff.rfl

/-- `MarkedEquivalent` is reflexive on `MarkedIdeal X`. -/
theorem MarkedEquivalent.refl (M : MarkedIdeal X) : MarkedEquivalent M M :=
  ⟨1, 1, Nat.one_pos, Nat.one_pos, rfl⟩

/-- `MarkedEquivalent` is symmetric on `MarkedIdeal X`. -/
theorem MarkedEquivalent.symm {M N : MarkedIdeal X} (h : MarkedEquivalent M N) :
    MarkedEquivalent N M :=
  let ⟨k, l, hk, hl, hkl⟩ := h
  ⟨l, k, hl, hk, hkl.symm⟩

/-- `MarkedEquivalent` is transitive on `MarkedIdeal X`. -/
theorem MarkedEquivalent.trans {L M N : MarkedIdeal X}
    (h₁ : MarkedEquivalent L M) (h₂ : MarkedEquivalent M N) : MarkedEquivalent L N := by
  obtain ⟨k₁, l₁, hk₁, hl₁, heq₁⟩ := h₁
  obtain ⟨k₂, l₂, hk₂, hl₂, heq₂⟩ := h₂
  refine ⟨k₂ * k₁, l₁ * l₂, Nat.mul_pos hk₂ hk₁, Nat.mul_pos hl₁ hl₂, ?_⟩
  rw [← rescalePow_mul, heq₁, rescalePow_mul, Nat.mul_comm k₂ l₁, ← rescalePow_mul, heq₂,
    rescalePow_mul]

/-- `MarkedEquivalent` is an equivalence relation on `MarkedIdeal X`. -/
theorem instEquivalenceMarkedEquivalent (X : Scheme.{u}) :
    Equivalence (MarkedEquivalent (X := X)) :=
  ⟨MarkedEquivalent.refl, MarkedEquivalent.symm, MarkedEquivalent.trans⟩

/-- Every marked ideal `M` is equivalent to `rescalePow M k` for `0 < k`. -/
theorem markedEquivalent_rescalePow (M : MarkedIdeal X) {k : ℕ} (hk : 0 < k) :
    MarkedEquivalent M (rescalePow M k) :=
  ⟨k, 1, hk, Nat.one_pos, (rescalePow_one (rescalePow M k)).symm⟩

/-- When `0 < M.mult`, `homogAdd M M` is equivalent to `M`. -/
theorem markedEquivalent_homogAdd_self {M : MarkedIdeal X} (hM : 0 < M.mult) :
    MarkedEquivalent (homogAdd M M) M :=
  homogAdd_self M ▸ (markedEquivalent_rescalePow M hM).symm

/-- `MarkedEquivalent` is preserved by pullback along every scheme morphism `g : Y ⟶ X`. -/
theorem MarkedEquivalent.comap {M N : MarkedIdeal X} (h : MarkedEquivalent M N) (g : Y ⟶ X) :
    MarkedEquivalent (M.comap g) (N.comap g) := by
  obtain ⟨k, l, hk, hl, heq⟩ := h
  exact ⟨k, l, hk, hl, by rw [← comap_rescalePow, heq, comap_rescalePow]⟩

/-- **Mutual weighted power-bound criterion**: for `0 < M.mult` and `0 < N.mult`,
`MarkedEquivalent M N` holds iff `M.ideal` and `N.ideal` satisfy mutual weighted power bounds. -/
theorem markedEquivalent_iff_pow_le {M N : MarkedIdeal X} (hM : 0 < M.mult) (hN : 0 < N.mult) :
    MarkedEquivalent M N ↔
      (∃ m : ℕ, 0 < m ∧ M.ideal ^ (m * N.mult) ≤ N.ideal ^ (m * M.mult)) ∧
        ∃ n : ℕ, 0 < n ∧ N.ideal ^ (n * M.mult) ≤ M.ideal ^ (n * N.mult) := by
  constructor
  · rintro ⟨k, l, hk, _, heq⟩
    have hideal : M.ideal ^ k = N.ideal ^ l := congrArg MarkedIdeal.ideal heq
    have hmult : k * M.mult = l * N.mult := congrArg MarkedIdeal.mult heq
    have hpow : M.ideal ^ (k * N.mult) = N.ideal ^ (k * M.mult) := by
      rw [pow_mul, hideal, ← pow_mul, ← hmult]
    exact ⟨⟨k, hk, hpow.le⟩, ⟨k, hk, hpow.ge⟩⟩
  · rintro ⟨⟨m, hm, hle₁⟩, ⟨n, hn, hle₂⟩⟩
    refine ⟨m * n * N.mult, m * n * M.mult, Nat.mul_pos (Nat.mul_pos hm hn) hN,
      Nat.mul_pos (Nat.mul_pos hm hn) hM, MarkedIdeal.ext ?_ (by
        simp only [rescalePow_mult]
        ring)⟩
    simp only [rescalePow_ideal]
    refine le_antisymm ?_ ?_
    · have hexp₁ : m * N.mult * n = m * n * N.mult := by ring
      have hexp₂ : m * M.mult * n = m * n * M.mult := by ring
      simpa only [← pow_mul, hexp₁, hexp₂] using pow_mono_idealSheaf hle₁ n
    · have hexp₁ : n * M.mult * m = m * n * M.mult := by ring
      have hexp₂ : n * N.mult * m = m * n * N.mult := by ring
      simpa only [← pow_mul, hexp₁, hexp₂] using pow_mono_idealSheaf hle₂ m

/-! ### 2. Stalk Order Rescaling and Singular-Locus Invariance -/

/-- Unconditionally on any scheme `X`, `M.singularLocus ⊆ (rescalePow M k).singularLocus`. -/
theorem singularLocus_subset_rescalePow (M : MarkedIdeal X) (k : ℕ) :
    M.singularLocus ⊆ (rescalePow M k).singularLocus :=
  rescalePow_eq_pow M k ▸ M.singularLocus_subset_pow k

/-- Unconditionally on any scheme `X`, if `rescalePow M k` is resolved then `M` is resolved. -/
theorem isResolved_of_isResolved_rescalePow {M : MarkedIdeal X} {k : ℕ}
    (h : (rescalePow M k).IsResolved) : M.IsResolved :=
  MarkedIdeal.isResolved_iff.mpr <|
    Set.eq_empty_of_subset (singularLocus_subset_rescalePow M k) (MarkedIdeal.isResolved_iff.mp h)

/-- On an **arbitrary** scheme `X` (without regularity or Noetherianity), whenever `M.mult ≤ 1` and
`0 < k`, `(rescalePow M k).singularLocus = M.singularLocus`. -/
theorem singularLocus_rescalePow_of_mult_le_one {M : MarkedIdeal X} (hμ : M.mult ≤ 1)
    {k : ℕ} (hk : 0 < k) : (rescalePow M k).singularLocus = M.singularLocus := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (singularLocus_subset_rescalePow M k)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hμ with h0 | h1
  · rw [MarkedIdeal.mem_singularLocus_iff, h0]
    simp
  · by_contra hxnot
    rw [MarkedIdeal.mem_singularLocus_iff, h1, Nat.cast_one, Order.one_le_iff_ne_zero,
      not_not, Scheme.IdealSheafData.orderAt_def, Ideal.localOrder_eq_zero_iff] at hxnot
    rw [MarkedIdeal.mem_singularLocus_iff, rescalePow_mult, h1, Nat.mul_one, rescalePow_ideal,
      Scheme.IdealSheafData.orderAt_def, Scheme.IdealSheafData.stalkIdeal_pow, hxnot,
      ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top, Ideal.localOrder_top,
      nonpos_iff_eq_zero, Nat.cast_eq_zero] at hx
    omega

/-- At every regular point `x ∈ X.regularLocus`, `(I ^ k).orderAt x = k • I.orderAt x`. -/
theorem orderAt_pow_of_mem_regularLocus (I : X.IdealSheafData) {x : X} (hx : x ∈ X.regularLocus)
    (k : ℕ) : (I ^ k).orderAt x = k • I.orderAt x := by
  have : IsRegularLocalRing (X.presheaf.stalk x) := Scheme.mem_regularLocus.mp hx
  rw [Scheme.IdealSheafData.orderAt_def, Scheme.IdealSheafData.stalkIdeal_pow,
    IsRegularLocalRing.localOrder_pow_all, ← Scheme.IdealSheafData.orderAt_def]

/-- On any scheme `X` and `0 < k`, `rescalePow M k` and `M` have the exact same singular points
inside `X.regularLocus`. -/
theorem singularLocus_rescalePow_inter_regularLocus (M : MarkedIdeal X) {k : ℕ} (hk : 0 < k) :
    (rescalePow M k).singularLocus ∩ X.regularLocus = M.singularLocus ∩ X.regularLocus := by
  ext x
  refine ⟨fun ⟨hx, hreg⟩ ↦ ⟨?_, hreg⟩,
    fun ⟨hx, hreg⟩ ↦ ⟨singularLocus_subset_rescalePow M k hx, hreg⟩⟩
  rwa [MarkedIdeal.mem_singularLocus_iff, rescalePow_mult, rescalePow_ideal,
    orderAt_pow_of_mem_regularLocus M.ideal hreg k, natCast_mul_le_nsmul_enat_iff hk] at hx

/-- On a regular scheme `X`, `(rescalePow M k).singularLocus = M.singularLocus` for all `0 < k`
(Kollár 2007, Lemma 3.63). -/
@[simp] theorem singularLocus_rescalePow [IsRegular X] (M : MarkedIdeal X) {k : ℕ} (hk : 0 < k) :
    (rescalePow M k).singularLocus = M.singularLocus := by
  have h := singularLocus_rescalePow_inter_regularLocus M hk
  rwa [X.regularLocus_eq_univ, Set.inter_univ, Set.inter_univ] at h

/-- On a regular scheme `X`, `rescalePow M k` (`0 < k`) is resolved iff `M` is resolved. -/
theorem isResolved_rescalePow_iff [IsRegular X] (M : MarkedIdeal X) {k : ℕ} (hk : 0 < k) :
    (rescalePow M k).IsResolved ↔ M.IsResolved := by
  rw [MarkedIdeal.isResolved_iff, MarkedIdeal.isResolved_iff, singularLocus_rescalePow M hk]

/-- On a regular scheme `X`, commensurably equivalent marked ideals have equal singular loci. -/
theorem MarkedEquivalent.singularLocus_eq [IsRegular X] {M N : MarkedIdeal X}
    (h : MarkedEquivalent M N) : M.singularLocus = N.singularLocus := by
  obtain ⟨k, l, hk, hl, heq⟩ := h
  rw [← singularLocus_rescalePow M hk, heq, singularLocus_rescalePow N hl]

/-- On a regular scheme `X`, commensurably equivalent marked ideals are simultaneously resolved. -/
theorem MarkedEquivalent.isResolved_iff [IsRegular X] {M N : MarkedIdeal X}
    (h : MarkedEquivalent M N) : M.IsResolved ↔ N.IsResolved := by
  rw [MarkedIdeal.isResolved_iff, MarkedIdeal.isResolved_iff, h.singularLocus_eq]

/-- Unconditionally on any scheme `X`, `M.singularLocus ∩ N.singularLocus ⊆
(homogAdd M N).singularLocus`. -/
theorem inter_singularLocus_subset_homogAdd (M N : MarkedIdeal X) :
    M.singularLocus ∩ N.singularLocus ⊆ (homogAdd M N).singularLocus := by
  intro x ⟨hxM, hxN⟩
  have hM' := singularLocus_subset_rescalePow M N.mult hxM
  have hN' := singularLocus_subset_rescalePow N M.mult hxN
  rw [MarkedIdeal.mem_singularLocus_iff, homogAdd_ideal, homogAdd_mult,
    Scheme.IdealSheafData.orderAt_sup, le_inf_iff]
  rw [MarkedIdeal.mem_singularLocus_iff, rescalePow_ideal, rescalePow_mult,
    Nat.mul_comm N.mult M.mult] at hM'
  rw [MarkedIdeal.mem_singularLocus_iff, rescalePow_ideal, rescalePow_mult] at hN'
  exact ⟨hM', hN'⟩

/-- On a regular scheme `X`, for `0 < M.mult` and `0 < N.mult`,
`(homogAdd M N).singularLocus = M.singularLocus ∩ N.singularLocus` (Włodarczyk 2005, §3.2). -/
theorem singularLocus_homogAdd [IsRegular X] {M N : MarkedIdeal X}
    (hM : 0 < M.mult) (hN : 0 < N.mult) :
    (homogAdd M N).singularLocus = M.singularLocus ∩ N.singularLocus := by
  let A : MarkedIdeal X := ⟨M.ideal ^ N.mult, M.mult * N.mult⟩
  let B : MarkedIdeal X := ⟨N.ideal ^ M.mult, M.mult * N.mult⟩
  have heq : homogAdd M N = A.hadd B := rfl
  have hA : A = rescalePow M N.mult := MarkedIdeal.ext rfl (Nat.mul_comm M.mult N.mult)
  have hB : B = rescalePow N M.mult := rfl
  rw [heq, MarkedIdeal.singularLocus_hadd (M₁ := A) (M₂ := B) rfl, hA,
    singularLocus_rescalePow M hN, hB, singularLocus_rescalePow N hM]

/-! ### 3. Exact Blowup Transform Commutation on Arbitrary Schemes -/

/-- **Colon of a binary supremum under effective Cartier divisibility**: if `D` is effective Cartier
and `A ≤ D`, `B ≤ D`, then `(A ⊔ B).colon D = A.colon D ⊔ B.colon D`. -/
theorem colon_sup_of_isEffectiveCartier {D A B : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) (hA : A ≤ D) (hB : B ≤ D) :
    (A ⊔ B).colon D = A.colon D ⊔ B.colon D := by
  conv_lhs => rw [hD.le_iff_eq_mul_colon.mp hA, hD.le_iff_eq_mul_colon.mp hB, ← mul_sup_idealSheaf]
  exact hD.colon_mul_self_left (A.colon D ⊔ B.colon D)

/-- Under Cartier total-transform divisibility, controlled transforms distribute over `⊔`. -/
theorem controlledTransform_sup_of_totalTransform_le {C I J : X.IdealSheafData} {b : ℕ}
    (hI : C.totalTransform I ≤ C.exceptionalIdealSheaf ^ b)
    (hJ : C.totalTransform J ≤ C.exceptionalIdealSheaf ^ b) :
    C.controlledTransform (I ⊔ J) b =
      C.controlledTransform I b ⊔ C.controlledTransform J b := by
  rw [Scheme.IdealSheafData.controlledTransform_def, Scheme.IdealSheafData.comap_sup,
    ← Scheme.IdealSheafData.totalTransform_def, ← Scheme.IdealSheafData.totalTransform_def,
    colon_sup_of_isEffectiveCartier (C.isEffectiveCartier_exceptionalIdealSheaf_pow b) hI hJ]
  rfl

/-- Under `C.totalTransform I ≤ E_C ^ b`, `C.controlledTransform (I ^ k) (k * b) =
C.controlledTransform I b ^ k` for all `k : ℕ`. -/
theorem controlledTransform_pow_of_totalTransform_le {C I : X.IdealSheafData} {b : ℕ}
    (hI : C.totalTransform I ≤ C.exceptionalIdealSheaf ^ b) (k : ℕ) :
    C.controlledTransform (I ^ k) (k * b) = C.controlledTransform I b ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.zero_mul, pow_zero, Scheme.IdealSheafData.one_eq_top,
      Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.controlledTransform_zero,
      Scheme.IdealSheafData.totalTransform_top]
  | succ k ih =>
    have hIk : C.totalTransform (I ^ k) ≤ C.exceptionalIdealSheaf ^ (k * b) := by
      rw [Scheme.IdealSheafData.totalTransform_pow, Nat.mul_comm k b, pow_mul]
      exact pow_mono_idealSheaf hI k
    rw [pow_succ, Nat.succ_mul, C.controlledTransform_mul_of_totalTransform_le hIk hI, ih, pow_succ]

/-- **Multiplicativity of `markedTransform` under total-transform divisibility**. -/
theorem markedTransform_mul_of_totalTransform_le {M N : MarkedIdeal X} {C : X.IdealSheafData}
    (hM : C.totalTransform M.ideal ≤ C.exceptionalIdealSheaf ^ M.mult)
    (hN : C.totalTransform N.ideal ≤ C.exceptionalIdealSheaf ^ N.mult) :
    (M * N).markedTransform C = M.markedTransform C * N.markedTransform C :=
  MarkedIdeal.ext (C.controlledTransform_mul_of_totalTransform_le hM hN) rfl

/-- **Exact rescaling commutation for `markedTransform`** (Kollár 2007, Proposition 3.64). -/
theorem markedTransform_rescalePow_of_totalTransform_le {M : MarkedIdeal X} {C : X.IdealSheafData}
    (hM : C.totalTransform M.ideal ≤ C.exceptionalIdealSheaf ^ M.mult) (k : ℕ) :
    (rescalePow M k).markedTransform C = rescalePow (M.markedTransform C) k :=
  MarkedIdeal.ext (controlledTransform_pow_of_totalTransform_le hM k) rfl

/-- **Exact same-multiplicity addition commutation for `markedTransform`**. -/
theorem markedTransform_hadd_of_totalTransform_le {M N : MarkedIdeal X} {C : X.IdealSheafData}
    (hμ : M.mult = N.mult)
    (hM : C.totalTransform M.ideal ≤ C.exceptionalIdealSheaf ^ M.mult)
    (hN : C.totalTransform N.ideal ≤ C.exceptionalIdealSheaf ^ N.mult) :
    (M.hadd N).markedTransform C = (M.markedTransform C).hadd (N.markedTransform C) :=
  MarkedIdeal.ext (by
    simp only [MarkedIdeal.markedTransform_ideal, MarkedIdeal.hadd_ideal, MarkedIdeal.hadd_mult]
    rw [controlledTransform_sup_of_totalTransform_le hM (hμ ▸ hN), hμ]) rfl

/-- **Exact homogenized-sum commutation for `markedTransform`** (Włodarczyk 2005, §3.2). -/
theorem markedTransform_homogAdd_of_totalTransform_le {M N : MarkedIdeal X} {C : X.IdealSheafData}
    (hM : C.totalTransform M.ideal ≤ C.exceptionalIdealSheaf ^ M.mult)
    (hN : C.totalTransform N.ideal ≤ C.exceptionalIdealSheaf ^ N.mult) :
    (homogAdd M N).markedTransform C = homogAdd (M.markedTransform C) (N.markedTransform C) := by
  have hMN : C.totalTransform (M.ideal ^ N.mult) ≤
      C.exceptionalIdealSheaf ^ (M.mult * N.mult) := by
    rw [Scheme.IdealSheafData.totalTransform_pow, pow_mul]
    exact pow_mono_idealSheaf hM N.mult
  have hNM : C.totalTransform (N.ideal ^ M.mult) ≤
      C.exceptionalIdealSheaf ^ (M.mult * N.mult) := by
    rw [Scheme.IdealSheafData.totalTransform_pow, Nat.mul_comm M.mult N.mult, pow_mul]
    exact pow_mono_idealSheaf hN M.mult
  refine MarkedIdeal.ext ?_ rfl
  simp only [MarkedIdeal.markedTransform_ideal, homogAdd_ideal, homogAdd_mult,
    MarkedIdeal.markedTransform_mult]
  rw [controlledTransform_sup_of_totalTransform_le hMN hNM, Nat.mul_comm M.mult N.mult,
    controlledTransform_pow_of_totalTransform_le hM N.mult, Nat.mul_comm N.mult M.mult,
    controlledTransform_pow_of_totalTransform_le hN M.mult]

private lemma totalTransform_le_of_isPermissibleCenter {M : MarkedIdeal X} {C : X.IdealSheafData}
    (hC : M.IsPermissibleCenter C) :
    C.totalTransform M.ideal ≤ C.exceptionalIdealSheaf ^ M.mult :=
  (Scheme.IdealSheafData.comap_mono C.blowupToBase hC).trans_eq (C.comap_pow C.blowupToBase M.mult)

/-- Algebraic permissibility is closed under graded multiplication `M * N`. -/
theorem isPermissibleCenter_mul {M N : MarkedIdeal X} {C : X.IdealSheafData}
    (hM : M.IsPermissibleCenter C) (hN : N.IsPermissibleCenter C) :
    (M * N).IsPermissibleCenter C := by
  rw [MarkedIdeal.isPermissibleCenter_iff, MarkedIdeal.mul_ideal, MarkedIdeal.mul_mult, pow_add]
  exact fun U ↦ Ideal.mul_mono (hM U) (hN U)

/-- Algebraic permissibility is preserved under `rescalePow M k`. -/
theorem isPermissibleCenter_rescalePow {M : MarkedIdeal X} {C : X.IdealSheafData}
    (hM : M.IsPermissibleCenter C) (k : ℕ) : (rescalePow M k).IsPermissibleCenter C := by
  rw [MarkedIdeal.isPermissibleCenter_iff, rescalePow_ideal, rescalePow_mult,
    Nat.mul_comm k M.mult, pow_mul]
  exact pow_mono_idealSheaf hM k

/-- Algebraic permissibility is closed under same-multiplicity addition `M.hadd N`. -/
theorem isPermissibleCenter_hadd {M N : MarkedIdeal X} {C : X.IdealSheafData}
    (hμ : M.mult = N.mult) (hM : M.IsPermissibleCenter C) (hN : N.IsPermissibleCenter C) :
    (M.hadd N).IsPermissibleCenter C :=
  sup_le hM (hμ ▸ hN)

/-- Algebraic permissibility is closed under homogenized addition `homogAdd M N`. -/
theorem isPermissibleCenter_homogAdd {M N : MarkedIdeal X} {C : X.IdealSheafData}
    (hM : M.IsPermissibleCenter C) (hN : N.IsPermissibleCenter C) :
    (homogAdd M N).IsPermissibleCenter C := by
  rw [MarkedIdeal.isPermissibleCenter_iff, homogAdd_ideal, homogAdd_mult]
  refine sup_le ?_ ?_
  · rw [pow_mul]
    exact pow_mono_idealSheaf hM N.mult
  · rw [Nat.mul_comm M.mult N.mult, pow_mul]
    exact pow_mono_idealSheaf hN M.mult

/-- Permissible-center specialization of `markedTransform_mul_of_totalTransform_le`. -/
theorem markedTransform_mul_of_isPermissibleCenter {M N : MarkedIdeal X} {C : X.IdealSheafData}
    (hM : M.IsPermissibleCenter C) (hN : N.IsPermissibleCenter C) :
    (M * N).markedTransform C = M.markedTransform C * N.markedTransform C :=
  markedTransform_mul_of_totalTransform_le
    (totalTransform_le_of_isPermissibleCenter hM) (totalTransform_le_of_isPermissibleCenter hN)

/-- Permissible-center specialization of `markedTransform_rescalePow_of_totalTransform_le`. -/
theorem markedTransform_rescalePow_of_isPermissibleCenter {M : MarkedIdeal X}
    {C : X.IdealSheafData} (hM : M.IsPermissibleCenter C) (k : ℕ) :
    (rescalePow M k).markedTransform C = rescalePow (M.markedTransform C) k :=
  markedTransform_rescalePow_of_totalTransform_le (totalTransform_le_of_isPermissibleCenter hM) k

/-- Permissible-center specialization of `markedTransform_hadd_of_totalTransform_le`. -/
theorem markedTransform_hadd_of_isPermissibleCenter {M N : MarkedIdeal X} {C : X.IdealSheafData}
    (hμ : M.mult = N.mult) (hM : M.IsPermissibleCenter C) (hN : N.IsPermissibleCenter C) :
    (M.hadd N).markedTransform C = (M.markedTransform C).hadd (N.markedTransform C) :=
  markedTransform_hadd_of_totalTransform_le hμ
    (totalTransform_le_of_isPermissibleCenter hM) (totalTransform_le_of_isPermissibleCenter hN)

/-- Permissible-center specialization of `markedTransform_homogAdd_of_totalTransform_le`. -/
theorem markedTransform_homogAdd_of_isPermissibleCenter {M N : MarkedIdeal X}
    {C : X.IdealSheafData} (hM : M.IsPermissibleCenter C) (hN : N.IsPermissibleCenter C) :
    (homogAdd M N).markedTransform C = homogAdd (M.markedTransform C) (N.markedTransform C) :=
  markedTransform_homogAdd_of_totalTransform_le
    (totalTransform_le_of_isPermissibleCenter hM) (totalTransform_le_of_isPermissibleCenter hN)

/-- Commensurable equivalence descends to `markedTransform C` under total-transform divisibility. -/
theorem MarkedEquivalent.markedTransform_of_totalTransform_le {M N : MarkedIdeal X}
    {C : X.IdealSheafData} (h : MarkedEquivalent M N)
    (hM : C.totalTransform M.ideal ≤ C.exceptionalIdealSheaf ^ M.mult)
    (hN : C.totalTransform N.ideal ≤ C.exceptionalIdealSheaf ^ N.mult) :
    MarkedEquivalent (M.markedTransform C) (N.markedTransform C) := by
  obtain ⟨k, l, hk, hl, heq⟩ := h
  refine ⟨k, l, hk, hl, ?_⟩
  rw [← markedTransform_rescalePow_of_totalTransform_le hM k, heq,
    markedTransform_rescalePow_of_totalTransform_le hN l]

/-- Commensurable equivalence is preserved under permissible-center blowups. -/
theorem MarkedEquivalent.markedTransform_of_isPermissibleCenter {M N : MarkedIdeal X}
    {C : X.IdealSheafData} (h : MarkedEquivalent M N)
    (hM : M.IsPermissibleCenter C) (hN : N.IsPermissibleCenter C) :
    MarkedEquivalent (M.markedTransform C) (N.markedTransform C) :=
  h.markedTransform_of_totalTransform_le
    (totalTransform_le_of_isPermissibleCenter hM) (totalTransform_le_of_isPermissibleCenter hN)
end RescalingAndEquivalence

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/
section WitnessesAndSharpness

/-- **Arithmetic witness 1 on `Spec (.of ℤ)`**: `⟨(2), 1⟩` and `⟨(4), 2⟩` are commensurably
equivalent (`rescalePow M₁ 2 = M₂`), share singular point `specIntPrimeTwo`, and stay unresolved. -/
theorem markedEquivalent_specInt_two_four :
    let M₁ : MarkedIdeal (Spec (.of ℤ)) := ⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2, 1⟩
    let M₂ : MarkedIdeal (Spec (.of ℤ)) := ⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4, 2⟩
    Nontrivial (Spec (.of ℤ)) ∧ rescalePow M₁ 2 = M₂ ∧ MarkedEquivalent M₁ M₂ ∧
      M₁.singularLocus = M₂.singularLocus ∧ specIntPrimeTwo ∈ (homogAdd M₁ M₂).singularLocus ∧
      ¬ M₂.IsResolved := by
  let M₁ : MarkedIdeal (Spec (.of ℤ)) := ⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2, 1⟩
  let M₂ : MarkedIdeal (Spec (.of ℤ)) := ⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4, 2⟩
  have hres : rescalePow M₁ 2 = M₂ := MarkedIdeal.ext (by
    simp only [rescalePow_ideal, M₁, M₂, sq, Scheme.IdealSheafData.specIntPrincipalIdealSheaf_mul]
    norm_num) rfl
  have heqv : MarkedEquivalent M₁ M₂ := hres ▸ markedEquivalent_rescalePow M₁ (by decide : 0 < 2)
  have hsing : M₁.singularLocus = M₂.singularLocus := heqv.singularLocus_eq
  have hmem₂ : specIntPrimeTwo ∈ M₂.singularLocus := MarkedIdeal.mem_singularLocus_specInt_four_two
  exact ⟨inferInstance, hres, heqv, hsing,
    inter_singularLocus_subset_homogAdd M₁ M₂ ⟨hsing.symm ▸ hmem₂, hmem₂⟩,
    (heqv.isResolved_iff.not).mp MarkedIdeal.not_isResolved_specInt_two_one⟩

/-- **Geometric witness 2 on `𝔸²_ℚ`**: `⟨(X_0), 1⟩` and `⟨(X_0^2), 2⟩` are commensurably equivalent
with equal singular loci and homogenized-sum locus on `Spec (.of (MvPolynomial (Fin 2) ℚ))`. -/
theorem markedEquivalent_affinePlaneRat_axis :
    let M₁ : MarkedIdeal (Spec (.of (MvPolynomial (Fin 2) ℚ))) :=
      ⟨affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0), 1⟩
    let M₂ : MarkedIdeal (Spec (.of (MvPolynomial (Fin 2) ℚ))) :=
      ⟨affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0 ^ 2), 2⟩
    rescalePow M₁ 2 = M₂ ∧ MarkedEquivalent M₁ M₂ ∧ M₁.singularLocus = M₂.singularLocus ∧
      (homogAdd M₁ M₂).singularLocus = M₁.singularLocus := by
  let M₁ : MarkedIdeal (Spec (.of (MvPolynomial (Fin 2) ℚ))) :=
    ⟨affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0), 1⟩
  let M₂ : MarkedIdeal (Spec (.of (MvPolynomial (Fin 2) ℚ))) :=
    ⟨affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0 ^ 2), 2⟩
  have : IsRegular (Spec (.of (MvPolynomial (Fin 2) ℚ))) :=
    isNormalCrossings_coordCross_affinePlaneRat.isRegular
  have hres : rescalePow M₁ 2 = M₂ := MarkedIdeal.ext (by
    simp only [rescalePow_ideal, M₁, M₂, sq, affinePlanePrincipalIdealSheafRat_def,
      ← Scheme.IdealSheafData.ofIdealTop_mul, ← Ideal.map_mul,
      Ideal.span_singleton_mul_span_singleton]) rfl
  have heqv : MarkedEquivalent M₁ M₂ := hres ▸ markedEquivalent_rescalePow M₁ (by decide : 0 < 2)
  have hsing : M₁.singularLocus = M₂.singularLocus := heqv.singularLocus_eq
  have hhom : (homogAdd M₁ M₂).singularLocus = M₁.singularLocus := by
    rw [singularLocus_homogAdd (M := M₁) (N := M₂) (by decide) (by decide), ← hsing, Set.inter_self]
  exact ⟨hres, heqv, hsing, hhom⟩

/-- **Sharpness counterexample 1 (necessity of `[IsRegular X]` for `isResolved_rescalePow_iff`)**:
on `Spec (.of (TrivSqZeroExt ℚ ℚ))`, `M = ⟨(ε), 2⟩` is resolved while `rescalePow M 2` is not. -/
theorem exists_not_isRegular_isResolved_not_isResolved_rescalePow :
    ∃ (X : Scheme.{0}) (M : MarkedIdeal X),
      Nonempty X ∧ ¬ IsRegular X ∧ M.mult = 2 ∧ M.IsResolved ∧ ¬ (rescalePow M 2).IsResolved := by
  let eps : TrivSqZeroExt ℚ ℚ := TrivSqZeroExt.inr 1
  have : Nontrivial (TrivSqZeroExt ℚ ℚ) := TrivSqZeroExt.fst_surjective.nontrivial
  have hq_sq (q : PrimeSpectrum (TrivSqZeroExt ℚ ℚ)) : q.asIdeal ^ 2 = ⊥ := by
    have hle : q.asIdeal ≤ Ideal.span {eps} := fun z hz ↦ by
      have hnu : ¬ IsUnit z := fun hu ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz hu)
      have hfst0 : z.fst = 0 := by
        by_contra hne
        exact hnu (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (IsUnit.mk0 z.fst hne))
      refine Ideal.mem_span_singleton.mpr ⟨TrivSqZeroExt.inl z.snd, ?_⟩
      rw [TrivSqZeroExt.ext_iff]
      simp [eps, hfst0]
    rw [eq_bot_iff, sq]
    refine (Ideal.mul_mono hle hle).trans ?_
    rw [← sq, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    simp [eps, sq]
  let I : (Spec (.of (TrivSqZeroExt ℚ ℚ))).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop
      ((Ideal.span {eps}).map (Scheme.ΓSpecIso (.of (TrivSqZeroExt ℚ ℚ))).inv.hom)
  let M : MarkedIdeal (Spec (.of (TrivSqZeroExt ℚ ℚ))) := ⟨I, 2⟩
  have hord_lt (p : PrimeSpectrum (TrivSqZeroExt ℚ ℚ)) :
      (Ideal.span {eps}).orderAt p < 2 := by
    by_contra hge
    have h2 : ((2 : ℕ) : ℕ∞) ≤ (Ideal.span {eps}).orderAt p := not_lt.mp hge
    rw [Ideal.natCast_le_orderAt_iff, ← Localization.AtPrime.map_eq_maximalIdeal,
      ← Ideal.map_pow, hq_sq p, Ideal.map_bot, Ideal.map_le_iff_le_comap] at h2
    have hmem := h2 (Ideal.mem_span_singleton_self eps)
    rw [Ideal.mem_comap, Ideal.mem_bot] at hmem
    obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl
      (Localization.AtPrime p.asIdeal) eps).mp hmem
    have hufst : (u : TrivSqZeroExt ℚ ℚ).fst ≠ 0 := fun h0 ↦ u.2 (by
      have heq : (u : TrivSqZeroExt ℚ ℚ) =
          TrivSqZeroExt.inr (u : TrivSqZeroExt ℚ ℚ).snd := by
        rw [TrivSqZeroExt.ext_iff]
        simp [h0]
      rw [heq]
      exact p.isPrime.mem_of_pow_mem 2 (by simp [sq]))
    exact hufst (by simpa [eps] using congrArg TrivSqZeroExt.snd hu)
  have hresM : M.IsResolved := by
    rw [MarkedIdeal.isResolved_iff_forall_lt]
    intro x
    let p : PrimeSpectrum (TrivSqZeroExt ℚ ℚ) := x
    change I.orderAt x < 2
    exact (Scheme.IdealSheafData.orderAt_ofIdealTop_map_ΓSpecIso_inv
      (R := .of (TrivSqZeroExt ℚ ℚ)) (Ideal.span {eps}) p).trans_lt (hord_lt p)
  obtain ⟨q₀⟩ := (inferInstance : Nonempty (PrimeSpectrum (TrivSqZeroExt ℚ ℚ)))
  let x₀ : Spec (.of (TrivSqZeroExt ℚ ℚ)) := q₀
  have hnot_res2 : ¬ (rescalePow M 2).IsResolved := by
    rw [MarkedIdeal.isResolved_iff, Set.eq_empty_iff_forall_notMem]
    intro hall
    refine hall x₀ ?_
    rw [MarkedIdeal.mem_singularLocus_iff, rescalePow_mult, rescalePow_ideal]
    have hI2 : I ^ 2 = ⊥ := by
      dsimp only [I]
      rw [sq, ← Scheme.IdealSheafData.ofIdealTop_mul, ← Ideal.map_mul,
        Ideal.span_singleton_mul_span_singleton,
        show eps * eps = 0 by simp [eps], Ideal.span_singleton_zero,
        Ideal.map_bot]
      exact (Scheme.IdealSheafData.ofIdealTop_eq_bot_iff ⊥).mpr rfl
    rw [hI2, Scheme.IdealSheafData.orderAt_bot]
    exact le_top
  have hnot_reg : ¬ IsRegular (Spec (.of (TrivSqZeroExt ℚ ℚ))) := fun _ ↦
    hnot_res2 ((isResolved_rescalePow_iff M (by decide : 0 < 2)).mpr hresM)
  exact ⟨Spec (.of (TrivSqZeroExt ℚ ℚ)), M, ⟨x₀⟩, hnot_reg, rfl, hresM, hnot_res2⟩

/-- **Sharpness counterexample 2 (necessity of Cartier total-transform divisibility)**:
for `M = ⟨(X_0^2 - X_1^3), 2⟩` and `C₁ = ⟨X_1⟩` on `𝔸³_ℚ`, `¬ M.IsPermissibleCenter C₁` and
`¬ (C₁.totalTransform M.ideal ≤ C₁.exceptionalIdealSheaf ^ 2)`. -/
theorem nonPermissible_cusp_x1_not_totalTransform_le :
    let R := CommRingCat.of (MvPolynomial (Fin 3) ℚ)
    let φ := (Scheme.ΓSpecIso R).inv.hom
    let f : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3
    let I : (Spec R).IdealSheafData := Scheme.IdealSheafData.ofIdealTop ((Ideal.span {f}).map φ)
    let C₁ : (Spec R).IdealSheafData :=
      Scheme.IdealSheafData.ofIdealTop ((Ideal.span {MvPolynomial.X (R := ℚ) (1 : Fin 3)}).map φ)
    let M : MarkedIdeal (Spec R) := ⟨I, 2⟩
    ¬ M.IsPermissibleCenter C₁ ∧ ¬ (C₁.totalTransform M.ideal ≤ C₁.exceptionalIdealSheaf ^ 2) := by
  intro R φ f I C₁ M
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  have hnot_perm : ¬ M.IsPermissibleCenter C₁ := by
    intro hperm
    rw [MarkedIdeal.isPermissibleCenter_iff] at hperm
    let Utop : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top (Spec R)⟩
    have htop := hperm Utop
    have hI_top : I.ideal Utop = (Ideal.span {f}).map φ :=
      Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _
    have hC_top : (C₁ ^ 2).ideal Utop =
        (Ideal.span {MvPolynomial.X (R := ℚ) (1 : Fin 3) ^ 2}).map φ := by
      dsimp only [C₁]
      rw [sq, ← Scheme.IdealSheafData.ofIdealTop_mul, ← Ideal.map_mul,
        Ideal.span_singleton_mul_span_singleton, ← sq]
      exact Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _
    rw [hI_top, hC_top] at htop
    have hmem_f := htop (Ideal.mem_map_of_mem φ (Ideal.mem_span_singleton_self f))
    obtain ⟨g, hg, hgf⟩ := (Ideal.mem_map_iff_of_surjective φ e.symm.surjective).mp hmem_f
    rw [e.symm.injective hgf, Ideal.mem_span_singleton] at hg
    obtain ⟨q, hq⟩ := hg
    let ev0 : MvPolynomial (Fin 3) ℚ →+* ℚ :=
      (MvPolynomial.aeval fun i : Fin 3 ↦ if i = 0 then (1 : ℚ) else 0).toRingHom
    have hev := congrArg ev0 hq
    simp [ev0, f] at hev
  have hC1_span : C₁ = Scheme.IdealSheafData.ofIdealTop (Ideal.span {φ (MvPolynomial.X 1)}) := by
    dsimp only [C₁]
    rw [Ideal.map_span, Set.image_singleton]
  have hCart : C₁.IsEffectiveCartier := by
    rw [hC1_span]
    refine Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_singleton _ fun U ↦
      (isAffineOpen_top (Spec R)).isSMulRegular_map le_top ?_
    exact (TauCeti.isSMulRegular_map_iff e (φ (MvPolynomial.X 1))).mp
      ((e.apply_symm_apply (MvPolynomial.X (1 : Fin 3))).symm ▸
        IsSMulRegular.of_ne_zero (MvPolynomial.X_ne_zero 1))
  have hiso : IsIso C₁.blowupToBase := C₁.isIso_blowupToBase_iff.mpr hCart
  refine ⟨hnot_perm, fun htot ↦ hnot_perm ?_⟩
  rw [MarkedIdeal.isPermissibleCenter_iff]
  rw [Scheme.IdealSheafData.totalTransform_def, Scheme.IdealSheafData.exceptionalIdealSheaf_def,
    ← Scheme.IdealSheafData.comap_pow] at htot
  simpa only [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id,
    Scheme.IdealSheafData.comap_id] using
    Scheme.IdealSheafData.comap_mono (inv C₁.blowupToBase) htot

end WitnessesAndSharpness
end AlgebraicGeometry.MaximalContactBlowup.MarkedRescaling

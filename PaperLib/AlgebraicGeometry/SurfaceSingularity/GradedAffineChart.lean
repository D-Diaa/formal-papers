module

public import PaperLib.AlgebraicGeometry.SurfaceSingularity.GradedFunctionField
public import Mathlib.RingTheory.DedekindDomain.Basic

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.GradedAlgebra.FiniteType
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Affine Dedekind Charts of Graded Normal Surface Domains

Given a finite-type normal `ℕ`-graded domain `A = ⨁_{ℓ ≥ 0} 𝒜_ℓ` of Krull dimension `2` over a
field `k` with `𝒜 0 = span k {1}` and effective grading, together with a nonzero positive-degree
homogeneous element `x₀ ∈ 𝒜 d₀` (`d₀ > 0`), this module studies the degree-zero affine chart
`B₀ = (A[x₀⁻¹])₀ ⊂ degreeZeroField 𝒜`.

It shows that `B₀` is a finite-type integrally closed `k`-domain of Krull dimension `1` with
fraction field `K₀` — hence a Dedekind domain — and proves the prime-lifting theorem: every
nonzero prime ideal `𝔮₀ ⊂ B₀` lifts to a homogeneous height-one prime ideal `𝔭 ⊂ A` not
containing `x₀` such that `a ∈ 𝔭 ↔ a / x₀^m ∈ 𝔮₀` for all `a ∈ 𝒜 (m * d₀)`.

## Main declarations

* `AlgebraicGeometry.GradedSurfaceCurve.degreeZeroAwaySubalgebra`: the affine chart subalgebra
  `B₀ = (A[x₀⁻¹])₀ ⊆ degreeZeroField 𝒜`.
* `AlgebraicGeometry.GradedSurfaceCurve.mem_degreeZeroAwaySubalgebra_iff`: membership
  characterization in `B₀`.
* `AlgebraicGeometry.GradedSurfaceCurve.isFractionRing_degreeZeroAwaySubalgebra`: `Frac(B₀) = K₀`.
* `AlgebraicGeometry.GradedSurfaceCurve.finiteType_degreeZeroAwaySubalgebra`: `B₀` is of finite
  type over `k`.
* `AlgebraicGeometry.GradedSurfaceCurve.isIntegrallyClosed_degreeZeroAwaySubalgebra`: `B₀` is
  integrally closed.
* `AlgebraicGeometry.GradedSurfaceCurve.ringKrullDim_degreeZeroAwaySubalgebra`,
  `AlgebraicGeometry.GradedSurfaceCurve.isDedekindDomain_degreeZeroAwaySubalgebra`: `B₀` is a
  Dedekind domain of Krull dimension `1`.
* `AlgebraicGeometry.GradedSurfaceCurve.exists_homHeightOnePrime_over_prime`: lifting any nonzero
  prime ideal of `B₀` to a homogeneous height-one prime ideal `𝔭` of `A` missing `x₀`.
-/

@[expose] public section

open DirectSum Ideal

open scoped nonZeroDivisors

namespace AlgebraicGeometry.GradedSurfaceCurve

noncomputable section

universe u v

section SmallHelpers

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]

private lemma adjoin_k_eq_top_of_adjoin_gradeZero_eq_top (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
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

private lemma mvPolynomial_aeval_surjective (t : Finset A)
    (ht : Algebra.adjoin k (t : Set A) = ⊤) :
    Function.Surjective (MvPolynomial.aeval (R := k) (Subtype.val : ↥t → A)) := by
  let φ := MvPolynomial.aeval (R := k) (Subtype.val : ↥t → A)
  intro a
  have ha : a ∈ Algebra.adjoin k (t : Set A) := ht ▸ trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
  · intro x hx
    exact ⟨MvPolynomial.X ⟨x, hx⟩, by simp⟩
  · intro r
    exact ⟨MvPolynomial.C r, by simp⟩
  · rintro _ _ _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
    exact ⟨p₁ + p₂, map_add φ p₁ p₂⟩
  · rintro _ _ _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
    exact ⟨p₁ * p₂, map_mul φ p₁ p₂⟩

private lemma eq_zero_of_mem_grade_zero_of_mem_ideal (𝒜 : ℕ → Submodule k A)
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

private lemma le_irrelevantIdeal_of_isHomogeneous (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (hzero : 𝒜 0 = Submodule.span k {(1 : A)}) {𝔭 : Ideal A} (hhom : 𝔭.IsHomogeneous 𝒜)
    (hne : 𝔭 ≠ ⊤) : 𝔭 ≤ irrelevantIdeal 𝒜 := by
  classical
  intro z hz
  rw [← sum_support_decompose 𝒜 z]
  refine Ideal.sum_mem _ fun d _ ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 := eq_zero_of_mem_grade_zero_of_mem_ideal 𝒜 hzero hne (decompose 𝒜 z 0).2 (hhom 0 hz)
    rw [h0]
    exact (irrelevantIdeal 𝒜).zero_mem
  · rw [irrelevantIdeal_def]
    exact Ideal.subset_span ⟨d, hd, (decompose 𝒜 z d).2⟩

private lemma transcendental_mul_pow_of_transcendental {F E : Type*} [Field F] [Field E]
    [Algebra F E] {T : E} (hT : Transcendental F T) {c : F} (hc : c ≠ 0) {d : ℕ} (hd : 0 < d) :
    Transcendental F (algebraMap F E c * T ^ d) := by
  intro halg
  have hTd : IsAlgebraic F (T ^ d) := by
    have heq : T ^ d = algebraMap F E c⁻¹ * (algebraMap F E c * T ^ d) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [heq]
    exact (isAlgebraic_algebraMap _).mul halg
  obtain ⟨q, hq0, hqe⟩ := hTd
  apply hT
  refine ⟨q.comp (Polynomial.X ^ d), ?_, ?_⟩
  · intro hcomp
    rcases eq_or_ne q.natDegree 0 with hdeg0 | hdeg_pos
    · have hqc : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : q.coeff 0 ≠ 0 := fun h ↦ hq0 (by rwa [h, map_zero] at hqc)
      rw [hqc, Polynomial.C_comp] at hcomp
      exact hc0 (Polynomial.C_eq_zero.mp hcomp)
    · have hdeg : (q.comp (Polynomial.X ^ d)).natDegree = q.natDegree * d := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
      rw [hcomp, Polynomial.natDegree_zero] at hdeg
      exact hdeg_pos ((Nat.mul_eq_zero.mp hdeg.symm).resolve_right hd.ne')
  · change Polynomial.aeval T (q.comp (Polynomial.X ^ d)) = 0
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
    exact hqe

end SmallHelpers

section AffineChart

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
variable (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

private lemma algebraMap_frac_ne_zero {x : A} (hx : x ≠ 0) :
    algebraMap A (FractionRing A) x ≠ 0 :=
  mt (FaithfulSMul.algebraMap_eq_zero_iff A (FractionRing A)).mp hx

omit [IsDomain A] in
private lemma pow_mem_graded_mul {d : ℕ} {x : A} (hx : x ∈ 𝒜 d) (m : ℕ) :
    x ^ m ∈ 𝒜 (m * d) := by
  simpa only [smul_eq_mul] using SetLike.pow_mem_graded m hx

omit [IsDomain A] in
private lemma pow_mem_graded_mul' {d : ℕ} {x : A} (hx : x ∈ 𝒜 d) (m : ℕ) :
    x ^ m ∈ 𝒜 (d * m) := by
  rw [mul_comm]
  exact pow_mem_graded_mul 𝒜 hx m

/-- The affine chart subalgebra `B₀ = (A[x₀⁻¹])₀ ⊆ degreeZeroField 𝒜` determined by a nonzero
homogeneous element `x₀ ∈ 𝒜 d₀`. -/
def degreeZeroAwaySubalgebra {d₀ : ℕ} {x₀ : A} (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0) :
    Subalgebra k (degreeZeroField 𝒜) where
  carrier := {z : degreeZeroField 𝒜 | ∃ (m : ℕ) (a : A), a ∈ 𝒜 (m * d₀) ∧
    (z : FractionRing A) =
      algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) (x₀ ^ m)}
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  one_mem' := ⟨0, 1, by simpa using SetLike.one_mem_graded 𝒜, by simp⟩
  add_mem' := by
    rintro x y ⟨m, a, ha, hx⟩ ⟨n, b, hb, hy⟩
    have hx₀K : algebraMap A (FractionRing A) x₀ ≠ 0 := algebraMap_frac_ne_zero hx₀_ne
    have hdeg : a * x₀ ^ n + b * x₀ ^ m ∈ 𝒜 ((m + n) * d₀) := by
      have h1 : m * d₀ + n * d₀ = (m + n) * d₀ := by ring
      have h2 : n * d₀ + m * d₀ = (m + n) * d₀ := by ring
      exact add_mem
        (h1 ▸ SetLike.mul_mem_graded ha (pow_mem_graded_mul 𝒜 hx₀ n))
        (h2 ▸ SetLike.mul_mem_graded hb (pow_mem_graded_mul 𝒜 hx₀ m))
    refine ⟨m + n, a * x₀ ^ n + b * x₀ ^ m, hdeg, ?_⟩
    change (x : FractionRing A) + (y : FractionRing A) = _
    rw [hx, hy]
    simp only [map_add, map_mul, map_pow]
    field_simp [hx₀K]
    rw [pow_add]
    ring
  mul_mem' := by
    rintro x y ⟨m, a, ha, hx⟩ ⟨n, b, hb, hy⟩
    have hdeg : a * b ∈ 𝒜 ((m + n) * d₀) := by
      rw [add_mul]
      exact SetLike.mul_mem_graded ha hb
    refine ⟨m + n, a * b, hdeg, ?_⟩
    change (x : FractionRing A) * (y : FractionRing A) = _
    rw [hx, hy]
    simp only [map_mul, map_pow, pow_add]
    ring
  algebraMap_mem' r :=
    ⟨0, algebraMap k A r, by simpa using SetLike.algebraMap_mem_graded 𝒜 r, by
      simp [IsScalarTower.algebraMap_apply k A (FractionRing A)]⟩

/-- Membership characterization for `degreeZeroAwaySubalgebra`. -/
@[simp]
theorem mem_degreeZeroAwaySubalgebra_iff {d₀ : ℕ} {x₀ : A} (hx₀ : x₀ ∈ 𝒜 d₀)
    (hx₀_ne : x₀ ≠ 0) (z : degreeZeroField 𝒜) :
    z ∈ degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne ↔
      ∃ (m : ℕ) (a : A), a ∈ 𝒜 (m * d₀) ∧
        (z : FractionRing A) =
          algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) (x₀ ^ m) :=
  Iff.rfl

private def mkChartEl {d₀ : ℕ} {x₀ : A} (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0)
    (m : ℕ) {a : A} (ha : a ∈ 𝒜 (m * d₀)) :
    degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne :=
  ⟨⟨algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) (x₀ ^ m),
      (mem_degreeZeroField_iff 𝒜 _).mpr
        ⟨m * d₀, a, x₀ ^ m, ha, pow_mem_graded_mul 𝒜 hx₀ m, pow_ne_zero m hx₀_ne, rfl⟩⟩,
    ⟨m, a, ha, rfl⟩⟩

/-- When `d₀ > 0`, `degreeZeroField 𝒜` is the fraction field of `degreeZeroAwaySubalgebra`. -/
theorem isFractionRing_degreeZeroAwaySubalgebra {d₀ : ℕ} (hd₀ : 0 < d₀) {x₀ : A}
    (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0) :
    IsFractionRing (degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne) (degreeZeroField 𝒜) := by
  refine IsFractionRing.of_field _ (degreeZeroField 𝒜) fun z ↦ ?_
  obtain ⟨n, a, b, ha, hb, hb0, hz⟩ := (mem_degreeZeroField_iff 𝒜 z.1).mp z.2
  have ha_mem : a * b ^ (d₀ - 1) ∈ 𝒜 (n * d₀) := by
    have hdeg : n + (d₀ - 1) * n = n * d₀ := by
      cases d₀ with
      | zero => omega
      | succ d' => simp; ring
    rw [← hdeg]
    exact SetLike.mul_mem_graded ha (pow_mem_graded_mul 𝒜 hb (d₀ - 1))
  have hb_mem : b ^ d₀ ∈ 𝒜 (n * d₀) := pow_mem_graded_mul' 𝒜 hb d₀
  refine ⟨mkChartEl 𝒜 hx₀ hx₀_ne n ha_mem, mkChartEl 𝒜 hx₀ hx₀_ne n hb_mem, Subtype.ext ?_⟩
  change z.1 =
    (algebraMap A (FractionRing A) (a * b ^ (d₀ - 1)) /
        algebraMap A (FractionRing A) (x₀ ^ n)) /
      (algebraMap A (FractionRing A) (b ^ d₀) / algebraMap A (FractionRing A) (x₀ ^ n))
  rw [hz]
  have hbK : algebraMap A (FractionRing A) b ≠ 0 := algebraMap_frac_ne_zero hb0
  have hsplit : (algebraMap A (FractionRing A) b) ^ d₀ =
      algebraMap A (FractionRing A) b * (algebraMap A (FractionRing A) b) ^ (d₀ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd₀, pow_add, pow_one, mul_comm]
  simp only [map_mul, map_pow]
  rw [hsplit]
  field_simp [hbK, algebraMap_frac_ne_zero hx₀_ne]

/-- When `A` is of finite type over `k`, `𝒜 0 = span k {1}`, and `d₀ > 0`, the affine chart
`degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne` is a finitely generated `k`-algebra. -/
theorem finiteType_degreeZeroAwaySubalgebra [Algebra.FiniteType k A]
    (hzero : 𝒜 0 = Submodule.span k {(1 : A)}) {d₀ : ℕ} (hd₀ : 0 < d₀) {x₀ : A}
    (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0) :
    Algebra.FiniteType k (degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne) := by
  classical
  let B₀ := degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne
  let : Algebra.FiniteType (𝒜 0) A := TauCeti.GradedAlgebra.finiteType_gradeZero_left 𝒜
  obtain ⟨s, hs_gen, hs_deg⟩ :=
    TauCeti.GradedAlgebra.exists_finset_adjoin_eq_top_and_mem_grade_ne_zero 𝒜
  let t : Finset A := s.filter (· ≠ 0)
  have ht_spec : ∀ x : ↥t, ∃ d : ℕ, 0 < d ∧ x.1 ∈ 𝒜 d := fun ⟨x, hx⟩ ↦ by
    obtain ⟨n, hn, hmem⟩ := hs_deg x (Finset.mem_filter.mp hx).1
    exact ⟨n, Nat.pos_of_ne_zero hn, hmem⟩
  let d : ↥t → ℕ := fun x ↦ (ht_spec x).choose
  have hd_mem : ∀ x : ↥t, x.1 ∈ 𝒜 (d x) := fun x ↦ (ht_spec x).choose_spec.2
  have ht_adjoin : Algebra.adjoin k (t : Set A) = ⊤ :=
    adjoin_k_eq_top_of_adjoin_gradeZero_eq_top 𝒜 hzero hs_gen fun y hy ↦ by
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · exact Or.inr (Finset.mem_filter.mpr ⟨hy, hy0⟩)
  let genA : ↥t → B₀ := fun x ↦
    mkChartEl 𝒜 hx₀ hx₀_ne (d x) (pow_mem_graded_mul' 𝒜 (hd_mem x) d₀)
  let remSet : Finset (↥t → Fin d₀) :=
    Finset.univ.filter fun r : ↥t → Fin d₀ ↦ d₀ ∣ ∑ x : ↥t, (r x : ℕ) * d x
  let genR : remSet → B₀ := fun r ↦
    let D : ℕ := ∑ x : ↥t, (r.1 x : ℕ) * d x
    have hdiv : d₀ ∣ D := (Finset.mem_filter.mp r.2).2
    have hprod : (∏ x : ↥t, x.1 ^ (r.1 x : ℕ)) ∈ 𝒜 ((D / d₀) * d₀) := by
      rw [Nat.div_mul_cancel hdiv]
      exact SetLike.prod_mem_graded 𝒜 (fun x ↦ (r.1 x : ℕ) * d x)
        (fun x ↦ x.1 ^ (r.1 x : ℕ)) fun x _ ↦ pow_mem_graded_mul 𝒜 (hd_mem x) (r.1 x : ℕ)
    mkChartEl 𝒜 hx₀ hx₀_ne (D / d₀) hprod
  let G : Finset B₀ := (Finset.univ.image genA) ∪ (Finset.univ.image genR)
  refine ⟨⟨G, eq_top_iff.mpr fun b _ ↦ ?_⟩⟩
  rcases b with ⟨z, hz_mem⟩
  obtain ⟨m, a, ha, hz⟩ := (mem_degreeZeroAwaySubalgebra_iff 𝒜 hx₀ hx₀_ne z).mp hz_mem
  obtain ⟨p, hp⟩ := mvPolynomial_aeval_surjective t ht_adjoin a
  have ha_sum : a = ∑ s ∈ p.support,
      if (∑ x : ↥t, s x * d x) = m * d₀ then
        (p.coeff s) • ∏ x : ↥t, x.1 ^ (s x)
      else 0 := by
    have hp_eq : a = ∑ s ∈ p.support, (p.coeff s) • ∏ x : ↥t, x.1 ^ (s x) := by
      conv_lhs => rw [← hp, p.as_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
    have hdec := congrArg (fun w ↦ (decompose 𝒜 w (m * d₀) : A)) hp_eq
    rw [decompose_of_mem_same 𝒜 ha, decompose_sum, DFinsupp.finsetSum_apply,
      Submodule.coe_sum] at hdec
    rw [hdec]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs_mem : (p.coeff s) • ∏ x : ↥t, x.1 ^ (s x) ∈ 𝒜 (∑ x : ↥t, s x * d x) :=
      Submodule.smul_mem _ _ (SetLike.prod_mem_graded 𝒜 (fun x ↦ s x * d x)
        (fun x ↦ x.1 ^ (s x)) fun x _ ↦ pow_mem_graded_mul 𝒜 (hd_mem x) (s x))
    by_cases hdeg : (∑ x : ↥t, s x * d x) = m * d₀
    · rw [ite_eq_left hdeg, ← hdeg, decompose_of_mem_same 𝒜 hs_mem]
    · rw [ite_eq_right hdeg, decompose_of_mem_ne 𝒜 hs_mem hdeg]
  have hrem_div : ∀ (s : ↥t →₀ ℕ), (∑ x : ↥t, s x * d x) = m * d₀ →
      d₀ ∣ ∑ x : ↥t, ((s x % d₀) : ℕ) * d x := fun s hdeg ↦ by
    have hdecomp : ∑ x : ↥t, s x * d x =
        d₀ * (∑ x : ↥t, (s x / d₀) * d x) + ∑ x : ↥t, (s x % d₀) * d x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      conv_lhs => rw [← Nat.div_add_mod (s x) d₀]
      ring
    refine ⟨m - ∑ x : ↥t, (s x / d₀) * d x, ?_⟩
    rw [Nat.mul_sub_left_distrib, mul_comm d₀ m]
    omega
  have hz_sum : (⟨z, hz_mem⟩ : B₀) = ∑ s ∈ p.support,
      if hdeg : (∑ x : ↥t, s x * d x) = m * d₀ then
        let r : ↥t → Fin d₀ := fun x ↦ ⟨s x % d₀, Nat.mod_lt _ hd₀⟩
        (p.coeff s) • ((∏ x : ↥t, (genA x) ^ (s x / d₀)) *
          genR ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem_div s hdeg⟩⟩)
      else 0 := by
    apply Subtype.ext
    apply Subtype.ext
    let φ : B₀ →ₐ[k] FractionRing A := (degreeZeroField 𝒜).val.comp B₀.val
    change (z : FractionRing A) = φ (∑ s ∈ p.support, _)
    rw [hz, ha_sum, map_sum, div_eq_mul_inv, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hdeg : (∑ x : ↥t, s x * d x) = m * d₀
    · rw [dite_eq_left hdeg, ite_eq_left hdeg, ← div_eq_mul_inv]
      conv_rhs =>
        rw [map_smul, Algebra.smul_def, map_mul, map_prod]
        simp only [map_pow]
      let r : ↥t → Fin d₀ := fun x ↦ ⟨s x % d₀, Nat.mod_lt _ hd₀⟩
      have hr_div := hrem_div s hdeg
      set qsum : ℕ := ∑ x : ↥t, (s x / d₀) * d x
      set rdiv : ℕ := (∑ x : ↥t, (r x : ℕ) * d x) / d₀
      have hm_eq : m = qsum + rdiv := by
        have hD : ∑ x : ↥t, (r x : ℕ) * d x = rdiv * d₀ := (Nat.div_mul_cancel hr_div).symm
        have htot : m * d₀ = qsum * d₀ + rdiv * d₀ := by
          rw [← hD, ← hdeg, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          conv_lhs => rw [← Nat.div_add_mod (s x) d₀]
          change (d₀ * (s x / d₀) + (r x : ℕ)) * d x = _
          ring
        nlinarith
      have hsmul_num : algebraMap A (FractionRing A) ((p.coeff s) • ∏ x : ↥t, x.1 ^ (s x)) =
          algebraMap k (FractionRing A) (p.coeff s) *
            ∏ x : ↥t, (algebraMap A (FractionRing A) x.1) ^ (s x) := by
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k A (FractionRing A),
          map_prod]
        simp only [map_pow]
      have hx₀_split : algebraMap A (FractionRing A) (x₀ ^ m) =
          (∏ x : ↥t, (algebraMap A (FractionRing A) (x₀ ^ d x)) ^ (s x / d₀)) *
            algebraMap A (FractionRing A) (x₀ ^ rdiv) := by
        rw [hm_eq]
        dsimp only [qsum]
        have hcomm : (∑ x : ↥t, (s x / d₀) * d x) = ∑ x : ↥t, d x * (s x / d₀) :=
          Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
        rw [hcomm]
        simp only [map_pow, ← pow_mul, Finset.prod_pow_eq_pow_sum, ← pow_add]
      have hprod_split : ∏ x : ↥t, (algebraMap A (FractionRing A) x.1) ^ (s x) =
          (∏ x : ↥t, ((algebraMap A (FractionRing A) x.1) ^ d₀) ^ (s x / d₀)) *
            (∏ x : ↥t, (algebraMap A (FractionRing A) x.1) ^ (r x : ℕ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        rw [← pow_mul, ← pow_add, Nat.div_add_mod (s x) d₀]
      change algebraMap A (FractionRing A) ((p.coeff s) • ∏ x : ↥t, x.1 ^ (s x)) /
          algebraMap A (FractionRing A) (x₀ ^ m) =
        algebraMap k (FractionRing A) (p.coeff s) *
          ((∏ x : ↥t, (algebraMap A (FractionRing A) (x.1 ^ d₀) /
              algebraMap A (FractionRing A) (x₀ ^ d x)) ^ (s x / d₀)) *
            (algebraMap A (FractionRing A) (∏ x : ↥t, x.1 ^ (r x : ℕ)) /
              algebraMap A (FractionRing A) (x₀ ^ rdiv)))
      rw [hsmul_num, hx₀_split, hprod_split, map_prod]
      simp only [map_pow, div_pow, Finset.prod_div_distrib]
      have hden1 : (∏ x : ↥t, (algebraMap A (FractionRing A) x₀ ^ d x) ^ (s x / d₀)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun x _ ↦
          pow_ne_zero _ (pow_ne_zero _ (algebraMap_frac_ne_zero hx₀_ne))
      have hden2 : algebraMap A (FractionRing A) x₀ ^ rdiv ≠ 0 :=
        pow_ne_zero _ (algebraMap_frac_ne_zero hx₀_ne)
      field_simp [hden1, hden2]
    · rw [dite_eq_right hdeg, ite_eq_right hdeg, map_zero, zero_mul, map_zero]
  rw [hz_sum]
  refine Subalgebra.sum_mem _ fun s _ ↦ ?_
  by_cases hdeg : (∑ x : ↥t, s x * d x) = m * d₀
  · rw [dite_eq_left hdeg]
    refine Subalgebra.smul_mem _ (Subalgebra.mul_mem _ ?_ ?_) _
    · refine Finset.prod_induction _ _ (fun _ _ ha hb ↦ Subalgebra.mul_mem _ ha hb)
        (Subalgebra.one_mem _) fun x _ ↦ Subalgebra.pow_mem _ ?_ _
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
    · exact Algebra.subset_adjoin (Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  · rw [dite_eq_right hdeg]
    exact Subalgebra.zero_mem _

private def awayToFrac {x₀ : A} (hx₀_ne : x₀ ≠ 0) :
    Localization.Away x₀ →+* FractionRing A :=
  IsLocalization.Away.lift x₀ (IsUnit.mk0 _ (algebraMap_frac_ne_zero hx₀_ne))

private lemma awayToFrac_algebraMap {x₀ : A} (hx₀_ne : x₀ ≠ 0) (a : A) :
    awayToFrac (A := A) hx₀_ne (algebraMap A (Localization.Away x₀) a) =
      algebraMap A (FractionRing A) a :=
  IsLocalization.Away.lift_eq x₀ _ a

private lemma awayToFrac_injective {x₀ : A} (hx₀_ne : x₀ ≠ 0) :
    Function.Injective (awayToFrac (A := A) hx₀_ne) := by
  intro w₁ w₂ hweq
  rw [← sub_eq_zero] at hweq ⊢
  rw [← map_sub] at hweq
  obtain ⟨m, a, hw⟩ := IsLocalization.Away.surj x₀ (w₁ - w₂)
  have ha0 : algebraMap A (FractionRing A) a = 0 := by
    have hmap := congrArg (awayToFrac (A := A) hx₀_ne) hw
    rw [map_mul, map_pow, awayToFrac_algebraMap, awayToFrac_algebraMap, hweq, zero_mul] at hmap
    exact hmap.symm
  have ha : a = 0 := (FaithfulSMul.algebraMap_eq_zero_iff A (FractionRing A)).mp ha0
  rw [ha, map_zero] at hw
  calc w₁ - w₂
      = (w₁ - w₂) * (algebraMap A (Localization.Away x₀) x₀ *
          IsLocalization.Away.invSelf x₀) ^ m := by
        rw [IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    _ = ((w₁ - w₂) * algebraMap A (Localization.Away x₀) x₀ ^ m) *
          (IsLocalization.Away.invSelf x₀) ^ m := by rw [mul_pow, mul_assoc]
    _ = 0 := by rw [hw, zero_mul]

private lemma awayToFrac_invSelf {x₀ : A} (hx₀_ne : x₀ ≠ 0) :
    awayToFrac (A := A) hx₀_ne (IsLocalization.Away.invSelf x₀) =
      (algebraMap A (FractionRing A) x₀)⁻¹ := by
  apply mul_left_cancel₀ (algebraMap_frac_ne_zero hx₀_ne)
  calc algebraMap A (FractionRing A) x₀ *
        awayToFrac (A := A) hx₀_ne (IsLocalization.Away.invSelf x₀)
      = awayToFrac (A := A) hx₀_ne (algebraMap A (Localization.Away x₀) x₀) *
          awayToFrac (A := A) hx₀_ne (IsLocalization.Away.invSelf x₀) := by
        rw [awayToFrac_algebraMap]
    _ = awayToFrac (A := A) hx₀_ne
          (algebraMap A (Localization.Away x₀) x₀ * IsLocalization.Away.invSelf x₀) :=
        (map_mul _ _ _).symm
    _ = 1 := by rw [IsLocalization.Away.mul_invSelf, map_one]
    _ = algebraMap A (FractionRing A) x₀ * (algebraMap A (FractionRing A) x₀)⁻¹ :=
        (mul_inv_cancel₀ (algebraMap_frac_ne_zero hx₀_ne)).symm

private lemma degreeZeroAwaySubalgebra_subset_range_awayToFrac {d₀ : ℕ} {x₀ : A}
    (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0)
    (b : degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne) :
    (b : FractionRing A) ∈ (awayToFrac (A := A) hx₀_ne).range := by
  rcases b with ⟨z, hz_mem⟩
  obtain ⟨m, a, _, hz⟩ := (mem_degreeZeroAwaySubalgebra_iff 𝒜 hx₀ hx₀_ne z).mp hz_mem
  refine ⟨algebraMap A (Localization.Away x₀) a * (IsLocalization.Away.invSelf x₀) ^ m, ?_⟩
  change awayToFrac (A := A) hx₀_ne _ = (z : FractionRing A)
  rw [map_mul, map_pow, awayToFrac_algebraMap, awayToFrac_invSelf hx₀_ne, hz, map_pow,
    div_eq_mul_inv, inv_pow]

private def chartToAway {d₀ : ℕ} {x₀ : A} (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0) :
    degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne →+* Localization.Away x₀ :=
  let f_loc := awayToFrac (A := A) hx₀_ne
  let e_loc : Localization.Away x₀ ≃+* f_loc.range :=
    RingEquiv.ofBijective f_loc.rangeRestrict
      ⟨fun _ _ h ↦ awayToFrac_injective hx₀_ne (congrArg Subtype.val h),
        f_loc.rangeRestrict_surjective⟩
  let K₀ := degreeZeroField 𝒜
  let B₀ := degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne
  e_loc.symm.toRingHom.comp
    (RingHom.codRestrict (K₀.val.toRingHom.comp B₀.val.toRingHom) f_loc.range
      (degreeZeroAwaySubalgebra_subset_range_awayToFrac 𝒜 hx₀ hx₀_ne))

private lemma awayToFrac_chartToAway {d₀ : ℕ} {x₀ : A} (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0)
    (b : degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne) :
    awayToFrac (A := A) hx₀_ne (chartToAway 𝒜 hx₀ hx₀_ne b) = (b : FractionRing A) := by
  let f_loc := awayToFrac (A := A) hx₀_ne
  let e_loc : Localization.Away x₀ ≃+* f_loc.range :=
    RingEquiv.ofBijective f_loc.rangeRestrict
      ⟨fun _ _ h ↦ awayToFrac_injective hx₀_ne (congrArg Subtype.val h),
        f_loc.rangeRestrict_surjective⟩
  change (e_loc (e_loc.symm _) : FractionRing A) = _
  rw [e_loc.apply_symm_apply]
  rfl

private lemma exists_div_of_isIntegral_away [IsIntegrallyClosed A] {d₀ : ℕ} {x₀ : A}
    (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0) {z : degreeZeroField 𝒜}
    (hz : IsIntegral (degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne) z) :
    ∃ (m : ℕ) (c : A),
      (z : FractionRing A) =
        algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) (x₀ ^ m) := by
  let A_loc := Localization.Away x₀
  let : Algebra A_loc (FractionRing A) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe A_loc (FractionRing A)
      (Submonoid.powers x₀) A⁰ (powers_le_nonZeroDivisors_of_noZeroDivisors hx₀_ne)
  let : IsScalarTower A A_loc (FractionRing A) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le A_loc (FractionRing A)
      (Submonoid.powers x₀) A⁰ (powers_le_nonZeroDivisors_of_noZeroDivisors hx₀_ne)
  let : IsDomain A_loc :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hx₀_ne)
  let : IsFractionRing A_loc (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers x₀) A_loc
      (FractionRing A)
  have hA_loc_intClosed : IsIntegrallyClosed A_loc :=
    isIntegrallyClosed_of_isLocalization A_loc (Submonoid.powers x₀)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hx₀_ne)
  have h_eq : algebraMap A_loc (FractionRing A) = awayToFrac (A := A) hx₀_ne := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x₀)
    ext a
    rw [RingHom.comp_apply, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply A A_loc (FractionRing A)]
    dsimp only [A_loc]
    rw [awayToFrac_algebraMap]
  have hz_loc : IsIntegral A_loc (z : FractionRing A) := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hz
    refine ⟨p.map (chartToAway 𝒜 hx₀ hx₀_ne), hp_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    let valHom : degreeZeroField 𝒜 →+* FractionRing A := (degreeZeroField 𝒜).val
    have hmap0 : valHom
        (Polynomial.eval₂
          (algebraMap (degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne) (degreeZeroField 𝒜)) z p) =
        0 := by
      change valHom (Polynomial.aeval z p) = 0
      rw [show Polynomial.aeval z p = 0 from hp_eval, map_zero]
    rw [Polynomial.hom_eval₂] at hmap0
    have hring : (algebraMap A_loc (FractionRing A)).comp (chartToAway 𝒜 hx₀ hx₀_ne) =
        valHom.comp (algebraMap (degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne) (degreeZeroField 𝒜)) := by
      ext b
      rw [RingHom.comp_apply, h_eq, awayToFrac_chartToAway]
      rfl
    rw [hring]
    exact hmap0
  obtain ⟨c_loc, hc_loc⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp hA_loc_intClosed hz_loc
  obtain ⟨m, c, hc_eq⟩ := IsLocalization.Away.surj x₀ c_loc
  refine ⟨m, c, ?_⟩
  have hmap : awayToFrac (A := A) hx₀_ne c_loc * algebraMap A (FractionRing A) (x₀ ^ m) =
      algebraMap A (FractionRing A) c := by
    have h1 := congrArg (awayToFrac (A := A) hx₀_ne) hc_eq
    rw [map_mul, map_pow, awayToFrac_algebraMap, awayToFrac_algebraMap, ← map_pow] at h1
    exact h1
  have hc_val : awayToFrac (A := A) hx₀_ne c_loc = (z : FractionRing A) := by
    rw [← h_eq, hc_loc]
  rw [hc_val] at hmap
  exact (eq_div_iff (algebraMap_frac_ne_zero (pow_ne_zero m hx₀_ne))).mpr hmap

/-- When `A` is integrally closed and has effective grading, and `d₀ > 0`,
`degreeZeroAwaySubalgebra` is integrally closed. -/
theorem isIntegrallyClosed_degreeZeroAwaySubalgebra [IsIntegrallyClosed A]
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    {d₀ : ℕ} (hd₀ : 0 < d₀) {x₀ : A} (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0) :
    IsIntegrallyClosed (degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne) := by
  let K₀ := degreeZeroField 𝒜
  let B₀ := degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne
  have : IsFractionRing B₀ K₀ := isFractionRing_degreeZeroAwaySubalgebra 𝒜 hd₀ hx₀ hx₀_ne
  obtain ⟨M, u, v, hu, hu0, hv, hv0⟩ := exists_unit_grade_one 𝒜 heff
  let T : FractionRing A := algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v
  have hT0 : T ≠ 0 := div_ne_zero (algebraMap_frac_ne_zero hu0) (algebraMap_frac_ne_zero hv0)
  let fx₀ : K₀ := ⟨algebraMap A (FractionRing A) x₀ / T ^ d₀,
    (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 d₀ x₀).mp hx₀⟩
  change IsIntegrallyClosed B₀
  rw [isIntegrallyClosed_iff K₀]
  intro z hz
  obtain ⟨m, c, hzc⟩ := exists_div_of_isIntegral_away 𝒜 hx₀ hx₀_ne hz
  have hc_deg : c ∈ 𝒜 (m * d₀) := by
    rw [mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 (m * d₀) c]
    have hprod : algebraMap A (FractionRing A) c / T ^ (m * d₀) =
        (z : FractionRing A) * (fx₀ : FractionRing A) ^ m := by
      symm
      rw [hzc]
      change (algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) (x₀ ^ m)) *
          (algebraMap A (FractionRing A) x₀ / T ^ d₀) ^ m = _
      rw [div_pow, ← map_pow, ← pow_mul, mul_comm d₀ m]
      have hx₀mK : algebraMap A (FractionRing A) (x₀ ^ m) ≠ 0 :=
        algebraMap_frac_ne_zero (pow_ne_zero m hx₀_ne)
      field_simp [hx₀mK, hT0]
    rw [hprod]
    exact (z * fx₀ ^ m).2
  exact ⟨⟨z, m, c, hc_deg, hzc⟩, rfl⟩

/-- `degreeZeroAwaySubalgebra` has Krull dimension `1` when `A` is a finite-type graded surface
domain of Krull dimension `2` over `k` with `𝒜 0 = span k {1}` and effective grading. -/
theorem ringKrullDim_degreeZeroAwaySubalgebra [Algebra.FiniteType k A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    {d₀ : ℕ} (hd₀ : 0 < d₀) {x₀ : A} (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0) :
    ringKrullDim (degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne) = 1 := by
  let K₀ := degreeZeroField 𝒜
  let B₀ := degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne
  have hK₀ : TauCeti.IsFunctionField k K₀ := isFunctionField_degreeZeroField 𝒜 hdim hzero heff
  have : IsFractionRing B₀ K₀ := isFractionRing_degreeZeroAwaySubalgebra 𝒜 hd₀ hx₀ hx₀_ne
  have : Algebra.FiniteType k B₀ := finiteType_degreeZeroAwaySubalgebra 𝒜 hzero hd₀ hx₀ hx₀_ne
  have htr : Algebra.trdeg k K₀ = 1 := hK₀.trdeg_eq_one
  have hd := TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing k B₀ K₀
  rw [htr] at hd
  simpa using hd

/-- `degreeZeroAwaySubalgebra` is a Dedekind domain when `A` is a normal finite-type graded
surface domain over `k` with `𝒜 0 = span k {1}` and effective grading. -/
theorem isDedekindDomain_degreeZeroAwaySubalgebra [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    {d₀ : ℕ} (hd₀ : 0 < d₀) {x₀ : A} (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0) :
    IsDedekindDomain (degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne) := by
  let K₀ := degreeZeroField 𝒜
  let B₀ := degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne
  have hB₀_frac : IsFractionRing B₀ K₀ :=
    isFractionRing_degreeZeroAwaySubalgebra 𝒜 hd₀ hx₀ hx₀_ne
  have hB₀_ft : Algebra.FiniteType k B₀ :=
    finiteType_degreeZeroAwaySubalgebra 𝒜 hzero hd₀ hx₀ hx₀_ne
  have hB₀_noeth : IsNoetherianRing B₀ := Algebra.FiniteType.isNoetherianRing k B₀
  have hB₀_intClosed : IsIntegrallyClosed B₀ :=
    isIntegrallyClosed_degreeZeroAwaySubalgebra 𝒜 heff hd₀ hx₀ hx₀_ne
  have hB₀_dim : ringKrullDim B₀ = 1 :=
    ringKrullDim_degreeZeroAwaySubalgebra 𝒜 hdim hzero heff hd₀ hx₀ hx₀_ne
  have hB₀_dimLE : Ring.DimensionLEOne B₀ := by
    have : Ring.KrullDimLE 1 B₀ := Ring.krullDimLE_iff.mpr hB₀_dim.le
    exact ⟨fun hp0 hp ↦ hp.isMaximal_of_ne_bot hp0⟩
  exact (isDedekindDomain_iff B₀ K₀).mpr
    ⟨inferInstance, hB₀_noeth, hB₀_dimLE,
      fun {_} hx ↦ (isIntegrallyClosed_iff K₀).mp hB₀_intClosed hx⟩

private lemma eval_away_poly_injective
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    {d₀ : ℕ} (hd₀ : 0 < d₀) {x₀ : A} (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0) :
    Function.Injective
      (Polynomial.eval₂RingHom (chartToAway 𝒜 hx₀ hx₀_ne)
        (algebraMap A (Localization.Away x₀) x₀)) := by
  let K₀ := degreeZeroField 𝒜
  let B₀ := degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne
  obtain ⟨M, u, v, hu, hu0, hv, hv0⟩ := exists_unit_grade_one 𝒜 heff
  let T : FractionRing A := algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v
  have hT0 : T ≠ 0 := div_ne_zero (algebraMap_frac_ne_zero hu0) (algebraMap_frac_ne_zero hv0)
  let fx₀ : K₀ := ⟨algebraMap A (FractionRing A) x₀ / T ^ d₀,
    (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 d₀ x₀).mp hx₀⟩
  have hfx₀_ne : fx₀ ≠ 0 := fun h ↦ by
    have hval := congrArg Subtype.val h
    change algebraMap A (FractionRing A) x₀ / T ^ d₀ = 0 at hval
    exact div_ne_zero (algebraMap_frac_ne_zero hx₀_ne) (pow_ne_zero d₀ hT0) hval
  have hx₀_trans : Transcendental K₀ (algebraMap A (FractionRing A) x₀) := by
    have hT_trans : Transcendental K₀ T := transcendental_gradeOneRatio 𝒜 hu hu0 hv hv0
    have hmul := transcendental_mul_pow_of_transcendental hT_trans hfx₀_ne hd₀
    have heq : algebraMap A (FractionRing A) x₀ = algebraMap K₀ (FractionRing A) fx₀ * T ^ d₀ := by
      change _ = (algebraMap A (FractionRing A) x₀ / T ^ d₀) * T ^ d₀
      field_simp [pow_ne_zero d₀ hT0]
    rwa [heq]
  intro p₁ p₂ hpeq
  rw [← sub_eq_zero] at hpeq ⊢
  rw [← map_sub] at hpeq
  set p := p₁ - p₂
  have h0 : awayToFrac (A := A) hx₀_ne
      (Polynomial.eval₂RingHom (chartToAway 𝒜 hx₀ hx₀_ne)
        (algebraMap A (Localization.Away x₀) x₀) p) = 0 := by
    rw [hpeq, map_zero]
  have hcomp : awayToFrac (A := A) hx₀_ne
      (Polynomial.eval₂RingHom (chartToAway 𝒜 hx₀ hx₀_ne)
        (algebraMap A (Localization.Away x₀) x₀) p) =
      Polynomial.aeval (algebraMap A (FractionRing A) x₀) (p.map (algebraMap B₀ K₀)) := by
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [Polynomial.hom_eval₂]
    congr 1
    · ext b
      change awayToFrac (A := A) hx₀_ne (chartToAway 𝒜 hx₀ hx₀_ne b) = (b : FractionRing A)
      exact awayToFrac_chartToAway 𝒜 hx₀ hx₀_ne b
    · rw [awayToFrac_algebraMap]
  rw [hcomp] at h0
  have hpmap0 : p.map (algebraMap B₀ K₀) = 0 :=
    (transcendental_iff_injective.mp hx₀_trans) (by rw [map_zero]; exact h0)
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using hpmap0)

private lemma isIntegral_away_over_laurent [Algebra.FiniteType k A]
    (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    {d₀ : ℕ} (hd₀ : 0 < d₀) {x₀ : A} (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0) :
    let B₀ := degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne
    let ψ := Polynomial.eval₂RingHom (chartToAway 𝒜 hx₀ hx₀_ne)
      (algebraMap A (Localization.Away x₀) x₀)
    have hX_unit : IsUnit (ψ Polynomial.X) := by
      simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact IsLocalization.Away.algebraMap_isUnit x₀
    let ψL : Localization.Away (Polynomial.X : Polynomial B₀) →+* Localization.Away x₀ :=
      IsLocalization.Away.lift Polynomial.X hX_unit
    let : Algebra (Localization.Away (Polynomial.X : Polynomial B₀)) (Localization.Away x₀) :=
      ψL.toAlgebra
    Algebra.IsIntegral (Localization.Away (Polynomial.X : Polynomial B₀))
      (Localization.Away x₀) := by
  classical
  let B₀ := degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne
  let A_loc := Localization.Away x₀
  let ψ := Polynomial.eval₂RingHom (chartToAway 𝒜 hx₀ hx₀_ne) (algebraMap A A_loc x₀)
  have hX_unit : IsUnit (ψ Polynomial.X) := by
    simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact IsLocalization.Away.algebraMap_isUnit x₀
  let L₀ := Localization.Away (Polynomial.X : Polynomial B₀)
  let ψL : L₀ →+* A_loc := IsLocalization.Away.lift Polynomial.X hX_unit
  let : Algebra L₀ A_loc := ψL.toAlgebra
  let : Algebra.FiniteType (𝒜 0) A := TauCeti.GradedAlgebra.finiteType_gradeZero_left 𝒜
  obtain ⟨s, hs_gen, hs_deg⟩ :=
    TauCeti.GradedAlgebra.exists_finset_adjoin_eq_top_and_mem_grade_ne_zero 𝒜
  let t : Finset A := s.filter (· ≠ 0)
  have ht_spec : ∀ x : ↥t, ∃ d : ℕ, 0 < d ∧ x.1 ∈ 𝒜 d := fun ⟨x, hx⟩ ↦ by
    obtain ⟨n, hn, hmem⟩ := hs_deg x (Finset.mem_filter.mp hx).1
    exact ⟨n, Nat.pos_of_ne_zero hn, hmem⟩
  let d : ↥t → ℕ := fun x ↦ (ht_spec x).choose
  have hd_mem : ∀ x : ↥t, x.1 ∈ 𝒜 (d x) := fun x ↦ (ht_spec x).choose_spec.2
  have ht_adjoin : Algebra.adjoin k (t : Set A) = ⊤ :=
    adjoin_k_eq_top_of_adjoin_gradeZero_eq_top 𝒜 hzero hs_gen fun y hy ↦ by
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · exact Or.inr (Finset.mem_filter.mpr ⟨hy, hy0⟩)
  refine ⟨fun w ↦ ?_⟩
  obtain ⟨m, a, hw⟩ := IsLocalization.Away.surj x₀ w
  have hw_split : w = algebraMap A A_loc a * (IsLocalization.Away.invSelf x₀) ^ m := by
    calc w = w * (algebraMap A A_loc x₀ * IsLocalization.Away.invSelf x₀) ^ m := by
          rw [IsLocalization.Away.mul_invSelf, one_pow, mul_one]
      _ = (w * algebraMap A A_loc x₀ ^ m) * (IsLocalization.Away.invSelf x₀) ^ m := by
          rw [mul_pow, mul_assoc]
      _ = algebraMap A A_loc a * (IsLocalization.Away.invSelf x₀) ^ m := by rw [hw]
  have hinv_int : IsIntegral L₀ (IsLocalization.Away.invSelf x₀ : A_loc) := by
    have hinv_eq : (IsLocalization.Away.invSelf x₀ : A_loc) =
        algebraMap L₀ A_loc (IsLocalization.Away.invSelf (Polynomial.X : Polynomial B₀)) := by
      have hu : IsUnit (algebraMap A A_loc x₀) := IsLocalization.Away.algebraMap_isUnit x₀
      apply hu.mul_right_inj.mp
      change algebraMap A A_loc x₀ * IsLocalization.Away.invSelf x₀ =
        algebraMap A A_loc x₀ * ψL (IsLocalization.Away.invSelf (Polynomial.X : Polynomial B₀))
      have hX_map : algebraMap A A_loc x₀ =
          ψL (algebraMap (Polynomial B₀) L₀ (Polynomial.X : Polynomial B₀)) := by
        rw [IsLocalization.Away.lift_eq]
        simp [ψ]
      rw [IsLocalization.Away.mul_invSelf, hX_map, ← map_mul,
        IsLocalization.Away.mul_invSelf (Polynomial.X : Polynomial B₀), map_one]
    rw [hinv_eq]
    exact isIntegral_algebraMap
  have ha_int : IsIntegral L₀ (algebraMap A A_loc a) := by
    have ha_adj : a ∈ Algebra.adjoin k (t : Set A) := ht_adjoin ▸ trivial
    refine Algebra.adjoin_induction ?_ ?_
      (fun _ _ _ _ ih1 ih2 ↦ by rw [map_add]; exact ih1.add ih2)
      (fun _ _ _ _ ih1 ih2 ↦ by rw [map_mul]; exact ih1.mul ih2) ha_adj
    · intro x hx
      let x' : ↥t := ⟨x, hx⟩
      let gen : B₀ := mkChartEl 𝒜 hx₀ hx₀_ne (d x') (pow_mem_graded_mul' 𝒜 (hd_mem x') d₀)
      let cL : L₀ := algebraMap (Polynomial B₀) L₀ (Polynomial.C gen * Polynomial.X ^ d x')
      have hpow_eq : (algebraMap A A_loc x) ^ d₀ = algebraMap L₀ A_loc cL := by
        change _ = ψL (algebraMap (Polynomial B₀) L₀ (Polynomial.C gen * Polynomial.X ^ d x'))
        rw [IsLocalization.Away.lift_eq]
        simp only [ψ, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.eval₂_X]
        apply awayToFrac_injective hx₀_ne
        rw [map_mul, map_pow, map_pow, awayToFrac_algebraMap, awayToFrac_algebraMap,
          awayToFrac_chartToAway]
        change (algebraMap A (FractionRing A) x) ^ d₀ =
          (algebraMap A (FractionRing A) (x'.1 ^ d₀) /
              algebraMap A (FractionRing A) (x₀ ^ d x')) *
            (algebraMap A (FractionRing A) x₀) ^ d x'
        simp only [x', map_pow]
        field_simp [algebraMap_frac_ne_zero hx₀_ne]
      refine ⟨Polynomial.X ^ d₀ - Polynomial.C cL,
        Polynomial.monic_X_pow_sub_C cL hd₀.ne', ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change (algebraMap A A_loc x) ^ d₀ - algebraMap L₀ A_loc cL = 0
      rw [hpow_eq, sub_self]
    · intro r
      have heq : algebraMap A A_loc (algebraMap k A r) =
          algebraMap L₀ A_loc (algebraMap (Polynomial B₀) L₀
            (Polynomial.C (algebraMap k B₀ r))) := by
        change _ = ψL (algebraMap (Polynomial B₀) L₀ (Polynomial.C (algebraMap k B₀ r)))
        rw [IsLocalization.Away.lift_eq]
        simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        apply awayToFrac_injective hx₀_ne
        rw [awayToFrac_algebraMap, awayToFrac_chartToAway,
          ← IsScalarTower.algebraMap_apply k A (FractionRing A)]
        rfl
      rw [heq]
      exact isIntegral_algebraMap
  rw [hw_split]
  exact ha_int.mul (hinv_int.pow m)

private lemma exists_prime_over_of_isIntegral {B₀ A_loc : Type*} [CommRing B₀] [CommRing A_loc]
    [IsDomain A_loc] (f : B₀ →+* A_loc) (x : A_loc)
    (hx_unit : IsUnit (Polynomial.eval₂RingHom f x Polynomial.X))
    (hinj : Function.Injective (Polynomial.eval₂RingHom f x))
    (hint :
      let ψL : Localization.Away (Polynomial.X : Polynomial B₀) →+* A_loc :=
        IsLocalization.Away.lift (Polynomial.X : Polynomial B₀) hx_unit
      let : Algebra (Localization.Away (Polynomial.X : Polynomial B₀)) A_loc := ψL.toAlgebra
      Algebra.IsIntegral (Localization.Away (Polynomial.X : Polynomial B₀)) A_loc)
    (𝔮₀ : Ideal B₀) (h𝔮₀_prime : 𝔮₀.IsPrime) :
    ∃ 𝔓' : Ideal A_loc, 𝔓'.IsPrime ∧ ∀ b : B₀, f b ∈ 𝔓' ↔ b ∈ 𝔮₀ := by
  classical
  let ψ := Polynomial.eval₂RingHom f x
  let L₀ := Localization.Away (Polynomial.X : Polynomial B₀)
  let ψL : L₀ →+* A_loc := IsLocalization.Away.lift (Polynomial.X : Polynomial B₀) hx_unit
  have hψL_inj : Function.Injective ψL := by
    intro z₁ z₂ hzeq
    rw [← sub_eq_zero]
    have hsub : ψL (z₁ - z₂) = 0 := by rw [RingHom.map_sub, hzeq, sub_self]
    obtain ⟨m, p, hz⟩ := IsLocalization.Away.surj (Polynomial.X : Polynomial B₀) (z₁ - z₂)
    have hmul : ψL ((z₁ - z₂) *
        algebraMap (Polynomial B₀) L₀ (Polynomial.X : Polynomial B₀) ^ m) = 0 := by
      rw [RingHom.map_mul, hsub, zero_mul]
    rw [hz, IsLocalization.Away.lift_eq] at hmul
    have hp0 : p = 0 := hinj (hmul.trans (RingHom.map_zero ψ).symm)
    rw [hp0, RingHom.map_zero] at hz
    calc z₁ - z₂
        = (z₁ - z₂) * (algebraMap (Polynomial B₀) L₀ (Polynomial.X : Polynomial B₀) *
            IsLocalization.Away.invSelf (Polynomial.X : Polynomial B₀)) ^ m := by
          rw [IsLocalization.Away.mul_invSelf (Polynomial.X : Polynomial B₀), one_pow, mul_one]
      _ = ((z₁ - z₂) * algebraMap (Polynomial B₀) L₀ (Polynomial.X : Polynomial B₀) ^ m) *
            (IsLocalization.Away.invSelf (Polynomial.X : Polynomial B₀)) ^ m := by
          rw [mul_pow, mul_assoc]
      _ = 0 := by rw [hz, zero_mul]
  let : Algebra L₀ A_loc := ψL.toAlgebra
  have hL₀_int : Algebra.IsIntegral L₀ A_loc := hint
  let 𝔮_poly : Ideal (Polynomial B₀) := Ideal.map Polynomial.C 𝔮₀
  have h𝔮_poly_prime : 𝔮_poly.IsPrime := Ideal.isPrime_map_C_of_isPrime
  have hX_nmem : Polynomial.X ∉ 𝔮_poly := by
    rw [Ideal.mem_map_C_iff]
    intro h
    have h1 := h 1
    rw [Polynomial.coeff_X_one] at h1
    exact h𝔮₀_prime.ne_top ((Ideal.eq_top_iff_one 𝔮₀).mpr h1)
  have hdisj : Disjoint (Submonoid.powers (Polynomial.X : Polynomial B₀) : Set (Polynomial B₀))
      (𝔮_poly : Set (Polynomial B₀)) := by
    rw [Set.disjoint_left]
    rintro p ⟨n, rfl⟩ hp
    exact hX_nmem (h𝔮_poly_prime.mem_of_pow_mem n hp)
  let 𝔮_L₀ : Ideal L₀ := 𝔮_poly.map (algebraMap (Polynomial B₀) L₀)
  have h𝔮_L₀_prime : 𝔮_L₀.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers Polynomial.X) L₀ 𝔮_poly
      h𝔮_poly_prime hdisj
  have h𝔮_L₀_ker : RingHom.ker (algebraMap L₀ A_loc) ≤ 𝔮_L₀ := by
    have hker : RingHom.ker (algebraMap L₀ A_loc) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp hψL_inj
    rw [hker]
    exact bot_le
  obtain ⟨𝔓', h𝔓'_prime, h𝔓'_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain 𝔮_L₀ h𝔮_L₀_ker
  refine ⟨𝔓', h𝔓'_prime, fun b ↦ ?_⟩
  have h1 : f b = algebraMap L₀ A_loc (algebraMap (Polynomial B₀) L₀ (Polynomial.C b)) := by
    change _ = ψL (algebraMap (Polynomial B₀) L₀ (Polynomial.C b))
    rw [IsLocalization.Away.lift_eq]
    simp
  rw [h1]
  have h2 : algebraMap L₀ A_loc (algebraMap (Polynomial B₀) L₀ (Polynomial.C b)) ∈ 𝔓' ↔
      algebraMap (Polynomial B₀) L₀ (Polynomial.C b) ∈ 𝔮_L₀ := by
    rw [← h𝔓'_over, Ideal.mem_under]
  rw [h2, IsLocalization.mem_map_algebraMap_iff
    (Submonoid.powers (Polynomial.X : Polynomial B₀)) L₀]
  constructor
  · rintro ⟨⟨⟨p, np⟩, ⟨s, ns, hns⟩⟩, heq⟩
    have hpe : (algebraMap (Polynomial B₀) L₀)
        ((Polynomial.X : Polynomial B₀) ^ ns * Polynomial.C b) =
        (algebraMap (Polynomial B₀) L₀) p := by
      have h1' : (algebraMap (Polynomial B₀) L₀) (Polynomial.C b) *
          (algebraMap (Polynomial B₀) L₀) s = (algebraMap (Polynomial B₀) L₀) p := heq
      rw [← hns] at h1'
      rw [map_mul, mul_comm]
      exact h1'
    obtain ⟨nt, ht⟩ := IsLocalization.Away.exists_of_eq (Polynomial.X : Polynomial B₀) hpe
    have hmem_prod : (Polynomial.X : Polynomial B₀) ^ nt *
        ((Polynomial.X : Polynomial B₀) ^ ns * Polynomial.C b) ∈ 𝔮_poly := by
      rw [ht]
      exact 𝔮_poly.mul_mem_left _ np
    rcases h𝔮_poly_prime.mem_or_mem hmem_prod with hxnt | hrest
    · exact absurd (h𝔮_poly_prime.mem_of_pow_mem nt hxnt) hX_nmem
    · rcases h𝔮_poly_prime.mem_or_mem hrest with hxs | hCb
      · exact absurd (h𝔮_poly_prime.mem_of_pow_mem ns hxs) hX_nmem
      · rw [Ideal.mem_map_C_iff] at hCb
        simpa using hCb 0
  · intro hb
    refine ⟨⟨⟨Polynomial.C b, Ideal.mem_map_C_iff.mpr fun n ↦ ?_⟩, 1⟩, by simp⟩
    rcases n with _ | n
    · simpa using hb
    · simp

private lemma primeLift_of_away [Algebra.FiniteType k A]
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    {d₀ : ℕ} (hd₀ : 0 < d₀) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    {x₀ : A} (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0)
    (𝔮₀ : Ideal (degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne)) (h𝔮₀_prime : 𝔮₀.IsPrime) :
    ∃ (𝔭 : Ideal A), 𝔭.IsPrime ∧ 𝔭.IsHomogeneous 𝒜 ∧ x₀ ∉ 𝔭 ∧
      ∀ (m : ℕ) {a : A} (ha : a ∈ 𝒜 (m * d₀)),
        (a ∈ 𝔭 ↔ mkChartEl 𝒜 hx₀ hx₀_ne m ha ∈ 𝔮₀) := by
  classical
  let A_loc := Localization.Away x₀
  let ψ := Polynomial.eval₂RingHom (chartToAway 𝒜 hx₀ hx₀_ne) (algebraMap A A_loc x₀)
  have hψ_inj : Function.Injective ψ := eval_away_poly_injective 𝒜 heff hd₀ hx₀ hx₀_ne
  have hX_unit : IsUnit (ψ Polynomial.X) := by
    simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact IsLocalization.Away.algebraMap_isUnit x₀
  have : IsDomain A_loc :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hx₀_ne)
  obtain ⟨𝔓', h𝔓'_prime, h𝔓'_under_B₀⟩ := exists_prime_over_of_isIntegral
    (chartToAway 𝒜 hx₀ hx₀_ne) (algebraMap A A_loc x₀) hX_unit hψ_inj
    (isIntegral_away_over_laurent 𝒜 hzero hd₀ hx₀ hx₀_ne) 𝔮₀ h𝔮₀_prime
  let 𝔓 : Ideal A := 𝔓'.under A
  have h𝔓_prime : 𝔓.IsPrime := Ideal.IsPrime.under A 𝔓'
  let 𝔭 : Ideal A := (𝔓.homogeneousCore 𝒜).toIdeal
  have h𝔭_prime : 𝔭.IsPrime := h𝔓_prime.homogeneousCore
  have h𝔭_hom : 𝔭.IsHomogeneous 𝒜 := (𝔓.homogeneousCore 𝒜).isHomogeneous
  have hx₀_nmem_𝔓 : x₀ ∉ 𝔓 := fun hx ↦ by
    have hu_mem : algebraMap A A_loc x₀ ∈ 𝔓' := hx
    exact h𝔓'_prime.ne_top
      (𝔓'.eq_top_of_isUnit_mem hu_mem (IsLocalization.Away.algebraMap_isUnit x₀))
  refine ⟨𝔭, h𝔭_prime, h𝔭_hom,
    fun hx ↦ hx₀_nmem_𝔓 (Ideal.toIdeal_homogeneousCore_le 𝒜 𝔓 hx), fun m {a} ha ↦ ?_⟩
  have hhom_iff : a ∈ 𝔭 ↔ a ∈ 𝔓 :=
    ⟨fun h ↦ Ideal.toIdeal_homogeneousCore_le 𝒜 𝔓 h,
      fun h ↦ Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨m * d₀, ha⟩ h⟩
  have ha_eq : algebraMap A A_loc a =
      chartToAway 𝒜 hx₀ hx₀_ne (mkChartEl 𝒜 hx₀ hx₀_ne m ha) * (algebraMap A A_loc x₀) ^ m := by
    apply awayToFrac_injective hx₀_ne
    rw [map_mul, map_pow, awayToFrac_chartToAway, awayToFrac_algebraMap, awayToFrac_algebraMap]
    change algebraMap A (FractionRing A) a =
      (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) (x₀ ^ m)) *
        (algebraMap A (FractionRing A) x₀) ^ m
    rw [map_pow]
    field_simp [algebraMap_frac_ne_zero hx₀_ne]
  have hunit : IsUnit ((algebraMap A A_loc x₀) ^ m) :=
    (IsLocalization.Away.algebraMap_isUnit x₀).pow m
  rw [hhom_iff]
  change algebraMap A A_loc a ∈ 𝔓' ↔ _
  rw [ha_eq]
  constructor
  · intro hm
    rcases h𝔓'_prime.mem_or_mem hm with hi | hxm
    · exact (h𝔓'_under_B₀ _).mp hi
    · exact absurd (𝔓'.eq_top_of_isUnit_mem hxm hunit) h𝔓'_prime.ne_top
  · intro hq
    exact 𝔓'.mul_mem_right _ ((h𝔓'_under_B₀ _).mpr hq)

/-- **Prime lifting on the affine chart**: every nonzero prime ideal `𝔮₀` of
`degreeZeroAwaySubalgebra` lifts to a homogeneous height-one prime ideal `𝔭` of `A` such that
`x₀ ∉ 𝔭` and for every `a ∈ 𝒜 (m * d₀)`, `a ∈ 𝔭` iff `a / x₀^m ∈ 𝔮₀`. -/
theorem exists_homHeightOnePrime_over_prime [Algebra.FiniteType k A]
    (hdim : ringKrullDim A = 2) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    {d₀ : ℕ} (hd₀ : 0 < d₀) {x₀ : A} (hx₀ : x₀ ∈ 𝒜 d₀) (hx₀_ne : x₀ ≠ 0)
    (𝔮₀ : Ideal (degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne))
    (h𝔮₀_prime : 𝔮₀.IsPrime) (h𝔮₀_ne_bot : 𝔮₀ ≠ ⊥) :
    ∃ (𝔭 : Ideal A), IsHomHeightOnePrime 𝒜 𝔭 ∧ x₀ ∉ 𝔭 ∧
      ∀ (m : ℕ) {a : A} (ha : a ∈ 𝒜 (m * d₀)),
        (a ∈ 𝔭 ↔
          (⟨⟨algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) (x₀ ^ m),
              (mem_degreeZeroField_iff 𝒜 _).mpr
                ⟨m * d₀, a, x₀ ^ m, ha,
                  (by simpa only [smul_eq_mul] using SetLike.pow_mem_graded m hx₀),
                  pow_ne_zero m hx₀_ne, rfl⟩⟩,
            ⟨m, a, ha, rfl⟩⟩ : degreeZeroAwaySubalgebra 𝒜 hx₀ hx₀_ne) ∈ 𝔮₀) := by
  obtain ⟨𝔭, h𝔭_prime, h𝔭_hom, hx₀_nmem_𝔭, ha_iff⟩ :=
    primeLift_of_away 𝒜 heff hd₀ hzero hx₀ hx₀_ne 𝔮₀ h𝔮₀_prime
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
    have ⟨r, hr𝔮₀, hr0⟩ : ∃ r ∈ 𝔮₀, r ≠ 0 := by
      by_contra! hall
      exact h𝔮₀_ne_bot (Submodule.eq_bot_iff _ |>.mpr hall)
    rcases r with ⟨rz, hrz_mem⟩
    obtain ⟨m, a, ha, hrz⟩ := (mem_degreeZeroAwaySubalgebra_iff 𝒜 hx₀ hx₀_ne rz).mp hrz_mem
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hr0
      apply Subtype.ext; apply Subtype.ext
      change rz.1 = 0
      rw [hrz, map_zero, zero_div]
    have hmk : mkChartEl 𝒜 hx₀ hx₀_ne m ha = ⟨rz, hrz_mem⟩ := by
      apply Subtype.ext; apply Subtype.ext
      exact hrz.symm
    have ha𝔭 : a ∈ 𝔭 := (ha_iff m ha).mpr (hmk ▸ hr𝔮₀)
    intro hbot
    exact ha0 (by simpa [hbot] using ha𝔭)
  have h𝔭_ht : 𝔭.height = 1 := by
    have : FiniteRingKrullDim A :=
      finiteRingKrullDim_iff_ne_bot_and_top.mpr (by rw [hdim]; decide)
    have hirr_max : (irrelevantIdeal 𝒜).IsMaximal := irrelevantIdeal_isMaximal 𝒜 hzero
    have hirr_prime : (irrelevantIdeal 𝒜).IsPrime := hirr_max.isPrime
    have hle_irr : 𝔭 ≤ irrelevantIdeal 𝒜 :=
      le_irrelevantIdeal_of_isHomogeneous 𝒜 hzero h𝔭_hom h𝔭_prime.ne_top
    have hx₀_irr : x₀ ∈ irrelevantIdeal 𝒜 := by
      rw [irrelevantIdeal_def]
      exact Ideal.subset_span ⟨d₀, hd₀, hx₀⟩
    have hlt_irr : 𝔭 < irrelevantIdeal 𝒜 :=
      lt_of_le_of_ne hle_irr fun heq ↦ hx₀_nmem_𝔭 (heq ▸ hx₀_irr)
    have hlt_ht := Ideal.height_strict_mono_of_isPrime hlt_irr
    have hirr_le : ((irrelevantIdeal 𝒜).height : WithBot ℕ∞) ≤ 2 := by
      rw [← hdim]
      exact Ideal.height_le_ringKrullDim_of_ne_top hirr_max.ne_top
    have hirr_le' : (irrelevantIdeal 𝒜).height ≤ 2 := WithBot.coe_le_coe.mp hirr_le
    have h1_le : 1 ≤ 𝔭.height :=
      Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp h𝔭_ne_bot)
    have h_lt_2 : 𝔭.height < ((1 : ℕ) : ℕ∞) + 1 := hlt_ht.trans_le hirr_le'
    exact le_antisymm (ENat.lt_natCast_add_one_iff.mp h_lt_2) h1_le
  exact ⟨𝔭, ⟨h𝔭_prime, h𝔭_hom, h𝔭_ht⟩, hx₀_nmem_𝔭, fun m {a} ha ↦ ha_iff m ha⟩

end AffineChart

end

end AlgebraicGeometry.GradedSurfaceCurve

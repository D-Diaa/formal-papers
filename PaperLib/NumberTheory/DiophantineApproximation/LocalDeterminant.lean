module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.SchwartzZippel
public import PaperLib.NumberTheory.DiophantineApproximation.HenselDeterminant
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

import Mathlib.RingTheory.Valuation.Integers

/-!
# Number-Field `v`-Adic Local Determinant Bound

Instantiates the commutative-ring Hensel–Taylor determinant lemma
(`NumberField.eval_det_mem_ideal_pow_of_smooth_residue`) at any finite place
`v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)` of a number field `K`:

- Canonical residue ring homomorphism
  `reduceMod v : (v.valuation K).integer →+* v.asIdeal.ResidueField`
  with kernel `Valuation.ltIdeal (v.valuation K) 1`.
- Projective reduction `projReduceMod v x hx` and form reduction `reduceFormMod v f hf` over the
  finite field `v.asIdeal.ResidueField` of cardinality `v.asIdeal.absNorm`.
- Euler's identity producing a unit coordinate `k₁ ≠ 0` at every `v`-smooth point.
- Local `v`-adic determinant bound `finitePlace_det_le_of_same_residue_smooth`.

## Main declarations

- `NumberField.mvPolynomial_sum_X_mul_pderiv_eq_smul`, `NumberField.finite_residueField`,
  `NumberField.natCard_residueField`, `NumberField.reduceMod`,
  `NumberField.reduceMod_eq_zero_iff`, `NumberField.reduceMod_eq_zero_iff_mem_ltIdeal`,
  `NumberField.finitePlace_le_absNorm_zpow_of_mem_ltIdeal_pow`.
- `NumberField.projReduceMod`, `NumberField.projReduceMod_eq_mk_of_mem_integer`,
  `NumberField.scaleNormalizePoly`, `NumberField.reduceFormMod`,
  `NumberField.scaleNormalizePoly_isHomogeneous`, `NumberField.reduceFormMod_isHomogeneous`,
  `NumberField.reduceFormMod_ne_zero`, `NumberField.projReduceMod_mem_projectiveZeroSet`,
  `NumberField.finitePlace_det_le_of_same_residue_smooth`.
-/

public section

open scoped LinearAlgebra.Projectivization NumberField

namespace NumberField

section NumberFieldLocalDet

variable {K : Type*} [Field K] [NumberField K]

/-- Euler's identity for homogeneous multivariate polynomials over any commutative ring. -/
theorem mvPolynomial_sum_X_mul_pderiv_eq_smul {σ R : Type*} [CommRing R] [Fintype σ]
    {δ : ℕ} {F : MvPolynomial σ R} (hF : F.IsHomogeneous δ) :
    ∑ j : σ, MvPolynomial.X j * MvPolynomial.pderiv j F = (δ : R) • F := by
  classical
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp_rw [MvPolynomial.X_mul_pderiv_monomial, ← Nat.cast_smul_eq_nsmul R]
  rw [← Finset.sum_smul, ← Nat.cast_sum]
  have hdeg : m.degree = δ := by
    have hw := hF (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at hw
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
    rw [Finsupp.sum_fintype m (fun _ c ↦ c) (fun _ ↦ rfl), ← Finsupp.degree_eq_sum] at hw
    exact hw
  have hsum : (∑ j : σ, m j) = δ := by
    rw [← Finsupp.degree_eq_sum]
    exact hdeg
  rw [hsum]

/-- The residue field `v.asIdeal.ResidueField` of a height-one prime `v` of `𝓞 K` is finite. -/
theorem finite_residueField (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Finite v.asIdeal.ResidueField := by
  have hfinQ : Finite (𝓞 K ⧸ v.asIdeal) :=
    (Ideal.absNorm_ne_zero_iff v.asIdeal).mp (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal)
    (Equiv.ofBijective _ v.asIdeal.bijective_algebraMap_quotient_residueField)

/-- The cardinality of `v.asIdeal.ResidueField` equals the ideal norm `v.asIdeal.absNorm`. -/
@[simp]
theorem natCard_residueField (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Nat.card v.asIdeal.ResidueField = v.asIdeal.absNorm := by
  rw [Ideal.absNorm_eq_natCard]
  exact (Nat.card_congr
    (Equiv.ofBijective _ v.asIdeal.bijective_algebraMap_quotient_residueField)).symm

private lemma exists_primeCompl_frac (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x : (v.valuation K).integer) :
    ∃ (n : 𝓞 K) (d : v.asIdeal.primeCompl),
      (x : K) * algebraMap (𝓞 K) K d = algebraMap (𝓞 K) K n :=
  v.exists_primeCompl_mul_eq_of_integer (x : K) x.prop

private lemma residue_frac_well_def (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {x : K} {n₁ n₂ : 𝓞 K} {d₁ d₂ : v.asIdeal.primeCompl}
    (h1 : x * algebraMap (𝓞 K) K d₁ = algebraMap (𝓞 K) K n₁)
    (h2 : x * algebraMap (𝓞 K) K d₂ = algebraMap (𝓞 K) K n₂) :
    algebraMap (𝓞 K) v.asIdeal.ResidueField n₁ /
        algebraMap (𝓞 K) v.asIdeal.ResidueField d₁ =
      algebraMap (𝓞 K) v.asIdeal.ResidueField n₂ /
        algebraMap (𝓞 K) v.asIdeal.ResidueField d₂ := by
  have hd1 : algebraMap (𝓞 K) v.asIdeal.ResidueField d₁ ≠ 0 :=
    fun h0 ↦ d₁.prop (Ideal.algebraMap_residueField_eq_zero.mp h0)
  have hd2 : algebraMap (𝓞 K) v.asIdeal.ResidueField d₂ ≠ 0 :=
    fun h0 ↦ d₂.prop (Ideal.algebraMap_residueField_eq_zero.mp h0)
  rw [div_eq_div_iff hd1 hd2, ← map_mul, ← map_mul]
  congr 1
  apply IsFractionRing.injective (𝓞 K) K
  rw [map_mul, map_mul, ← h1, ← h2]
  ring

/-- Canonical residue ring homomorphism `(v.valuation K).integer →+* v.asIdeal.ResidueField`. -/
noncomputable def reduceMod (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (v.valuation K).integer →+* v.asIdeal.ResidueField where
  toFun x :=
    algebraMap (𝓞 K) v.asIdeal.ResidueField (exists_primeCompl_frac v x).choose /
      algebraMap (𝓞 K) v.asIdeal.ResidueField
        (exists_primeCompl_frac v x).choose_spec.choose
  map_one' := by
    have h := residue_frac_well_def v (x := (1 : K))
      (exists_primeCompl_frac v 1).choose_spec.choose_spec
      (n₂ := (1 : 𝓞 K)) (d₂ := ⟨1, v.isPrime.one_notMem⟩) (by simp)
    simpa using h
  map_mul' x y := by
    set nx := (exists_primeCompl_frac v x).choose
    set dx := (exists_primeCompl_frac v x).choose_spec.choose
    have hx := (exists_primeCompl_frac v x).choose_spec.choose_spec
    set ny := (exists_primeCompl_frac v y).choose
    set dy := (exists_primeCompl_frac v y).choose_spec.choose
    have hy := (exists_primeCompl_frac v y).choose_spec.choose_spec
    have hxy : ((x * y : (v.valuation K).integer) : K) *
        algebraMap (𝓞 K) K (dx * dy : v.asIdeal.primeCompl) =
        algebraMap (𝓞 K) K (nx * ny) := by
      simp only [Subring.coe_mul, Submonoid.coe_mul, map_mul]
      calc (x : K) * (y : K) * (algebraMap (𝓞 K) K dx * algebraMap (𝓞 K) K dy)
        _ = ((x : K) * algebraMap (𝓞 K) K dx) * ((y : K) * algebraMap (𝓞 K) K dy) := by ring
        _ = algebraMap (𝓞 K) K nx * algebraMap (𝓞 K) K ny := by rw [hx, hy]
    have h := residue_frac_well_def v (exists_primeCompl_frac v (x * y)).choose_spec.choose_spec hxy
    simpa only [Submonoid.coe_mul, map_mul, div_mul_div_comm] using h
  map_zero' := by
    have h := residue_frac_well_def v (x := (0 : K))
      (exists_primeCompl_frac v 0).choose_spec.choose_spec
      (n₂ := (0 : 𝓞 K)) (d₂ := ⟨1, v.isPrime.one_notMem⟩) (by simp)
    simpa using h
  map_add' x y := by
    set nx := (exists_primeCompl_frac v x).choose
    set dx := (exists_primeCompl_frac v x).choose_spec.choose
    have hx := (exists_primeCompl_frac v x).choose_spec.choose_spec
    set ny := (exists_primeCompl_frac v y).choose
    set dy := (exists_primeCompl_frac v y).choose_spec.choose
    have hy := (exists_primeCompl_frac v y).choose_spec.choose_spec
    have hxy : ((x + y : (v.valuation K).integer) : K) *
        algebraMap (𝓞 K) K (dx * dy : v.asIdeal.primeCompl) =
        algebraMap (𝓞 K) K (nx * dy + ny * dx) := by
      simp only [Subring.coe_add, Submonoid.coe_mul, map_mul, map_add]
      calc ((x : K) + (y : K)) * (algebraMap (𝓞 K) K dx * algebraMap (𝓞 K) K dy)
        _ = ((x : K) * algebraMap (𝓞 K) K dx) * algebraMap (𝓞 K) K dy +
            ((y : K) * algebraMap (𝓞 K) K dy) * algebraMap (𝓞 K) K dx := by ring
        _ = algebraMap (𝓞 K) K nx * algebraMap (𝓞 K) K dy +
            algebraMap (𝓞 K) K ny * algebraMap (𝓞 K) K dx := by rw [hx, hy]
    have h := residue_frac_well_def v (exists_primeCompl_frac v (x + y)).choose_spec.choose_spec hxy
    have hdx : algebraMap (𝓞 K) v.asIdeal.ResidueField dx ≠ 0 :=
      fun h0 ↦ dx.prop (Ideal.algebraMap_residueField_eq_zero.mp h0)
    have hdy : algebraMap (𝓞 K) v.asIdeal.ResidueField dy ≠ 0 :=
      fun h0 ↦ dy.prop (Ideal.algebraMap_residueField_eq_zero.mp h0)
    change algebraMap (𝓞 K) v.asIdeal.ResidueField (exists_primeCompl_frac v (x + y)).choose /
        algebraMap (𝓞 K) v.asIdeal.ResidueField
          (exists_primeCompl_frac v (x + y)).choose_spec.choose =
      algebraMap (𝓞 K) v.asIdeal.ResidueField nx / algebraMap (𝓞 K) v.asIdeal.ResidueField dx +
        algebraMap (𝓞 K) v.asIdeal.ResidueField ny / algebraMap (𝓞 K) v.asIdeal.ResidueField dy
    rw [h, Submonoid.coe_mul, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hdx hdy]
    ring

/-- An element `x` of the valuation ring `(v.valuation K).integer` reduces to `0` modulo `v` if and
only if its `v`-adic valuation is strictly less than `1`. -/
theorem reduceMod_eq_zero_iff (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x : (v.valuation K).integer) :
    reduceMod v x = 0 ↔ v.valuation K (x : K) < 1 := by
  set n := (exists_primeCompl_frac v x).choose
  set d := (exists_primeCompl_frac v x).choose_spec.choose
  have hnd := (exists_primeCompl_frac v x).choose_spec.choose_spec
  have hd_ne : algebraMap (𝓞 K) v.asIdeal.ResidueField d ≠ 0 :=
    fun h0 ↦ d.prop (Ideal.algebraMap_residueField_eq_zero.mp h0)
  have hvd : v.valuation K (algebraMap (𝓞 K) K d) = 1 := by
    have hle := v.valuation_le_one (K := K) (d : 𝓞 K)
    have hnotlt : ¬ v.valuation K (algebraMap (𝓞 K) K d) < 1 := by
      rw [v.valuation_lt_one_iff_mem (K := K)]
      exact d.prop
    exact le_antisymm hle (not_lt.mp hnotlt)
  have hval : v.valuation K (x : K) = v.valuation K (algebraMap (𝓞 K) K n) := by
    have := congrArg (v.valuation K) hnd
    rw [map_mul, hvd, mul_one] at this
    exact this
  change algebraMap (𝓞 K) v.asIdeal.ResidueField n /
      algebraMap (𝓞 K) v.asIdeal.ResidueField d = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left hd_ne, Ideal.algebraMap_residueField_eq_zero,
    hval, v.valuation_lt_one_iff_mem (K := K)]

/-- The kernel of `reduceMod v` is the maximal ideal `Valuation.ltIdeal (v.valuation K) 1`. -/
theorem reduceMod_eq_zero_iff_mem_ltIdeal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x : (v.valuation K).integer) :
    reduceMod v x = 0 ↔ x ∈ Valuation.ltIdeal (v.valuation K) 1 := by
  rw [reduceMod_eq_zero_iff, Valuation.mem_ltIdeal_iff]
  rfl

/-- Elements in the `K₀`-th power of the maximal ideal of `(v.valuation K).integer` have
`v`-adic absolute value at most `N(v) ^ (-K₀)`. -/
theorem finitePlace_le_absNorm_zpow_of_mem_ltIdeal_pow
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {K₀ : ℕ}
    {z : (v.valuation K).integer} (hz : z ∈ (Valuation.ltIdeal (v.valuation K) 1) ^ K₀) :
    FinitePlace.mk v (z : K) ≤ (v.asIdeal.absNorm : ℝ) ^ (-(K₀ : ℤ)) := by
  have hN1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hbase : ∀ a ∈ Valuation.ltIdeal (v.valuation K) 1,
      FinitePlace.mk v (a : K) ≤ (v.asIdeal.absNorm : ℝ) ^ (-1 : ℤ) := by
    intro a ha
    by_cases ha0 : (a : K) = 0
    · rw [ha0, map_zero]; positivity
    · rw [FinitePlace.apply_eq_absNorm_zpow (FinitePlace.mk v) ha0]
      rw [FinitePlace.maximalIdeal_mk v]
      have hlt : v.valuation K (a : K) < 1 := by
        simpa [Valuation.mem_ltIdeal_iff] using ha
      have hne0 : v.valuation K (a : K) ≠ 0 := (v.valuation K).ne_zero_iff.mpr ha0
      have hlog_lt : WithZero.log (v.valuation K (a : K)) < 0 := by
        have hlt' : WithZero.exp (WithZero.log (v.valuation K (a : K))) < WithZero.exp 0 := by
          simpa [WithZero.exp_log hne0] using hlt
        exact WithZero.exp_lt_exp.mp hlt'
      have hlog_le : WithZero.log (v.valuation K (a : K)) ≤ -1 := by omega
      exact zpow_le_zpow_right₀ hN1.le hlog_le
  induction K₀ generalizing z with
  | zero =>
    simpa using (FinitePlace.mk_apply_le_one_iff v (z : K)).mpr z.prop
  | succ m ih =>
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      have h1 := ih ha
      have h2 := hbase b hb
      rw [Subring.coe_mul, map_mul]
      calc FinitePlace.mk v (a : K) * FinitePlace.mk v (b : K)
        _ ≤ (v.asIdeal.absNorm : ℝ) ^ (-(m : ℤ)) * (v.asIdeal.absNorm : ℝ) ^ (-1 : ℤ) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (v.asIdeal.absNorm : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
            rw [← zpow_add₀ (by linarith)]
            congr 1; push_cast; ring
    · intro a b ha hb
      rw [Subring.coe_add]
      exact le_trans (FinitePlace.add_le (FinitePlace.mk v) (a : K) (b : K)) (max_le ha hb)

private lemma exists_max_coord {m : ℕ} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {x : Fin m → K} (hx : x ≠ 0) :
    ∃ r₀ : Fin m, x r₀ ≠ 0 ∧ ∀ r : Fin m, FinitePlace.mk v (x r) ≤ FinitePlace.mk v (x r₀) := by
  have hne : ∃ r, x r ≠ 0 := Function.ne_iff.mp hx
  rcases hne with ⟨r₁, hr₁⟩
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨r₁, Finset.mem_univ r₁⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image Finset.univ
    (fun r : Fin m ↦ FinitePlace.mk v (x r)) huniv
  have hr₀_ne : x r₀ ≠ 0 := by
    intro h0
    have hle := hr₀ r₁ (Finset.mem_univ r₁)
    rw [h0, map_zero] at hle
    exact (FinitePlace.pos_iff.mpr hr₁).not_ge hle
  exact ⟨r₀, hr₀_ne, fun r ↦ hr₀ r (Finset.mem_univ r)⟩

/-- Projective reduction of a nonzero tuple `x : Fin m → K` modulo `v`. -/
noncomputable def projReduceMod {m : ℕ} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x : Fin m → K) (hx : x ≠ 0) :
    ℙ v.asIdeal.ResidueField (Fin m → v.asIdeal.ResidueField) :=
  let r₀ := (exists_max_coord v hx).choose
  have hr₀_ne : x r₀ ≠ 0 := (exists_max_coord v hx).choose_spec.1
  have hr₀_max : ∀ r, FinitePlace.mk v (x r) ≤ FinitePlace.mk v (x r₀) :=
    (exists_max_coord v hx).choose_spec.2
  have hint : ∀ r, ((x r₀)⁻¹ * x r) ∈ (v.valuation K).integer := fun r ↦ by
    rw [Valuation.mem_integer_iff, ← FinitePlace.mk_apply_le_one_iff, map_mul, map_inv₀]
    have hpos : 0 < FinitePlace.mk v (x r₀) := FinitePlace.pos_iff.mpr hr₀_ne
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact hr₀_max r
  have hred_ne : (fun r ↦ reduceMod v ⟨(x r₀)⁻¹ * x r, hint r⟩) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 r₀
    simp only [Pi.zero_apply] at h1
    have hval : (⟨(x r₀)⁻¹ * x r₀, hint r₀⟩ : (v.valuation K).integer) = 1 :=
      Subtype.ext (inv_mul_cancel₀ hr₀_ne)
    rw [hval, map_one] at h1
    exact one_ne_zero h1
  Projectivization.mk v.asIdeal.ResidueField
    (fun r ↦ reduceMod v ⟨(x r₀)⁻¹ * x r, hint r⟩) hred_ne

/-- `projReduceMod` agrees with the reduction of any `v`-unimodular scaling of `x`. -/
theorem projReduceMod_eq_mk_of_mem_integer {m : ℕ}
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {x : Fin m → K} (hx : x ≠ 0) {c : K}
    (hint : ∀ r, c * x r ∈ (v.valuation K).integer)
    (hred_ne : (fun r ↦ reduceMod v ⟨c * x r, hint r⟩) ≠ 0) :
    projReduceMod v x hx =
      Projectivization.mk v.asIdeal.ResidueField
        (fun r ↦ reduceMod v ⟨c * x r, hint r⟩) hred_ne := by
  dsimp only [projReduceMod]
  set r₀ := (exists_max_coord v hx).choose
  have hr₀_ne : x r₀ ≠ 0 := (exists_max_coord v hx).choose_spec.1
  have hr₀_max : ∀ r, FinitePlace.mk v (x r) ≤ FinitePlace.mk v (x r₀) :=
    (exists_max_coord v hx).choose_spec.2
  have hu_int : c * x r₀ ∈ (v.valuation K).integer := hint r₀
  have hu_ne : reduceMod v ⟨c * x r₀, hu_int⟩ ≠ 0 := by
    intro h0
    apply hred_ne
    funext r
    have hlt : v.valuation K (c * x r₀) < 1 := (reduceMod_eq_zero_iff v _).mp h0
    have hlt_fp : FinitePlace.mk v (c * x r₀) < 1 := by
      have hle : FinitePlace.mk v (c * x r₀) ≤ 1 :=
        (FinitePlace.mk_apply_le_one_iff v _).mpr hu_int
      have hne1 : FinitePlace.mk v (c * x r₀) ≠ 1 := by
        intro h1
        exact hlt.ne ((FinitePlace.mk_apply_eq_one_iff v _).mp h1)
      exact lt_of_le_of_ne hle hne1
    have hr_lt_fp : FinitePlace.mk v (c * x r) < 1 := by
      calc FinitePlace.mk v (c * x r)
        _ = FinitePlace.mk v c * FinitePlace.mk v (x r) := map_mul _ _ _
        _ ≤ FinitePlace.mk v c * FinitePlace.mk v (x r₀) :=
            mul_le_mul_of_nonneg_left (hr₀_max r) (by positivity)
        _ = FinitePlace.mk v (c * x r₀) := (map_mul _ _ _).symm
        _ < 1 := hlt_fp
    have hr_lt : v.valuation K (c * x r) < 1 := by
      have hle : v.valuation K (c * x r) ≤ 1 := hint r
      have hne1 : v.valuation K (c * x r) ≠ 1 := by
        intro h1
        exact hr_lt_fp.ne ((FinitePlace.mk_apply_eq_one_iff v _).mpr h1)
      exact lt_of_le_of_ne hle hne1
    exact (reduceMod_eq_zero_iff v _).mpr hr_lt
  symm
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (reduceMod v ⟨c * x r₀, hu_int⟩) hu_ne, ?_⟩
  funext r
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_mk0, ← map_mul]
  congr 1
  apply Subtype.ext
  simp only [Subring.coe_mul]
  rw [mul_assoc, mul_inv_cancel_left₀ hr₀_ne]

private lemma exists_max_coeff {m : ℕ} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {f : MvPolynomial (Fin m) K} (hf : f ≠ 0) :
    ∃ m₀ ∈ f.support,
      ∀ s : Fin m →₀ ℕ, FinitePlace.mk v (f.coeff s) ≤ FinitePlace.mk v (f.coeff m₀) := by
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image f.support
    (fun s ↦ FinitePlace.mk v (f.coeff s)) hne
  refine ⟨m₀, hm₀, fun s ↦ ?_⟩
  by_cases hs : s ∈ f.support
  · exact hmax s hs
  · rw [MvPolynomial.notMem_support_iff.mp hs, map_zero]
    positivity

private lemma eval_coe_map_subtype {σ : Type*} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (y : σ → (v.valuation K).integer) (P : MvPolynomial σ (v.valuation K).integer) :
    ((MvPolynomial.eval y P : (v.valuation K).integer) : K) =
      MvPolynomial.eval (fun r ↦ (y r : K))
        (MvPolynomial.map (v.valuation K).integer.subtype P) := by
  change (v.valuation K).integer.subtype (MvPolynomial.eval y P) = _
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂,
    RingHom.comp_id]
  rfl

/-- A `v`-unimodular scaling of a nonzero polynomial `f : MvPolynomial (Fin m) K` into
`MvPolynomial (Fin m) (v.valuation K).integer`. -/
noncomputable def scaleNormalizePoly {m : ℕ} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (f : MvPolynomial (Fin m) K) (hf : f ≠ 0) :
    MvPolynomial (Fin m) (v.valuation K).integer :=
  let m₀ := (exists_max_coeff v hf).choose
  have hm₀_mem : m₀ ∈ f.support := (exists_max_coeff v hf).choose_spec.1
  have hm₀_ne : f.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀_mem
  have hm₀_max : ∀ s, FinitePlace.mk v (f.coeff s) ≤ FinitePlace.mk v (f.coeff m₀) :=
    (exists_max_coeff v hf).choose_spec.2
  ∑ s ∈ f.support, MvPolynomial.monomial s
    ⟨(f.coeff m₀)⁻¹ * f.coeff s, by
      rw [Valuation.mem_integer_iff, ← FinitePlace.mk_apply_le_one_iff, map_mul, map_inv₀]
      have hpos : 0 < FinitePlace.mk v (f.coeff m₀) := FinitePlace.pos_iff.mpr hm₀_ne
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact hm₀_max s⟩

/-- Canonical reduction of a nonzero polynomial `f : MvPolynomial (Fin m) K` modulo `v`
into `MvPolynomial (Fin m) v.asIdeal.ResidueField`. -/
noncomputable def reduceFormMod {m : ℕ} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (f : MvPolynomial (Fin m) K) (hf : f ≠ 0) :
    MvPolynomial (Fin m) v.asIdeal.ResidueField :=
  MvPolynomial.map (reduceMod v) (scaleNormalizePoly v f hf)

private lemma map_subtype_scaleNormalizePoly {m : ℕ}
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (f : MvPolynomial (Fin m) K) (hf : f ≠ 0) :
    MvPolynomial.map ((v.valuation K).integer.subtype) (scaleNormalizePoly v f hf) =
      ((f.coeff (exists_max_coeff v hf).choose)⁻¹) • f := by
  dsimp only [scaleNormalizePoly]
  rw [map_sum]
  trans ∑ s ∈ f.support,
      ((f.coeff (exists_max_coeff v hf).choose)⁻¹) • MvPolynomial.monomial s (f.coeff s)
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.smul_monomial]
    rfl
  · rw [← Finset.smul_sum, ← f.as_sum]

/-- Scaling a nonzero homogeneous polynomial `f` of degree `δ` to have `v`-integral coefficients
preserves homogeneity of degree `δ`. -/
theorem scaleNormalizePoly_isHomogeneous {m δ : ℕ}
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {f : MvPolynomial (Fin m) K} (hf : f ≠ 0) (hfh : f.IsHomogeneous δ) :
    (scaleNormalizePoly v f hf).IsHomogeneous δ := by
  intro s hs
  have hmap : ((MvPolynomial.map ((v.valuation K).integer.subtype)
      (scaleNormalizePoly v f hf)).coeff s) ≠ 0 := by
    rw [MvPolynomial.coeff_map]
    intro h0
    exact hs (Subtype.ext h0)
  rw [map_subtype_scaleNormalizePoly, MvPolynomial.coeff_smul, smul_eq_mul, mul_ne_zero_iff] at hmap
  exact hfh hmap.2

/-- The modulo-`v` reduction of a nonzero homogeneous polynomial of degree `δ` is homogeneous of
degree `δ`. -/
theorem reduceFormMod_isHomogeneous {m δ : ℕ}
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {f : MvPolynomial (Fin m) K} (hf : f ≠ 0) (hfh : f.IsHomogeneous δ) :
    (reduceFormMod v f hf).IsHomogeneous δ :=
  (scaleNormalizePoly_isHomogeneous v hf hfh).map (reduceMod v)

/-- The modulo-`v` reduction `reduceFormMod v f hf` of any nonzero polynomial `f` is nonzero
because at least one coefficient normalizes to `1`. -/
theorem reduceFormMod_ne_zero {m : ℕ}
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {f : MvPolynomial (Fin m) K} (hf : f ≠ 0) :
    reduceFormMod v f hf ≠ 0 := by
  intro h0
  let m₀ := (exists_max_coeff v hf).choose
  have hm₀_mem : m₀ ∈ f.support := (exists_max_coeff v hf).choose_spec.1
  have hm₀_ne : f.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀_mem
  have hc : (reduceFormMod v f hf).coeff m₀ = 0 := by rw [h0]; rfl
  rw [reduceFormMod, MvPolynomial.coeff_map] at hc
  have hcoeff1 : (scaleNormalizePoly v f hf).coeff m₀ = 1 := by
    apply Subtype.ext
    have hmap : (MvPolynomial.map (v.valuation K).integer.subtype
        (scaleNormalizePoly v f hf)).coeff m₀ =
        (((f.coeff m₀)⁻¹) • f).coeff m₀ :=
      congrArg (fun p : MvPolynomial (Fin m) K ↦ p.coeff m₀)
        (map_subtype_scaleNormalizePoly v f hf)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul,
      inv_mul_cancel₀ hm₀_ne] at hmap
    exact hmap
  rw [hcoeff1, map_one] at hc
  exact one_ne_zero hc

/-- If a nonzero vector `x` satisfies `f(x) = 0` for a nonzero homogeneous form `f`, then its
projective reduction `projReduceMod v x hx` lies in the projective zero locus of
`reduceFormMod v f hf` over the residue field of `v`. -/
theorem projReduceMod_mem_projectiveZeroSet {m δ : ℕ}
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {f : MvPolynomial (Fin m) K} (hf : f ≠ 0) (hfh : f.IsHomogeneous δ)
    {x : Fin m → K} (hx : x ≠ 0) (hxf : MvPolynomial.eval x f = 0) :
    projReduceMod v x hx ∈
      (reduceFormMod v f hf).projectiveZeroSet v.asIdeal.ResidueField := by
  dsimp only [projReduceMod]
  set r₀ := (exists_max_coord v hx).choose
  have hr₀_ne : x r₀ ≠ 0 := (exists_max_coord v hx).choose_spec.1
  have hr₀_max : ∀ r, FinitePlace.mk v (x r) ≤ FinitePlace.mk v (x r₀) :=
    (exists_max_coord v hx).choose_spec.2
  rw [(reduceFormMod_isHomogeneous v hf hfh).mem_projectiveZeroSet_mk_iff]
  let y : Fin m → (v.valuation K).integer := fun r ↦
    ⟨(x r₀)⁻¹ * x r, by
      rw [Valuation.mem_integer_iff, ← FinitePlace.mk_apply_le_one_iff, map_mul, map_inv₀]
      have hpos : 0 < FinitePlace.mk v (x r₀) := FinitePlace.pos_iff.mpr hr₀_ne
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact hr₀_max r⟩
  have hev0 : MvPolynomial.eval y (scaleNormalizePoly v f hf) = 0 := by
    apply Subtype.ext
    rw [eval_coe_map_subtype, map_subtype_scaleNormalizePoly, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.eval_C]
    have hy_smul : (fun r ↦ (y r : K)) = (x r₀)⁻¹ • x := rfl
    rw [hy_smul, hfh.eval_smul, hxf, mul_zero, mul_zero]
    rfl
  change MvPolynomial.eval (fun r ↦ reduceMod v (y r))
    (MvPolynomial.map (reduceMod v) (scaleNormalizePoly v f hf)) = 0
  have hred : MvPolynomial.eval (fun r ↦ reduceMod v (y r))
      (MvPolynomial.map (reduceMod v) (scaleNormalizePoly v f hf)) =
      reduceMod v (MvPolynomial.eval y (scaleNormalizePoly v f hf)) := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂,
      RingHom.comp_id]
  rw [hred, hev0, map_zero]

omit [NumberField K] in
private lemma isHomogeneous_pderiv_zero {n δ : ℕ} {f : MvPolynomial (Fin (n + 2)) K}
    (hfh : f.IsHomogeneous δ) :
    (MvPolynomial.pderiv (0 : Fin (n + 2)) f).IsHomogeneous (δ - 1) := by
  intro s hs
  have hs' : (s + Finsupp.single 0 1) ∈ f.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    apply hs
    rw [MvPolynomial.coeff_pderiv, h0, zero_mul]
  have hdeg := hfh (MvPolynomial.mem_support_iff.mp hs')
  rw [Finsupp.weight_apply] at hdeg ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
  rw [Finsupp.sum_fintype _ (fun _ c ↦ c) (fun _ ↦ rfl), ← Finsupp.degree_eq_sum] at hdeg ⊢
  rw [Finsupp.degree_eq_sum] at hdeg
  simp_rw [Finsupp.add_apply] at hdeg
  rw [Finset.sum_add_distrib] at hdeg
  have hsing : (∑ j : Fin (n + 2), Finsupp.single (0 : Fin (n + 2)) 1 j) = 1 := by
    simp [Finsupp.single_apply]
  rw [hsing, ← Finsupp.degree_eq_sum] at hdeg
  omega

/-- **Number-field `v`-adic local determinant bound**: if `s ≥ (k + n).choose n` points
`x i ∈ K^{n+2} \ {0}` lie on `V(f)`, share the same projective residue modulo `v`, and `x 0` is
`v`-smooth (`|∂_0 f(x 0)|_v = |f|_v * |x 0|_v ^ (δ - 1)`), then for any `s` homogeneous degree-`D`
forms `h j` that are `v`-integral,
`|det (h_j(x_i))|_v ≤ N(v) ^ (-(n * (k + n).choose (n + 1))) * ∏ i, |x_i|_v ^ D`. -/
theorem finitePlace_det_le_of_same_residue_smooth {n δ D k s : ℕ}
    (hks : (k + n).choose n ≤ s)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {f : MvPolynomial (Fin (n + 2)) K} (hfh : f.IsHomogeneous δ) (hf0 : f ≠ 0)
    {x : Fin s → Fin (n + 2) → K} (hx_ne : ∀ i, x i ≠ 0)
    (hx_f : ∀ i, MvPolynomial.eval (x i) f = 0)
    (h_same : ∀ i j, projReduceMod v (x i) (hx_ne i) = projReduceMod v (x j) (hx_ne j))
    (hs0 : 0 < s)
    (h_smooth : FinitePlace.mk v (MvPolynomial.eval (x ⟨0, hs0⟩) (MvPolynomial.pderiv 0 f)) =
      (⨆ m : f.support, FinitePlace.mk v (f.coeff m)) *
        (⨆ r : Fin (n + 2), FinitePlace.mk v (x ⟨0, hs0⟩ r)) ^ (δ - 1))
    (h : Fin s → MvPolynomial (Fin (n + 2)) K)
    (hh_hom : ∀ j, (h j).IsHomogeneous D)
    (hh_int : ∀ j m, FinitePlace.mk v ((h j).coeff m) ≤ 1) :
    FinitePlace.mk v ((Matrix.of (fun i j ↦ MvPolynomial.eval (x i) (h j))).det) ≤
      (v.asIdeal.absNorm : ℝ) ^ (-((n * (k + n).choose (n + 1) : ℕ) : ℤ)) *
        ∏ i : Fin s, (⨆ r : Fin (n + 2), FinitePlace.mk v (x i r)) ^ D := by
  let R := (v.valuation K).integer
  let 𝔪 : Ideal R := Valuation.ltIdeal (v.valuation K) 1
  let F : MvPolynomial (Fin (n + 2)) R := scaleNormalizePoly v f hf0
  have hF_hom : F.IsHomogeneous δ := scaleNormalizePoly_isHomogeneous v hf0 hfh
  let i₀ : Fin s := ⟨0, hs0⟩
  let m₀ := (exists_max_coeff v hf0).choose
  have hm₀_mem : m₀ ∈ f.support := (exists_max_coeff v hf0).choose_spec.1
  have hm₀_ne : f.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀_mem
  have hm₀_max : ∀ s, FinitePlace.mk v (f.coeff s) ≤ FinitePlace.mk v (f.coeff m₀) :=
    (exists_max_coeff v hf0).choose_spec.2
  have hsup_f : (⨆ m : f.support, FinitePlace.mk v (f.coeff m)) =
      FinitePlace.mk v (f.coeff m₀) := by
    have hne : Nonempty f.support := ⟨⟨m₀, hm₀_mem⟩⟩
    exact le_antisymm (ciSup_le fun m ↦ hm₀_max m.1)
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨m₀, hm₀_mem⟩ le_rfl)
  let r₀ := (exists_max_coord v (hx_ne i₀)).choose
  have hr₀_ne : x i₀ r₀ ≠ 0 := (exists_max_coord v (hx_ne i₀)).choose_spec.1
  have hr₀_max : ∀ r, FinitePlace.mk v (x i₀ r) ≤ FinitePlace.mk v (x i₀ r₀) :=
    (exists_max_coord v (hx_ne i₀)).choose_spec.2
  have hsup_x0 : (⨆ r : Fin (n + 2), FinitePlace.mk v (x i₀ r)) =
      FinitePlace.mk v (x i₀ r₀) :=
    le_antisymm (ciSup_le hr₀_max) (le_ciSup_of_le (Finite.bddAbove_range _) r₀ le_rfl)
  let y₀_init : Fin (n + 2) → R := fun r ↦
    ⟨(x i₀ r₀)⁻¹ * x i₀ r, by
      rw [Valuation.mem_integer_iff, ← FinitePlace.mk_apply_le_one_iff, map_mul, map_inv₀]
      have hpos : 0 < FinitePlace.mk v (x i₀ r₀) := FinitePlace.pos_iff.mpr hr₀_ne
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact hr₀_max r⟩
  have hFy₀ : MvPolynomial.eval y₀_init F = 0 := by
    apply Subtype.ext
    rw [eval_coe_map_subtype, map_subtype_scaleNormalizePoly, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.eval_C]
    change (f.coeff m₀)⁻¹ * MvPolynomial.eval ((x i₀ r₀)⁻¹ • x i₀) f = 0
    rw [hfh.eval_smul, hx_f i₀, mul_zero, mul_zero]
  have hpderiv_eval_eq : ∀ (c : K) (z : Fin (n + 2) → R),
      (fun r ↦ (z r : K)) = c • x i₀ →
      ((MvPolynomial.eval z (MvPolynomial.pderiv 0 F) : R) : K) =
        (f.coeff m₀)⁻¹ * (c ^ (δ - 1) * MvPolynomial.eval (x i₀) (MvPolynomial.pderiv 0 f)) := by
    intro c z hz
    rw [eval_coe_map_subtype, hz, ← MvPolynomial.pderiv_map, map_subtype_scaleNormalizePoly,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C,
      (isHomogeneous_pderiv_zero hfh).eval_smul]
  have hpderiv_unit_init : FinitePlace.mk v
      ((MvPolynomial.eval y₀_init (MvPolynomial.pderiv 0 F) : R) : K) = 1 := by
    rw [hpderiv_eval_eq (x i₀ r₀)⁻¹ y₀_init rfl, map_mul, map_mul, map_inv₀, map_pow, map_inv₀,
      h_smooth, hsup_f, hsup_x0]
    have hfpos : FinitePlace.mk v (f.coeff m₀) ≠ 0 := (FinitePlace.pos_iff.mpr hm₀_ne).ne'
    have hxpos : FinitePlace.mk v (x i₀ r₀) ≠ 0 := (FinitePlace.pos_iff.mpr hr₀_ne).ne'
    rw [inv_pow, mul_left_comm, inv_mul_cancel_left₀ hfpos, inv_mul_cancel₀ (pow_ne_zero _ hxpos)]
  -- Euler's identity yields a coordinate k₁ ≠ 0 with reduceMod v (y₀_init k₁) ≠ 0
  have hexists_k1 : ∃ k₁ : Fin (n + 2), k₁ ≠ 0 ∧ reduceMod v (y₀_init k₁) ≠ 0 := by
    by_contra hno
    push Not at hno
    have heuler := congrArg (MvPolynomial.eval y₀_init)
      (mvPolynomial_sum_X_mul_pderiv_eq_smul hF_hom)
    rw [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hFy₀, mul_zero] at heuler
    have hred_euler := congrArg (reduceMod v) heuler
    rw [map_sum, map_zero] at hred_euler
    simp_rw [map_mul, MvPolynomial.eval_X] at hred_euler
    rw [Fin.sum_univ_succ] at hred_euler
    have htail : ∑ j : Fin (n + 1), reduceMod v (y₀_init j.succ) *
        reduceMod v (MvPolynomial.eval y₀_init (MvPolynomial.pderiv j.succ F)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hno j.succ (Fin.succ_ne_zero j), zero_mul]
    rw [htail, add_zero] at hred_euler
    have hy0_ne : reduceMod v (y₀_init 0) ≠ 0 := by
      have hr0_eq0 : r₀ = 0 := by
        by_contra hne
        have h1 : y₀_init r₀ = 1 := Subtype.ext (inv_mul_cancel₀ hr₀_ne)
        have h0 := hno r₀ hne
        rw [h1, map_one] at h0
        exact one_ne_zero h0
      have h1 : y₀_init 0 = 1 := by rw [← hr0_eq0]; exact Subtype.ext (inv_mul_cancel₀ hr₀_ne)
      rw [h1, map_one]; exact one_ne_zero
    have hpd_ne : reduceMod v (MvPolynomial.eval y₀_init (MvPolynomial.pderiv 0 F)) ≠ 0 := by
      rw [ne_eq, reduceMod_eq_zero_iff]
      have h1 : v.valuation K ((MvPolynomial.eval y₀_init (MvPolynomial.pderiv 0 F) : R) : K) = 1 :=
        (FinitePlace.mk_apply_eq_one_iff v _).mp hpderiv_unit_init
      rw [h1]
      exact lt_irrefl _
    exact (mul_ne_zero hy0_ne hpd_ne) hred_euler
  rcases hexists_k1 with ⟨k₁, hk₁_ne0, hk₁_red_ne⟩
  -- For every i, x i k₁ achieves the max v-adic norm among coordinates of x i
  have hxk1_max : ∀ i : Fin s, x i k₁ ≠ 0 ∧
      ∀ r : Fin (n + 2), FinitePlace.mk v (x i r) ≤ FinitePlace.mk v (x i k₁) := by
    intro i
    let ri := (exists_max_coord v (hx_ne i)).choose
    have hri_ne : x i ri ≠ 0 := (exists_max_coord v (hx_ne i)).choose_spec.1
    have hri_max : ∀ r, FinitePlace.mk v (x i r) ≤ FinitePlace.mk v (x i ri) :=
      (exists_max_coord v (hx_ne i)).choose_spec.2
    have hsame_i := h_same i i₀
    dsimp only [projReduceMod] at hsame_i
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp hsame_i
    have huk1 := congrFun hu k₁
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at huk1
    have hred_ik1_ne : reduceMod v ⟨(x i ri)⁻¹ * x i k₁, by
        rw [Valuation.mem_integer_iff, ← FinitePlace.mk_apply_le_one_iff, map_mul, map_inv₀]
        have hpos : 0 < FinitePlace.mk v (x i ri) := FinitePlace.pos_iff.mpr hri_ne
        rw [inv_mul_le_iff₀ hpos, mul_one]
        exact hri_max k₁⟩ ≠ 0 := by
      intro h0
      rw [h0] at huk1
      exact hk₁_red_ne ((mul_eq_zero.mp huk1).resolve_left u.ne_zero)
    have hval1 : v.valuation K ((x i ri)⁻¹ * x i k₁) = 1 := by
      have hle : v.valuation K ((x i ri)⁻¹ * x i k₁) ≤ 1 := by
        rw [← FinitePlace.mk_apply_le_one_iff, map_mul, map_inv₀]
        have hpos : 0 < FinitePlace.mk v (x i ri) := FinitePlace.pos_iff.mpr hri_ne
        rw [inv_mul_le_iff₀ hpos, mul_one]
        exact hri_max k₁
      have hnotlt : ¬ v.valuation K ((x i ri)⁻¹ * x i k₁) < 1 :=
        fun hlt ↦ hred_ik1_ne ((reduceMod_eq_zero_iff v _).mpr hlt)
      exact le_antisymm hle (not_lt.mp hnotlt)
    have hfp1 : FinitePlace.mk v ((x i ri)⁻¹ * x i k₁) = 1 :=
      (FinitePlace.mk_apply_eq_one_iff v _).mpr hval1
    rw [map_mul, map_inv₀] at hfp1
    have heq_norm : FinitePlace.mk v (x i k₁) = FinitePlace.mk v (x i ri) := by
      have hpos : FinitePlace.mk v (x i ri) ≠ 0 := (FinitePlace.pos_iff.mpr hri_ne).ne'
      field_simp [hpos] at hfp1
      linarith
    have hk1_ne : x i k₁ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at heq_norm
      exact (FinitePlace.pos_iff.mpr hri_ne).ne heq_norm
    exact ⟨hk1_ne, fun r ↦ heq_norm ▸ hri_max r⟩
  -- Rescale every x i by (x i k₁)⁻¹ into R
  let y : Fin s → Fin (n + 2) → R := fun i r ↦
    ⟨(x i k₁)⁻¹ * x i r, by
      rw [Valuation.mem_integer_iff, ← FinitePlace.mk_apply_le_one_iff, map_mul, map_inv₀]
      have hpos : 0 < FinitePlace.mk v (x i k₁) := FinitePlace.pos_iff.mpr (hxk1_max i).1
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact (hxk1_max i).2 r⟩
  have hyk1 : ∀ i, y i k₁ = 1 := fun i ↦ Subtype.ext (inv_mul_cancel₀ (hxk1_max i).1)
  have hFy : ∀ i, MvPolynomial.eval (y i) F = 0 := by
    intro i
    apply Subtype.ext
    rw [eval_coe_map_subtype, map_subtype_scaleNormalizePoly, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.eval_C]
    change (f.coeff m₀)⁻¹ * MvPolynomial.eval ((x i k₁)⁻¹ • x i) f = 0
    rw [hfh.eval_smul, hx_f i, mul_zero, mul_zero]
  have hy_res : ∀ i j, y i j - y i₀ j ∈ 𝔪 := by
    intro i j
    rw [← reduceMod_eq_zero_iff_mem_ltIdeal, map_sub, sub_eq_zero]
    have hred_ne_i : (fun r ↦ reduceMod v (y i r)) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 k₁; rw [hyk1 i, map_one] at this; exact one_ne_zero this
    have hred_ne_0 : (fun r ↦ reduceMod v (y i₀ r)) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 k₁; rw [hyk1 i₀, map_one] at this; exact one_ne_zero this
    have hp_i := projReduceMod_eq_mk_of_mem_integer v (hx_ne i) (c := (x i k₁)⁻¹)
      (fun r ↦ (y i r).prop) hred_ne_i
    have hp_0 := projReduceMod_eq_mk_of_mem_integer v (hx_ne i₀) (c := (x i₀ k₁)⁻¹)
      (fun r ↦ (y i₀ r).prop) hred_ne_0
    have hmk_eq :
        Projectivization.mk v.asIdeal.ResidueField (fun r ↦ reduceMod v (y i r)) hred_ne_i =
        Projectivization.mk v.asIdeal.ResidueField (fun r ↦ reduceMod v (y i₀ r)) hred_ne_0 := by
      rw [← hp_i, ← hp_0, h_same i i₀]
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp hmk_eq
    have hu1 := congrFun hu k₁
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, hyk1 i, hyk1 i₀, map_one, mul_one] at hu1
    have huj := congrFun hu j
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, hu1, one_mul] at huj
    exact huj.symm
  have hunit_y0 : IsUnit (MvPolynomial.eval (y i₀) (MvPolynomial.pderiv 0 F)) := by
    refine (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (v.valuation K))).mpr ?_
    rw [← FinitePlace.mk_apply_eq_one_iff]
    change FinitePlace.mk v ((MvPolynomial.eval (y i₀) (MvPolynomial.pderiv 0 F) : R) : K) = 1
    rw [hpderiv_eval_eq (x i₀ k₁)⁻¹ (y i₀) rfl, map_mul, map_mul, map_inv₀, map_pow, map_inv₀,
      h_smooth, hsup_f]
    have hsup_eq : (⨆ r : Fin (n + 2), FinitePlace.mk v (x i₀ r)) =
        FinitePlace.mk v (x i₀ k₁) :=
      le_antisymm (ciSup_le (hxk1_max i₀).2) (le_ciSup_of_le (Finite.bddAbove_range _) k₁ le_rfl)
    rw [hsup_eq]
    have hfpos : FinitePlace.mk v (f.coeff m₀) ≠ 0 := (FinitePlace.pos_iff.mpr hm₀_ne).ne'
    have hxpos : FinitePlace.mk v (x i₀ k₁) ≠ 0 := (FinitePlace.pos_iff.mpr (hxk1_max i₀).1).ne'
    rw [inv_pow, mul_left_comm, inv_mul_cancel_left₀ hfpos, inv_mul_cancel₀ (pow_ne_zero _ hxpos)]
  let hR : Fin s → MvPolynomial (Fin (n + 2)) R := fun j ↦
    ∑ m ∈ (h j).support, MvPolynomial.monomial m
      ⟨(h j).coeff m, (FinitePlace.mk_apply_le_one_iff v _).mp (hh_int j m)⟩
  have hhR_map : ∀ j, MvPolynomial.map R.subtype (hR j) = h j := by
    intro j
    dsimp only [hR]
    rw [map_sum]
    conv_rhs => rw [(h j).as_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.map_monomial]; rfl
  let My : Matrix (Fin s) (Fin s) R := Matrix.of fun i j ↦ MvPolynomial.eval (y i) (hR j)
  have hdet_mem : My.det ∈ 𝔪 ^ (n * (k + n).choose (n + 1)) :=
    eval_det_mem_ideal_pow_of_smooth_residue 𝔪 hks F hk₁_ne0
      (hFy i₀) hFy (hyk1 i₀) hyk1 hy_res hunit_y0 hR
  have hdet_v_le := finitePlace_le_absNorm_zpow_of_mem_ltIdeal_pow v hdet_mem
  have hrow_scale : ∀ i j,
      MvPolynomial.eval (x i) (h j) = (x i k₁) ^ D * ((My i j : R) : K) := by
    intro i j
    dsimp only [My, Matrix.of_apply]
    rw [eval_coe_map_subtype, hhR_map j]
    change MvPolynomial.eval (x i) (h j) =
      (x i k₁) ^ D * MvPolynomial.eval ((x i k₁)⁻¹ • x i) (h j)
    rw [(hh_hom j).eval_smul, inv_pow,
      mul_inv_cancel_left₀ (pow_ne_zero D (hxk1_max i).1)]
  let Mx : Matrix (Fin s) (Fin s) K := Matrix.of fun i j ↦ MvPolynomial.eval (x i) (h j)
  have hdet_scale : Mx.det = (∏ i : Fin s, (x i k₁) ^ D) * ((My.det : R) : K) := by
    have hmat : Mx = Matrix.diagonal (fun i : Fin s ↦ (x i k₁) ^ D) *
        R.subtype.mapMatrix My := by
      ext i j
      simp [Mx, Matrix.diagonal_mul, hrow_scale]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det]
    rfl
  change FinitePlace.mk v Mx.det ≤ _
  rw [hdet_scale, map_mul, map_prod]
  simp_rw [map_pow]
  have hsup_eq_all : ∀ i : Fin s,
      FinitePlace.mk v (x i k₁) = ⨆ r : Fin (n + 2), FinitePlace.mk v (x i r) := fun i ↦
    (le_antisymm (ciSup_le (hxk1_max i).2)
      (le_ciSup_of_le (Finite.bddAbove_range _) k₁ le_rfl)).symm
  simp_rw [hsup_eq_all]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right hdet_v_le (Finset.prod_nonneg fun i _ ↦ ?_)
  exact pow_nonneg (Real.iSup_nonneg fun r ↦ AbsoluteValue.nonneg (FinitePlace.mk v).1 _) D

end NumberFieldLocalDet

end NumberField

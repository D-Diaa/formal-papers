module

public import PaperLib.Analysis.QuantitativeRectifiability.DyadicCubes
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# Coordinate Partial Derivatives, Slope Averages, and Martingale Energy

This module defines the coordinate partial derivatives `partialDeriv g i m` of a `1`-Lipschitz
map `g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))`, their cube averages
`slopeAvgMap g U`, the comparison lemma against any affine approximation on `11 Q` via
Rademacher's finite-difference limit, and the Pythagorean martingale energy drop inequality.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace MeasureTheory

section PartialDerivatives

variable {n : ℕ}

/-- Coordinate partial derivative `∂_m (g_i)` on `Fin n → ℝ`, evaluated via `lineDeriv`. -/
def partialDeriv (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) (m : Fin n) (u : Fin n → ℝ) : ℝ :=
  lineDeriv ℝ (fun x : Fin n → ℝ ↦ g (WithLp.toLp 2 x) i) u (Pi.single m (1 : ℝ))

lemma lipschitzWith_coord_comp_toLp
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) (i : Fin (n + 1)) :
    LipschitzWith ⟨Real.sqrt n, Real.sqrt_nonneg n⟩
      (fun x : Fin n → ℝ ↦ g (WithLp.toLp 2 x) i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq]
  have h1 : |g (WithLp.toLp 2 x) i - g (WithLp.toLp 2 y) i| ≤
      ‖g (WithLp.toLp 2 x) - g (WithLp.toLp 2 y)‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (g (WithLp.toLp 2 x) - g (WithLp.toLp 2 y)) i
  have h2 : ‖g (WithLp.toLp 2 x) - g (WithLp.toLp 2 y)‖ ≤
      ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := by
    simpa using hg.norm_sub_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  have h3 : ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ≤ Real.sqrt n * dist x y := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ m : Fin n, ‖(WithLp.toLp 2 x - WithLp.toLp 2 y) m‖ ^ 2 ≤
        (n : ℝ) * (dist x y) ^ 2 := by
      calc ∑ m : Fin n, ‖(WithLp.toLp 2 x - WithLp.toLp 2 y) m‖ ^ 2
          ≤ ∑ _m : Fin n, (dist x y) ^ 2 := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have hm : ‖(WithLp.toLp 2 x - WithLp.toLp 2 y) m‖ ≤ dist x y := by
              rw [dist_eq_norm]
              simpa [PiLp.sub_apply] using norm_le_pi_norm (x - y) m
            exact pow_le_pow_left₀ (norm_nonneg _) hm 2
        _ = (n : ℝ) * (dist x y) ^ 2 := by simp
    calc √(∑ m : Fin n, ‖(WithLp.toLp 2 x - WithLp.toLp 2 y) m‖ ^ 2)
        ≤ √((n : ℝ) * (dist x y) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = √n * dist x y := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq dist_nonneg]
  exact (h1.trans h2).trans h3

lemma abs_partialDeriv_le_one
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) (i : Fin (n + 1)) (m : Fin n) (u : Fin n → ℝ) :
    |partialDeriv g i m u| ≤ 1 := by
  have h1d : LipschitzWith 1
      (fun t : ℝ ↦ g (WithLp.toLp 2 (u + t • Pi.single m (1 : ℝ))) i) := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    let ps : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (u + s • Pi.single m (1 : ℝ))
    let pt : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (u + t • Pi.single m (1 : ℝ))
    have h1 : |g ps i - g pt i| ≤ ‖g ps - g pt‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (g ps - g pt) i
    have h2 : ‖g ps - g pt‖ ≤ ‖ps - pt‖ := by
      have := hg.norm_sub_le ps pt
      simpa only [NNReal.coe_one, one_mul] using this
    have h3 : ‖ps - pt‖ = |s - t| := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ l : Fin n, ‖(ps - pt) l‖ ^ 2 = (s - t) ^ 2 := by
        rw [Finset.sum_eq_single m]
        · simp [ps, pt, Real.norm_eq_abs, sq_abs]
        · intro l _ hlm
          simp [ps, pt, hlm]
        · intro hm
          exact absurd (Finset.mem_univ m) hm
      rw [hsum, Real.sqrt_sq_eq_abs]
    exact (h1.trans h2).trans_eq h3
  have hderiv := norm_deriv_le_of_lipschitz h1d (x₀ := (0 : ℝ))
  simpa [partialDeriv, lineDeriv, Real.norm_eq_abs] using hderiv

lemma aestronglyMeasurable_partialDeriv
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) (i : Fin (n + 1)) (m : Fin n) (μ : Measure (Fin n → ℝ)) :
    AEStronglyMeasurable (partialDeriv g i m) μ :=
  aestronglyMeasurable_lineDeriv (lipschitzWith_coord_comp_toLp hg i).continuous μ

lemma integrableOn_partialDeriv
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) (i : Fin (n + 1)) (m : Fin n) {U : Set (Fin n → ℝ)}
    (hU : volume U ≠ ⊤) :
    IntegrableOn (partialDeriv g i m) U volume := by
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hU⟩
  exact Integrable.of_bound (aestronglyMeasurable_partialDeriv hg i m _) 1
    (Eventually.of_forall fun u ↦ by
      simpa [Real.norm_eq_abs] using abs_partialDeriv_le_one hg i m u)

end PartialDerivatives

section SlopeAverage

variable {n : ℕ}

/-- Matrix entry `(i, m)` of the average slope of `g` on `U`. -/
def slopeAvgEntry (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (U : Set (Fin n → ℝ)) (i : Fin (n + 1)) (m : Fin n) : ℝ :=
  (volume.real U)⁻¹ * ∫ u in U, partialDeriv g i m u

/-- Frobenius norm squared of an `(n + 1) × n` real matrix. -/
def frobNormSq (A : Fin (n + 1) → Fin n → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), ∑ m : Fin n, (A i m) ^ 2

@[simp]
lemma frobNormSq_zero : frobNormSq (0 : Fin (n + 1) → Fin n → ℝ) = 0 := by
  simp [frobNormSq]

lemma frobNormSq_nonneg (A : Fin (n + 1) → Fin n → ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Linear map associated to an `(n + 1) × n` real matrix between Euclidean spaces. -/
def matrixToCLM (A : Fin (n + 1) → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ ∑ m : Fin n, A i m * v m
      map_add' := fun v w ↦ by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext i
        simp [Finset.mul_sum, mul_left_comm] }

@[simp]
lemma matrixToCLM_apply (A : Fin (n + 1) → Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 1)) :
    matrixToCLM A v i = ∑ m : Fin n, A i m * v m := rfl

lemma matrixToCLM_sub (A B : Fin (n + 1) → Fin n → ℝ) :
    matrixToCLM A - matrixToCLM B = matrixToCLM (fun i m ↦ A i m - B i m) := by
  ext v i
  simp [sub_mul, Finset.sum_sub_distrib]

lemma clm_eq_matrixToCLM (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    L = matrixToCLM (fun i m ↦ L (WithLp.toLp 2 (Pi.single m (1 : ℝ))) i) := by
  ext v i
  have hv : v = ∑ m : Fin n, (v m) • WithLp.toLp 2 (Pi.single m (1 : ℝ)) := by
    ext l
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, matrixToCLM_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

lemma norm_matrixToCLM_le_frob (A : Fin (n + 1) → Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖matrixToCLM A v‖ ≤ Real.sqrt (frobNormSq A) * ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  rw [← Real.sqrt_mul (frobNormSq_nonneg A)]
  refine Real.sqrt_le_sqrt ?_
  have hcs : ∀ i : Fin (n + 1),
      (∑ m : Fin n, A i m * v m) ^ 2 ≤
        (∑ m : Fin n, (A i m) ^ 2) * (∑ m : Fin n, ‖v m‖ ^ 2) := by
    intro i
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun m ↦ A i m) (fun m ↦ v m)
  calc ∑ i : Fin (n + 1), ‖matrixToCLM A v i‖ ^ 2
      = ∑ i : Fin (n + 1), (∑ m : Fin n, A i m * v m) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ i : Fin (n + 1), (∑ m : Fin n, (A i m) ^ 2) * (∑ m : Fin n, ‖v m‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hcs i
    _ = frobNormSq A * ∑ m : Fin n, ‖v m‖ ^ 2 := by
        rw [← Finset.sum_mul]
        rfl

/-- The average slope linear map of `g` on a set `U ⊆ Fin n → ℝ`. -/
def slopeAvgMap (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (U : Set (Fin n → ℝ)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  matrixToCLM (slopeAvgEntry g U)

@[simp]
lemma slopeAvgMap_apply (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (U : Set (Fin n → ℝ)) (v : EuclideanSpace ℝ (Fin n)) (i : Fin (n + 1)) :
    slopeAvgMap g U v i = ∑ m : Fin n, slopeAvgEntry g U i m * v m := rfl

lemma norm_slopeAvgMap_sub_le_frob
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (U V : Set (Fin n → ℝ)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖slopeAvgMap g U v - slopeAvgMap g V v‖ ≤
      Real.sqrt (frobNormSq (fun i m ↦ slopeAvgEntry g U i m - slopeAvgEntry g V i m)) * ‖v‖ := by
  have hsub : slopeAvgMap g U v - slopeAvgMap g V v =
      matrixToCLM (fun i m ↦ slopeAvgEntry g U i m - slopeAvgEntry g V i m) v := by
    rw [← sub_apply, slopeAvgMap, slopeAvgMap, matrixToCLM_sub]
  rw [hsub]
  exact norm_matrixToCLM_le_frob _ v

end SlopeAverage

section SlopeComparison

variable {n : ℕ}

private lemma volume_real_slab_mul {j : ℕ} (k : Fin n → ℤ) (m : Fin n) {a b : ℝ} (hab : a ≤ b) :
    let S : Set (Fin n → ℝ) :=
      Set.univ.pi fun l ↦
        if l = m then Set.Ico a b
        else Set.Ico ((k l : ℝ) * dyadicScale j) (((k l : ℝ) + 1) * dyadicScale j)
    volume.real S * dyadicScale j = (b - a) * (dyadicScale j) ^ n := by
  intro S
  have hs := dyadicScale_nonneg j
  have hvol : volume S =
      ∏ l : Fin n, if l = m then ENNReal.ofReal (b - a) else ENNReal.ofReal (dyadicScale j) := by
    rw [show S = Set.univ.pi _ from rfl, volume_pi_pi]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    by_cases hlm : l = m
    · simp [hlm, Real.volume_Ico]
    · simp only [hlm, ↓reduceIte, Real.volume_Ico]
      congr 1
      ring
  have hmul_enn : volume S * ENNReal.ofReal (dyadicScale j) =
      ENNReal.ofReal ((b - a) * (dyadicScale j) ^ n) := by
    rw [hvol]
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
      (fun l ↦ if l = m then ENNReal.ofReal (b - a) else ENNReal.ofReal (dyadicScale j))
      (Finset.mem_univ m)
    rw [← hsplit]
    simp only [↓reduceIte]
    have herase : (∏ l ∈ Finset.univ.erase m,
        if l = m then ENNReal.ofReal (b - a) else ENNReal.ofReal (dyadicScale j)) =
        ∏ _l ∈ Finset.univ.erase m, ENNReal.ofReal (dyadicScale j) := by
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      simp [(Finset.mem_erase.mp hl).1]
    rw [herase]
    have hfull : ENNReal.ofReal (dyadicScale j) *
        ∏ _l ∈ Finset.univ.erase m, ENNReal.ofReal (dyadicScale j) =
        ∏ _l : Fin n, ENNReal.ofReal (dyadicScale j) :=
      Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
        (fun _ ↦ ENNReal.ofReal (dyadicScale j)) (Finset.mem_univ m)
    calc ENNReal.ofReal (b - a) *
            (∏ _l ∈ Finset.univ.erase m, ENNReal.ofReal (dyadicScale j)) *
            ENNReal.ofReal (dyadicScale j)
        = ENNReal.ofReal (b - a) *
            (ENNReal.ofReal (dyadicScale j) *
              ∏ _l ∈ Finset.univ.erase m, ENNReal.ofReal (dyadicScale j)) := by ring
      _ = ENNReal.ofReal (b - a) * ∏ _l : Fin n, ENNReal.ofReal (dyadicScale j) := by
          rw [hfull]
      _ = ENNReal.ofReal (b - a) * ENNReal.ofReal ((dyadicScale j) ^ n) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hs]
      _ = ENNReal.ofReal ((b - a) * (dyadicScale j) ^ n) := by
          rw [ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
  have hS_fin : volume S ≠ ⊤ := by
    rw [hvol]
    refine ENNReal.prod_ne_top fun l _ ↦ ?_
    by_cases hlm : l = m <;> simp [hlm]
  have htoReal := congrArg ENNReal.toReal hmul_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab) (pow_nonneg hs n))] at htoReal
  exact htoReal

/-- Entrywise comparison between `slopeAvgEntry g Q` and the linear part of any affine
approximation `b + L` to `g` on `11 Q`, proved via Rademacher's finite-difference limit and
boundary slabs. -/
theorem abs_slopeAvgEntry_sub_linear_le
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) {j : ℕ} {k : Fin n → ℤ}
    {b : EuclideanSpace ℝ (Fin (n + 1))}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {ε : ℝ}
    (happrox : ∀ u ∈ dyadicDilate11 n j k,
      ‖g (WithLp.toLp 2 u) - (b + L (WithLp.toLp 2 u))‖ ≤ ε * dyadicScale j)
    (i : Fin (n + 1)) (m : Fin n) :
    |slopeAvgEntry g (dyadicCube n j k) i m -
        L (WithLp.toLp 2 (Pi.single m (1 : ℝ))) i| ≤ 2 * ε := by
  let Q := dyadicCube n j k
  let s := dyadicScale j
  have hs : 0 < s := dyadicScale_pos j
  have hQ_meas : MeasurableSet Q := measurableSet_dyadicCube n j k
  have hQ_fin : volume Q ≠ ⊤ := by rw [volume_dyadicCube]; exact ENNReal.ofReal_ne_top
  have hQ_vol : volume.real Q = s ^ n := volume_real_dyadicCube n j k
  have hQ_vol_pos : 0 < volume.real Q := by rw [hQ_vol]; positivity
  let e : Fin n → ℝ := Pi.single m (1 : ℝ)
  let c_L : ℝ := L (WithLp.toLp 2 e) i
  let f : (Fin n → ℝ) → ℝ := fun u ↦ g (WithLp.toLp 2 u) i - (b + L (WithLp.toLp 2 u)) i
  have hf_lip : ∃ C : ℝ≥0, LipschitzWith C f := by
    have h1 := lipschitzWith_coord_comp_toLp hg i
    let ell : (Fin n → ℝ) →L[ℝ] ℝ :=
      { toFun := fun u ↦ L (WithLp.toLp 2 u) i
        map_add' := fun u v ↦ by simp [map_add]
        map_smul' := fun r u ↦ by simp [map_smul]
        cont := by fun_prop }
    have h2 : LipschitzWith ‖ell‖₊ (fun u ↦ (b + L (WithLp.toLp 2 u)) i) := by
      refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      simp only [PiLp.add_apply, Real.dist_eq, add_sub_add_left_eq_sub, coe_nnNorm]
      have := ell.lipschitzWith.dist_le_mul u v
      simpa [ell, Real.dist_eq] using this
    exact ⟨⟨Real.sqrt n, Real.sqrt_nonneg n⟩ + ‖ell‖₊, h1.sub h2⟩
  obtain ⟨C_f, hCf⟩ := hf_lip
  have hf_bound : ∀ u ∈ dyadicDilate11 n j k, |f u| ≤ ε * s := by
    intro u hu
    have hcoord : |f u| ≤ ‖g (WithLp.toLp 2 u) - (b + L (WithLp.toLp 2 u))‖ := by
      simpa [f, PiLp.sub_apply] using
        PiLp.norm_apply_le (g (WithLp.toLp 2 u) - (b + L (WithLp.toLp 2 u))) i
    exact hcoord.trans (happrox u hu)
  have hf_lineDeriv_ae : ∀ᵐ u ∂volume,
      lineDeriv ℝ f u e = partialDeriv g i m u - c_L := by
    filter_upwards [(lipschitzWith_coord_comp_toLp hg i).ae_lineDifferentiableAt e] with u hu
    have hfun : (fun t : ℝ ↦ f (u + t • e)) =
        (fun t : ℝ ↦
          g (WithLp.toLp 2 (u + t • e)) i - (b i + L (WithLp.toLp 2 u) i + t * c_L)) := by
      ext t
      have htoLp : WithLp.toLp 2 (u + t • e) = WithLp.toLp 2 u + t • WithLp.toLp 2 e := rfl
      simp only [f, PiLp.add_apply, htoLp, map_add, map_smul, PiLp.smul_apply, smul_eq_mul, c_L]
      ring
    have haff : HasDerivAt (fun t : ℝ ↦ b i + L (WithLp.toLp 2 u) i + t * c_L) c_L 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c_L).const_add (b i + L (WithLp.toLp 2 u) i)
    simp only [lineDeriv, partialDeriv, hfun]
    exact (hu.hasLineDerivAt.sub haff).deriv
  have hind : Integrable (Q.indicator (fun _ : Fin n → ℝ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (C := (1 : ℝ)) (by exact hQ_fin)).integrable_indicator hQ_meas
  have htend := hCf.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul (μ := volume) hind e
  have hlim_eq : (∫ x, lineDeriv ℝ f x e * Q.indicator (fun _ ↦ (1 : ℝ)) x) =
      (∫ x in Q, partialDeriv g i m x) - s ^ n * c_L := by
    have h1 : (∫ x, lineDeriv ℝ f x e * Q.indicator (fun _ ↦ (1 : ℝ)) x) =
        ∫ x in Q, lineDeriv ℝ f x e := by
      rw [← integral_indicator hQ_meas]
      congr 1
      ext x
      by_cases hx : x ∈ Q <;> simp [hx]
    rw [h1]
    have h2 : (∫ x in Q, lineDeriv ℝ f x e) = ∫ x in Q, (partialDeriv g i m x - c_L) :=
      setIntegral_congr_ae hQ_meas (hf_lineDeriv_ae.mono fun x hx _ ↦ hx)
    rw [h2, integral_sub (integrableOn_partialDeriv hg i m hQ_fin) (integrableOn_const hQ_fin),
      setIntegral_const, smul_eq_mul, hQ_vol]
  have hbound_t : ∀ t ∈ Set.Ioo (0 : ℝ) s,
      ‖∫ x, (t⁻¹ • (f (x + t • e) - f x)) * Q.indicator (fun _ ↦ (1 : ℝ)) x‖ ≤
        2 * ε * s ^ n := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hts : t < s := ht.2
    let Q' : Set (Fin n → ℝ) :=
      Set.univ.pi fun l ↦
        if l = m then Set.Ico ((k m : ℝ) * s + t) (((k m : ℝ) + 1) * s + t)
        else Set.Ico ((k l : ℝ) * s) (((k l : ℝ) + 1) * s)
    let S_lo : Set (Fin n → ℝ) :=
      Set.univ.pi fun l ↦
        if l = m then Set.Ico ((k m : ℝ) * s) ((k m : ℝ) * s + t)
        else Set.Ico ((k l : ℝ) * s) (((k l : ℝ) + 1) * s)
    let S_mid : Set (Fin n → ℝ) :=
      Set.univ.pi fun l ↦
        if l = m then Set.Ico ((k m : ℝ) * s + t) (((k m : ℝ) + 1) * s)
        else Set.Ico ((k l : ℝ) * s) (((k l : ℝ) + 1) * s)
    let S_hi : Set (Fin n → ℝ) :=
      Set.univ.pi fun l ↦
        if l = m then Set.Ico (((k m : ℝ) + 1) * s) (((k m : ℝ) + 1) * s + t)
        else Set.Ico ((k l : ℝ) * s) (((k l : ℝ) + 1) * s)
    have hpre : (fun x : Fin n → ℝ ↦ x + t • e) ⁻¹' Q' = Q := by
      ext x
      simp only [Set.mem_preimage, Q', Q, mem_dyadicCube_iff, Set.mem_univ_pi, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, e]
      refine forall_congr' fun l ↦ ?_
      by_cases hlm : l = m
      · subst hlm
        simp only [↓reduceIte, Pi.single_eq_same, mul_one, Set.mem_Ico]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      · simp [hlm, s]
    have hQ_decomp : Q = S_lo ∪ S_mid := by
      ext x
      simp only [Q, mem_dyadicCube_iff, S_lo, S_mid, Set.mem_union, Set.mem_univ_pi]
      constructor
      · intro hx
        by_cases hlt : x m < (k m : ℝ) * s + t
        · left
          intro l
          have hl := hx l
          by_cases hlm : l = m
          · subst hlm; simp only [↓reduceIte, Set.mem_Ico] at hl ⊢; exact ⟨hl.1, hlt⟩
          · simp only [hlm, ↓reduceIte]; exact hl
        · right
          intro l
          have hl := hx l
          by_cases hlm : l = m
          · subst hlm
            simp only [↓reduceIte, Set.mem_Ico] at hl ⊢
            exact ⟨not_lt.mp hlt, hl.2⟩
          · simp only [hlm, ↓reduceIte]; exact hl
      · rintro (hx | hx) l
        · have hl := hx l
          by_cases hlm : l = m
          · subst hlm; simp only [↓reduceIte, Set.mem_Ico] at hl ⊢; exact ⟨hl.1, by linarith⟩
          · simp only [hlm, ↓reduceIte] at hl; exact hl
        · have hl := hx l
          by_cases hlm : l = m
          · subst hlm; simp only [↓reduceIte, Set.mem_Ico] at hl ⊢; exact ⟨by linarith, hl.2⟩
          · simp only [hlm, ↓reduceIte] at hl; exact hl
    have hQ'_decomp : Q' = S_mid ∪ S_hi := by
      ext x
      simp only [Q', S_mid, S_hi, Set.mem_union, Set.mem_univ_pi]
      constructor
      · intro hx
        by_cases hlt : x m < ((k m : ℝ) + 1) * s
        · left
          intro l
          have hl := hx l
          by_cases hlm : l = m
          · subst hlm; simp only [↓reduceIte, Set.mem_Ico] at hl ⊢; exact ⟨hl.1, hlt⟩
          · simp only [hlm, ↓reduceIte] at hl ⊢; exact hl
        · right
          intro l
          have hl := hx l
          by_cases hlm : l = m
          · subst hlm
            simp only [↓reduceIte, Set.mem_Ico] at hl ⊢
            exact ⟨not_lt.mp hlt, hl.2⟩
          · simp only [hlm, ↓reduceIte] at hl ⊢; exact hl
      · rintro (hx | hx) l
        · have hl := hx l
          by_cases hlm : l = m
          · subst hlm; simp only [↓reduceIte, Set.mem_Ico] at hl ⊢; exact ⟨hl.1, by linarith⟩
          · simp only [hlm, ↓reduceIte] at hl ⊢; exact hl
        · have hl := hx l
          by_cases hlm : l = m
          · subst hlm; simp only [↓reduceIte, Set.mem_Ico] at hl ⊢; exact ⟨by linarith, hl.2⟩
          · simp only [hlm, ↓reduceIte] at hl ⊢; exact hl
    have hdisj1 : Disjoint S_lo S_mid := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 := hx1 m (Set.mem_univ m)
      have h2 := hx2 m (Set.mem_univ m)
      simp only [↓reduceIte, Set.mem_Ico] at h1 h2
      linarith
    have hdisj2 : Disjoint S_mid S_hi := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 := hx1 m (Set.mem_univ m)
      have h2 := hx2 m (Set.mem_univ m)
      simp only [↓reduceIte, Set.mem_Ico] at h1 h2
      linarith
    have hSlo_sub : S_lo ⊆ dyadicDilate11 n j k := by
      intro x hx l _
      have hl := hx l (Set.mem_univ l)
      by_cases hlm : l = m
      · subst hlm
        simp only [↓reduceIte, Set.mem_Ico] at hl ⊢
        constructor <;> nlinarith
      · simp only [hlm, ↓reduceIte, Set.mem_Ico] at hl ⊢
        constructor <;> nlinarith
    have hShi_sub : S_hi ⊆ dyadicDilate11 n j k := by
      intro x hx l _
      have hl := hx l (Set.mem_univ l)
      by_cases hlm : l = m
      · subst hlm
        simp only [↓reduceIte, Set.mem_Ico] at hl ⊢
        constructor <;> nlinarith
      · simp only [hlm, ↓reduceIte, Set.mem_Ico] at hl ⊢
        constructor <;> nlinarith
    have hSmid_sub : S_mid ⊆ dyadicDilate11 n j k :=
      (Set.subset_union_right.trans hQ_decomp.symm.subset).trans
        (dyadicCube_subset_dyadicDilate11 n j k)
    have hD_fin : volume (dyadicDilate11 n j k) ≠ ⊤ := by
      rw [volume_dyadicDilate11]; exact ENNReal.ofReal_ne_top
    have hf_intD : IntegrableOn f (dyadicDilate11 n j k) volume := by
      have hfin : IsFiniteMeasure (volume.restrict (dyadicDilate11 n j k)) :=
        ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hD_fin⟩
      refine Integrable.of_bound hCf.continuous.aestronglyMeasurable (ε * s) ?_
      rw [ae_restrict_iff' (measurableSet_dyadicDilate11 n j k)]
      exact Eventually.of_forall fun u hu ↦ by simpa [Real.norm_eq_abs] using hf_bound u hu
    have hSlo_meas : MeasurableSet S_lo :=
      MeasurableSet.univ_pi fun l ↦ by by_cases h : l = m <;> simp [h, measurableSet_Ico]
    have hSmid_meas : MeasurableSet S_mid :=
      MeasurableSet.univ_pi fun l ↦ by by_cases h : l = m <;> simp [h, measurableSet_Ico]
    have hShi_meas : MeasurableSet S_hi :=
      MeasurableSet.univ_pi fun l ↦ by by_cases h : l = m <;> simp [h, measurableSet_Ico]
    have hshift : ∫ x in Q, f (x + t • e) = ∫ y in Q', f y := by
      have hmp := measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (t • e)
      have h := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight (t • e)) f Q'
      rw [hpre] at h
      exact h
    have hint_diff : (∫ x, (t⁻¹ • (f (x + t • e) - f x)) * Q.indicator (fun _ ↦ (1 : ℝ)) x) =
        t⁻¹ * ((∫ y in S_hi, f y) - ∫ x in S_lo, f x) := by
      have h1 : (∫ x, (t⁻¹ • (f (x + t • e) - f x)) * Q.indicator (fun _ ↦ (1 : ℝ)) x) =
          ∫ x in Q, t⁻¹ * (f (x + t • e) - f x) := by
        rw [← integral_indicator hQ_meas]
        congr 1
        ext x
        by_cases hx : x ∈ Q <;> simp [hx, smul_eq_mul]
      rw [h1, integral_const_mul]
      congr 1
      have hQ'_sub : Q' ⊆ dyadicDilate11 n j k := by
        rw [hQ'_decomp]; exact Set.union_subset hSmid_sub hShi_sub
      have hint_Q' : IntegrableOn f Q' volume := hf_intD.mono_set hQ'_sub
      have hint_shift : IntegrableOn (fun x ↦ f (x + t • e)) Q volume := by
        have hmp := measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (t • e)
        rw [← hpre]
        exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight (t • e))).mpr hint_Q'
      have hint_Q : IntegrableOn f Q volume :=
        hf_intD.mono_set (dyadicCube_subset_dyadicDilate11 n j k)
      rw [integral_sub hint_shift hint_Q, hshift, hQ'_decomp, hQ_decomp,
        setIntegral_union hdisj2 hShi_meas (hf_intD.mono_set hSmid_sub)
          (hf_intD.mono_set hShi_sub),
        setIntegral_union hdisj1 hSmid_meas (hf_intD.mono_set hSlo_sub)
          (hf_intD.mono_set hSmid_sub)]
      ring
    rw [hint_diff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
    have hhi_le : |∫ y in S_hi, f y| ≤ (ε * s) * volume.real S_hi := by
      have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S_hi) (f := f)
        (C := ε * s)
        (lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hD_fin (measure_mono hShi_sub)))
        (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hf_bound y (hShi_sub hy))
      simpa [Real.norm_eq_abs, mul_comm] using h
    have hlo_le : |∫ x in S_lo, f x| ≤ (ε * s) * volume.real S_lo := by
      have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S_lo) (f := f)
        (C := ε * s)
        (lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hD_fin (measure_mono hSlo_sub)))
        (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hf_bound x (hSlo_sub hx))
      simpa [Real.norm_eq_abs, mul_comm] using h
    have hvol_hi : volume.real S_hi * s = t * s ^ n := by
      have h := volume_real_slab_mul (j := j) k m
        (a := ((k m : ℝ) + 1) * s) (b := ((k m : ℝ) + 1) * s + t) (by linarith)
      simpa only [add_sub_cancel_left] using h
    have hvol_lo : volume.real S_lo * s = t * s ^ n := by
      have h := volume_real_slab_mul (j := j) k m
        (a := (k m : ℝ) * s) (b := (k m : ℝ) * s + t) (by linarith)
      simpa only [add_sub_cancel_left] using h
    have hhi_eq : (ε * s) * volume.real S_hi = ε * (t * s ^ n) := by
      calc (ε * s) * volume.real S_hi = ε * (volume.real S_hi * s) := by ring
        _ = ε * (t * s ^ n) := by rw [hvol_hi]
    have hlo_eq : (ε * s) * volume.real S_lo = ε * (t * s ^ n) := by
      calc (ε * s) * volume.real S_lo = ε * (volume.real S_lo * s) := by ring
        _ = ε * (t * s ^ n) := by rw [hvol_lo]
    have hsub_le : |(∫ y in S_hi, f y) - ∫ x in S_lo, f x| ≤ 2 * ε * (t * s ^ n) := by
      calc |(∫ y in S_hi, f y) - ∫ x in S_lo, f x|
          ≤ |∫ y in S_hi, f y| + |∫ x in S_lo, f x| := abs_sub _ _
        _ ≤ ε * (t * s ^ n) + ε * (t * s ^ n) := add_le_add (hhi_le.trans_eq hhi_eq)
            (hlo_le.trans_eq hlo_eq)
        _ = 2 * ε * (t * s ^ n) := by ring
    calc t⁻¹ * |(∫ y in S_hi, f y) - ∫ x in S_lo, f x|
        ≤ t⁻¹ * (2 * ε * (t * s ^ n)) := mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr ht0.le)
      _ = 2 * ε * s ^ n := by field_simp [ht0.ne']
  have hnorm_lim : ‖∫ x, lineDeriv ℝ f x e * Q.indicator (fun _ ↦ (1 : ℝ)) x‖ ≤
      2 * ε * s ^ n :=
    le_of_tendsto htend.norm (Filter.mem_of_superset (Ioo_mem_nhdsGT hs) hbound_t)
  rw [hlim_eq, Real.norm_eq_abs] at hnorm_lim
  have hsn : 0 < s ^ n := pow_pos hs n
  have hdiff : slopeAvgEntry g Q i m - c_L =
      (s ^ n)⁻¹ * ((∫ x in Q, partialDeriv g i m x) - s ^ n * c_L) := by
    simp only [slopeAvgEntry, hQ_vol]
    field_simp [hsn.ne']
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hsn)]
  calc (s ^ n)⁻¹ * |(∫ x in Q, partialDeriv g i m x) - s ^ n * c_L|
      ≤ (s ^ n)⁻¹ * (2 * ε * s ^ n) :=
        mul_le_mul_of_nonneg_left hnorm_lim (inv_nonneg.mpr hsn.le)
    _ = 2 * ε := by field_simp [hsn.ne']

/-- Operator-norm comparison between `slopeAvgMap g Q` and the linear part `L` of any affine
approximation `b + L` to `g` on `11 Q`. -/
theorem norm_slopeAvgMap_sub_linear_le
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) {j : ℕ} {k : Fin n → ℤ}
    {b : EuclideanSpace ℝ (Fin (n + 1))}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ u ∈ dyadicDilate11 n j k,
      ‖g (WithLp.toLp 2 u) - (b + L (WithLp.toLp 2 u))‖ ≤ ε * dyadicScale j)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖slopeAvgMap g (dyadicCube n j k) v - L v‖ ≤
      2 * Real.sqrt ((n : ℝ) * (n + 1)) * ε * ‖v‖ := by
  let A : Fin (n + 1) → Fin n → ℝ := fun i m ↦
    slopeAvgEntry g (dyadicCube n j k) i m - L (WithLp.toLp 2 (Pi.single m (1 : ℝ))) i
  have hsub : slopeAvgMap g (dyadicCube n j k) v - L v = matrixToCLM A v := by
    rw [← sub_apply, slopeAvgMap]
    conv_lhs => rw [clm_eq_matrixToCLM L]
    rw [matrixToCLM_sub]
  have hfrob : frobNormSq A ≤ ((n : ℝ) * (n + 1)) * (2 * ε) ^ 2 := by
    unfold frobNormSq
    calc ∑ i : Fin (n + 1), ∑ m : Fin n, (A i m) ^ 2
        ≤ ∑ _i : Fin (n + 1), ∑ _m : Fin n, (2 * ε) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
          have h := abs_slopeAvgEntry_sub_linear_le hg happrox i m
          calc (A i m) ^ 2 = |A i m| ^ 2 := (sq_abs _).symm
            _ ≤ (2 * ε) ^ 2 := by gcongr
      _ = ((n : ℝ) * (n + 1)) * (2 * ε) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hsqrt : Real.sqrt (frobNormSq A) ≤ 2 * Real.sqrt ((n : ℝ) * (n + 1)) * ε := by
    calc Real.sqrt (frobNormSq A)
        ≤ Real.sqrt (((n : ℝ) * (n + 1)) * (2 * ε) ^ 2) := Real.sqrt_le_sqrt hfrob
      _ = Real.sqrt ((n : ℝ) * (n + 1)) * (2 * ε) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = 2 * Real.sqrt ((n : ℝ) * (n + 1)) * ε := by ring
  rw [hsub]
  exact (norm_matrixToCLM_le_frob A v).trans
    (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg v))

end SlopeComparison

section MartingaleEnergy

variable {n : ℕ}

/-- Squared `L²` oscillation of the partial derivatives of `g` around their averages on `U`. -/
def slopeEnergy (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (U : Set (Fin n → ℝ)) : ℝ :=
  ∑ i : Fin (n + 1), ∑ m : Fin n,
    ∫ u in U, (partialDeriv g i m u - slopeAvgEntry g U i m) ^ 2

lemma slopeEnergy_nonneg (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (U : Set (Fin n → ℝ)) : 0 ≤ slopeEnergy g U :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ sq_nonneg _

private lemma pythagorean_setIntegral {h : (Fin n → ℝ) → ℝ} {W : Set (Fin n → ℝ)}
    (hW_fin : volume W ≠ ⊤) (hW_pos : 0 < volume.real W)
    (hh_meas : AEStronglyMeasurable h (volume.restrict W))
    (hh_bdd : ∀ u, |h u| ≤ 1) (c : ℝ) :
    let hW := (volume.real W)⁻¹ * ∫ u in W, h u
    ∫ u in W, (h u - c) ^ 2 =
      (∫ u in W, (h u - hW) ^ 2) + volume.real W * (hW - c) ^ 2 := by
  intro hW
  have hfin : IsFiniteMeasure (volume.restrict W) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hW_fin⟩
  have hint_h : IntegrableOn h W volume :=
    Integrable.of_bound hh_meas 1 (Eventually.of_forall fun u ↦ by
      simpa [Real.norm_eq_abs] using hh_bdd u)
  have hint_sub : IntegrableOn (fun u ↦ h u - hW) W volume :=
    hint_h.sub (integrableOn_const hW_fin)
  have hint_sq : IntegrableOn (fun u ↦ (h u - hW) ^ 2) W volume := by
    refine Integrable.of_bound ((hh_meas.sub aestronglyMeasurable_const).pow 2)
      ((1 + |hW|) ^ 2) (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have hle : |h u - hW| ≤ 1 + |hW| := (abs_sub _ _).trans (by gcongr; exact hh_bdd u)
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hexpand : ∀ u, (h u - c) ^ 2 =
      ((h u - hW) ^ 2 + (2 * (hW - c)) * (h u - hW)) + (hW - c) ^ 2 := by
    intro u; ring
  simp_rw [hexpand]
  have hint_mid : IntegrableOn (fun u ↦ (2 * (hW - c)) * (h u - hW)) W volume :=
    hint_sub.const_mul _
  have hint_sum : IntegrableOn (fun u ↦ (h u - hW) ^ 2 + (2 * (hW - c)) * (h u - hW)) W volume :=
    hint_sq.add hint_mid
  rw [integral_add hint_sum (integrableOn_const hW_fin),
    integral_add hint_sq hint_mid,
    integral_const_mul, setIntegral_const, smul_eq_mul]
  have hzero : ∫ u in W, (h u - hW) = 0 := by
    rw [integral_sub hint_h (integrableOn_const hW_fin), setIntegral_const, smul_eq_mul]
    simp only [hW]
    field_simp [hW_pos.ne']
    ring
  rw [hzero, mul_zero, add_zero]

/-- Upper bound on the slope energy on any finite-volume set: `E(U) ≤ n (n + 1) |U|`. -/
theorem slopeEnergy_le {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) {U : Set (Fin n → ℝ)}
    (hU_fin : volume U ≠ ⊤) (hU_pos : 0 < volume.real U) :
    slopeEnergy g U ≤ ((n : ℝ) * (n + 1)) * volume.real U := by
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hU_fin⟩
  have hterm : ∀ (i : Fin (n + 1)) (m : Fin n),
      ∫ u in U, (partialDeriv g i m u - slopeAvgEntry g U i m) ^ 2 ≤ volume.real U := by
    intro i m
    have hpyth := pythagorean_setIntegral hU_fin hU_pos
      (aestronglyMeasurable_partialDeriv hg i m _) (abs_partialDeriv_le_one hg i m) 0
    simp only [sub_zero] at hpyth
    change ∫ u in U, partialDeriv g i m u ^ 2 =
      (∫ u in U, (partialDeriv g i m u - slopeAvgEntry g U i m) ^ 2) +
        volume.real U * slopeAvgEntry g U i m ^ 2 at hpyth
    have hsq_le : ∫ u in U, (partialDeriv g i m u) ^ 2 ≤ volume.real U := by
      have hint_sq : IntegrableOn (fun u ↦ (partialDeriv g i m u) ^ 2) U volume :=
        Integrable.of_bound ((aestronglyMeasurable_partialDeriv hg i m _).pow 2) 1
          (Eventually.of_forall fun u ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            have h1 := abs_partialDeriv_le_one hg i m u
            calc |partialDeriv g i m u| ^ 2 ≤ 1 ^ 2 := by gcongr
              _ = 1 := one_pow 2)
      calc ∫ u in U, (partialDeriv g i m u) ^ 2
          ≤ ∫ _u in U, (1 : ℝ) := by
            refine setIntegral_mono_ae_restrict hint_sq (integrableOn_const hU_fin)
              (Eventually.of_forall fun u ↦ ?_)
            have h1 := abs_partialDeriv_le_one hg i m u
            calc (partialDeriv g i m u) ^ 2 = |partialDeriv g i m u| ^ 2 := (sq_abs _).symm
              _ ≤ 1 ^ 2 := by gcongr
              _ = 1 := one_pow 2
        _ = volume.real U := by simp
    have hnonneg : 0 ≤ volume.real U * (slopeAvgEntry g U i m) ^ 2 := by positivity
    linarith
  calc slopeEnergy g U
      ≤ ∑ _i : Fin (n + 1), ∑ _m : Fin n, volume.real U :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun m _ ↦ hterm i m
    _ = ((n : ℝ) * (n + 1)) * volume.real U := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- Pythagorean martingale energy drop across any finite pairwise-disjoint collection of
measurable subsets `{V r}_{r ∈ s}` of `U`. -/
theorem slopeEnergy_martingale_drop {ι : Type*}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith 1 g) {U : Set (Fin n → ℝ)} (hU_fin : volume U ≠ ⊤)
    (s : Finset ι) (V : ι → Set (Fin n → ℝ))
    (hV_meas : ∀ r ∈ s, MeasurableSet (V r))
    (hV_sub : ∀ r ∈ s, V r ⊆ U)
    (hV_pos : ∀ r ∈ s, 0 < volume.real (V r))
    (hV_disj : Set.Pairwise (s : Set ι) fun r₁ r₂ ↦ Disjoint (V r₁) (V r₂)) :
    (∑ r ∈ s, slopeEnergy g (V r)) +
        ∑ r ∈ s, volume.real (V r) *
          frobNormSq (fun i m ↦ slopeAvgEntry g (V r) i m - slopeAvgEntry g U i m) ≤
      slopeEnergy g U := by
  have hfinU : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hU_fin⟩
  have hcoord : ∀ (i : Fin (n + 1)) (m : Fin n),
      (∑ r ∈ s, ∫ u in V r, (partialDeriv g i m u - slopeAvgEntry g (V r) i m) ^ 2) +
          ∑ r ∈ s, volume.real (V r) *
            (slopeAvgEntry g (V r) i m - slopeAvgEntry g U i m) ^ 2 ≤
        ∫ u in U, (partialDeriv g i m u - slopeAvgEntry g U i m) ^ 2 := by
    intro i m
    let c := slopeAvgEntry g U i m
    have hintU : IntegrableOn (fun u ↦ (partialDeriv g i m u - c) ^ 2) U volume := by
      refine Integrable.of_bound
        (((aestronglyMeasurable_partialDeriv hg i m _).sub aestronglyMeasurable_const).pow 2)
        ((1 + |c|) ^ 2) (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow]
      have hle : |partialDeriv g i m u - c| ≤ 1 + |c| :=
        (abs_sub _ _).trans (by gcongr; exact abs_partialDeriv_le_one hg i m u)
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    have hpyth_sum :
        (∑ r ∈ s, ∫ u in V r, (partialDeriv g i m u - slopeAvgEntry g (V r) i m) ^ 2) +
            ∑ r ∈ s, volume.real (V r) * (slopeAvgEntry g (V r) i m - c) ^ 2 =
          ∑ r ∈ s, ∫ u in V r, (partialDeriv g i m u - c) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hVr_fin : volume (V r) ≠ ⊤ := ne_top_of_le_ne_top hU_fin (measure_mono (hV_sub r hr))
      exact (pythagorean_setIntegral hVr_fin (hV_pos r hr)
        (aestronglyMeasurable_partialDeriv hg i m _) (abs_partialDeriv_le_one hg i m) c).symm
    rw [hpyth_sum, ← integral_biUnion_finset s hV_meas hV_disj
      (fun r hr ↦ hintU.mono_set (hV_sub r hr))]
    exact setIntegral_mono_set hintU (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Set.iUnion₂_subset hV_sub))
  have hrearr :
      (∑ r ∈ s, slopeEnergy g (V r)) +
          ∑ r ∈ s, volume.real (V r) *
            frobNormSq (fun i m ↦ slopeAvgEntry g (V r) i m - slopeAvgEntry g U i m) =
        ∑ i : Fin (n + 1), ∑ m : Fin n,
          ((∑ r ∈ s, ∫ u in V r, (partialDeriv g i m u - slopeAvgEntry g (V r) i m) ^ 2) +
            ∑ r ∈ s, volume.real (V r) *
              (slopeAvgEntry g (V r) i m - slopeAvgEntry g U i m) ^ 2) := by
    simp only [slopeEnergy, frobNormSq, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hrearr]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun m _ ↦ hcoord i m

end MartingaleEnergy

end MeasureTheory

end

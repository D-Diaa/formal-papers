module

public import PaperLib.Probability.SingularSPDE.TorusWhiteNoise

/-!
# 2D Kolmogorov Continuity and Uniform Tightness on $[0, T] \times \mathbb{T}^1$

This module develops two-dimensional dyadic chaining on $[0, 1]^2$ lifted onto
$[0, T] \times \mathbb{T}^1$ via the quotient parametrization `squareMap`. It provides:

* Continuous modifications `exists_continuous_modification_torus` for space-time random fields
  satisfying an $L^p$ increment bound with exponent $\beta > 2$, preserving deterministic
  continuous initial profiles pointwise on $\{0\} \times \mathbb{T}^1$.
* Explicit quantitative modulus-of-continuity tail bounds (`measure_exists_modulus_ge_le`) and
  global supremum deviation bounds (`measure_exists_sub_zero_ge_le`) for continuous fields.
* Tightness transfer (`tendsto_measure_exists_sub_ge_of_pointwise_and_inc` and
  `tendsto_measure_exists_sub_ge_of_L2_and_inc`) upgrading pointwise convergence plus uniform
  $L^p$ increment bounds to uniform convergence in probability on $[0, T] \times \mathbb{T}^1$.
-/

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ENNReal NNReal

namespace ProbabilityTheory.KpzColeHopf

section SquareParametrization

/-- Continuous surjection $[0, 1]^2 \to [0, T] \times \mathbb{T}^1$ scaling time by $T$ and
projecting space to the unit circle. -/
public def squareMap (T : ℝ) (hT : 0 ≤ T) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    Icc (0 : ℝ) T × UnitAddTorus (Fin 1) :=
  (⟨T * p.1.1, mul_nonneg hT p.1.2.1, by nlinarith [p.1.2.2]⟩,
    torusQuotient 1 fun _ ↦ p.2.1)

@[simp] public lemma squareMap_fst (T : ℝ) (hT : 0 ≤ T) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    ((squareMap T hT p).1 : ℝ) = T * p.1.1 := by
  unfold squareMap; rfl

@[simp] public lemma squareMap_snd (T : ℝ) (hT : 0 ≤ T) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    (squareMap T hT p).2 = torusQuotient 1 (fun _ ↦ p.2.1) := by
  unfold squareMap; rfl

/-- The $\ell_\infty$ distance on $[0, 1]^2$. -/
public def squareDist (p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : ℝ :=
  max |p.1.1 - q.1.1| |p.2.1 - q.2.1|

public lemma squareDist_eq (p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    squareDist p q = max |p.1.1 - q.1.1| |p.2.1 - q.2.1| := by
  unfold squareDist; rfl

@[simp] public lemma squareDist_self (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    squareDist p p = 0 := by
  simp [squareDist]

public lemma squareDist_comm (p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    squareDist p q = squareDist q p := by
  simp only [squareDist, abs_sub_comm]

public lemma squareDist_nonneg (p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    0 ≤ squareDist p q :=
  le_max_of_le_left (abs_nonneg _)

public lemma squareDist_le_one (p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    squareDist p q ≤ 1 := by
  refine max_le ?_ ?_
  · rw [abs_le]; constructor <;> linarith [p.1.2.1, p.1.2.2, q.1.2.1, q.1.2.2]
  · rw [abs_le]; constructor <;> linarith [p.2.2.1, p.2.2.2, q.2.2.1, q.2.2.2]

public lemma continuous_squareMap (T : ℝ) (hT : 0 ≤ T) : Continuous (squareMap T hT) := by
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  · exact (isOpenQuotientMap_torusQuotient 1).continuous.comp
      (continuous_pi fun _ ↦ continuous_subtype_val.comp continuous_snd)

public lemma surjective_squareMap {T : ℝ} (hT : 0 < T) :
    Function.Surjective (squareMap T hT.le) := by
  rintro ⟨⟨t, ht0, htT⟩, x⟩
  have hu : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht0 hT.le, (div_le_one hT).mpr htT⟩
  have hlift_mem := (AddCircle.equivIco (1 : ℝ) 0 (x 0)).2
  have hv : torusLift x 0 ∈ Icc (0 : ℝ) 1 := by
    rw [torusLift_apply]
    exact ⟨hlift_mem.1, by linarith [hlift_mem.2]⟩
  refine ⟨(⟨t / T, hu⟩, ⟨torusLift x 0, hv⟩), ?_⟩
  apply Prod.ext
  · ext; exact mul_div_cancel₀ t hT.ne'
  · have hfun : (fun _ : Fin 1 ↦ torusLift x 0) = torusLift x :=
      funext fun i ↦ congrArg (torusLift x) (Subsingleton.elim 0 i)
    simp only [squareMap_snd, hfun, torusQuotient_torusLift]

public lemma isQuotientMap_squareMap {T : ℝ} (hT : 0 < T) :
    IsQuotientMap (squareMap T hT.le) :=
  (continuous_squareMap T hT.le).isClosedMap.isQuotientMap (continuous_squareMap T hT.le)
    (surjective_squareMap hT)

public lemma squareMap_periodic (T : ℝ) (hT : 0 ≤ T) (u : Icc (0 : ℝ) 1) :
    squareMap T hT (u, ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
      squareMap T hT (u, ⟨1, right_mem_Icc.mpr zero_le_one⟩) := by
  apply Prod.ext
  · rfl
  · ext i
    simp only [squareMap_snd, torusQuotient_apply, QuotientAddGroup.mk_zero,
      AddCircle.coe_period]

private lemma squareMap_eq_imp {T : ℝ} (hT : 0 < T) {p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1}
    (h : squareMap T hT.le p = squareMap T hT.le q) :
    p.1 = q.1 ∧ (p.2 = q.2 ∨ (p.2.1 = 0 ∧ q.2.1 = 1) ∨ (p.2.1 = 1 ∧ q.2.1 = 0)) := by
  have h1 : p.1 = q.1 := by
    have hmul : T * p.1.1 = T * q.1.1 := congrArg (fun z ↦ (z.1 : ℝ)) h
    exact Subtype.ext (mul_left_cancel₀ hT.ne' hmul)
  refine ⟨h1, ?_⟩
  have h2 : ((p.2.1 : ℝ) : AddCircle (1 : ℝ)) = ((q.2.1 : ℝ) : AddCircle (1 : ℝ)) := by
    have := congrArg (fun z ↦ z.2 0) h
    simpa [squareMap_snd, torusQuotient_apply] using this
  have hsub : (((p.2.1 - q.2.1 : ℝ) : AddCircle (1 : ℝ))) = 0 := by
    rw [QuotientAddGroup.mk_sub, h2, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsub
  obtain ⟨n, hn⟩ := hsub
  simp only [zsmul_eq_mul, mul_one] at hn
  have hlo : (-1 : ℝ) ≤ (n : ℝ) := by linarith [p.2.2.1, q.2.2.2]
  have hhi : (n : ℝ) ≤ 1 := by linarith [p.2.2.2, q.2.2.1]
  have hn_lo : (-1 : ℤ) ≤ n := by exact_mod_cast hlo
  have hn_hi : n ≤ 1 := by exact_mod_cast hhi
  have hn_cases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · right; left
    have heq : p.2.1 - q.2.1 = -1 := by simpa using hn.symm
    exact ⟨by linarith [p.2.2.1, q.2.2.2], by linarith [p.2.2.1, q.2.2.2]⟩
  · left; apply Subtype.ext
    have heq : p.2.1 - q.2.1 = 0 := by simpa using hn.symm
    linarith
  · right; right
    have heq : p.2.1 - q.2.1 = 1 := by simpa using hn.symm
    exact ⟨by linarith [p.2.2.2, q.2.2.1], by linarith [p.2.2.2, q.2.2.1]⟩

private lemma periodic_eq_of_squareMap_eq {T : ℝ} (hT : 0 < T)
    (f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ)
    (hper : ∀ u : Icc (0 : ℝ) 1,
      f (u, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f (u, ⟨1, right_mem_Icc.mpr zero_le_one⟩))
    {q p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (h : squareMap T hT.le q = squareMap T hT.le p) :
    f q = f p := by
  have heq := squareMap_eq_imp hT h
  rcases heq.2 with hq2 | ⟨hq0, hp1⟩ | ⟨hq1', hp0⟩
  · exact congrArg f (Prod.ext heq.1 hq2)
  · have hq_eq : q = (p.1, ⟨0, left_mem_Icc.mpr zero_le_one⟩) := Prod.ext heq.1 (Subtype.ext hq0)
    have hp_eq : p = (p.1, ⟨1, right_mem_Icc.mpr zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp1)
    rw [hq_eq, hp_eq]; exact hper p.1
  · have hq_eq : q = (p.1, ⟨1, right_mem_Icc.mpr zero_le_one⟩) := Prod.ext heq.1 (Subtype.ext hq1')
    have hp_eq : p = (p.1, ⟨0, left_mem_Icc.mpr zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp0)
    rw [hq_eq, hp_eq]; exact (hper p.1).symm

/-- Descend a spatially periodic continuous function on $[0, 1]^2$ to a continuous function on
$[0, T] \times \mathbb{T}^1$. -/
private noncomputable def descendSquareMap {T : ℝ} (hT : 0 < T)
    (f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) (hf : Continuous f)
    (hper : ∀ u : Icc (0 : ℝ) 1,
      f (u, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f (u, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) :
    C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ) :=
  let g : Icc (0 : ℝ) T × UnitAddTorus (Fin 1) → ℝ := fun z ↦
    f (surjective_squareMap hT z).choose
  have hcomp : g ∘ squareMap T hT.le = f := funext fun p ↦
    periodic_eq_of_squareMap_eq hT f hper
      (surjective_squareMap hT (squareMap T hT.le p)).choose_spec
  ⟨g, (isQuotientMap_squareMap hT).continuous_iff.mpr (by rw [hcomp]; exact hf)⟩

private lemma descendSquareMap_apply {T : ℝ} (hT : 0 < T)
    (f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) (hf : Continuous f)
    (hper : ∀ u : Icc (0 : ℝ) 1,
      f (u, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f (u, ⟨1, right_mem_Icc.mpr zero_le_one⟩))
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    descendSquareMap hT f hf hper (squareMap T hT.le p) = f p :=
  periodic_eq_of_squareMap_eq hT f hper (surjective_squareMap hT (squareMap T hT.le p)).choose_spec

end SquareParametrization

section DyadicChaining

/-- One-dimensional dyadic grid point $j / 2^m \in [0, 1]$. -/
private noncomputable def dyadPt (m : ℕ) (j : Fin (2 ^ m + 1)) : Icc (0 : ℝ) 1 :=
  ⟨(j.1 : ℝ) / (2 : ℝ) ^ m, by positivity,
    (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mpr
      (by exact_mod_cast Nat.le_of_lt_succ j.2)⟩

/-- Two-dimensional dyadic grid point $(i / 2^m, j / 2^m) \in [0, 1]^2$. -/
private noncomputable def dyadSq (m : ℕ) (i j : Fin (2 ^ m + 1)) :
    Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
  (dyadPt m i, dyadPt m j)

private lemma dyadPt_zero (m : ℕ) :
    dyadPt m ⟨0, Nat.succ_pos _⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
  ext; simp [dyadPt]

private lemma dyadPt_last (m : ℕ) :
    dyadPt m ⟨2 ^ m, Nat.lt_succ_self _⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
  ext
  simp only [dyadPt, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

private lemma dyadPt_double (m : ℕ) (j : Fin (2 ^ m + 1)) :
    dyadPt (m + 1) ⟨2 * j.1, by have := j.2; rw [pow_succ]; omega⟩ = dyadPt m j := by
  ext
  simp only [dyadPt, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

private lemma squareDist_dyadSq_horiz (m : ℕ) (i : Fin (2 ^ m)) (j : Fin (2 ^ m + 1)) :
    squareDist (dyadSq m ⟨i.1, by omega⟩ j) (dyadSq m ⟨i.1 + 1, by omega⟩ j) = (2 : ℝ)⁻¹ ^ m := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  simp only [squareDist, dyadSq, dyadPt, sub_self, abs_zero]
  rw [max_eq_left (abs_nonneg _), ← sub_div, Nat.cast_add, Nat.cast_one, sub_add_cancel_left,
    abs_div, abs_neg, abs_one, abs_of_pos h2pos, one_div, inv_pow]

private lemma squareDist_dyadSq_vert (m : ℕ) (i : Fin (2 ^ m + 1)) (j : Fin (2 ^ m)) :
    squareDist (dyadSq m i ⟨j.1, by omega⟩) (dyadSq m i ⟨j.1 + 1, by omega⟩) = (2 : ℝ)⁻¹ ^ m := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  simp only [squareDist, dyadSq, dyadPt, sub_self, abs_zero]
  rw [max_eq_right (abs_nonneg _), ← sub_div, Nat.cast_add, Nat.cast_one, sub_add_cancel_left,
    abs_div, abs_neg, abs_one, abs_of_pos h2pos, one_div, inv_pow]

/-- Dyadic floor index $\lfloor x \cdot 2^m \rfloor \in \{0, \dots, 2^m\}$. -/
private noncomputable def floorIdx (m : ℕ) (x : Icc (0 : ℝ) 1) : Fin (2 ^ m + 1) :=
  ⟨Nat.floor (x.1 * (2 : ℝ) ^ m), by
    have hle : x.1 * (2 : ℝ) ^ m ≤ ((2 ^ m : ℕ) : ℝ) := by
      push_cast; nlinarith [x.2.2, pow_pos (by norm_num : (0 : ℝ) < 2) m]
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le hle)⟩

/-- Dyadic floor projection $[0, 1]^2 \to \{0, \dots, 2^m\}^2 / 2^m$. -/
private noncomputable def floorSq (m : ℕ) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
  dyadSq m (floorIdx m p.1) (floorIdx m p.2)

private lemma floorIdx_zero (m : ℕ) :
    floorIdx m ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, Nat.succ_pos _⟩ := by
  ext; simp [floorIdx]

private lemma floorIdx_one (m : ℕ) :
    floorIdx m ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨2 ^ m, Nat.lt_succ_self _⟩ := by
  ext
  simp only [floorIdx, one_mul]
  exact_mod_cast Nat.floor_natCast (2 ^ m)

private lemma abs_dyadPt_floorIdx_sub_le (m : ℕ) (x : Icc (0 : ℝ) 1) :
    |(dyadPt m (floorIdx m x)).1 - x.1| ≤ (2 : ℝ)⁻¹ ^ m := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hlo : ((Nat.floor (x.1 * (2 : ℝ) ^ m) : ℕ) : ℝ) ≤ x.1 * (2 : ℝ) ^ m :=
    Nat.floor_le (mul_nonneg x.2.1 h2pos.le)
  have hhi : x.1 * (2 : ℝ) ^ m < ((Nat.floor (x.1 * (2 : ℝ) ^ m) : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdiff_nonpos : (dyadPt m (floorIdx m x)).1 - x.1 ≤ 0 := by
    dsimp only [dyadPt, floorIdx]
    have : ((Nat.floor (x.1 * (2 : ℝ) ^ m) : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ x.1 :=
      (div_le_iff₀ h2pos).mpr hlo
    linarith
  rw [abs_of_nonpos hdiff_nonpos, neg_sub]
  dsimp only [dyadPt, floorIdx]
  have : x.1 - ((Nat.floor (x.1 * (2 : ℝ) ^ m) : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ 1 / (2 : ℝ) ^ m := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2pos]
    linarith
  simpa only [one_div, inv_pow] using this

private lemma squareDist_floorSq_le (m : ℕ) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    squareDist (floorSq m p) p ≤ (2 : ℝ)⁻¹ ^ m :=
  max_le (abs_dyadPt_floorIdx_sub_le m p.1) (abs_dyadPt_floorIdx_sub_le m p.2)

private lemma tendsto_floorSq (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    Tendsto (fun m ↦ floorSq m p) atTop (𝓝 p) := by
  have h1 : Tendsto (fun m ↦ (dyadPt m (floorIdx m p.1)).1) atTop (𝓝 p.1.1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ by simpa only [Real.norm_eq_abs] using abs_dyadPt_floorIdx_sub_le m p.1) ?_)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have h2 : Tendsto (fun m ↦ (dyadPt m (floorIdx m p.2)).1) atTop (𝓝 p.2.1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ by simpa only [Real.norm_eq_abs] using abs_dyadPt_floorIdx_sub_le m p.2) ?_)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  exact (tendsto_subtype_rng.mpr h1).prodMk_nhds (tendsto_subtype_rng.mpr h2)

private lemma floorIdx_succ_cases (m : ℕ) (x : Icc (0 : ℝ) 1) :
    (floorIdx (m + 1) x).1 = 2 * (floorIdx m x).1 ∨
      (floorIdx (m + 1) x).1 = 2 * (floorIdx m x).1 + 1 := by
  dsimp only [floorIdx]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hlo : (2 * Nat.floor (x.1 * (2 : ℝ) ^ m) : ℕ) ≤ Nat.floor (x.1 * (2 : ℝ) ^ (m + 1)) := by
    refine Nat.le_floor ?_
    push_cast
    rw [pow_succ]
    have := Nat.floor_le (mul_nonneg x.2.1 h2pos.le)
    linarith
  have hhi : Nat.floor (x.1 * (2 : ℝ) ^ (m + 1)) < 2 * Nat.floor (x.1 * (2 : ℝ) ^ m) + 2 := by
    refine (Nat.floor_lt (mul_nonneg x.2.1 (by positivity))).mpr ?_
    push_cast
    rw [pow_succ]
    have := Nat.lt_floor_add_one (x.1 * (2 : ℝ) ^ m)
    linarith
  omega

private lemma floorIdx_diff_le_one (m : ℕ) {x y : Icc (0 : ℝ) 1}
    (hxy : |x.1 - y.1| ≤ (2 : ℝ)⁻¹ ^ m) :
    (floorIdx m x).1 ≤ (floorIdx m y).1 + 1 ∧ (floorIdx m y).1 ≤ (floorIdx m x).1 + 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hmul : |x.1 * (2 : ℝ) ^ m - y.1 * (2 : ℝ) ^ m| ≤ 1 := by
    rw [← sub_mul, abs_mul, abs_of_pos h2pos]
    calc |x.1 - y.1| * (2 : ℝ) ^ m ≤ (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hxy h2pos.le
      _ = 1 := by rw [inv_pow, inv_mul_cancel₀ h2pos.ne']
  have hle_step : ∀ a b : Icc (0 : ℝ) 1, a.1 * (2 : ℝ) ^ m ≤ b.1 * (2 : ℝ) ^ m + 1 →
      (floorIdx m a).1 ≤ (floorIdx m b).1 + 1 := fun a b hab ↦ by
    dsimp only [floorIdx]
    have h1 : a.1 * (2 : ℝ) ^ m < ((Nat.floor (b.1 * (2 : ℝ) ^ m) + 1 + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.lt_floor_add_one (b.1 * (2 : ℝ) ^ m)]
    have h2 : Nat.floor (a.1 * (2 : ℝ) ^ m) < Nat.floor (b.1 * (2 : ℝ) ^ m) + 1 + 1 :=
      (Nat.floor_lt (mul_nonneg a.2.1 h2pos.le)).mpr h1
    omega
  rw [abs_le] at hmul
  exact ⟨hle_step x y (by linarith), hle_step y x (by linarith)⟩

/-- Maximum increment of $f$ across all horizontal and vertical edges of the level-$m$ dyadic
grid on $[0, 1]^2$. -/
private noncomputable def levelEdgeMax (f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) (m : ℕ) : ℝ :=
  max
    (Finset.univ.sup' Finset.univ_nonempty fun e : Fin (2 ^ m) × Fin (2 ^ m + 1) ↦
      |f (dyadSq m ⟨e.1.1, by omega⟩ e.2) - f (dyadSq m ⟨e.1.1 + 1, by omega⟩ e.2)|)
    (Finset.univ.sup' Finset.univ_nonempty fun e : Fin (2 ^ m + 1) × Fin (2 ^ m) ↦
      |f (dyadSq m e.1 ⟨e.2.1, by omega⟩) - f (dyadSq m e.1 ⟨e.2.1 + 1, by omega⟩)|)

private lemma levelEdgeMax_nonneg (f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) (m : ℕ) :
    0 ≤ levelEdgeMax f m := by
  refine le_max_of_le_left ?_
  have he : (⟨0, pow_pos (by norm_num) m⟩, ⟨0, Nat.succ_pos _⟩) ∈
      (Finset.univ : Finset (Fin (2 ^ m) × Fin (2 ^ m + 1))) := Finset.mem_univ _
  exact (abs_nonneg _).trans (Finset.le_sup' (f := fun e : Fin (2 ^ m) × Fin (2 ^ m + 1) ↦
    |f (dyadSq m ⟨e.1.1, by omega⟩ e.2) - f (dyadSq m ⟨e.1.1 + 1, by omega⟩ e.2)|) he)

private lemma abs_sub_horiz_le (f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) (m : ℕ)
    (i : Fin (2 ^ m)) (j : Fin (2 ^ m + 1)) :
    |f (dyadSq m ⟨i.1, by omega⟩ j) - f (dyadSq m ⟨i.1 + 1, by omega⟩ j)| ≤
      levelEdgeMax f m :=
  le_max_of_le_left (Finset.le_sup'
    (f := fun e : Fin (2 ^ m) × Fin (2 ^ m + 1) ↦
      |f (dyadSq m ⟨e.1.1, by omega⟩ e.2) - f (dyadSq m ⟨e.1.1 + 1, by omega⟩ e.2)|)
    (Finset.mem_univ (i, j)))

private lemma abs_sub_vert_le (f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) (m : ℕ)
    (i : Fin (2 ^ m + 1)) (j : Fin (2 ^ m)) :
    |f (dyadSq m i ⟨j.1, by omega⟩) - f (dyadSq m i ⟨j.1 + 1, by omega⟩)| ≤
      levelEdgeMax f m :=
  le_max_of_le_right (Finset.le_sup'
    (f := fun e : Fin (2 ^ m + 1) × Fin (2 ^ m) ↦
      |f (dyadSq m e.1 ⟨e.2.1, by omega⟩) - f (dyadSq m e.1 ⟨e.2.1 + 1, by omega⟩)|)
    (Finset.mem_univ (i, j)))

private lemma abs_sub_dyadSq_adj_le (f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) (m : ℕ)
    {i₁ i₂ j₁ j₂ : Fin (2 ^ m + 1)}
    (hi : i₁.1 ≤ i₂.1 + 1 ∧ i₂.1 ≤ i₁.1 + 1) (hj : j₁.1 ≤ j₂.1 + 1 ∧ j₂.1 ≤ j₁.1 + 1) :
    |f (dyadSq m i₁ j₁) - f (dyadSq m i₂ j₂)| ≤ 2 * levelEdgeMax f m := by
  have hi₁2 := i₁.2
  have hi₂2 := i₂.2
  have hj₁2 := j₁.2
  have hj₂2 := j₂.2
  have hhoriz : |f (dyadSq m i₁ j₁) - f (dyadSq m i₂ j₁)| ≤ levelEdgeMax f m := by
    by_cases h : i₁.1 = i₂.1
    · have : i₁ = i₂ := Fin.ext h
      rw [this, sub_self, abs_zero]; exact levelEdgeMax_nonneg f m
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · have hsucc : i₂ = ⟨i₁.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hi₁_lt : i₁.1 < 2 ^ m := by omega
        rw [hsucc]
        exact abs_sub_horiz_le f m ⟨i₁.1, hi₁_lt⟩ j₁
      · have hsucc : i₁ = ⟨i₂.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hi₂_lt : i₂.1 < 2 ^ m := by omega
        rw [hsucc, abs_sub_comm]
        exact abs_sub_horiz_le f m ⟨i₂.1, hi₂_lt⟩ j₁
  have hvert : |f (dyadSq m i₂ j₁) - f (dyadSq m i₂ j₂)| ≤ levelEdgeMax f m := by
    by_cases h : j₁.1 = j₂.1
    · have : j₁ = j₂ := Fin.ext h
      rw [this, sub_self, abs_zero]; exact levelEdgeMax_nonneg f m
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · have hsucc : j₂ = ⟨j₁.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hj₁_lt : j₁.1 < 2 ^ m := by omega
        rw [hsucc]
        exact abs_sub_vert_le f m i₂ ⟨j₁.1, hj₁_lt⟩
      · have hsucc : j₁ = ⟨j₂.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hj₂_lt : j₂.1 < 2 ^ m := by omega
        rw [hsucc, abs_sub_comm]
        exact abs_sub_vert_le f m i₂ ⟨j₂.1, hj₂_lt⟩
  calc |f (dyadSq m i₁ j₁) - f (dyadSq m i₂ j₂)|
      ≤ |f (dyadSq m i₁ j₁) - f (dyadSq m i₂ j₁)| +
          |f (dyadSq m i₂ j₁) - f (dyadSq m i₂ j₂)| := abs_sub_le _ _ _
    _ ≤ levelEdgeMax f m + levelEdgeMax f m := add_le_add hhoriz hvert
    _ = 2 * levelEdgeMax f m := by ring

private lemma abs_sub_floorSq_succ_le (f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) (m : ℕ)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    |f (floorSq (m + 1) p) - f (floorSq m p)| ≤ 2 * levelEdgeMax f (m + 1) := by
  have hsame : floorSq m p =
      dyadSq (m + 1)
        ⟨2 * (floorIdx m p.1).1, by have := (floorIdx m p.1).2; rw [pow_succ]; omega⟩
        ⟨2 * (floorIdx m p.2).1, by have := (floorIdx m p.2).2; rw [pow_succ]; omega⟩ :=
    Prod.ext (dyadPt_double m _).symm (dyadPt_double m _).symm
  rw [hsame]
  have h1 := floorIdx_succ_cases m p.1
  have h2 := floorIdx_succ_cases m p.2
  exact abs_sub_dyadSq_adj_le f (m + 1) (by dsimp only; omega) (by dsimp only; omega)

private lemma abs_sub_floorSq_add_le (f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) (k N : ℕ)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    |f (floorSq (k + N) p) - f (floorSq k p)| ≤
      2 * ∑ m ∈ Finset.range N, levelEdgeMax f (k + m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep := abs_sub_floorSq_succ_le f (k + N) p
    calc |f (floorSq (k + (N + 1)) p) - f (floorSq k p)|
        ≤ |f (floorSq (k + N + 1) p) - f (floorSq (k + N) p)| +
            |f (floorSq (k + N) p) - f (floorSq k p)| := abs_sub_le _ _ _
      _ ≤ 2 * levelEdgeMax f (k + N + 1) +
            2 * ∑ m ∈ Finset.range N, levelEdgeMax f (k + m + 1) := add_le_add hstep ih
      _ = 2 * ∑ m ∈ Finset.range N, levelEdgeMax f (k + m + 1) +
            2 * levelEdgeMax f (k + N + 1) := add_comm _ _

private lemma abs_sub_floorSq_pair_le (f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) (k N : ℕ)
    {p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hpq : squareDist p q ≤ (2 : ℝ)⁻¹ ^ k) :
    |f (floorSq (k + N) p) - f (floorSq (k + N) q)| ≤
      4 * ∑ m ∈ Finset.range (N + 1), levelEdgeMax f (k + m) := by
  have hbase : |f (floorSq k p) - f (floorSq k q)| ≤ 2 * levelEdgeMax f k :=
    abs_sub_dyadSq_adj_le f k
      (floorIdx_diff_le_one k ((le_max_left _ _).trans hpq))
      (floorIdx_diff_le_one k ((le_max_right _ _).trans hpq))
  have hp := abs_sub_floorSq_add_le f k N p
  have hq := abs_sub_floorSq_add_le f k N q
  have hsum : ∑ m ∈ Finset.range (N + 1), levelEdgeMax f (k + m) =
      levelEdgeMax f k + ∑ m ∈ Finset.range N, levelEdgeMax f (k + m + 1) := by
    rw [Finset.sum_range_succ', add_zero, add_comm]
    simp only [add_assoc]
  have htri : |f (floorSq (k + N) p) - f (floorSq (k + N) q)| ≤
      |f (floorSq (k + N) p) - f (floorSq k p)| +
        |f (floorSq k p) - f (floorSq k q)| +
        |f (floorSq (k + N) q) - f (floorSq k q)| := by
    have h1 := abs_sub_le (f (floorSq (k + N) p)) (f (floorSq k p)) (f (floorSq (k + N) q))
    have h2 := abs_sub_le (f (floorSq k p)) (f (floorSq k q)) (f (floorSq (k + N) q))
    rw [abs_sub_comm (f (floorSq k q)) (f (floorSq (k + N) q))] at h2
    linarith
  have hnn : 0 ≤ levelEdgeMax f k := levelEdgeMax_nonneg f k
  linarith

/-- Extended-nonnegative dyadic tail sum $\sum_{m=0}^\infty D_{k+m}(f)$. -/
private noncomputable def dyadTail (f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑' m : ℕ, ENNReal.ofReal (levelEdgeMax f (k + m))

private lemma ofReal_abs_sub_le_four_mul_dyadTail_of_continuous
    {f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ} (hf : Continuous f) (k : ℕ)
    {p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1} (hpq : squareDist p q ≤ (2 : ℝ)⁻¹ ^ k) :
    ENNReal.ofReal |f p - f q| ≤ 4 * dyadTail f k := by
  have hshift : Tendsto (fun N : ℕ ↦ k + N) atTop atTop :=
    (tendsto_add_atTop_nat k).congr fun N ↦ add_comm N k
  have hpN : Tendsto (fun N : ℕ ↦ f (floorSq (k + N) p)) atTop (𝓝 (f p)) :=
    hf.continuousAt.tendsto.comp ((tendsto_floorSq p).comp hshift)
  have hqN : Tendsto (fun N : ℕ ↦ f (floorSq (k + N) q)) atTop (𝓝 (f q)) :=
    hf.continuousAt.tendsto.comp ((tendsto_floorSq q).comp hshift)
  have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal |f (floorSq (k + N) p) - f (floorSq (k + N) q)|)
      atTop (𝓝 (ENNReal.ofReal |f p - f q|)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hpN.sub hqN).abs
  refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  calc ENNReal.ofReal |f (floorSq (k + N) p) - f (floorSq (k + N) q)|
      ≤ ENNReal.ofReal (4 * ∑ m ∈ Finset.range (N + 1), levelEdgeMax f (k + m)) :=
        ENNReal.ofReal_le_ofReal (abs_sub_floorSq_pair_le f k N hpq)
    _ = 4 * ∑ m ∈ Finset.range (N + 1), ENNReal.ofReal (levelEdgeMax f (k + m)) := by
        rw [ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_sum_of_nonneg fun m _ ↦ levelEdgeMax_nonneg f (k + m)]
        simp
    _ ≤ 4 * dyadTail f k :=
        mul_le_mul_of_nonneg_left (sum_le_tsum (Finset.range (N + 1))) zero_le

private lemma summable_levelEdgeMax_of_dyadTail_lt_top
    {f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ} (hfin : dyadTail f 0 < ⊤) :
    Summable fun m : ℕ ↦ levelEdgeMax f m := by
  refine summable_of_sum_range_le (c := (dyadTail f 0).toReal)
    (fun m ↦ levelEdgeMax_nonneg f m) fun N ↦ ?_
  have hle : ENNReal.ofReal (∑ m ∈ Finset.range N, levelEdgeMax f m) ≤ dyadTail f 0 := by
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ levelEdgeMax_nonneg f m]
    simpa only [dyadTail, zero_add] using
      sum_le_tsum (f := fun m ↦ ENNReal.ofReal (levelEdgeMax f m)) (Finset.range N)
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hle

private lemma tendsto_floorSq_apply_of_dyadTail_lt_top
    {f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ} (hfin : dyadTail f 0 < ⊤)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    ∃ L : ℝ, Tendsto (fun m : ℕ ↦ f (floorSq m p)) atTop (𝓝 L) := by
  have hsum_edge : Summable fun m : ℕ ↦ 2 * levelEdgeMax f (m + 1) :=
    ((summable_levelEdgeMax_of_dyadTail_lt_top hfin).comp_injective
      (add_left_injective 1)).mul_left 2
  have hsum_diff : Summable fun m : ℕ ↦ f (floorSq (m + 1) p) - f (floorSq m p) :=
    Summable.of_norm_bounded hsum_edge fun m ↦ by
      rw [Real.norm_eq_abs]; exact abs_sub_floorSq_succ_le f m p
  refine ⟨f (floorSq 0 p) + ∑' m : ℕ, (f (floorSq (m + 1) p) - f (floorSq m p)), ?_⟩
  have htend := hsum_diff.hasSum.tendsto_sum_nat.const_add (f (floorSq 0 p))
  refine htend.congr fun N ↦ ?_
  rw [Finset.sum_range_sub (fun m ↦ f (floorSq m p)) N]
  ring

/-- Dyadic-limit modification of a function on $[0, 1]^2$ whenever its dyadic tail sum is finite. -/
private noncomputable def dyadMod (f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : ℝ :=
  limUnder atTop fun m : ℕ ↦ f (floorSq m p)

private lemma tendsto_dyadMod {f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ}
    (hfin : dyadTail f 0 < ⊤) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ f (floorSq m p)) atTop (𝓝 (dyadMod f p)) :=
  tendsto_nhds_limUnder (tendsto_floorSq_apply_of_dyadTail_lt_top hfin p)

private lemma abs_dyadMod_sub_le {f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ}
    (hfin : dyadTail f 0 < ⊤) (k : ℕ) {p q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1}
    (hpq : squareDist p q ≤ (2 : ℝ)⁻¹ ^ k) :
    |dyadMod f p - dyadMod f q| ≤ 4 * ∑' m : ℕ, levelEdgeMax f (k + m) := by
  have hsum : Summable fun m : ℕ ↦ levelEdgeMax f (k + m) :=
    (summable_levelEdgeMax_of_dyadTail_lt_top hfin).comp_injective (add_right_injective k)
  have hshift : Tendsto (fun N : ℕ ↦ k + N) atTop atTop :=
    (tendsto_add_atTop_nat k).congr fun N ↦ add_comm N k
  have hpN : Tendsto (fun N : ℕ ↦ f (floorSq (k + N) p)) atTop (𝓝 (dyadMod f p)) :=
    (tendsto_dyadMod hfin p).comp hshift
  have hqN : Tendsto (fun N : ℕ ↦ f (floorSq (k + N) q)) atTop (𝓝 (dyadMod f q)) :=
    (tendsto_dyadMod hfin q).comp hshift
  refine le_of_tendsto (hpN.sub hqN).abs (Eventually.of_forall fun N ↦ ?_)
  exact (abs_sub_floorSq_pair_le f k N hpq).trans
    (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum (Finset.range (N + 1))
      fun m _ ↦ levelEdgeMax_nonneg f (k + m)) (by norm_num))

private lemma continuous_dyadMod {f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ}
    (hfin : dyadTail f 0 < ⊤) : Continuous (dyadMod f) := by
  have hsum := summable_levelEdgeMax_of_dyadTail_lt_top hfin
  have htail_zero : Tendsto (fun k : ℕ ↦ 4 * ∑' m : ℕ, levelEdgeMax f (k + m)) atTop (𝓝 0) := by
    have h1a : Tendsto (fun k : ℕ ↦ (∑' m : ℕ, levelEdgeMax f m) -
        ∑ m ∈ Finset.range k, levelEdgeMax f m) atTop
        (𝓝 ((∑' m : ℕ, levelEdgeMax f m) - ∑' m : ℕ, levelEdgeMax f m)) :=
      tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
    have h1 : Tendsto (fun k : ℕ ↦ (∑' m : ℕ, levelEdgeMax f m) -
        ∑ m ∈ Finset.range k, levelEdgeMax f m) atTop (𝓝 0) := by
      simpa only [sub_self] using h1a
    have h2 := h1.const_mul 4
    rw [mul_zero] at h2
    refine h2.congr fun k ↦ ?_
    congr 1
    have hsplit := hsum.sum_add_tsum_nat_add k
    have hcomm : (∑' m : ℕ, levelEdgeMax f (m + k)) = ∑' m : ℕ, levelEdgeMax f (k + m) := by
      refine tsum_congr fun m ↦ ?_; rw [add_comm]
    linarith
  refine Metric.continuous_iff.mpr fun p ε hε ↦ ?_
  obtain ⟨k, hk⟩ := (htail_zero.eventually (gt_mem_nhds hε)).exists
  refine ⟨(2 : ℝ)⁻¹ ^ k, by positivity, fun q hq ↦ ?_⟩
  have hsd : squareDist q p ≤ (2 : ℝ)⁻¹ ^ k := by
    have h1 : |q.1.1 - p.1.1| ≤ (2 : ℝ)⁻¹ ^ k := by
      have := (le_max_left (dist q.1 p.1) (dist q.2 p.2)).trans hq.le
      rwa [Subtype.dist_eq, Real.dist_eq] at this
    have h2 : |q.2.1 - p.2.1| ≤ (2 : ℝ)⁻¹ ^ k := by
      have := (le_max_right (dist q.1 p.1) (dist q.2 p.2)).trans hq.le
      rwa [Subtype.dist_eq, Real.dist_eq] at this
    exact max_le h1 h2
  rw [Real.dist_eq]
  exact (abs_dyadMod_sub_le hfin k hsd).trans_lt hk

end DyadicChaining

section LpTailBounds

/-- Explicit Kolmogorov chaining constant
$4^p \cdot 4 C / (1 - 2^{-(\beta - 2) / p})^p$. -/
public noncomputable def kolmogorovConst (p : ℕ) (β C : ℝ) : ℝ :=
  (4 : ℝ) ^ p * (4 * C) / (1 - (2 : ℝ) ^ (-(β - 2) / (p : ℝ))) ^ p

public lemma kolmogorovConst_nonneg {p : ℕ} (hp : 1 ≤ p) {β C : ℝ} (hβ : 2 < β) (hC : 0 ≤ C) :
    0 ≤ kolmogorovConst p β C := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hr_lt : (2 : ℝ) ^ (-(β - 2) / (p : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by linarith) hp_pos)
  have h1r : 0 < 1 - (2 : ℝ) ^ (-(β - 2) / (p : ℝ)) := sub_pos.mpr hr_lt
  unfold kolmogorovConst
  positivity

public lemma kolmogorovConst_mul (p : ℕ) (β c C : ℝ) :
    kolmogorovConst p β (c * C) = c * kolmogorovConst p β C := by
  unfold kolmogorovConst
  ring

private lemma aemeasurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (hs : s.Nonempty) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, AEMeasurable (g i) μ) :
    AEMeasurable (fun om ↦ s.sup' hs fun i ↦ g i om) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hne : s.Nonempty
    · have heq : (fun om ↦ (insert a s).sup' (Finset.insert_nonempty a s) fun i ↦ g i om) =
          fun om ↦ max (g a om) (s.sup' hne fun i ↦ g i om) := funext fun om ↦ by
        exact Finset.sup'_insert hne (f := fun i ↦ g i om)
      rw [heq]
      exact (hg a (Finset.mem_insert_self a s)).sup
        (ih hne fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simpa using hg a (Finset.mem_insert_self a ∅)

private lemma aemeasurable_levelEdgeMax {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ)
    (hmeas : ∀ p, AEStronglyMeasurable (fun om ↦ f om p) μ) (m : ℕ) :
    AEMeasurable (fun om ↦ levelEdgeMax (f om) m) μ := by
  unfold levelEdgeMax
  refine AEMeasurable.sup ?_ ?_
  · refine aemeasurable_finset_sup' Finset.univ Finset.univ_nonempty _ fun e _ ↦ ?_
    exact ((hmeas _).sub (hmeas _)).norm.aemeasurable
  · refine aemeasurable_finset_sup' Finset.univ Finset.univ_nonempty _ fun e _ ↦ ?_
    exact ((hmeas _).sub (hmeas _)).norm.aemeasurable

private lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (hs : s.Nonempty) (g : ι → Ω → ℝ) (hg : ∀ i ∈ s, Measurable (g i)) :
    Measurable (fun om ↦ s.sup' hs fun i ↦ g i om) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hne : s.Nonempty
    · have heq : (fun om ↦ (insert a s).sup' (Finset.insert_nonempty a s) fun i ↦ g i om) =
          fun om ↦ max (g a om) (s.sup' hne fun i ↦ g i om) := funext fun om ↦
        Finset.sup'_insert hne (f := fun i ↦ g i om)
      rw [heq]
      exact (hg a (Finset.mem_insert_self a s)).sup
        (ih hne fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simpa using hg a (Finset.mem_insert_self a ∅)

private lemma measurable_levelEdgeMax {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ)
    (hmeas : ∀ p, Measurable (fun om ↦ f om p)) (m : ℕ) :
    Measurable (fun om ↦ levelEdgeMax (f om) m) := by
  unfold levelEdgeMax
  refine Measurable.sup ?_ ?_
  · refine measurable_finset_sup' Finset.univ Finset.univ_nonempty _ fun e _ ↦ ?_
    exact ((hmeas _).sub (hmeas _)).norm
  · refine measurable_finset_sup' Finset.univ Finset.univ_nonempty _ fun e _ ↦ ?_
    exact ((hmeas _).sub (hmeas _)).norm

private lemma ofReal_sup'_rpow_le_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℝ) (_hg : ∀ i ∈ s, 0 ≤ g i) {p : ℝ} (_hp : 0 ≤ p) :
    ENNReal.ofReal (s.sup' hs g) ^ p ≤ ∑ i ∈ s, ENNReal.ofReal (g i) ^ p := by
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs g
  rw [hmax]
  exact Finset.single_le_sum (f := fun i ↦ ENNReal.ofReal (g i) ^ p) (fun _ _ ↦ zero_le) hi₀

private lemma lintegral_levelEdgeMax_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) {p : ℕ} (hp : 1 ≤ p) {β C : ℝ}
    (hC : 0 ≤ C) (hmeas : ∀ q, AEStronglyMeasurable (fun om ↦ f om q) μ)
    (hinc : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖f om a - f om b‖ₑ ^ (p : ℝ) ∂μ ≤ ENNReal.ofReal (C * squareDist a b ^ β))
    (m : ℕ) :
    ∫⁻ om, ENNReal.ofReal (levelEdgeMax (f om) m) ^ (p : ℝ) ∂μ ≤
      ENNReal.ofReal (4 * C * (2 : ℝ) ^ (-(m : ℝ) * (β - 2))) := by
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hpt : ∀ om : Ω, ENNReal.ofReal (levelEdgeMax (f om) m) ^ (p : ℝ) ≤
      (∑ e : Fin (2 ^ m) × Fin (2 ^ m + 1),
        ‖f om (dyadSq m ⟨e.1.1, by omega⟩ e.2) - f om (dyadSq m ⟨e.1.1 + 1, by omega⟩ e.2)‖ₑ ^
          (p : ℝ)) +
      (∑ e : Fin (2 ^ m + 1) × Fin (2 ^ m),
        ‖f om (dyadSq m e.1 ⟨e.2.1, by omega⟩) - f om (dyadSq m e.1 ⟨e.2.1 + 1, by omega⟩)‖ₑ ^
          (p : ℝ)) := fun om ↦ by
    let H := Finset.univ.sup' Finset.univ_nonempty fun e : Fin (2 ^ m) × Fin (2 ^ m + 1) ↦
      |f om (dyadSq m ⟨e.1.1, by omega⟩ e.2) - f om (dyadSq m ⟨e.1.1 + 1, by omega⟩ e.2)|
    let V := Finset.univ.sup' Finset.univ_nonempty fun e : Fin (2 ^ m + 1) × Fin (2 ^ m) ↦
      |f om (dyadSq m e.1 ⟨e.2.1, by omega⟩) - f om (dyadSq m e.1 ⟨e.2.1 + 1, by omega⟩)|
    have hH_le : ENNReal.ofReal H ^ (p : ℝ) ≤
        ∑ e : Fin (2 ^ m) × Fin (2 ^ m + 1),
          ‖f om (dyadSq m ⟨e.1.1, by omega⟩ e.2) - f om (dyadSq m ⟨e.1.1 + 1, by omega⟩ e.2)‖ₑ ^
            (p : ℝ) := by
      simpa only [Real.eNorm_eq_ofReal_abs] using
        ofReal_sup'_rpow_le_sum Finset.univ Finset.univ_nonempty _ (fun _ _ ↦ abs_nonneg _) hp_nn
    have hV_le : ENNReal.ofReal V ^ (p : ℝ) ≤
        ∑ e : Fin (2 ^ m + 1) × Fin (2 ^ m),
          ‖f om (dyadSq m e.1 ⟨e.2.1, by omega⟩) - f om (dyadSq m e.1 ⟨e.2.1 + 1, by omega⟩)‖ₑ ^
            (p : ℝ) := by
      simpa only [Real.eNorm_eq_ofReal_abs] using
        ofReal_sup'_rpow_le_sum Finset.univ Finset.univ_nonempty _ (fun _ _ ↦ abs_nonneg _) hp_nn
    rcases le_total H V with hle | hle
    · have : levelEdgeMax (f om) m = V := max_eq_right hle
      rw [this]; exact hV_le.trans le_add_self
    · have : levelEdgeMax (f om) m = H := max_eq_left hle
      rw [this]; exact hH_le.trans le_self_add
  have haeH : ∀ e : Fin (2 ^ m) × Fin (2 ^ m + 1),
      AEMeasurable (fun om ↦
        ‖f om (dyadSq m ⟨e.1.1, by omega⟩ e.2) - f om (dyadSq m ⟨e.1.1 + 1, by omega⟩ e.2)‖ₑ ^
          (p : ℝ)) μ := fun e ↦
    ((hmeas _).sub (hmeas _)).eNorm.pow_const _
  have haeV : ∀ e : Fin (2 ^ m + 1) × Fin (2 ^ m),
      AEMeasurable (fun om ↦
        ‖f om (dyadSq m e.1 ⟨e.2.1, by omega⟩) - f om (dyadSq m e.1 ⟨e.2.1 + 1, by omega⟩)‖ₑ ^
          (p : ℝ)) μ := fun e ↦
    ((hmeas _).sub (hmeas _)).eNorm.pow_const _
  have hsum_le : ∫⁻ om, ENNReal.ofReal (levelEdgeMax (f om) m) ^ (p : ℝ) ∂μ ≤
      (∑ e : Fin (2 ^ m) × Fin (2 ^ m + 1),
        ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ m) ^ β)) +
      (∑ e : Fin (2 ^ m + 1) × Fin (2 ^ m),
        ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ m) ^ β)) := by
    calc ∫⁻ om, ENNReal.ofReal (levelEdgeMax (f om) m) ^ (p : ℝ) ∂μ
        ≤ ∫⁻ om, ((∑ e : Fin (2 ^ m) × Fin (2 ^ m + 1),
              ‖f om (dyadSq m ⟨e.1.1, by omega⟩ e.2) -
                f om (dyadSq m ⟨e.1.1 + 1, by omega⟩ e.2)‖ₑ ^ (p : ℝ)) +
            (∑ e : Fin (2 ^ m + 1) × Fin (2 ^ m),
              ‖f om (dyadSq m e.1 ⟨e.2.1, by omega⟩) -
                f om (dyadSq m e.1 ⟨e.2.1 + 1, by omega⟩)‖ₑ ^ (p : ℝ))) ∂μ :=
          lintegral_mono hpt
      _ = (∑ e : Fin (2 ^ m) × Fin (2 ^ m + 1),
            ∫⁻ om, ‖f om (dyadSq m ⟨e.1.1, by omega⟩ e.2) -
              f om (dyadSq m ⟨e.1.1 + 1, by omega⟩ e.2)‖ₑ ^ (p : ℝ) ∂μ) +
          (∑ e : Fin (2 ^ m + 1) × Fin (2 ^ m),
            ∫⁻ om, ‖f om (dyadSq m e.1 ⟨e.2.1, by omega⟩) -
              f om (dyadSq m e.1 ⟨e.2.1 + 1, by omega⟩)‖ₑ ^ (p : ℝ) ∂μ) := by
          rw [lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun e _ ↦ haeH e),
            lintegral_finsetSum' _ fun e _ ↦ haeH e,
            lintegral_finsetSum' _ fun e _ ↦ haeV e]
      _ ≤ _ := add_le_add
          (Finset.sum_le_sum fun e _ ↦ by
            simpa only [squareDist_dyadSq_horiz] using
              hinc (dyadSq m ⟨e.1.1, by omega⟩ e.2) (dyadSq m ⟨e.1.1 + 1, by omega⟩ e.2))
          (Finset.sum_le_sum fun e _ ↦ by
            simpa only [squareDist_dyadSq_vert] using
              hinc (dyadSq m e.1 ⟨e.2.1, by omega⟩) (dyadSq m e.1 ⟨e.2.1 + 1, by omega⟩))
  refine hsum_le.trans ?_
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, ← add_mul]
  have hcard_le : ((2 ^ m * (2 ^ m + 1) : ℕ) : ℝ) + ((2 ^ m + 1) * 2 ^ m : ℕ) ≤
      4 * ((2 : ℝ) ^ m) ^ 2 := by
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    push_cast
    nlinarith
  have hcast_eq : (((2 ^ m * (2 ^ m + 1) : ℕ) : ℝ≥0∞) + (((2 ^ m + 1) * 2 ^ m : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (((2 ^ m * (2 ^ m + 1) : ℕ) : ℝ) + ((2 ^ m + 1) * 2 ^ m : ℕ)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hcast_eq, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow_eq : 4 * ((2 : ℝ) ^ m) ^ 2 * (C * ((2 : ℝ)⁻¹ ^ m) ^ β) =
      4 * C * (2 : ℝ) ^ (-(m : ℝ) * (β - 2)) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h1 : ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (2 * (m : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    have h2 : ((2 : ℝ)⁻¹ ^ m) ^ β = (2 : ℝ) ^ (-(m : ℝ) * β) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h2pos.le, ← Real.rpow_mul h2pos.le]
    rw [h1, h2]
    calc 4 * (2 : ℝ) ^ (2 * (m : ℝ)) * (C * (2 : ℝ) ^ (-(m : ℝ) * β))
        = 4 * C * ((2 : ℝ) ^ (2 * (m : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) * β)) := by ring
      _ = 4 * C * (2 : ℝ) ^ (2 * (m : ℝ) + -(m : ℝ) * β) := by
          rw [← Real.rpow_add h2pos]
      _ = 4 * C * (2 : ℝ) ^ (-(m : ℝ) * (β - 2)) := by congr 2; ring
  calc (((2 ^ m * (2 ^ m + 1) : ℕ) : ℝ) + ((2 ^ m + 1) * 2 ^ m : ℕ)) * (C * ((2 : ℝ)⁻¹ ^ m) ^ β)
      ≤ 4 * ((2 : ℝ) ^ m) ^ 2 * (C * ((2 : ℝ)⁻¹ ^ m) ^ β) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 4 * C * (2 : ℝ) ^ (-(m : ℝ) * (β - 2)) := hpow_eq

private lemma lintegral_dyadTail_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) {p : ℕ} (hp : 1 ≤ p) {β C : ℝ}
    (hβ : 2 < β) (hC : 0 ≤ C) (hmeas : ∀ q, AEStronglyMeasurable (fun om ↦ f om q) μ)
    (hinc : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖f om a - f om b‖ₑ ^ (p : ℝ) ∂μ ≤ ENNReal.ofReal (C * squareDist a b ^ β))
    (k : ℕ) :
    ∫⁻ om, dyadTail (f om) k ^ (p : ℝ) ∂μ ≤
      ENNReal.ofReal (4 * C / (1 - (2 : ℝ) ^ (-(β - 2) / (p : ℝ))) ^ p *
        (2 : ℝ) ^ (-(k : ℝ) * (β - 2))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ne0 : ((p : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp_top : ((p : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hp_ge1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  let r : ℝ := (2 : ℝ) ^ (-(β - 2) / (p : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by linarith) hp_pos)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hD_eLp : ∀ m : ℕ, eLpNorm (fun om ↦ levelEdgeMax (f om) m) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal ((4 * C) ^ ((p : ℝ)⁻¹) * r ^ m) := fun m ↦ by
    have haesm := (aemeasurable_levelEdgeMax f hmeas m).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top haesm, ENNReal.toReal_natCast]
    have hnorm : (fun om ↦ ‖levelEdgeMax (f om) m‖ₑ ^ (p : ℝ)) =
        fun om ↦ ENNReal.ofReal (levelEdgeMax (f om) m) ^ (p : ℝ) := funext fun om ↦ by
      rw [Real.eNorm_eq_ofReal (levelEdgeMax_nonneg (f om) m)]
    rw [hnorm]
    have hbd := lintegral_levelEdgeMax_rpow_le f hp hC hmeas hinc m
    calc (∫⁻ om, ENNReal.ofReal (levelEdgeMax (f om) m) ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ))
        ≤ (ENNReal.ofReal (4 * C * (2 : ℝ) ^ (-(m : ℝ) * (β - 2)))) ^ (1 / (p : ℝ)) :=
          ENNReal.rpow_le_rpow hbd (by positivity)
      _ = ENNReal.ofReal ((4 * C * (2 : ℝ) ^ (-(m : ℝ) * (β - 2))) ^ ((p : ℝ)⁻¹)) := by
          rw [one_div, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      _ = ENNReal.ofReal ((4 * C) ^ ((p : ℝ)⁻¹) * r ^ m) := by
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast r m,
            ← Real.rpow_mul (by norm_num)]
          congr 1; ring
  -- Bound partial sums S_N via Minkowski's inequality in L^p
  let S : ℕ → Ω → ℝ := fun N om ↦ ∑ m ∈ Finset.range N, levelEdgeMax (f om) (k + m)
  have hS_nn : ∀ N om, 0 ≤ S N om := fun N om ↦
    Finset.sum_nonneg fun m _ ↦ levelEdgeMax_nonneg (f om) (k + m)
  have hS_aem : ∀ N, AEMeasurable (S N) μ := fun N ↦
    Finset.aemeasurable_fun_sum _ fun m _ ↦ aemeasurable_levelEdgeMax f hmeas (k + m)
  have hS_bound : ∀ N : ℕ,
      ∫⁻ om, ENNReal.ofReal (S N om) ^ (p : ℝ) ∂μ ≤
        ENNReal.ofReal (4 * C / (1 - r) ^ p * (2 : ℝ) ^ (-(k : ℝ) * (β - 2))) := fun N ↦ by
    have heLp : eLpNorm (S N) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal ((4 * C) ^ ((p : ℝ)⁻¹) * (r ^ k / (1 - r))) := by
      have htri := eLpNorm_sum_le (μ := μ) (s := Finset.range N)
        (f := fun m om ↦ levelEdgeMax (f om) (k + m)) hp_ge1
      have hS_eq : (∑ m ∈ Finset.range N, fun om ↦ levelEdgeMax (f om) (k + m)) = S N :=
        funext fun om ↦ Finset.sum_apply om _ _
      rw [hS_eq] at htri
      calc eLpNorm (S N) (p : ℝ≥0∞) μ
          ≤ ∑ m ∈ Finset.range N, ENNReal.ofReal ((4 * C) ^ ((p : ℝ)⁻¹) * r ^ (k + m)) :=
            htri.trans (Finset.sum_le_sum fun m _ ↦ hD_eLp (k + m))
        _ = ENNReal.ofReal (∑ m ∈ Finset.range N, (4 * C) ^ ((p : ℝ)⁻¹) * r ^ (k + m)) :=
            (ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by positivity).symm
        _ ≤ ENNReal.ofReal ((4 * C) ^ ((p : ℝ)⁻¹) * (r ^ k / (1 - r))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hpow : (∑ m ∈ Finset.range N, r ^ (k + m)) =
                r ^ k * ∑ m ∈ Finset.range N, r ^ m := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ ↦ pow_add r k m
            rw [hpow, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ h1r_pos,
              inv_mul_cancel₀ h1r_pos.ne']
            linarith [pow_nonneg hr_pos.le N]
    have heLp_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) (f := S N)
      hp_ne0 hp_top (hS_aem N).aestronglyMeasurable
    rw [ENNReal.toReal_natCast] at heLp_eq
    have hnorm : (fun om ↦ ‖S N om‖ₑ ^ (p : ℝ)) = fun om ↦ ENNReal.ofReal (S N om) ^ (p : ℝ) :=
      funext fun om ↦ by rw [Real.eNorm_eq_ofReal (hS_nn N om)]
    rw [hnorm] at heLp_eq
    have hrpow := ENNReal.rpow_le_rpow (heLp_eq ▸ heLp) hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hrpow
    refine hrpow.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one,
      Real.rpow_natCast, div_pow, ← pow_mul, mul_comm k p, pow_mul]
    have hrp : r ^ p = (2 : ℝ) ^ (-(β - 2)) := by
      rw [← Real.rpow_natCast r p, ← Real.rpow_mul (by norm_num),
        div_mul_cancel₀ _ hp_pos.ne']
    rw [hrp, ← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
    have hexp : -(β - 2) * (k : ℝ) = -(k : ℝ) * (β - 2) := by ring
    rw [hexp]; ring
  -- Pass N → ∞ via Fatou's lemma (`lintegral_liminf_le'`)
  have hlim_pt : ∀ om : Ω,
      Tendsto (fun N : ℕ ↦ ENNReal.ofReal (S N om) ^ (p : ℝ)) atTop
        (𝓝 (dyadTail (f om) k ^ (p : ℝ))) := fun om ↦ by
    have hsum_eq : (fun N : ℕ ↦ ENNReal.ofReal (S N om)) =
        fun N ↦ ∑ m ∈ Finset.range N, ENNReal.ofReal (levelEdgeMax (f om) (k + m)) :=
      funext fun N ↦ ENNReal.ofReal_sum_of_nonneg fun m _ ↦ levelEdgeMax_nonneg (f om) (k + m)
    have htend_sum :
        Tendsto (fun N : ℕ ↦ ENNReal.ofReal (S N om)) atTop (𝓝 (dyadTail (f om) k)) := by
      rw [hsum_eq]; exact ENNReal.tendsto_nat_tsum _
    exact (ENNReal.continuous_rpow_const (y := (p : ℝ))).continuousAt.tendsto.comp htend_sum
  have hfatou : ∫⁻ om, liminf (fun N : ℕ ↦ ENNReal.ofReal (S N om) ^ (p : ℝ)) atTop ∂μ ≤
      liminf (fun N : ℕ ↦ ∫⁻ om, ENNReal.ofReal (S N om) ^ (p : ℝ) ∂μ) atTop :=
    lintegral_liminf_le' fun N ↦ (hS_aem N).ennreal_ofReal.pow_const _
  have hlhs : (∫⁻ om, dyadTail (f om) k ^ (p : ℝ) ∂μ) =
      ∫⁻ om, liminf (fun N : ℕ ↦ ENNReal.ofReal (S N om) ^ (p : ℝ)) atTop ∂μ :=
    lintegral_congr fun om ↦ (hlim_pt om).liminf_eq.symm
  rw [hlhs]
  exact hfatou.trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
    obtain ⟨N, hN⟩ := hb.exists
    exact hN.trans (hS_bound N))

private lemma measure_four_mul_dyadTail_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) {p : ℕ} (hp : 1 ≤ p) {β C : ℝ}
    (hβ : 2 < β) (hC : 0 ≤ C) (hmeas : ∀ q, AEStronglyMeasurable (fun om ↦ f om q) μ)
    (hinc : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖f om a - f om b‖ₑ ^ (p : ℝ) ∂μ ≤ ENNReal.ofReal (C * squareDist a b ^ β))
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    μ {om : Ω | ENNReal.ofReal δ ≤ 4 * dyadTail (f om) k} ≤
      ENNReal.ofReal (kolmogorovConst p β C / δ ^ p * (2 : ℝ) ^ (-(k : ℝ) * (β - 2))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hδ4_pos : 0 < δ / 4 := by positivity
  have hsub : {om : Ω | ENNReal.ofReal δ ≤ 4 * dyadTail (f om) k} ⊆
      {om : Ω | ENNReal.ofReal ((δ / 4) ^ p) ≤ dyadTail (f om) k ^ (p : ℝ)} := fun om hom ↦ by
    have h4eq : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    have hle1 : ENNReal.ofReal (δ / 4) ≤ dyadTail (f om) k := by
      have hmul : ENNReal.ofReal 4 * ENNReal.ofReal (δ / 4) = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      have h4ne0 : ENNReal.ofReal 4 ≠ 0 := by simp
      have h4net : ENNReal.ofReal 4 ≠ ⊤ := ENNReal.ofReal_ne_top
      exact (ENNReal.mul_le_mul_iff_right h4ne0 h4net).mp (by rw [hmul, ← h4eq]; exact hom)
    have hrpow := ENNReal.rpow_le_rpow hle1 hp_pos.le
    rw [ENNReal.ofReal_rpow_of_nonneg hδ4_pos.le hp_pos.le, Real.rpow_natCast] at hrpow
    exact hrpow
  have haem_tail : AEMeasurable (fun om ↦ dyadTail (f om) k ^ (p : ℝ)) μ :=
    (aemeasurable_of_tendsto_metrizable_ae'
      (fun N ↦ (Finset.aemeasurable_fun_sum (Finset.range N) fun m _ ↦
        (aemeasurable_levelEdgeMax f hmeas (k + m)).ennreal_ofReal))
      (.of_forall fun om ↦ ENNReal.tendsto_nat_tsum _)).pow_const _
  have hmarkov := mul_meas_ge_le_lintegral₀ haem_tail (ENNReal.ofReal ((δ / 4) ^ p))
  have hc_pos : 0 < (δ / 4) ^ p := pow_pos hδ4_pos p
  have hc_ne0 : ENNReal.ofReal ((δ / 4) ^ p) ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_net : ENNReal.ofReal ((δ / 4) ^ p) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (measure_mono hsub).trans ?_
  have hdiv : μ {om : Ω | ENNReal.ofReal ((δ / 4) ^ p) ≤ dyadTail (f om) k ^ (p : ℝ)} ≤
      (∫⁻ om, dyadTail (f om) k ^ (p : ℝ) ∂μ) / ENNReal.ofReal ((δ / 4) ^ p) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hc_ne0) (Or.inl hc_net)).mpr
      (by rw [mul_comm]; exact hmarkov)
  refine hdiv.trans ?_
  have hnum := lintegral_dyadTail_rpow_le f hp hβ hC hmeas hinc k
  refine (ENNReal.div_le_div_right hnum _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos hc_pos]
  congr 1
  unfold kolmogorovConst
  rw [div_pow]
  field_simp

end LpTailBounds

section PublicTheorems

/-- **2D Kolmogorov continuous modification on $[0, T] \times \mathbb{T}^1$**: any space-time
random field $X$ satisfying a uniform $L^p$ increment bound with exponent $\beta > 2$ and agreeing
with a deterministic continuous profile $w_0$ at $t = 0$ admits a continuous modification
$w : \Omega \to C([0, T] \times \mathbb{T}^1, \mathbb{R})$ agreeing pointwise with $w_0$ at
$t = 0$ for every $\omega \in \Omega$. -/
public theorem exists_continuous_modification_torus {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : ℝ} (hT : 0 < T)
    (X : Icc (0 : ℝ) T × UnitAddTorus (Fin 1) → Ω → ℝ)
    (w₀ : UnitAddTorus (Fin 1) → ℝ) (hw₀ : Continuous w₀)
    (hinit : ∀ om x, X (⟨0, left_mem_Icc.mpr hT.le⟩, x) om = w₀ x)
    {p : ℕ} (hp : 1 ≤ p) {β C : ℝ} (hβ : 2 < β) (hC : 0 ≤ C)
    (hmeas : ∀ z, AEStronglyMeasurable (X z) μ)
    (hinc : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖X (squareMap T hT.le a) om - X (squareMap T hT.le b) om‖ₑ ^ (p : ℝ) ∂μ ≤
        ENNReal.ofReal (C * squareDist a b ^ β)) :
    ∃ w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ),
      (∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), (fun om ↦ w om z) =ᵐ[μ] X z) ∧
      (∀ (om : Ω) (x : UnitAddTorus (Fin 1)), w om (⟨0, left_mem_Icc.mpr hT.le⟩, x) = w₀ x) ∧
      (∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), Measurable (fun om ↦ w om z)) := by
  classical
  let X' : Icc (0 : ℝ) T × UnitAddTorus (Fin 1) → Ω → ℝ := fun z ↦
    if z.1.1 = 0 then fun _ ↦ w₀ z.2 else (hmeas z).mk (X z)
  have hX'_meas : ∀ z, Measurable (X' z) := fun z ↦ by
    dsimp only [X']
    split_ifs
    · exact measurable_const
    · exact (hmeas z).measurable_mk
  have hX'_ae : ∀ z, X' z =ᵐ[μ] X z := fun z ↦ by
    dsimp only [X']
    split_ifs with hz
    · have hz_eq : z = (⟨0, left_mem_Icc.mpr hT.le⟩, z.2) := Prod.ext (Subtype.ext hz) rfl
      exact .of_forall fun om ↦ by rw [hz_eq, hinit]
    · exact (hmeas z).ae_eq_mk.symm
  have hX'_init : ∀ om x, X' (⟨0, left_mem_Icc.mpr hT.le⟩, x) om = w₀ x := fun _ _ ↦ by
    simp [X']
  let f : Ω → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ := fun om q ↦ X' (squareMap T hT.le q) om
  have hf_m : ∀ q, Measurable (fun om ↦ f om q) := fun q ↦ hX'_meas _
  have hf_meas : ∀ q, AEStronglyMeasurable (fun om ↦ f om q) μ := fun q ↦
    (hf_m q).aestronglyMeasurable
  have hf_inc : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖f om a - f om b‖ₑ ^ (p : ℝ) ∂μ ≤ ENNReal.ofReal (C * squareDist a b ^ β) :=
    fun a b ↦ by
      have hae : (fun om ↦ ‖f om a - f om b‖ₑ ^ (p : ℝ)) =ᵐ[μ]
          fun om ↦ ‖X (squareMap T hT.le a) om - X (squareMap T hT.le b) om‖ₑ ^ (p : ℝ) := by
        filter_upwards [hX'_ae (squareMap T hT.le a), hX'_ae (squareMap T hT.le b)] with om h1 h2
        dsimp only [f]
        rw [h1, h2]
      rw [lintegral_congr_ae hae]
      exact hinc a b
  have hfin_ae : ∀ᵐ om ∂μ, dyadTail (f om) 0 < ⊤ := by
    have hint : ∫⁻ om, dyadTail (f om) 0 ^ (p : ℝ) ∂μ < ⊤ :=
      (lintegral_dyadTail_rpow_le f hp hβ hC hf_meas hf_inc 0).trans_lt ENNReal.ofReal_lt_top
    have haem_tail0 : AEMeasurable (fun om ↦ dyadTail (f om) 0 ^ (p : ℝ)) μ :=
      (aemeasurable_of_tendsto_metrizable_ae'
        (fun N ↦ (Finset.aemeasurable_fun_sum (Finset.range N) fun m _ ↦
          (aemeasurable_levelEdgeMax f hf_meas (0 + m)).ennreal_ofReal))
        (.of_forall fun om ↦ ENNReal.tendsto_nat_tsum _)).pow_const _
    have hae_pow : ∀ᵐ om ∂μ, dyadTail (f om) 0 ^ (p : ℝ) ≠ ⊤ :=
      (ae_lt_top' haem_tail0 hint.ne).mono fun _ h ↦ h.ne
    filter_upwards [hae_pow] with om hom
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hom
    exact hom rfl
  let w₀Cont : C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ) :=
    ⟨fun z ↦ w₀ z.2, hw₀.comp continuous_snd⟩
  let w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ) := fun om ↦
    if hfin : dyadTail (f om) 0 < ⊤ then
      descendSquareMap hT (dyadMod (f om)) (continuous_dyadMod hfin) fun u ↦ by
        unfold dyadMod
        congr 1; funext m
        have hsq : squareMap T hT.le (floorSq m (u, ⟨0, left_mem_Icc.mpr zero_le_one⟩)) =
            squareMap T hT.le (floorSq m (u, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) := by
          simp only [floorSq, dyadSq, floorIdx_zero, floorIdx_one, dyadPt_zero, dyadPt_last]
          exact squareMap_periodic T hT.le _
        dsimp only [f]
        rw [hsq]
    else w₀Cont
  refine ⟨w, fun z ↦ ?_, fun om x ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := surjective_squareMap hT z
    have hhp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlim_ae : ∀ᵐ om ∂μ,
        Tendsto (fun m : ℕ ↦ ‖f om (floorSq m q) - f om q‖ₑ ^ (p : ℝ)) atTop
          (𝓝 (‖w om (squareMap T hT.le q) - f om q‖ₑ ^ (p : ℝ))) := by
      filter_upwards [hfin_ae] with om hfin
      have hw_eq : w om (squareMap T hT.le q) = dyadMod (f om) q := by
        simp only [w, hfin, ↓reduceDIte, descendSquareMap_apply]
      rw [hw_eq]
      have hsub := (tendsto_dyadMod hfin q).sub (tendsto_const_nhds (x := f om q))
      have hen : Tendsto (fun m : ℕ ↦ ‖f om (floorSq m q) - f om q‖ₑ) atTop
          (𝓝 ‖dyadMod (f om) q - f om q‖ₑ) :=
        continuous_eNorm.continuousAt.tendsto.comp hsub
      exact (ENNReal.continuous_rpow_const (y := (p : ℝ))).continuousAt.tendsto.comp hen
    have hzero_int : ∫⁻ om, ‖w om (squareMap T hT.le q) - f om q‖ₑ ^ (p : ℝ) ∂μ = 0 := by
      refine le_antisymm ?_ zero_le
      have hcongr : ∫⁻ om, ‖w om (squareMap T hT.le q) - f om q‖ₑ ^ (p : ℝ) ∂μ =
          ∫⁻ om, liminf (fun m : ℕ ↦ ‖f om (floorSq m q) - f om q‖ₑ ^ (p : ℝ)) atTop ∂μ :=
        lintegral_congr_ae (hlim_ae.mono fun om hom ↦ hom.liminf_eq.symm)
      rw [hcongr]
      have hfatou : ∫⁻ om, liminf (fun m : ℕ ↦ ‖f om (floorSq m q) - f om q‖ₑ ^ (p : ℝ)) atTop ∂μ ≤
          liminf (fun m : ℕ ↦ ∫⁻ om, ‖f om (floorSq m q) - f om q‖ₑ ^ (p : ℝ) ∂μ) atTop :=
        lintegral_liminf_le' fun m ↦ ((hf_meas _).sub (hf_meas _)).eNorm.pow_const _
      have htend0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ m) ^ β)) atTop (𝓝 0) := by
        have hr : Tendsto (fun m : ℕ ↦ C * ((2 : ℝ)⁻¹ ^ m) ^ β) atTop (𝓝 (C * 0)) := by
          refine tendsto_const_nhds.mul ?_
          have hpow : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ m)) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
          have hrpow : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ m) ^ β) atTop (𝓝 ((0 : ℝ) ^ β)) :=
            (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ β)).continuousAt.tendsto.comp hpow
          simpa only [Real.zero_rpow (by linarith : β ≠ 0)] using hrpow
        rw [mul_zero] at hr
        have hof : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ m) ^ β)) atTop
            (𝓝 (ENNReal.ofReal 0)) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
        simpa only [ENNReal.ofReal_zero] using hof
      have hbd_m : ∀ m : ℕ, ∫⁻ om, ‖f om (floorSq m q) - f om q‖ₑ ^ (p : ℝ) ∂μ ≤
          ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ m) ^ β) := fun m ↦
        (hf_inc (floorSq m q) q).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (squareDist_nonneg _ _)
            (squareDist_floorSq_le m q) (by linarith)) hC))
      have hliminf0 : liminf (fun m : ℕ ↦ ∫⁻ om, ‖f om (floorSq m q) - f om q‖ₑ ^ (p : ℝ) ∂μ)
          atTop ≤ 0 := by
        rw [← htend0.liminf_eq]
        exact liminf_le_liminf (Eventually.of_forall hbd_m)
          (by isBoundedDefault) (by isBoundedDefault)
      exact hfatou.trans hliminf0
    have haem_diff : AEMeasurable (fun om ↦ ‖w om (squareMap T hT.le q) - f om q‖ₑ ^ (p : ℝ)) μ :=
      aemeasurable_of_tendsto_metrizable_ae'
        (fun m ↦ ((hf_meas _).sub (hf_meas _)).eNorm.pow_const _) hlim_ae
    have hae_zero := (lintegral_eq_zero_iff' haem_diff).mp hzero_int
    have hae_X' : (fun om ↦ w om (squareMap T hT.le q)) =ᵐ[μ] X' (squareMap T hT.le q) := by
      filter_upwards [hae_zero] with om hom
      have hen0 : ‖w om (squareMap T hT.le q) - f om q‖ₑ = 0 := by
        by_contra hne
        have hpos : (0 : ℝ≥0∞) < ‖w om (squareMap T hT.le q) - f om q‖ₑ ^ (p : ℝ) :=
          ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne) hhp.le
        exact hpos.ne' hom
      exact sub_eq_zero.mp (eNorm_eq_zero.mp hen0)
    exact hae_X'.trans (hX'_ae (squareMap T hT.le q))
  · by_cases hfin : dyadTail (f om) 0 < ⊤
    · have hlift_mem := (AddCircle.equivIco (1 : ℝ) 0 (x 0)).2
      let v : Icc (0 : ℝ) 1 := ⟨torusLift x 0, by
        rw [torusLift_apply]; exact ⟨hlift_mem.1, by linarith [hlift_mem.2]⟩⟩
      let q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 := (⟨0, left_mem_Icc.mpr zero_le_one⟩, v)
      have hsq : squareMap T hT.le q = (⟨0, left_mem_Icc.mpr hT.le⟩, x) := by
        apply Prod.ext
        · ext; simp [squareMap, q]
        · have hfun : (fun _ : Fin 1 ↦ torusLift x 0) = torusLift x :=
            funext fun i ↦ congrArg (torusLift x) (Subsingleton.elim 0 i)
          simp only [squareMap_snd, q, v, hfun, torusQuotient_torusLift]
      rw [← hsq]
      simp only [w, hfin, ↓reduceDIte, descendSquareMap_apply]
      have htend1 := tendsto_dyadMod hfin q
      have htend2 : Tendsto (fun m : ℕ ↦ f om (floorSq m q)) atTop (𝓝 (w₀ x)) := by
        have heq_m : (fun m : ℕ ↦ f om (floorSq m q)) =
            fun m ↦ w₀ (squareMap T hT.le (floorSq m q)).2 := funext fun m ↦ by
          dsimp only [f]
          have hfst : (squareMap T hT.le (floorSq m q)).1 = ⟨0, left_mem_Icc.mpr hT.le⟩ := by
            ext; simp [squareMap, floorSq, dyadSq, q, dyadPt, floorIdx]
          have hpair : squareMap T hT.le (floorSq m q) =
              (⟨0, left_mem_Icc.mpr hT.le⟩, (squareMap T hT.le (floorSq m q)).2) :=
            Prod.ext hfst rfl
          rw [hpair, hX'_init]
        rw [heq_m]
        have hcont_w0 : Continuous fun r : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦
            w₀ (squareMap T hT.le r).2 :=
          hw₀.comp (continuous_snd.comp (continuous_squareMap T hT.le))
        have hx_eq : w₀ (squareMap T hT.le q).2 = w₀ x := by rw [hsq]
        rw [← hx_eq]
        exact hcont_w0.continuousAt.tendsto.comp (tendsto_floorSq q)
      exact tendsto_nhds_unique htend1 htend2
    · simp only [w, hfin, ↓reduceDIte, w₀Cont, ContinuousMap.coe_mk]
  · obtain ⟨q, rfl⟩ := surjective_squareMap hT z
    have htail_m : Measurable (fun om ↦ dyadTail (f om) 0) :=
      measurable_of_tendsto_metrizable
        (fun N ↦ Finset.measurable_sum (Finset.range N) fun m _ ↦
          (measurable_levelEdgeMax f hf_m (0 + m)).ennreal_ofReal)
        (tendsto_pi_nhds.mpr fun om ↦ ENNReal.tendsto_nat_tsum _)
    have hset_m : MeasurableSet {om : Ω | dyadTail (f om) 0 < ⊤} :=
      measurableSet_lt htail_m measurable_const
    let g : ℕ → Ω → ℝ := fun m om ↦
      if dyadTail (f om) 0 < ⊤ then f om (floorSq m q) else w₀ (squareMap T hT.le q).2
    have hg_m : ∀ m, Measurable (g m) := fun m ↦
      Measurable.ite hset_m (hf_m (floorSq m q)) measurable_const
    have hlim : Tendsto g atTop (𝓝 fun om ↦ w om (squareMap T hT.le q)) :=
      tendsto_pi_nhds.mpr fun om ↦ by
        by_cases hfin : dyadTail (f om) 0 < ⊤
        · have heq : (fun m ↦ g m om) = fun m ↦ f om (floorSq m q) := funext fun m ↦ by
            simp only [g, hfin, ↓reduceIte]
          rw [heq]
          simpa only [w, hfin, ↓reduceDIte, descendSquareMap_apply] using tendsto_dyadMod hfin q
        · have heq : (fun m ↦ g m om) = fun _ ↦ w₀ (squareMap T hT.le q).2 := funext fun m ↦ by
            simp only [g, hfin, ↓reduceIte]
          rw [heq]
          simpa only [w, hfin, ↓reduceDIte, w₀Cont, ContinuousMap.coe_mk] using tendsto_const_nhds
    exact measurable_of_tendsto_metrizable hg_m hlim

/-- Quantitative modulus-of-continuity tail bound for any continuous space-time random field
$w : \Omega \to C([0, T] \times \mathbb{T}^1, \mathbb{R})$ satisfying an $L^p$ increment bound
with exponent $\beta > 2$. -/
public theorem measure_exists_modulus_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℝ} (hT : 0 ≤ T) (w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ))
    {p : ℕ} (hp : 1 ≤ p) {β C : ℝ} (hβ : 2 < β) (hC : 0 ≤ C)
    (hmeas : ∀ z, AEStronglyMeasurable (fun om ↦ w om z) μ)
    (hinc : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖w om (squareMap T hT a) - w om (squareMap T hT b)‖ₑ ^ (p : ℝ) ∂μ ≤
        ENNReal.ofReal (C * squareDist a b ^ β))
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    μ {om : Ω | ∃ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
        squareDist a b ≤ (2 : ℝ)⁻¹ ^ k ∧
        δ ≤ |w om (squareMap T hT a) - w om (squareMap T hT b)|} ≤
      ENNReal.ofReal (kolmogorovConst p β C / δ ^ p * (2 : ℝ) ^ (-(k : ℝ) * (β - 2))) := by
  let f : Ω → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ := fun om q ↦ w om (squareMap T hT q)
  have hsub : {om : Ω | ∃ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      squareDist a b ≤ (2 : ℝ)⁻¹ ^ k ∧ δ ≤ |f om a - f om b|} ⊆
      {om : Ω | ENNReal.ofReal δ ≤ 4 * dyadTail (f om) k} := by
    rintro om ⟨a, b, hab, hge⟩
    have hf_cont : Continuous (f om) := (w om).continuous.comp (continuous_squareMap T hT)
    exact (ENNReal.ofReal_le_ofReal hge).trans
      (ofReal_abs_sub_le_four_mul_dyadTail_of_continuous hf_cont k hab)
  exact (measure_mono hsub).trans
    (measure_four_mul_dyadTail_ge_le f hp hβ hC (fun q ↦ hmeas _) hinc k hδ)

/-- Global supremum deviation bound ($k = 0$) for any continuous space-time random field
$w : \Omega \to C([0, T] \times \mathbb{T}^1, \mathbb{R})$ satisfying an $L^p$ increment bound
with exponent $\beta > 2$. -/
public theorem measure_exists_sub_zero_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℝ} (hT : 0 < T) (w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ))
    {p : ℕ} (hp : 1 ≤ p) {β C : ℝ} (hβ : 2 < β) (hC : 0 ≤ C)
    (hmeas : ∀ z, AEStronglyMeasurable (fun om ↦ w om z) μ)
    (hinc : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖w om (squareMap T hT.le a) - w om (squareMap T hT.le b)‖ₑ ^ (p : ℝ) ∂μ ≤
        ENNReal.ofReal (C * squareDist a b ^ β))
    {δ : ℝ} (hδ : 0 < δ) :
    μ {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        δ ≤ |w om z - w om (⟨0, left_mem_Icc.mpr hT.le⟩, 0)|} ≤
      ENNReal.ofReal (kolmogorovConst p β C / δ ^ p) := by
  let p₀ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
    (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩)
  have hsq0 : squareMap T hT.le p₀ = (⟨0, left_mem_Icc.mpr hT.le⟩, 0) := by
    apply Prod.ext
    · ext; simp [squareMap, p₀]
    · ext i; simp [squareMap, p₀]
  have hsub : {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        δ ≤ |w om z - w om (⟨0, left_mem_Icc.mpr hT.le⟩, 0)|} ⊆
      {om : Ω | ∃ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
        squareDist a b ≤ (2 : ℝ)⁻¹ ^ 0 ∧
        δ ≤ |w om (squareMap T hT.le a) - w om (squareMap T hT.le b)|} := by
    rintro om ⟨z, hge⟩
    obtain ⟨a, rfl⟩ := surjective_squareMap hT z
    refine ⟨a, p₀, by simpa using squareDist_le_one a p₀, by rwa [hsq0]⟩
  have hbd := measure_exists_modulus_ge_le hT.le w hp hβ hC hmeas hinc 0 hδ
  simpa only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] using
    (measure_mono hsub).trans hbd

/-- Uniform convergence in probability on $[0, T] \times \mathbb{T}^1$ from pointwise convergence
in probability and uniform $L^p$ increment bounds with exponent $\beta > 2$. -/
public theorem tendsto_measure_exists_sub_ge_of_pointwise_and_inc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : ℝ} (hT : 0 < T)
    (wEps : ℝ → Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ))
    (w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ))
    {p : ℕ} (hp : 1 ≤ p) {β C : ℝ} (hβ : 2 < β) (hC : 0 ≤ C)
    (hmeas_w : ∀ z, AEStronglyMeasurable (fun om ↦ w om z) μ)
    (hinc_w : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖w om (squareMap T hT.le a) - w om (squareMap T hT.le b)‖ₑ ^ (p : ℝ) ∂μ ≤
        ENNReal.ofReal (C * squareDist a b ^ β))
    (hmeas_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z, AEStronglyMeasurable (fun om ↦ wEps ε om z) μ)
    (hinc_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖wEps ε om (squareMap T hT.le a) - wEps ε om (squareMap T hT.le b)‖ₑ ^ (p : ℝ) ∂μ ≤
        ENNReal.ofReal (C * squareDist a b ^ β))
    (hpt : ∀ (z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1)) (δ : ℝ), 0 < δ →
      Tendsto (fun ε : ℝ ↦ μ {om : Ω | δ ≤ |wEps ε om z - w om z|}) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun ε : ℝ ↦ μ {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        δ ≤ |wEps ε om z - w om z|}) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun δ hδ ↦ by
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη ↦ ?_
  let η' : ℝ := if η = ⊤ then 1 / 2 else min η.toReal 1 / 2
  have hη'_pos : 0 < η' := by
    by_cases htop : η = ⊤
    · simp [η', htop]
    · simp only [η', htop, ↓reduceIte]
      exact half_pos (lt_min (ENNReal.toReal_pos hη.ne' htop) zero_lt_one)
  have hη'_le : ENNReal.ofReal (η' + η') ≤ η := by
    by_cases htop : η = ⊤
    · subst htop; exact le_top
    · have hsum : η' + η' = min η.toReal 1 := by simp only [η', htop, ↓reduceIte]; ring
      rw [hsum]
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ENNReal.ofReal_toReal_le
  have hδ3 : 0 < δ / 3 := by positivity
  -- Choose grid level k so that both modulus tails sum to < η'
  have htail_zero : Tendsto (fun k : ℕ ↦
      2 * (kolmogorovConst p β C / (δ / 3) ^ p * (2 : ℝ) ^ (-(k : ℝ) * (β - 2))))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (-(β - 2))) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    have hmul := hpow.const_mul (2 * (kolmogorovConst p β C / (δ / 3) ^ p))
    rw [mul_zero] at hmul
    refine hmul.congr fun k ↦ ?_
    rw [mul_assoc]; congr 2
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  obtain ⟨k, hk⟩ := (htail_zero.eventually (gt_mem_nhds hη'_pos)).exists
  -- Finite grid G_k = {squareMap (dyadSq k i j)}
  let gridPt : Fin (2 ^ k + 1) × Fin (2 ^ k + 1) → Icc (0 : ℝ) T × UnitAddTorus (Fin 1) :=
    fun ij ↦ squareMap T hT.le (dyadSq k ij.1 ij.2)
  have hgrid_tend : Tendsto (fun ε : ℝ ↦
      ∑ ij : Fin (2 ^ k + 1) × Fin (2 ^ k + 1),
        μ {om : Ω | δ / 3 ≤ |wEps ε om (gridPt ij) - w om (gridPt ij)|})
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin (2 ^ k + 1) × Fin (2 ^ k + 1)))
      fun ij _ ↦ hpt (gridPt ij) (δ / 3) hδ3
    simpa only [Finset.sum_const_zero] using this
  have hgrid_ev := ENNReal.tendsto_nhds_zero.mp hgrid_tend (ENNReal.ofReal η')
    (ENNReal.ofReal_pos.mpr hη'_pos)
  filter_upwards [hmeas_eps, hinc_eps, hgrid_ev] with ε hm_eps hi_eps hg_eps
  let A_eps : Set Ω := {om | ∃ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
    squareDist a b ≤ (2 : ℝ)⁻¹ ^ k ∧
    δ / 3 ≤ |wEps ε om (squareMap T hT.le a) - wEps ε om (squareMap T hT.le b)|}
  let A_w : Set Ω := {om | ∃ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
    squareDist a b ≤ (2 : ℝ)⁻¹ ^ k ∧
    δ / 3 ≤ |w om (squareMap T hT.le a) - w om (squareMap T hT.le b)|}
  let A_grid : Set Ω := ⋃ ij : Fin (2 ^ k + 1) × Fin (2 ^ k + 1),
    {om | δ / 3 ≤ |wEps ε om (gridPt ij) - w om (gridPt ij)|}
  have hsub : {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      δ ≤ |wEps ε om z - w om z|} ⊆ (A_eps ∪ A_w) ∪ A_grid := by
    rintro om ⟨z, hge⟩
    obtain ⟨a, rfl⟩ := surjective_squareMap hT z
    let ij : Fin (2 ^ k + 1) × Fin (2 ^ k + 1) := (floorIdx k a.1, floorIdx k a.2)
    let b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 := dyadSq k ij.1 ij.2
    have hab : squareDist b a ≤ (2 : ℝ)⁻¹ ^ k := squareDist_floorSq_le k a
    have hab' : squareDist a b ≤ (2 : ℝ)⁻¹ ^ k := by rwa [squareDist_comm]
    by_contra hnot
    simp only [A_eps, A_w, A_grid, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists,
      not_and, not_le] at hnot
    have h1 := hnot.1.1 a b hab'
    have h2 := hnot.1.2 a b hab'
    have h3 : |wEps ε om (squareMap T hT.le b) - w om (squareMap T hT.le b)| < δ / 3 := hnot.2 ij
    have htri : |wEps ε om (squareMap T hT.le a) - w om (squareMap T hT.le a)| ≤
        |wEps ε om (squareMap T hT.le a) - wEps ε om (squareMap T hT.le b)| +
        |wEps ε om (squareMap T hT.le b) - w om (squareMap T hT.le b)| +
        |w om (squareMap T hT.le a) - w om (squareMap T hT.le b)| := by
      have t1 := abs_sub_le (wEps ε om (squareMap T hT.le a))
        (wEps ε om (squareMap T hT.le b)) (w om (squareMap T hT.le a))
      have t2 := abs_sub_le (wEps ε om (squareMap T hT.le b))
        (w om (squareMap T hT.le b)) (w om (squareMap T hT.le a))
      rw [abs_sub_comm (w om (squareMap T hT.le b)) (w om (squareMap T hT.le a))] at t2
      linarith
    linarith
  have hbd_eps := measure_exists_modulus_ge_le hT.le (wEps ε) hp hβ hC hm_eps hi_eps k hδ3
  have hbd_w := measure_exists_modulus_ge_le hT.le w hp hβ hC hmeas_w hinc_w k hδ3
  have hbd_grid : μ A_grid ≤ ENNReal.ofReal η' :=
    (measure_iUnion_fintype_le μ _).trans hg_eps
  have hkc_nn : 0 ≤ kolmogorovConst p β C / (δ / 3) ^ p * (2 : ℝ) ^ (-(k : ℝ) * (β - 2)) :=
    mul_nonneg (div_nonneg (kolmogorovConst_nonneg hp hβ hC) (by positivity)) (by positivity)
  have hmod_sum : μ A_eps + μ A_w ≤ ENNReal.ofReal η' := by
    refine (add_le_add hbd_eps hbd_w).trans ?_
    rw [← ENNReal.ofReal_add hkc_nn hkc_nn, ← two_mul]
    exact ENNReal.ofReal_le_ofReal hk.le
  calc μ {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), δ ≤ |wEps ε om z - w om z|}
      ≤ μ ((A_eps ∪ A_w) ∪ A_grid) := measure_mono hsub
    _ ≤ μ (A_eps ∪ A_w) + μ A_grid := measure_union_le _ _
    _ ≤ (μ A_eps + μ A_w) + μ A_grid := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ ENNReal.ofReal η' + ENNReal.ofReal η' := add_le_add hmod_sum hbd_grid
    _ = ENNReal.ofReal (η' + η') := (ENNReal.ofReal_add hη'_pos.le hη'_pos.le).symm
    _ ≤ η := hη'_le

/-- $L^2$-pointwise wrapper for `tendsto_measure_exists_sub_ge_of_pointwise_and_inc`: pointwise
convergence in $L^2(\mu)$ plus uniform $L^p$ increment bounds with exponent $\beta > 2$ implies
uniform convergence in probability on $[0, T] \times \mathbb{T}^1$. -/
public theorem tendsto_measure_exists_sub_ge_of_L2_and_inc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : ℝ} (hT : 0 < T)
    (wEps : ℝ → Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ))
    (w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ))
    {p : ℕ} (hp : 1 ≤ p) {β C : ℝ} (hβ : 2 < β) (hC : 0 ≤ C)
    (hmeas_w : ∀ z, AEStronglyMeasurable (fun om ↦ w om z) μ)
    (hinc_w : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖w om (squareMap T hT.le a) - w om (squareMap T hT.le b)‖ₑ ^ (p : ℝ) ∂μ ≤
        ENNReal.ofReal (C * squareDist a b ^ β))
    (hmeas_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z, AEStronglyMeasurable (fun om ↦ wEps ε om z) μ)
    (hinc_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖wEps ε om (squareMap T hT.le a) - wEps ε om (squareMap T hT.le b)‖ₑ ^ (p : ℝ) ∂μ ≤
        ENNReal.ofReal (C * squareDist a b ^ β))
    (hL2 : ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      Tendsto (fun ε : ℝ ↦ ∫⁻ om, ‖wEps ε om z - w om z‖ₑ ^ (2 : ℝ) ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun ε : ℝ ↦ μ {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        δ ≤ |wEps ε om z - w om z|}) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_measure_exists_sub_ge_of_pointwise_and_inc hT wEps w hp hβ hC
    hmeas_w hinc_w hmeas_eps hinc_eps fun z δ hδ ↦ ?_
  have hc_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hc_ne0 : ENNReal.ofReal (δ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_net : ENNReal.ofReal (δ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiv_tend : Tendsto
      (fun ε : ℝ ↦ (∫⁻ om, ‖wEps ε om z - w om z‖ₑ ^ (2 : ℝ) ∂μ) / ENNReal.ofReal (δ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmul := ENNReal.Tendsto.mul_const (hL2 z) (Or.inr (ENNReal.inv_ne_top.mpr hc_ne0))
    rw [zero_mul] at hmul
    exact hmul.congr fun ε ↦ (div_eq_mul_inv _ _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_tend
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hmeas_eps] with ε hm_eps
  have hsub : {om : Ω | δ ≤ |wEps ε om z - w om z|} ⊆
      {om : Ω | ENNReal.ofReal (δ ^ 2) ≤ ‖wEps ε om z - w om z‖ₑ ^ (2 : ℝ)} := fun om hom ↦ by
    have hle := ENNReal.ofReal_le_ofReal hom
    have hr := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 2)
    have h2cast : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [ENNReal.ofReal_rpow_of_nonneg hδ.le (by norm_num), h2cast, Real.rpow_natCast,
      ← Real.eNorm_eq_ofReal_abs, ← h2cast] at hr
    exact hr
  have haem : AEMeasurable (fun om ↦ ‖wEps ε om z - w om z‖ₑ ^ (2 : ℝ)) μ :=
    ((hm_eps z).sub (hmeas_w z)).eNorm.pow_const _
  have hmarkov := mul_meas_ge_le_lintegral₀ haem (ENNReal.ofReal (δ ^ 2))
  exact (measure_mono hsub).trans ((ENNReal.le_div_iff_mul_le (Or.inl hc_ne0) (Or.inl hc_net)).mpr
    (by rw [mul_comm]; exact hmarkov))

end PublicTheorems

end ProbabilityTheory.KpzColeHopf

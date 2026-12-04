module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Algebra.Support

public section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace
noncomputable section

namespace TauCeti
namespace NashKuiper

section RankOneDecomposition

/-- Householder unit vector. -/
def householderUnit {n : ℕ} (hn : 0 < n) (ξ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ℝ ∙ (EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩ - ξ))ᗮ.reflection

theorem householderUnit_basis_zero {n : ℕ} (hn : 0 < n) (ξ : EuclideanSpace ℝ (Fin n))
    (hξ : ‖ξ‖ = 1) :
    householderUnit hn ξ (EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩) = ξ :=
  Submodule.reflection_sub (by rw [(EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1, hξ])

/-- Rank-one basis direction. -/
def rankOneDir {n : ℕ} (p : Fin n × Fin n) : EuclideanSpace ℝ (Fin n) :=
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  if p.1 = p.2 then e p.1
  else if p.1 < p.2 then (Real.sqrt 2)⁻¹ • (e p.1 + e p.2)
  else (Real.sqrt 2)⁻¹ • (e p.2 - e p.1)

@[simp]
theorem norm_rankOneDir {n : ℕ} (p : Fin n × Fin n) : ‖rankOneDir p‖ = 1 := by
  have ho := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
  have h2 : ∀ {v : EuclideanSpace ℝ (Fin n)}, ‖v‖ ^ 2 = 2 →
      ‖(Real.sqrt 2)⁻¹ • v‖ = 1 := fun {v} hv ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Real.sqrt_sq (norm_nonneg v), hv,
      inv_mul_cancel₀ (by positivity)]
  unfold rankOneDir; dsimp only; split_ifs with h1 h2'
  · exact ho.1 p.1
  · exact h2 (by rw [norm_add_sq_real, ho.1, ho.1, ho.2 h1]; ring)
  · exact h2 (by rw [norm_sub_sq_real, ho.1, ho.1, ho.2 (Ne.symm h1)]; ring)

/-- Rank-one decomposition coefficient. -/
def rankOneCoeff {n : ℕ} (p : Fin n × Fin n) (A : Fin n → Fin n → ℝ) : ℝ :=
  if p.1 = p.2 then A p.1 p.1 - ((n : ℝ) - 1) / (2 * (n : ℝ))
  else if p.1 < p.2 then 1 / (2 * (n : ℝ)) + A p.1 p.2
  else 1 / (2 * (n : ℝ)) - A p.2 p.1

theorem rankOneCoeff_apply {n : ℕ} (p : Fin n × Fin n) (A : Fin n → Fin n → ℝ) :
    rankOneCoeff p A =
      if p.1 = p.2 then A p.1 p.1 - ((n : ℝ) - 1) / (2 * (n : ℝ))
      else if p.1 < p.2 then 1 / (2 * (n : ℝ)) + A p.1 p.2
      else 1 / (2 * (n : ℝ)) - A p.2 p.1 := by rfl

theorem inner_rankOneDir {n : ℕ} (p : Fin n × Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (rankOneDir p) x =
      if p.1 = p.2 then x p.1
      else if p.1 < p.2 then (Real.sqrt 2)⁻¹ * (x p.1 + x p.2)
      else (Real.sqrt 2)⁻¹ * (x p.2 - x p.1) := by
  have he : ∀ i, inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) x = x i := fun i ↦ by
    rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
  unfold rankOneDir; dsimp only; split_ifs
  · exact he _
  · rw [inner_smul_left, RCLike.conj_to_real, inner_add_left, he, he]
  · rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, he, he]

theorem sum_rankOneCoeff_mul_inner_sq {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ p : Fin n × Fin n, rankOneCoeff p A * (inner ℝ (rankOneDir p) x) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let f i j := rankOneCoeff (i, j) A * (inner ℝ (rankOneDir (i, j)) x) ^ 2
  have hp : ∀ i j, f i j + f j i = 2 * (A i j * x i * x j) +
      (1 / (2 * (n : ℝ)) * x i ^ 2 + 1 / (2 * (n : ℝ)) * x j ^ 2) -
      if i = j then x i ^ 2 else 0 := fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [f, rankOneCoeff, inner_rankOneDir, h.ne, h.ne', h, not_lt.mpr h.le, ↓reduceIte,
        mul_pow, inv_pow, Real.sq_sqrt zero_le_two, one_div]; ring
    · simp only [f, rankOneCoeff, inner_rankOneDir, ↓reduceIte]; field_simp [hnR]; ring
    · simp only [f, rankOneCoeff, inner_rankOneDir, h.ne, h.ne', h, not_lt.mpr h.le, ↓reduceIte,
        mul_pow, inv_pow, Real.sq_sqrt zero_le_two, one_div, hA j i]; ring
  have h2 : 2 * ∑ i, ∑ j, f i j = ∑ i, ∑ j, (f i j + f j i) := by
    simp only [Finset.sum_add_distrib, two_mul]; conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at h2
  have hc : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp [hnR]
  simp only [← mul_assoc, hc] at h2
  rw [Fintype.sum_prod_type]; linarith

theorem rankOneCoeff_bounds {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, |A i j - (if i = j then 1 else 0)| ≤ 1 / (4 * (n : ℝ)))
    (p : Fin n × Fin n) :
    1 / (4 * (n : ℝ)) ≤ rankOneCoeff p A ∧ rankOneCoeff p A ≤ 2 := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have ht : 1 / (4 * (n : ℝ)) ≤ 1 / 4 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have h2 : 1 / (2 * (n : ℝ)) = 2 * (1 / (4 * (n : ℝ))) := by field_simp; ring
  have hd : ((n : ℝ) - 1) / (2 * (n : ℝ)) = 1 / 2 - 2 * (1 / (4 * (n : ℝ))) := by
    field_simp; ring
  unfold rankOneCoeff; split_ifs with h h'
  · have := abs_le.mp (hA p.1 p.1); simp only [↓reduceIte] at this; constructor <;> linarith
  · have := abs_le.mp (hA p.1 p.2)
    simp only [h, ↓reduceIte, sub_zero] at this; constructor <;> linarith
  · have := abs_le.mp (hA p.2 p.1)
    simp only [Ne.symm h, ↓reduceIte, sub_zero] at this; constructor <;> linarith

end RankOneDecomposition

section SmoothGramSchmidt

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U : Set E}

private def gsS {k : ℕ} (q : Fin k → E → F) (v : E → F) (y : E) : F :=
  v y - ∑ j, inner ℝ (v y) (q j y) • q j y

private lemma gsE {k : ℕ} {q : Fin k → E → F} {v : E → F}
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (ho : ∀ y ∈ U, Orthonormal ℝ (q · y))
    (hv : ContDiffOn ℝ ∞ v U) (hne : ∀ y ∈ U, gsS q v y ≠ 0) :
    let u := gsS q v; let qL y := ‖u y‖⁻¹ • u y
    let q' : Fin (k + 1) → E → F := Fin.snoc q qL
    ContDiffOn ℝ ∞ (‖u ·‖) U ∧ (∀ i, ContDiffOn ℝ ∞ (q' i) U) ∧
    (∀ y ∈ U, Orthonormal ℝ (q' · y)) ∧
    (∀ y ∈ U, inner ℝ (v y) (qL y) = ‖u y‖) ∧
    (∀ y ∈ U, ∀ j, inner ℝ (q j y) (qL y) = 0) ∧
    (∀ y ∈ U, ∀ z : F, (∀ i, inner ℝ (q' i y) z = 0) → inner ℝ (v y) z = 0) ∧
    (∀ y ∈ U, ∀ a : Fin (k + 1) → ℝ, ∃ (r : ℝ) (b : Fin k → ℝ),
      ∑ i, a i • q' i y = r • v y + ∑ j, b j • q j y) := by
  intro u qL q'
  have hne' : ∀ y ∈ U, ‖u y‖ ≠ 0 := fun y hy ↦ norm_ne_zero_iff.mpr (hne y hy)
  have hus : ContDiffOn ℝ ∞ u U :=
    hv.sub <| ContDiffOn.sum fun j _ ↦ (hv.inner ℝ (hq j)).smul (hq j)
  have hns : ContDiffOn ℝ ∞ (‖u ·‖) U := hus.norm ℝ hne
  have h1 : ∀ y ∈ U, ‖qL y‖ = 1 := fun y hy ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (hne' y hy)]
  have horth : ∀ y ∈ U, ∀ j, inner ℝ (q j y) (qL y) = 0 := fun y hy j ↦ by
    have h0 : inner ℝ (u y) (q j y) = 0 := by
      simp only [u, gsS, inner_sub_left, sum_inner, inner_smul_left, RCLike.conj_to_real]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun r _ hr ↦ by
          rw [(ho y hy).2 hr, mul_zero],
        real_inner_self_eq_norm_sq, (ho y hy).1, one_pow, mul_one, sub_self]
    rw [real_inner_comm, inner_smul_left, RCLike.conj_to_real, h0, mul_zero]
  have hlin : ∀ {y} (_ : y ∈ U) {z}, (∀ j, inner ℝ (q j y) z = 0) →
      inner ℝ (v y) z = ‖u y‖ * inner ℝ (qL y) z := fun {y} hy {z} hz ↦ by
    rw [show v y = ‖u y‖ • qL y + ∑ j, inner ℝ (v y) (q j y) • q j y by
      rw [show ‖u y‖ • qL y = u y by
        simp only [qL, smul_smul, mul_inv_cancel₀ (hne' y hy), one_smul]]
      exact (sub_add_cancel _ _).symm,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, sum_inner,
      Finset.sum_eq_zero fun j _ ↦ by
        rw [inner_smul_left, RCLike.conj_to_real, hz j, mul_zero], add_zero]
  refine ⟨hns, Fin.lastCases (by dsimp [q']; rw [Fin.snoc_last]; exact (hns.inv hne').smul hus)
    (fun j ↦ by simpa [q'] using hq j), fun y hy ↦ ?_,
    fun y hy ↦ by
      rw [hlin hy (horth y hy), real_inner_self_eq_norm_sq, h1 y hy, one_pow, mul_one],
    horth,
    fun y hy z hz ↦ by
      rw [hlin hy (fun j ↦ by simpa [q'] using hz j.castSucc),
        (by simpa [q'] using hz (Fin.last k) : inner ℝ (qL y) z = 0), mul_zero],
    fun y _ a ↦ ⟨a (Fin.last k) * ‖u y‖⁻¹,
      fun j ↦ a j.castSucc - a (Fin.last k) * ‖u y‖⁻¹ * inner ℝ (v y) (q j y), by
      simp only [Fin.sum_univ_castSucc, q', Fin.snoc_castSucc, Fin.snoc_last, qL, u, gsS,
        sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub]; abel⟩⟩
  refine ⟨Fin.lastCases (by simpa [q'] using h1 y hy)
    (fun j ↦ by simpa [q'] using (ho y hy).1 j), fun {i j} ↦ Fin.lastCases
      (Fin.lastCases (fun h ↦ absurd rfl h) fun r _ ↦ by
        dsimp only; rw [real_inner_comm]; simpa [q'] using horth y hy r)
      (fun r ↦ Fin.lastCases (fun _ ↦ by simpa [q'] using horth y hy r) fun s hrs ↦ by
        simpa [q'] using (ho y hy).2 fun h ↦ hrs (congrArg Fin.castSucc h)) i j⟩

private lemma gs {k : ℕ} (X : Fin k → E → F) (hX : ∀ i, ContDiffOn ℝ ∞ (X i) U)
    (hli : ∀ y ∈ U, ∀ c : Fin k → ℝ, ∑ i, c i • X i y = 0 → ∀ i, c i = 0) :
    ∃ q : Fin k → E → F, (∀ i, ContDiffOn ℝ ∞ (q i) U) ∧
      (∀ y ∈ U, Orthonormal ℝ (q · y)) ∧
      (∀ y ∈ U, ∀ a : Fin k → ℝ, ∃ c : Fin k → ℝ,
        ∑ i, a i • q i y = ∑ i, c i • X i y) ∧
      (∀ y ∈ U, ∀ z : F, (∀ i, inner ℝ (q i y) z = 0) →
        ∀ i, inner ℝ (X i y) z = 0) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0,
      fun _ _ ↦ ⟨fun i ↦ i.elim0, fun {i} ↦ i.elim0⟩,
      fun _ _ _ ↦ ⟨Fin.elim0, by simp⟩, fun _ _ _ _ i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨q', hq's, hq'o, hq'c, hq'z⟩ := ih (fun i ↦ X i.castSucc) (fun i ↦ hX i.castSucc)
      fun y hy c hc i ↦ by
        simpa using hli y hy (Fin.snoc c 0) (by simpa [Fin.sum_univ_castSucc] using hc) i.castSucc
    obtain ⟨_, hqs, hqo, _, _, hqz, hqc⟩ := gsE hq's hq'o (hX (Fin.last k)) fun y hy h0 ↦ by
      obtain ⟨c, hc⟩ := hq'c y hy (inner ℝ (X (Fin.last k) y) <| q' · y)
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (by
        simpa using hli y hy (Fin.snoc (-c) 1) (by
          simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, one_smul,
            Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, ← hc, neg_add_eq_sub]; exact h0)
          (Fin.last k))
    refine ⟨_, hqs, hqo, fun y hy a ↦ ?_, fun y hy z hz ↦
      Fin.lastCases (hqz y hy z hz) fun j ↦
        hq'z y hy z (fun r ↦ by simpa using hz r.castSucc) j⟩
    obtain ⟨r, b, hb⟩ := hqc y hy a; obtain ⟨c, hc⟩ := hq'c y hy b
    exact ⟨Fin.snoc c r, by
      simp only [hb, hc, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, add_comm]⟩

end

theorem dist_range_ge_of_norm_sub_le {n N : ℕ}
    {A₀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {c_min r₀ δ : ℝ} (hc : 0 < c_min) (hr₀ : r₀ ≤ 1) (hδ : 0 ≤ δ)
    (hA_lb : ∀ v, c_min * ‖v‖ ≤ ‖A v‖)
    {w : EuclideanSpace ℝ (Fin N)} (hw : ‖w‖ = 1)
    (hwA₀ : ∀ v, r₀ ≤ ‖w - A₀ v‖)
    (hdiff : ‖A - A₀‖ ≤ c_min * δ / 2) :
    ∀ v, r₀ - δ ≤ ‖w - A v‖ := fun v ↦ by
  by_cases hv : 2 / c_min ≤ ‖v‖
  · have := norm_sub_norm_le (A v) w; rw [norm_sub_rev] at this
    have := mul_le_mul_of_nonneg_left hv hc.le; rw [mul_div_cancel₀ _ hc.ne'] at this
    linarith [hA_lb v]
  · push Not at hv
    have := norm_add_le (w - A v) ((A - A₀) v)
    rw [show w - A v + (A - A₀) v = w - A₀ v by simp] at this
    have h2 : ‖(A - A₀) v‖ ≤ δ := (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul hdiff hv.le (norm_nonneg v) (by positivity)).trans_eq (by field_simp)
    linarith [hwA₀ v]

theorem exists_unit_orth_range {n N : ℕ} (hN : n + 1 ≤ N)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    ∃ w : EuclideanSpace ℝ (Fin N), ‖w‖ = 1 ∧ ∀ v, inner ℝ (A v) w = 0 := by
  obtain ⟨z, hzS, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := (LinearMap.range A.toLinearMap)ᗮ) fun h ↦ by
      have h1 := LinearMap.finrank_range_le A.toLinearMap
      have h2 := (LinearMap.range A.toLinearMap).finrank_add_finrank_orthogonal
      rw [h, finrank_bot, add_zero, finrank_euclideanSpace_fin] at h2
      rw [finrank_euclideanSpace_fin] at h1; omega
  exact ⟨‖z‖⁻¹ • z, by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)], fun v ↦ by
    rw [inner_smul_right,
      show inner ℝ (A v) z = 0 from Submodule.inner_right_of_mem_orthogonal
        (LinearMap.mem_range_self A.toLinearMap v) hzS, mul_zero]⟩

theorem exists_smoothNormalFrame {n N : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffOn ℝ ∞ u U) {c_min : ℝ} (hc : 0 < c_min)
    (hu_lb : ∀ y ∈ U, ∀ v, c_min * ‖v‖ ≤ ‖fderiv ℝ u y v‖)
    {w₀ : EuclideanSpace ℝ (Fin N)}
    (hw₀ : ∀ y ∈ U, ∀ v, (1 / 2 : ℝ) ≤ ‖w₀ - fderiv ℝ u y v‖) :
    ∃ (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
      (τ ζ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)),
      ContDiffOn ℝ ∞ ρ U ∧ ContDiffOn ℝ ∞ τ U ∧ ContDiffOn ℝ ∞ ζ U ∧
      (∀ y ∈ U, c_min ≤ ρ y) ∧
      (∀ y ∈ U, ‖τ y‖ = 1) ∧
      (∀ y ∈ U, ‖ζ y‖ = 1) ∧
      (∀ y ∈ U, inner ℝ (τ y) (ζ y) = 0) ∧
      (∀ y ∈ U, ∀ v, inner ℝ (fderiv ℝ u y v) (ζ y) = 0) ∧
      (∀ y ∈ U, ∀ v, inner ℝ (fderiv ℝ u y v) (τ y) = v ⟨0, hn⟩ * ρ y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let e := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by simp)
  let X₀ (j : Fin m) y := fderiv ℝ u y (e j.succ)
  obtain ⟨q₀, hq₀s, hq₀o, hq₀c, hq₀z⟩ :=
    gs X₀ (fun j ↦ hfd.clm_apply contDiffOn_const) fun y hy c hc' j ↦ by
      let w := ∑ i, c i • e i.succ
      have h0 : w = 0 := norm_eq_zero.mp (by
        have := hu_lb y hy w
        rw [show fderiv ℝ u y w = 0 by simpa [w, X₀, map_sum, map_smul] using hc', norm_zero]
          at this
        nlinarith [norm_nonneg w])
      simpa [w, e, EuclideanSpace.basisFun_apply, Pi.single_apply, Fin.succ_inj] using
        congrArg (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x j.succ) h0
  let uT := gsS q₀ (fderiv ℝ u · (e 0))
  let ρ y := ‖uT y‖; let τ y := (ρ y)⁻¹ • uT y
  have hρ_lb : ∀ y ∈ U, c_min ≤ ρ y := fun y hy ↦ by
    obtain ⟨c, hc'⟩ := hq₀c y hy (inner ℝ (fderiv ℝ u y (e 0)) <| q₀ · y)
    let w := e 0 - ∑ j, c j • e j.succ
    have hw1 : 1 ≤ ‖w‖ := (show (1 : ℝ) = ‖w 0‖ by
      simp [w, e, EuclideanSpace.basisFun_apply, eq_comm]).trans_le (PiLp.norm_apply_le w 0)
    have huTeq : uT y = fderiv ℝ u y w := by
      simp only [uT, gsS, hc', X₀, w, map_sub, map_sum, map_smul]
    have := hu_lb y hy w; rw [← huTeq] at this; nlinarith
  obtain ⟨hρs, hqs, hqo, hτd, hτo, hqz, hqc⟩ := gsE hq₀s hq₀o (v := (fderiv ℝ u · (e 0)))
    (hfd.clm_apply contDiffOn_const) fun y hy h0 ↦ by
      have := hρ_lb y hy; simp only [ρ, uT, h0, norm_zero] at this; linarith
  let q : Fin (m + 1) → _ → _ := Fin.snoc q₀ τ
  obtain ⟨_, hζs, hζo', _, hζo, _, _⟩ := gsE hqs hqo contDiffOn_const fun y hy h0 ↦ by
    obtain ⟨r, b, hb⟩ := hqc y hy (inner ℝ w₀ <| q · y)
    obtain ⟨c, hc'⟩ := hq₀c y hy b
    let v := r • e 0 + ∑ j, c j • e j.succ
    have heq : w₀ - fderiv ℝ u y v = gsS q (fun _ ↦ w₀) y := by
      simp only [gsS, v, map_add, map_sum, map_smul]
      change w₀ - (r • fderiv ℝ u y (e 0) + ∑ j, c j • X₀ j y) = _
      rw [← hc', ← hb]
    have := hw₀ y hy v; rw [heq, h0, norm_zero] at this; linarith
  have hlin : ∀ {y v z}, (∀ j, inner ℝ (X₀ j y) z = 0) →
      inner ℝ (fderiv ℝ u y v) z = v 0 * inner ℝ (fderiv ℝ u y (e 0)) z := by
    intro y v z hz
    have hv : v = v 0 • e 0 + ∑ j : Fin m, v j.succ • e j.succ := by
      simpa [e, Fin.sum_univ_succ, EuclideanSpace.basisFun_repr] using (e.sum_repr v).symm
    conv_lhs => rw [hv, map_add, map_smul, map_sum, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, sum_inner]
    rw [Finset.sum_eq_zero fun j _ ↦ by
      rw [map_smul, inner_smul_left, RCLike.conj_to_real, hz j, mul_zero], add_zero]
  exact ⟨ρ, τ, _, hρs, by simpa [q] using hqs (Fin.last m), by simpa using hζs (Fin.last _),
    hρ_lb, fun y hy ↦ by simpa [q] using (hqo y hy).1 (Fin.last m),
    fun y hy ↦ by simpa using (hζo' y hy).1 (Fin.last _),
    fun y hy ↦ by simpa [q] using hζo y hy (Fin.last m),
    fun y hy v ↦ by
      rw [hlin (hq₀z y hy _ fun j ↦ by simpa [q] using hζo y hy j.castSucc),
        hqz y hy _ (hζo y hy), mul_zero],
    fun y hy v ↦ by rw [hlin (hq₀z y hy _ (hτo y hy)), hτd y hy]; rfl⟩

end SmoothGramSchmidt

section CubicalPartition

private def bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 5 / 8, by norm_num, by norm_num⟩

private lemma bump0 {t : ℝ} (ht : 5 / 8 ≤ |t|) : bump t = 0 :=
  notMem_support.mp fun h ↦ by
    rw [bump.support_eq] at h; exact not_lt.mpr ht (by simpa [bump, dist_zero_right] using h)

private def gn (t : ℝ) : ℝ := ∑ᶠ m : ℤ, bump (t - m) ^ 2

private lemma geIcc {t : ℝ} {k m : ℤ} (ht : |t - k| < 1)
    (hm : m ∉ Finset.Icc (k - 2) (k + 2)) : 5 / 8 ≤ |t - m| := by
  by_contra hlt; push Not at hlt; apply hm
  have := abs_lt.mp ht; have := abs_lt.mp hlt
  exact Finset.mem_Icc.mpr ⟨Int.cast_le (R := ℝ).mp (by push_cast; linarith),
    Int.cast_le (R := ℝ).mp (by push_cast; linarith)⟩

private lemma gn_sum {k : ℤ} {t : ℝ} (ht : |t - k| < 1) :
    gn t = ∑ m ∈ Finset.Icc (k - 2) (k + 2), bump (t - m) ^ 2 :=
  finsum_eq_sum_of_support_subset _ fun m hm ↦
    by_contra fun h ↦ hm (by simp [bump0 (geIcc ht (mt Finset.mem_coe.mpr h))])

private lemma gn1 (t : ℝ) : 1 ≤ gn t := by
  let k := round t
  rw [gn_sum (k := k) (by linarith [abs_sub_round t])]
  have h1 : bump (t - k) = 1 :=
    bump.one_of_mem_closedBall (by simpa [bump, dist_zero_right] using abs_sub_round t)
  simpa [h1] using Finset.single_le_sum (s := Finset.Icc (k - 2) (k + 2)) (a := k)
    (f := fun m : ℤ ↦ bump (t - m) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Smooth 1D grid square bump. -/
def gridSq1D (t : ℝ) : ℝ := bump t / Real.sqrt (gn t)

theorem contDiff_gridSq1D : ContDiff ℝ ∞ gridSq1D :=
  contDiff_iff_contDiffAt.mpr fun t ↦ by
    let k := round t
    have hN : ContDiffAt ℝ ∞ gn t :=
      (ContDiff.sum fun m _ ↦ (bump.contDiff.comp (by fun_prop)).pow 2).contDiffAt
      |>.congr_of_eventuallyEq (eventually_of_mem
        ((isOpen_lt (f := fun s : ℝ ↦ |s - k|) (by fun_prop) continuous_const).mem_nhds
          (show |t - k| < 1 by linarith [abs_sub_round t]))
        fun _ hs ↦ gn_sum hs)
    exact bump.contDiff.contDiffAt.div
      ((Real.contDiffAt_sqrt (by linarith [gn1 t])).comp t hN)
      (Real.sqrt_pos.mpr (by linarith [gn1 t])).ne'

theorem gridSq1D_bounds (t : ℝ) : 0 ≤ gridSq1D t ∧ gridSq1D t ≤ 1 := by
  have h : 1 ≤ Real.sqrt (gn t) := by simpa using Real.sqrt_le_sqrt (gn1 t)
  exact ⟨div_nonneg bump.nonneg (Real.sqrt_nonneg _),
    (div_le_one (by linarith)).mpr (bump.le_one.trans h)⟩

theorem gridSq1D_eq_zero_of_abs_ge {t : ℝ} (ht : 5 / 8 ≤ |t|) : gridSq1D t = 0 := by
  simp [gridSq1D, bump0 ht]

theorem sum_gridSq1D_sq_eq_one (t : ℝ) {k : ℤ} (ht : |t - k| < 1) :
    ∑ m ∈ Finset.Icc (k - 2) (k + 2), gridSq1D (t - m) ^ 2 = 1 := by
  have hs : ∀ m : ℤ, gridSq1D (t - m) ^ 2 = bump (t - m) ^ 2 / gn t := fun m ↦ by
    rw [gridSq1D, div_pow, Real.sq_sqrt (by linarith [gn1 (t - m)])]
    congr 1; unfold gn; rw [← finsum_comp_equiv (Equiv.subRight m)]
    exact finsum_congr fun r ↦ by
      change bump (t - m - ((r - m : ℤ) : ℝ)) ^ 2 = _; push_cast; ring_nf
  simp_rw [hs, ← Finset.sum_div, ← gn_sum ht]
  exact div_self (by linarith [gn1 t])

/-- Smooth nD grid bump. -/
def gridPhi {n : ℕ} (δ : ℝ) (α : Fin n → ℤ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ j : Fin n, gridSq1D (y j / δ - α j)

/-- Parity color of grid cell. -/
def gridColor {n : ℕ} (α : Fin n → ℤ) : Fin n → Bool := fun j ↦ decide (Even (α j))

/-- Open grid cube. -/
def gridCubeOpen {n : ℕ} (δ : ℝ) (α : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ j : Fin n, |y j - δ * α j| < (3 / 4 : ℝ) * δ}

/-- Closed grid cube. -/
def gridCubeClosed {n : ℕ} (δ : ℝ) (α : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ j : Fin n, |y j - δ * α j| ≤ (5 / 8 : ℝ) * δ}

private lemma adiv {a b δ : ℝ} (hδ : 0 < δ) : |a / δ - b| = |a - δ * b| / δ := by
  rw [show a / δ - b = (a - δ * b) / δ by field_simp [hδ.ne'], abs_div, abs_of_pos hδ]

private lemma abs_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |x j| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j

private lemma nle {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 ≤ r) (hx : ∀ j, |x j| ≤ r) : ‖x‖ ≤ Real.sqrt n * r := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt n * r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (Finset.sum_le_sum (g := fun _ ↦ r ^ 2) fun j _ ↦ by
      rw [Real.norm_eq_abs]; gcongr; exact hx j).trans_eq (by simp)
  nlinarith [norm_nonneg x, mul_nonneg (Real.sqrt_nonneg n) hr]

private lemma cCube {n : ℕ} {δ r : ℝ} (hr : 0 ≤ r) (α : Fin n → ℤ) :
    IsCompact {y : EuclideanSpace ℝ (Fin n) | ∀ j, |y j - δ * α j| ≤ r} := by
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ δ * α j
  refine (isCompact_closedBall c (Real.sqrt n * r)).of_isClosed_subset
    (by rw [ofPred_forall]
        exact isClosed_iInter fun j ↦ isClosed_le (by fun_prop) continuous_const)
    fun y hy ↦ mem_closedBall.mpr <| by
      rw [dist_eq_norm]; exact nle hr fun j ↦ by simpa [c] using hy j

theorem contDiff_gridPhi {n : ℕ} (δ : ℝ) (α : Fin n → ℤ) :
    ContDiff ℝ ∞ (gridPhi δ α) := by
  have : ∀ j : Fin n, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin n) ↦
      gridSq1D (y j / δ - α j) := fun j ↦ contDiff_gridSq1D.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.div_const δ).sub contDiff_const)
  unfold gridPhi; fun_prop

theorem gridPhi_bounds {n : ℕ} (δ : ℝ) (α : Fin n → ℤ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gridPhi δ α y ∧ gridPhi δ α y ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ ↦ (gridSq1D_bounds _).1,
    Finset.prod_le_one₀ (fun _ _ ↦ (gridSq1D_bounds _).1) fun _ _ ↦ (gridSq1D_bounds _).2⟩

theorem isOpen_gridCubeOpen {n : ℕ} (δ : ℝ) (α : Fin n → ℤ) :
    IsOpen (gridCubeOpen δ α) := by
  rw [gridCubeOpen, ofPred_forall]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (by fun_prop) continuous_const

theorem isCompact_gridCubeClosed {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (α : Fin n → ℤ) :
    IsCompact (gridCubeClosed δ α) := cCube (by positivity) α

theorem tsupport_gridPhi_subset {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (α : Fin n → ℤ) :
    tsupport (gridPhi δ α) ⊆ gridCubeClosed δ α :=
  closure_minimal (fun y hy j ↦ by_contra fun hgt ↦
    hy (Finset.prod_eq_zero (Finset.mem_univ j) (gridSq1D_eq_zero_of_abs_ge (by
      rw [adiv hδ]; exact (le_div_iff₀ hδ).mpr (not_le.mp hgt).le))))
    (isCompact_gridCubeClosed hδ α).isClosed

@[simp]
theorem gridPhi_eq_zero_of_notMem_closed {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (α : Fin n → ℤ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ gridCubeClosed δ α) :
    gridPhi δ α y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_gridPhi_subset hδ α h)

theorem gridCubeClosed_subset_open {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (α : Fin n → ℤ) :
    gridCubeClosed δ α ⊆ gridCubeOpen δ α := fun _ hy j ↦ by linarith [hy j]

theorem dist_ge_of_same_gridColor {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {α β : Fin n → ℤ} (hcol : gridColor α = gridColor β) (hne : α ≠ β)
    {y z : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ gridCubeOpen δ α) (hz : z ∈ gridCubeOpen δ β) :
    δ / 2 < ‖y - z‖ := by
  obtain ⟨j, hj⟩ := ne_iff.mp hne
  obtain ⟨r, hr⟩ := even_iff_two_dvd.mp (Int.even_sub.mpr (by
    simpa [gridColor] using congrFun hcol j))
  have h2 : (2 : ℝ) ≤ (α j : ℝ) - β j ∨ (2 : ℝ) ≤ β j - α j := by
    rcases (by omega : 2 ≤ α j - β j ∨ 2 ≤ β j - α j) with h | h <;> [left; right] <;>
      exact_mod_cast h
  have := abs_lt.mp (hy j); have := abs_lt.mp (hz j)
  exact (show δ / 2 < |(y - z) j| by
    simp only [PiLp.sub_apply]
    rcases h2 with h | h <;> rw [lt_abs] <;> [left; right] <;> nlinarith).trans_le
    (abs_le_norm (y - z) j)

theorem exists_finset_gridPhi_sum_sq_eq_one {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    ∃ A : Finset (Fin n → ℤ),
      (∀ α ∈ A, (gridCubeOpen δ α ∩ K).Nonempty) ∧
      (∀ α, (gridCubeClosed δ α ∩ K).Nonempty → α ∈ A) ∧
      (∀ y ∈ K, ∑ α ∈ A, gridPhi δ α y ^ 2 = 1) := by
  classical
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let M : ℤ := ⌈R / δ⌉ + 3
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-M) M
  have hbox : ∀ {y} (_ : y ∈ K) (j) {m : ℤ}, |y j / δ - m| < 3 → m ∈ Finset.Icc (-M) M :=
    fun {y} hy j m hm ↦ by
      have hM : R / δ + 3 ≤ M := by have := Int.le_ceil (R / δ); push_cast [M]; linarith
      have := abs_le.mp (show |y j / δ| ≤ R / δ by
        rw [abs_div, abs_of_pos hδ]
        exact div_le_div_of_nonneg_right
          ((abs_le_norm y j).trans (by simpa [dist_zero_right] using hR hy)) hδ.le)
      have := abs_lt.mp hm
      exact Finset.mem_Icc.mpr ⟨Int.cast_le (R := ℝ).mp (by push_cast; linarith),
        Int.cast_le (R := ℝ).mp (by linarith)⟩
  let A := box.filter fun α ↦ (gridCubeOpen δ α ∩ K).Nonempty
  refine ⟨A, fun _ h ↦ (Finset.mem_filter.mp h).2,
    fun α ⟨y, hyc, hyK⟩ ↦ ?_, fun y hyK ↦ ?_⟩
  · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ hbox hyK j ?_,
      ⟨y, gridCubeClosed_subset_open hδ α hyc, hyK⟩⟩
    rw [adiv hδ, div_lt_iff₀ hδ]; linarith [hyc j]
  · rw [← show ∑ α ∈ box, gridPhi δ α y ^ 2 = 1 by
      simp_rw [gridPhi, ← Finset.prod_pow]
      rw [Finset.sum_prod_piFinset (Finset.Icc (-M) M) (fun j m ↦ gridSq1D (y j / δ - m) ^ 2)]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      let k := round (y j / δ)
      have hk : |y j / δ - k| < 1 := by linarith [abs_sub_round (y j / δ)]
      rw [← sum_gridSq1D_sq_eq_one (y j / δ) hk]
      exact (Finset.sum_subset (fun m hm ↦ hbox hyK j (by
        have ⟨h1, h2⟩ := Finset.mem_Icc.mp hm; have := abs_lt.mp hk
        exact abs_lt.mpr ⟨by linarith [show (m : ℝ) ≤ k + 2 by exact_mod_cast h2],
          by linarith [show (k : ℝ) - 2 ≤ m by exact_mod_cast h1]⟩)) fun m _ hm ↦ by
        rw [gridSq1D_eq_zero_of_abs_ge (geIcc hk hm), zero_pow two_ne_zero]).symm]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun α hα hnot ↦ by
      rw [gridPhi_eq_zero_of_notMem_closed hδ α fun h ↦
        hnot (Finset.mem_filter.mpr ⟨hα, ⟨y, gridCubeClosed_subset_open hδ α h, hyK⟩⟩),
        zero_pow two_ne_zero]

/-- Middle grid cube. -/
def gridCubeMid {n : ℕ} (δ : ℝ) (α : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ j : Fin n, |y j - δ * α j| ≤ (11 / 16 : ℝ) * δ}

@[simp]
theorem gridCubeClosed_subset_mid {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (α : Fin n → ℤ) :
    gridCubeClosed δ α ⊆ gridCubeMid δ α := fun _ hy j ↦ by linarith [hy j]

theorem gridCubeMid_subset_open {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (α : Fin n → ℤ) :
    gridCubeMid δ α ⊆ gridCubeOpen δ α := fun _ hy j ↦ by linarith [hy j]

theorem mem_gridCubeMid_of_mem_closed_of_norm_sub_le {n : ℕ} {δ : ℝ} {α : Fin n → ℤ}
    {y z : EuclideanSpace ℝ (Fin n)} (hy : y ∈ gridCubeClosed δ α)
    (hdist : ‖z - y‖ ≤ δ / 16) :
    z ∈ gridCubeMid δ α := fun j ↦ by
  have := abs_le.mp ((abs_le_norm (z - y) j).trans hdist)
  have := abs_le.mp (hy j); simp only [PiLp.sub_apply] at *
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem convex_gridCubeMid {n : ℕ} (δ : ℝ) (α : Fin n → ℤ) :
    Convex ℝ (gridCubeMid δ α) := fun x hx y hy a b ha hb hab j ↦ by
  have hx' := abs_le.mp (hx j); have hy' := abs_le.mp (hy j)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [abs_le, ← one_mul (δ * α j), ← one_mul ((11 / 16 : ℝ) * δ), ← hab]
  exact ⟨by nlinarith, by nlinarith⟩

theorem isCompact_gridCubeMid {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (α : Fin n → ℤ) :
    IsCompact (gridCubeMid δ α) := cCube (by positivity) α

theorem norm_sub_le_of_mem_gridCubeOpen {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {α : Fin n → ℤ}
    {y z : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ gridCubeOpen δ α) (hz : z ∈ gridCubeOpen δ α) :
    ‖y - z‖ ≤ Real.sqrt n * ((3 / 2 : ℝ) * δ) :=
  nle (by positivity) fun j ↦ by
    have := abs_lt.mp (hy j); have := abs_lt.mp (hz j)
    simp only [PiLp.sub_apply]; exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem disjoint_gridCubeOpen_of_same_gridColor {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {α β : Fin n → ℤ} (hcol : gridColor α = gridColor β) (hne : α ≠ β) :
    Disjoint (gridCubeOpen δ α) (gridCubeOpen δ β) :=
  disjoint_left.mpr fun _ hyα hyβ ↦ by
    have := dist_ge_of_same_gridColor hδ hcol hne hyα hyβ
    rw [sub_self, norm_zero] at this; linarith

end CubicalPartition

end NashKuiper
end TauCeti

end

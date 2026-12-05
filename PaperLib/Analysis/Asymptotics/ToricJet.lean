module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Toric Rays, Orthonormal Frames, and Toric Jets

Domain-agnostic theory of toric-ray polar coordinates on $\mathbb{R}_{>0}^\iota$, directional and
iterated frame maximizers of finite vector families, ordered orthonormal frames, unit jets, toric
jets, and adapted toric jets following Gopalkrishnan–Miller–Shiu (2014) and Agazzi–Dembo–Eckmann
(2018).

## Main declarations

* Toric-ray operators and polar coordinates on $\mathbb{R}_{>0}^\iota$:
  `PaperLib.Analysis.toricLog`, `PaperLib.Analysis.toricPow`, `PaperLib.Analysis.toricScale`,
  `PaperLib.Analysis.toricDir`, `PaperLib.Analysis.toricRay`,
  `PaperLib.Analysis.one_lt_toricScale`, `PaperLib.Analysis.toricDir_dotProduct_self`,
  `PaperLib.Analysis.toricPow_toricScale_toricDir`, `PaperLib.Analysis.toricScale_toricPow`,
  `PaperLib.Analysis.toricDir_toricPow`, `PaperLib.Analysis.prod_toricPow_pow`,
  `PaperLib.Analysis.tendsto_toricScale_atTop`.
* Directional maximizers, orthonormal frames, recursive stage maximizers, and leading levels:
  `PaperLib.Analysis.wMaxIndex`, `PaperLib.Analysis.wMaxSet`,
  `PaperLib.Analysis.wMaxIndex_nonempty`, `PaperLib.Analysis.wMaxIndex_smul_pos`,
  `PaperLib.Analysis.OrthonormalFrame`, `PaperLib.Analysis.OrthonormalFrame.linearIndependent`,
  `PaperLib.Analysis.OrthonormalFrame.length_le_card`, `PaperLib.Analysis.OrthonormalFrame.take`,
  `PaperLib.Analysis.iterMaxIndex`, `PaperLib.Analysis.iterMaxIndex_antitone`,
  `PaperLib.Analysis.iterMaxIndex_nonempty`, `PaperLib.Analysis.vectorLevel`.
* Unit jets, toric jets, and adapted toric jets:
  `PaperLib.Analysis.frameCoord`, `PaperLib.Analysis.IsUnitJet`,
  `PaperLib.Analysis.IsUnitJet.tendsto_frameCoord_div`,
  `PaperLib.Analysis.IsUnitJet.tendsto_frameCoord_zero`,
  `PaperLib.Analysis.IsUnitJet.tendsto_vec_zero`, `PaperLib.Analysis.IsToricJet`,
  `PaperLib.Analysis.IsAdaptedToricJet`.
* Core extraction, dominance, and realization theorems:
  `PaperLib.Analysis.tendsto_dotProduct_div_frameCoord`,
  `PaperLib.Analysis.eventually_dotProduct_pos_iff_of_vectorLevel`,
  `PaperLib.Analysis.eventually_dotProduct_neg_iff_of_vectorLevel`,
  `PaperLib.Analysis.eventually_wMaxIndex_eq_iterMaxIndex`,
  `PaperLib.Analysis.eventually_dotProduct_sub_ge_frameCoord`,
  `PaperLib.Analysis.eventually_dotProduct_sub_nonneg_of_mem_iterMaxIndex_last`,
  `PaperLib.Analysis.eventually_dotProduct_sub_ge_pos_mul_frameCoord`,
  `PaperLib.Analysis.exists_isUnitJet_of_frame`, `PaperLib.Analysis.exists_subseq_isUnitJet`,
  `PaperLib.Analysis.exists_subseq_isAdaptedToricJet`.
* Non-vacuity and sharpness witnesses on `Fin 2 → ℝ`:
  `PaperLib.Analysis.stdFrameFin2`, `PaperLib.Analysis.exists_isAdaptedToricJet_stdFrameFin2`,
  `PaperLib.Analysis.not_isUnitJet_const_stdFrameFin2`,
  `PaperLib.Analysis.not_isToricJet_const_scale_stdFrameFin2`,
  `PaperLib.Analysis.exists_isUnitJet_dotProduct_sub_neg_at_zero_fin2`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace PaperLib.Analysis

/-! ### Section 1: Toric-Ray Operators and Polar Coordinates on $\mathbb{R}_{>0}^\iota$ -/

section ToricOperators

variable {ι : Type*}

/-- Coordinatewise logarithm $\log(z) = (\log z_i)_{i \in \iota}$ on $\mathbb{R}^\iota$. -/
noncomputable def toricLog (z : ι → ℝ) : ι → ℝ := fun i ↦ Real.log (z i)

lemma toricLog_def (z : ι → ℝ) : toricLog z = fun i ↦ Real.log (z i) := by rfl

@[simp, grind =]
lemma toricLog_apply (z : ι → ℝ) (i : ι) : toricLog z i = Real.log (z i) := by rfl

/-- Coordinatewise real power $\theta^w = (\theta^{w_i})_{i \in \iota}$ for $\theta \in \mathbb{R}$
and $w \in \mathbb{R}^\iota$. -/
noncomputable def toricPow (θ : ℝ) (w : ι → ℝ) : ι → ℝ := fun i ↦ θ ^ (w i)

lemma toricPow_def (θ : ℝ) (w : ι → ℝ) : toricPow θ w = fun i ↦ θ ^ (w i) := by rfl

@[simp, grind =]
lemma toricPow_apply (θ : ℝ) (w : ι → ℝ) (i : ι) : toricPow θ w i = θ ^ (w i) := by rfl

lemma toricPow_pos {θ : ℝ} (hθ : 0 < θ) (w : ι → ℝ) (i : ι) : 0 < toricPow θ w i :=
  Real.rpow_pos_of_pos hθ (w i)

@[simp]
lemma toricPow_one (w : ι → ℝ) : toricPow 1 w = 1 := by ext i; simp

lemma toricLog_toricPow {θ : ℝ} (hθ : 0 < θ) (w : ι → ℝ) :
    toricLog (toricPow θ w) = Real.log θ • w := by
  ext i
  simp only [toricLog_apply, toricPow_apply, Pi.smul_apply, smul_eq_mul, Real.log_rpow hθ, mul_comm]

/-- The $w$-toric ray $T^w = \{\theta^w : \theta \ge 1\} \subseteq \mathbb{R}^\iota$. -/
def toricRay (w : ι → ℝ) : Set (ι → ℝ) := {z | ∃ θ ≥ (1 : ℝ), z = toricPow θ w}

lemma toricRay_def (w : ι → ℝ) :
    toricRay w = {z | ∃ θ ≥ (1 : ℝ), z = toricPow θ w} := by rfl

@[grind =]
lemma mem_toricRay_iff {w z : ι → ℝ} :
    z ∈ toricRay w ↔ ∃ θ ≥ (1 : ℝ), z = toricPow θ w := Iff.rfl

end ToricOperators

section ToricPolar

variable {ι : Type*} [Fintype ι]

/-- Toric-ray radial scale parameter $\theta(z) = \exp(\|\log(z)\|_2)$ on $\mathbb{R}^\iota$. -/
noncomputable def toricScale (z : ι → ℝ) : ℝ :=
  Real.exp (Real.sqrt (∑ i, (Real.log (z i)) ^ 2))

lemma toricScale_def (z : ι → ℝ) :
    toricScale z = Real.exp (Real.sqrt (∑ i, (Real.log (z i)) ^ 2)) := by rfl

lemma toricScale_pos (z : ι → ℝ) : 0 < toricScale z := Real.exp_pos _

lemma one_le_toricScale (z : ι → ℝ) : 1 ≤ toricScale z :=
  Real.one_le_exp (Real.sqrt_nonneg _)

lemma log_toricScale (z : ι → ℝ) :
    Real.log (toricScale z) = Real.sqrt (∑ i, (Real.log (z i)) ^ 2) := Real.log_exp _

/-- Toric-ray unit direction parameter $w(z) = (\log \theta(z))^{-1} \log(z)$. -/
noncomputable def toricDir (z : ι → ℝ) : ι → ℝ :=
  (Real.log (toricScale z))⁻¹ • toricLog z

lemma toricDir_def (z : ι → ℝ) :
    toricDir z = (Real.log (toricScale z))⁻¹ • toricLog z := by rfl

@[simp, grind =]
lemma toricDir_apply (z : ι → ℝ) (i : ι) :
    toricDir z i = (Real.log (toricScale z))⁻¹ * Real.log (z i) := by rfl

private lemma sum_sq_log_pos {z : ι → ℝ} (hz : ∀ i, 0 < z i) (hne : z ≠ 1) :
    0 < ∑ i, (Real.log (z i)) ^ 2 := by
  have hne' : ∃ i, z i ≠ 1 := by by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨i, hi⟩ := hne'
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (Real.log_ne_zero_of_pos_of_ne_one (hz i) hi))
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (Real.log (z j))) (Finset.mem_univ i))

/-- For any strictly positive $z \ne 1$, the toric radial scale satisfies $\theta(z) > 1$. -/
theorem one_lt_toricScale {z : ι → ℝ} (hz : ∀ i, 0 < z i) (hne : z ≠ 1) :
    1 < toricScale z := by
  rw [toricScale_def, Real.one_lt_exp_iff]
  exact Real.sqrt_pos.mpr (sum_sq_log_pos hz hne)

/-- For any strictly positive $z \ne 1$, the toric direction $w(z)$ has unit Euclidean norm. -/
theorem toricDir_dotProduct_self {z : ι → ℝ} (hz : ∀ i, 0 < z i) (hne : z ≠ 1) :
    dotProduct (toricDir z) (toricDir z) = 1 := by
  have hS : 0 < ∑ i, (Real.log (z i)) ^ 2 := sum_sq_log_pos hz hne
  have hdot : dotProduct (toricLog z) (toricLog z) = ∑ i, (Real.log (z i)) ^ 2 := by
    simp [dotProduct, toricLog_apply, sq]
  rw [toricDir_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, log_toricScale,
    hdot, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hS.le, inv_mul_cancel₀ hS.ne']

/-- Toric polar reconstruction: $z = \theta(z)^{w(z)}$ for every strictly positive $z \ne 1$. -/
theorem toricPow_toricScale_toricDir {z : ι → ℝ} (hz : ∀ i, 0 < z i) (hne : z ≠ 1) :
    toricPow (toricScale z) (toricDir z) = z := by
  have hlog_pos : 0 < Real.log (toricScale z) := Real.log_pos (one_lt_toricScale hz hne)
  ext i
  rw [toricPow_apply, toricDir_apply, Real.rpow_def_of_pos (toricScale_pos z),
    ← mul_assoc, mul_inv_cancel₀ hlog_pos.ne', one_mul, Real.exp_log (hz i)]

/-- Toric scale recovers $\theta$ on a unit toric ray $\theta^w$ with $\theta > 1$. -/
theorem toricScale_toricPow {θ : ℝ} {w : ι → ℝ} (hθ : 1 < θ) (hw : dotProduct w w = 1) :
    toricScale (toricPow θ w) = θ := by
  have hθpos : 0 < θ := zero_lt_one.trans hθ
  have hlog_pos : 0 < Real.log θ := Real.log_pos hθ
  rw [toricScale_def]
  have hsum : ∑ i, (Real.log (toricPow θ w i)) ^ 2 = (Real.log θ) ^ 2 := by
    calc ∑ i, (Real.log (toricPow θ w i)) ^ 2
        = ∑ i, (Real.log θ) ^ 2 * (w i * w i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [toricPow_apply, Real.log_rpow hθpos]; ring
      _ = (Real.log θ) ^ 2 * dotProduct w w := by rw [← Finset.mul_sum]; rfl
      _ = (Real.log θ) ^ 2 := by rw [hw, mul_one]
  rw [hsum, Real.sqrt_sq hlog_pos.le, Real.exp_log hθpos]

/-- Toric direction recovers $w$ on a unit toric ray $\theta^w$ with $\theta > 1$. -/
theorem toricDir_toricPow {θ : ℝ} {w : ι → ℝ} (hθ : 1 < θ) (hw : dotProduct w w = 1) :
    toricDir (toricPow θ w) = w := by
  rw [toricDir_def, toricScale_toricPow hθ hw, toricLog_toricPow (zero_lt_one.trans hθ),
    smul_smul, inv_mul_cancel₀ (Real.log_pos hθ).ne', one_smul]

/-- Monomial evaluation along a toric ray: $\prod_i (\theta^{w_i})^{c_i} = \theta^{\sum_i w_i c_i}$
for $\theta > 0$ and $c : \iota \to \mathbb{N}$. -/
theorem prod_toricPow_pow {θ : ℝ} (hθ : 0 < θ) (w : ι → ℝ) (c : ι → ℕ) :
    ∏ i, (toricPow θ w i) ^ (c i) = θ ^ (∑ i, w i * (c i : ℝ)) := by
  calc ∏ i, (toricPow θ w i) ^ (c i)
      = ∏ i, θ ^ (w i * (c i : ℝ)) :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [toricPow_apply, ← Real.rpow_natCast, ← Real.rpow_mul hθ.le]
    _ = θ ^ (∑ i, w i * (c i : ℝ)) := by rw [Real.rpow_sum_of_pos hθ]

/-- If a sequence $z_j \in \mathbb{R}_{>0}^\iota$ diverges in $\ell^1$-norm, then its toric scale
$\theta(z_j)$ diverges to $+\infty$. -/
theorem tendsto_toricScale_atTop {z : ℕ → ι → ℝ} (hz : ∀ j i, 0 < z j i)
    (hdiv : Tendsto (fun j ↦ ∑ i, |z j i|) atTop atTop) :
    Tendsto (fun j ↦ toricScale (z j)) atTop atTop := by
  rw [tendsto_atTop_atTop] at hdiv ⊢
  intro b
  set M : ℝ := max b 1
  have hM1 : 1 ≤ M := le_max_right b 1
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  obtain ⟨N, hN⟩ := hdiv ((Fintype.card ι : ℝ) * M + 1)
  refine ⟨N, fun j hj ↦ ?_⟩
  have hsum := hN j hj
  have hex : ∃ i : ι, M < z j i := by
    by_contra h
    push Not at h
    have hle : ∑ i, |z j i| ≤ (Fintype.card ι : ℝ) * M := by
      calc ∑ i, |z j i| = ∑ i, z j i := Finset.sum_congr rfl fun i _ ↦ abs_of_pos (hz j i)
        _ ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ ↦ h i
        _ = (Fintype.card ι : ℝ) * M := by simp
    linarith
  obtain ⟨i, hi⟩ := hex
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlog_le : Real.log M ≤ Real.log (z j i) := Real.log_le_log hMpos hi.le
  have hsq_le : (Real.log M) ^ 2 ≤ ∑ k, (Real.log (z j k)) ^ 2 :=
    ((sq_le_sq₀ hlogM (hlogM.trans hlog_le)).mpr hlog_le).trans
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (Real.log (z j k))) (Finset.mem_univ i))
  calc b ≤ M := le_max_left b 1
    _ = Real.exp (Real.log M) := (Real.exp_log hMpos).symm
    _ = Real.exp (Real.sqrt ((Real.log M) ^ 2)) := by rw [Real.sqrt_sq hlogM]
    _ ≤ toricScale (z j) := Real.exp_le_exp.mpr (Real.sqrt_le_sqrt hsq_le)

end ToricPolar

/-! ### Section 2: Directional Maximizers, Orthonormal Frames, and Leading Levels -/

section MaximalAndFrame

variable {α ι : Type*} [Fintype ι]

/-- The $w$-maximal subset of a finite index set `s` with respect to `v : α → ι → ℝ`,
consisting of all `a ∈ s` maximizing `dotProduct w (v a)`. -/
noncomputable def wMaxIndex (s : Finset α) (v : α → ι → ℝ) (w : ι → ℝ) : Finset α := by
  classical
  exact s.filter fun a ↦ ∀ b ∈ s, dotProduct w (v b) ≤ dotProduct w (v a)

@[simp, grind =]
lemma mem_wMaxIndex {s : Finset α} {v : α → ι → ℝ} {w : ι → ℝ} {a : α} :
    a ∈ wMaxIndex s v w ↔ a ∈ s ∧ ∀ b ∈ s, dotProduct w (v b) ≤ dotProduct w (v a) := by
  classical
  simp [wMaxIndex]

lemma wMaxIndex_subset (s : Finset α) (v : α → ι → ℝ) (w : ι → ℝ) :
    wMaxIndex s v w ⊆ s := fun _ ha ↦ (mem_wMaxIndex.mp ha).1

@[simp]
lemma wMaxIndex_empty (v : α → ι → ℝ) (w : ι → ℝ) : wMaxIndex (∅ : Finset α) v w = ∅ := by
  ext a; simp

/-- Every nonempty finite set admits a nonempty $w$-maximal subset. -/
theorem wMaxIndex_nonempty {s : Finset α} (hs : s.Nonempty) (v : α → ι → ℝ) (w : ι → ℝ) :
    (wMaxIndex s v w).Nonempty := by
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image (fun x ↦ dotProduct w (v x)) hs
  exact ⟨a, mem_wMaxIndex.mpr ⟨ha, hmax⟩⟩

/-- Scaling a direction vector by a positive scalar leaves the $w$-maximal subset unchanged. -/
theorem wMaxIndex_smul_pos (s : Finset α) (v : α → ι → ℝ) (w : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    wMaxIndex s v (c • w) = wMaxIndex s v w := by
  ext a
  simp only [mem_wMaxIndex, smul_dotProduct, smul_eq_mul, mul_le_mul_iff_right₀ hc]

lemma wMaxIndex_dotProduct_eq {s : Finset α} {v : α → ι → ℝ} {w : ι → ℝ} {a b : α}
    (ha : a ∈ wMaxIndex s v w) (hb : b ∈ wMaxIndex s v w) :
    dotProduct w (v a) = dotProduct w (v b) := by
  rw [mem_wMaxIndex] at ha hb
  exact le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)

lemma wMaxIndex_dotProduct_lt {s : Finset α} {v : α → ι → ℝ} {w : ι → ℝ} {a b : α}
    (ha : a ∈ wMaxIndex s v w) (hbs : b ∈ s) (hb : b ∉ wMaxIndex s v w) :
    dotProduct w (v b) < dotProduct w (v a) := by
  rw [mem_wMaxIndex] at ha hb
  push Not at hb
  obtain ⟨c, hcs, hcb⟩ := hb hbs
  exact lt_of_lt_of_le hcb (ha.2 c hcs)

/-- The $w$-maximal subset of a finite set of vectors `Q : Finset (ι → ℝ)`. -/
noncomputable def wMaxSet (Q : Finset (ι → ℝ)) (w : ι → ℝ) : Finset (ι → ℝ) :=
  wMaxIndex Q id w

lemma wMaxSet_def (Q : Finset (ι → ℝ)) (w : ι → ℝ) : wMaxSet Q w = wMaxIndex Q id w := by rfl

@[simp, grind =]
lemma mem_wMaxSet {Q : Finset (ι → ℝ)} {w x : ι → ℝ} :
    x ∈ wMaxSet Q w ↔ x ∈ Q ∧ ∀ y ∈ Q, dotProduct w y ≤ dotProduct w x :=
  mem_wMaxIndex

end MaximalAndFrame

/-- An ordered orthonormal frame of length `r` in `ℝ^ι`: a tuple `vec : Fin r → (ι → ℝ)` of
pairwise orthogonal unit vectors with respect to `dotProduct`. -/
@[ext]
structure OrthonormalFrame (ι : Type*) [Fintype ι] (r : ℕ) where
  /-- The ordered tuple of frame vectors. -/
  vec : Fin r → (ι → ℝ)
  /-- Each frame vector has unit Euclidean norm squared. -/
  norm_sq : ∀ k, dotProduct (vec k) (vec k) = 1
  /-- Distinct frame vectors are mutually orthogonal. -/
  orthogonal : ∀ j k, j ≠ k → dotProduct (vec j) (vec k) = 0

section FrameMaximal

variable {α ι : Type*} [Fintype ι]

namespace OrthonormalFrame

variable {r : ℕ} (F : OrthonormalFrame ι r)

lemma dotProduct_eq_ite (j k : Fin r) :
    dotProduct (F.vec j) (F.vec k) = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst h; simp [F.norm_sq]
  · simp [h, F.orthogonal j k h]

lemma vec_ne_zero (k : Fin r) : F.vec k ≠ 0 := fun h ↦ by
  have h1 := F.norm_sq k; simp [h] at h1

lemma dotProduct_sum (c : Fin r → ℝ) (k : Fin r) :
    dotProduct (∑ j, c j • F.vec j) (F.vec k) = c k := by
  classical
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, F.dotProduct_eq_ite]
  simp

lemma dotProduct_sum_right (c : Fin r → ℝ) (k : Fin r) :
    dotProduct (F.vec k) (∑ j, c j • F.vec j) = c k := by
  rw [dotProduct_comm, F.dotProduct_sum]

lemma dotProduct_sum_self (c : Fin r → ℝ) :
    dotProduct (∑ j, c j • F.vec j) (∑ j, c j • F.vec j) = ∑ j, (c j) ^ 2 := by
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [F.dotProduct_sum_right, sq]

/-- Every ordered orthonormal frame in `ℝ^ι` is linearly independent over `ℝ`. -/
theorem linearIndependent : LinearIndependent ℝ F.vec := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h0 : dotProduct (∑ j, c j • F.vec j) (F.vec k) = 0 := by simp [hc]
  rwa [F.dotProduct_sum] at h0

/-- The length of an ordered orthonormal frame in `ℝ^ι` is at most `Fintype.card ι`. -/
theorem length_le_card (F : OrthonormalFrame ι r) : r ≤ Fintype.card ι := by
  have hle := F.linearIndependent.fintype_card_le_finrank
  simpa [Module.finrank_pi] using hle

/-- Restrict an orthonormal frame to its prefix of length `r' ≤ r`. -/
def take {r' : ℕ} (hle : r' ≤ r) : OrthonormalFrame ι r' where
  vec k := F.vec (Fin.castLE hle k)
  norm_sq _ := F.norm_sq _
  orthogonal _ _ hjk := F.orthogonal _ _ fun h ↦ hjk (Fin.castLE_injective hle h)

@[simp, grind =]
lemma take_vec {r' : ℕ} (hle : r' ≤ r) (k : Fin r') :
    (F.take hle).vec k = F.vec (Fin.castLE hle k) := by rfl

/-- Adjoin a unit vector orthogonal to all vectors of `F` at the end of the frame. -/
def snoc (u : ι → ℝ) (hu : dotProduct u u = 1) (horth : ∀ k, dotProduct u (F.vec k) = 0) :
    OrthonormalFrame ι (r + 1) where
  vec := Fin.snoc (α := fun _ ↦ ι → ℝ) F.vec u
  norm_sq k := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simpa using hu
    · simpa using F.norm_sq j
  orthogonal j k hjk := by
    cases j using Fin.lastCases with
    | last =>
      cases k using Fin.lastCases with
      | last => exact (hjk rfl).elim
      | cast k' => simpa using horth k'
    | cast j' =>
      cases k using Fin.lastCases with
      | last => simpa [dotProduct_comm] using horth j'
      | cast k' =>
        simpa using F.orthogonal j' k' fun h ↦ hjk (by rw [h])

@[simp]
lemma snoc_vec_castSucc (u : ι → ℝ) (hu : dotProduct u u = 1)
    (horth : ∀ k, dotProduct u (F.vec k) = 0) (k : Fin r) :
    (F.snoc u hu horth).vec k.castSucc = F.vec k := by
  simp [snoc]

@[simp]
lemma snoc_vec_last (u : ι → ℝ) (hu : dotProduct u u = 1)
    (horth : ∀ k, dotProduct u (F.vec k) = 0) :
    (F.snoc u hu horth).vec (Fin.last r) = u := by
  simp [snoc]

end OrthonormalFrame

/-- Recursive $k$-stage maximizer of `s` along an orthonormal frame `F`:
stage `0` is `s`, and stage `k + 1` takes the `F.vec k`-maximal subset of stage `k`. -/
noncomputable def iterMaxIndex {r : ℕ}
    (s : Finset α) (v : α → ι → ℝ) (F : OrthonormalFrame ι r) (k : Fin (r + 1)) : Finset α :=
  Fin.induction s (fun j acc ↦ wMaxIndex acc v (F.vec j)) k

@[simp, grind =]
lemma iterMaxIndex_zero {r : ℕ} (s : Finset α) (v : α → ι → ℝ) (F : OrthonormalFrame ι r) :
    iterMaxIndex s v F 0 = s :=
  Fin.induction_zero _ _

@[simp, grind =]
lemma iterMaxIndex_succ {r : ℕ} (s : Finset α) (v : α → ι → ℝ) (F : OrthonormalFrame ι r)
    (k : Fin r) :
    iterMaxIndex s v F k.succ = wMaxIndex (iterMaxIndex s v F k.castSucc) v (F.vec k) :=
  Fin.induction_succ _ _ k

/-- The iterated frame maximizers form a decreasing chain of subsets. -/
theorem iterMaxIndex_antitone {r : ℕ} (s : Finset α) (v : α → ι → ℝ) (F : OrthonormalFrame ι r) :
    Antitone (iterMaxIndex s v F) := by
  intro a b hab
  induction b using Fin.induction with
  | zero =>
    have ha : a = 0 := Fin.le_zero_iff.mp hab
    subst ha
    exact Finset.Subset.refl _
  | succ j ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact Finset.Subset.refl _
    · have hle : a ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt
      rw [iterMaxIndex_succ]
      exact (wMaxIndex_subset _ _ _).trans (ih hle)

lemma iterMaxIndex_subset {r : ℕ} (s : Finset α) (v : α → ι → ℝ) (F : OrthonormalFrame ι r)
    (k : Fin (r + 1)) : iterMaxIndex s v F k ⊆ s := by
  simpa [iterMaxIndex_zero] using iterMaxIndex_antitone s v F (Fin.zero_le k)

/-- Every stage of the iterated frame maximizer of a nonempty finite set is nonempty. -/
theorem iterMaxIndex_nonempty {r : ℕ} {s : Finset α} (hs : s.Nonempty) (v : α → ι → ℝ)
    (F : OrthonormalFrame ι r) (k : Fin (r + 1)) : (iterMaxIndex s v F k).Nonempty := by
  refine Fin.induction ?_ (fun j ih ↦ ?_) k
  · simpa using hs
  · rw [iterMaxIndex_succ]
    exact wMaxIndex_nonempty ih v (F.vec j)

lemma iterMaxIndex_dotProduct_eq {r : ℕ} {s : Finset α} {v : α → ι → ℝ}
    {F : OrthonormalFrame ι r} {l : Fin (r + 1)} {k : Fin r} (hkl : k.1 < l.1)
    {a b : α} (ha : a ∈ iterMaxIndex s v F l) (hb : b ∈ iterMaxIndex s v F l) :
    dotProduct (F.vec k) (v a) = dotProduct (F.vec k) (v b) := by
  have hle : k.succ ≤ l := hkl
  have ha' := iterMaxIndex_antitone s v F hle ha
  have hb' := iterMaxIndex_antitone s v F hle hb
  rw [iterMaxIndex_succ] at ha' hb'
  exact wMaxIndex_dotProduct_eq ha' hb'

lemma iterMaxIndex_take {r r' : ℕ} (s : Finset α) (v : α → ι → ℝ) (F : OrthonormalFrame ι r)
    (hle : r' ≤ r) (k : Fin (r' + 1)) :
    iterMaxIndex s v (F.take hle) k = iterMaxIndex s v F (Fin.castLE (Nat.succ_le_succ hle) k) := by
  refine Fin.induction ?_ (fun j ih ↦ ?_) k
  · simp [iterMaxIndex_zero]
  · rw [iterMaxIndex_succ, ih]
    have hsucc : Fin.castLE (Nat.succ_le_succ hle) j.succ = (Fin.castLE hle j).succ := rfl
    have hcast : Fin.castLE (Nat.succ_le_succ hle) j.castSucc = (Fin.castLE hle j).castSucc := rfl
    rw [hsucc, hcast, iterMaxIndex_succ, OrthonormalFrame.take_vec]

/-- The leading frame level of a vector `c : ι → ℝ` relative to `F`: the smallest `k : Fin r`
with `dotProduct (F.vec k) c ≠ 0`, or `⊤` if `c` is orthogonal to every `F.vec k`. -/
noncomputable def vectorLevel {r : ℕ} (F : OrthonormalFrame ι r) (c : ι → ℝ) : WithTop (Fin r) := by
  classical
  exact if h : ∃ k : Fin r, dotProduct (F.vec k) c ≠ 0 then
    ((Finset.univ.filter fun k : Fin r ↦ dotProduct (F.vec k) c ≠ 0).min'
      (by obtain ⟨k, hk⟩ := h; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩) : Fin r)
  else ⊤

lemma vectorLevel_eq_top_iff {r : ℕ} {F : OrthonormalFrame ι r} {c : ι → ℝ} :
    vectorLevel F c = ⊤ ↔ ∀ k : Fin r, dotProduct (F.vec k) c = 0 := by
  classical
  unfold vectorLevel
  split_ifs with h
  · refine ⟨fun htop ↦ absurd htop WithTop.coe_ne_top, fun hall ↦ ?_⟩
    obtain ⟨k, hk⟩ := h
    exact (hk (hall k)).elim
  · push Not at h
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

lemma vectorLevel_eq_coe_iff {r : ℕ} {F : OrthonormalFrame ι r} {c : ι → ℝ} {k : Fin r} :
    vectorLevel F c = (k : WithTop (Fin r)) ↔
      (∀ j : Fin r, j < k → dotProduct (F.vec j) c = 0) ∧ dotProduct (F.vec k) c ≠ 0 := by
  classical
  unfold vectorLevel
  split_ifs with h
  · set S := Finset.univ.filter fun j : Fin r ↦ dotProduct (F.vec j) c ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    rw [WithTop.coe_eq_coe]
    constructor
    · intro hk
      have hmem : k ∈ S := hk ▸ S.min'_mem hS
      refine ⟨fun j hjk ↦ ?_, (Finset.mem_filter.mp hmem).2⟩
      by_contra hj
      have hle : k ≤ j := hk ▸ S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      exact (not_lt_of_ge hle) hjk
    · rintro ⟨hlt, hne⟩
      refine le_antisymm (S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) ?_
      by_contra hlt'
      push Not at hlt'
      exact (Finset.mem_filter.mp (S.min'_mem hS)).2 (hlt _ hlt')
  · push Not at h
    exact ⟨fun htop ↦ absurd htop WithTop.top_ne_coe, fun ⟨_, hne⟩ ↦ (hne (h k)).elim⟩

lemma dotProduct_eq_zero_of_lt_vectorLevel {r : ℕ} {F : OrthonormalFrame ι r} {c : ι → ℝ}
    {k : Fin r} (hk : (k : WithTop (Fin r)) < vectorLevel F c) :
    dotProduct (F.vec k) c = 0 := by
  cases h : vectorLevel F c with
  | top => exact vectorLevel_eq_top_iff.mp h k
  | coe m => rw [h, WithTop.coe_lt_coe] at hk; exact (vectorLevel_eq_coe_iff.mp h).1 k hk

lemma dotProduct_ne_zero_of_vectorLevel_eq {r : ℕ} {F : OrthonormalFrame ι r} {c : ι → ℝ}
    {k : Fin r} (hk : vectorLevel F c = (k : WithTop (Fin r))) :
    dotProduct (F.vec k) c ≠ 0 :=
  (vectorLevel_eq_coe_iff.mp hk).2

private lemma exists_vectorLevel_sub_of_not_mem_iterMaxIndex {r : ℕ} {s : Finset α}
    {v : α → ι → ℝ} {F : OrthonormalFrame ι r} {l : Fin (r + 1)} {a' a : α}
    (ha' : a' ∈ iterMaxIndex s v F l) (has : a ∈ s) (ha : a ∉ iterMaxIndex s v F l) :
    ∃ m : Fin r, m.1 < l.1 ∧
      vectorLevel F (v a' - v a) = (m : WithTop (Fin r)) ∧
      0 < dotProduct (F.vec m) (v a' - v a) := by
  classical
  set B : Finset (Fin r) :=
    Finset.univ.filter fun j : Fin r ↦ j.1 < l.1 ∧ a ∉ iterMaxIndex s v F j.succ
  have hB : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hmem : ∀ n : ℕ, (hn : n ≤ l.1) →
        a ∈ iterMaxIndex s v F ⟨n, Nat.lt_of_le_of_lt hn l.2⟩ := by
      intro n
      induction n with
      | zero => intro _; simpa using has
      | succ n _ =>
        intro hn
        by_contra hnot
        have hmemB : (⟨n, by omega⟩ : Fin r) ∈ B :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, hnot⟩
        rw [h] at hmemB
        exact Finset.notMem_empty _ hmemB
    exact ha (hmem l.1 le_rfl)
  set m : Fin r := B.min' hB
  have hml : m.1 < l.1 := (Finset.mem_filter.mp (B.min'_mem hB)).2.1
  have hm_not : a ∉ iterMaxIndex s v F m.succ := (Finset.mem_filter.mp (B.min'_mem hB)).2.2
  have hlt_mem : ∀ j : Fin r, j < m → a ∈ iterMaxIndex s v F j.succ := fun j hjm ↦ by
    by_contra hj_not
    exact (not_lt_of_ge (B.min'_le j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_trans hjm hml, hj_not⟩))) hjm
  have hm_prev : a ∈ iterMaxIndex s v F m.castSucc := by
    cases hm : m.1 with
    | zero =>
      rw [show m.castSucc = 0 from Fin.ext hm, iterMaxIndex_zero]
      exact has
    | succ p =>
      have hp : p < r := by omega
      have hEq : (⟨p, hp⟩ : Fin r).succ = m.castSucc := Fin.ext (by simp [hm])
      rw [← hEq]
      exact hlt_mem ⟨p, hp⟩ (by change p < m.1; omega)
  have ha'_m : a' ∈ iterMaxIndex s v F m.succ :=
    iterMaxIndex_antitone s v F (show m.succ ≤ l from hml) ha'
  have hpos : 0 < dotProduct (F.vec m) (v a' - v a) := by
    rw [dotProduct_sub, sub_pos]
    rw [iterMaxIndex_succ] at ha'_m hm_not
    exact wMaxIndex_dotProduct_lt ha'_m hm_prev hm_not
  have hzero : ∀ j : Fin r, j < m → dotProduct (F.vec j) (v a' - v a) = 0 := fun j hjm ↦ by
    rw [dotProduct_sub, sub_eq_zero]
    have hjl : j.succ ≤ l := Fin.le_iff_val_le_val.mpr (by change j.1 + 1 ≤ l.1; omega)
    exact iterMaxIndex_dotProduct_eq (Nat.lt_succ_self j.1)
      (iterMaxIndex_antitone s v F hjl ha') (hlt_mem j hjm)
  exact ⟨m, hml, vectorLevel_eq_coe_iff.mpr ⟨hzero, hpos.ne'⟩, hpos⟩

end FrameMaximal

/-! ### Section 3: Unit Jets, Toric Jets, and Adapted Toric Jets -/

section Jets

variable {ι : Type*} [Fintype ι]

/-- The $k$-th frame coordinate $\beta^{(k)}(w) = \langle w, F.\mathrm{vec}_k \rangle$. -/
def frameCoord {r : ℕ} (F : OrthonormalFrame ι r) (w : ι → ℝ) (k : Fin r) : ℝ :=
  dotProduct w (F.vec k)

lemma frameCoord_def {r : ℕ} (F : OrthonormalFrame ι r) (w : ι → ℝ) (k : Fin r) :
    frameCoord F w k = dotProduct w (F.vec k) := by rfl

@[simp, grind =]
lemma frameCoord_vec {r : ℕ} (F : OrthonormalFrame ι r) (j k : Fin r) :
    frameCoord F (F.vec j) k = if j = k then 1 else 0 :=
  F.dotProduct_eq_ite j k

@[simp]
lemma frameCoord_sum {r : ℕ} (F : OrthonormalFrame ι r) (c : Fin r → ℝ) (k : Fin r) :
    frameCoord F (∑ j, c j • F.vec j) k = c k :=
  F.dotProduct_sum c k

/-- A sequence `w : ℕ → (ι → ℝ)` of unit vectors is a *unit jet* framed by `F` if `0 < r`,
each `w j` lies in the open positive conic hull of `F`, and consecutive frame coordinates
satisfy `frameCoord F (w j) (k + 1) / frameCoord F (w j) k → 0`. -/
def IsUnitJet {r : ℕ} (F : OrthonormalFrame ι r) (w : ℕ → ι → ℝ) : Prop :=
  0 < r ∧ (∀ j, dotProduct (w j) (w j) = 1) ∧
  (∀ j, w j = ∑ k, frameCoord F (w j) k • F.vec k) ∧ (∀ j k, 0 < frameCoord F (w j) k) ∧
  ∀ (k : Fin r) (hk : k.1 + 1 < r),
    Tendsto (fun j ↦ frameCoord F (w j) ⟨k.1 + 1, hk⟩ / frameCoord F (w j) k) atTop (𝓝 0)

lemma isUnitJet_iff {r : ℕ} {F : OrthonormalFrame ι r} {w : ℕ → ι → ℝ} :
    IsUnitJet F w ↔
      0 < r ∧ (∀ j, dotProduct (w j) (w j) = 1) ∧
      (∀ j, w j = ∑ k, frameCoord F (w j) k • F.vec k) ∧ (∀ j k, 0 < frameCoord F (w j) k) ∧
      ∀ (k : Fin r) (hk : k.1 + 1 < r),
        Tendsto (fun j ↦ frameCoord F (w j) ⟨k.1 + 1, hk⟩ / frameCoord F (w j) k)
          atTop (𝓝 0) := Iff.rfl

namespace IsUnitJet

variable {r : ℕ} {F : OrthonormalFrame ι r} {w : ℕ → ι → ℝ}

lemma pos (hw : IsUnitJet F w) : 0 < r := hw.1

lemma dotProduct_self (hw : IsUnitJet F w) (j : ℕ) : dotProduct (w j) (w j) = 1 := hw.2.1 j

lemma eq_sum (hw : IsUnitJet F w) (j : ℕ) :
    w j = ∑ k, frameCoord F (w j) k • F.vec k := hw.2.2.1 j

lemma frameCoord_pos (hw : IsUnitJet F w) (j : ℕ) (k : Fin r) :
    0 < frameCoord F (w j) k := hw.2.2.2.1 j k

lemma tendsto_frameCoord_div_succ (hw : IsUnitJet F w) (k : Fin r) (hk : k.1 + 1 < r) :
    Tendsto (fun j ↦ frameCoord F (w j) ⟨k.1 + 1, hk⟩ / frameCoord F (w j) k) atTop (𝓝 0) :=
  hw.2.2.2.2 k hk

lemma comp_strictMono (hw : IsUnitJet F w) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsUnitJet F (w ∘ φ) :=
  ⟨hw.pos, fun j ↦ hw.dotProduct_self (φ j), fun j ↦ hw.eq_sum (φ j),
    fun j k ↦ hw.frameCoord_pos (φ j) k,
    fun k hk ↦ (hw.tendsto_frameCoord_div_succ k hk).comp hφ.tendsto_atTop⟩

lemma sum_sq_frameCoord (hw : IsUnitJet F w) (j : ℕ) :
    ∑ k : Fin r, (frameCoord F (w j) k) ^ 2 = 1 := by
  have h := hw.dotProduct_self j
  rwa [hw.eq_sum j, F.dotProduct_sum_self] at h

lemma dotProduct_eq_sum (hw : IsUnitJet F w) (j : ℕ) (c : ι → ℝ) :
    dotProduct (w j) c = ∑ k : Fin r, frameCoord F (w j) k * dotProduct (F.vec k) c := by
  conv_lhs => rw [hw.eq_sum j]
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]

/-- Along any unit jet, higher-index frame coordinates decay strictly faster than lower-index
ones: `frameCoord F (w j) l / frameCoord F (w j) k → 0` whenever `k < l`. -/
theorem tendsto_frameCoord_div (hw : IsUnitJet F w) {k l : Fin r} (hkl : k < l) :
    Tendsto (fun j ↦ frameCoord F (w j) l / frameCoord F (w j) k) atTop (𝓝 0) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hkl
  induction d generalizing l with
  | zero =>
    have hl : l = ⟨k.1 + 1, by omega⟩ := Fin.ext (by omega)
    rw [hl]
    exact hw.tendsto_frameCoord_div_succ k (by omega)
  | succ d ih =>
    set m : Fin r := ⟨k.1 + d + 1, by omega⟩
    have hm_val : m.1 = k.1 + d + 1 := rfl
    have h1 := ih (l := m) (by change k.1 < k.1 + d + 1; omega) rfl
    have hl : l = ⟨m.1 + 1, by omega⟩ := Fin.ext (by change l.1 = m.1 + 1; omega)
    have h2 : Tendsto (fun j ↦ frameCoord F (w j) l / frameCoord F (w j) m) atTop (𝓝 0) := by
      rw [hl]
      exact hw.tendsto_frameCoord_div_succ m (by omega)
    have hmul := h2.mul h1
    rw [mul_zero] at hmul
    exact hmul.congr fun j ↦ div_mul_div_cancel₀ (hw.frameCoord_pos j m).ne'

/-- The leading frame coordinate of a unit jet converges to `1`. -/
theorem tendsto_frameCoord_zero (hw : IsUnitJet F w) :
    Tendsto (fun j ↦ frameCoord F (w j) ⟨0, hw.pos⟩) atTop (𝓝 1) := by
  classical
  set k₀ : Fin r := ⟨0, hw.pos⟩
  have hinv_sq : Tendsto (fun j ↦ ((frameCoord F (w j) k₀) ^ 2)⁻¹) atTop (𝓝 1) := by
    have hsum : Tendsto (fun j ↦ ∑ k : Fin r,
        (frameCoord F (w j) k / frameCoord F (w j) k₀) ^ 2)
        atTop (𝓝 (∑ k : Fin r, if k = k₀ then (1 : ℝ) else 0)) := by
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      by_cases hk : k = k₀
      · subst hk
        simp only [↓reduceIte]
        exact tendsto_const_nhds.congr fun j ↦ by
          rw [div_self (hw.frameCoord_pos j k₀).ne', one_pow]
      · simp only [hk, ↓reduceIte]
        have hlt : k₀ < k := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
        simpa using (hw.tendsto_frameCoord_div hlt).pow 2
    rw [show (∑ k : Fin r, if k = k₀ then (1 : ℝ) else 0) = 1 by simp] at hsum
    refine hsum.congr fun j ↦ ?_
    simp only [div_pow, ← Finset.sum_div, hw.sum_sq_frameCoord j, one_div]
  have hsqrt : Tendsto (fun j ↦ (Real.sqrt (((frameCoord F (w j) k₀) ^ 2)⁻¹))⁻¹)
      atTop (𝓝 ((Real.sqrt 1)⁻¹)) :=
    ((Real.continuous_sqrt.tendsto 1).comp hinv_sq).inv₀ (by norm_num)
  rw [Real.sqrt_one, inv_one] at hsqrt
  exact hsqrt.congr fun j ↦ by rw [Real.sqrt_inv, Real.sqrt_sq (hw.frameCoord_pos j k₀).le, inv_inv]

/-- Every non-leading frame coordinate of a unit jet converges to `0`. -/
lemma tendsto_frameCoord_of_pos (hw : IsUnitJet F w) {k : Fin r} (hk : 0 < k.1) :
    Tendsto (fun j ↦ frameCoord F (w j) k) atTop (𝓝 0) := by
  have h := (hw.tendsto_frameCoord_div (k := ⟨0, hw.pos⟩) hk).mul hw.tendsto_frameCoord_zero
  rw [zero_mul] at h
  exact h.congr fun j ↦ div_mul_cancel₀ _ (hw.frameCoord_pos j ⟨0, hw.pos⟩).ne'

/-- A unit jet converges to the leading frame vector `F.vec ⟨0, hw.pos⟩`. -/
theorem tendsto_vec_zero (hw : IsUnitJet F w) :
    Tendsto w atTop (𝓝 (F.vec ⟨0, hw.pos⟩)) := by
  classical
  set k₀ : Fin r := ⟨0, hw.pos⟩
  have hsum : Tendsto (fun j ↦ ∑ k : Fin r, frameCoord F (w j) k • F.vec k)
      atTop (𝓝 (∑ k : Fin r, (if k = k₀ then (1 : ℝ) else 0) • F.vec k)) := by
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    by_cases hk : k = k₀
    · subst hk; simpa using hw.tendsto_frameCoord_zero.smul_const (F.vec k₀)
    · have hpos : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
      simpa [hk] using (hw.tendsto_frameCoord_of_pos hpos).smul_const (F.vec k)
  rw [show (∑ k : Fin r, (if k = k₀ then (1 : ℝ) else 0) • F.vec k) = F.vec k₀ by simp] at hsum
  exact hsum.congr fun j ↦ (hw.eq_sum j).symm

/-- If `c` is orthogonal to all frame vectors, then `dotProduct (w j) c = 0` for all `j`. -/
lemma dotProduct_eq_zero_of_vectorLevel_eq_top (hw : IsUnitJet F w) {c : ι → ℝ}
    (hc : vectorLevel F c = ⊤) (j : ℕ) : dotProduct (w j) c = 0 := by
  rw [hw.dotProduct_eq_sum j c]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [vectorLevel_eq_top_iff.mp hc k, mul_zero]

end IsUnitJet

/-- A *toric jet* framed by `F` consists of a unit jet `w` and a scale sequence `θ`
satisfying `1 < θ j` for all `j` and `θ j → ∞`. -/
def IsToricJet {r : ℕ} (F : OrthonormalFrame ι r) (θ : ℕ → ℝ) (w : ℕ → ι → ℝ) : Prop :=
  IsUnitJet F w ∧ (∀ j, 1 < θ j) ∧ Tendsto θ atTop atTop

lemma isToricJet_iff {r : ℕ} {F : OrthonormalFrame ι r} {θ : ℕ → ℝ} {w : ℕ → ι → ℝ} :
    IsToricJet F θ w ↔ IsUnitJet F w ∧ (∀ j, 1 < θ j) ∧ Tendsto θ atTop atTop := Iff.rfl

namespace IsToricJet

variable {r : ℕ} {F : OrthonormalFrame ι r} {θ : ℕ → ℝ} {w : ℕ → ι → ℝ}

lemma isUnitJet (h : IsToricJet F θ w) : IsUnitJet F w := h.1

lemma one_lt_scale (h : IsToricJet F θ w) (j : ℕ) : 1 < θ j := h.2.1 j

lemma tendsto_scale (h : IsToricJet F θ w) : Tendsto θ atTop atTop := h.2.2

lemma comp_strictMono (h : IsToricJet F θ w) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsToricJet F (θ ∘ φ) (w ∘ φ) :=
  ⟨h.isUnitJet.comp_strictMono hφ, fun j ↦ h.one_lt_scale (φ j),
    h.tendsto_scale.comp hφ.tendsto_atTop⟩

end IsToricJet

/-- A toric jet `(θ, w)` framed by `F` is *adapted* to a finite set `V` of vectors if every
`v ∈ V` has constant sign of `dotProduct (w j) v` across all `j`, and every scale power
`ENNReal.ofReal ((θ j) ^ frameCoord F (w j) k)` converges in `ℝ≥0∞`. -/
def IsAdaptedToricJet {r : ℕ} (F : OrthonormalFrame ι r) (V : Finset (ι → ℝ))
    (θ : ℕ → ℝ) (w : ℕ → ι → ℝ) : Prop :=
  IsToricJet F θ w ∧
  (∀ v ∈ V, (∀ j, 0 < dotProduct (w j) v) ∨ (∀ j, dotProduct (w j) v = 0) ∨
    (∀ j, dotProduct (w j) v < 0)) ∧
  ∀ k : Fin r, ∃ L : ℝ≥0∞,
    Tendsto (fun j ↦ ENNReal.ofReal ((θ j) ^ frameCoord F (w j) k)) atTop (𝓝 L)

lemma isAdaptedToricJet_iff {r : ℕ} {F : OrthonormalFrame ι r} {V : Finset (ι → ℝ)}
    {θ : ℕ → ℝ} {w : ℕ → ι → ℝ} :
    IsAdaptedToricJet F V θ w ↔
      IsToricJet F θ w ∧
      (∀ v ∈ V, (∀ j, 0 < dotProduct (w j) v) ∨ (∀ j, dotProduct (w j) v = 0) ∨
        (∀ j, dotProduct (w j) v < 0)) ∧
      ∀ k : Fin r, ∃ L : ℝ≥0∞,
        Tendsto (fun j ↦ ENNReal.ofReal ((θ j) ^ frameCoord F (w j) k)) atTop (𝓝 L) := Iff.rfl

namespace IsAdaptedToricJet

variable {r : ℕ} {F : OrthonormalFrame ι r} {V : Finset (ι → ℝ)} {θ : ℕ → ℝ} {w : ℕ → ι → ℝ}

lemma isToricJet (h : IsAdaptedToricJet F V θ w) : IsToricJet F θ w := h.1

lemma sign_const (h : IsAdaptedToricJet F V θ w) {v : ι → ℝ} (hv : v ∈ V) :
    (∀ j, 0 < dotProduct (w j) v) ∨ (∀ j, dotProduct (w j) v = 0) ∨
      (∀ j, dotProduct (w j) v < 0) := h.2.1 v hv

lemma exists_limit (h : IsAdaptedToricJet F V θ w) (k : Fin r) :
    ∃ L : ℝ≥0∞, Tendsto (fun j ↦ ENNReal.ofReal ((θ j) ^ frameCoord F (w j) k)) atTop (𝓝 L) :=
  h.2.2 k

lemma comp_strictMono (h : IsAdaptedToricJet F V θ w) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsAdaptedToricJet F V (θ ∘ φ) (w ∘ φ) := by
  refine ⟨h.isToricJet.comp_strictMono hφ, fun v hv ↦ ?_, fun k ↦ ?_⟩
  · rcases h.sign_const hv with hpos | hzero | hneg
    · exact Or.inl fun j ↦ hpos (φ j)
    · exact Or.inr (Or.inl fun j ↦ hzero (φ j))
    · exact Or.inr (Or.inr fun j ↦ hneg (φ j))
  · obtain ⟨L, hL⟩ := h.exists_limit k
    exact ⟨L, hL.comp hφ.tendsto_atTop⟩

end IsAdaptedToricJet

end Jets

/-! ### Section 4: Leading-Level Asymptotics, Maximizer Dominance, and Extraction -/

section AsymptoticsAndDominance

variable {α ι : Type*} [Fintype ι]

private lemma tendsto_dotProduct_div_of_zero_lt {r : ℕ} {F : OrthonormalFrame ι r}
    {w : ℕ → ι → ℝ} (hw : IsUnitJet F w) {c : ι → ℝ} {k : Fin r}
    (hzero : ∀ m : Fin r, m < k → dotProduct (F.vec m) c = 0) :
    Tendsto (fun j ↦ dotProduct (w j) c / frameCoord F (w j) k) atTop
      (𝓝 (dotProduct (F.vec k) c)) := by
  classical
  have hsum : Tendsto
      (fun j ↦ ∑ m : Fin r,
        (frameCoord F (w j) m / frameCoord F (w j) k) * dotProduct (F.vec m) c)
      atTop (𝓝 (∑ m : Fin r, if m = k then dotProduct (F.vec k) c else 0)) := by
    refine tendsto_finsetSum _ fun m _ ↦ ?_
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · simp only [ne_of_lt hlt, ↓reduceIte, hzero m hlt, mul_zero]; exact tendsto_const_nhds
    · simp only [↓reduceIte]
      exact tendsto_const_nhds.congr fun j ↦ by
        rw [div_self (hw.frameCoord_pos j m).ne', one_mul]
    · simp only [ne_of_gt hgt, ↓reduceIte]
      simpa using (hw.tendsto_frameCoord_div hgt).mul_const (dotProduct (F.vec m) c)
  rw [show (∑ m : Fin r, if m = k then dotProduct (F.vec k) c else 0) =
      dotProduct (F.vec k) c by simp] at hsum
  refine hsum.congr fun j ↦ ?_
  rw [hw.dotProduct_eq_sum j c, Finset.sum_div]
  exact Finset.sum_congr rfl fun m _ ↦ (mul_div_right_comm _ _ _).symm

/-- Leading-level asymptotics along a unit jet: if `c` has finite level `k` relative to `F`,
then `dotProduct (w j) c / frameCoord F (w j) k → dotProduct (F.vec k) c`. -/
theorem tendsto_dotProduct_div_frameCoord {r : ℕ} {F : OrthonormalFrame ι r} {w : ℕ → ι → ℝ}
    (hw : IsUnitJet F w) {c : ι → ℝ} {k : Fin r}
    (hc : vectorLevel F c = (k : WithTop (Fin r))) :
    Tendsto (fun j ↦ dotProduct (w j) c / frameCoord F (w j) k) atTop
      (𝓝 (dotProduct (F.vec k) c)) :=
  tendsto_dotProduct_div_of_zero_lt hw (vectorLevel_eq_coe_iff.mp hc).1

/-- Eventually along a unit jet, the positivity of `dotProduct (w j) c` agrees with that of the
leading frame inner product `dotProduct (F.vec k) c`. -/
theorem eventually_dotProduct_pos_iff_of_vectorLevel {r : ℕ} {F : OrthonormalFrame ι r}
    {w : ℕ → ι → ℝ} (hw : IsUnitJet F w) {c : ι → ℝ} {k : Fin r}
    (hc : vectorLevel F c = (k : WithTop (Fin r))) :
    ∀ᶠ j in atTop, (0 < dotProduct (w j) c ↔ 0 < dotProduct (F.vec k) c) := by
  have htend := tendsto_dotProduct_div_frameCoord hw hc
  rcases lt_or_gt_of_ne (dotProduct_ne_zero_of_vectorLevel_eq hc) with hneg | hpos
  · filter_upwards [htend.eventually (gt_mem_nhds hneg)] with j hj
    have hneg' : dotProduct (w j) c < 0 := by
      have := mul_neg_of_neg_of_pos hj (hw.frameCoord_pos j k)
      rwa [div_mul_cancel₀ _ (hw.frameCoord_pos j k).ne'] at this
    exact ⟨fun h ↦ (lt_asymm h hneg').elim, fun h ↦ (lt_asymm h hneg).elim⟩
  · filter_upwards [htend.eventually (lt_mem_nhds hpos)] with j hj
    have hpos' : 0 < dotProduct (w j) c := by
      have := mul_pos hj (hw.frameCoord_pos j k)
      rwa [div_mul_cancel₀ _ (hw.frameCoord_pos j k).ne'] at this
    exact ⟨fun _ ↦ hpos, fun _ ↦ hpos'⟩

/-- Eventually along a unit jet, the negativity of `dotProduct (w j) c` agrees with that of the
leading frame inner product `dotProduct (F.vec k) c`. -/
theorem eventually_dotProduct_neg_iff_of_vectorLevel {r : ℕ} {F : OrthonormalFrame ι r}
    {w : ℕ → ι → ℝ} (hw : IsUnitJet F w) {c : ι → ℝ} {k : Fin r}
    (hc : vectorLevel F c = (k : WithTop (Fin r))) :
    ∀ᶠ j in atTop, (dotProduct (w j) c < 0 ↔ dotProduct (F.vec k) c < 0) := by
  have hc' : vectorLevel F (-c) = (k : WithTop (Fin r)) := by
    rw [vectorLevel_eq_coe_iff] at hc ⊢
    simpa [dotProduct_neg] using hc
  filter_upwards [eventually_dotProduct_pos_iff_of_vectorLevel hw hc'] with j hj
  simpa [dotProduct_neg] using hj

/-- Lexicographic maximizer theorem: eventually along any unit jet framed by `F`, the
`w j`-maximal subset of `s` coincides with the terminal iterated frame maximizer
`iterMaxIndex s v F (Fin.last r)`. -/
theorem eventually_wMaxIndex_eq_iterMaxIndex {r : ℕ} {F : OrthonormalFrame ι r} {w : ℕ → ι → ℝ}
    (hw : IsUnitJet F w) (s : Finset α) (v : α → ι → ℝ) :
    ∀ᶠ j in atTop, wMaxIndex s v (w j) = iterMaxIndex s v F (Fin.last r) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine Eventually.of_forall fun j ↦ ?_
    rw [wMaxIndex_empty, Finset.subset_empty.mp (iterMaxIndex_subset ∅ v F (Fin.last r))]
  · obtain ⟨a', ha'⟩ := iterMaxIndex_nonempty hs v F (Fin.last r)
    have hall : ∀ a ∈ s, ∀ᶠ j in atTop,
        (a ∈ iterMaxIndex s v F (Fin.last r) →
          dotProduct (w j) (v a) = dotProduct (w j) (v a')) ∧
        (a ∉ iterMaxIndex s v F (Fin.last r) →
          dotProduct (w j) (v a) < dotProduct (w j) (v a')) := by
      intro a has
      by_cases ha : a ∈ iterMaxIndex s v F (Fin.last r)
      · refine Eventually.of_forall fun j ↦ ⟨fun _ ↦ ?_, fun hnot ↦ (hnot ha).elim⟩
        have htop : vectorLevel F (v a' - v a) = ⊤ :=
          vectorLevel_eq_top_iff.mpr fun k ↦ by
            rw [dotProduct_sub, sub_eq_zero]; exact iterMaxIndex_dotProduct_eq k.2 ha' ha
        have h0 := hw.dotProduct_eq_zero_of_vectorLevel_eq_top htop j
        rw [dotProduct_sub, sub_eq_zero] at h0
        exact h0.symm
      · obtain ⟨_, _, hm_lvl, hm_pos⟩ :=
          exists_vectorLevel_sub_of_not_mem_iterMaxIndex ha' has ha
        filter_upwards [eventually_dotProduct_pos_iff_of_vectorLevel hw hm_lvl] with j hj
        refine ⟨fun hmem ↦ (ha hmem).elim, fun _ ↦ ?_⟩
        have hpos := hj.mpr hm_pos
        rwa [dotProduct_sub, sub_pos] at hpos
    filter_upwards [(Filter.eventually_all_finset s).mpr hall] with j hj
    ext a
    rw [mem_wMaxIndex]
    constructor
    · rintro ⟨has, hmax⟩
      by_contra ha
      exact not_lt_of_ge (hmax a' (iterMaxIndex_subset s v F (Fin.last r) ha')) ((hj a has).2 ha)
    · intro ha
      have has := iterMaxIndex_subset s v F (Fin.last r) ha
      refine ⟨has, fun b hbs ↦ ?_⟩
      rw [(hj a has).1 ha]
      by_cases hb : b ∈ iterMaxIndex s v F (Fin.last r)
      · exact ((hj b hbs).1 hb).le
      · exact ((hj b hbs).2 hb).le

private lemma tendsto_dotProduct_div_frameCoord_atTop_of_lt {r : ℕ} {F : OrthonormalFrame ι r}
    {w : ℕ → ι → ℝ} (hw : IsUnitJet F w) {c : ι → ℝ} {m k : Fin r}
    (hm : vectorLevel F c = (m : WithTop (Fin r))) (hpos : 0 < dotProduct (F.vec m) c)
    (hmk : m < k) :
    Tendsto (fun j ↦ dotProduct (w j) c / frameCoord F (w j) k) atTop atTop := by
  have h2 : Tendsto (fun j ↦ (frameCoord F (w j) k / frameCoord F (w j) m)⁻¹) atTop atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_iff.mpr
      ⟨hw.tendsto_frameCoord_div hmk,
        Eventually.of_forall fun j ↦ div_pos (hw.frameCoord_pos j k) (hw.frameCoord_pos j m)⟩
  refine (Filter.Tendsto.pos_mul_atTop hpos (tendsto_dotProduct_div_frameCoord hw hm) h2).congr
    fun j ↦ ?_
  field_simp [(hw.frameCoord_pos j m).ne', (hw.frameCoord_pos j k).ne']

/-- Monomial exponent comparison along a unit jet: if `a'` lies in stage `l'` of the iterated
maximizer and `k₀.1 ≤ l'.1`, then for any `δ > 0` and any `a ∈ s`, eventually
`dotProduct (w j) (v a' - v a) ≥ frameCoord F (w j) k₀ * (dotProduct (F.vec k₀) (v a' - v a) - δ)`.
-/
theorem eventually_dotProduct_sub_ge_frameCoord {r : ℕ} {F : OrthonormalFrame ι r}
    {w : ℕ → ι → ℝ} (hw : IsUnitJet F w) {s : Finset α} {v : α → ι → ℝ}
    {l' : Fin (r + 1)} {a' a : α} (ha' : a' ∈ iterMaxIndex s v F l') (has : a ∈ s)
    {k₀ : Fin r} (hk₀ : k₀.1 ≤ l'.1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop,
      frameCoord F (w j) k₀ * (dotProduct (F.vec k₀) (v a' - v a) - δ) ≤
        dotProduct (w j) (v a' - v a) := by
  have ha'_k : a' ∈ iterMaxIndex s v F k₀.castSucc :=
    iterMaxIndex_antitone s v F (show k₀.castSucc ≤ l' from hk₀) ha'
  by_cases ha_k : a ∈ iterMaxIndex s v F k₀.castSucc
  · have hzero : ∀ p : Fin r, p < k₀ → dotProduct (F.vec p) (v a' - v a) = 0 := fun p hpk ↦ by
      rw [dotProduct_sub, sub_eq_zero]; exact iterMaxIndex_dotProduct_eq hpk ha'_k ha_k
    have hdiv := tendsto_dotProduct_div_of_zero_lt hw hzero
    filter_upwards [hdiv.eventually (lt_mem_nhds (by linarith :
      dotProduct (F.vec k₀) (v a' - v a) - δ < dotProduct (F.vec k₀) (v a' - v a)))] with j hj
    have hmul := mul_le_mul_of_nonneg_left hj.le (hw.frameCoord_pos j k₀).le
    rwa [mul_div_cancel₀ _ (hw.frameCoord_pos j k₀).ne'] at hmul
  · obtain ⟨m, hmk, hm_lvl, hm_pos⟩ :=
      exists_vectorLevel_sub_of_not_mem_iterMaxIndex ha'_k has ha_k
    have htop := tendsto_dotProduct_div_frameCoord_atTop_of_lt hw hm_lvl hm_pos hmk
    filter_upwards [htop.eventually_ge_atTop (dotProduct (F.vec k₀) (v a' - v a) - δ)] with j hj
    have hmul := mul_le_mul_of_nonneg_left hj (hw.frameCoord_pos j k₀).le
    rwa [mul_div_cancel₀ _ (hw.frameCoord_pos j k₀).ne'] at hmul

/-- At the terminal stage `Fin.last r`, every element `a' ∈ iterMaxIndex s v F (Fin.last r)`
eventually satisfies `0 ≤ dotProduct (w j) (v a' - v a)` for any `a ∈ s`. -/
theorem eventually_dotProduct_sub_nonneg_of_mem_iterMaxIndex_last {r : ℕ}
    {F : OrthonormalFrame ι r} {w : ℕ → ι → ℝ} (hw : IsUnitJet F w)
    {s : Finset α} {v : α → ι → ℝ} {a' a : α}
    (ha' : a' ∈ iterMaxIndex s v F (Fin.last r)) (has : a ∈ s) :
    ∀ᶠ j in atTop, 0 ≤ dotProduct (w j) (v a' - v a) := by
  filter_upwards [eventually_wMaxIndex_eq_iterMaxIndex hw s v] with j hj
  rw [← hj] at ha'
  rw [dotProduct_sub, sub_nonneg]
  exact (mem_wMaxIndex.mp ha').2 a has

/-- Strict positive gap comparison: if `a' ∈ iterMaxIndex s v F l'`, `a ∈ s`,
`a ∉ iterMaxIndex s v F l'`, and `l'.1 ≤ k₀.1 + 1`, then there exists `η > 0` such that
eventually `η * frameCoord F (w j) k₀ ≤ dotProduct (w j) (v a' - v a)`. -/
theorem eventually_dotProduct_sub_ge_pos_mul_frameCoord {r : ℕ} {F : OrthonormalFrame ι r}
    {w : ℕ → ι → ℝ} (hw : IsUnitJet F w) {s : Finset α} {v : α → ι → ℝ}
    {l' : Fin (r + 1)} {a' a : α} (ha' : a' ∈ iterMaxIndex s v F l') (has : a ∈ s)
    (ha : a ∉ iterMaxIndex s v F l') {k₀ : Fin r} (hk₀ : l'.1 ≤ k₀.1 + 1) :
    ∃ η > 0, ∀ᶠ j in atTop, η * frameCoord F (w j) k₀ ≤ dotProduct (w j) (v a' - v a) := by
  obtain ⟨m, hml, hm_lvl, hm_pos⟩ := exists_vectorLevel_sub_of_not_mem_iterMaxIndex ha' has ha
  have hmk : m ≤ k₀ := Nat.lt_succ_iff.mp (lt_of_lt_of_le hml hk₀)
  rcases eq_or_lt_of_le hmk with rfl | hlt
  · refine ⟨dotProduct (F.vec m) (v a' - v a) / 2, half_pos hm_pos, ?_⟩
    filter_upwards [(tendsto_dotProduct_div_frameCoord hw hm_lvl).eventually
      (lt_mem_nhds (half_lt_self hm_pos))] with j hj
    have hmul := mul_le_mul_of_nonneg_right hj.le (hw.frameCoord_pos j m).le
    rwa [div_mul_cancel₀ _ (hw.frameCoord_pos j m).ne'] at hmul
  · refine ⟨1, zero_lt_one, ?_⟩
    have htop := tendsto_dotProduct_div_frameCoord_atTop_of_lt hw hm_lvl hm_pos hlt
    filter_upwards [htop.eventually_ge_atTop 1] with j hj
    have hmul := mul_le_mul_of_nonneg_right hj (hw.frameCoord_pos j k₀).le
    rwa [div_mul_cancel₀ _ (hw.frameCoord_pos j k₀).ne'] at hmul

private noncomputable def stdUnitJetSeq {r : ℕ} (F : OrthonormalFrame ι r) (j : ℕ) : ι → ℝ :=
  let a : Fin r → ℝ := fun k ↦ ((j : ℝ) + 2)⁻¹ ^ k.1
  let N : ℝ := Real.sqrt (∑ k : Fin r, (a k) ^ 2)
  ∑ k : Fin r, (a k / N) • F.vec k

private lemma isUnitJet_stdUnitJetSeq {r : ℕ} (F : OrthonormalFrame ι r) (hr : 0 < r) :
    IsUnitJet F (stdUnitJetSeq F) := by
  let a : ℕ → Fin r → ℝ := fun j k ↦ ((j : ℝ) + 2)⁻¹ ^ k.1
  have hapos : ∀ j k, 0 < a j k := fun j k ↦ pow_pos (inv_pos.mpr (by positivity)) k.1
  have hSpos : ∀ j, 0 < ∑ k : Fin r, (a j k) ^ 2 := fun j ↦
    lt_of_lt_of_le (sq_pos_of_pos (hapos j ⟨0, hr⟩))
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (a j k)) (Finset.mem_univ _))
  let N : ℕ → ℝ := fun j ↦ Real.sqrt (∑ k : Fin r, (a j k) ^ 2)
  have hNpos : ∀ j, 0 < N j := fun j ↦ Real.sqrt_pos.mpr (hSpos j)
  have hcoord : ∀ j k, frameCoord F (stdUnitJetSeq F j) k = a j k / N j :=
    fun j k ↦ F.dotProduct_sum _ k
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · intro j
    change dotProduct (∑ k : Fin r, (a j k / N j) • F.vec k)
      (∑ k : Fin r, (a j k / N j) • F.vec k) = 1
    rw [F.dotProduct_sum_self]
    simp only [div_pow, ← Finset.sum_div, N, Real.sq_sqrt (hSpos j).le, div_self (hSpos j).ne']
  · intro j
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hcoord j k]
  · intro j k
    rw [hcoord j k]
    exact div_pos (hapos j k) (hNpos j)
  · intro k hk
    have hinv : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine hinv.congr fun j ↦ ?_
    rw [hcoord j ⟨k.1 + 1, hk⟩, hcoord j k, div_div_div_cancel_right₀ (hNpos j).ne']
    change ((j : ℝ) + 2)⁻¹ = ((j : ℝ) + 2)⁻¹ ^ (k.1 + 1) / ((j : ℝ) + 2)⁻¹ ^ k.1
    rw [pow_succ, mul_div_cancel_left₀ _ (hapos j k).ne']

/-- Every nonempty orthonormal frame `F` admits a unit jet `w` framed by `F`. -/
theorem exists_isUnitJet_of_frame {r : ℕ} (F : OrthonormalFrame ι r) (hr : 0 < r) :
    ∃ w : ℕ → ι → ℝ, IsUnitJet F w :=
  ⟨stdUnitJetSeq F, isUnitJet_stdUnitJetSeq F hr⟩

/-! #### Compactness Extraction of Unit Jets and Adapted Toric Jets -/

private lemma continuous_dotProduct_left (u : ι → ℝ) :
    Continuous fun v : ι → ℝ ↦ dotProduct v u :=
  continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const

private lemma continuous_dotProduct_self :
    Continuous fun v : ι → ℝ ↦ dotProduct v v :=
  continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul (continuous_apply i)

private lemma abs_dotProduct_le_sqrt_mul_sqrt (u v : ι → ℝ) :
    |dotProduct u v| ≤ Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
  have hsq : (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v
  calc |dotProduct u v| = Real.sqrt ((dotProduct u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (dotProduct u u * dotProduct v v) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) :=
        Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)) _

private lemma dotProduct_self_pos_of_ne_zero {v : ι → ℝ} (hv : v ≠ 0) : 0 < dotProduct v v := by
  have hex : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i))

private lemma exists_subseq_sphere_tendsto (u : ℕ → ι → ℝ)
    (hu : ∀ j, dotProduct (u j) (u j) = 1) :
    ∃ (w₀ : ι → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ dotProduct w₀ w₀ = 1 ∧
      Tendsto (u ∘ φ) atTop (𝓝 w₀) := by
  have hmem : ∀ j, u j ∈ Metric.closedBall (0 : ι → ℝ) 1 := fun j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq : (u j i) ^ 2 ≤ 1 := by
      calc (u j i) ^ 2 = u j i * u j i := sq _
        _ ≤ dotProduct (u j) (u j) :=
            Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (u j k)) (Finset.mem_univ i)
        _ = 1 := hu j
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
  obtain ⟨w₀, _, φ, hφ, htend⟩ := (isCompact_closedBall (0 : ι → ℝ) 1).tendsto_subseq hmem
  have hw₀ : dotProduct w₀ w₀ = 1 :=
    tendsto_nhds_unique ((continuous_dotProduct_self.tendsto w₀).comp htend)
      (tendsto_const_nhds.congr fun j ↦ (hu (φ j)).symm)
  exact ⟨w₀, φ, hφ, hw₀, htend⟩

private lemma exists_strictMono_of_frequently {P : ℕ → Prop} (h : ∃ᶠ j in atTop, P j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, P (φ j) := by
  rw [Filter.frequently_atTop] at h
  have hex0 : ∃ n, P n := by obtain ⟨n, _, hn⟩ := h 0; exact ⟨n, hn⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose hex0) fun _ prev ↦ Classical.choose (h (prev + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (Classical.choose_spec (h (φ n + 1))).1, fun j ↦ ?_⟩
  cases j with
  | zero => exact Classical.choose_spec hex0
  | succ n => exact (Classical.choose_spec (h (φ n + 1))).2

private lemma tendsto_residual_ratio_zero {z : ℕ → ι → ℝ} {wNew : ι → ℝ}
    (hz : ∀ j, z j ≠ 0) (hwNew : dotProduct wNew wNew = 1)
    (halign : Tendsto (fun j ↦ (Real.sqrt (dotProduct (z j) (z j)))⁻¹ * dotProduct (z j) wNew)
      atTop (𝓝 1)) :
    Tendsto (fun j ↦
      Real.sqrt (dotProduct (z j - dotProduct (z j) wNew • wNew)
        (z j - dotProduct (z j) wNew • wNew)) / dotProduct (z j) wNew) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j ↦
      1 - ((Real.sqrt (dotProduct (z j) (z j)))⁻¹ * dotProduct (z j) wNew) ^ 2)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (halign.pow 2)
  have hnum : Tendsto (fun j ↦
      Real.sqrt (1 - ((Real.sqrt (dotProduct (z j) (z j)))⁻¹ * dotProduct (z j) wNew) ^ 2))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
  have hdiv : Tendsto (fun j ↦
      Real.sqrt (1 - ((Real.sqrt (dotProduct (z j) (z j)))⁻¹ * dotProduct (z j) wNew) ^ 2) /
        ((Real.sqrt (dotProduct (z j) (z j)))⁻¹ * dotProduct (z j) wNew)) atTop (𝓝 0) := by
    have hq := hnum.div halign one_ne_zero
    rw [zero_div] at hq
    exact hq
  refine hdiv.congr' ?_
  filter_upwards [halign.eventually (lt_mem_nhds zero_lt_one)] with j hj
  have hzz_pos : 0 < dotProduct (z j) (z j) := dotProduct_self_pos_of_ne_zero (hz j)
  have hsqrt_pos : 0 < Real.sqrt (dotProduct (z j) (z j)) := Real.sqrt_pos.mpr hzz_pos
  have hpyth :
      dotProduct (z j - dotProduct (z j) wNew • wNew) (z j - dotProduct (z j) wNew • wNew) =
        dotProduct (z j) (z j) - (dotProduct (z j) wNew) ^ 2 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hwNew, dotProduct_comm wNew (z j)]
    ring
  have hnonneg : 0 ≤ dotProduct (z j) (z j) - (dotProduct (z j) wNew) ^ 2 := by
    rw [← hpyth]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hrat :
      1 - ((Real.sqrt (dotProduct (z j) (z j)))⁻¹ * dotProduct (z j) wNew) ^ 2 =
        (dotProduct (z j) (z j) - (dotProduct (z j) wNew) ^ 2) / dotProduct (z j) (z j) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hzz_pos.le]; field_simp [hzz_pos.ne']
  have hzw_ne : dotProduct (z j) wNew ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hj; exact lt_irrefl 0 hj
  rw [hrat, Real.sqrt_div hnonneg, hpyth]
  field_simp [hsqrt_pos.ne', hzw_ne]

private lemma unitJet_extract_ind :
    ∀ (d k : ℕ), k + d = Fintype.card ι → (hkpos : 0 < k) →
      ∀ (F : OrthonormalFrame ι k) (u z : ℕ → ι → ℝ),
        (∀ j, dotProduct (u j) (u j) = 1) →
        (∀ j, u j = ∑ m, frameCoord F (u j) m • F.vec m + z j) →
        (∀ j m, dotProduct (z j) (F.vec m) = 0) →
        (∀ j m, 0 < frameCoord F (u j) m) →
        (∀ (m : Fin k) (hm : m.1 + 1 < k),
          Tendsto (fun j ↦ frameCoord F (u j) ⟨m.1 + 1, hm⟩ / frameCoord F (u j) m)
            atTop (𝓝 0)) →
        Tendsto (fun j ↦
          Real.sqrt (dotProduct (z j) (z j)) / frameCoord F (u j) ⟨k - 1, by omega⟩)
          atTop (𝓝 0) →
        ∃ (r : ℕ) (F' : OrthonormalFrame ι r) (φ : ℕ → ℕ),
          StrictMono φ ∧ IsUnitJet F' (u ∘ φ) := by
  intro d
  induction d with
  | zero =>
    intro k hk hkpos F u z hu hdecomp hzorth hcpos hratio _
    have hz0 : ∀ j, z j = 0 := fun j ↦ by
      by_contra hne
      have hpos := dotProduct_self_pos_of_ne_zero hne
      let v : ι → ℝ := (Real.sqrt (dotProduct (z j) (z j)))⁻¹ • z j
      have hv1 : dotProduct v v = 1 := by
        simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      have hle := (F.snoc v hv1 fun m ↦ by simp [v, smul_dotProduct, hzorth j m]).length_le_card
      omega
    exact ⟨k, F, id, strictMono_id, hkpos, hu, fun j ↦ by simpa [hz0 j] using hdecomp j,
      hcpos, hratio⟩
  | succ d ih =>
    intro k hk hkpos F u z hu hdecomp hzorth hcpos hratio hzratio
    by_cases hfreq : ∃ᶠ j in atTop, z j = 0
    · obtain ⟨φ, hφ, hφ0⟩ := exists_strictMono_of_frequently hfreq
      exact ⟨k, F, φ, hφ, hkpos, fun j ↦ hu (φ j), fun j ↦ by simpa [hφ0 j] using hdecomp (φ j),
        fun j m ↦ hcpos (φ j) m, fun m hm ↦ (hratio m hm).comp hφ.tendsto_atTop⟩
    · rw [Filter.not_frequently] at hfreq
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hfreq
      let φ₁ : ℕ → ℕ := fun j ↦ j + N₀
      have hφ₁ : StrictMono φ₁ := fun _ _ h ↦ Nat.add_lt_add_right h N₀
      have hzne : ∀ j, z (φ₁ j) ≠ 0 := fun j ↦ hN₀ (j + N₀) (Nat.le_add_left N₀ j)
      let v : ℕ → ι → ℝ := fun j ↦
        (Real.sqrt (dotProduct (z (φ₁ j)) (z (φ₁ j))))⁻¹ • z (φ₁ j)
      have hv1 : ∀ j, dotProduct (v j) (v j) = 1 := fun j ↦ by
        have hpos := dotProduct_self_pos_of_ne_zero (hzne j)
        simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      obtain ⟨wNew, φ₂, hφ₂, hwNew1, hvtend⟩ := exists_subseq_sphere_tendsto v hv1
      have hwNew_orth : ∀ m : Fin k, dotProduct wNew (F.vec m) = 0 := fun m ↦
        tendsto_nhds_unique (((continuous_dotProduct_left (F.vec m)).tendsto wNew).comp hvtend)
          (tendsto_const_nhds.congr fun j ↦ by simp [v, smul_dotProduct, hzorth (φ₁ (φ₂ j)) m])
      have hvw_tend : Tendsto (fun j ↦ dotProduct (v (φ₂ j)) wNew) atTop (𝓝 1) := by
        simpa [Function.comp_def, hwNew1] using
          ((continuous_dotProduct_left wNew).tendsto wNew).comp hvtend
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hvw_tend.eventually (lt_mem_nhds zero_lt_one))
      let φ₃ : ℕ → ℕ := fun j ↦ j + N₁
      have hφ₃ : StrictMono φ₃ := fun _ _ h ↦ Nat.add_lt_add_right h N₁
      let φ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃
      have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
      let F' : OrthonormalFrame ι (k + 1) := F.snoc wNew hwNew1 hwNew_orth
      let z' : ℕ → ι → ℝ := fun j ↦ z (φ j) - dotProduct (z (φ j)) wNew • wNew
      have hcoord_cast : ∀ j (m : Fin k),
          frameCoord F' (u (φ j)) m.castSucc = frameCoord F (u (φ j)) m := fun j m ↦ by
        simp [frameCoord, F']
      have hcoord_last : ∀ j,
          frameCoord F' (u (φ j)) (Fin.last k) = dotProduct (z (φ j)) wNew := fun j ↦ by
        rw [frameCoord_def, F.snoc_vec_last, hdecomp (φ j), add_dotProduct, sum_dotProduct]
        have hsum0 : ∑ m : Fin k, dotProduct (frameCoord F (u (φ j)) m • F.vec m) wNew = 0 :=
          Finset.sum_eq_zero fun m _ ↦ by
            rw [smul_dotProduct, dotProduct_comm, hwNew_orth m, smul_zero]
        rw [hsum0, zero_add]
      have hzw_pos : ∀ j, 0 < dotProduct (z (φ j)) wNew := fun j ↦ by
        have h1 : 0 < dotProduct (v (φ₂ (φ₃ j))) wNew := hN₁ (φ₃ j) (Nat.le_add_left N₁ j)
        have hsqrt : 0 < Real.sqrt (dotProduct (z (φ j)) (z (φ j))) :=
          Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero (hzne (φ₂ (φ₃ j))))
        have hmul := mul_pos hsqrt h1
        change 0 < Real.sqrt (dotProduct (z (φ j)) (z (φ j))) *
          ((Real.sqrt (dotProduct (z (φ j)) (z (φ j))))⁻¹ • z (φ j)) ⬝ᵥ wNew at hmul
        rw [smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul] at hmul
        exact hmul
      have hdecomp' : ∀ j,
          u (φ j) = ∑ m : Fin (k + 1), frameCoord F' (u (φ j)) m • F'.vec m + z' j := fun j ↦ by
        rw [Fin.sum_univ_castSucc, hcoord_last j, F.snoc_vec_last]
        have hsum :
            ∑ m : Fin k, frameCoord F' (u (φ j)) m.castSucc • F'.vec m.castSucc =
              ∑ m : Fin k, frameCoord F (u (φ j)) m • F.vec m :=
          Finset.sum_congr rfl fun m _ ↦ by rw [hcoord_cast j m, F.snoc_vec_castSucc]
        rw [hsum, add_assoc]
        have hzz : dotProduct (z (φ j)) wNew • wNew + z' j = z (φ j) := by simp [z']
        rw [hzz]
        exact hdecomp (φ j)
      have hzorth' : ∀ j (m : Fin (k + 1)), dotProduct (z' j) (F'.vec m) = 0 := fun j m ↦ by
        refine Fin.lastCases ?_ (fun m' ↦ ?_) m
        · simp [z', F', sub_dotProduct, smul_dotProduct, hwNew1]
        · simp [z', F', sub_dotProduct, smul_dotProduct, hzorth (φ j) m', hwNew_orth m']
      have hcpos' : ∀ j (m : Fin (k + 1)), 0 < frameCoord F' (u (φ j)) m := fun j m ↦ by
        refine Fin.lastCases ?_ (fun m' ↦ ?_) m
        · rw [hcoord_last j]; exact hzw_pos j
        · rw [hcoord_cast j m']; exact hcpos (φ j) m'
      have hratio' : ∀ (m : Fin (k + 1)) (hm : m.1 + 1 < k + 1),
          Tendsto (fun j ↦ frameCoord F' (u (φ j)) ⟨m.1 + 1, hm⟩ / frameCoord F' (u (φ j)) m)
            atTop (𝓝 0) := by
        intro m hm
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | heq
        · let m₀ : Fin k := ⟨m.1, Nat.lt_of_succ_lt hlt⟩
          have hm_eq : m = m₀.castSucc := Fin.ext rfl
          have hm1_eq : (⟨m.1 + 1, hm⟩ : Fin (k + 1)) = (⟨m₀.1 + 1, hlt⟩ : Fin k).castSucc :=
            Fin.ext rfl
          refine ((hratio m₀ hlt).comp hφ.tendsto_atTop).congr fun j ↦ ?_
          rw [hm1_eq, hm_eq, hcoord_cast j ⟨m₀.1 + 1, hlt⟩, hcoord_cast j m₀]; rfl
        · have hm_eq : m = (⟨k - 1, by omega⟩ : Fin k).castSucc :=
            Fin.ext (by change m.1 = k - 1; omega)
          have hm1_eq : (⟨m.1 + 1, hm⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp [heq])
          refine squeeze_zero (fun j ↦ ?_) (fun j ↦ ?_) (hzratio.comp hφ.tendsto_atTop)
          · rw [hm1_eq, hm_eq, hcoord_last j, hcoord_cast j]
            exact div_nonneg (hzw_pos j).le (hcpos (φ j) ⟨k - 1, by omega⟩).le
          · rw [hm1_eq, hm_eq, hcoord_last j, hcoord_cast j]
            refine div_le_div_of_nonneg_right ?_ (hcpos (φ j) ⟨k - 1, by omega⟩).le
            have hcs := abs_dotProduct_le_sqrt_mul_sqrt (z (φ j)) wNew
            rw [hwNew1, Real.sqrt_one, mul_one] at hcs
            exact (le_abs_self _).trans hcs
      have hzratio' : Tendsto (fun j ↦
          Real.sqrt (dotProduct (z' j) (z' j)) / frameCoord F' (u (φ j)) ⟨k + 1 - 1, by omega⟩)
          atTop (𝓝 0) := by
        have hlast : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
        have halign : Tendsto (fun j ↦
            (Real.sqrt (dotProduct (z (φ j)) (z (φ j))))⁻¹ * dotProduct (z (φ j)) wNew)
            atTop (𝓝 1) :=
          (hvw_tend.comp hφ₃.tendsto_atTop).congr fun j ↦ by
            simp [v, φ, smul_dotProduct, smul_eq_mul]
        refine (tendsto_residual_ratio_zero (fun j ↦ hzne (φ₂ (φ₃ j))) hwNew1 halign).congr
          fun j ↦ ?_
        rw [hlast, hcoord_last j]; rfl
      obtain ⟨r, F'', ψ, hψ, hjet⟩ := ih (k + 1) (by omega) (Nat.succ_pos k) F' (u ∘ φ) z'
        (fun j ↦ hu (φ j)) hdecomp' hzorth' hcpos' hratio' hzratio'
      exact ⟨r, F'', φ ∘ ψ, hφ.comp hψ, hjet⟩

/-- Unit-jet extraction theorem: every sequence of unit vectors in `ℝ^ι` (with `[Nonempty ι]`)
admits a strictly increasing subsequence forming a unit jet on an orthonormal frame of length
`1 ≤ r ≤ Fintype.card ι`. -/
theorem exists_subseq_isUnitJet [Nonempty ι] (w : ℕ → ι → ℝ)
    (hw : ∀ j, dotProduct (w j) (w j) = 1) :
    ∃ (r : ℕ) (_hr : 1 ≤ r ∧ r ≤ Fintype.card ι) (F : OrthonormalFrame ι r) (φ : ℕ → ℕ),
      StrictMono φ ∧ IsUnitJet F (w ∘ φ) := by
  obtain ⟨w₀, φ₁, hφ₁, hw₀, htend⟩ := exists_subseq_sphere_tendsto w hw
  have halign : Tendsto (fun j ↦ dotProduct (w (φ₁ j)) w₀) atTop (𝓝 1) := by
    simpa [Function.comp_def, hw₀] using ((continuous_dotProduct_left w₀).tendsto w₀).comp htend
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (halign.eventually (lt_mem_nhds zero_lt_one))
  let φ₂ : ℕ → ℕ := fun j ↦ j + N₀
  have hφ₂ : StrictMono φ₂ := fun _ _ h ↦ Nat.add_lt_add_right h N₀
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  let F₀ : OrthonormalFrame ι 1 :=
    { vec := fun _ ↦ w₀, norm_sq := fun _ ↦ hw₀
      orthogonal := fun j k hjk ↦ (hjk (Subsingleton.elim j k)).elim }
  let z₀ : ℕ → ι → ℝ := fun j ↦ w (φ j) - dotProduct (w (φ j)) w₀ • w₀
  have hcard : 1 + (Fintype.card ι - 1) = Fintype.card ι := by
    have := Fintype.card_pos (α := ι); omega
  have hwne : ∀ j, w (φ j) ≠ 0 := fun j h0 ↦ by have h1 := hw (φ j); simp [h0] at h1
  have hzratio : Tendsto (fun j ↦
      Real.sqrt (dotProduct (z₀ j) (z₀ j)) / frameCoord F₀ (w (φ j)) ⟨1 - 1, by omega⟩)
      atTop (𝓝 0) := by
    have halign' : Tendsto (fun j ↦
        (Real.sqrt (dotProduct (w (φ j)) (w (φ j))))⁻¹ * dotProduct (w (φ j)) w₀)
        atTop (𝓝 1) :=
      (halign.comp hφ₂.tendsto_atTop).congr fun j ↦ by simp [φ, hw (φ₁ (φ₂ j))]
    exact (tendsto_residual_ratio_zero hwne hw₀ halign').congr fun j ↦ by
      simp [frameCoord, F₀, z₀]
  obtain ⟨r, F, ψ, hψ, hjet⟩ := unitJet_extract_ind (Fintype.card ι - 1) 1 hcard one_pos F₀
    (w ∘ φ) z₀ (fun j ↦ hw (φ j))
    (fun j ↦ by simp [F₀, z₀, frameCoord])
    (fun j _ ↦ by simp [F₀, z₀, sub_dotProduct, smul_dotProduct, hw₀])
    (fun j _ ↦ hN₀ (φ₂ j) (Nat.le_add_left N₀ j))
    (fun m hm ↦ (Nat.not_lt_zero m.1 (Nat.lt_of_succ_lt_succ hm)).elim)
    hzratio
  exact ⟨r, ⟨hjet.pos, F.length_le_card⟩, F, φ ∘ ψ, hφ.comp hψ, hjet⟩

/-- Adapted toric-jet extraction theorem: every toric jet admits a strictly increasing subsequence
adapted to any finite set `V` of vectors. -/
theorem exists_subseq_isAdaptedToricJet {r : ℕ} {F : OrthonormalFrame ι r} {θ : ℕ → ℝ}
    {w : ℕ → ι → ℝ} (h : IsToricJet F θ w) (V : Finset (ι → ℝ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsAdaptedToricJet F V (θ ∘ φ) (w ∘ φ) := by
  have hsign : ∀ v ∈ V, ∃ N : ℕ,
      (∀ j ≥ N, 0 < dotProduct (w j) v) ∨ (∀ j ≥ N, dotProduct (w j) v = 0) ∨
      (∀ j ≥ N, dotProduct (w j) v < 0) := by
    intro v _
    cases hvl : vectorLevel F v with
    | top =>
      exact ⟨0, Or.inr (Or.inl fun j _ ↦
        h.isUnitJet.dotProduct_eq_zero_of_vectorLevel_eq_top hvl j)⟩
    | coe k =>
      rcases lt_or_gt_of_ne (dotProduct_ne_zero_of_vectorLevel_eq hvl) with hneg | hpos
      · obtain ⟨N, hN⟩ :=
          eventually_atTop.mp (eventually_dotProduct_neg_iff_of_vectorLevel h.isUnitJet hvl)
        exact ⟨N, Or.inr (Or.inr fun j hj ↦ (hN j hj).mpr hneg)⟩
      · obtain ⟨N, hN⟩ :=
          eventually_atTop.mp (eventually_dotProduct_pos_iff_of_vectorLevel h.isUnitJet hvl)
        exact ⟨N, Or.inl fun j hj ↦ (hN j hj).mpr hpos⟩
  have hN_all : ∃ N : ℕ, ∀ v ∈ V,
      (∀ j ≥ N, 0 < dotProduct (w j) v) ∨ (∀ j ≥ N, dotProduct (w j) v = 0) ∨
      (∀ j ≥ N, dotProduct (w j) v < 0) := by
    classical
    let g : (ι → ℝ) → ℕ := fun u ↦ if hu : u ∈ V then Classical.choose (hsign u hu) else 0
    refine ⟨V.sup g, fun v hv ↦ ?_⟩
    have hle : Classical.choose (hsign v hv) ≤ V.sup g := by
      simpa [g, hv] using Finset.le_sup (f := g) hv
    rcases Classical.choose_spec (hsign v hv) with hpos | hzero | hneg
    · exact Or.inl fun j hj ↦ hpos j (hle.trans hj)
    · exact Or.inr (Or.inl fun j hj ↦ hzero j (hle.trans hj))
    · exact Or.inr (Or.inr fun j hj ↦ hneg j (hle.trans hj))
  obtain ⟨N, hN⟩ := hN_all
  let φ₀ : ℕ → ℕ := fun j ↦ j + N
  have hφ₀ : StrictMono φ₀ := fun _ _ hlt ↦ Nat.add_lt_add_right hlt N
  let f : ℕ → Fin r → ℝ≥0∞ :=
    fun j k ↦ ENNReal.ofReal ((θ (φ₀ j)) ^ frameCoord F (w (φ₀ j)) k)
  obtain ⟨L, _, φ₁, hφ₁, hL⟩ := isCompact_univ.tendsto_subseq (x := f) (fun _ ↦ Set.mem_univ _)
  let φ : ℕ → ℕ := φ₀ ∘ φ₁
  have hφ : StrictMono φ := hφ₀.comp hφ₁
  refine ⟨φ, hφ, h.comp_strictMono hφ, fun v hv ↦ ?_, fun k ↦ ⟨L k, (tendsto_pi_nhds.mp hL) k⟩⟩
  rcases hN v hv with hpos | hzero | hneg
  · exact Or.inl fun j ↦ hpos (φ j) (Nat.le_add_left N (φ₁ j))
  · exact Or.inr (Or.inl fun j ↦ hzero (φ j) (Nat.le_add_left N (φ₁ j)))
  · exact Or.inr (Or.inr fun j ↦ hneg (φ j) (Nat.le_add_left N (φ₁ j)))

end AsymptoticsAndDominance

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- The standard ordered orthonormal frame `(e₀, e₁)` in `Fin 2 → ℝ`. -/
def stdFrameFin2 : OrthonormalFrame (Fin 2) 2 where
  vec k i := if k = i then 1 else 0
  norm_sq k := by fin_cases k <;> simp [dotProduct]
  orthogonal j k hjk := by
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · simp [dotProduct]
    · simp [dotProduct]
    · exact (hjk rfl).elim

/-- Positive non-vacuity witness: there exists an adapted toric jet on `stdFrameFin2` adapted to
a nontrivial finite set of vectors in `Fin 2 → ℝ`. -/
theorem exists_isAdaptedToricJet_stdFrameFin2 :
    ∃ (θ : ℕ → ℝ) (w : ℕ → Fin 2 → ℝ),
      IsAdaptedToricJet stdFrameFin2 ({![1, 0], ![0, -1]} : Finset (Fin 2 → ℝ)) θ w := by
  obtain ⟨w, hw⟩ := exists_isUnitJet_of_frame stdFrameFin2 (by norm_num)
  have htoric : IsToricJet stdFrameFin2 (fun j : ℕ ↦ (j : ℝ) + 2) w :=
    ⟨hw, fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j],
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds⟩
  obtain ⟨φ, _, hadapt⟩ :=
    exists_subseq_isAdaptedToricJet htoric ({![1, 0], ![0, -1]} : Finset (Fin 2 → ℝ))
  exact ⟨_, _, hadapt⟩

/-- Negative witness: the constant sequence `j ↦ e₀` is not a unit jet on `stdFrameFin2`
(it fails positivity of the second frame coordinate). -/
theorem not_isUnitJet_const_stdFrameFin2 :
    ¬ IsUnitJet stdFrameFin2 (fun _ ↦ stdFrameFin2.vec 0) := fun h ↦ by
  have hpos := h.frameCoord_pos 0 1
  simp [frameCoord, stdFrameFin2, dotProduct] at hpos

/-- Negative witness: a constant scale sequence `θ j = 2` cannot form a toric jet on
`stdFrameFin2`. -/
theorem not_isToricJet_const_scale_stdFrameFin2 (w : ℕ → Fin 2 → ℝ) :
    ¬ IsToricJet stdFrameFin2 (fun _ ↦ 2) w := fun h ↦ by
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp h.tendsto_scale 3
  linarith [hN N le_rfl]

/-- Sharpness witness: for a unit jet on `stdFrameFin2` and `a' ∈ iterMaxIndex s v F (Fin.last 2)`,
the inequality `0 ≤ dotProduct (w j) (v a' - v a)` holds eventually, not necessarily at `j = 0`. -/
theorem exists_isUnitJet_dotProduct_sub_neg_at_zero_fin2 :
    ∃ (w : ℕ → Fin 2 → ℝ), IsUnitJet stdFrameFin2 w ∧
      let s : Finset (Fin 2) := Finset.univ
      let v : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 10]]
      (0 : Fin 2) ∈ iterMaxIndex s v stdFrameFin2 (Fin.last 2) ∧
      dotProduct (w 0) (v 0 - v 1) < 0 := by
  have hjet := isUnitJet_stdUnitJetSeq stdFrameFin2 (by norm_num)
  refine ⟨stdUnitJetSeq stdFrameFin2, hjet, ?_, ?_⟩
  · have hmem1 : (0 : Fin 2) ∈ iterMaxIndex (Finset.univ : Finset (Fin 2))
        (![![1, 0], ![0, 10]]) stdFrameFin2 (0 : Fin 2).succ := by
      rw [iterMaxIndex_succ, show (0 : Fin 2).castSucc = 0 from rfl, iterMaxIndex_zero,
        mem_wMaxIndex]
      exact ⟨Finset.mem_univ _, fun b _ ↦ by fin_cases b <;> norm_num [dotProduct, stdFrameFin2]⟩
    have hnot1 : (1 : Fin 2) ∉ iterMaxIndex (Finset.univ : Finset (Fin 2))
        (![![1, 0], ![0, 10]]) stdFrameFin2 (0 : Fin 2).succ := by
      rw [iterMaxIndex_succ, show (0 : Fin 2).castSucc = 0 from rfl, iterMaxIndex_zero,
        mem_wMaxIndex]
      intro h; have hle := h.2 0 (Finset.mem_univ _); norm_num [dotProduct, stdFrameFin2] at hle
    rw [show Fin.last 2 = (1 : Fin 2).succ from rfl, iterMaxIndex_succ, mem_wMaxIndex]
    refine ⟨hmem1, fun b hb ↦ ?_⟩
    fin_cases b
    · exact le_rfl
    · exact (hnot1 hb).elim
  · rw [hjet.dotProduct_eq_sum 0, Fin.sum_univ_two]
    have h0 : dotProduct (stdFrameFin2.vec 0)
        ((![![1, 0], ![0, 10]] : Fin 2 → Fin 2 → ℝ) 0 - ![![1, 0], ![0, 10]] 1) = 1 := by
      norm_num [dotProduct, stdFrameFin2]
    have h1 : dotProduct (stdFrameFin2.vec 1)
        ((![![1, 0], ![0, 10]] : Fin 2 → Fin 2 → ℝ) 0 - ![![1, 0], ![0, 10]] 1) = -10 := by
      norm_num [dotProduct, stdFrameFin2]
    have hc0 : frameCoord stdFrameFin2 (stdUnitJetSeq stdFrameFin2 0) 0 =
        1 / Real.sqrt (1 ^ 2 + (2⁻¹ : ℝ) ^ 2) := by
      rw [stdUnitJetSeq, frameCoord_sum]; simp [Fin.sum_univ_two]
    have hc1 : frameCoord stdFrameFin2 (stdUnitJetSeq stdFrameFin2 0) 1 =
        2⁻¹ / Real.sqrt (1 ^ 2 + (2⁻¹ : ℝ) ^ 2) := by
      rw [stdUnitJetSeq, frameCoord_sum]; simp [Fin.sum_univ_two]
    rw [h0, h1, hc0, hc1]
    have hpos : 0 < Real.sqrt (1 ^ 2 + (2⁻¹ : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have : 1 / Real.sqrt (1 ^ 2 + (2⁻¹ : ℝ) ^ 2) * 1 +
        2⁻¹ / Real.sqrt (1 ^ 2 + (2⁻¹ : ℝ) ^ 2) * (-10) =
        -4 / Real.sqrt (1 ^ 2 + (2⁻¹ : ℝ) ^ 2) := by ring
    rw [this]
    exact div_neg_of_neg_of_pos (by norm_num) hpos

end Witnesses

end PaperLib.Analysis

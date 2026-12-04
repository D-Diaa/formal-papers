module

public import PaperLib.Probability.HypoellipticDiffusion.NorrisIteration
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Negative Moments of the Malliavin Gramian and Covariance Positive Definiteness

This module upgrades the fixed-direction small-ball bound of `NorrisIteration` via a finite
grid net on the unit sphere to establish:
1. Super-polynomial small-ball decay for `minQuadForm (B.gramianMat t ω)`;
2. Almost sure strict positivity and finite negative moments of all orders for
   `minQuadForm (B.gramianMat t ω)` and `minQuadForm (B.covMat t ω)`;
3. Uniform-in-time lower bounds on `[ε, T]` and simultaneous almost sure positive definiteness
   `(B.covMat t ω).PosDef` for all `t > 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open PaperLib.Matrix
open PaperLib.ProbabilityTheory (integrableOn_Ioc_nnvolume_of_continuous)
open PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

/-! ### Section 2: Smallest Eigenvalue, Negative Moments, and Covariance Positive Definiteness -/

section GramianAndCovMoments

/-- Euclidean unit sphere $\{v \in \mathbb{R}^\iota : v^\top v = 1\}$. -/
def unitSphere (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {v : ι → ℝ | dotProduct v v = 1}

variable {ι κ : Type*} [Fintype ι]

@[simp]
lemma mem_unitSphere_iff {v : ι → ℝ} : v ∈ unitSphere ι ↔ dotProduct v v = 1 := Iff.rfl

lemma isCompact_unitSphere : IsCompact (unitSphere ι) := by
  have hclosed : IsClosed (unitSphere ι) := isClosed_eq (by fun_prop) continuous_const
  have hbdd : Bornology.IsBounded (unitSphere ι) :=
    (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun v hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖v‖ ^ 2 ≤ 1 := by
        have h1 : dotProduct v v = 1 := hv
        simpa [h1] using norm_sq_le_dotProduct_self v
      nlinarith [norm_nonneg v]⟩
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

lemma unitSphere_nonempty [Nonempty ι] : (unitSphere ι).Nonempty := by
  classical
  exact ⟨Pi.single (Classical.arbitrary ι) 1, by simp [unitSphere, dotProduct, Pi.single_apply]⟩

lemma abs_coord_le_one_of_mem_unitSphere {v : ι → ℝ} (hv : v ∈ unitSphere ι) (i : ι) :
    |v i| ≤ 1 := by
  have hsq : (v i) ^ 2 ≤ 1 := (sq_le_dotProduct_self v i).trans hv.le
  nlinarith [sq_abs (v i), abs_nonneg (v i)]

/-- Minimum of the quadratic form $v \mapsto v^\top A v$ on the unit sphere (the smallest
eigenvalue when $A$ is symmetric). -/
def minQuadForm (A : Matrix ι ι ℝ) : ℝ :=
  sInf ((fun v : ι → ℝ ↦ dotProduct v (A.mulVec v)) '' unitSphere ι)

lemma exists_mem_unitSphere_minQuadForm [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ v ∈ unitSphere ι, dotProduct v (A.mulVec v) = minQuadForm A ∧
      ∀ u ∈ unitSphere ι, dotProduct v (A.mulVec v) ≤ dotProduct u (A.mulVec u) := by
  have hcont : Continuous (fun v : ι → ℝ ↦ dotProduct v (A.mulVec v)) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  obtain ⟨v, hv, hmin⟩ := isCompact_unitSphere.exists_isMinOn (unitSphere_nonempty (ι := ι))
    hcont.continuousOn
  have hleast : IsLeast ((fun u : ι → ℝ ↦ dotProduct u (A.mulVec u)) '' unitSphere ι)
      (dotProduct v (A.mulVec v)) := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hmin hu
  exact ⟨v, hv, hleast.csInf_eq.symm, fun u hu ↦ hmin hu⟩

lemma minQuadForm_le_of_mem_unitSphere [Nonempty ι] (A : Matrix ι ι ℝ)
    {v : ι → ℝ} (hv : v ∈ unitSphere ι) :
    minQuadForm A ≤ dotProduct v (A.mulVec v) := by
  obtain ⟨v₀, _, hv₀_eq, hv₀_min⟩ := exists_mem_unitSphere_minQuadForm A
  rw [← hv₀_eq]; exact hv₀_min v hv

lemma minQuadForm_mul_dotProduct_le [Nonempty ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    minQuadForm A * dotProduct v v ≤ dotProduct v (A.mulVec v) := by
  by_cases hv : v = 0
  · simp [hv]
  · have hpos : 0 < dotProduct v v := by
      have hnn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
      exact lt_of_le_of_ne hnn (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
    let r : ℝ := Real.sqrt (dotProduct v v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    let u : ι → ℝ := r⁻¹ • v
    have hu : u ∈ unitSphere ι := by
      change dotProduct (r⁻¹ • v) (r⁻¹ • v) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hr2 : r * r = dotProduct v v := Real.mul_self_sqrt hpos.le
      have : r⁻¹ * (r⁻¹ * dotProduct v v) = (r * r)⁻¹ * dotProduct v v := by ring
      rw [this, hr2, inv_mul_cancel₀ hpos.ne']
    have hle := minQuadForm_le_of_mem_unitSphere A hu
    have hquad : dotProduct u (A.mulVec u) = (dotProduct v v)⁻¹ * dotProduct v (A.mulVec v) := by
      dsimp only [u]
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hr2 : r * r = dotProduct v v := Real.mul_self_sqrt hpos.le
      calc r⁻¹ * (r⁻¹ * dotProduct v (A.mulVec v))
          = (r * r)⁻¹ * dotProduct v (A.mulVec v) := by ring
        _ = (dotProduct v v)⁻¹ * dotProduct v (A.mulVec v) := by rw [hr2]
    rw [hquad] at hle
    have := mul_le_mul_of_nonneg_left hle hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm] at this
    exact this

lemma minQuadForm_mono [Nonempty ι] {A B : Matrix ι ι ℝ}
    (h : ∀ v : ι → ℝ, dotProduct v (A.mulVec v) ≤ dotProduct v (B.mulVec v)) :
    minQuadForm A ≤ minQuadForm B := by
  obtain ⟨v, hv, hv_eq, _⟩ := exists_mem_unitSphere_minQuadForm B
  rw [← hv_eq]
  exact (minQuadForm_le_of_mem_unitSphere A hv).trans (h v)

lemma minQuadForm_nonneg [Nonempty ι] {A : Matrix ι ι ℝ}
    (h : ∀ v : ι → ℝ, 0 ≤ dotProduct v (A.mulVec v)) : 0 ≤ minQuadForm A := by
  obtain ⟨v, _, hv_eq, _⟩ := exists_mem_unitSphere_minQuadForm A
  rw [← hv_eq]; exact h v

lemma abs_minQuadForm_sub_le [Nonempty ι] (A B : Matrix ι ι ℝ) :
    |minQuadForm A - minQuadForm B| ≤ ∑ a : ι, ∑ b : ι, |A a b - B a b| := by
  have hdiff (v : ι → ℝ) (hv : v ∈ unitSphere ι) :
      |dotProduct v (A.mulVec v) - dotProduct v (B.mulVec v)| ≤
        ∑ a : ι, ∑ b : ι, |A a b - B a b| := by
    have hrew : dotProduct v (A.mulVec v) - dotProduct v (B.mulVec v) =
        ∑ a : ι, ∑ b : ι, v a * (A a b - B a b) * v b := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hrew]
    calc |∑ a : ι, ∑ b : ι, v a * (A a b - B a b) * v b|
        ≤ ∑ a : ι, |∑ b : ι, v a * (A a b - B a b) * v b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : ι, ∑ b : ι, |v a * (A a b - B a b) * v b| :=
          Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : ι, ∑ b : ι, |A a b - B a b| := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul, abs_mul]
          have ha := abs_coord_le_one_of_mem_unitSphere hv a
          have hb := abs_coord_le_one_of_mem_unitSphere hv b
          calc |v a| * |A a b - B a b| * |v b|
              ≤ 1 * |A a b - B a b| * 1 := by gcongr
            _ = |A a b - B a b| := by ring
  obtain ⟨vA, hvA, hvA_eq, _⟩ := exists_mem_unitSphere_minQuadForm A
  obtain ⟨vB, hvB, hvB_eq, _⟩ := exists_mem_unitSphere_minQuadForm B
  have h1 : minQuadForm A - minQuadForm B ≤ ∑ a : ι, ∑ b : ι, |A a b - B a b| := by
    have hle := minQuadForm_le_of_mem_unitSphere A hvB
    have hd := (abs_le.mp (hdiff vB hvB)).2
    linarith
  have h2 : minQuadForm B - minQuadForm A ≤ ∑ a : ι, ∑ b : ι, |A a b - B a b| := by
    have hle := minQuadForm_le_of_mem_unitSphere B hvA
    have hd := (abs_le.mp (hdiff vA hvA)).1
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma continuous_minQuadForm [Nonempty ι] : Continuous (minQuadForm (ι := ι)) := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := (Fintype.card ι : ℝ) ^ 2 + 1
  have hK : 0 < K := by positivity
  have hent (a b : ι) : ∀ᶠ B in 𝓝 A, |B a b - A a b| < ε / K := by
    have hc : Continuous (fun B : Matrix ι ι ℝ ↦ B a b) :=
      (continuous_apply b).comp (continuous_apply a)
    have ht := Metric.tendsto_nhds.mp ((hc.continuousAt (x := A)).tendsto) (ε / K) (div_pos hε hK)
    simpa only [Real.dist_eq] using ht
  have hall : ∀ᶠ B in 𝓝 A, ∀ a b : ι, |B a b - A a b| < ε / K :=
    Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦ hent a b
  filter_upwards [hall] with B hB
  rw [Real.dist_eq]
  have hsum : ∑ a : ι, ∑ b : ι, |B a b - A a b| ≤ (Fintype.card ι : ℝ) ^ 2 * (ε / K) := by
    calc ∑ a : ι, ∑ b : ι, |B a b - A a b|
        ≤ ∑ _a : ι, ∑ _b : ι, (ε / K) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ (hB a b).le
      _ = (Fintype.card ι : ℝ) ^ 2 * (ε / K) := by simp [sq, mul_assoc]
  have hlt : (Fintype.card ι : ℝ) ^ 2 * (ε / K) < ε := by
    have h2 : (Fintype.card ι : ℝ) ^ 2 * (ε / K) < K * (ε / K) := by
      gcongr; dsimp only [K]; linarith
    rwa [mul_div_cancel₀ _ hK.ne'] at h2
  exact lt_of_le_of_lt ((abs_minQuadForm_sub_le B A).trans hsum) hlt

lemma measurable_minQuadForm [Nonempty ι] : Measurable (minQuadForm (ι := ι)) :=
  continuous_minQuadForm.measurable

lemma posDef_of_minQuadForm_pos [Nonempty ι] {A : Matrix ι ι ℝ}
    (hsym : Aᵀ = A) (hpos : 0 < minQuadForm A) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; exact hsym
  · have hx_pos : 0 < dotProduct x x := by
      have hnn : 0 ≤ dotProduct x x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
      exact lt_of_le_of_ne hnn (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
    have hle := minQuadForm_mul_dotProduct_le A x
    simpa only [star_trivial] using lt_of_lt_of_le (mul_pos hpos hx_pos) hle

/-- Axis-aligned grid cell in `[-1, 1]^ι` of side length `1 / N`,
indexed by `g : ι → Fin (2 * N)`. -/
def gridCell (N : ℕ) (g : ι → Fin (2 * N)) : Set (ι → ℝ) :=
  {v : ι → ℝ | ∀ i : ι,
    -1 + (g i : ℝ) / (N : ℝ) ≤ v i ∧ v i ≤ -1 + ((g i : ℕ) + 1 : ℝ) / (N : ℝ)}

/-- Representative on `unitSphere ι` chosen from `unitSphere ι ∩ gridCell N g` when nonempty. -/
def gridRep [DecidableEq ι] (i₀ : ι) (N : ℕ) (g : ι → Fin (2 * N)) : ι → ℝ :=
  @dite _ ((unitSphere ι ∩ gridCell N g).Nonempty) (Classical.dec _)
    (fun h ↦ h.choose) (fun _ ↦ Pi.single i₀ 1)

lemma gridRep_mem_unitSphere [DecidableEq ι] (i₀ : ι) (N : ℕ) (g : ι → Fin (2 * N)) :
    gridRep i₀ N g ∈ unitSphere ι := by
  unfold gridRep
  split_ifs with h
  · exact h.choose_spec.1
  · simp [unitSphere, dotProduct, Pi.single_apply]

lemma exists_gridCell_of_mem_unitSphere {N : ℕ} (hN : 1 ≤ N) {v : ι → ℝ} (hv : v ∈ unitSphere ι) :
    ∃ g : ι → Fin (2 * N), v ∈ gridCell N g := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoord (i : ι) : ∃ k : Fin (2 * N),
      -1 + (k : ℝ) / (N : ℝ) ≤ v i ∧ v i ≤ -1 + ((k : ℕ) + 1 : ℝ) / (N : ℝ) := by
    have hvi : -1 ≤ v i ∧ v i ≤ 1 := abs_le.mp (abs_coord_le_one_of_mem_unitSphere hv i)
    let x : ℝ := (v i + 1) * (N : ℝ)
    have hx0 : 0 ≤ x := mul_nonneg (by linarith) hN_pos.le
    have hx_le : x ≤ (2 * N : ℕ) := by
      dsimp only [x]; push_cast; nlinarith
    let k_nat : ℕ := min (2 * N - 1) ⌊x⌋₊
    have hk_lt : k_nat < 2 * N := lt_of_le_of_lt (min_le_left _ _) (by omega)
    refine ⟨⟨k_nat, hk_lt⟩, ?_, ?_⟩
    · have hk_le_x : (k_nat : ℝ) ≤ x := by
        calc (k_nat : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast min_le_right _ _
          _ ≤ x := Nat.floor_le hx0
      have hdiv : (k_nat : ℝ) / (N : ℝ) ≤ v i + 1 :=
        (div_le_iff₀ hN_pos).mpr (by simpa only [x] using hk_le_x)
      linarith
    · have hx_le_k1 : x ≤ (k_nat : ℝ) + 1 := by
        by_cases hfl : ⌊x⌋₊ ≤ 2 * N - 1
        · have hk_eq : k_nat = ⌊x⌋₊ := min_eq_right hfl
          rw [hk_eq]
          exact (Nat.lt_floor_add_one x).le
        · have hk_eq : k_nat = 2 * N - 1 := min_eq_left (by omega)
          rw [hk_eq]
          have hcast : ((2 * N - 1 : ℕ) : ℝ) + 1 = ((2 * N : ℕ) : ℝ) := by
            have : (2 * N - 1) + 1 = 2 * N := by omega
            exact_mod_cast this
          rw [hcast]
          exact hx_le
      have hdiv : v i + 1 ≤ ((k_nat : ℝ) + 1) / (N : ℝ) :=
        (le_div_iff₀ hN_pos).mpr (by simpa only [x] using hx_le_k1)
      linarith
  choose g hg using hcoord
  exact ⟨g, hg⟩

lemma abs_sub_gridRep_le [DecidableEq ι] {i₀ : ι} {N : ℕ} {g : ι → Fin (2 * N)} {v : ι → ℝ}
    (hvS : v ∈ unitSphere ι) (hvC : v ∈ gridCell N g) (i : ι) :
    |v i - gridRep i₀ N g i| ≤ 1 / (N : ℝ) := by
  have hne : (unitSphere ι ∩ gridCell N g).Nonempty := ⟨v, hvS, hvC⟩
  have huC : gridRep i₀ N g ∈ gridCell N g := by
    simp only [gridRep, hne, ↓reduceDIte]
    exact hne.choose_spec.2
  have hv := hvC i
  have hu := huC i
  have hgap : (-1 + ((g i : ℕ) + 1 : ℝ) / (N : ℝ)) - (-1 + (g i : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := by
    ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma abs_quadForm_sub_le_of_entry_bound {A : Matrix ι ι ℝ} {Kmax η : ℝ}
    (hA : ∀ a b : ι, |A a b| ≤ Kmax) {v u : ι → ℝ}
    (hv : v ∈ unitSphere ι) (hu : u ∈ unitSphere ι)
    (hdiff : ∀ i : ι, |v i - u i| ≤ η) :
    |dotProduct v (A.mulVec v) - dotProduct u (A.mulVec u)| ≤
      2 * (Fintype.card ι : ℝ) ^ 2 * Kmax * η := by
  have hrew : dotProduct v (A.mulVec v) - dotProduct u (A.mulVec u) =
      ∑ a : ι, ∑ b : ι, (v a * v b - u a * u b) * A a b := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hrew]
  calc |∑ a : ι, ∑ b : ι, (v a * v b - u a * u b) * A a b|
      ≤ ∑ a : ι, |∑ b : ι, (v a * v b - u a * u b) * A a b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : ι, ∑ b : ι, |(v a * v b - u a * u b) * A a b| :=
        Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : ι, ∑ _b : ι, (2 * η) * Kmax := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        rw [abs_mul]
        have hfac : |v a * v b - u a * u b| ≤ 2 * η := by
          have hid : v a * v b - u a * u b = (v a - u a) * v b + u a * (v b - u b) := by ring
          rw [hid]
          calc |(v a - u a) * v b + u a * (v b - u b)|
              ≤ |(v a - u a) * v b| + |u a * (v b - u b)| := abs_add_le _ _
            _ = |v a - u a| * |v b| + |u a| * |v b - u b| := by rw [abs_mul, abs_mul]
            _ ≤ η * 1 + 1 * η := by
                have hvb := abs_coord_le_one_of_mem_unitSphere hv b
                have hua := abs_coord_le_one_of_mem_unitSphere hu a
                have h1 := mul_le_mul (hdiff a) hvb (abs_nonneg _) ((abs_nonneg _).trans (hdiff a))
                have h2 := mul_le_mul hua (hdiff b) (abs_nonneg _) zero_le_one
                linarith
            _ = 2 * η := by ring
        have hη0 : 0 ≤ 2 * η := by linarith [(abs_nonneg (v a - u a)).trans (hdiff a)]
        exact mul_le_mul hfac (hA a b) (abs_nonneg _) hη0
    _ = 2 * (Fintype.card ι : ℝ) ^ 2 * Kmax * η := by simp [sq]; ring

/-- Deterministic entrywise bound on `B.gramianMat t ω`. -/
lemma BoundaryLangevinDiffusion.exists_gramianMat_entry_bound [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ≥0) :
    ∃ Kmax : ℝ, 1 ≤ Kmax ∧ ∀ (ω : MultiWienerSpace κ) (a b : ι),
      |gramianMat B t ω a b| ≤ Kmax := by
  let Qsum : ℝ := ∑ c : ι, ∑ d : ι, |B.matQ c d|
  have hQsum : 0 ≤ Qsum :=
    Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun d _ ↦ abs_nonneg _
  let C : ℝ := Qsum * Real.exp (B.scale * B.γTilde * (t : ℝ))
  have hC : 0 ≤ C := mul_nonneg hQsum (Real.exp_pos _).le
  refine ⟨1 + C * (t : ℝ), by linarith [mul_nonneg hC t.coe_nonneg], fun ω a b ↦ ?_⟩
  rw [gramianMat_apply]
  have hpt (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 t) :
      ‖(invFlowMat B s ω * B.matQ * (invFlowMat B s ω)ᵀ) a b‖ ≤ C := by
    rw [Real.norm_eq_abs]
    have hrate : 0 ≤ B.scale * B.γTilde / 2 := by
      have := B.scale_pos; have := B.γTilde_pos; positivity
    have hΨ (p q : ι) : |invFlowMat B s ω p q| ≤ Real.exp ((B.scale * B.γTilde / 2) * (t : ℝ)) :=
      (abs_invFlowMat_le B s ω p q).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hrate))
    have hexp_mul :
        Real.exp ((B.scale * B.γTilde / 2) * (t : ℝ)) *
          Real.exp ((B.scale * B.γTilde / 2) * (t : ℝ)) =
        Real.exp (B.scale * B.γTilde * (t : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrew : (invFlowMat B s ω * B.matQ * (invFlowMat B s ω)ᵀ) a b =
        ∑ d : ι, ∑ c : ι, invFlowMat B s ω a c * B.matQ c d * invFlowMat B s ω b d := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [hrew]
    calc |∑ d : ι, ∑ c : ι, invFlowMat B s ω a c * B.matQ c d * invFlowMat B s ω b d|
        ≤ ∑ d : ι, |∑ c : ι, invFlowMat B s ω a c * B.matQ c d * invFlowMat B s ω b d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d : ι, ∑ c : ι, |invFlowMat B s ω a c * B.matQ c d * invFlowMat B s ω b d| :=
          Finset.sum_le_sum fun d _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d : ι, ∑ c : ι, |B.matQ c d| * Real.exp (B.scale * B.γTilde * (t : ℝ)) := by
          refine Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
          rw [abs_mul, abs_mul, ← hexp_mul]
          have h1 := hΨ a c
          have h2 := hΨ b d
          have hE := (Real.exp_pos ((B.scale * B.γTilde / 2) * (t : ℝ))).le
          have hmul : |invFlowMat B s ω a c| * |invFlowMat B s ω b d| ≤
              Real.exp ((B.scale * B.γTilde / 2) * (t : ℝ)) *
                Real.exp ((B.scale * B.γTilde / 2) * (t : ℝ)) :=
            mul_le_mul h1 h2 (abs_nonneg _) hE
          have := mul_le_mul_of_nonneg_left hmul (abs_nonneg (B.matQ c d))
          linarith
      _ = C := by
          rw [Finset.sum_comm]
          simp only [← Finset.sum_mul, C, Qsum]
  have hnorm := norm_setIntegral_le_of_norm_le_const (μ := nnvolume)
    (s := Set.Ioc 0 t) (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) hpt
  rw [Real.norm_eq_abs, Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, tsub_zero] at hnorm
  linarith

/-- Measurability of `ω ↦ B.gramianMat t ω`. -/
lemma BoundaryLangevinDiffusion.measurable_gramianMat [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ≥0) :
    Measurable (fun ω : MultiWienerSpace κ ↦ gramianMat B t ω) := by
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
  have hΨ_sm (p q : ι) :
      StronglyMeasurable (Function.uncurry fun s ω ↦ invFlowMat B s ω p q) :=
    (isStronglyPredictable_invFlowMat B p q).mono (multiWienerFiltration κ).predictable_le_prod
  have hent_sm : StronglyMeasurable
      (Function.uncurry fun s ω ↦ (invFlowMat B s ω * B.matQ * (invFlowMat B s ω)ᵀ) a b) := by
    have hrew : (Function.uncurry fun s ω ↦
          (invFlowMat B s ω * B.matQ * (invFlowMat B s ω)ᵀ) a b) =
        fun p : ℝ≥0 × MultiWienerSpace κ ↦
          ∑ d : ι, ∑ c : ι, invFlowMat B p.1 p.2 a c * B.matQ c d * invFlowMat B p.1 p.2 b d := by
      ext ⟨s, ω⟩
      simp only [Function.uncurry_apply_pair, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
    rw [hrew]
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun d _ ↦
      Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ ↦ ?_
    exact ((hΨ_sm a c).mul_const (B.matQ c d)).mul (hΨ_sm b d)
  have hsm : StronglyMeasurable (fun ω : MultiWienerSpace κ ↦ gramianMat B t ω a b) :=
    hent_sm.integral_prod_left (μ := nnvolume.restrict (Set.Ioc 0 t))
  exact hsm.measurable

/-- **Smallest-eigenvalue super-polynomial small-ball bound for `B.gramianMat t ω`**: via a finite
grid $\eta$-net on the unit sphere, for every `t > 0` there exist constants
`c_min, C_net, c_exp > 0` and `ε₀ ∈ (0, 1]` such that for all `ε ∈ (0, ε₀]`,
$\mathbb{P}(\lambda_{\min}(K_t) \le c_{\min} \varepsilon^{9^D}) \le
C_{\mathrm{net}} \varepsilon^{-D \cdot 9^D} \exp(-c_{\mathrm{exp}} / \varepsilon)$. -/
theorem BoundaryLangevinDiffusion.exists_gramian_minQuadForm_tail [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ≥0} (ht : 0 < t) :
    ∃ (c_min C_net c_exp ε₀ : ℝ),
      0 < c_min ∧ 0 < C_net ∧ 0 < c_exp ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        multiWienerMeasure κ {ω |
          minQuadForm (gramianMat B t ω) ≤ c_min * ε ^ (9 ^ Fintype.card ι)} ≤
        ENNReal.ofReal (C_net * ε⁻¹ ^ (Fintype.card ι * 9 ^ Fintype.card ι) *
          Real.exp (-(c_exp / ε))) := by
  have : Nonempty ι := ⟨B.iMinus⟩
  let D : ℕ := Fintype.card ι
  obtain ⟨c_t, C_dir, c_exp, ε₀, hc_t, hC_dir, hc_exp, hε₀, hε₀_le1, hdir⟩ :=
    exists_gramian_fixed_dir_tail B hA₀ hX ht
  obtain ⟨Kmax, hKmax1, hKmax⟩ := B.exists_gramianMat_entry_bound t
  have hKmax_pos : 0 < Kmax := lt_of_lt_of_le zero_lt_one hKmax1
  let c_min : ℝ := c_t / 2
  have hc_min : 0 < c_min := half_pos hc_t
  let A_N : ℝ := 2 * (4 * (D : ℝ) ^ 2 * Kmax / c_t + 2)
  have hA_N_pos : 0 < A_N := by dsimp only [A_N]; positivity
  let C_net : ℝ := A_N ^ D * C_dir
  have hC_net_pos : 0 < C_net := mul_pos (pow_pos hA_N_pos D) hC_dir
  refine ⟨c_min, C_net, c_exp, ε₀, hc_min, hC_net_pos, hc_exp, hε₀, hε₀_le1, ?_⟩
  intro ε hε_pos hε_le
  have hε1 : ε ≤ 1 := hε_le.trans hε₀_le1
  let δ : ℝ := c_min * ε ^ (9 ^ D)
  have hδ_pos : 0 < δ := mul_pos hc_min (pow_pos hε_pos _)
  let N : ℕ := Nat.ceil (2 * (D : ℝ) ^ 2 * Kmax / δ) + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hpert : 2 * (D : ℝ) ^ 2 * Kmax * (1 / (N : ℝ)) ≤ δ := by
    have hceil : 2 * (D : ℝ) ^ 2 * Kmax / δ ≤ (N : ℝ) := by
      have h1 : 2 * (D : ℝ) ^ 2 * Kmax / δ ≤ (Nat.ceil (2 * (D : ℝ) ^ 2 * Kmax / δ) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (2 * (D : ℝ) ^ 2 * Kmax / δ) : ℝ) ≤ (N : ℝ) := by
        dsimp only [N]; push_cast; linarith
      exact h1.trans h2
    have hmul := (div_le_iff₀ hδ_pos).mp hceil
    rw [mul_one_div]
    exact (div_le_iff₀ hN_pos).mpr (by linarith)
  have hsub : {ω | minQuadForm (gramianMat B t ω) ≤ δ} ⊆
      ⋃ g : ι → Fin (2 * N),
        {ω | dotProduct (gridRep B.iMinus N g)
            ((gramianMat B t ω).mulVec (gridRep B.iMinus N g)) ≤ c_t * ε ^ (9 ^ D)} := by
    intro ω hω
    obtain ⟨v₀, hv₀S, hv₀_eq, _⟩ := exists_mem_unitSphere_minQuadForm (gramianMat B t ω)
    obtain ⟨g, hv₀C⟩ := exists_gridCell_of_mem_unitSphere hN1 hv₀S
    refine Set.mem_iUnion.mpr ⟨g, ?_⟩
    let u := gridRep B.iMinus N g
    have huS : u ∈ unitSphere ι := gridRep_mem_unitSphere B.iMinus N g
    have hdiff := abs_quadForm_sub_le_of_entry_bound (hKmax ω) hv₀S huS
      (abs_sub_gridRep_le hv₀S hv₀C)
    have hu_le : dotProduct u ((gramianMat B t ω).mulVec u) ≤
        dotProduct v₀ ((gramianMat B t ω).mulVec v₀) + 2 * (D : ℝ) ^ 2 * Kmax * (1 / (N : ℝ)) := by
      have := (abs_le.mp hdiff).1; linarith
    have h2δ : 2 * δ = c_t * ε ^ (9 ^ D) := by dsimp only [δ, c_min]; ring
    have hω' : minQuadForm (gramianMat B t ω) ≤ δ := hω
    change dotProduct u ((gramianMat B t ω).mulVec u) ≤ c_t * ε ^ (9 ^ D)
    linarith [hu_le, hv₀_eq, hω', hpert, h2δ]
  have h2N_le : (2 * (N : ℝ)) ≤ A_N * ε⁻¹ ^ (9 ^ D) := by
    have hceil_lt : (Nat.ceil (2 * (D : ℝ) ^ 2 * Kmax / δ) : ℝ) <
        2 * (D : ℝ) ^ 2 * Kmax / δ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hN_le : (N : ℝ) ≤ 2 * (D : ℝ) ^ 2 * Kmax / δ + 2 := by
      dsimp only [N]; push_cast; linarith
    have hδ_inv : 2 * (D : ℝ) ^ 2 * Kmax / δ = (4 * (D : ℝ) ^ 2 * Kmax / c_t) * ε⁻¹ ^ (9 ^ D) := by
      dsimp only [δ, c_min]
      rw [inv_pow]
      field_simp [hc_t.ne', hε_pos.ne']
      ring
    have hone_le : 1 ≤ ε⁻¹ ^ (9 ^ D) :=
      one_le_pow₀ (one_le_inv₀ hε_pos |>.mpr hε1)
    have hN_le2 : (N : ℝ) ≤ (4 * (D : ℝ) ^ 2 * Kmax / c_t + 2) * ε⁻¹ ^ (9 ^ D) := by
      rw [hδ_inv] at hN_le
      nlinarith
    dsimp only [A_N]
    linarith
  have hcard_le : (Fintype.card (ι → Fin (2 * N)) : ℝ) ≤
      A_N ^ D * ε⁻¹ ^ (D * 9 ^ D) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    calc (2 * (N : ℝ)) ^ D
        ≤ (A_N * ε⁻¹ ^ (9 ^ D)) ^ D := pow_le_pow_left₀ (by positivity) h2N_le D
      _ = A_N ^ D * (ε⁻¹ ^ (9 ^ D)) ^ D := mul_pow _ _ _
      _ = A_N ^ D * ε⁻¹ ^ (D * 9 ^ D) := by rw [← pow_mul, mul_comm (9 ^ D) D]
  have hfinal_le : (Fintype.card (ι → Fin (2 * N)) : ℝ) * (C_dir * Real.exp (-(c_exp / ε))) ≤
      C_net * ε⁻¹ ^ (D * 9 ^ D) * Real.exp (-(c_exp / ε)) := by
    calc (Fintype.card (ι → Fin (2 * N)) : ℝ) * (C_dir * Real.exp (-(c_exp / ε)))
        ≤ (A_N ^ D * ε⁻¹ ^ (D * 9 ^ D)) * (C_dir * Real.exp (-(c_exp / ε))) :=
          mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hC_dir.le (Real.exp_pos _).le)
      _ = C_net * ε⁻¹ ^ (D * 9 ^ D) * Real.exp (-(c_exp / ε)) := by
          dsimp only [C_net]; ring
  calc multiWienerMeasure κ {ω | minQuadForm (gramianMat B t ω) ≤ δ}
      ≤ multiWienerMeasure κ (⋃ g : ι → Fin (2 * N),
          {ω | dotProduct (gridRep B.iMinus N g)
              ((gramianMat B t ω).mulVec (gridRep B.iMinus N g)) ≤ c_t * ε ^ (9 ^ D)}) :=
        measure_mono hsub
    _ ≤ ∑ g : ι → Fin (2 * N), multiWienerMeasure κ
          {ω | dotProduct (gridRep B.iMinus N g)
              ((gramianMat B t ω).mulVec (gridRep B.iMinus N g)) ≤ c_t * ε ^ (9 ^ D)} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _g : ι → Fin (2 * N), ENNReal.ofReal (C_dir * Real.exp (-(c_exp / ε))) :=
        Finset.sum_le_sum fun g _ ↦ hdir (gridRep B.iMinus N g)
          (gridRep_mem_unitSphere B.iMinus N g) ε hε_pos hε_le
    _ = ENNReal.ofReal ((Fintype.card (ι → Fin (2 * N)) : ℝ) *
          (C_dir * Real.exp (-(c_exp / ε)))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (C_net * ε⁻¹ ^ (D * 9 ^ D) * Real.exp (-(c_exp / ε))) :=
        ENNReal.ofReal_le_ofReal hfinal_le

private lemma exp_neg_le_factorial_div_pow (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ (Nat.factorial k : ℝ) / x ^ k := by
  have hsum := Real.sum_le_exp_of_nonneg hx.le (k + 1)
  have hterm : x ^ k / (Nat.factorial k : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), x ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ x ^ i / (Nat.factorial i : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg hx.le i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hle : x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x := hterm.trans hsum
  have hpos : 0 < x ^ k / (Nat.factorial k : ℝ) :=
    div_pos (pow_pos hx k) (Nat.cast_pos.mpr (Nat.factorial_pos k))
  rw [Real.exp_neg]
  calc (Real.exp x)⁻¹ ≤ (x ^ k / (Nat.factorial k : ℝ))⁻¹ := inv_anti₀ hpos hle
    _ = (Nat.factorial k : ℝ) / x ^ k := inv_div _ _

/-- Dyadic-shell polynomial tail decay for `minQuadForm (B.gramianMat t ω)` of any order `p : ℕ`. -/
lemma BoundaryLangevinDiffusion.exists_gramian_dyadic_tail [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ≥0} (ht : 0 < t) (p : ℕ) :
    ∃ (c_min r C_p : ℝ) (n₀ : ℕ),
      0 < c_min ∧ 2 ≤ r ∧ 0 < C_p ∧
      ∀ n : ℕ, n₀ ≤ n →
        multiWienerMeasure κ {ω | minQuadForm (gramianMat B t ω) ≤ c_min * r⁻¹ ^ n} ≤
        ENNReal.ofReal (C_p * (r⁻¹ ^ (p + 1)) ^ n) := by
  let D : ℕ := Fintype.card ι
  obtain ⟨c_min, C_net, c_exp, ε₀, hc_min, hC_net, hc_exp, hε₀, _, htail⟩ :=
    B.exists_gramian_minQuadForm_tail hA₀ hX ht
  let r : ℝ := (2 : ℝ) ^ (9 ^ D)
  have hr2 : 2 ≤ r := by
    have hpow : 1 ≤ 9 ^ D := Nat.one_le_pow D 9 (by decide)
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (9 ^ D) := pow_le_pow_right₀ (by norm_num) hpow
  have hr_pos : 0 < r := by linarith
  have htend : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp htend ε₀ hε₀)
  let k : ℕ := (p + 1 + D) * 9 ^ D
  let C_p : ℝ := C_net * ((Nat.factorial k : ℝ) / c_exp ^ k)
  have hC_p : 0 < C_p := by
    have hf : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    dsimp only [C_p]; positivity
  refine ⟨c_min, r, C_p, n₀, hc_min, hr2, hC_p, fun n hn ↦ ?_⟩
  let ε : ℝ := (2⁻¹ : ℝ) ^ n
  have hε_pos : 0 < ε := pow_pos (by norm_num) n
  have hε_le : ε ≤ ε₀ := by
    have hdist := hn₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hdist
    exact hdist.le
  have hε_pow : ε ^ (9 ^ D) = r⁻¹ ^ n := by
    dsimp only [ε, r]
    rw [← pow_mul, mul_comm, pow_mul, inv_pow]
  have h1 := htail ε hε_pos hε_le
  rw [hε_pow] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp := exp_neg_le_factorial_div_pow k (div_pos hc_exp hε_pos)
  have hexp2 : Real.exp (-(c_exp / ε)) ≤ ((Nat.factorial k : ℝ) / c_exp ^ k) * ε ^ k := by
    refine hexp.trans_eq ?_
    rw [div_pow, div_div_eq_mul_div, mul_div_right_comm]
  have hpow_cancel : ε⁻¹ ^ (D * 9 ^ D) * ε ^ k = (r⁻¹ ^ (p + 1)) ^ n := by
    have hk_split : k = D * 9 ^ D + (p + 1) * 9 ^ D := by dsimp only [k]; ring
    rw [hk_split, pow_add, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_pos hε_pos _).ne', one_mul]
    rw [mul_comm (p + 1) (9 ^ D), pow_mul, hε_pow, ← pow_mul, mul_comm n (p + 1), pow_mul]
  calc C_net * ε⁻¹ ^ (D * 9 ^ D) * Real.exp (-(c_exp / ε))
      ≤ C_net * ε⁻¹ ^ (D * 9 ^ D) * (((Nat.factorial k : ℝ) / c_exp ^ k) * ε ^ k) :=
        mul_le_mul_of_nonneg_left hexp2 (by positivity)
    _ = C_p * (ε⁻¹ ^ (D * 9 ^ D) * ε ^ k) := by dsimp only [C_p]; ring
    _ = C_p * (r⁻¹ ^ (p + 1)) ^ n := by rw [hpow_cancel]

/-- Almost sure strict positivity of the smallest eigenvalue of `B.gramianMat t ω` for `t > 0`. -/
theorem BoundaryLangevinDiffusion.ae_minQuadForm_gramianMat_pos [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), 0 < minQuadForm (gramianMat B t ω) := by
  obtain ⟨c_min, r, C_0, n₀, hc_min, hr2, hC_0, htail⟩ :=
    B.exists_gramian_dyadic_tail hA₀ hX ht 0
  have hr_inv_lt : r⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr (by linarith)))
  have hr_inv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr (by linarith)
  have hzero : multiWienerMeasure κ {ω | minQuadForm (gramianMat B t ω) ≤ 0} = 0 := by
    have hle_n (n : ℕ) :
        multiWienerMeasure κ {ω | minQuadForm (gramianMat B t ω) ≤ 0} ≤
          ENNReal.ofReal (C_0 * r⁻¹ ^ (n₀ + n)) := by
      have hsub : {ω | minQuadForm (gramianMat B t ω) ≤ 0} ⊆
          {ω | minQuadForm (gramianMat B t ω) ≤ c_min * r⁻¹ ^ (n₀ + n)} :=
        fun ω hω ↦ hω.trans (mul_nonneg hc_min.le (pow_nonneg hr_inv_nn _))
      have h1 := (measure_mono hsub).trans (htail (n₀ + n) (Nat.le_add_right n₀ n))
      simpa only [zero_add, pow_one] using h1
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C_0 * r⁻¹ ^ (n₀ + n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ C_0 * r⁻¹ ^ (n₀ + n)) atTop (𝓝 0) := by
        have hpow : Tendsto (fun n : ℕ ↦ r⁻¹ ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hr_inv_nn hr_inv_lt
        have hshift := hpow.comp (tendsto_add_atTop_nat n₀)
        simpa [Function.comp_def, add_comm] using hshift.const_mul C_0
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
    exact le_antisymm (ge_of_tendsto' htend hle_n) zero_le
  rw [ae_iff]
  simpa only [not_lt] using hzero

/-- **Finite negative moments of all orders for `minQuadForm (B.gramianMat t ω)`**: for every
`t > 0` and `p : ℕ`, `(minQuadForm (B.gramianMat t ω))⁻¹ ^ p` is integrable on
`MultiWienerSpace κ`. -/
theorem BoundaryLangevinDiffusion.integrable_inv_minQuadForm_gramianMat_pow
    [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ≥0} (ht : 0 < t) (p : ℕ) :
    Integrable (fun ω ↦ (minQuadForm (gramianMat B t ω))⁻¹ ^ p) (multiWienerMeasure κ) := by
  have : Nonempty ι := ⟨B.iMinus⟩
  let P := multiWienerMeasure κ
  let g : MultiWienerSpace κ → ℝ := fun ω ↦ (minQuadForm (gramianMat B t ω))⁻¹ ^ p
  have hmeas : Measurable g :=
    ((measurable_minQuadForm.comp (B.measurable_gramianMat t)).inv).pow_const p
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  obtain ⟨c_min, r, C_p, n₀, hc_min, hr2, hC_p, htail⟩ :=
    B.exists_gramian_dyadic_tail hA₀ hX ht p
  have hr_pos : 0 < r := by linarith
  have hr_inv_lt : r⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr (by linarith))
  have hr_inv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
  let δ : ℕ → ℝ := fun n ↦ c_min * r⁻¹ ^ n
  have hδ_pos (n : ℕ) : 0 < δ n := mul_pos hc_min (pow_pos (inv_pos.mpr hr_pos) n)
  let A₀ : Set (MultiWienerSpace κ) := {ω | δ n₀ < minQuadForm (gramianMat B t ω)}
  let A : ℕ → Set (MultiWienerSpace κ) := fun m ↦
    {ω | δ (n₀ + m + 1) < minQuadForm (gramianMat B t ω) ∧
      minQuadForm (gramianMat B t ω) ≤ δ (n₀ + m)}
  have hcov : ∀ᵐ ω ∂P, ω ∈ A₀ ∪ ⋃ m : ℕ, A m := by
    filter_upwards [B.ae_minQuadForm_gramianMat_pos hA₀ hX ht] with ω hpos
    by_cases h0 : δ n₀ < minQuadForm (gramianMat B t ω)
    · exact Or.inl h0
    · right
      have hle0 : minQuadForm (gramianMat B t ω) ≤ δ n₀ := le_of_not_gt h0
      have htend : Tendsto (fun m : ℕ ↦ δ (n₀ + m)) atTop (𝓝 0) := by
        have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr_inv_nn hr_inv_lt).comp
          (tendsto_add_atTop_nat n₀)
        simpa [δ, Function.comp_def, add_comm] using hpow.const_mul c_min
      have hex : ∃ m : ℕ, δ (n₀ + m) < minQuadForm (gramianMat B t ω) := by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend _ hpos
        refine ⟨N, ?_⟩
        have := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos _)] at this
        exact this
      let m₁ := Nat.find hex
      have hm₁_lt : δ (n₀ + m₁) < minQuadForm (gramianMat B t ω) := Nat.find_spec hex
      have hm₁_ne : m₁ ≠ 0 := by
        intro h0'; rw [h0', add_zero] at hm₁_lt; linarith
      obtain ⟨m, hm₁_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm₁_ne
      have hm_le : minQuadForm (gramianMat B t ω) ≤ δ (n₀ + m) := by
        have hlt : m < Nat.find hex := by
          change m < m₁
          omega
        exact le_of_not_gt (Nat.find_min hex hlt)
      rw [hm₁_eq] at hm₁_lt
      exact Set.mem_iUnion.mpr ⟨m, hm₁_lt, hm_le⟩
  have hIntA₀ : ∫⁻ ω in A₀, ‖g ω‖ₑ ∂P ≤ ENNReal.ofReal ((δ n₀)⁻¹ ^ p) := by
    calc ∫⁻ ω in A₀, ‖g ω‖ₑ ∂P
        ≤ ∫⁻ _ω in A₀, ENNReal.ofReal ((δ n₀)⁻¹ ^ p) ∂P := by
          refine setLIntegral_mono' (measurableSet_lt measurable_const
            (measurable_minQuadForm.comp (B.measurable_gramianMat t))) fun ω hω ↦ ?_
          have hpos : 0 < minQuadForm (gramianMat B t ω) := lt_trans (hδ_pos n₀) hω
          have hle : g ω ≤ (δ n₀)⁻¹ ^ p :=
            pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) (inv_anti₀ (hδ_pos n₀) hω.le) p
          rw [Real.eNorm_eq_ofReal (pow_nonneg (inv_nonneg.mpr hpos.le) p)]
          exact ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal ((δ n₀)⁻¹ ^ p) * P A₀ := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((δ n₀)⁻¹ ^ p) * 1 := by gcongr; exact prob_le_one
      _ = ENNReal.ofReal ((δ n₀)⁻¹ ^ p) := mul_one _
  let K : ℝ := (c_min⁻¹ * r) ^ p * C_p
  have hK_nn : 0 ≤ K := by positivity
  have hIntA (m : ℕ) : ∫⁻ ω in A m, ‖g ω‖ₑ ∂P ≤ ENNReal.ofReal (K * r⁻¹ ^ (n₀ + m)) := by
    have hAm_meas : MeasurableSet (A m) :=
      (measurableSet_lt measurable_const
        (measurable_minQuadForm.comp (B.measurable_gramianMat t))).inter
      (measurableSet_le (measurable_minQuadForm.comp (B.measurable_gramianMat t)) measurable_const)
    have hPm : P (A m) ≤ ENNReal.ofReal (C_p * (r⁻¹ ^ (p + 1)) ^ (n₀ + m)) :=
      (measure_mono (fun (ω : MultiWienerSpace κ) (hω : ω ∈ A m) ↦ hω.2)).trans
        (htail (n₀ + m) (Nat.le_add_right n₀ m))
    calc ∫⁻ ω in A m, ‖g ω‖ₑ ∂P
        ≤ ∫⁻ _ω in A m, ENNReal.ofReal ((δ (n₀ + m + 1))⁻¹ ^ p) ∂P := by
          refine setLIntegral_mono' hAm_meas fun ω hω ↦ ?_
          have hpos : 0 < minQuadForm (gramianMat B t ω) := lt_trans (hδ_pos _) hω.1
          have hle : g ω ≤ (δ (n₀ + m + 1))⁻¹ ^ p :=
            pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) (inv_anti₀ (hδ_pos _) hω.1.le) p
          rw [Real.eNorm_eq_ofReal (pow_nonneg (inv_nonneg.mpr hpos.le) p)]
          exact ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal ((δ (n₀ + m + 1))⁻¹ ^ p) * P (A m) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((δ (n₀ + m + 1))⁻¹ ^ p) *
            ENNReal.ofReal (C_p * (r⁻¹ ^ (p + 1)) ^ (n₀ + m)) :=
          by gcongr
      _ = ENNReal.ofReal ((δ (n₀ + m + 1))⁻¹ ^ p * (C_p * (r⁻¹ ^ (p + 1)) ^ (n₀ + m))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (K * r⁻¹ ^ (n₀ + m)) := by
          congr 1
          have hδ_inv : (δ (n₀ + m + 1))⁻¹ = c_min⁻¹ * r * r ^ (n₀ + m) := by
            dsimp only [δ]
            rw [mul_inv, inv_pow, inv_inv, pow_succ]
            ring
          rw [hδ_inv, mul_pow]
          have hcancel : (r ^ (n₀ + m)) ^ p * (r⁻¹ ^ (p + 1)) ^ (n₀ + m) = r⁻¹ ^ (n₀ + m) := by
            rw [← pow_mul, ← pow_mul, mul_comm (n₀ + m) p, pow_mul, pow_mul,
              ← mul_pow, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne',
              one_pow, one_mul]
          calc (c_min⁻¹ * r) ^ p * (r ^ (n₀ + m)) ^ p * (C_p * (r⁻¹ ^ (p + 1)) ^ (n₀ + m))
              = (c_min⁻¹ * r) ^ p * C_p * ((r ^ (n₀ + m)) ^ p * (r⁻¹ ^ (p + 1)) ^ (n₀ + m)) := by
                ring
            _ = K * r⁻¹ ^ (n₀ + m) := by rw [hcancel]
  have hsum_fin : (∑' m : ℕ, ENNReal.ofReal (K * r⁻¹ ^ (n₀ + m))) < ⊤ := by
    have hgeom : Summable (fun m : ℕ ↦ K * r⁻¹ ^ (n₀ + m)) := by
      have h1 := (summable_geometric_of_lt_one hr_inv_nn hr_inv_lt).mul_left (K * r⁻¹ ^ n₀)
      refine h1.congr fun m ↦ ?_
      rw [pow_add]; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg hK_nn (pow_nonneg hr_inv_nn _)) hgeom]
    exact ENNReal.ofReal_lt_top
  have htot : ∫⁻ ω, ‖g ω‖ₑ ∂P ≤
      ENNReal.ofReal ((δ n₀)⁻¹ ^ p) + ∑' m : ℕ, ENNReal.ofReal (K * r⁻¹ ^ (n₀ + m)) := by
    have hres : ∫⁻ ω, ‖g ω‖ₑ ∂P = ∫⁻ ω in A₀ ∪ ⋃ m : ℕ, A m, ‖g ω‖ₑ ∂P := by
      rw [Measure.restrict_eq_self_of_ae_mem hcov]
    rw [hres]
    calc ∫⁻ ω in A₀ ∪ ⋃ m : ℕ, A m, ‖g ω‖ₑ ∂P
        ≤ (∫⁻ ω in A₀, ‖g ω‖ₑ ∂P) + ∫⁻ ω in ⋃ m : ℕ, A m, ‖g ω‖ₑ ∂P :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal ((δ n₀)⁻¹ ^ p) + ∑' m : ℕ, ∫⁻ ω in A m, ‖g ω‖ₑ ∂P :=
          add_le_add hIntA₀ (lintegral_iUnion_le _ _)
      _ ≤ ENNReal.ofReal ((δ n₀)⁻¹ ^ p) + ∑' m : ℕ, ENNReal.ofReal (K * r⁻¹ ^ (n₀ + m)) :=
          add_le_add le_rfl (tsum_le_tsum hIntA)
  exact lt_of_le_of_lt htot (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hsum_fin⟩)

/-- **Uniform-in-time lower bound on `minQuadForm (B.covMat t ω)`**: for a.e. `ω`, simultaneously
for all `0 ≤ ε ≤ t ≤ T`,
$e^{-\alpha_{\mathrm{scale}} \tilde\gamma T} \lambda_{\min}(K_\varepsilon(\omega)) \le
\lambda_{\min}(C_t(\omega))$. -/
theorem BoundaryLangevinDiffusion.ae_forall_covMat_minQuadForm_ge [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ (ε t T : ℝ≥0), ε ≤ t → t ≤ T →
      Real.exp (-(B.scale * B.γTilde * (T : ℝ))) * minQuadForm (gramianMat B ε ω) ≤
        minQuadForm (covMat B t ω) := by
  have : Nonempty ι := ⟨B.iMinus⟩
  filter_upwards [ae_forall_flowMat_props B hA₀ hX] with ω hprops ε t T hεt htT
  have hcΨ : Continuous (fun s : ℝ≥0 ↦ invFlowMat B s ω) := hprops.2.1
  -- Step 1: monotonicity of Gramian quadratic form in time
  have hK_mono : minQuadForm (gramianMat B ε ω) ≤ minQuadForm (gramianMat B t ω) := by
    refine minQuadForm_mono fun v ↦ ?_
    rw [dotProduct_gramianMat_mulVec B hcΨ ε v, dotProduct_gramianMat_mulVec B hcΨ t v]
    have hcont_q : Continuous (fun s : ℝ≥0 ↦
        dotProduct ((invFlowMat B s ω)ᵀ.mulVec v)
          (B.matQ.mulVec ((invFlowMat B s ω)ᵀ.mulVec v))) := by
      have hent (a b : ι) : Continuous (fun s : ℝ≥0 ↦ invFlowMat B s ω a b) :=
        (continuous_apply b).comp ((continuous_apply a).comp hcΨ)
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      fun_prop
    refine setIntegral_mono_set (integrableOn_Ioc_nnvolume_of_continuous hcont_q t)
      (Eventually.of_forall fun s ↦ ?_)
      (Eventually.of_forall (Set.Ioc_subset_Ioc_right hεt))
    dsimp only [Pi.zero_apply]
    rw [B.dotProduct_matQ_mulVec]
    have h1 := B.scale_pos.le; have h2 := B.γTilde_pos.le
    have h3 := B.TMinus.coe_nonneg; have h4 := B.TPlus.coe_nonneg
    positivity
  have hKε_nn : 0 ≤ minQuadForm (gramianMat B ε ω) := by
    refine minQuadForm_nonneg fun v ↦ ?_
    rw [dotProduct_gramianMat_mulVec B hcΨ ε v]
    refine integral_nonneg fun s ↦ ?_
    rw [B.dotProduct_matQ_mulVec]
    have h1 := B.scale_pos.le; have h2 := B.γTilde_pos.le
    have h3 := B.TMinus.coe_nonneg; have h4 := B.TPlus.coe_nonneg
    positivity
  -- Step 2: lower bound on ‖(Φ_t ω)ᵀ v‖^2 for unit vectors v
  have hΨT_bound : ∀ u : ι → ℝ,
      dotProduct ((invFlowMat B t ω)ᵀ.mulVec u) ((invFlowMat B t ω)ᵀ.mulVec u) ≤
        Real.exp (B.scale * B.γTilde * (t : ℝ)) * dotProduct u u :=
    dotProduct_transpose_mulVec_le_of_mulVec_le (fun u ↦ (hprops.2.2.2.2.2.2 t u).2)
  have hΦT_lb (v : ι → ℝ) :
      Real.exp (-(B.scale * B.γTilde * (t : ℝ))) * dotProduct v v ≤
        dotProduct ((flowMat B t ω)ᵀ.mulVec v) ((flowMat B t ω)ᵀ.mulVec v) := by
    have hinv : (invFlowMat B t ω)ᵀ.mulVec ((flowMat B t ω)ᵀ.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, (hprops.2.2.2.2.1 t).2,
        Matrix.transpose_one, Matrix.one_mulVec]
    have hle := hΨT_bound ((flowMat B t ω)ᵀ.mulVec v)
    rw [hinv] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(B.scale * B.γTilde * (t : ℝ)))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  -- Step 3: combine for a minimizer v₀ of covMat t ω on unitSphere
  obtain ⟨v₀, hv₀S, hv₀_eq, _⟩ := exists_mem_unitSphere_minQuadForm (covMat B t ω)
  rw [← hv₀_eq]
  have hcov_quad : dotProduct v₀ ((covMat B t ω).mulVec v₀) =
      dotProduct ((flowMat B t ω)ᵀ.mulVec v₀)
        ((gramianMat B t ω).mulVec ((flowMat B t ω)ᵀ.mulVec v₀)) := by
    rw [covMat_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
  rw [hcov_quad]
  have hstep1 := minQuadForm_mul_dotProduct_le (gramianMat B t ω) ((flowMat B t ω)ᵀ.mulVec v₀)
  have hΦT_v0 : Real.exp (-(B.scale * B.γTilde * (T : ℝ))) ≤
      dotProduct ((flowMat B t ω)ᵀ.mulVec v₀) ((flowMat B t ω)ᵀ.mulVec v₀) := by
    have h1 := hΦT_lb v₀
    rw [hv₀S, mul_one] at h1
    have hrate : 0 ≤ B.scale * B.γTilde := mul_nonneg B.scale_pos.le B.γTilde_pos.le
    have h2 : Real.exp (-(B.scale * B.γTilde * (T : ℝ))) ≤
        Real.exp (-(B.scale * B.γTilde * (t : ℝ))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htT) hrate))
    exact h2.trans h1
  calc Real.exp (-(B.scale * B.γTilde * (T : ℝ))) * minQuadForm (gramianMat B ε ω)
      ≤ Real.exp (-(B.scale * B.γTilde * (T : ℝ))) * minQuadForm (gramianMat B t ω) :=
        mul_le_mul_of_nonneg_left hK_mono (Real.exp_pos _).le
    _ = minQuadForm (gramianMat B t ω) * Real.exp (-(B.scale * B.γTilde * (T : ℝ))) := mul_comm _ _
    _ ≤ minQuadForm (gramianMat B t ω) *
          dotProduct ((flowMat B t ω)ᵀ.mulVec v₀) ((flowMat B t ω)ᵀ.mulVec v₀) :=
        mul_le_mul_of_nonneg_left hΦT_v0 (hKε_nn.trans hK_mono)
    _ ≤ dotProduct ((flowMat B t ω)ᵀ.mulVec v₀)
          ((gramianMat B t ω).mulVec ((flowMat B t ω)ᵀ.mulVec v₀)) := hstep1

/-- **Simultaneous almost sure positive definiteness of `B.covMat t ω` for all `t > 0`**: under
parabolic hypoellipticity, for a.e. `ω`, `B.covMat t ω` is positive definite simultaneously for
every strictly positive time `t : ℝ≥0`. -/
theorem BoundaryLangevinDiffusion.ae_forall_covMat_posDef [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0, 0 < t → (covMat B t ω).PosDef := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have hrat : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ n : ℕ,
      0 < minQuadForm (gramianMat B ((1 : ℝ≥0) / ((n : ℝ≥0) + 1)) ω) := by
    rw [ae_all_iff]
    intro n
    exact B.ae_minQuadForm_gramianMat_pos hA₀ hX (div_pos one_pos (by positivity))
  filter_upwards [B.ae_forall_covMat_minQuadForm_ge hA₀ hX, hrat] with ω hlb hrat t ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr ht)
  let ε : ℝ≥0 := (1 : ℝ≥0) / ((n : ℝ≥0) + 1)
  have hε_le : ε ≤ t := by
    rw [← NNReal.coe_le_coe]
    have hcoe : (ε : ℝ) = 1 / ((n : ℝ) + 1) := by simp [ε]
    rw [hcoe]; exact hn.le
  have hpos : 0 < minQuadForm (covMat B t ω) :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hrat n)) (hlb ε t t hε_le le_rfl)
  exact posDef_of_minQuadForm_pos (covMat_transpose B t ω) hpos

/-- Finite negative moments of all orders for `minQuadForm (B.covMat t ω)` at any `t > 0`. -/
theorem BoundaryLangevinDiffusion.integrable_inv_minQuadForm_covMat_pow
    [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {t : ℝ≥0} (ht : 0 < t) (p : ℕ) :
    Integrable (fun ω ↦ (minQuadForm (covMat B t ω))⁻¹ ^ p) (multiWienerMeasure κ) := by
  have : Nonempty ι := ⟨B.iMinus⟩
  have hmeas_Φ : Measurable (fun ω : MultiWienerSpace κ ↦ flowMat B t ω) := by
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
    exact (((isStronglyPredictable_flowMat B a b).stronglyAdapted t).mono
      ((multiWienerFiltration κ).le t)).measurable
  have hmeas_cov : Measurable (fun ω : MultiWienerSpace κ ↦ covMat B t ω) := by
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
    have hrew : (fun ω : MultiWienerSpace κ ↦ covMat B t ω a b) =
        fun ω ↦ ∑ d : ι, ∑ c : ι, flowMat B t ω a c * gramianMat B t ω c d * flowMat B t ω b d :=
      funext fun ω ↦ by
        simp only [covMat_def, Matrix.mul_apply,
          Matrix.transpose_apply, Finset.sum_mul]
    rw [hrew]
    refine Finset.measurable_sum Finset.univ fun d _ ↦
      Finset.measurable_sum Finset.univ fun c _ ↦ ?_
    exact (((measurable_pi_apply c).comp ((measurable_pi_apply a).comp hmeas_Φ)).mul
      ((measurable_pi_apply d).comp ((measurable_pi_apply c).comp (B.measurable_gramianMat t)))).mul
      ((measurable_pi_apply d).comp ((measurable_pi_apply b).comp hmeas_Φ))
  have hdom : Integrable (fun ω ↦
      (Real.exp (B.scale * B.γTilde * (t : ℝ))) ^ p *
        (minQuadForm (gramianMat B t ω))⁻¹ ^ p) (multiWienerMeasure κ) :=
    (B.integrable_inv_minQuadForm_gramianMat_pow hA₀ hX ht p).const_mul _
  refine hdom.mono'
    ((measurable_minQuadForm.comp hmeas_cov).inv.pow_const p).aestronglyMeasurable ?_
  filter_upwards [B.ae_forall_covMat_minQuadForm_ge hA₀ hX,
    B.ae_minQuadForm_gramianMat_pos hA₀ hX ht] with ω hlb hKpos
  have hCpos : 0 < minQuadForm (covMat B t ω) :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hKpos) (hlb t t t le_rfl le_rfl)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hCpos.le) p)]
  have hinv : (minQuadForm (covMat B t ω))⁻¹ ≤
      Real.exp (B.scale * B.γTilde * (t : ℝ)) * (minQuadForm (gramianMat B t ω))⁻¹ := by
    have h1 := inv_anti₀ (mul_pos (Real.exp_pos _) hKpos) (hlb t t t le_rfl le_rfl)
    rw [mul_inv, ← Real.exp_neg, neg_neg] at h1
    exact h1
  calc (minQuadForm (covMat B t ω))⁻¹ ^ p
      ≤ (Real.exp (B.scale * B.γTilde * (t : ℝ)) * (minQuadForm (gramianMat B t ω))⁻¹) ^ p :=
        pow_le_pow_left₀ (inv_nonneg.mpr hCpos.le) hinv p
    _ = (Real.exp (B.scale * B.γTilde * (t : ℝ))) ^ p *
          (minQuadForm (gramianMat B t ω))⁻¹ ^ p := mul_pow _ _ _

end GramianAndCovMoments

end ProbabilityTheory

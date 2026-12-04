module

public import PaperLib.Topology.Coarse.GeometricallySlowlyOscillating
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quasi-Geodesic Boundaries of Products and the Euclidean Plane

This module proves that the quasi-geodesic boundary of the product of two unbounded proper
integrally quasi-geodesic metric spaces is a single point, and specializes this result to $L^p$
products and the Euclidean plane $\mathbb{R}^2$.
-/

public section

open Filter Function Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

universe u v

namespace Metric

/-! ### Private metric, product, and concatenation helpers -/

section Helpers

private lemma abs_cast_sub_eq {a b : ℕ} (hab : a ≤ b) :
    |(a : ℝ) - (b : ℝ)| = (b : ℝ) - (a : ℝ) := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab))]

private lemma dist_withLp_one_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (u v : WithLp 1 (X × Y)) : dist u v = dist u.fst v.fst + dist u.snd v.snd := by
  rw [WithLp.prod_dist_eq_add (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]; simp

private lemma withLp_prod_ext {p : ℝ≥0∞} {X Y : Type*} {a b : WithLp p (X × Y)}
    (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  (WithLp.equiv p (X × Y)).injective (Prod.ext h1 h2)

private lemma properSpace_withLp_prod_aux (p : ℝ≥0∞) [Fact (1 ≤ p)] {X Y : Type*}
    [PseudoMetricSpace X] [ProperSpace X] [PseudoMetricSpace Y] [ProperSpace Y] :
    ProperSpace (WithLp p (X × Y)) :=
  (WithLp.prod_lipschitzWith_ofLp p X Y).properSpace (WithLp.homeomorphProd p X Y).isProperMap

private lemma nonempty_of_not_isBounded {X : Type*} [PseudoMetricSpace X]
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set X)) : Nonempty X := by
  by_contra hEmpty
  have huniv : (Set.univ : Set X) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x _ ↦ hEmpty ⟨x⟩
  exact hunb (huniv ▸ Bornology.isBounded_empty)

private lemma not_isBounded_withLp_one_prod {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (hXb : ¬ Bornology.IsBounded (Set.univ : Set X)) [Nonempty Y] :
    ¬ Bornology.IsBounded (Set.univ : Set (WithLp 1 (X × Y))) := by
  intro hbdd
  obtain ⟨x₀⟩ := nonempty_of_not_isBounded hXb; obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (WithLp.toLp 1 (x₀, y₀))).mp hbdd
  refine hXb ((Metric.isBounded_iff_subset_closedBall x₀).mpr ⟨R, fun x _ ↦ ?_⟩)
  have hmem := Metric.mem_closedBall.mp (hR (Set.mem_univ (WithLp.toLp 1 (x, y₀))))
  rw [dist_withLp_one_eq] at hmem
  simpa [Metric.mem_closedBall, dist_self] using hmem

private lemma isIntegralQuasiGeodesicSeg_concat_L {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {q Q : ℝ} {n₁ n₂ : ℕ} {g₁ : ℕ → X} {g₂ : ℕ → Y} {x₀ x : X} {y₀ y : Y}
    (hg₁ : IsIntegralQuasiGeodesicSeg q Q n₁ g₁) (hg₁1 : g₁ 1 = x₀) (hg₁n : g₁ n₁ = x)
    (hg₂ : IsIntegralQuasiGeodesicSeg q Q n₂ g₂) (hg₂1 : g₂ 1 = y₀) (hg₂n : g₂ n₂ = y) :
    let h : ℕ → WithLp 1 (X × Y) := fun i ↦
      if i ≤ n₁ then WithLp.toLp 1 (g₁ i, y₀) else WithLp.toLp 1 (x, g₂ (i - n₁ + 1))
    IsIntegralQuasiGeodesicSeg q (2 * Q) (n₁ + n₂ - 1) h ∧
      h 1 = WithLp.toLp 1 (x₀, y₀) ∧ h (n₁ + n₂ - 1) = WithLp.toLp 1 (x, y) := by
  intro h
  have hn₁ := hg₁.one_le_len; have hn₂ := hg₂.one_le_len; have hQ0 := hg₁.nonneg
  have hpair : ∀ {i j : ℕ}, i ∈ Icc 1 (n₁ + n₂ - 1) → j ∈ Icc 1 (n₁ + n₂ - 1) → i ≤ j →
      q⁻¹ * |(i : ℝ) - (j : ℝ)| - 2 * Q ≤ dist (h i) (h j) ∧
        dist (h i) (h j) ≤ q * |(i : ℝ) - (j : ℝ)| + 2 * Q := fun {i j} hi hj hij ↦ by
    rw [abs_cast_sub_eq hij, dist_withLp_one_eq]
    by_cases hjn : j ≤ n₁
    · have hin := hij.trans hjn
      simp only [h, hin, hjn, ↓reduceIte, WithLp.toLp_fst, WithLp.toLp_snd, dist_self, add_zero]
      have hsub := hg₁.mono le_rfl (by linarith : Q ≤ 2 * Q); rw [← abs_cast_sub_eq hij]
      exact ⟨hsub.le_dist hi.1 hin hj.1 hjn, hsub.dist_le hi.1 hin hj.1 hjn⟩
    · by_cases hin : n₁ ≤ i
      · have hfi : (h i).fst = x := by
          dsimp only [h]; split_ifs; exacts [by simp [show i = n₁ by omega, hg₁n], rfl]
        have hsi : (h i).snd = g₂ (i - n₁ + 1) := by
          dsimp only [h]; split_ifs; exacts [by simp [show i = n₁ by omega, hg₂1], rfl]
        rw [hfi, hsi, show (h j).fst = x by simp [h, hjn],
          show (h j).snd = g₂ (j - n₁ + 1) by simp [h, hjn], dist_self, zero_add]
        have hi2 := hi.2; have hj2 := hj.2
        have hsub := hg₂.mono le_rfl (by linarith : Q ≤ 2 * Q)
        have hd_eq : |((i - n₁ + 1 : ℕ) : ℝ) - ((j - n₁ + 1 : ℕ) : ℝ)| = (j : ℝ) - (i : ℝ) := by
          rw [abs_cast_sub_eq (by omega)]
          simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hin, Nat.cast_sub (hin.trans hij)]
          ring
        rw [← hd_eq]
        exact ⟨hsub.le_dist (by omega) (by omega) (by omega) (by omega),
          hsub.dist_le (by omega) (by omega) (by omega) (by omega)⟩
      · have hin_le : i ≤ n₁ := by omega
        have hj2 := hj.2
        rw [show (h i).fst = g₁ i by simp [h, hin_le], show (h i).snd = g₂ 1 by simp [h, hin_le,
          hg₂1], show (h j).fst = g₁ n₁ by simp [h, hjn, hg₁n],
          show (h j).snd = g₂ (j - n₁ + 1) by simp [h, hjn]]
        have h1_lo := hg₁.le_dist hi.1 hin_le hn₁ le_rfl
        have h1_hi := hg₁.dist_le hi.1 hin_le hn₁ le_rfl
        have h2_lo := hg₂.le_dist le_rfl hn₂ (by omega) (by omega : j - n₁ + 1 ≤ n₂)
        have h2_hi := hg₂.dist_le le_rfl hn₂ (by omega) (by omega : j - n₁ + 1 ≤ n₂)
        rw [abs_cast_sub_eq hin_le] at h1_lo h1_hi
        rw [abs_cast_sub_eq (by omega : 1 ≤ j - n₁ + 1), Nat.cast_one, Nat.cast_add,
          Nat.cast_one, Nat.cast_sub (by omega : n₁ ≤ j)] at h2_lo h2_hi
        rw [show (j : ℝ) - (i : ℝ) = ((n₁ : ℝ) - (i : ℝ)) + ((j : ℝ) - (n₁ : ℝ)) by ring]
        exact ⟨by linarith, by linarith⟩
  refine ⟨?_, by apply withLp_prod_ext <;> simp [h, hn₁, hg₁1], ?_⟩
  · rw [isIntegralQuasiGeodesicSeg_iff, isIntegralQuasiGeodesicOn_iff]
    refine ⟨by omega, hg₁.one_le, by positivity, fun i hi j hj ↦ ?_⟩
    rcases le_total i j with hij | hji
    · exact hpair hi hj hij
    · rw [dist_comm, abs_sub_comm]; exact hpair hj hi hji
  · by_cases hn₂1 : n₂ = 1
    · have hy0 : y₀ = y := hg₂1.symm.trans (hn₂1 ▸ hg₂n)
      rw [show n₁ + n₂ - 1 = n₁ by omega]; apply withLp_prod_ext <;> simp [h, hg₁n, hy0]
    · have hgt : ¬ n₁ + n₂ - 1 ≤ n₁ := by omega
      apply withLp_prod_ext <;> simp [h, hgt, show n₁ + n₂ - 1 - n₁ + 1 = n₂ by omega, hg₂n]

private lemma isIntegrallyQuasiGeodesic_real : IsIntegrallyQuasiGeodesic ℝ := by
  rw [isIntegrallyQuasiGeodesic_iff]
  refine ⟨1, 1, isIntegrallyQuasiGeodesicWith_iff.mpr ⟨le_rfl, zero_le_one, fun x y ↦ ?_⟩⟩
  rcases eq_or_ne x y with rfl | hxy
  · refine ⟨1, fun _ ↦ x, ?_, rfl, rfl⟩
    rw [isIntegralQuasiGeodesicSeg_iff, isIntegralQuasiGeodesicOn_iff]
    exact ⟨le_rfl, le_rfl, zero_le_one, fun i hi j hj ↦ by
      obtain rfl : i = 1 := le_antisymm hi.2 hi.1
      obtain rfl : j = 1 := le_antisymm hj.2 hj.1; simp⟩
  · let m : ℕ := Nat.ceil |y - x|
    have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hxy.symm))
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    let s : ℝ := (y - x) / (m : ℝ)
    have hs_abs : |s| ≤ 1 := by
      rw [abs_div, abs_of_pos hm_pos_r, div_le_one hm_pos_r]; exact Nat.le_ceil _
    let g : ℕ → ℝ := fun i ↦ x + ((i : ℝ) - 1) * s
    refine ⟨m + 1, g, ?_, by simp [g], ?_⟩
    · rw [isIntegralQuasiGeodesicSeg_iff, isIntegralQuasiGeodesicOn_iff]
      refine ⟨by omega, le_rfl, zero_le_one, fun i hi j hj ↦ ?_⟩
      have hpair : ∀ {a b : ℕ}, a ∈ Icc 1 (m + 1) → b ∈ Icc 1 (m + 1) → a ≤ b →
          1⁻¹ * |(a : ℝ) - (b : ℝ)| - 1 ≤ dist (g a) (g b) ∧
            dist (g a) (g b) ≤ 1 * |(a : ℝ) - (b : ℝ)| + 1 := fun {a b} ha hb hab ↦ by
        rw [abs_cast_sub_eq hab, Real.dist_eq, inv_one, one_mul,
          show g a - g b = -(((b : ℝ) - (a : ℝ)) * s) by dsimp [g]; ring, abs_neg, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab))]
        have hba_le : (b : ℝ) - (a : ℝ) ≤ (m : ℝ) := by
          have := ha.1; have := hb.2; rw [← Nat.cast_sub hab]; exact_mod_cast (by omega : b - a ≤ m)
        have h1 : ((b : ℝ) - (a : ℝ)) * |s| ≤ (b : ℝ) - (a : ℝ) :=
          mul_le_of_le_one_right (sub_nonneg.mpr (Nat.cast_le.mpr hab)) hs_abs
        have h2 : ((b : ℝ) - (a : ℝ)) * (1 - |s|) ≤ (m : ℝ) * (1 - |s|) :=
          mul_le_mul_of_nonneg_right hba_le (sub_nonneg.mpr hs_abs)
        have h3 : (m : ℝ) * (1 - |s|) ≤ 1 := by
          rw [mul_sub, mul_one, abs_div, abs_of_pos hm_pos_r, mul_div_cancel₀ _ hm_pos_r.ne']
          linarith [Nat.ceil_lt_add_one (abs_nonneg (y - x))]
        exact ⟨by linarith, by linarith⟩
      rcases le_total i j with hij | hji
      · exact hpair hi hj hij
      · rw [dist_comm, abs_sub_comm]; exact hpair hj hi hji
    · dsimp [g]; rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
        mul_div_cancel₀ _ hm_pos_r.ne']; ring

private lemma not_isBounded_real : ¬ Bornology.IsBounded (Set.univ : Set ℝ) := by
  intro hbdd; obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbdd
  have hmem := Metric.mem_closedBall.mp (hR (Set.mem_univ (|R| + 1)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem; linarith [le_abs_self R]

end Helpers

/-! ### 1. Existence of integral quasi-geodesic rays -/

section RayExistence

/-- Every proper unbounded `(k, k)`-integrally quasi-geodesic metric space admits an integral
`(k + 2, k + 2)`-quasi-geodesic ray starting at any prescribed basepoint `x₀`. -/
theorem exists_isIntegralQuasiGeodesicRay_of_isIntegrallyQuasiGeodesicWith
    {X : Type*} [MetricSpace X] [ProperSpace X]
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set X))
    {k : ℝ} (hX : IsIntegrallyQuasiGeodesicWith k k X) (x₀ : X) :
    ∃ g : ℕ → X, IsIntegralQuasiGeodesicRay (k + 2) (k + 2) g ∧ g 1 = x₀ := by
  classical
  have hex : ∀ n : ℕ, ∃ x : X, (n : ℝ) < dist x₀ x := fun n ↦ by
    by_contra! hle
    exact hunb ((Metric.isBounded_iff_subset_closedBall x₀).mpr ⟨n, fun x _ ↦
      Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hle x)⟩)
  let x : ℕ → X := fun n ↦ Classical.choose (hex n)
  have hx_dist : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop := tendsto_atTop_atTop.mpr fun R ↦
    let ⟨N, hN⟩ := exists_nat_ge R
    ⟨N, fun n hn ↦ hN.trans ((Nat.cast_le.mpr hn).trans (Classical.choose_spec (hex n)).le)⟩
  let seg := fun n : ℕ ↦ hX.exists_seg x₀ (x n)
  have hcov : ∀ S : Set X, Bornology.IsBounded S →
      ∃ 𝒰 : Finset (Set X), S ⊆ ⋃ U ∈ 𝒰, U ∧ ∀ U ∈ 𝒰, ∀ u ∈ U, ∀ v ∈ U, dist u v < 1 :=
    fun _ hS ↦ exists_finset_cover_lt_of_properSpace zero_lt_one hS
  obtain ⟨g, _, _, _, hg1, hray, _⟩ := sequenceVsRayLemma_eq hcov hx_dist
    (fun n ↦ (seg n).choose_spec.choose_spec.1) (fun n ↦ (seg n).choose_spec.choose_spec.2.1)
    (fun n ↦ (seg n).choose_spec.choose_spec.2.2)
  exact ⟨g, hray.mono (by linarith) (by linarith), hg1⟩

/-- Every proper unbounded integrally quasi-geodesic metric space admits an integral
`(k, k)`-quasi-geodesic ray starting at any prescribed basepoint `x₀`. -/
theorem exists_isIntegralQuasiGeodesicRay
    {X : Type*} [MetricSpace X] [ProperSpace X]
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set X))
    (hX : IsIntegrallyQuasiGeodesic X) (x₀ : X) :
    ∃ (k : ℝ) (g : ℕ → X), IsIntegralQuasiGeodesicRay k k g ∧ g 1 = x₀ := by
  obtain ⟨q, Q, hqQ⟩ := isIntegrallyQuasiGeodesic_iff.mp hX
  obtain ⟨g, hg, hg1⟩ := exists_isIntegralQuasiGeodesicRay_of_isIntegrallyQuasiGeodesicWith
    hunb (hqQ.mono (le_max_left q Q) (le_max_right q Q)) x₀
  exact ⟨max q Q + 2, g, hg, hg1⟩

/-- Every proper unbounded integrally quasi-geodesic metric space has nonempty quasi-geodesic
boundary. -/
theorem nonempty_quasiGeodesicBoundary_of_not_isBounded
    {X : Type u} [MetricSpace X] [ProperSpace X]
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set X))
    (hX : IsIntegrallyQuasiGeodesic X) :
    Nonempty (quasiGeodesicBoundary X) := by
  obtain ⟨x₀⟩ := nonempty_of_not_isBounded hunb
  obtain ⟨_, g, hg, _⟩ := exists_isIntegralQuasiGeodesicRay hunb hX x₀
  exact ⟨⟨qgRayLimit hg, qgRayLimit_mem_quasiGeodesicBoundary hg⟩⟩

end RayExistence

/-! ### 2. Quadrant `PosInt × PosInt` cone coverage and boundary triviality -/

section PosIntQuadrant

/-- The discrete metric space `{n : ℤ // 1 ≤ n}` of positive integers. -/
abbrev PosInt : Type := {n : ℤ // 1 ≤ n}

private lemma properSpace_posInt : ProperSpace PosInt :=
  ProperSpace.of_isClosed (isClosed_discrete {n : ℤ | 1 ≤ n})

/-- The canonical horizontal ray `i ↦ (max 1 i, 1)` in `WithLp 1 (PosInt × PosInt)`. -/
def posIntRay (i : ℕ) : WithLp 1 (PosInt × PosInt) :=
  WithLp.toLp 1 (⟨max 1 (i : ℤ), le_max_left 1 _⟩, ⟨1, le_rfl⟩)

theorem posIntRay_def (i : ℕ) :
    posIntRay i = WithLp.toLp 1 (⟨max 1 (i : ℤ), le_max_left 1 _⟩, ⟨1, le_rfl⟩) := by
  rfl

@[simp, grind =]
theorem posIntRay_apply (i : ℕ) :
    posIntRay i = WithLp.toLp 1 (⟨max 1 (i : ℤ), le_max_left 1 _⟩, ⟨1, le_rfl⟩) := by
  rfl

/-- `Metric.posIntRay` is an integral `(1, 0)`-quasi-geodesic ray. -/
theorem isIntegralQuasiGeodesicRay_posIntRay : IsIntegralQuasiGeodesicRay 1 0 posIntRay := by
  rw [isIntegralQuasiGeodesicRay_iff, isIntegralQuasiGeodesicOn_iff]
  refine ⟨le_rfl, le_rfl, fun i hi j hj ↦ ?_⟩
  have hi1 : (1 : ℤ) ≤ i := by exact_mod_cast hi
  have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast hj
  rw [dist_withLp_one_eq]
  simp only [posIntRay_apply, WithLp.toLp_fst, WithLp.toLp_snd, dist_self, add_zero,
    Subtype.dist_eq, Int.dist_eq, max_eq_right hi1, max_eq_right hj1, Int.cast_natCast,
    inv_one, one_mul, sub_zero, add_zero]
  exact ⟨le_rfl, le_rfl⟩

private lemma posInt_dist_eq (u v : PosInt) :
    dist u v = |(u.1 : ℝ) - (v.1 : ℝ)| := by
  rw [Subtype.dist_eq, Int.dist_eq]

private lemma isIntegralQuasiGeodesicSeg_posInt {n : ℕ} (hn : 1 ≤ n) :
    let seg : ℕ → PosInt := fun i ↦ ⟨max 1 (i : ℤ), le_max_left 1 _⟩
    IsIntegralQuasiGeodesicSeg 1 0 n seg ∧ seg 1 = ⟨1, le_rfl⟩ ∧
      seg n = ⟨(n : ℤ), by exact_mod_cast hn⟩ := by
  intro seg
  refine ⟨?_, by apply Subtype.ext; simp [seg], by
    apply Subtype.ext; simp [seg, max_eq_right (by exact_mod_cast hn : (1 : ℤ) ≤ n)]⟩
  rw [isIntegralQuasiGeodesicSeg_iff, isIntegralQuasiGeodesicOn_iff]
  refine ⟨hn, le_rfl, le_rfl, fun i hi j hj ↦ ?_⟩
  have hi1 : (1 : ℤ) ≤ i := by exact_mod_cast hi.1
  have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast hj.1
  simp only [seg, posInt_dist_eq, max_eq_right hi1, max_eq_right hj1, Int.cast_natCast,
    inv_one, one_mul, sub_zero, add_zero]
  exact ⟨le_rfl, le_rfl⟩

private lemma mem_qgCone_posIntRay_of_le_fst {m : ℕ} (hm : 1 ≤ m) {x y : PosInt}
    (hx : (m : ℤ) ≤ x.1) :
    WithLp.toLp 1 (x, y) ∈ qgCone (posIntRay 1) 2 2 posIntRay m := by
  let a : ℕ := x.1.toNat
  let b : ℕ := y.1.toNat
  have ha_eq : (a : ℤ) = x.1 := Int.toNat_of_nonneg (by linarith [x.2])
  have hb_eq : (b : ℤ) = y.1 := Int.toNat_of_nonneg (by linarith [y.2])
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hma : m ≤ a := by omega
  obtain ⟨hsegA, hA1, hAn⟩ := isIntegralQuasiGeodesicSeg_posInt ha1
  obtain ⟨hsegB, hB1, hBn⟩ := isIntegralQuasiGeodesicSeg_posInt hb1
  have hAn' : ⟨max 1 (a : ℤ), le_max_left 1 _⟩ = x :=
    Subtype.ext (by simpa [ha_eq] using congrArg Subtype.val hAn)
  have hBn' : ⟨max 1 (b : ℤ), le_max_left 1 _⟩ = y :=
    Subtype.ext (by simpa [hb_eq] using congrArg Subtype.val hBn)
  let p : ℕ → WithLp 1 (PosInt × PosInt) := fun i ↦
    if i ≤ a then WithLp.toLp 1 (⟨max 1 (i : ℤ), le_max_left 1 _⟩, ⟨1, le_rfl⟩)
    else WithLp.toLp 1 (x, ⟨max 1 ((i - a + 1 : ℕ) : ℤ), le_max_left 1 _⟩)
  obtain ⟨hsegL, hL1, hLn⟩ := isIntegralQuasiGeodesicSeg_concat_L hsegA hA1 hAn' hsegB hB1 hBn'
  rw [mul_zero] at hsegL
  refine (mem_qgCone_iff).mpr ⟨(a + b - 1, p), (mem_qgThread_iff).mpr
    ⟨(mem_qgFan_iff).mpr ⟨hsegL.mono (by norm_num) (by norm_num), ?_⟩, by omega,
      fun i _ him ↦ ?_⟩, hLn⟩
  · simpa [p, posIntRay_apply] using hL1
  · simp [p, posIntRay_apply, him.trans hma]

private lemma mem_qgCone_posIntRay_of_lt_fst_le_snd {m : ℕ} (hm : 1 ≤ m) {x y : PosInt}
    (hx : x.1 < (m : ℤ)) (hy : (m : ℤ) ≤ y.1) :
    WithLp.toLp 1 (x, y) ∈ qgCone (posIntRay 1) 2 2 posIntRay m := by
  let a : ℕ := x.1.toNat
  let b : ℕ := y.1.toNat
  have ha_eq : (a : ℤ) = x.1 := Int.toNat_of_nonneg (by linarith [x.2])
  have hb_eq : (b : ℤ) = y.1 := Int.toNat_of_nonneg (by linarith [y.2])
  have ha1 : 1 ≤ a := by omega
  have ham : a < m := by omega
  have hmb : m ≤ b := by omega
  let L₂ : ℕ := b / 2
  let L₃ : ℕ := (m - a + 1) / 2
  let N : ℕ := m + L₂ + L₃
  have hL₂_pos : 1 ≤ L₂ := by dsimp only [L₂]; omega
  have hL₂_lo : 2 * (L₂ : ℤ) ≤ (b : ℤ) := by dsimp only [L₂]; omega
  have hL₂_hi : (b : ℤ) ≤ 2 * (L₂ : ℤ) + 1 := by dsimp only [L₂]; omega
  have hL₃_lo : (m : ℤ) - (a : ℤ) ≤ 2 * (L₃ : ℤ) := by dsimp only [L₃]; omega
  have hL₃_hi : 2 * (L₃ : ℤ) ≤ (m : ℤ) - (a : ℤ) + 1 := by dsimp only [L₃]; omega
  have hN_eq : (N : ℤ) = (m : ℤ) + (L₂ : ℤ) + (L₃ : ℤ) := by dsimp only [N]; omega
  let px : ℕ → ℤ := fun i ↦
    if i ≤ m then max 1 (i : ℤ)
    else if i ≤ m + L₂ then (m : ℤ)
    else max ((m : ℤ) - 2 * ((i : ℤ) - (m : ℤ) - (L₂ : ℤ))) (a : ℤ)
  let py : ℕ → ℤ := fun i ↦
    if i ≤ m then 1
    else if i ≤ m + L₂ then min (1 + 2 * ((i : ℤ) - (m : ℤ))) (b : ℤ)
    else (b : ℤ)
  have hpx1 : ∀ i : ℕ, 1 ≤ px i := fun i ↦ by dsimp only [px]; omega
  have hpy1 : ∀ i : ℕ, 1 ≤ py i := fun i ↦ by dsimp only [py]; omega
  let p : ℕ → WithLp 1 (PosInt × PosInt) := fun i ↦
    WithLp.toLp 1 (⟨px i, hpx1 i⟩, ⟨py i, hpy1 i⟩)
  have hseg1 : ∀ {k : ℕ}, 1 ≤ k → k ≤ m → px k = (k : ℤ) ∧ py k = 1 := fun hk1 hkm ↦ by
    dsimp only [px, py]; simp only [hkm, ↓reduceIte]; exact ⟨max_eq_right (by omega), trivial⟩
  have hseg2 : ∀ {k : ℕ}, m ≤ k → k ≤ m + L₂ →
      px k = (m : ℤ) ∧ 2 * ((k : ℤ) - m) ≤ py k ∧ py k ≤ 1 + 2 * ((k : ℤ) - m) ∧ py k ≤ b := by
    intro k hmk hk2
    by_cases hkm : k ≤ m
    · obtain rfl : k = m := by omega
      dsimp only [px, py]; simp only [le_rfl, ↓reduceIte]
      exact ⟨max_eq_right (by omega), by omega, by omega, by omega⟩
    · dsimp only [px, py]; simp only [hkm, hk2, ↓reduceIte]
      exact ⟨trivial, le_min (by omega) (by omega), min_le_left _ _, min_le_right _ _⟩
  have hseg3 : ∀ {k : ℕ}, m + L₂ ≤ k → k ≤ N → py k = b ∧ (a : ℤ) ≤ px k ∧ px k ≤ m ∧
      (m : ℤ) - 2 * ((k : ℤ) - m - L₂) ≤ px k ∧ px k ≤ (m : ℤ) - 2 * ((k : ℤ) - m - L₂) + 1 := by
    intro k hk2 hkN
    have hkm : ¬ k ≤ m := by omega
    by_cases hk2' : k ≤ m + L₂
    · obtain rfl : k = m + L₂ := by omega
      dsimp only [px, py]; simp only [hkm, le_rfl, ↓reduceIte]
      exact ⟨min_eq_right (by omega), by omega, trivial, by omega, by omega⟩
    · dsimp only [px, py]; simp only [hkm, hk2', ↓reduceIte]
      exact ⟨trivial, le_max_right _ _, max_le (by omega) (by omega), le_max_left _ _,
        max_le (by omega) (by omega)⟩
  have hint : ∀ {i j : ℕ}, 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N → i ≤ j →
      (j : ℤ) - (i : ℤ) - 4 ≤ 2 * (|px i - px j| + |py i - py j|) ∧
        |px i - px j| + |py i - py j| ≤ 2 * ((j : ℤ) - (i : ℤ)) + 2 := by
    intro i j hi1 hiN hj1 hjN hij
    rcases eq_or_lt_of_le hij with rfl | hij_lt
    · simp
    · by_cases hjm : j ≤ m
      · obtain ⟨hxi, hyi⟩ := hseg1 hi1 (hij.trans hjm)
        obtain ⟨hxj, hyj⟩ := hseg1 hj1 hjm
        rw [hxi, hxj, hyi, hyj, sub_self, abs_zero, add_zero,
          abs_sub_comm (i : ℤ), abs_of_nonneg (by omega : 0 ≤ (j : ℤ) - (i : ℤ))]
        omega
      · by_cases hj2 : j ≤ m + L₂
        · by_cases him : i ≤ m
          · obtain ⟨hxi, hyi⟩ := hseg1 hi1 him
            obtain ⟨hxj, hyj_lo, hyj_hi, _⟩ := hseg2 (by omega : m ≤ j) hj2
            rw [hxi, hxj, hyi, abs_sub_comm (i : ℤ), abs_of_nonneg (by omega : 0 ≤ (m : ℤ) - i),
              abs_sub_comm 1, abs_of_nonneg (by omega : 0 ≤ py j - 1)]
            omega
          · obtain ⟨hxi, hyi_lo, hyi_hi, _⟩ := hseg2 (by omega : m ≤ i) (hij.trans hj2)
            obtain ⟨hxj, hyj_lo, hyj_hi, _⟩ := hseg2 (by omega : m ≤ j) hj2
            rw [hxi, hxj, sub_self, abs_zero, zero_add, abs_sub_comm (py i),
              abs_of_nonneg (by omega : 0 ≤ py j - py i)]
            omega
        · by_cases hi2 : m + L₂ ≤ i
          · obtain ⟨hyi, _, _, hxi_lo, hxi_hi⟩ := hseg3 hi2 hiN
            obtain ⟨hyj, _, _, hxj_lo, hxj_hi⟩ := hseg3 (by omega : m + L₂ ≤ j) hjN
            rw [hyi, hyj, sub_self, abs_zero, add_zero,
              abs_of_nonneg (by omega : 0 ≤ px i - px j)]
            omega
          · by_cases him : m ≤ i
            · obtain ⟨hxi, hyi_lo, hyi_hi, hyi_b⟩ := hseg2 him (by omega : i ≤ m + L₂)
              obtain ⟨hyj, _, hxj_m, hxj_lo, hxj_hi⟩ := hseg3 (by omega : m + L₂ ≤ j) hjN
              rw [hxi, hyj, abs_of_nonneg (by omega : 0 ≤ (m : ℤ) - px j),
                abs_sub_comm (py i), abs_of_nonneg (by omega : 0 ≤ (b : ℤ) - py i)]
              omega
            · obtain ⟨hxi, hyi⟩ := hseg1 hi1 (by omega : i ≤ m)
              obtain ⟨hyj, _, hxj_m, hxj_lo, hxj_hi⟩ := hseg3 (by omega : m + L₂ ≤ j) hjN
              rw [hxi, hyi, hyj, abs_sub_comm 1, abs_of_nonneg (by omega : 0 ≤ (b : ℤ) - 1)]
              have hpx_tri : |((i : ℤ) - px j)| ≤ ((m : ℤ) - i) + ((m : ℤ) - px j) := by
                calc
                  |((i : ℤ) - px j)| = |((i : ℤ) - m) + (m - px j)| := by ring_nf
                  _ ≤ |(i : ℤ) - m| + |(m : ℤ) - px j| := abs_add_le _ _
                  _ = ((m : ℤ) - i) + ((m : ℤ) - px j) := by
                    rw [abs_sub_comm (i : ℤ), abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
              have h0 : (0 : ℤ) ≤ |(i : ℤ) - px j| := abs_nonneg _
              omega
  have hpair : ∀ {i j : ℕ}, i ∈ Icc 1 N → j ∈ Icc 1 N → i ≤ j →
      (2 : ℝ)⁻¹ * |(i : ℝ) - (j : ℝ)| - 2 ≤ dist (p i) (p j) ∧
        dist (p i) (p j) ≤ 2 * |(i : ℝ) - (j : ℝ)| + 2 := by
    intro i j hi hj hij
    obtain ⟨hlo, hhi⟩ := hint hi.1 hi.2 hj.1 hj.2 hij
    have hdist : dist (p i) (p j) = ((|px i - px j| + |py i - py j| : ℤ) : ℝ) := by
      rw [dist_withLp_one_eq, posInt_dist_eq, posInt_dist_eq]
      simp [p, ← Int.cast_sub, ← Int.cast_abs]
    rw [abs_cast_sub_eq hij, hdist]
    have hlo' : ((j : ℤ) - (i : ℤ) - 4 : ℝ) ≤
        2 * ((|px i - px j| + |py i - py j| : ℤ) : ℝ) := by exact_mod_cast hlo
    have hhi' : ((|px i - px j| + |py i - py j| : ℤ) : ℝ) ≤
        2 * ((j : ℤ) - (i : ℤ) : ℝ) + 2 := by exact_mod_cast hhi
    push_cast at hdist hlo' hhi' ⊢
    exact ⟨by linarith, by linarith⟩
  have hseg_p : IsIntegralQuasiGeodesicSeg 2 2 N p := by
    rw [isIntegralQuasiGeodesicSeg_iff, isIntegralQuasiGeodesicOn_iff]
    refine ⟨by omega, by norm_num, by norm_num, fun i hi j hj ↦ ?_⟩
    rcases le_total i j with hij | hji
    · exact hpair hi hj hij
    · rw [dist_comm, abs_sub_comm]; exact hpair hj hi hji
  refine (mem_qgCone_iff).mpr ⟨(N, p), (mem_qgThread_iff).mpr
    ⟨(mem_qgFan_iff).mpr ⟨hseg_p, ?_⟩, by omega, fun i _ him ↦ ?_⟩, ?_⟩
  · apply withLp_prod_ext <;> apply Subtype.ext <;> simp [p, px, py, hm]
  · apply withLp_prod_ext <;> apply Subtype.ext <;> simp [posIntRay_apply, p, px, py, him]
  · apply withLp_prod_ext <;> apply Subtype.ext
    · simp only [p, px, WithLp.toLp_fst]
      have h1 : ¬ N ≤ m := by omega
      have h2 : ¬ N ≤ m + L₂ := by omega
      simp only [h1, h2, ↓reduceIte, ha_eq]; omega
    · simp only [p, py, WithLp.toLp_snd]
      have h1 : ¬ N ≤ m := by omega
      have h2 : ¬ N ≤ m + L₂ := by omega
      simp [h1, h2, hb_eq]

/-- Every element `(x, y)` of `WithLp 1 (PosInt × PosInt)` with `m ≤ x` or `m ≤ y` lies in the
`m`-cone `Metric.qgCone (posIntRay 1) 2 2 posIntRay m`. -/
theorem mem_qgCone_posIntRay {m : ℕ} (hm : 1 ≤ m) {x y : PosInt}
    (hxy : (m : ℤ) ≤ x.1 ∨ (m : ℤ) ≤ y.1) :
    WithLp.toLp 1 (x, y) ∈ qgCone (posIntRay 1) 2 2 posIntRay m := by
  by_cases hx : (m : ℤ) ≤ x.1
  · exact mem_qgCone_posIntRay_of_le_fst hm hx
  · rcases hxy with hx' | hy
    · exact absurd hx' hx
    · exact mem_qgCone_posIntRay_of_lt_fst_le_snd hm (lt_of_not_ge hx) hy

/-- Every point of `quasiGeodesicBoundary (WithLp 1 (PosInt × PosInt))` equals
`qgRayLimit isIntegralQuasiGeodesicRay_posIntRay`. -/
theorem eq_qgRayLimit_posIntRay_of_mem_quasiGeodesicBoundary
    {ω : QuasiGeodesicCompactification (WithLp 1 (PosInt × PosInt))}
    (hω : ω ∈ quasiGeodesicBoundary (WithLp 1 (PosInt × PosInt))) :
    ω = qgRayLimit isIntegralQuasiGeodesicRay_posIntRay := by
  have : ProperSpace PosInt := properSpace_posInt
  have : ProperSpace (WithLp 1 (PosInt × PosInt)) := properSpace_withLp_prod_aux 1
  ext f; apply eq_of_forall_dist_le; intro ε hε
  let c : ℂ := qgRayLimit isIntegralQuasiGeodesicRay_posIntRay f
  let g : qgStarSubalgebra (WithLp 1 (PosInt × PosInt)) := f - c • 1
  have hvan : @CoarseSpace.VanishesAtCoarseInfinity (WithLp 1 (PosInt × PosInt)) ℂ _
      (CoarseSpace.ofPseudoMetricSpace (WithLp 1 (PosInt × PosInt))) _ (g : _ →ᵇ ℂ) := by
    let _ := CoarseSpace.ofPseudoMetricSpace (WithLp 1 (PosInt × PosInt))
    rw [CoarseSpace.vanishesAtCoarseInfinity_iff_forall_pos]
    intro δ hδ
    obtain ⟨m, hm1, hosc⟩ := (hasVanishingConeVariation_iff.mp
      (isGeometricallySlowlyOscillating_iff.mp (mem_qgStarSubalgebra_iff.mp f.2)).2)
        (δ / 2) (half_pos hδ) 2 (by norm_num) (posIntRay 1) posIntRay
        (isIntegralQuasiGeodesicRay_posIntRay.mono (by norm_num) (by norm_num)) rfl
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
      (tendsto_eval_qgRayLimit isIntegralQuasiGeodesicRay_posIntRay f)) (δ / 2) (half_pos hδ)
    refine ⟨Metric.closedBall (posIntRay 1) (2 * (m : ℝ)),
      (CoarseSpace.isBounded_ofPseudoMetricSpace_iff).mpr Metric.isBounded_closedBall,
      fun z hz ↦ ?_⟩
    have hz_gt : 2 * (m : ℝ) < dist (posIntRay 1) z := by
      rw [Metric.mem_closedBall, dist_comm] at hz; exact lt_of_not_ge hz
    rw [dist_withLp_one_eq] at hz_gt
    have hz_ge : (m : ℤ) ≤ z.fst.1 ∨ (m : ℤ) ≤ z.snd.1 := by
      by_contra! hlt
      have h1 : dist (posIntRay 1).fst z.fst ≤ (m : ℝ) - 2 := by
        rw [posInt_dist_eq, posIntRay_apply, WithLp.toLp_fst]
        simp only [Nat.cast_one, max_self, Int.cast_one]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast z.fst.2))]
        have : (z.fst.1 : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast (by omega : z.fst.1 ≤ m - 1)
        linarith
      have h2 : dist (posIntRay 1).snd z.snd ≤ (m : ℝ) - 2 := by
        rw [posInt_dist_eq, posIntRay_apply, WithLp.toLp_snd]; simp only [Int.cast_one]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast z.snd.2))]
        have : (z.snd.1 : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast (by omega : z.snd.1 ≤ m - 1)
        linarith
      linarith
    have hz_cone : z ∈ qgCone (posIntRay 1) 2 2 posIntRay m := by
      have hz_eq : WithLp.toLp 1 (z.fst, z.snd) = z := by apply withLp_prod_ext <;> rfl
      exact hz_eq ▸ mem_qgCone_posIntRay hm1 hz_ge
    have hN_cone : posIntRay (max N m) ∈ qgCone (posIntRay 1) 2 2 posIntRay m :=
      (isIntegralQuasiGeodesicRay_posIntRay.mono (by norm_num) (by norm_num)).mem_qgCone rfl hm1
        (le_max_right N m)
    have hdist1 := hosc z hz_cone _ hN_cone
    have hdist2 : dist ((f : _ →ᵇ ℂ) (posIntRay (max N m))) c < δ / 2 := by
      simpa [c, qgExtension_qgRayLimit, qgExtension_apply] using hN (max N m) (le_max_left N m)
    have hgz : (g : _ →ᵇ ℂ) z = (f : _ →ᵇ ℂ) z - c := by simp [g]
    change ‖(g : _ →ᵇ ℂ) z‖ < δ
    rw [hgz, ← dist_eq_norm]
    exact (dist_triangle _ ((f : _ →ᵇ ℂ) (posIntRay (max N m))) c).trans_lt
      ((add_lt_add hdist1 hdist2).trans_eq (add_halves δ))
  have hzero := (vanishesAtCoarseInfinity_iff_eq_zero_on_quasiGeodesicBoundary g).mp hvan ω hω
  have hωf : ω f = c := by
    rw [qgExtension_apply] at hzero
    simpa [g, map_sub, map_smul, map_one, sub_eq_zero] using hzero
  rw [hωf, dist_self]; exact hε.le

/-- The quasi-geodesic boundary of `WithLp 1 (PosInt × PosInt)` is a subsingleton. -/
theorem subsingleton_quasiGeodesicBoundary_posIntProd :
    Subsingleton (quasiGeodesicBoundary (WithLp 1 (PosInt × PosInt))) :=
  ⟨fun p q ↦ Subtype.ext ((eq_qgRayLimit_posIntRay_of_mem_quasiGeodesicBoundary p.2).trans
    (eq_qgRayLimit_posIntRay_of_mem_quasiGeodesicBoundary q.2).symm)⟩

/-- The quasi-geodesic boundary of `WithLp 1 (PosInt × PosInt)` is nonempty. -/
theorem nonempty_quasiGeodesicBoundary_posIntProd :
    Nonempty (quasiGeodesicBoundary (WithLp 1 (PosInt × PosInt))) :=
  ⟨⟨qgRayLimit isIntegralQuasiGeodesicRay_posIntRay,
    qgRayLimit_mem_quasiGeodesicBoundary isIntegralQuasiGeodesicRay_posIntRay⟩⟩

/-- The quasi-geodesic boundary of `WithLp 1 (PosInt × PosInt)` has cardinality `1`. -/
theorem natCard_quasiGeodesicBoundary_posIntProd :
    Nat.card (quasiGeodesicBoundary (WithLp 1 (PosInt × PosInt))) = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨subsingleton_quasiGeodesicBoundary_posIntProd, nonempty_quasiGeodesicBoundary_posIntProd⟩

end PosIntQuadrant

/-! ### 3. Triviality of the quasi-geodesic boundary of `WithLp 1 (X × Y)` -/

section ProductTriviality

/-- Horizontal embedding of an integral quasi-geodesic ray `α` into `WithLp 1 (X × Y)` at
constant second coordinate `y₀`. -/
theorem isIntegralQuasiGeodesicRay_withLp_one_horiz {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {q Q : ℝ} {α : ℕ → X} (hα : IsIntegralQuasiGeodesicRay q Q α)
    (y₀ : Y) :
    IsIntegralQuasiGeodesicRay q Q (fun i ↦ WithLp.toLp 1 (α i, y₀)) := by
  rw [isIntegralQuasiGeodesicRay_iff, isIntegralQuasiGeodesicOn_iff]
  refine ⟨hα.one_le, hα.nonneg, fun i hi j hj ↦ ?_⟩
  rw [dist_withLp_one_eq]; simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, add_zero]
  exact ⟨hα.le_dist hi hj, hα.dist_le hi hj⟩

/-- Vertical embedding of an integral quasi-geodesic ray `β` into `WithLp 1 (X × Y)` at
constant first coordinate `x₀`. -/
theorem isIntegralQuasiGeodesicRay_withLp_one_vert {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {q Q : ℝ} {β : ℕ → Y} (hβ : IsIntegralQuasiGeodesicRay q Q β)
    (x₀ : X) :
    IsIntegralQuasiGeodesicRay q Q (fun i ↦ WithLp.toLp 1 (x₀, β i)) := by
  rw [isIntegralQuasiGeodesicRay_iff, isIntegralQuasiGeodesicOn_iff]
  refine ⟨hβ.one_le, hβ.nonneg, fun i hi j hj ↦ ?_⟩
  rw [dist_withLp_one_eq]; simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, zero_add]
  exact ⟨hβ.le_dist hi hj, hβ.dist_le hi hj⟩

/-- Every horizontal ray `i ↦ (α i, y₀)` and vertical ray `i ↦ (x₀, β i)` in `WithLp 1 (X × Y)`
converge to the same point of `QuasiGeodesicCompactification (WithLp 1 (X × Y))`. -/
theorem qgRayLimit_withLp_one_horiz_eq_vert {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {q₁ Q₁ q₂ Q₂ : ℝ} {α : ℕ → X} {β : ℕ → Y}
    (hα : IsIntegralQuasiGeodesicRay q₁ Q₁ α) (hβ : IsIntegralQuasiGeodesicRay q₂ Q₂ β)
    (x₀ : X) (y₀ : Y) :
    qgRayLimit (isIntegralQuasiGeodesicRay_withLp_one_horiz hα y₀) =
      qgRayLimit (isIntegralQuasiGeodesicRay_withLp_one_vert hβ x₀) := by
  let Φ : WithLp 1 (PosInt × PosInt) → WithLp 1 (X × Y) :=
    fun p ↦ WithLp.toLp 1 (α p.fst.1.toNat, β p.snd.1.toNat)
  let K : ℝ := max q₁ q₂
  have hΦ_qi : IsQuasiIsometricEmbedding K (Q₁ + Q₂) Φ := by
    refine ⟨hα.one_le.trans (le_max_left q₁ q₂), add_nonneg hα.nonneg hβ.nonneg, fun u v ↦ ?_⟩
    have hpos_dist : ∀ a b : PosInt,
        1 ≤ a.1.toNat ∧ 1 ≤ b.1.toNat ∧ dist a b = |(a.1.toNat : ℝ) - (b.1.toNat : ℝ)| := by
      intro a b
      refine ⟨by have := a.2; omega, by have := b.2; omega, ?_⟩
      rw [posInt_dist_eq]
      have h1 := (Int.toNat_of_nonneg (by have := a.2; omega : 0 ≤ a.1)).symm
      have h2 := (Int.toNat_of_nonneg (by have := b.2; omega : 0 ≤ b.1)).symm
      conv_lhs => rw [h1, h2, Int.cast_natCast, Int.cast_natCast]
    obtain ⟨hu1, hv1, hdx⟩ := hpos_dist u.fst v.fst
    obtain ⟨hu2, hv2, hdy⟩ := hpos_dist u.snd v.snd
    rw [dist_withLp_one_eq, dist_withLp_one_eq, hdx, hdy]
    have hα_lo := hα.le_dist hu1 hv1; have hα_hi := hα.dist_le hu1 hv1
    have hβ_lo := hβ.le_dist hu2 hv2; have hβ_hi := hβ.dist_le hu2 hv2
    have hmul_lo₁ := mul_le_mul_of_nonneg_right (inv_anti₀ hα.pos (le_max_left q₁ q₂))
      (abs_nonneg ((u.fst.1.toNat : ℝ) - (v.fst.1.toNat : ℝ)))
    have hmul_lo₂ := mul_le_mul_of_nonneg_right (inv_anti₀ hβ.pos (le_max_right q₁ q₂))
      (abs_nonneg ((u.snd.1.toNat : ℝ) - (v.snd.1.toNat : ℝ)))
    have hmul_hi₁ := mul_le_mul_of_nonneg_right (le_max_left q₁ q₂)
      (abs_nonneg ((u.fst.1.toNat : ℝ) - (v.fst.1.toNat : ℝ)))
    have hmul_hi₂ := mul_le_mul_of_nonneg_right (le_max_right q₁ q₂)
      (abs_nonneg ((u.snd.1.toNat : ℝ) - (v.snd.1.toNat : ℝ)))
    simp only [Φ, WithLp.toLp_fst, WithLp.toLp_snd]
    exact ⟨by linarith, by linarith⟩
  have : DiscreteTopology (WithLp 1 (PosInt × PosInt)) :=
    (WithLp.homeomorphProd 1 PosInt PosInt).isEmbedding.discreteTopology
  let φ : C(WithLp 1 (PosInt × PosInt), WithLp 1 (X × Y)) := ⟨Φ, continuous_of_discreteTopology⟩
  let vRay : ℕ → WithLp 1 (PosInt × PosInt) :=
    fun i ↦ WithLp.toLp 1 (⟨1, le_rfl⟩, ⟨max 1 (i : ℤ), le_max_left 1 _⟩)
  have hvRay : IsIntegralQuasiGeodesicRay 1 0 vRay := by
    rw [isIntegralQuasiGeodesicRay_iff, isIntegralQuasiGeodesicOn_iff]
    refine ⟨le_rfl, le_rfl, fun i hi j hj ↦ ?_⟩
    have hi1 : (1 : ℤ) ≤ i := by exact_mod_cast hi
    have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast hj
    rw [dist_withLp_one_eq]
    simp only [vRay, WithLp.toLp_fst, WithLp.toLp_snd, dist_self, zero_add, posInt_dist_eq,
      max_eq_right hi1, max_eq_right hj1, Int.cast_natCast, inv_one, one_mul, sub_zero, add_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hpos_eq : qgRayLimit isIntegralQuasiGeodesicRay_posIntRay = qgRayLimit hvRay :=
    congrArg Subtype.val (subsingleton_quasiGeodesicBoundary_posIntProd.elim
      ⟨qgRayLimit isIntegralQuasiGeodesicRay_posIntRay,
        qgRayLimit_mem_quasiGeodesicBoundary isIntegralQuasiGeodesicRay_posIntRay⟩
      ⟨qgRayLimit hvRay, qgRayLimit_mem_quasiGeodesicBoundary hvRay⟩)
  have hmap_h : qgCompactificationMap φ hΦ_qi
      (qgRayLimit isIntegralQuasiGeodesicRay_posIntRay) =
      qgRayLimit (isIntegralQuasiGeodesicRay_posIntRay.comp_isQuasiIsometricEmbedding hΦ_qi) :=
    eq_qgRayLimit_of_tendsto_qgUnit _ (by
      have hc := ((qgCompactificationMap φ hΦ_qi).continuous.tendsto _).comp
        (tendsto_qgUnit_qgRayLimit isIntegralQuasiGeodesicRay_posIntRay)
      simpa only [φ, Function.comp_def, qgCompactificationMap_qgUnit,
        ContinuousMap.coe_mk] using hc)
  have hmap_v : qgCompactificationMap φ hΦ_qi (qgRayLimit hvRay) =
      qgRayLimit (hvRay.comp_isQuasiIsometricEmbedding hΦ_qi) :=
    eq_qgRayLimit_of_tendsto_qgUnit _ (by
      have hc := ((qgCompactificationMap φ hΦ_qi).continuous.tendsto _).comp
        (tendsto_qgUnit_qgRayLimit hvRay)
      simpa only [φ, Function.comp_def, qgCompactificationMap_qgUnit,
        ContinuousMap.coe_mk] using hc)
  have h_eq1 : qgRayLimit (isIntegralQuasiGeodesicRay_withLp_one_horiz hα y₀) =
      qgRayLimit (isIntegralQuasiGeodesicRay_posIntRay.comp_isQuasiIsometricEmbedding hΦ_qi) :=
    qgRayLimit_eq_of_dist_le (M := dist y₀ (β 1)) _ _ fun n hn ↦ by
      have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
      rw [dist_withLp_one_eq]; simp [Φ, posIntRay_apply, max_eq_right hn1, dist_self]
  have h_eq2 : qgRayLimit (hvRay.comp_isQuasiIsometricEmbedding hΦ_qi) =
      qgRayLimit (isIntegralQuasiGeodesicRay_withLp_one_vert hβ x₀) :=
    qgRayLimit_eq_of_dist_le (M := dist (α 1) x₀) _ _ fun n hn ↦ by
      have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
      rw [dist_withLp_one_eq]; simp [Φ, vRay, max_eq_right hn1, dist_self]
  exact h_eq1.trans ((hmap_h.symm.trans (congrArg (qgCompactificationMap φ hΦ_qi) hpos_eq)).trans
    (hmap_v.trans h_eq2))

/-- For any two unbounded proper integrally quasi-geodesic metric spaces `X` and `Y`, the
quasi-geodesic boundary of `WithLp 1 (X × Y)` is a subsingleton. -/
theorem subsingleton_quasiGeodesicBoundary_withLp_one_prod
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    (hXb : ¬ Bornology.IsBounded (Set.univ : Set X))
    (hYb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hXq : IsIntegrallyQuasiGeodesic X) (hYq : IsIntegrallyQuasiGeodesic Y) :
    Subsingleton (quasiGeodesicBoundary (WithLp 1 (X × Y))) := by
  classical
  have : ProperSpace (WithLp 1 (X × Y)) := properSpace_withLp_prod_aux 1
  obtain ⟨x₀⟩ := nonempty_of_not_isBounded hXb; obtain ⟨y₀⟩ := nonempty_of_not_isBounded hYb
  obtain ⟨q₁, Q₁, hq₁Q₁⟩ := isIntegrallyQuasiGeodesic_iff.mp hXq
  obtain ⟨q₂, Q₂, hq₂Q₂⟩ := isIntegrallyQuasiGeodesic_iff.mp hYq
  let k : ℝ := max (max q₁ Q₁) (max q₂ Q₂)
  have hXk : IsIntegrallyQuasiGeodesicWith k k X := hq₁Q₁.mono
    ((le_max_left q₁ Q₁).trans (le_max_left _ _)) ((le_max_right q₁ Q₁).trans (le_max_left _ _))
  have hYk : IsIntegrallyQuasiGeodesicWith k k Y := hq₂Q₂.mono
    ((le_max_left q₂ Q₂).trans (le_max_right _ _)) ((le_max_right q₂ Q₂).trans (le_max_right _ _))
  obtain ⟨_, α₀, hα₀, _⟩ := exists_isIntegralQuasiGeodesicRay hXb hXq x₀
  obtain ⟨_, β₀, hβ₀, _⟩ := exists_isIntegralQuasiGeodesicRay hYb hYq y₀
  let p₀ : QuasiGeodesicCompactification (WithLp 1 (X × Y)) :=
    qgRayLimit (isIntegralQuasiGeodesicRay_withLp_one_horiz hα₀ y₀)
  have h_eq_p₀ : ∀ (ω : QuasiGeodesicCompactification (WithLp 1 (X × Y))),
      ω ∈ quasiGeodesicBoundary (WithLp 1 (X × Y)) → ω = p₀ := by
    intro q hq; by_contra hne
    obtain ⟨f, hf_ne⟩ : ∃ f : qgStarSubalgebra (WithLp 1 (X × Y)), q f ≠ p₀ f := by
      by_contra! hall; exact hne (by ext f; exact hall f)
    let δ : ℝ := dist (q f) (p₀ f)
    have hδ : 0 < δ := dist_pos.mpr hf_ne
    let z₀ : WithLp 1 (X × Y) := WithLp.toLp 1 (x₀, y₀)
    have hex_z : ∀ n : ℕ, ∃ z : WithLp 1 (X × Y),
        (n : ℝ) < dist z₀ z ∧ dist ((f : _ →ᵇ ℂ) z) (q f) < δ / 2 := fun n ↦ by
      let K : Set (WithLp 1 (X × Y)) := Metric.closedBall z₀ (n : ℝ)
      let U : Set (QuasiGeodesicCompactification (WithLp 1 (X × Y))) :=
        ((qgExtension f) ⁻¹' Metric.ball (q f) (δ / 2)) ∩ (qgUnit '' K)ᶜ
      have hU_open : IsOpen U := (Metric.isOpen_ball.preimage (qgExtension f).continuous).inter
        ((isCompact_closedBall z₀ (n : ℝ)).image (continuous_qgUnit _)).isClosed.isOpen_compl
      have hqU : q ∈ U := ⟨by
        change dist (qgExtension f q) (q f) < δ / 2; simpa [qgExtension_apply] using half_pos hδ,
        fun ⟨z, _, hz⟩ ↦ (mem_quasiGeodesicBoundary_iff.mp hq) ⟨z, hz⟩⟩
      obtain ⟨_, hwU, z, rfl⟩ := (denseRange_qgUnit _).inter_open_nonempty U hU_open ⟨q, hqU⟩
      refine ⟨z, ?_, by simpa [qgExtension_qgUnit] using hwU.1⟩
      have hzK : z ∉ K := fun hz_mem ↦ hwU.2 ⟨z, hz_mem, rfl⟩
      rw [Metric.mem_closedBall, dist_comm] at hzK; exact lt_of_not_ge hzK
    let z : ℕ → WithLp 1 (X × Y) := fun n ↦ Classical.choose (hex_z n)
    have hz_dist : Tendsto (fun n ↦ dist z₀ (z n)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun R ↦ let ⟨N, hN⟩ := exists_nat_ge R
        ⟨N, fun n hn ↦ hN.trans ((Nat.cast_le.mpr hn).trans (Classical.choose_spec (hex_z n)).1.le)⟩
    have hz_close : ∀ n : ℕ, dist ((f : _ →ᵇ ℂ) (z n)) (q f) < δ / 2 :=
      fun n ↦ (Classical.choose_spec (hex_z n)).2
    let segX := fun n : ℕ ↦ hXk.exists_seg x₀ (z n).fst
    let segY := fun n : ℕ ↦ hYk.exists_seg y₀ (z n).snd
    let n₁ : ℕ → ℕ := fun n ↦ (segX n).choose
    let g₁ : ℕ → ℕ → X := fun n ↦ (segX n).choose_spec.choose
    let n₂ : ℕ → ℕ := fun n ↦ (segY n).choose
    let g₂ : ℕ → ℕ → Y := fun n ↦ (segY n).choose_spec.choose
    let len : ℕ → ℕ := fun n ↦ n₁ n + n₂ n - 1
    let gseq : ℕ → ℕ → WithLp 1 (X × Y) := fun n i ↦
      if i ≤ n₁ n then WithLp.toLp 1 (g₁ n i, y₀)
      else WithLp.toLp 1 ((z n).fst, g₂ n (i - n₁ n + 1))
    have hL : ∀ n, IsIntegralQuasiGeodesicSeg (2 * k) (2 * k) (len n) (gseq n) ∧
        gseq n 1 = z₀ ∧ gseq n (len n) = z n := fun n ↦ by
      have hXsp := (segX n).choose_spec.choose_spec; have hYsp := (segY n).choose_spec.choose_spec
      have hcat := isIntegralQuasiGeodesicSeg_concat_L
        hXsp.1 hXsp.2.1 hXsp.2.2 hYsp.1 hYsp.2.1 hYsp.2.2
      exact ⟨hcat.1.mono (by linarith [hXk.one_le]) le_rfl, hcat.2.1,
        hcat.2.2.trans (withLp_prod_ext rfl rfl)⟩
    obtain ⟨ray, φ, _, _, _, hray, hbd, _⟩ := sequenceVsRayLemma_eq
      (fun _ hS ↦ exists_finset_cover_lt_of_properSpace zero_lt_one hS) hz_dist
      (fun n ↦ (hL n).1) (fun n ↦ (hL n).2.1) (fun n ↦ (hL n).2.2)
    have hray_eq_p₀ : qgRayLimit hray = p₀ := by
      by_cases h_unb : ∀ B : ℕ, ∃ n : ℕ, B ≤ n₁ (φ n)
      · have h_snd_bd : ∀ i ≥ 1, dist ((ray i).snd) y₀ ≤ 1 := fun i hi1 ↦ by
          obtain ⟨N, hN⟩ := (boundedlyApproachesWith_iff.mp hbd).2.2.2 i hi1
          let B : ℕ := max i ((Finset.range (N + 1)).sup'
            ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun r ↦ n₁ (φ r)) + 1)
          obtain ⟨n, hnB⟩ := h_unb B
          have hnN : N ≤ n := by
            by_contra! hnlt
            have hle := Finset.le_sup' (s := Finset.range (N + 1)) (fun r ↦ n₁ (φ r))
              (Finset.mem_range.mpr (by omega : n < N + 1))
            dsimp only [B] at hnB; omega
          have hdist_i := hN n hnN i hi1 le_rfl
          rw [dist_withLp_one_eq, show (gseq (φ n) i).snd = y₀ by
            simp [gseq, (le_max_left i _).trans hnB], dist_comm y₀ (ray i).snd] at hdist_i
          linarith [dist_nonneg (x := (gseq (φ n) i).fst) (y := (ray i).fst)]
        let α : ℕ → X := fun i ↦ (ray i).fst
        have hα : IsIntegralQuasiGeodesicRay (2 * k) (2 * k + 4) α := by
          rw [isIntegralQuasiGeodesicRay_iff, isIntegralQuasiGeodesicOn_iff]
          refine ⟨hray.one_le, by linarith [hray.nonneg], fun i hi j hj ↦ ?_⟩
          have hlo := hray.le_dist hi hj; have hhi := hray.dist_le hi hj
          rw [dist_withLp_one_eq] at hlo hhi
          have hsnd_tri : dist ((ray i).snd) ((ray j).snd) ≤ 2 := (dist_triangle _ y₀ _).trans
            (by rw [dist_comm y₀ (ray j).snd]; linarith [h_snd_bd i hi, h_snd_bd j hj])
          exact ⟨by linarith, by linarith [dist_nonneg (x := (ray i).snd) (y := (ray j).snd)]⟩
        exact (qgRayLimit_eq_of_dist_le (M := 1) hray
          (isIntegralQuasiGeodesicRay_withLp_one_horiz hα y₀) fun i hi ↦ by
            rw [dist_withLp_one_eq]; simp [α, dist_self, h_snd_bd i hi]).trans
          ((qgRayLimit_withLp_one_horiz_eq_vert hα hβ₀ x₀ y₀).trans
            (qgRayLimit_withLp_one_horiz_eq_vert hα₀ hβ₀ x₀ y₀).symm)
      · push Not at h_unb; obtain ⟨B, hB⟩ := h_unb; let B' : ℕ := max B 1
        have h_fst_tail : ∀ i : ℕ, B' ≤ i → dist x₀ ((ray i).fst) ≤ k * (B : ℝ) + k + 1 :=
          fun i hiB ↦ by
            obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
              ((boundedlyApproachesWith_iff.mp hbd).2.1.eventually_ge_atTop i)
            obtain ⟨N₂, hN₂⟩ :=
              (boundedlyApproachesWith_iff.mp hbd).2.2.2 i ((le_max_right B 1).trans hiB)
            let n : ℕ := max N₁ N₂
            have hdist_i := hN₂ n (le_max_right N₁ N₂) i ((le_max_right B 1).trans hiB) le_rfl
            rw [dist_withLp_one_eq] at hdist_i
            have hn₁_le : n₁ (φ n) ≤ B := (hB n).le
            have hfst : (gseq (φ n) i).fst = (z (φ n)).fst := by
              dsimp only [gseq]; split_ifs with hle
              · rw [show i = n₁ (φ n) by omega]; exact (segX (φ n)).choose_spec.choose_spec.2.2
              · rfl
            have hXsp := (segX (φ n)).choose_spec.choose_spec
            have hseg_bd := hXsp.1.dist_le le_rfl hXsp.1.one_le_len hXsp.1.one_le_len le_rfl
            rw [hXsp.2.1, hXsp.2.2, abs_cast_sub_eq hXsp.1.one_le_len, Nat.cast_one] at hseg_bd
            have hn₁_le_r : (n₁ (φ n) : ℝ) - 1 ≤ (B : ℝ) := by
              rw [← Nat.cast_one, ← Nat.cast_sub hXsp.1.one_le_len]
              exact_mod_cast (by omega : n₁ (φ n) - 1 ≤ B)
            have hx_bd : dist x₀ (z (φ n)).fst ≤ k * (B : ℝ) + k := by
              have := mul_le_mul_of_nonneg_left hn₁_le_r (zero_le_one.trans hXk.one_le); linarith
            have htri := dist_triangle x₀ (z (φ n)).fst (ray i).fst
            rw [hfst] at hdist_i
            linarith [dist_nonneg (x := (gseq (φ n) i).snd) (y := (ray i).snd)]
        let C_X : ℝ := max (k * (B : ℝ) + k + 1) ((Finset.range B').sup'
          ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun t ↦ dist x₀ (ray t).fst))
        have h_fst_bd : ∀ i : ℕ, dist x₀ ((ray i).fst) ≤ C_X := fun i ↦ by
          by_cases hiB : B' ≤ i
          · exact (h_fst_tail i hiB).trans (le_max_left _ _)
          · exact (Finset.le_sup' (fun t ↦ dist x₀ (ray t).fst)
              (Finset.mem_range.mpr (lt_of_not_ge hiB))).trans (le_max_right _ _)
        let β : ℕ → Y := fun i ↦ (ray i).snd
        have hβ : IsIntegralQuasiGeodesicRay (2 * k) (2 * k + 2 + 2 * C_X) β := by
          have hCX0 : 0 ≤ C_X := dist_nonneg.trans (h_fst_bd 0)
          rw [isIntegralQuasiGeodesicRay_iff, isIntegralQuasiGeodesicOn_iff]
          refine ⟨hray.one_le, by linarith [hray.nonneg], fun i hi j hj ↦ ?_⟩
          have hlo := hray.le_dist hi hj; have hhi := hray.dist_le hi hj
          rw [dist_withLp_one_eq] at hlo hhi
          have hfst_tri : dist ((ray i).fst) ((ray j).fst) ≤ 2 * C_X := (dist_triangle _ x₀ _).trans
            (by rw [dist_comm (ray i).fst x₀]; linarith [h_fst_bd i, h_fst_bd j])
          exact ⟨by linarith, by linarith [dist_nonneg (x := (ray i).fst) (y := (ray j).fst)]⟩
        exact (qgRayLimit_eq_of_dist_le (M := C_X) hray
          (isIntegralQuasiGeodesicRay_withLp_one_vert hβ x₀) fun i _ ↦ by
            rw [dist_withLp_one_eq]; simp [β, dist_comm, h_fst_bd i]).trans
          (qgRayLimit_withLp_one_horiz_eq_vert hα₀ hβ x₀ y₀).symm
    have htend : Tendsto (fun n ↦ (f : _ →ᵇ ℂ) (z (φ n))) atTop (𝓝 (p₀ f)) := by
      have h_eval := hbd.boundedlyApproaches.tendsto_eval_qgRayLimit hray f
      simp_rw [fun n ↦ (hL (φ n)).2.2, hray_eq_p₀, qgExtension_apply] at h_eval; exact h_eval
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (δ / 2) (half_pos hδ)
    have h1 := hz_close (φ N); have h2 := hN N le_rfl
    have htri := dist_triangle (q f) ((f : _ →ᵇ ℂ) (z (φ N))) (p₀ f)
    rw [dist_comm (q f) ((f : _ →ᵇ ℂ) (z (φ N)))] at htri
    dsimp only [δ] at h1 h2; linarith
  exact ⟨fun p q ↦ Subtype.ext ((h_eq_p₀ p.1 p.2).trans (h_eq_p₀ q.1 q.2).symm)⟩

/-- For any two unbounded proper integrally quasi-geodesic metric spaces `X` and `Y`, the
quasi-geodesic boundary of `WithLp 1 (X × Y)` is nonempty. -/
theorem nonempty_quasiGeodesicBoundary_withLp_one_prod
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    (hXb : ¬ Bornology.IsBounded (Set.univ : Set X))
    (hYb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hXq : IsIntegrallyQuasiGeodesic X) (hYq : IsIntegrallyQuasiGeodesic Y) :
    Nonempty (quasiGeodesicBoundary (WithLp 1 (X × Y))) := by
  have : ProperSpace (WithLp 1 (X × Y)) := properSpace_withLp_prod_aux 1
  have : Nonempty Y := nonempty_of_not_isBounded hYb
  exact nonempty_quasiGeodesicBoundary_of_not_isBounded (not_isBounded_withLp_one_prod hXb)
    (hXq.withLp_one_prod hYq)

/-- For any two unbounded proper integrally quasi-geodesic metric spaces `X` and `Y`, the
quasi-geodesic boundary of `WithLp 1 (X × Y)` has cardinality `1`. -/
theorem natCard_quasiGeodesicBoundary_withLp_one_prod
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    (hXb : ¬ Bornology.IsBounded (Set.univ : Set X))
    (hYb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hXq : IsIntegrallyQuasiGeodesic X) (hYq : IsIntegrallyQuasiGeodesic Y) :
    Nat.card (quasiGeodesicBoundary (WithLp 1 (X × Y))) = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨subsingleton_quasiGeodesicBoundary_withLp_one_prod hXb hYb hXq hYq,
      nonempty_quasiGeodesicBoundary_withLp_one_prod hXb hYb hXq hYq⟩

end ProductTriviality

/-! ### 4. Boundary invariance, $L^p$ / $L^2$ products, and $\mathbb{R}^2$ -/

section Corollaries

/-- A homeomorphism `e : X ≃ₜ Y` between proper metric spaces that is a quasi-isometric embedding
in both directions induces a homeomorphism `quasiGeodesicBoundary X ≃ₜ quasiGeodesicBoundary Y`. -/
noncomputable def qgBoundaryHomeomorphOfHomeomorph
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    (e : X ≃ₜ Y) {L₁ C₁ L₂ C₂ : ℝ}
    (he : IsQuasiIsometricEmbedding L₁ C₁ e)
    (heInv : IsQuasiIsometricEmbedding L₂ C₂ e.symm) :
    quasiGeodesicBoundary X ≃ₜ quasiGeodesicBoundary Y where
  toFun ω := ⟨qgCompactificationMap ⟨e, e.continuous⟩ he ω.1,
    qgCompactificationMap_mapsTo_quasiGeodesicBoundary ⟨e, e.continuous⟩ he ω.2⟩
  invFun η := ⟨qgCompactificationMap ⟨e.symm, e.symm.continuous⟩ heInv η.1,
    qgCompactificationMap_mapsTo_quasiGeodesicBoundary ⟨e.symm, e.symm.continuous⟩ heInv η.2⟩
  left_inv ω := by
    apply Subtype.ext; ext f; simp only [qgCompactificationMap_apply_apply]
    rw [show qgPullbackStarAlgHom ⟨e, e.continuous⟩ he
      (qgPullbackStarAlgHom ⟨e.symm, e.symm.continuous⟩ heInv f) = f by
        apply Subtype.ext; ext x; simp]
  right_inv η := by
    apply Subtype.ext; ext g; simp only [qgCompactificationMap_apply_apply]
    rw [show qgPullbackStarAlgHom ⟨e.symm, e.symm.continuous⟩ heInv
      (qgPullbackStarAlgHom ⟨e, e.continuous⟩ he g) = g by
        apply Subtype.ext; ext y; simp]
  continuous_toFun := ((qgCompactificationMap ⟨e, e.continuous⟩ he).continuous.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((qgCompactificationMap ⟨e.symm, e.symm.continuous⟩ heInv).continuous.comp
    continuous_subtype_val).subtype_mk _

theorem qgBoundaryHomeomorphOfHomeomorph_def
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    (e : X ≃ₜ Y) {L₁ C₁ L₂ C₂ : ℝ}
    (he : IsQuasiIsometricEmbedding L₁ C₁ e)
    (heInv : IsQuasiIsometricEmbedding L₂ C₂ e.symm)
    (ω : quasiGeodesicBoundary X) :
    (qgBoundaryHomeomorphOfHomeomorph e he heInv ω : QuasiGeodesicCompactification Y) =
      qgCompactificationMap ⟨e, e.continuous⟩ he ω.1 := by rfl

@[simp, grind =]
theorem coe_qgBoundaryHomeomorphOfHomeomorph_apply
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    (e : X ≃ₜ Y) {L₁ C₁ L₂ C₂ : ℝ}
    (he : IsQuasiIsometricEmbedding L₁ C₁ e)
    (heInv : IsQuasiIsometricEmbedding L₂ C₂ e.symm)
    (ω : quasiGeodesicBoundary X) :
    (qgBoundaryHomeomorphOfHomeomorph e he heInv ω : QuasiGeodesicCompactification Y) =
      qgCompactificationMap ⟨e, e.continuous⟩ he ω.1 := by rfl

@[simp, grind =]
theorem coe_qgBoundaryHomeomorphOfHomeomorph_symm_apply
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    (e : X ≃ₜ Y) {L₁ C₁ L₂ C₂ : ℝ}
    (he : IsQuasiIsometricEmbedding L₁ C₁ e)
    (heInv : IsQuasiIsometricEmbedding L₂ C₂ e.symm)
    (η : quasiGeodesicBoundary Y) :
    ((qgBoundaryHomeomorphOfHomeomorph e he heInv).symm η : QuasiGeodesicCompactification X) =
      qgCompactificationMap ⟨e.symm, e.symm.continuous⟩ heInv η.1 := by rfl

/-- Properness of `WithLp p (X × Y)` for `1 ≤ p ≤ ∞` when `X` and `Y` are proper. -/
theorem properSpace_withLp_prod (p : ℝ≥0∞) [Fact (1 ≤ p)] {X Y : Type*}
    [PseudoMetricSpace X] [ProperSpace X] [PseudoMetricSpace Y] [ProperSpace Y] :
    ProperSpace (WithLp p (X × Y)) :=
  properSpace_withLp_prod_aux p

/-- Canonical homeomorphism between `WithLp p (X × Y)` and `WithLp q (X × Y)`. -/
def withLpProdHomeomorph (p q : ℝ≥0∞) (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    WithLp p (X × Y) ≃ₜ WithLp q (X × Y) :=
  (WithLp.homeomorphProd p X Y).trans (WithLp.homeomorphProd q X Y).symm

theorem withLpProdHomeomorph_def (p q : ℝ≥0∞) (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] (u : WithLp p (X × Y)) :
    withLpProdHomeomorph p q X Y u = WithLp.toLp q (WithLp.ofLp u) := by rfl

@[simp, grind =]
theorem withLpProdHomeomorph_apply (p q : ℝ≥0∞) (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] (u : WithLp p (X × Y)) :
    withLpProdHomeomorph p q X Y u = WithLp.toLp q (WithLp.ofLp u) := by rfl

@[simp, grind =]
theorem withLpProdHomeomorph_symm_apply (p q : ℝ≥0∞) (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] (v : WithLp q (X × Y)) :
    (withLpProdHomeomorph p q X Y).symm v = WithLp.toLp p (WithLp.ofLp v) := by rfl

/-- `Metric.withLpProdHomeomorph p q X Y` is bilipschitz for `1 ≤ p, q ≤ ∞`. -/
theorem biLipschitzWith_withLpProdHomeomorph (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    BiLipschitzWith ((2 : ℝ≥0) ^ (1 / p).toReal * 1)
      ((2 : ℝ≥0) ^ (1 / q).toReal * 1) (withLpProdHomeomorph p q X Y) :=
  ⟨(WithLp.prod_antilipschitzWith_toLp q X Y).comp (WithLp.prod_antilipschitzWith_ofLp p X Y),
    (WithLp.prod_lipschitzWith_toLp q X Y).comp (WithLp.prod_lipschitzWith_ofLp p X Y)⟩

/-- Boundary homeomorphism `quasiGeodesicBoundary (WithLp p (X × Y)) ≃ₜ
quasiGeodesicBoundary (WithLp q (X × Y))` for `1 ≤ p, q ≤ ∞`. -/
noncomputable def qgBoundaryWithLpProdHomeomorph (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (X Y : Type*) [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y] :
    quasiGeodesicBoundary (WithLp p (X × Y)) ≃ₜ quasiGeodesicBoundary (WithLp q (X × Y)) :=
  have := properSpace_withLp_prod p (X := X) (Y := Y)
  have := properSpace_withLp_prod q (X := X) (Y := Y)
  qgBoundaryHomeomorphOfHomeomorph (withLpProdHomeomorph p q X Y)
    (biLipschitzWith_withLpProdHomeomorph p q X Y).isQuasiIsometricEmbedding
    (Equiv.biLipschitzWith_symm (e := (withLpProdHomeomorph p q X Y).toEquiv)
      (biLipschitzWith_withLpProdHomeomorph p q X Y)).isQuasiIsometricEmbedding

theorem qgBoundaryWithLpProdHomeomorph_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (X Y : Type*) [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y] :
    qgBoundaryWithLpProdHomeomorph p q X Y =
      (have := properSpace_withLp_prod p (X := X) (Y := Y)
      have := properSpace_withLp_prod q (X := X) (Y := Y)
      qgBoundaryHomeomorphOfHomeomorph (withLpProdHomeomorph p q X Y)
        (biLipschitzWith_withLpProdHomeomorph p q X Y).isQuasiIsometricEmbedding
        (Equiv.biLipschitzWith_symm (e := (withLpProdHomeomorph p q X Y).toEquiv)
          (biLipschitzWith_withLpProdHomeomorph p q X Y)).isQuasiIsometricEmbedding) := by rfl

/-- `quasiGeodesicBoundary (WithLp p (X × Y))` is a subsingleton for `1 ≤ p ≤ ∞`. -/
theorem subsingleton_quasiGeodesicBoundary_withLp_prod (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    (hXb : ¬ Bornology.IsBounded (Set.univ : Set X))
    (hYb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hXq : IsIntegrallyQuasiGeodesic X) (hYq : IsIntegrallyQuasiGeodesic Y) :
    Subsingleton (quasiGeodesicBoundary (WithLp p (X × Y))) :=
  have : Subsingleton (quasiGeodesicBoundary (WithLp 1 (X × Y))) :=
    subsingleton_quasiGeodesicBoundary_withLp_one_prod hXb hYb hXq hYq
  (qgBoundaryWithLpProdHomeomorph p 1 X Y).injective.subsingleton

/-- `quasiGeodesicBoundary (WithLp p (X × Y))` is nonempty for `1 ≤ p ≤ ∞`. -/
theorem nonempty_quasiGeodesicBoundary_withLp_prod (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    (hXb : ¬ Bornology.IsBounded (Set.univ : Set X))
    (hYb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hXq : IsIntegrallyQuasiGeodesic X) (hYq : IsIntegrallyQuasiGeodesic Y) :
    Nonempty (quasiGeodesicBoundary (WithLp p (X × Y))) :=
  (nonempty_quasiGeodesicBoundary_withLp_one_prod hXb hYb hXq hYq).map
    (qgBoundaryWithLpProdHomeomorph 1 p X Y)

/-- `quasiGeodesicBoundary (WithLp p (X × Y))` has cardinality `1` for `1 ≤ p ≤ ∞`. -/
theorem natCard_quasiGeodesicBoundary_withLp_prod (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    (hXb : ¬ Bornology.IsBounded (Set.univ : Set X))
    (hYb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hXq : IsIntegrallyQuasiGeodesic X) (hYq : IsIntegrallyQuasiGeodesic Y) :
    Nat.card (quasiGeodesicBoundary (WithLp p (X × Y))) = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨subsingleton_quasiGeodesicBoundary_withLp_prod p hXb hYb hXq hYq,
      nonempty_quasiGeodesicBoundary_withLp_prod p hXb hYb hXq hYq⟩

/-- `quasiGeodesicBoundary (WithLp 2 (X × Y))` is a subsingleton. -/
theorem subsingleton_quasiGeodesicBoundary_withLp_two_prod
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    (hXb : ¬ Bornology.IsBounded (Set.univ : Set X))
    (hYb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hXq : IsIntegrallyQuasiGeodesic X) (hYq : IsIntegrallyQuasiGeodesic Y) :
    Subsingleton (quasiGeodesicBoundary (WithLp 2 (X × Y))) :=
  subsingleton_quasiGeodesicBoundary_withLp_prod 2 hXb hYb hXq hYq

/-- `quasiGeodesicBoundary (WithLp 2 (X × Y))` is nonempty. -/
theorem nonempty_quasiGeodesicBoundary_withLp_two_prod
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    (hXb : ¬ Bornology.IsBounded (Set.univ : Set X))
    (hYb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hXq : IsIntegrallyQuasiGeodesic X) (hYq : IsIntegrallyQuasiGeodesic Y) :
    Nonempty (quasiGeodesicBoundary (WithLp 2 (X × Y))) :=
  nonempty_quasiGeodesicBoundary_withLp_prod 2 hXb hYb hXq hYq

/-- `quasiGeodesicBoundary (WithLp 2 (X × Y))` has cardinality `1`. -/
theorem natCard_quasiGeodesicBoundary_withLp_two_prod
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    (hXb : ¬ Bornology.IsBounded (Set.univ : Set X))
    (hYb : ¬ Bornology.IsBounded (Set.univ : Set Y))
    (hXq : IsIntegrallyQuasiGeodesic X) (hYq : IsIntegrallyQuasiGeodesic Y) :
    Nat.card (quasiGeodesicBoundary (WithLp 2 (X × Y))) = 1 :=
  natCard_quasiGeodesicBoundary_withLp_prod 2 hXb hYb hXq hYq

/-- Canonical isometric equivalence `EuclideanSpace ℝ (Fin 2) ≃ᵢ WithLp 2 (ℝ × ℝ)`. -/
def euclideanSpaceFinTwoEquivWithLpTwo : EuclideanSpace ℝ (Fin 2) ≃ᵢ WithLp 2 (ℝ × ℝ) where
  toFun x := WithLp.toLp 2 (x 0, x 1)
  invFun p := WithLp.toLp 2 ![p.fst, p.snd]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv p := by apply withLp_prod_ext <;> simp
  isometry_toFun := isometry_iff_dist_eq.mpr fun x y ↦ by
    rw [EuclideanSpace.dist_eq, WithLp.prod_dist_eq_add (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      Real.sqrt_eq_rpow]
    simp [Fin.sum_univ_two]

theorem euclideanSpaceFinTwoEquivWithLpTwo_def :
    (euclideanSpaceFinTwoEquivWithLpTwo : EuclideanSpace ℝ (Fin 2) → WithLp 2 (ℝ × ℝ)) =
      fun x ↦ WithLp.toLp 2 (x 0, x 1) := by rfl

@[simp, grind =]
theorem euclideanSpaceFinTwoEquivWithLpTwo_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanSpaceFinTwoEquivWithLpTwo x = WithLp.toLp 2 (x 0, x 1) := by rfl

@[simp, grind =]
theorem euclideanSpaceFinTwoEquivWithLpTwo_symm_apply (p : WithLp 2 (ℝ × ℝ)) :
    euclideanSpaceFinTwoEquivWithLpTwo.symm p = WithLp.toLp 2 ![p.fst, p.snd] := by rfl

private noncomputable def euclideanBoundaryHomeomorph :
    quasiGeodesicBoundary (EuclideanSpace ℝ (Fin 2)) ≃ₜ
      quasiGeodesicBoundary (WithLp 2 (ℝ × ℝ)) :=
  have := properSpace_withLp_prod 2 (X := ℝ) (Y := ℝ)
  qgBoundaryHomeomorphOfHomeomorph euclideanSpaceFinTwoEquivWithLpTwo.toHomeomorph
    euclideanSpaceFinTwoEquivWithLpTwo.isometry.isQuasiIsometricEmbedding
    euclideanSpaceFinTwoEquivWithLpTwo.symm.isometry.isQuasiIsometricEmbedding

/-- The quasi-geodesic boundary of `EuclideanSpace ℝ (Fin 2)` is a subsingleton. -/
theorem subsingleton_quasiGeodesicBoundary_euclideanSpace_fin_two :
    Subsingleton (quasiGeodesicBoundary (EuclideanSpace ℝ (Fin 2))) :=
  have : Subsingleton (quasiGeodesicBoundary (WithLp 2 (ℝ × ℝ))) :=
    subsingleton_quasiGeodesicBoundary_withLp_two_prod not_isBounded_real not_isBounded_real
      isIntegrallyQuasiGeodesic_real isIntegrallyQuasiGeodesic_real
  euclideanBoundaryHomeomorph.injective.subsingleton

/-- The quasi-geodesic boundary of `EuclideanSpace ℝ (Fin 2)` is nonempty. -/
theorem nonempty_quasiGeodesicBoundary_euclideanSpace_fin_two :
    Nonempty (quasiGeodesicBoundary (EuclideanSpace ℝ (Fin 2))) :=
  (nonempty_quasiGeodesicBoundary_withLp_two_prod not_isBounded_real not_isBounded_real
    isIntegrallyQuasiGeodesic_real isIntegrallyQuasiGeodesic_real).map
    euclideanBoundaryHomeomorph.symm

/-- The quasi-geodesic boundary of `EuclideanSpace ℝ (Fin 2)` has cardinality `1`. -/
theorem natCard_quasiGeodesicBoundary_euclideanSpace_fin_two :
    Nat.card (quasiGeodesicBoundary (EuclideanSpace ℝ (Fin 2))) = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨subsingleton_quasiGeodesicBoundary_euclideanSpace_fin_two,
      nonempty_quasiGeodesicBoundary_euclideanSpace_fin_two⟩

end Corollaries

end Metric

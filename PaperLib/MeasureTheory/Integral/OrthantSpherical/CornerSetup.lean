module

public import PaperLib.MeasureTheory.Integral.OrthantSpherical.Coords

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Annular Corner Regions, Small-Angle Induction, and 1D Substitution

This module defines the open positive-orthant annular regions
`PaperLib.MeasureTheory.radialAnnulus`, `PaperLib.MeasureTheory.radialCornerSet`, and
`PaperLib.MeasureTheory.finsetCornerSet`, proves the inductive small-angle bounds
(`PaperLib.MeasureTheory.sin_lt_of_radialCorner` and
`PaperLib.MeasureTheory.angle_lt_of_radialCorner`), establishes the 1D auxiliary integrals
(`PaperLib.MeasureTheory.lintegral_rpow_Ioo`, `PaperLib.MeasureTheory.lintegral_fin_pi_prod`,
`PaperLib.MeasureTheory.lintegral_comp_sq_eq`, `PaperLib.MeasureTheory.lintegral_comp_sq_le`,
`PaperLib.MeasureTheory.aemeasurable_comp_sq`), and proves emptiness of the full small corner
(`PaperLib.MeasureTheory.radialCornerSet_eq_empty_of_small`).

The weighted radial-corner integral inequalities built on these primitives live in
`PaperLib.MeasureTheory.Integral.OrthantSpherical.RadialCorner`.

## Main definitions

* `PaperLib.MeasureTheory.radialAnnulus`, `PaperLib.MeasureTheory.radialCornerSet`,
  `PaperLib.MeasureTheory.finsetCornerSet`: open positive-orthant annuli and corner subsets with
  membership (`@[simp]`), openness, measurability, and subset API.

## Main results

* `PaperLib.MeasureTheory.sin_lt_of_radialCorner`,
  `PaperLib.MeasureTheory.angle_lt_of_radialCorner`: strong-induction small-angle bounds
  `sin (θ_i) < (c_i / r₁) * (√2)^i < 1 / √2` and `cos (θ_i) > 1 / √2`.
* `PaperLib.MeasureTheory.pow_half_le_inv_sqrt_two_pow`: dyadic threshold `(1 / 2)^(n + 1)` implies
  the inductive threshold at `r₁ = 1 / √2`.
* `PaperLib.MeasureTheory.lintegral_rpow_Ioo`, `PaperLib.MeasureTheory.lintegral_fin_pi_prod`,
  `PaperLib.MeasureTheory.lintegral_comp_sq_eq`, `PaperLib.MeasureTheory.lintegral_comp_sq_le`,
  `PaperLib.MeasureTheory.aemeasurable_comp_sq`: 1D power integral, product Fubini formula, and
  radial `u = r²` substitution.
* `PaperLib.MeasureTheory.radialCornerSet_eq_empty_of_small`: emptiness of the full corner
  `k = n + 1` when every coordinate is bounded by `(1 / 2)^(n + 1)`.

## References

* L. E. Blumenson, *A Derivation of n-Dimensional Spherical Coordinates*,
  Amer. Math. Monthly 67 (1960), 63–66, `doi:10.2307/2308932`.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Princeton University Press, 1971, `doi:10.1515/9781400883899`.
* H. Federer, *Geometric Measure Theory*, Springer-Verlag, 1996,
  `doi:10.1007/978-3-642-62010-2`.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, 2007,
  `doi:10.1007/978-3-540-34514-5`.
-/

public section

open scoped ENNReal Real Topology
open Set Real MeasureTheory

namespace PaperLib.MeasureTheory

/-! ### Annular and Corner Regions -/

/-- The open positive-orthant annulus `{x ∈ (0, ∞)^N | a < ∑ j, (x j)² < b}`. -/
@[expose] def radialAnnulus (N : ℕ) (a b : ℝ) : Set (Fin N → ℝ) :=
  {x ∈ posOrthant N | a < ∑ j, (x j) ^ 2 ∧ ∑ j, (x j) ^ 2 < b}

@[simp]
theorem mem_radialAnnulus {N : ℕ} {a b : ℝ} {x : Fin N → ℝ} :
    x ∈ radialAnnulus N a b ↔ x ∈ posOrthant N ∧ a < ∑ j, (x j) ^ 2 ∧ ∑ j, (x j) ^ 2 < b :=
  Iff.rfl

theorem isOpen_radialAnnulus (N : ℕ) (a b : ℝ) : IsOpen (radialAnnulus N a b) := by
  have hcont : Continuous (fun x : Fin N → ℝ ↦ ∑ j, (x j) ^ 2) := by fun_prop
  exact (isOpen_posOrthant N).inter
    ((isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const))

theorem measurableSet_radialAnnulus (N : ℕ) (a b : ℝ) : MeasurableSet (radialAnnulus N a b) :=
  (isOpen_radialAnnulus N a b).measurableSet

theorem radialAnnulus_subset_posOrthant (N : ℕ) (a b : ℝ) :
    radialAnnulus N a b ⊆ posOrthant N := fun _ hx ↦ hx.1

/-- The open radial-corner region restricting the first `k` coordinates of `radialAnnulus N a b`
to `x_i < c_i`. When `N = n + 1`, `a = 1 / 2`, `b = 2`, this is `S_{c_1, ..., c_k}`. -/
@[expose] def radialCornerSet (N k : ℕ) (hk : k ≤ N) (a b : ℝ) (c : Fin k → ℝ) :
    Set (Fin N → ℝ) :=
  {x ∈ radialAnnulus N a b | ∀ i : Fin k, x (Fin.castLE hk i) < c i}

@[simp]
theorem mem_radialCornerSet {N k : ℕ} {hk : k ≤ N} {a b : ℝ} {c : Fin k → ℝ}
    {x : Fin N → ℝ} :
    x ∈ radialCornerSet N k hk a b c ↔
      x ∈ radialAnnulus N a b ∧ ∀ i : Fin k, x (Fin.castLE hk i) < c i :=
  Iff.rfl

theorem isOpen_radialCornerSet (N k : ℕ) (hk : k ≤ N) (a b : ℝ) (c : Fin k → ℝ) :
    IsOpen (radialCornerSet N k hk a b c) := by
  have hfin : IsOpen {x : Fin N → ℝ | ∀ i : Fin k, x (Fin.castLE hk i) < c i} := by
    rw [show {x : Fin N → ℝ | ∀ i : Fin k, x (Fin.castLE hk i) < c i} =
        ⋂ i : Fin k, {x : Fin N → ℝ | x (Fin.castLE hk i) < c i} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply _) continuous_const
  exact (isOpen_radialAnnulus N a b).inter hfin

theorem measurableSet_radialCornerSet (N k : ℕ) (hk : k ≤ N) (a b : ℝ) (c : Fin k → ℝ) :
    MeasurableSet (radialCornerSet N k hk a b c) :=
  (isOpen_radialCornerSet N k hk a b c).measurableSet

theorem radialCornerSet_subset_radialAnnulus (N k : ℕ) (hk : k ≤ N) (a b : ℝ) (c : Fin k → ℝ) :
    radialCornerSet N k hk a b c ⊆ radialAnnulus N a b := fun _ hx ↦ hx.1

theorem radialCornerSet_subset_posOrthant (N k : ℕ) (hk : k ≤ N) (a b : ℝ) (c : Fin k → ℝ) :
    radialCornerSet N k hk a b c ⊆ posOrthant N := fun _ hx ↦ hx.1.1

/-- The open radial-corner region restricting an arbitrary index subset `s : Finset (Fin N)`. -/
@[expose] def finsetCornerSet (N : ℕ) (s : Finset (Fin N)) (a b : ℝ) (c : Fin N → ℝ) :
    Set (Fin N → ℝ) :=
  {x ∈ radialAnnulus N a b | ∀ j ∈ s, x j < c j}

@[simp]
theorem mem_finsetCornerSet {N : ℕ} {s : Finset (Fin N)} {a b : ℝ} {c : Fin N → ℝ}
    {x : Fin N → ℝ} :
    x ∈ finsetCornerSet N s a b c ↔ x ∈ radialAnnulus N a b ∧ ∀ j ∈ s, x j < c j :=
  Iff.rfl

theorem isOpen_finsetCornerSet (N : ℕ) (s : Finset (Fin N)) (a b : ℝ) (c : Fin N → ℝ) :
    IsOpen (finsetCornerSet N s a b c) := by
  have hfin : IsOpen {x : Fin N → ℝ | ∀ j ∈ s, x j < c j} := by
    rw [show {x : Fin N → ℝ | ∀ j ∈ s, x j < c j} =
        ⋂ j ∈ s, {x : Fin N → ℝ | x j < c j} by ext; simp]
    exact isOpen_biInter_finset fun j _ ↦ isOpen_lt (continuous_apply j) continuous_const
  exact (isOpen_radialAnnulus N a b).inter hfin

theorem measurableSet_finsetCornerSet (N : ℕ) (s : Finset (Fin N)) (a b : ℝ) (c : Fin N → ℝ) :
    MeasurableSet (finsetCornerSet N s a b c) :=
  (isOpen_finsetCornerSet N s a b c).measurableSet

/-! ### Real Product Inequality and Small-Angle Induction -/

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hf' : ∀ i ∈ s', 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s'))
        (ih hf' fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
        (Finset.prod_nonneg hf') (le_trans (hf a (Finset.mem_insert_self a s'))
          (hfg a (Finset.mem_insert_self a s')))

private lemma cos_gt_inv_sqrt_two_of_sin_lt {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) (hsin : Real.sin θ < 1 / Real.sqrt 2) :
    1 / Real.sqrt 2 < Real.cos θ := by
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_trans hθ.2 (half_lt_self Real.pi_pos))
  have hsq : Real.sin θ ^ 2 < 1 / 2 := by
    have h := mul_self_lt_mul_self hsin_pos.le hsin
    have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    linarith [sq (Real.sin θ)]
  have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (Real.cos θ - 1 / Real.sqrt 2),
    div_pos one_pos (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num))]

/-- Strong-induction small-angle bound: on `radialCornerSet` with
`c i ≤ r₁ * (1 / √2) ^ (i.val + 1)` and `r₁ < r`, every `i : Fin k` satisfies
`sin (θ i) < (c i / r₁) * (√2)^i`, `sin (θ i) < 1 / √2`, and `1 / √2 < cos (θ i)`. -/
theorem sin_lt_of_radialCorner {n k : ℕ} (hk : k ≤ n) {r₁ r : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r)
    {θ : Fin n → ℝ} (hθ : θ ∈ orthantAngleBox n) {c : Fin k → ℝ}
    (hc : ∀ i : Fin k, c i ≤ r₁ * (1 / Real.sqrt 2) ^ (i.val + 1))
    (hx : ∀ i : Fin k, orthantSpherical n r θ (Fin.castLE (by omega) i) < c i) :
    ∀ i : Fin k,
      Real.sin (θ (Fin.castLE hk i)) < (c i / r₁) * (Real.sqrt 2) ^ i.val ∧
      Real.sin (θ (Fin.castLE hk i)) < 1 / Real.sqrt 2 ∧
      1 / Real.sqrt 2 < Real.cos (θ (Fin.castLE hk i)) := by
  have hstep : ∀ m : ℕ, (hm : m < k) →
      Real.sin (θ ⟨m, by omega⟩) < (c ⟨m, hm⟩ / r₁) * (Real.sqrt 2) ^ m ∧
      Real.sin (θ ⟨m, by omega⟩) < 1 / Real.sqrt 2 ∧
      1 / Real.sqrt 2 < Real.cos (θ ⟨m, by omega⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      set i : Fin k := ⟨m, hm⟩
      set i0 : Fin n := ⟨m, by omega⟩
      have hcoord : orthantSpherical n r θ i0.castSucc < c i := hx i
      rw [orthantSpherical_castSucc] at hcoord
      have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hinv_pos : 0 < (1 : ℝ) / Real.sqrt 2 := div_pos one_pos hsqrt_pos
      have hprod_ge : (1 / Real.sqrt 2) ^ m ≤ ∏ j ∈ Finset.Iio i0, Real.cos (θ j) := by
        have hcard : (Finset.Iio i0).card = m := by simp [i0]
        rw [← hcard, ← Finset.prod_const]
        exact prod_le_prod_real _ (fun _ _ ↦ hinv_pos.le) fun j hj ↦ by
          have hjlt : j.val < m := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
          exact (ih j.val hjlt (by omega)).2.2.le
      have hsin_pos : 0 < Real.sin (θ i0) :=
        Real.sin_pos_of_pos_of_lt_pi (hθ i0).1 (lt_trans (hθ i0).2 (half_lt_self Real.pi_pos))
      have hden : r₁ * (1 / Real.sqrt 2) ^ m < r * ∏ j ∈ Finset.Iio i0, Real.cos (θ j) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hr (pow_pos hinv_pos m))
          (mul_le_mul_of_nonneg_left hprod_ge (lt_trans hr₁ hr).le)
      have hmul : r₁ * (1 / Real.sqrt 2) ^ m * Real.sin (θ i0) < c i := by
        calc
          r₁ * (1 / Real.sqrt 2) ^ m * Real.sin (θ i0)
            < r * (∏ j ∈ Finset.Iio i0, Real.cos (θ j)) * Real.sin (θ i0) :=
              mul_lt_mul_of_pos_right hden hsin_pos
          _ = r * Real.sin (θ i0) * ∏ j ∈ Finset.Iio i0, Real.cos (θ j) := by ring
          _ < c i := hcoord
      have hmul_inv : (1 / Real.sqrt 2) ^ m * (Real.sqrt 2) ^ m = 1 := by
        rw [← mul_pow, one_div_mul_cancel hsqrt_pos.ne', one_pow]
      have hsin_bound : Real.sin (θ i0) < (c i / r₁) * (Real.sqrt 2) ^ m := by
        have hpos : 0 < r₁ * (1 / Real.sqrt 2) ^ m := mul_pos hr₁ (pow_pos hinv_pos m)
        rw [show (c i / r₁) * (Real.sqrt 2) ^ m = c i / (r₁ * (1 / Real.sqrt 2) ^ m) by
          rw [eq_div_iff hpos.ne']
          calc
            c i / r₁ * Real.sqrt 2 ^ m * (r₁ * (1 / Real.sqrt 2) ^ m)
              = (c i / r₁ * r₁) * ((1 / Real.sqrt 2) ^ m * Real.sqrt 2 ^ m) := by ring
            _ = c i := by rw [div_mul_cancel₀ _ hr₁.ne', hmul_inv, mul_one]]
        exact (lt_div_iff₀' hpos).mpr hmul
      have hsin_half : Real.sin (θ i0) < 1 / Real.sqrt 2 := lt_of_lt_of_le hsin_bound <| by
        calc
          (c i / r₁) * (Real.sqrt 2) ^ m
            ≤ (r₁ * (1 / Real.sqrt 2) ^ (m + 1) / r₁) * (Real.sqrt 2) ^ m :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hc i) hr₁.le)
                (pow_nonneg hsqrt_pos.le m)
          _ = 1 / Real.sqrt 2 := by
              rw [mul_div_cancel_left₀ _ hr₁.ne', pow_succ', mul_assoc, hmul_inv, mul_one]
      exact ⟨hsin_bound, hsin_half, cos_gt_inv_sqrt_two_of_sin_lt (hθ i0) hsin_half⟩
  exact fun i ↦ hstep i.val i.isLt

/-- Angular upper bound derived from Jordan's inequality `(2 / π) * θ ≤ sin θ` on `[0, π / 2]`. -/
theorem angle_lt_of_radialCorner {n k : ℕ} (hk : k ≤ n) {r₁ r : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r)
    {θ : Fin n → ℝ} (hθ : θ ∈ orthantAngleBox n) {c : Fin k → ℝ}
    (hc : ∀ i : Fin k, c i ≤ r₁ * (1 / Real.sqrt 2) ^ (i.val + 1))
    (hx : ∀ i : Fin k, orthantSpherical n r θ (Fin.castLE (by omega) i) < c i) (i : Fin k) :
    θ (Fin.castLE hk i) < (Real.pi / 2) * (c i / r₁) * (Real.sqrt 2) ^ i.val := by
  have hsin := (sin_lt_of_radialCorner hk hr₁ hr hθ hc hx i).1
  have hjord := Real.mul_le_sin (hθ (Fin.castLE hk i)).1.le (hθ (Fin.castLE hk i)).2.le
  have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hlt : θ (Fin.castLE hk i) ≤ (Real.pi / 2) * Real.sin (θ (Fin.castLE hk i)) := by
    calc
      θ (Fin.castLE hk i) = (Real.pi / 2) * (2 / Real.pi * θ (Fin.castLE hk i)) := by
        field_simp [Real.pi_pos.ne']
      _ ≤ (Real.pi / 2) * Real.sin (θ (Fin.castLE hk i)) :=
          mul_le_mul_of_nonneg_left hjord hpi.le
  calc
    θ (Fin.castLE hk i) ≤ (Real.pi / 2) * Real.sin (θ (Fin.castLE hk i)) := hlt
    _ < (Real.pi / 2) * ((c i / r₁) * (Real.sqrt 2) ^ i.val) := mul_lt_mul_of_pos_left hsin hpi
    _ = (Real.pi / 2) * (c i / r₁) * (Real.sqrt 2) ^ i.val := by ring

/-- The standard dyadic threshold `(1 / 2) ^ (n + 1)` implies the inductive threshold at
`r₁ = 1 / √2`. -/
theorem pow_half_le_inv_sqrt_two_pow {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ (i.val + 1) := by
  have h01 : (1 : ℝ) / Real.sqrt 2 ≤ 1 :=
    div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num)) (by positivity)
  have hhalf : (1 / 2 : ℝ) = (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [hhalf, ← pow_mul, ← pow_succ']
  exact pow_le_pow_of_le_one (by positivity) h01 (by omega)

/-! ### One-Dimensional Auxiliary Integrals -/

/-- Exact `ENNReal` power integral `∫⁻ t in (0, b), t ^ α = b ^ (α + 1) / (α + 1)` for `α > -1`. -/
theorem lintegral_rpow_Ioo {α b : ℝ} (hα : -1 < α) (hb : 0 < b) :
    ∫⁻ t in Set.Ioo (0 : ℝ) b, ENNReal.ofReal (t ^ α) =
      ENNReal.ofReal (b ^ (α + 1) / (α + 1)) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ α) (Set.Ioc 0 b) volume :=
    (intervalIntegral.intervalIntegrable_rpow' hα).1
  have hnonneg : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) b), 0 ≤ t ^ α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le α
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ← intervalIntegral.integral_of_le hb.le,
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]

/-- Product Fubini evaluation for `ENNReal` (`lintegral`) over a finite box `Set.univ.pi s`. -/
theorem lintegral_fin_pi_prod :
    ∀ {n : ℕ} (s : Fin n → Set ℝ) (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ θ in Set.univ.pi s, ∏ i : Fin n, f i (θ i) = ∏ i : Fin n, ∫⁻ t in s i, f i t
  | 0, s, _, _ => by
      have h : Set.univ.pi s = (Set.univ : Set (Fin 0 → ℝ)) := by ext x; simp
      have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        simpa [orthantAngleBox_zero] using volume_orthantAngleBox 0
      rw [h]; simp [hvol]
  | n + 1, s, f, hf => by
      have hmeas_eq : (volume : Measure (Fin (n + 1) → ℝ)).restrict (Set.univ.pi s) =
          Measure.pi (fun i : Fin (n + 1) ↦ (volume : Measure ℝ).restrict (s i)) :=
        Measure.restrict_pi_pi (μ := fun _ ↦ (volume : Measure ℝ)) s
      rw [hmeas_eq]
      set μ : Fin (n + 1) → Measure ℝ := fun i ↦ volume.restrict (s i)
      have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      have hsimp :
          (fun p : ℝ × (Fin n → ℝ) ↦ ∏ i : Fin (n + 1),
            f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm p i)) =
          fun p ↦ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
        ext ⟨a, y⟩
        rw [Fin.prod_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      rw [hsimp]
      have hf1 : AEMeasurable (fun y : Fin n → ℝ ↦ ∏ j : Fin n, f j.succ (y j))
          (Measure.pi fun j ↦ μ j.succ) :=
        (Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)).aemeasurable
      simp only [Fin.succAbove_zero]
      rw [lintegral_prod_mul (hf 0).aemeasurable hf1, Fin.prod_univ_succ]
      congr 1
      have hsub : Measure.pi (fun j : Fin n ↦ μ j.succ) =
          (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun j : Fin n ↦ s j.succ) :=
        (Measure.restrict_pi_pi (μ := fun _ : Fin n ↦ (volume : Measure ℝ))
          (fun j : Fin n ↦ s j.succ)).symm
      rw [hsub]
      exact lintegral_fin_pi_prod (fun j ↦ s j.succ) (fun j ↦ f j.succ) (fun j ↦ hf j.succ)

/-- Radial `u = r ^ 2` substitution for `lintegral` on `(r₁, r₂)`. -/
theorem lintegral_comp_sq_eq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Set.Ioo (r₁ ^ 2) (r₂ ^ 2), g u =
      ∫⁻ r in Set.Ioo r₁ r₂, ENNReal.ofReal (2 * r) * g (r ^ 2) := by
  have himg : (fun r : ℝ ↦ r ^ 2) '' Set.Ioo r₁ r₂ = Set.Ioo (r₁ ^ 2) (r₂ ^ 2) := by
    ext u; constructor
    · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
      exact ⟨sq_lt_sq' (by linarith) h1, sq_lt_sq' (by linarith) h2⟩
    · rintro ⟨h1, h2⟩
      have hu : 0 < u := lt_trans (sq_pos_of_pos hr₁) h1
      refine ⟨Real.sqrt u, ⟨?_, ?_⟩, Real.sq_sqrt hu.le⟩
      · rw [← Real.sqrt_sq hr₁.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
      · rw [← Real.sqrt_sq (lt_trans hr₁ hr).le]; exact Real.sqrt_lt_sqrt hu.le h2
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun r _ ↦ (hasDerivAt_pow 2 r).hasDerivWithinAt)
    (fun a ha b hb hab ↦ by
      have ha' : 0 ≤ a := (lt_trans hr₁ ha.1).le
      have hb' : 0 ≤ b := (lt_trans hr₁ hb.1).le
      nlinarith)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr_mem ↦ ?_
  have h2r : ((2 : ℕ) : ℝ) * r ^ (2 - 1) = 2 * r := by norm_num
  rw [h2r, abs_of_pos (mul_pos two_pos (lt_trans hr₁ hr_mem.1))]

theorem lintegral_comp_sq_le {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (g : ℝ → ℝ≥0∞) :
    ∫⁻ r in Set.Ioo r₁ r₂, g (r ^ 2) ≤
      ENNReal.ofReal (1 / (2 * r₁)) * ∫⁻ u in Set.Ioo (r₁ ^ 2) (r₂ ^ 2), g u := by
  have h2 : 0 < 2 * r₁ := mul_pos two_pos hr₁
  rw [lintegral_comp_sq_eq hr₁ hr g, ← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr_mem ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hge : (1 : ℝ) ≤ (1 / (2 * r₁)) * (2 * r) := by
    rw [one_div_mul_eq_div, one_le_div h2]; linarith [hr_mem.1]
  calc
    g (r ^ 2) = 1 * g (r ^ 2) := (one_mul _).symm
    _ ≤ ENNReal.ofReal (1 / (2 * r₁) * (2 * r)) * g (r ^ 2) := by
        gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hge

/-- Pulling back an `AEMeasurable` function along `r ↦ r²` on `(r₁, r₂)`. -/
theorem aemeasurable_comp_sq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (Set.Ioo (r₁ ^ 2) (r₂ ^ 2)))) :
    AEMeasurable (fun r : ℝ ↦ g (r ^ 2)) (volume.restrict (Set.Ioo r₁ r₂)) := by
  have hsq_cont : Continuous (fun r : ℝ ↦ r ^ 2) := continuous_pow 2
  have hmap_ac : Measure.map (fun r : ℝ ↦ r ^ 2) (volume.restrict (Set.Ioo r₁ r₂)) ≪
      volume.restrict (Set.Ioo (r₁ ^ 2) (r₂ ^ 2)) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
    rw [Measure.map_apply hsq_cont.measurable hs, Measure.restrict_apply (hsq_cont.measurable hs)]
    have hint : ∫⁻ u in Set.Ioo (r₁ ^ 2) (r₂ ^ 2), s.indicator 1 u = 0 := by
      rw [lintegral_indicator hs]; simp [hzero]
    rw [lintegral_comp_sq_eq hr₁ hr (s.indicator 1)] at hint
    have hpos : ∀ᵐ r ∂volume.restrict (Set.Ioo r₁ r₂),
        ENNReal.ofReal (2 * r) * s.indicator 1 (r ^ 2) = 0 :=
      (lintegral_eq_zero_iff (by fun_prop)).mp hint
    have hmem : ∀ᵐ r ∂volume.restrict (Set.Ioo r₁ r₂), r ∉ (fun r : ℝ ↦ r ^ 2) ⁻¹' s := by
      filter_upwards [hpos, ae_restrict_mem measurableSet_Ioo] with r hr1 hr2
      intro hrs
      have hne : ENNReal.ofReal (2 * r) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (mul_pos two_pos (lt_trans hr₁ hr2.1))).ne'
      simp only [Set.mem_preimage] at hrs
      rw [Set.indicator_of_mem hrs, Pi.one_apply, mul_one] at hr1
      exact hne hr1
    have hpre0 : (volume.restrict (Set.Ioo r₁ r₂)) ((fun r : ℝ ↦ r ^ 2) ⁻¹' s) = 0 := by
      have h0 := ae_iff.mp hmem
      have hset : {a : ℝ | ¬ a ∉ (fun r : ℝ ↦ r ^ 2) ⁻¹' s} = (fun r : ℝ ↦ r ^ 2) ⁻¹' s := by
        ext a; simp
      rwa [hset] at h0
    rw [Measure.restrict_apply (hsq_cont.measurable hs)] at hpre0
    exact hpre0
  exact (hg.mono_ac hmap_ac).comp_measurable hsq_cont.measurable


/-! ### Empty Full Corner -/

/-- If every coordinate of `x` is `< (1 / 2)^(n + 1)`, then `∑ (x j)² < 1 / 2`, so the full
corner set with `k = n + 1` is empty. -/
theorem radialCornerSet_eq_empty_of_small (n : ℕ) {c : Fin (n + 1) → ℝ}
    (hc : ∀ j, c j ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    radialCornerSet (n + 1) (n + 1) le_rfl (1 / 2) 2 c = ∅ := by
  have hnat : ∀ m : ℕ, 2 * (m + 1) < 4 ^ (m + 1) := by
    intro m; induction m with
    | zero => norm_num
    | succ k ih =>
        have _hpow : 4 ^ (k + 1 + 1) = 4 * 4 ^ (k + 1) := by ring
        omega
  have hhalf : ((n + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 < 1 / 2 := by
    have h1 : (2 : ℝ) * ((n + 1 : ℕ) : ℝ) < (4 : ℝ) ^ (n + 1) := by exact_mod_cast hnat n
    have hpow : ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 = ((4 : ℝ) ^ (n + 1))⁻¹ := by
      rw [← pow_mul, show (n + 1) * 2 = 2 * (n + 1) by omega, pow_mul,
        show (1 / 2 : ℝ) ^ 2 = 4⁻¹ by norm_num, inv_pow]
    rw [hpow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]; linarith
  ext x; simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hsum : ∑ j : Fin (n + 1), (x j) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 := by
    calc
      ∑ j : Fin (n + 1), (x j) ^ 2
        ≤ ∑ _j : Fin (n + 1), ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hpos : 0 < x j := hx.1.1 j
          have hlt : x j < (1 / 2 : ℝ) ^ (n + 1) := lt_of_lt_of_le (hx.2 j) (hc j)
          exact sq_le_sq' (by linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) by positivity]) hlt.le
      _ = ((n + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 := by simp
  linarith [hx.1.2.1, hhalf]


end PaperLib.MeasureTheory

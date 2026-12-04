module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
public import PaperLib.Probability.RandomWalk.LatticeWalk.GreenAsymptotics

import PaperLib.Probability.RandomWalk.LatticeWalk.EdgeworthExpansion
import PaperLib.Probability.RandomWalk.PolyaDimension
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Two-Dimensional Lattice Potential Kernel and Planar Hitting Asymptotics

We develop the potential kernel of the two-dimensional simple symmetric random walk on
`Fin 2 → ℤ`, prove its discrete Poisson equation, establish its logarithmic asymptotic expansion
with quantitative `O(|x|⁻²)` error, and deduce both the exact two-point hitting probability
formula before the origin and uniform lower bounds for hitting distant vertices on planar
`ℓ₁`-spheres.

## Main declarations

* `SimpleGraph.latticeGraph_eq_intLatticeGraph` — exact equality between
  `SimpleGraph.latticeGraph d` and `SimpleGraph.intLatticeGraph d` on `Fin d → ℤ`.
* `ProbabilityTheory.latticePotentialKernel` — the 2D lattice potential kernel
  `a(x) = ∫ t in Set.Ioi 0, (contSrw 2 t 0 - contSrw 2 t x)` on `Fin 2 → ℤ`.
* `ProbabilityTheory.integrableOn_contSrw_two_zero_sub` — integrability of
  `t ↦ contSrw 2 t 0 - contSrw 2 t x` on `Set.Ioi 0` for all `x : Fin 2 → ℤ`.
* `ProbabilityTheory.sum_neighborFinset_latticePotentialKernel_sub` and
  `ProbabilityTheory.integral_latticeWalk_latticePotentialKernel_sub` — discrete Poisson
  equation `(P a)(x) - a(x) = δ₀(x)` in neighbor-sum and Markov-kernel integral forms.
* `ProbabilityTheory.latticePotentialConst2D` — the explicit 2D lattice potential constant `κ₂`.
* `ProbabilityTheory.exists_latticePotentialKernel_asymptotic` — logarithmic asymptotic
  expansion `a(x) = (2 / π) log |x| + κ₂ + O(|x|⁻²)` for all `x ≠ 0`.
* `ProbabilityTheory.tendsto_latticePotentialKernel_sub_cofinite` — asymptotic vanishing of
  potential-kernel differences `a(x - z) - a(x) → 0` along `Filter.cofinite`.
* `ProbabilityTheory.latticeWalk_two_hitBeforeProb_singleton_origin` — exact hitting probability
  `ℙₓ(τᵧ < τ₀) = (a(x) + a(y) - a(x - y)) / (2 a(y))` for `y ≠ 0` on `ℤ²`.
* `ProbabilityTheory.exists_planar_hitBeforeProb_origin_lower` — uniform lower bound on
  `(latticeWalk 2).hitBeforeProb {x₂} {0} x₁` between vertices at comparable `ℓ₁`-radii `⌊N⌋₊`
  and `⌊λ N⌋₊` (`λ > 11 / 10`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability PaperLib.ProbabilityTheory
open scoped ENNReal Topology

/-! ### Section 1: Graph Bridge -/

namespace SimpleGraph

/-- Exact equality between `SimpleGraph.latticeGraph d` and `SimpleGraph.intLatticeGraph d` on
`Fin d → ℤ`. -/
@[simp, grind =]
theorem latticeGraph_eq_intLatticeGraph (d : ℕ) :
    SimpleGraph.latticeGraph d = SimpleGraph.intLatticeGraph d := by
  ext x y
  rw [latticeGraph_adj_iff_sum_abs_sub_eq_one, intLatticeGraph_adj]

end SimpleGraph

namespace ProbabilityTheory

/-! ### Section 2: Two-Dimensional Lattice Potential Kernel -/

section PotentialKernel

/-- The two-dimensional simple symmetric random walk potential kernel on `Fin 2 → ℤ`,
defined by `a(x) = ∫ t in Set.Ioi 0, (contSrw 2 t 0 - contSrw 2 t x)`. -/
def latticePotentialKernel (x : Fin 2 → ℤ) : ℝ :=
  ∫ t in Ioi 0, (contSrw 2 t 0 - contSrw 2 t x)

/-- Definitional expansion of `latticePotentialKernel`. -/
theorem latticePotentialKernel_def (x : Fin 2 → ℤ) :
    latticePotentialKernel x = ∫ t in Ioi 0, (contSrw 2 t 0 - contSrw 2 t x) := (rfl)

private lemma contSrw_two_eq_mul (t : ℝ) (x : Fin 2 → ℤ) :
    contSrw 2 t x = contSrw1D (t / 2) (x 0) * contSrw1D (t / 2) (x 1) := by
  rw [contSrw_def, Fin.prod_univ_two, Nat.cast_ofNat]

private lemma contSrw_two_zero_eq_sq (t : ℝ) :
    contSrw 2 t 0 = contSrw1D (t / 2) 0 ^ 2 := by
  rw [contSrw_two_eq_mul, Pi.zero_apply, Pi.zero_apply, sq]

private lemma contSrw1D_le_zero (s : ℝ) (k : ℤ) : contSrw1D s k ≤ contSrw1D s 0 := by
  rw [contSrw1D_def, contSrw1D_def, Int.cast_zero]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ _ ↦ ?_) (by positivity)
  rw [zero_mul, Real.cos_zero, mul_one]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)

private lemma contSrw1D_lt_zero {k : ℤ} (hk : k ≠ 0) (s : ℝ) :
    contSrw1D s k < contSrw1D s 0 := by
  suffices 0 < contSrw1D s 0 - contSrw1D s k by linarith
  rw [contSrw1D_def, contSrw1D_def, Int.cast_zero, ← mul_sub,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine mul_pos (by positivity) ?_
  simp_rw [zero_mul]
  let g : ℝ → ℝ := fun θ ↦
    Real.exp (-s * (1 - Real.cos θ)) * Real.cos 0 -
      Real.exp (-s * (1 - Real.cos θ)) * Real.cos ((k : ℝ) * θ)
  have hg_nonneg : ∀ θ ∈ Ioc (-Real.pi) Real.pi, 0 ≤ g θ := fun θ _ ↦ by
    dsimp [g]; rw [← mul_sub, Real.cos_zero]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one _))
  let θ₀ : ℝ := Real.pi / (2 * (k.natAbs : ℝ))
  have hk_pos : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hθ₀_le : θ₀ ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hcos0 : Real.cos ((k : ℝ) * θ₀) = 0 := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos hθ₀_pos,
      show |(k : ℝ)| = (k.natAbs : ℝ) by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]]
    have hkne : (k.natAbs : ℝ) ≠ 0 := by positivity
    rw [show (k.natAbs : ℝ) * θ₀ = Real.pi / 2 by
      change (k.natAbs : ℝ) * (Real.pi / _) = _; field_simp]
    exact Real.cos_pi_div_two
  refine intervalIntegral.integral_pos (by linarith [Real.pi_pos]) (by fun_prop)
    hg_nonneg ⟨θ₀, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  change 0 < Real.exp (-s * (1 - Real.cos θ₀)) * Real.cos 0 -
    Real.exp (-s * (1 - Real.cos θ₀)) * Real.cos ((k : ℝ) * θ₀)
  rw [Real.cos_zero, hcos0, mul_one, mul_zero, sub_zero]
  exact Real.exp_pos _

private lemma latticeEdgeworthIntegrand_two_eq (s : ℝ) (x : Fin 2 → ℤ) :
    latticeEdgeworthIntegrand 2 x s =
      (2 * Real.pi * s)⁻¹ * Real.exp (-latticeNormSq x / (2 * s)) *
        (1 + (hermite4 ((x 0 : ℝ) / Real.sqrt s) + hermite4 ((x 1 : ℝ) / Real.sqrt s)) /
          (24 * s)) := by
  rw [latticeEdgeworthIntegrand_def, Nat.cast_ofNat,
    show -(2 : ℝ) / 2 = -1 by ring, Real.rpow_neg_one, ← latticeNormSq_def, Fin.sum_univ_two]

private lemma abs_hermite4_two_le {s : ℝ} (hs : 0 < s) (x : Fin 2 → ℤ) :
    |hermite4 ((x 0 : ℝ) / Real.sqrt s) + hermite4 ((x 1 : ℝ) / Real.sqrt s)| ≤
      latticeNormSq x ^ 2 / s ^ 2 + 6 * latticeNormSq x / s + 6 := by
  rw [hermite4_def, hermite4_def, div_pow, div_pow, div_pow, div_pow, Real.sq_sqrt hs.le,
    show Real.sqrt s ^ 4 = s ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hs.le]]
  have hR2 : (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 = latticeNormSq x := by
    rw [latticeNormSq_def, Fin.sum_univ_two]
  have hx4 : (x 0 : ℝ) ^ 4 + (x 1 : ℝ) ^ 4 ≤ latticeNormSq x ^ 2 := by
    nlinarith [sq_nonneg (x 0 : ℝ), sq_nonneg (x 1 : ℝ), hR2]
  have hdiv4 : ((x 0 : ℝ) ^ 4 + (x 1 : ℝ) ^ 4) / s ^ 2 ≤ latticeNormSq x ^ 2 / s ^ 2 :=
    div_le_div_of_nonneg_right hx4 (by positivity)
  have hsum2 : 6 * ((x 0 : ℝ) ^ 2 / s) + 6 * ((x 1 : ℝ) ^ 2 / s) = 6 * latticeNormSq x / s := by
    rw [← hR2]; ring
  have hnn4 : 0 ≤ ((x 0 : ℝ) ^ 4 + (x 1 : ℝ) ^ 4) / s ^ 2 :=
    div_nonneg (by positivity) (by positivity)
  have hnn2 : 0 ≤ 6 * latticeNormSq x / s :=
    div_nonneg (mul_nonneg (by positivity) (latticeNormSq_nonneg x)) hs.le
  have hsplit := add_div ((x 0 : ℝ) ^ 4) ((x 1 : ℝ) ^ 4) (s ^ 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma integrableOn_prod_sub_gaussian_Ioi_one (x : Fin 2 → ℤ) :
    IntegrableOn (fun s : ℝ ↦
      contSrw1D s (x 0) * contSrw1D s (x 1) -
        (2 * Real.pi * s)⁻¹ * Real.exp (-latticeNormSq x / (2 * s))) (Ioi 1) volume := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hEdg⟩ := exists_prod_contSrw1D_edgeworth_bound (d := 2) le_rfl
  set Hmax : ℝ := latticeNormSq x ^ 2 + 6 * latticeNormSq x + 6
  set K : ℝ := C₁ + C₂ + Hmax
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul K).mono'
    ((by fun_prop : Measurable _).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
  have hs1 : 1 ≤ s := hs.le
  have hs_pos : 0 < s := by linarith
  have hex := hEdg hs1 x
  rw [Fin.prod_univ_two, Nat.cast_ofNat, show -(2 : ℝ) / 2 - 2 = -3 by norm_num,
    show -(2 : ℝ) / 2 - 3 = -4 by norm_num] at hex
  have hexp4 : Real.exp (-(∑ j : Fin 2, (x j : ℝ) ^ 2) / (4 * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hs32 : s ^ (-3 : ℝ) ≤ s ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  have hs42 : s ^ (-4 : ℝ) ≤ s ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  have hex' : |contSrw1D s (x 0) * contSrw1D s (x 1) - latticeEdgeworthIntegrand 2 x s| ≤
      (C₁ + C₂) * s ^ (-2 : ℝ) := by
    nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ C₁ * s ^ (-3 : ℝ)) hexp4]
  have hsub_le : |latticeEdgeworthIntegrand 2 x s -
      (2 * Real.pi * s)⁻¹ * Real.exp (-latticeNormSq x / (2 * s))| ≤ Hmax * s ^ (-2 : ℝ) := by
    rw [latticeEdgeworthIntegrand_two_eq s x]
    set E : ℝ := Real.exp (-latticeNormSq x / (2 * s))
    set H : ℝ := hermite4 ((x 0 : ℝ) / Real.sqrt s) + hermite4 ((x 1 : ℝ) / Real.sqrt s)
    have hE_pos : 0 < E := Real.exp_pos _
    have hE_le1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (latticeNormSq_nonneg x) (by positivity)))
    have hH_le : |H| ≤ Hmax := by
      refine (abs_hermite4_two_le hs_pos x).trans ?_
      dsimp [Hmax]
      have hsq1 : 1 ≤ s ^ 2 := by nlinarith
      have h1 : latticeNormSq x ^ 2 / s ^ 2 ≤ latticeNormSq x ^ 2 :=
        div_le_self (by positivity) hsq1
      have h2 : 6 * latticeNormSq x / s ≤ 6 * latticeNormSq x :=
        div_le_self (mul_nonneg (by positivity) (latticeNormSq_nonneg x)) hs1
      linarith
    have hs_inv2 : s⁻¹ * s⁻¹ = s ^ (-2 : ℝ) := by
      rw [← mul_inv, ← sq, ← Real.rpow_natCast, ← Real.rpow_neg hs_pos.le]; norm_num
    rw [show (2 * Real.pi * s)⁻¹ * E * (1 + H / (24 * s)) - (2 * Real.pi * s)⁻¹ * E =
        (2 * Real.pi * s)⁻¹ * E * (H / (24 * s)) by ring,
      abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi * s)⁻¹), abs_of_pos hE_pos,
      abs_div, abs_of_pos (by positivity : 0 < 24 * s)]
    calc (2 * Real.pi * s)⁻¹ * E * (|H| / (24 * s))
        ≤ (2 * Real.pi * s)⁻¹ * 1 * (Hmax / (24 * s)) := by gcongr
      _ = Hmax / (48 * Real.pi) * (s⁻¹ * s⁻¹) := by field_simp; ring
      _ ≤ Hmax * (s⁻¹ * s⁻¹) := mul_le_mul_of_nonneg_right
          (div_le_self ((abs_nonneg H).trans hH_le) (by linarith [Real.two_le_pi])) (by positivity)
      _ = Hmax * s ^ (-2 : ℝ) := by rw [hs_inv2]
  rw [Real.norm_eq_abs, show contSrw1D s (x 0) * contSrw1D s (x 1) -
      (2 * Real.pi * s)⁻¹ * Real.exp (-latticeNormSq x / (2 * s)) =
    (contSrw1D s (x 0) * contSrw1D s (x 1) - latticeEdgeworthIntegrand 2 x s) +
      (latticeEdgeworthIntegrand 2 x s -
        (2 * Real.pi * s)⁻¹ * Real.exp (-latticeNormSq x / (2 * s))) by ring]
  have htri := abs_add_le
    (contSrw1D s (x 0) * contSrw1D s (x 1) - latticeEdgeworthIntegrand 2 x s)
    (latticeEdgeworthIntegrand 2 x s -
      (2 * Real.pi * s)⁻¹ * Real.exp (-latticeNormSq x / (2 * s)))
  dsimp [K]; linarith

private lemma integrableOn_one_sub_exp_div_Ioi_one {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-r / (2 * s))) / s) (Ioi 1) volume := by
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul r).mono'
    ((by fun_prop : Measurable _).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
  have hs_pos : 0 < s := by linarith
  have he_le : Real.exp (-r / (2 * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have he_ge : 1 - r / (2 * s) ≤ Real.exp (-r / (2 * s)) := by
    simpa [sub_eq_add_neg, add_comm, neg_div] using Real.add_one_le_exp (-r / (2 * s))
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by linarith), abs_of_pos hs_pos]
  calc (1 - Real.exp (-r / (2 * s))) / s
      ≤ (r / (2 * s)) / s := div_le_div_of_nonneg_right (by linarith) hs_pos.le
    _ = (r / 2) * (s * s)⁻¹ := by field_simp
    _ ≤ r * (s * s)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = r * s ^ (-2 : ℝ) := by
        rw [← sq, ← Real.rpow_natCast, ← Real.rpow_neg hs_pos.le]; norm_num

private lemma integrableOn_contSrw1D_sq_sub_mul_Ioi_one (x : Fin 2 → ℤ) :
    IntegrableOn (fun s : ℝ ↦ contSrw1D s 0 ^ 2 - contSrw1D s (x 0) * contSrw1D s (x 1))
      (Ioi 1) volume := by
  have h0 := integrableOn_prod_sub_gaussian_Ioi_one 0
  simp only [Pi.zero_apply, latticeNormSq_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
    ← sq] at h0
  have hx := integrableOn_prod_sub_gaussian_Ioi_one x
  have hg : IntegrableOn (fun s : ℝ ↦ (2 * Real.pi)⁻¹ *
      ((1 - Real.exp (-latticeNormSq x / (2 * s))) / s)) (Ioi 1) volume :=
    (integrableOn_one_sub_exp_div_Ioi_one (latticeNormSq_nonneg x)).const_mul _
  exact IntegrableOn.congr_fun ((h0.sub hx).add hg)
    (fun s (hs : 1 < s) ↦ by
      have hs_ne : s ≠ 0 := by linarith
      simp only [Pi.add_apply, Pi.sub_apply]
      field_simp [Real.pi_ne_zero, hs_ne]; ring) measurableSet_Ioi

private lemma integrableOn_contSrw1D_sq_sub_mul (x : Fin 2 → ℤ) :
    IntegrableOn (fun s : ℝ ↦ contSrw1D s 0 ^ 2 - contSrw1D s (x 0) * contSrw1D s (x 1))
      (Ioi 0) volume := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact ((by fun_prop : Continuous fun s : ℝ ↦
    contSrw1D s 0 ^ 2 - contSrw1D s (x 0) * contSrw1D s (x 1)).integrableOn_Ioc).union
    (integrableOn_contSrw1D_sq_sub_mul_Ioi_one x)

/-- Integrability of `t ↦ contSrw 2 t 0 - contSrw 2 t x` on `Set.Ioi 0` for all `x : Fin 2 → ℤ`. -/
theorem integrableOn_contSrw_two_zero_sub (x : Fin 2 → ℤ) :
    IntegrableOn (fun t : ℝ ↦ contSrw 2 t 0 - contSrw 2 t x) (Ioi 0) volume := by
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun s : ℝ ↦ contSrw1D s 0 ^ 2 - contSrw1D s (x 0) * contSrw1D s (x 1)) 0
    (by positivity : (0 : ℝ) < 2⁻¹)).mpr
    (by simpa only [mul_zero] using integrableOn_contSrw1D_sq_sub_mul x)
  exact IntegrableOn.congr_fun h (fun t _ ↦ by
    rw [contSrw_two_zero_eq_sq, contSrw_two_eq_mul]; ring_nf) measurableSet_Ioi

/-- Rescaled 1D-product integral representation of `latticePotentialKernel`. -/
theorem latticePotentialKernel_eq_two_mul_integral (x : Fin 2 → ℤ) :
    latticePotentialKernel x =
      2 * ∫ s in Ioi 0, (contSrw1D s 0 ^ 2 - contSrw1D s (x 0) * contSrw1D s (x 1)) := by
  rw [latticePotentialKernel_def]
  have hcongr : ∫ t in Ioi (0 : ℝ), (contSrw 2 t 0 - contSrw 2 t x) =
      ∫ t in Ioi (0 : ℝ),
        (contSrw1D (2⁻¹ * t) 0 ^ 2 - contSrw1D (2⁻¹ * t) (x 0) * contSrw1D (2⁻¹ * t) (x 1)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [contSrw_two_zero_eq_sq, contSrw_two_eq_mul]; ring_nf
  rw [hcongr, integral_comp_mul_left_Ioi
    (fun s ↦ contSrw1D s 0 ^ 2 - contSrw1D s (x 0) * contSrw1D s (x 1)) 0
    (by positivity : (0 : ℝ) < 2⁻¹)]
  simp [smul_eq_mul]

/-- The 2D potential kernel vanishes at the origin. -/
@[simp, grind =]
theorem latticePotentialKernel_zero : latticePotentialKernel 0 = 0 := by
  simp [latticePotentialKernel_def]

/-- Reflection symmetry `a(-x) = a(x)` of `latticePotentialKernel`. -/
@[simp, grind =]
theorem latticePotentialKernel_neg (x : Fin 2 → ℤ) :
    latticePotentialKernel (-x) = latticePotentialKernel x := by
  simp [latticePotentialKernel_def]

/-- Coordinate-swap invariance of `latticePotentialKernel`. -/
theorem latticePotentialKernel_comp_swap (x : Fin 2 → ℤ) :
    latticePotentialKernel (x ∘ Equiv.swap 0 1) = latticePotentialKernel x := by
  rw [latticePotentialKernel_eq_two_mul_integral, latticePotentialKernel_eq_two_mul_integral]
  congr 2; ext s; simp [mul_comm]

/-- Nonnegativity `0 ≤ latticePotentialKernel x` for all `x : Fin 2 → ℤ`. -/
theorem latticePotentialKernel_nonneg (x : Fin 2 → ℤ) : 0 ≤ latticePotentialKernel x := by
  rw [latticePotentialKernel_eq_two_mul_integral]
  refine mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_)
  rw [sub_nonneg, sq]
  exact mul_le_mul (contSrw1D_le_zero s (x 0)) (contSrw1D_le_zero s (x 1))
    (contSrw1D_pos hs (x 1)).le (contSrw1D_pos hs 0).le

/-- Strict positivity `0 < latticePotentialKernel x` for every nonzero `x : Fin 2 → ℤ`. -/
theorem latticePotentialKernel_pos {x : Fin 2 → ℤ} (hx : x ≠ 0) :
    0 < latticePotentialKernel x := by
  rw [latticePotentialKernel_eq_two_mul_integral]
  refine mul_pos zero_lt_two ?_
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  let g : ℝ → ℝ := fun s ↦ contSrw1D s 0 ^ 2 - contSrw1D s (x 0) * contSrw1D s (x 1)
  have hg_pos : ∀ {s : ℝ}, 0 < s → 0 < g s := fun {s} hs ↦ by
    dsimp [g]
    have h0p := contSrw1D_pos hs 0
    have hx0p := contSrw1D_pos hs (x 0)
    have hx1p := contSrw1D_pos hs (x 1)
    have hx0le := contSrw1D_le_zero s (x 0)
    have hx1le := contSrw1D_le_zero s (x 1)
    rcases hx01 with h0 | h1
    · have := contSrw1D_lt_zero h0 s; nlinarith
    · have := contSrw1D_lt_zero h1 s; nlinarith
  have hg_int := integrableOn_contSrw1D_sq_sub_mul x
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hg_int.mono_set Ioc_subset_Ioi_self) (hg_int.mono_set (Ioi_subset_Ioi zero_le_one))]
  have h1 : 0 < ∫ s in Ioc (0 : ℝ) 1, g s := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_pos zero_lt_one
      (Continuous.continuousOn (by dsimp [g]; fun_prop))
      (fun s hs ↦ (hg_pos hs.1).le) ⟨1 / 2, by norm_num, hg_pos (by positivity)⟩
  have h2 : 0 ≤ ∫ s in Ioi (1 : ℝ), g s :=
    setIntegral_nonneg measurableSet_Ioi fun s (hs : 1 < s) ↦ (hg_pos (zero_lt_one.trans hs)).le
  linarith

end PotentialKernel

/-! ### Section 3: Discrete Poisson Equation on `ℤ²` -/

section PoissonEquation

private lemma sum_neighborFinset_latticeGraph_eq {d : ℕ} {α : Type*} [AddCommMonoid α]
    (x : Fin d → ℤ) (f : (Fin d → ℤ) → α) :
    ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, f y =
      ∑ i : Fin d, (f (x + Pi.single i 1) + f (x - Pi.single i 1)) := by
  rw [SimpleGraph.neighborFinset_latticeGraph, Finset.sum_image
    (fun p _ q _ h ↦ latticeSignedBasis_injective d (add_left_cancel h)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, latticeSignedBasis_def, latticeSignedBasis_def]
  simp [sub_eq_add_neg, Pi.single_neg]

private lemma card_neighborFinset_latticeGraph_two (x : Fin 2 → ℤ) :
    ((SimpleGraph.latticeGraph 2).neighborFinset x).card = 4 := by
  rw [SimpleGraph.neighborFinset_latticeGraph, Finset.card_image_of_injective _
    (fun p q h ↦ latticeSignedBasis_injective 2 (add_left_cancel h))]
  decide

private lemma integrable_sum_dirac_pm {d : ℕ} (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ)
    (s : Finset (Fin d)) :
    Integrable f (∑ i ∈ s, (Measure.dirac (x + Pi.single i 1) +
      Measure.dirac (x - Pi.single i 1))) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).add_measure ih

/-- Every real-valued function on `Fin d → ℤ` is integrable against the finitely supported step
distribution `latticeWalk d x`. -/
theorem integrable_latticeWalk (d : ℕ) [NeZero d] (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    Integrable f (latticeWalk d x) := by
  rw [latticeWalk_apply_eq_sum]
  exact (integrable_sum_dirac_pm f x Finset.univ).smul_measure (ENNReal.inv_ne_top.mpr
    (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d))))

/-- Expectation under `latticeWalk d x` equals the uniform average over
`(SimpleGraph.latticeGraph d).neighborFinset x`. -/
theorem integral_latticeWalk_eq_sum_neighborFinset (d : ℕ) [NeZero d]
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    ∫ y, f y ∂(latticeWalk d x) =
      (2 * (d : ℝ))⁻¹ * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, f y := by
  have hsum : ∀ s : Finset (Fin d),
      (∫ y, f y ∂(∑ i ∈ s, (Measure.dirac (x + Pi.single i 1) +
        Measure.dirac (x - Pi.single i 1)))) =
        ∑ i ∈ s, (f (x + Pi.single i 1) + f (x - Pi.single i 1)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure ((integrable_dirac (by simp)).add_measure
          (integrable_dirac (by simp))) (integrable_sum_dirac_pm f x s),
        integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
        integral_dirac, integral_dirac, ih]
  rw [latticeWalk_apply_eq_sum, integral_smul_measure, hsum,
    sum_neighborFinset_latticeGraph_eq, smul_eq_mul]
  congr 1
  rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]

private lemma hasDerivAt_contSrw1D (k : ℤ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ contSrw1D s k)
      ((contSrw1D s₀ (k + 1) + contSrw1D s₀ (k - 1)) / 2 - contSrw1D s₀ k) s₀ := by
  let F : ℝ → ℝ → ℝ := fun s θ ↦
    Real.exp (s * -(1 - Real.cos θ)) * Real.cos ((k : ℝ) * θ)
  let F' : ℝ → ℝ → ℝ := fun s θ ↦
    -(1 - Real.cos θ) * Real.exp (s * -(1 - Real.cos θ)) * Real.cos ((k : ℝ) * θ)
  let B : ℝ := 2 * Real.exp (2 * (|s₀| + 1))
  have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := s₀) (s := Metric.ball s₀ 1)
    (a := -Real.pi) (b := Real.pi) (μ := volume) (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s ↦ (Continuous.aestronglyMeasurable (by dsimp [F]; fun_prop)))
    ((by dsimp [F]; fun_prop : Continuous (F s₀)).intervalIntegrable _ _)
    (Continuous.aestronglyMeasurable (by dsimp [F']; fun_prop))
    (ae_of_all _ fun θ _ s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hneg_s : -s ≤ |s₀| + 1 := by linarith [abs_lt.mp hs, neg_abs_le s₀]
      have h1cos_nn : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
      have h1cos_le : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
      have hexp_le : Real.exp (s * -(1 - Real.cos θ)) ≤ Real.exp (2 * (|s₀| + 1)) :=
        Real.exp_le_exp.mpr (by nlinarith [abs_nonneg s₀])
      rw [Real.norm_eq_abs]
      dsimp [F', B]
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg h1cos_nn, abs_of_pos (Real.exp_pos _)]
      calc (1 - Real.cos θ) * Real.exp (s * -(1 - Real.cos θ)) * |Real.cos ((k : ℝ) * θ)|
          ≤ 2 * Real.exp (2 * (|s₀| + 1)) * 1 := by gcongr; exact Real.abs_cos_le_one _
        _ = 2 * Real.exp (2 * (|s₀| + 1)) := mul_one _)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ s _ ↦
      ((((hasDerivAt_id' s).mul_const (-(1 - Real.cos θ))).exp.mul_const
        (Real.cos ((k : ℝ) * θ))).congr_deriv (by dsimp [F']; ring)))).2
  have hscale := hderiv.const_mul (2 * Real.pi)⁻¹
  have hfun : (fun s : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, F s θ) =
      fun s : ℝ ↦ contSrw1D s k := funext fun s ↦ by
    rw [contSrw1D_def]; congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [F]; congr 2; ring
  rw [hfun] at hscale
  refine hscale.congr_deriv ?_
  let f1 : ℝ → ℝ := fun θ ↦ Real.exp (-s₀ * (1 - Real.cos θ)) * Real.cos (((k + 1 : ℤ) : ℝ) * θ)
  let f2 : ℝ → ℝ := fun θ ↦ Real.exp (-s₀ * (1 - Real.cos θ)) * Real.cos (((k - 1 : ℤ) : ℝ) * θ)
  let f0 : ℝ → ℝ := fun θ ↦ Real.exp (-s₀ * (1 - Real.cos θ)) * Real.cos ((k : ℝ) * θ)
  have hf1 : IntervalIntegrable f1 volume (-Real.pi) Real.pi :=
    (by dsimp [f1]; fun_prop : Continuous f1).intervalIntegrable _ _
  have hf2 : IntervalIntegrable f2 volume (-Real.pi) Real.pi :=
    (by dsimp [f2]; fun_prop : Continuous f2).intervalIntegrable _ _
  have hf0 : IntervalIntegrable f0 volume (-Real.pi) Real.pi :=
    (by dsimp [f0]; fun_prop : Continuous f0).intervalIntegrable _ _
  have htrig (θ : ℝ) : F' s₀ θ = (f1 θ + f2 θ) / 2 - f0 θ := by
    dsimp [F', f1, f2, f0]; push_cast
    rw [mul_neg, ← neg_mul, add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub]; ring
  rw [intervalIntegral.integral_congr (fun θ _ ↦ htrig θ),
    intervalIntegral.integral_sub ((hf1.add hf2).div_const 2) hf0,
    intervalIntegral.integral_div, intervalIntegral.integral_add hf1 hf2,
    contSrw1D_def, contSrw1D_def, contSrw1D_def]
  dsimp [f1, f2, f0]; ring

private lemma hasDerivAt_contSrw_two (x : Fin 2 → ℤ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ contSrw 2 u x)
      ((1 / 4 : ℝ) * (∑ y ∈ (SimpleGraph.latticeGraph 2).neighborFinset x, contSrw 2 t y) -
        contSrw 2 t x) t := by
  have hd0 := (hasDerivAt_contSrw1D (x 0) (t / 2)).comp t ((hasDerivAt_id' t).div_const 2)
  have hd1 := (hasDerivAt_contSrw1D (x 1) (t / 2)).comp t ((hasDerivAt_id' t).div_const 2)
  have hprod := hd0.mul hd1
  have hfun : ((fun s ↦ contSrw1D s (x 0)) ∘ fun u ↦ u / 2) *
      ((fun s ↦ contSrw1D s (x 1)) ∘ fun u ↦ u / 2) = fun u ↦ contSrw 2 u x :=
    funext fun u ↦ (contSrw_two_eq_mul u x).symm
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  rw [sum_neighborFinset_latticeGraph_eq, Fin.sum_univ_two]
  simp only [Function.comp_apply, contSrw_two_eq_mul, Pi.add_apply, Pi.sub_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, sub_zero]
  ring

private lemma tendsto_contSrw_two_atTop_zero (x : Fin 2 → ℤ) :
    Tendsto (fun T : ℝ ↦ contSrw 2 T x) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hEdg⟩ := exists_prod_contSrw1D_edgeworth_bound (d := 2) le_rfl
  have hsq_le : ∀ {s : ℝ}, 1 ≤ s → contSrw1D s 0 ^ 2 ≤ (C₁ + C₂ + 2) * s⁻¹ := fun {s} hs ↦ by
    have hs_pos : 0 < s := by linarith
    have he0 := (abs_le.mp (hEdg hs 0)).2
    rw [Fin.prod_univ_two, Pi.zero_apply, Pi.zero_apply, ← sq, Nat.cast_ofNat,
      show -(2 : ℝ) / 2 - 2 = -3 by norm_num, show -(2 : ℝ) / 2 - 3 = -4 by norm_num] at he0
    have hexp_le1 : Real.exp (-(∑ j : Fin 2, ((0 : Fin 2 → ℤ) j : ℝ) ^ 2) / (4 * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by simp)
    have hs31 : s ^ (-3 : ℝ) ≤ s⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
    have hs41 : s ^ (-4 : ℝ) ≤ s⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
    have hmain : latticeEdgeworthIntegrand 2 0 s ≤ 2 * s⁻¹ := by
      rw [latticeEdgeworthIntegrand_two_eq s 0]
      simp only [Pi.zero_apply, Int.cast_zero, zero_div, hermite4_zero, latticeNormSq_zero,
        neg_zero, Real.exp_zero, mul_one]
      have h1 : 1 + (3 + 3) / (24 * s) ≤ 2 := by
        linarith [div_le_one_of_le₀ (by linarith : (3 + 3 : ℝ) ≤ 24 * s) (by positivity)]
      have h2 : (2 * Real.pi * s)⁻¹ ≤ s⁻¹ := by
        rw [mul_inv]
        exact mul_le_of_le_one_left (by positivity)
          (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))
      exact (mul_le_mul h2 h1 (by positivity) (by positivity)).trans_eq (mul_comm _ _)
    nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ C₁ * s ^ (-3 : ℝ)) hexp_le1]
  have hdom : Tendsto (fun T : ℝ ↦ 2 * (C₁ + C₂ + 2) * T⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 * (C₁ + C₂ + 2))
  refine squeeze_zero'
    ((eventually_ge_atTop (2 : ℝ)).mono fun T hT ↦ contSrw_nonneg (by linarith) x)
    ((eventually_ge_atTop (2 : ℝ)).mono fun T hT ↦ ?_) hdom
  have hs_pos : 0 < T / 2 := by linarith
  calc contSrw 2 T x
      = contSrw1D (T / 2) (x 0) * contSrw1D (T / 2) (x 1) := contSrw_two_eq_mul T x
    _ ≤ contSrw1D (T / 2) 0 * contSrw1D (T / 2) 0 :=
        mul_le_mul (contSrw1D_le_zero _ _) (contSrw1D_le_zero _ _)
          (contSrw1D_pos hs_pos _).le (contSrw1D_pos hs_pos 0).le
    _ = contSrw1D (T / 2) 0 ^ 2 := (sq _).symm
    _ ≤ (C₁ + C₂ + 2) * (T / 2)⁻¹ := hsq_le (by linarith)
    _ = 2 * (C₁ + C₂ + 2) * T⁻¹ := by field_simp

/-- Discrete Poisson equation for `latticePotentialKernel` in neighbor-sum form:
`(1 / 4) * ∑_{y ~ x} a(y) - a(x) = δ₀(x)`. -/
theorem sum_neighborFinset_latticePotentialKernel_sub (x : Fin 2 → ℤ) :
    (1 / 4 : ℝ) * (∑ y ∈ (SimpleGraph.latticeGraph 2).neighborFinset x,
      latticePotentialKernel y) - latticePotentialKernel x = if x = 0 then 1 else 0 := by
  let aTrunc : ℝ → (Fin 2 → ℤ) → ℝ := fun T z ↦
    ∫ t in (0 : ℝ)..T, (contSrw 2 t 0 - contSrw 2 t z)
  let e0 : Fin 2 → ℤ := Pi.single 0 1
  let e1 : Fin 2 → ℤ := Pi.single 1 1
  have hsum_nb (f : (Fin 2 → ℤ) → ℝ) :
      ∑ y ∈ (SimpleGraph.latticeGraph 2).neighborFinset x, f y =
        (f (x + e0) + f (x - e0)) + (f (x + e1) + f (x - e1)) := by
    rw [sum_neighborFinset_latticeGraph_eq, Fin.sum_univ_two]
  have htrunc_eq : ∀ T : ℝ,
      (1 / 4 : ℝ) * ((aTrunc T (x + e0) + aTrunc T (x - e0)) +
        (aTrunc T (x + e1) + aTrunc T (x - e1))) - aTrunc T x =
        contSrw 2 0 x - contSrw 2 T x := fun T ↦ by
    have hint_z (z : Fin 2 → ℤ) :
        IntervalIntegrable (fun t : ℝ ↦ contSrw 2 t 0 - contSrw 2 t z) volume 0 T :=
      ((continuous_contSrw 2 0).sub (continuous_contSrw 2 z)).intervalIntegrable 0 T
    rw [← intervalIntegral.integral_add (hint_z (x + e0)) (hint_z (x - e0)),
      ← intervalIntegral.integral_add (hint_z (x + e1)) (hint_z (x - e1)),
      ← intervalIntegral.integral_add
        ((hint_z (x + e0)).add (hint_z (x - e0))) ((hint_z (x + e1)).add (hint_z (x - e1))),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((((hint_z (x + e0)).add (hint_z (x - e0))).add
          ((hint_z (x + e1)).add (hint_z (x - e1)))).const_mul _) (hint_z x)]
    let S : Finset (Fin 2 → ℤ) := (SimpleGraph.latticeGraph 2).neighborFinset x
    have hcongr (t : ℝ) :
        (1 / 4 : ℝ) * (((contSrw 2 t 0 - contSrw 2 t (x + e0)) +
            (contSrw 2 t 0 - contSrw 2 t (x - e0))) +
          ((contSrw 2 t 0 - contSrw 2 t (x + e1)) +
            (contSrw 2 t 0 - contSrw 2 t (x - e1)))) - (contSrw 2 t 0 - contSrw 2 t x) =
          -((1 / 4 : ℝ) * (∑ y ∈ S, contSrw 2 t y) - contSrw 2 t x) := by
      dsimp [S]; rw [hsum_nb (contSrw 2 t)]; ring
    rw [intervalIntegral.integral_congr (fun t _ ↦ hcongr t)]
    have hcont_deriv : IntervalIntegrable
        (fun t : ℝ ↦ -((1 / 4 : ℝ) * (∑ y ∈ S, contSrw 2 t y) - contSrw 2 t x)) volume 0 T := by
      have hfn : (fun t : ℝ ↦ -((1 / 4 : ℝ) * (∑ y ∈ S, contSrw 2 t y) - contSrw 2 t x)) =
          fun t : ℝ ↦ -((1 / 4 : ℝ) * ((contSrw 2 t (x + e0) + contSrw 2 t (x - e0)) +
            (contSrw 2 t (x + e1) + contSrw 2 t (x - e1))) - contSrw 2 t x) :=
        funext fun t ↦ by dsimp [S]; rw [hsum_nb (contSrw 2 t)]
      rw [hfn]; exact (by fun_prop : Continuous _).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hasDerivAt_contSrw_two x t).neg) hcont_deriv]
    simp only [Pi.neg_apply]; ring
  have htend_a (z : Fin 2 → ℤ) :
      Tendsto (fun T : ℝ ↦ aTrunc T z) atTop (𝓝 (latticePotentialKernel z)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_contSrw_two_zero_sub z) tendsto_id
  rw [hsum_nb]
  exact tendsto_nhds_unique
    (((((htend_a (x + e0)).add (htend_a (x - e0))).add
      ((htend_a (x + e1)).add (htend_a (x - e1)))).const_mul (1 / 4 : ℝ)).sub (htend_a x))
    ((tendsto_congr htrunc_eq).mpr (by
      simpa only [contSrw_zero_time, sub_zero] using
        tendsto_const_nhds.sub (tendsto_contSrw_two_atTop_zero x)))

/-- Discrete Poisson equation for `latticePotentialKernel` in Markov-kernel expectation form:
`(∫ y, a(y) ∂(latticeWalk 2 x)) - a(x) = δ₀(x)`. -/
theorem integral_latticeWalk_latticePotentialKernel_sub (x : Fin 2 → ℤ) :
    (∫ y, latticePotentialKernel y ∂(latticeWalk 2 x)) - latticePotentialKernel x =
      if x = 0 then 1 else 0 := by
  rw [integral_latticeWalk_eq_sum_neighborFinset 2 latticePotentialKernel x, Nat.cast_ofNat,
    show (2 * (2 : ℝ))⁻¹ = (1 / 4 : ℝ) by norm_num]
  exact sum_neighborFinset_latticePotentialKernel_sub x

/-- Exact evaluation `a(1, 0) = 1` of the 2D lattice potential kernel at the first unit vector. -/
@[simp, grind =]
theorem latticePotentialKernel_cons_one_zero : latticePotentialKernel ![1, 0] = 1 := by
  have h := sum_neighborFinset_latticePotentialKernel_sub 0
  simp only [↓reduceIte] at h
  rw [sum_neighborFinset_latticeGraph_eq, Fin.sum_univ_two, zero_add, zero_sub, zero_add, zero_sub,
    latticePotentialKernel_neg, latticePotentialKernel_neg, latticePotentialKernel_zero,
    sub_zero] at h
  have he0 : (Pi.single (0 : Fin 2) (1 : ℤ)) = ![1, 0] := by ext i; fin_cases i <;> rfl
  have he1 : (Pi.single (1 : Fin 2) (1 : ℤ)) = ![0, 1] := by ext i; fin_cases i <;> rfl
  have hswap : (![0, 1] : Fin 2 → ℤ) = (![1, 0] : Fin 2 → ℤ) ∘ Equiv.swap 0 1 := by
    ext i; fin_cases i <;> rfl
  rw [he0, he1, hswap, latticePotentialKernel_comp_swap] at h
  linarith

/-- Exact evaluation `a(0, 1) = 1` of the 2D lattice potential kernel at the second unit vector. -/
@[simp, grind =]
theorem latticePotentialKernel_cons_zero_one : latticePotentialKernel ![0, 1] = 1 := by
  have hswap : (![0, 1] : Fin 2 → ℤ) = (![1, 0] : Fin 2 → ℤ) ∘ Equiv.swap 0 1 := by
    ext i; fin_cases i <;> rfl
  rw [hswap, latticePotentialKernel_comp_swap, latticePotentialKernel_cons_one_zero]

end PoissonEquation

/-! ### Section 4: Logarithmic Asymptotics of `latticePotentialKernel` -/

section Asymptotics

/-- Explicit 2D lattice potential constant `κ₂` in the asymptotic expansion
`latticePotentialKernel x = (2 / π) log |x| + κ₂ + O(|x|⁻²)`. -/
def latticePotentialConst2D : ℝ :=
  2 * (∫ s in Ioc 0 1, contSrw1D s 0 ^ 2) +
    2 * (∫ s in Ioi 1, (contSrw1D s 0 ^ 2 - (2 * Real.pi * s)⁻¹ * Real.exp (-1 / (2 * s)))) -
    (1 / Real.pi) * (∫ s in Ioc 0 1, Real.exp (-1 / (2 * s)) / s)

/-- Definitional expansion of `latticePotentialConst2D`. -/
theorem latticePotentialConst2D_def :
    latticePotentialConst2D =
      2 * (∫ s in Ioc 0 1, contSrw1D s 0 ^ 2) +
        2 * (∫ s in Ioi 1, (contSrw1D s 0 ^ 2 - (2 * Real.pi * s)⁻¹ * Real.exp (-1 / (2 * s)))) -
        (1 / Real.pi) * (∫ s in Ioc 0 1, Real.exp (-1 / (2 * s)) / s) := (rfl)

private lemma exp_neg_div_div_le {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Real.exp (-c / s) / s ≤ c⁻¹ := by
  have h1 : c / s ≤ Real.exp (c / s) := by linarith [Real.add_one_le_exp (c / s)]
  calc Real.exp (-c / s) / s
      = (Real.exp (c / s) * s)⁻¹ := by rw [mul_inv, ← Real.exp_neg, neg_div, div_eq_mul_inv]
    _ ≤ c⁻¹ := inv_anti₀ hc ((div_le_iff₀ hs).mp h1)

private lemma integrableOn_exp_neg_div_div_Ioc {c T : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-c / s) / s) (Ioc 0 T) volume := by
  refine Measure.integrableOn_of_bounded (M := c⁻¹) measure_Ioc_lt_top.ne
    ((by fun_prop : Measurable _).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hs.1)]
  exact exp_neg_div_div_le hc hs.1

private lemma integrableOn_exp_sub_exp_div_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ (Real.exp (-1 / (2 * s)) - Real.exp (-r / (2 * s))) / s)
      (Ioi 0) volume := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h1 := integrableOn_exp_neg_div_div_Ioc (c := 1 / 2) (T := 1) (by positivity)
    have h2 := integrableOn_exp_neg_div_div_Ioc (c := r / 2) (T := 1) (by positivity)
    refine IntegrableOn.congr_fun (h1.sub h2) (fun s _ ↦ ?_) measurableSet_Ioc
    simp only [Pi.sub_apply]
    rw [sub_div]; congr 2 <;> ring_nf
  · have h1 := integrableOn_one_sub_exp_div_Ioi_one zero_le_one
    have hr' := integrableOn_one_sub_exp_div_Ioi_one hr.le
    exact IntegrableOn.congr_fun (hr'.sub h1)
      (fun s _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi

private lemma integral_exp_sub_exp_div_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), (Real.exp (-1 / (2 * s)) - Real.exp (-r / (2 * s))) / s = Real.log r := by
  let F : ℝ → ℝ → ℝ := fun u s ↦ (Real.exp (-1 / (2 * s)) - Real.exp (-u / (2 * s))) / s
  let F' : ℝ → ℝ → ℝ := fun u s ↦
    (2 : ℝ)⁻¹ * (s ^ (-(1 + 1 : ℝ)) * Real.exp (-((u / 2) / s)))
  let Φ : ℝ → ℝ := fun u ↦ ∫ s in Ioi (0 : ℝ), F u s
  have hΦ_deriv : ∀ {u : ℝ}, 0 < u → HasDerivAt Φ u⁻¹ u := fun {u} hu ↦ by
    let bound : ℝ → ℝ := fun s ↦ (2 : ℝ)⁻¹ * (s ^ (-(1 + 1 : ℝ)) * Real.exp (-((u / 4) / s)))
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (x₀ := u) (s := Metric.ball u (u / 2))
      (μ := volume.restrict (Ioi (0 : ℝ))) (bound := bound)
      (Metric.ball_mem_nhds u (half_pos hu))
      (Eventually.of_forall fun v ↦
        (by dsimp [F]; fun_prop : Measurable (F v)).aestronglyMeasurable)
      (integrableOn_exp_sub_exp_div_Ioi hu)
      ((by dsimp [F']; fun_prop : Measurable (F' u)).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) v hv
        rw [Metric.mem_ball, Real.dist_eq] at hv
        have hexp_le : Real.exp (-((v / 2) / s)) ≤ Real.exp (-((u / 4) / s)) :=
          Real.exp_le_exp.mpr (neg_le_neg
            (div_le_div_of_nonneg_right (by linarith [(abs_lt.mp hv).1]) hs.le))
        rw [Real.norm_eq_abs, abs_of_pos (by dsimp [F']; positivity)]
        dsimp [F', bound]; gcongr)
      ((TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi zero_lt_one
        (by positivity : 0 < u / 4)).const_mul _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) v _
        have hd : HasDerivAt (fun w : ℝ ↦ w * -(2 * s)⁻¹) (-(2 * s)⁻¹) v := by
          simpa only [one_mul] using (hasDerivAt_id' v).mul_const (-(2 * s)⁻¹)
        have h1 : HasDerivAt (fun w : ℝ ↦ Real.exp (-w / (2 * s)))
            (Real.exp (-v / (2 * s)) * (-(2 * s)⁻¹)) v := by
          refine (hd.exp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
          · dsimp only; congr 1; ring
          · congr 2; ring
        refine (((hasDerivAt_const v (Real.exp (-1 / (2 * s)))).sub h1).div_const s).congr_deriv ?_
        dsimp [F']
        have hs_pow : s ^ (-(1 + 1 : ℝ)) = (s * s)⁻¹ := by
          rw [show -(1 + 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast, sq]
        rw [hs_pow, show -((v / 2) / s) = -v / (2 * s) by ring]
        field_simp [hs.ne']; ring)).2
    refine hderiv.congr_deriv ?_
    dsimp [F']
    rw [integral_const_mul, TauCeti.integral_rpow_mul_exp_neg_div_Ioi zero_lt_one (half_pos hu),
      Real.rpow_one, Real.Gamma_one, mul_one]
    field_simp [hu.ne']
  let ψ : ℝ → ℝ := Φ - Real.log
  have hψ_deriv : ∀ u ∈ uIcc (1 : ℝ) r, HasDerivAt ψ 0 u := fun u hu ↦ by
    have hu_pos : 0 < u := (lt_min zero_lt_one hr).trans_le hu.1
    simpa only [sub_self] using (hΦ_deriv hu_pos).sub (Real.hasDerivAt_log hu_pos.ne')
  have hψ_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hψ_eq
  have hψ1 : ψ 1 = 0 := by simp [ψ, Φ, F]
  have hψr : ψ r = Φ r - Real.log r := rfl
  linarith

private lemma latticePotentialKernel_sub_main_eq {x : Fin 2 → ℤ} (hx : x ≠ 0) :
    latticePotentialKernel x -
      ((2 / Real.pi) * Real.log (latticeNorm x) + latticePotentialConst2D) =
      -2 * ∫ s in Ioi (0 : ℝ),
        (contSrw1D s (x 0) * contSrw1D s (x 1) -
          (2 * Real.pi * s)⁻¹ * Real.exp (-latticeNormSq x / (2 * s))) := by
  have hR_pos : 0 < latticeNorm x := latticeNorm_pos_of_ne_zero hx
  have hR2_pos : 0 < latticeNormSq x := by rw [← latticeNorm_sq]; positivity
  let p : ℝ → ℝ := fun s ↦ contSrw1D s 0 ^ 2
  let px : ℝ → ℝ := fun s ↦ contSrw1D s (x 0) * contSrw1D s (x 1)
  let g1 : ℝ → ℝ := fun s ↦ (2 * Real.pi * s)⁻¹ * Real.exp (-1 / (2 * s))
  let gx : ℝ → ℝ := fun s ↦ (2 * Real.pi * s)⁻¹ * Real.exp (-latticeNormSq x / (2 * s))
  have hip_01 : IntegrableOn p (Ioc 0 1) volume :=
    (by dsimp [p]; fun_prop : Continuous p).integrableOn_Ioc
  have hipx_01 : IntegrableOn px (Ioc 0 1) volume :=
    (by dsimp [px]; fun_prop : Continuous px).integrableOn_Ioc
  have hig1_01 : IntegrableOn g1 (Ioc 0 1) volume :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_div_div_Ioc (c := 1 / 2) (T := 1)
      (by positivity)).const_mul (2 * Real.pi)⁻¹)
      (fun s _ ↦ by dsimp [g1]; field_simp) measurableSet_Ioc
  have higx_01 : IntegrableOn gx (Ioc 0 1) volume :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_div_div_Ioc (c := latticeNormSq x / 2) (T := 1)
      (by positivity)).const_mul (2 * Real.pi)⁻¹)
      (fun s _ ↦ by dsimp [gx]; field_simp) measurableSet_Ioc
  have hipx_gx_1 : IntegrableOn (fun s ↦ px s - gx s) (Ioi 1) volume :=
    integrableOn_prod_sub_gaussian_Ioi_one x
  have hipx_gx : IntegrableOn (fun s ↦ px s - gx s) (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact (hipx_01.sub higx_01).union hipx_gx_1
  have hig1_gx : IntegrableOn (fun s ↦ g1 s - gx s) (Ioi 0) volume :=
    IntegrableOn.congr_fun ((integrableOn_exp_sub_exp_div_Ioi hR2_pos).const_mul (2 * Real.pi)⁻¹)
      (fun s _ ↦ by dsimp [g1, gx]; field_simp) measurableSet_Ioi
  have hip_g1_1 : IntegrableOn (fun s ↦ p s - g1 s) (Ioi 1) volume := by
    have h0 := integrableOn_prod_sub_gaussian_Ioi_one 0
    simp only [Pi.zero_apply, latticeNormSq_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
      ← sq] at h0
    have hd := (integrableOn_one_sub_exp_div_Ioi_one zero_le_one).const_mul (2 * Real.pi)⁻¹
    exact IntegrableOn.congr_fun (h0.add hd) (fun s (hs : 1 < s) ↦ by
      have hs_ne : s ≠ 0 := by linarith
      simp only [Pi.add_apply]; dsimp [p, g1]
      field_simp [Real.pi_ne_zero, hs_ne]; ring) measurableSet_Ioi
  have hfrullani : 2 * ∫ s in Ioi (0 : ℝ), (g1 s - gx s) =
      (2 / Real.pi) * Real.log (latticeNorm x) := by
    have hcongr : ∫ s in Ioi (0 : ℝ), (g1 s - gx s) =
        (2 * Real.pi)⁻¹ * ∫ s in Ioi (0 : ℝ),
          (Real.exp (-1 / (2 * s)) - Real.exp (-latticeNormSq x / (2 * s))) / s := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        dsimp [g1, gx]; field_simp [Real.pi_ne_zero]
    rw [hcongr, integral_exp_sub_exp_div_Ioi hR2_pos, ← latticeNorm_sq, Real.log_pow,
      Nat.cast_ofNat]
    field_simp [Real.pi_ne_zero]
  have hg1_const : (1 / Real.pi) * (∫ s in Ioc (0 : ℝ) 1, Real.exp (-1 / (2 * s)) / s) =
      2 * ∫ s in Ioc (0 : ℝ) 1, g1 s := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      dsimp [g1]; field_simp [Real.pi_ne_zero]
  have hsplit_all : ∫ s in Ioi (0 : ℝ), (p s - px s) =
      (∫ s in Ioc (0 : ℝ) 1, p s) + (∫ s in Ioi (1 : ℝ), (p s - g1 s)) -
        (∫ s in Ioc (0 : ℝ) 1, g1 s) + (∫ s in Ioi (0 : ℝ), (g1 s - gx s)) -
        (∫ s in Ioi (0 : ℝ), (px s - gx s)) := by
    have hip_px := integrableOn_contSrw1D_sq_sub_mul x
    have hig1_gx_1 := hig1_gx.mono_set (Ioi_subset_Ioi zero_le_one)
    have h01 : ∫ s in Ioc (0 : ℝ) 1, (p s - px s) =
        (∫ s in Ioc (0 : ℝ) 1, p s) - (∫ s in Ioc (0 : ℝ) 1, g1 s) +
          (∫ s in Ioc (0 : ℝ) 1, (g1 s - gx s)) - (∫ s in Ioc (0 : ℝ) 1, (px s - gx s)) := by
      rw [integral_sub hip_01 hipx_01, integral_sub hig1_01 higx_01, integral_sub hipx_01 higx_01]
      ring
    have h1inf : ∫ s in Ioi (1 : ℝ), (p s - px s) =
        (∫ s in Ioi (1 : ℝ), (p s - g1 s)) + (∫ s in Ioi (1 : ℝ), (g1 s - gx s)) -
          (∫ s in Ioi (1 : ℝ), (px s - gx s)) := by
      have heq : ∫ s in Ioi (1 : ℝ), (p s - px s) =
          ∫ s in Ioi (1 : ℝ), (((fun t ↦ p t - g1 t) + (fun t ↦ g1 t - gx t)) s - (px s - gx s)) :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by dsimp only [Pi.add_apply]; ring
      rw [heq, integral_sub (hip_g1_1.add hig1_gx_1) hipx_gx_1]
      simp only [Pi.add_apply]
      rw [integral_add hip_g1_1 hig1_gx_1]
    have hsplit01 {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0) volume) :
        ∫ s in Ioi (0 : ℝ), f s = (∫ s in Ioc (0 : ℝ) 1, f s) + ∫ s in Ioi (1 : ℝ), f s := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi zero_le_one))
    linarith [hsplit01 hip_px, hsplit01 hig1_gx, hsplit01 hipx_gx]
  rw [latticePotentialKernel_eq_two_mul_integral, latticePotentialConst2D_def, hg1_const,
    ← hfrullani]
  dsimp only [p, px, g1, gx] at hsplit_all ⊢
  linarith

private lemma setIntegral_const_mul_rpow_exp_le {a r s₀ c : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hs₀ : 0 ≤ s₀) (hc : 0 ≤ c) :
    ∫ s in Ioi s₀, c * (s ^ (-(a + 1)) * Real.exp (-(r / s))) ≤
      c * ((1 / r) ^ a * Real.Gamma a) := by
  refine (setIntegral_mono_set
    ((TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi ha hr).const_mul c)
    ?_ (Eventually.of_forall (Ioi_subset_Ioi hs₀))).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg hc (mul_nonneg (Real.rpow_pos_of_pos hs _).le (Real.exp_pos _).le)
  · rw [integral_const_mul, TauCeti.integral_rpow_mul_exp_neg_div_Ioi ha hr]

/-- Logarithmic asymptotic expansion of the 2D lattice potential kernel:
`a(x) = (2 / π) log |x| + latticePotentialConst2D + O(|x|⁻²)` for all `x ≠ 0`. -/
theorem exists_latticePotentialKernel_asymptotic :
    ∃ C > 0, ∀ x : Fin 2 → ℤ, x ≠ 0 →
      |latticePotentialKernel x -
        ((2 / Real.pi) * Real.log (latticeNorm x) + latticePotentialConst2D)| ≤
        C / latticeNormSq x := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hEdg⟩ := exists_prod_contSrw1D_edgeworth_bound (d := 2) le_rfl
  let Cpx : ℝ := (Nat.factorial 8 : ℝ) / (1 / 8 : ℝ) ^ 8
  let Cgx : ℝ := 2 * ((Nat.factorial 4 : ℝ) / (1 / 4 : ℝ) ^ 4)
  let Clarge : ℝ := 2 * (Cpx + Cgx + C₁ + C₂ + 52)
  have hClarge_pos : 0 < Clarge := by positivity
  have hlarge : ∀ x : Fin 2 → ℤ, 2 ≤ latticeNorm x →
      |latticePotentialKernel x -
        ((2 / Real.pi) * Real.log (latticeNorm x) + latticePotentialConst2D)| ≤
        Clarge / latticeNormSq x := fun x hR2 ↦ by
    set R : ℝ := latticeNorm x
    have hR1 : 1 ≤ R := by linarith
    have hR_pos : 0 < R := by linarith
    have hx : x ≠ 0 := by
      intro h
      have hR0 : R = 0 := by simp [R, h]
      linarith
    set s₀ : ℝ := R ^ ((3 : ℝ) / 2)
    have hs₀_ge1 : 1 ≤ s₀ := Real.one_le_rpow hR1 (by positivity)
    have hs₀_pos : 0 < s₀ := by linarith
    have hs₀_le_R2 : s₀ ≤ R ^ 2 := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    let px : ℝ → ℝ := fun s ↦ contSrw1D s (x 0) * contSrw1D s (x 1)
    let gx : ℝ → ℝ := fun s ↦ (2 * Real.pi * s)⁻¹ * Real.exp (-latticeNormSq x / (2 * s))
    have hipx_0s : IntegrableOn px (Ioc 0 s₀) volume :=
      (by dsimp [px]; fun_prop : Continuous px).integrableOn_Ioc
    have higx_0s : IntegrableOn gx (Ioc 0 s₀) volume :=
      IntegrableOn.congr_fun ((integrableOn_exp_neg_div_div_Ioc (c := latticeNormSq x / 2) (T := s₀)
        (by rw [← latticeNorm_sq]; positivity)).const_mul (2 * Real.pi)⁻¹)
        (fun s _ ↦ by dsimp [gx]; field_simp) measurableSet_Ioc
    have hipx_gx_s : IntegrableOn (fun s ↦ px s - gx s) (Ioi s₀) volume :=
      (integrableOn_prod_sub_gaussian_Ioi_one x).mono_set (Ioi_subset_Ioi hs₀_ge1)
    have hR_add_pow : R ^ ((1 : ℝ) / 2) * R ^ ((3 : ℝ) / 2) = R ^ 2 := by
      rw [← Real.rpow_add hR_pos, show (1 : ℝ) / 2 + 3 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hsmall_px : |∫ s in Ioc 0 s₀, px s| ≤ Cpx / R ^ 2 := by
      rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
        mul_nonneg (contSrw1D_pos hs.1 _).le (contSrw1D_pos hs.1 _).le)]
      have hp_le : ∀ s ∈ Ioc 0 s₀, px s ≤ Real.exp (-(1 / 8 : ℝ) * R ^ ((1 : ℝ) / 2)) := by
        intro s ⟨hs_pos, hs_le⟩
        have hprod := contSrw_prod_le_exp hs_pos x
        rw [Fin.prod_univ_two] at hprod
        refine hprod.trans ?_
        rw [show -(1 / 8 : ℝ) * R ^ ((1 : ℝ) / 2) = -((1 / 8 : ℝ) * R ^ ((1 : ℝ) / 2)) by ring]
        refine Real.exp_le_exp.mpr (neg_le_neg (le_min ?_ ?_))
        · rw [← latticeNormSq_def, ← latticeNorm_sq]
          refine (le_div_iff₀ (by positivity)).mpr ?_
          calc (1 / 8 : ℝ) * R ^ ((1 : ℝ) / 2) * (4 * (2 : ℕ) * s)
              ≤ (1 / 8 : ℝ) * R ^ ((1 : ℝ) / 2) * (4 * (2 : ℕ) * s₀) := by gcongr
            _ = R ^ 2 := by push_cast; dsimp [s₀]; linear_combination hR_add_pow
        · rw [← latticeNormSq_def, ← latticeNorm_sq, Nat.cast_ofNat, Real.sqrt_div (sq_nonneg R),
            Real.sqrt_sq hR_pos.le, div_div]
          have hsqrt2 : Real.sqrt 2 ≤ 2 :=
            (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)).trans_eq
              (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
          have hR_half : R ^ ((1 : ℝ) / 2) ≤ R := by
            simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (1 : ℝ) / 2 ≤ 1)
          linarith [div_le_div_of_nonneg_left hR_pos.le (by positivity : (0 : ℝ) < Real.sqrt 2 * 2)
            (by linarith : Real.sqrt 2 * 2 ≤ 4)]
      have hint_le := setIntegral_mono_on hipx_0s
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hp_le
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hs₀_pos.le, smul_eq_mul] at hint_le
      have hexp_pow := exp_neg_mul_rpow_le (a := 1 / 8) (by positivity) 8
        (Real.rpow_pos_of_pos hR_pos ((1 : ℝ) / 2))
      rw [← Real.rpow_mul hR_pos.le, show (1 : ℝ) / 2 * -(8 : ℕ) = -4 by norm_num] at hexp_pow
      calc ∫ s in Ioc 0 s₀, px s
          ≤ R ^ 2 * (Cpx * R ^ (-4 : ℝ)) :=
            hint_le.trans (mul_le_mul hs₀_le_R2 hexp_pow (Real.exp_pos _).le (by positivity))
        _ = Cpx * (R ^ (2 : ℕ) * R ^ (-4 : ℝ)) := by ring
        _ = Cpx / R ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hR_pos,
              show (2 : ℕ) + (-4 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hR_pos.le,
              Real.rpow_natCast, div_eq_mul_inv]
    have hsmall_gx : |∫ s in Ioc 0 s₀, gx s| ≤ Cgx / R ^ 2 := by
      rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s hs ↦ by
        dsimp [gx]; have := hs.1; exact mul_nonneg (by positivity) (Real.exp_pos _).le)]
      have hg_le : ∀ s ∈ Ioc 0 s₀, gx s ≤
          (2 / R ^ 2) * Real.exp (-(1 / 4 : ℝ) * R ^ ((1 : ℝ) / 2)) := by
        intro s ⟨hs_pos, hs_le⟩
        dsimp [gx]
        rw [← latticeNorm_sq, show -R ^ 2 / (2 * s) = -(R ^ 2 / 4) / s + -R ^ 2 / (4 * s) by ring,
          Real.exp_add]
        have h1 := exp_neg_div_div_le (c := R ^ 2 / 4) (by positivity) hs_pos
        have h2 : Real.exp (-R ^ 2 / (4 * s)) ≤ Real.exp (-(1 / 4 : ℝ) * R ^ ((1 : ℝ) / 2)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div]
          have hmul : (1 / 4 : ℝ) * R ^ ((1 : ℝ) / 2) * (4 * s) ≤ R ^ 2 := by
            calc (1 / 4 : ℝ) * R ^ ((1 : ℝ) / 2) * (4 * s)
                ≤ (1 / 4 : ℝ) * R ^ ((1 : ℝ) / 2) * (4 * s₀) := by gcongr
              _ = R ^ 2 := by dsimp [s₀]; linear_combination hR_add_pow
          linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * s)).mpr hmul]
        have h2pi : (2 * Real.pi)⁻¹ ≤ 1 / 2 := by
          rw [one_div]; exact inv_anti₀ zero_lt_two (by linarith [Real.two_le_pi])
        calc (2 * Real.pi * s)⁻¹ * (Real.exp (-(R ^ 2 / 4) / s) * Real.exp (-R ^ 2 / (4 * s)))
            = (2 * Real.pi)⁻¹ * (Real.exp (-(R ^ 2 / 4) / s) / s) *
                Real.exp (-R ^ 2 / (4 * s)) := by field_simp
          _ ≤ (1 / 2) * (R ^ 2 / 4)⁻¹ * Real.exp (-(1 / 4 : ℝ) * R ^ ((1 : ℝ) / 2)) :=
              mul_le_mul (mul_le_mul h2pi h1 (by positivity) (by positivity)) h2
                (Real.exp_pos _).le (by positivity)
          _ = (2 / R ^ 2) * Real.exp (-(1 / 4 : ℝ) * R ^ ((1 : ℝ) / 2)) := by
              field_simp [hR_pos.ne']; ring
      have hint_le := setIntegral_mono_on higx_0s
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hg_le
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hs₀_pos.le, smul_eq_mul] at hint_le
      have hexp_pow := exp_neg_mul_rpow_le (a := 1 / 4) (by positivity) 4
        (Real.rpow_pos_of_pos hR_pos ((1 : ℝ) / 2))
      rw [← Real.rpow_mul hR_pos.le, show (1 : ℝ) / 2 * -(4 : ℕ) = -(2 : ℕ) by norm_num,
        Real.rpow_neg hR_pos.le, Real.rpow_natCast] at hexp_pow
      calc ∫ s in Ioc 0 s₀, gx s
          ≤ R ^ 2 * ((2 / R ^ 2) * (((Nat.factorial 4 : ℝ) / (1 / 4 : ℝ) ^ 4) * (R ^ 2)⁻¹)) :=
            hint_le.trans (mul_le_mul hs₀_le_R2 (mul_le_mul_of_nonneg_left hexp_pow (by positivity))
              (by positivity) (by positivity))
        _ = Cgx / R ^ 2 := by dsimp [Cgx]; field_simp [hR_pos.ne']
    have hlarge_tail : |∫ s in Ioi s₀, (px s - gx s)| ≤ (C₁ + C₂ + 52) / R ^ 2 := by
      set r : ℝ := R ^ 2 / 2
      have hr_pos : 0 < r := by positivity
      let dom : ℝ → ℝ := fun s ↦ C₁ * s ^ (-3 : ℝ) + C₂ * s ^ (-4 : ℝ) +
        (R ^ 4 * (s ^ (-(3 + 1 : ℝ)) * Real.exp (-(r / s))) +
          6 * R ^ 2 * (s ^ (-(2 + 1 : ℝ)) * Real.exp (-(r / s))) +
          6 * (s ^ (-(1 + 1 : ℝ)) * Real.exp (-(r / s))))
      have hi_r3 : IntegrableOn (fun s : ℝ ↦ C₁ * s ^ (-3 : ℝ)) (Ioi s₀) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hs₀_pos).const_mul C₁
      have hi_r4 : IntegrableOn (fun s : ℝ ↦ C₂ * s ^ (-4 : ℝ)) (Ioi s₀) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hs₀_pos).const_mul C₂
      have hi_g3 := IntegrableOn.mono_set ((TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (a := 3)
        (by positivity) hr_pos).const_mul (R ^ 4)) (Ioi_subset_Ioi hs₀_pos.le)
      have hi_g2 := IntegrableOn.mono_set ((TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (a := 2)
        (by positivity) hr_pos).const_mul (6 * R ^ 2)) (Ioi_subset_Ioi hs₀_pos.le)
      have hi_g1 := IntegrableOn.mono_set ((TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (a := 1)
        (by positivity) hr_pos).const_mul 6) (Ioi_subset_Ioi hs₀_pos.le)
      have hi_r34 : IntegrableOn (fun s : ℝ ↦ C₁ * s ^ (-3 : ℝ) + C₂ * s ^ (-4 : ℝ))
          (Ioi s₀) volume := hi_r3.add hi_r4
      have hi_g32 : IntegrableOn (fun s : ℝ ↦
          R ^ 4 * (s ^ (-(3 + 1 : ℝ)) * Real.exp (-(r / s))) +
            6 * R ^ 2 * (s ^ (-(2 + 1 : ℝ)) * Real.exp (-(r / s)))) (Ioi s₀) volume :=
        hi_g3.add hi_g2
      have hi_g321 : IntegrableOn (fun s : ℝ ↦
          (R ^ 4 * (s ^ (-(3 + 1 : ℝ)) * Real.exp (-(r / s))) +
            6 * R ^ 2 * (s ^ (-(2 + 1 : ℝ)) * Real.exp (-(r / s)))) +
            6 * (s ^ (-(1 + 1 : ℝ)) * Real.exp (-(r / s)))) (Ioi s₀) volume := hi_g32.add hi_g1
      have hi_dom : IntegrableOn dom (Ioi s₀) volume := hi_r34.add hi_g321
      have hpt : ∀ s ∈ Ioi s₀, |px s - gx s| ≤ dom s := fun s (hs_gt : s₀ < s) ↦ by
        have hs1 : 1 ≤ s := hs₀_ge1.trans hs_gt.le
        have hs_pos : 0 < s := by linarith
        have hex := hEdg hs1 x
        rw [Fin.prod_univ_two, Nat.cast_ofNat, show -(2 : ℝ) / 2 - 2 = -3 by norm_num,
          show -(2 : ℝ) / 2 - 3 = -4 by norm_num] at hex
        have hexp4 : Real.exp (-(∑ j : Fin 2, (x j : ℝ) ^ 2) / (4 * s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
        have hex' : |px s - latticeEdgeworthIntegrand 2 x s| ≤
            C₁ * s ^ (-3 : ℝ) + C₂ * s ^ (-4 : ℝ) := by
          dsimp [px]
          nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ C₁ * s ^ (-3 : ℝ)) hexp4]
        have hsub : |latticeEdgeworthIntegrand 2 x s - gx s| ≤
            R ^ 4 * (s ^ (-(3 + 1 : ℝ)) * Real.exp (-(r / s))) +
              6 * R ^ 2 * (s ^ (-(2 + 1 : ℝ)) * Real.exp (-(r / s))) +
              6 * (s ^ (-(1 + 1 : ℝ)) * Real.exp (-(r / s))) := by
          rw [latticeEdgeworthIntegrand_two_eq s x]; dsimp [gx]
          set H : ℝ := hermite4 ((x 0 : ℝ) / Real.sqrt s) + hermite4 ((x 1 : ℝ) / Real.sqrt s)
          have hH_le : |H| ≤ R ^ 4 / s ^ 2 + 6 * R ^ 2 / s + 6 := by
            refine (abs_hermite4_two_le hs_pos x).trans_eq ?_
            rw [← latticeNorm_sq]; ring
          have hexp_eq : Real.exp (-latticeNormSq x / (2 * s)) = Real.exp (-(r / s)) := by
            congr 1; dsimp [r, R]; rw [latticeNorm_sq]; ring
          rw [show (2 * Real.pi * s)⁻¹ * Real.exp (-latticeNormSq x / (2 * s)) *
              (1 + H / (24 * s)) - (2 * Real.pi * s)⁻¹ * Real.exp (-latticeNormSq x / (2 * s)) =
              ((48 * Real.pi)⁻¹ * (s ^ (-2 : ℝ) * Real.exp (-(r / s)))) * H by
              rw [hexp_eq, show s ^ (-2 : ℝ) = (s * s)⁻¹ by
                rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hs_pos.le,
                  Real.rpow_natCast, sq]]
              field_simp [hs_pos.ne', Real.pi_ne_zero]; ring,
            abs_mul, abs_of_pos (by positivity)]
          have hstep : ((48 * Real.pi)⁻¹ * (s ^ (-2 : ℝ) * Real.exp (-(r / s)))) * |H| ≤
              1 * (s ^ (-2 : ℝ) * Real.exp (-(r / s))) * (R ^ 4 / s ^ 2 + 6 * R ^ 2 / s + 6) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])) (by positivity))
              hH_le (abs_nonneg H) (by positivity)
          refine hstep.trans_eq ?_
          have hs4 : s ^ (-2 : ℝ) / s ^ 2 = s ^ (-(3 + 1 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_natCast s 2, ← Real.rpow_neg hs_pos.le,
              ← Real.rpow_add hs_pos]; norm_num
          have hs3 : s ^ (-2 : ℝ) / s = s ^ (-(2 + 1 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]; norm_num
          calc 1 * (s ^ (-2 : ℝ) * Real.exp (-(r / s))) * (R ^ 4 / s ^ 2 + 6 * R ^ 2 / s + 6)
              = R ^ 4 * ((s ^ (-2 : ℝ) / s ^ 2) * Real.exp (-(r / s))) +
                  6 * R ^ 2 * ((s ^ (-2 : ℝ) / s) * Real.exp (-(r / s))) +
                  6 * (s ^ (-2 : ℝ) * Real.exp (-(r / s))) := by ring
            _ = _ := by rw [hs4, hs3, show (-2 : ℝ) = -(1 + 1 : ℝ) by norm_num]
        rw [show px s - gx s = (px s - latticeEdgeworthIntegrand 2 x s) +
          (latticeEdgeworthIntegrand 2 x s - gx s) by ring]
        dsimp [dom]
        linarith [abs_add_le (px s - latticeEdgeworthIntegrand 2 x s)
          (latticeEdgeworthIntegrand 2 x s - gx s)]
      have hint_abs := (abs_integral_le_integral_abs (f := fun s ↦ px s - gx s)).trans
        (setIntegral_mono_on hipx_gx_s.abs hi_dom measurableSet_Ioi hpt)
      refine hint_abs.trans ?_
      dsimp only [dom]
      rw [integral_add hi_r34 hi_g321, integral_add hi_r3 hi_r4, integral_add hi_g32 hi_g1,
        integral_add hi_g3 hi_g2, integral_const_mul, integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hs₀_pos,
        integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hs₀_pos]
      have hg3 : ∫ s in Ioi s₀, R ^ 4 * (s ^ (-(3 + 1 : ℝ)) * Real.exp (-(r / s))) ≤
          16 / R ^ 2 := by
        refine (setIntegral_const_mul_rpow_exp_le (by positivity) hr_pos hs₀_pos.le
          (by positivity)).trans_eq ?_
        rw [show (3 : ℝ) = ((2 : ℕ) + 1 : ℝ) by norm_num, Real.Gamma_nat_eq_factorial,
          Nat.factorial_two, show ((2 : ℕ) + 1 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        dsimp [r]; field_simp [hR_pos.ne']; ring
      have hg2 : ∫ s in Ioi s₀, 6 * R ^ 2 * (s ^ (-(2 + 1 : ℝ)) * Real.exp (-(r / s))) ≤
          24 / R ^ 2 := by
        refine (setIntegral_const_mul_rpow_exp_le (by positivity) hr_pos hs₀_pos.le
          (by positivity)).trans_eq ?_
        rw [show (2 : ℝ) = ((1 : ℕ) + 1 : ℝ) by norm_num, Real.Gamma_nat_eq_factorial,
          Nat.factorial_one, show ((1 : ℕ) + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        dsimp [r]; field_simp [hR_pos.ne']; ring
      have hg1 : ∫ s in Ioi s₀, 6 * (s ^ (-(1 + 1 : ℝ)) * Real.exp (-(r / s))) ≤ 12 / R ^ 2 := by
        refine (setIntegral_const_mul_rpow_exp_le (by positivity) hr_pos hs₀_pos.le
          (by positivity)).trans_eq ?_
        rw [Real.Gamma_one, Real.rpow_one]; dsimp [r]; field_simp [hR_pos.ne']; ring
      have heq2 : R ^ (-2 : ℝ) = 1 / R ^ 2 := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hR_pos.le, Real.rpow_natCast,
          one_div]
      have hs0_m2 : -s₀ ^ ((-3 : ℝ) + 1) / ((-3 : ℝ) + 1) ≤ 1 / R ^ 2 := by
        dsimp [s₀]
        rw [← Real.rpow_mul hR_pos.le, show (3 : ℝ) / 2 * ((-3 : ℝ) + 1) = -3 by norm_num,
          show -R ^ (-3 : ℝ) / ((-3 : ℝ) + 1) = R ^ (-3 : ℝ) / 2 by ring]
        linarith [Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (-3 : ℝ) ≤ -2),
          (Real.rpow_pos_of_pos hR_pos (-3 : ℝ)).le, heq2]
      have hs0_m3 : -s₀ ^ ((-4 : ℝ) + 1) / ((-4 : ℝ) + 1) ≤ 1 / R ^ 2 := by
        dsimp [s₀]
        rw [← Real.rpow_mul hR_pos.le, show (3 : ℝ) / 2 * ((-4 : ℝ) + 1) = -9 / 2 by norm_num,
          show -R ^ (-9 / 2 : ℝ) / ((-4 : ℝ) + 1) = R ^ (-9 / 2 : ℝ) / 3 by ring]
        linarith [Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (-9 / 2 : ℝ) ≤ -2),
          (Real.rpow_pos_of_pos hR_pos (-9 / 2 : ℝ)).le, heq2]
      have hC1_t : C₁ * (-s₀ ^ ((-3 : ℝ) + 1) / ((-3 : ℝ) + 1)) ≤ C₁ / R ^ 2 := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hs0_m2 hC₁.le
      have hC2_t : C₂ * (-s₀ ^ ((-4 : ℝ) + 1) / ((-4 : ℝ) + 1)) ≤ C₂ / R ^ 2 := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hs0_m3 hC₂.le
      linarith [show (C₁ + C₂ + 52) / R ^ 2 =
        C₁ / R ^ 2 + C₂ / R ^ 2 + 16 / R ^ 2 + 24 / R ^ 2 + 12 / R ^ 2 by ring]
    rw [latticePotentialKernel_sub_main_eq hx, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have hsplit : ∫ s in Ioi (0 : ℝ), (px s - gx s) =
        ((∫ s in Ioc 0 s₀, px s) - (∫ s in Ioc 0 s₀, gx s)) + ∫ s in Ioi s₀, (px s - gx s) := by
      have hu := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hipx_0s.sub higx_0s) hipx_gx_s
      rw [Ioc_union_Ioi_eq_Ioi hs₀_pos.le] at hu
      have hsub0 := integral_sub hipx_0s higx_0s
      simp only [Pi.sub_apply] at hu
      linarith
    change 2 * |∫ s in Ioi (0 : ℝ), (px s - gx s)| ≤ Clarge / latticeNormSq x
    rw [hsplit, ← latticeNorm_sq]
    have htri := (abs_add_le
      ((∫ s in Ioc 0 s₀, px s) - (∫ s in Ioc 0 s₀, gx s))
      (∫ s in Ioi s₀, (px s - gx s))).trans
      (add_le_add (abs_sub (∫ s in Ioc 0 s₀, px s) (∫ s in Ioc 0 s₀, gx s)) le_rfl)
    dsimp [Clarge]
    linarith [hsmall_px, hsmall_gx, hlarge_tail,
      show 2 * (Cpx + Cgx + C₁ + C₂ + 52) / R ^ 2 =
        2 * (Cpx / R ^ 2 + Cgx / R ^ 2 + (C₁ + C₂ + 52) / R ^ 2) by ring]
  let F : Finset (Fin 2 → ℤ) := (finite_setOf_latticeNorm_le 2 2).toFinset
  let err : (Fin 2 → ℤ) → ℝ := fun z ↦
    |latticePotentialKernel z -
      ((2 / Real.pi) * Real.log (latticeNorm z) + latticePotentialConst2D)|
  let Csmall : ℝ := ∑ z ∈ F, err z * latticeNormSq z
  refine ⟨max Clarge (Csmall + 1), lt_max_of_lt_left hClarge_pos, fun x hx ↦ ?_⟩
  have hR2_pos : 0 < latticeNormSq x := by
    rw [← latticeNorm_sq]; exact pow_pos (latticeNorm_pos_of_ne_zero hx) 2
  by_cases hR : 2 ≤ latticeNorm x
  · exact (hlarge x hR).trans (div_le_div_of_nonneg_right (le_max_left _ _) hR2_pos.le)
  · have hxF : x ∈ F := (Set.Finite.mem_toFinset _).mpr (le_of_not_ge hR)
    have hle : err x * latticeNormSq x ≤ Csmall :=
      Finset.single_le_sum (fun z _ ↦ mul_nonneg (abs_nonneg _) (latticeNormSq_nonneg z)) hxF
    exact (le_div_iff₀ hR2_pos).mpr (hle.trans ((by linarith : Csmall ≤ Csmall + 1).trans
      (le_max_right _ _)))

/-- `Asymptotics.IsBigO` formulation of the `O(|x|⁻²)` asymptotic expansion of
`latticePotentialKernel` along `Filter.cofinite`. -/
theorem latticePotentialKernel_asymptotic_isBigO :
    (fun x : Fin 2 → ℤ ↦
      latticePotentialKernel x -
        ((2 / Real.pi) * Real.log (latticeNorm x) + latticePotentialConst2D)) =O[Filter.cofinite]
      (fun x : Fin 2 → ℤ ↦ (latticeNormSq x)⁻¹) := by
  obtain ⟨C, _, hC⟩ := exists_latticePotentialKernel_asymptotic
  refine Asymptotics.IsBigO.of_bound C ?_
  have hmem : {x : Fin 2 → ℤ | x ≠ 0} ∈ Filter.cofinite := by
    rw [Filter.mem_cofinite]; simp
  filter_upwards [hmem] with x (hx : x ≠ 0)
  have hR2_pos : 0 < latticeNormSq x := by
    rw [← latticeNorm_sq]; exact pow_pos (latticeNorm_pos_of_ne_zero hx) 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR2_pos), ← div_eq_mul_inv]
  exact hC x hx

private lemma latticeNorm_add_le {d : ℕ} (x y : Fin d → ℤ) :
    latticeNorm (x + y) ≤ latticeNorm x + latticeNorm y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin d ↦ (x j : ℝ)) (fun j : Fin d ↦ (y j : ℝ))
  have hprod : ∑ j : Fin d, (x j : ℝ) * (y j : ℝ) ≤ latticeNorm x * latticeNorm y := by
    have h1 : (∑ j : Fin d, (x j : ℝ) * (y j : ℝ)) ^ 2 ≤ (latticeNorm x * latticeNorm y) ^ 2 := by
      rw [mul_pow, latticeNorm_sq, latticeNorm_sq, latticeNormSq_def, latticeNormSq_def]
      exact hcs
    exact le_of_abs_le ((sq_le_sq.mp h1).trans_eq
      (abs_of_nonneg (mul_nonneg (latticeNorm_nonneg x) (latticeNorm_nonneg y))))
  have hsq : latticeNorm (x + y) ^ 2 ≤ (latticeNorm x + latticeNorm y) ^ 2 := by
    rw [latticeNorm_sq, latticeNormSq_def]
    calc ∑ j : Fin d, ((x + y) j : ℝ) ^ 2
        = (∑ j : Fin d, (x j : ℝ) ^ 2) + (∑ j : Fin d, (y j : ℝ) ^ 2) +
            2 * ∑ j : Fin d, (x j : ℝ) * (y j : ℝ) := by
          simp_rw [Pi.add_apply, Int.cast_add, add_sq, mul_assoc, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          ring
      _ ≤ latticeNorm x ^ 2 + latticeNorm y ^ 2 + 2 * (latticeNorm x * latticeNorm y) := by
          rw [latticeNorm_sq, latticeNorm_sq, latticeNormSq_def, latticeNormSq_def]; linarith
      _ = (latticeNorm x + latticeNorm y) ^ 2 := by ring
  nlinarith [latticeNorm_nonneg (x + y), latticeNorm_nonneg x, latticeNorm_nonneg y]

/-- Differences of the 2D lattice potential kernel vanish at infinity:
`latticePotentialKernel (x - z) - latticePotentialKernel x → 0` along `Filter.cofinite`. -/
theorem tendsto_latticePotentialKernel_sub_cofinite (z : Fin 2 → ℤ) :
    Tendsto (fun x : Fin 2 → ℤ ↦ latticePotentialKernel (x - z) - latticePotentialKernel x)
      Filter.cofinite (𝓝 0) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_latticePotentialKernel_asymptotic
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := latticeNorm z
  have hM_nn : 0 ≤ M := latticeNorm_nonneg z
  set K : ℝ := (4 / Real.pi) * M + 5 * C + 1
  set R₀ : ℝ := max (2 * (M + 1)) (K / ε + 1)
  filter_upwards [eventually_le_latticeNorm_cofinite 2 R₀] with x hxR₀
  have hRx_ge : 2 * (M + 1) ≤ latticeNorm x := (le_max_left _ _).trans hxR₀
  have hRx_gt_Kε : K / ε < latticeNorm x := by
    linarith [(le_max_right (2 * (M + 1)) (K / ε + 1)).trans hxR₀]
  have hRx_pos : 0 < latticeNorm x := by linarith
  have hx_ne : x ≠ 0 := by intro h; rw [h, latticeNorm_zero] at hRx_pos; exact lt_irrefl 0 hRx_pos
  have htri_up : latticeNorm (x - z) ≤ latticeNorm x + M := by
    simpa only [sub_eq_add_neg, latticeNorm_neg] using latticeNorm_add_le x (-z)
  have htri_low : latticeNorm x - M ≤ latticeNorm (x - z) := by
    have := latticeNorm_add_le (x - z) z; rw [sub_add_cancel] at this; linarith
  have hRxz_half : latticeNorm x / 2 ≤ latticeNorm (x - z) := by linarith
  have hRxz_pos : 0 < latticeNorm (x - z) := by linarith
  have hxz_ne : x - z ≠ 0 := by
    intro h; rw [h, latticeNorm_zero] at hRxz_pos; exact lt_irrefl 0 hRxz_pos
  have he_xz := hC (x - z) hxz_ne
  have he_x := hC x hx_ne
  have hlog_up : Real.log (latticeNorm (x - z)) - Real.log (latticeNorm x) ≤
      2 * M / latticeNorm x := by
    rw [← Real.log_div hRxz_pos.ne' hRx_pos.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hRxz_pos hRx_pos)).trans ?_
    calc latticeNorm (x - z) / latticeNorm x - 1
        ≤ (latticeNorm x + M) / latticeNorm x - 1 := by gcongr
      _ = M / latticeNorm x := by field_simp [hRx_pos.ne']; ring
      _ ≤ 2 * M / latticeNorm x := by gcongr; linarith
  have hlog_low : Real.log (latticeNorm x) - Real.log (latticeNorm (x - z)) ≤
      2 * M / latticeNorm x := by
    rw [← Real.log_div hRx_pos.ne' hRxz_pos.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hRx_pos hRxz_pos)).trans ?_
    calc latticeNorm x / latticeNorm (x - z) - 1
        ≤ (latticeNorm (x - z) + M) / latticeNorm (x - z) - 1 := by gcongr; linarith
      _ = M / latticeNorm (x - z) := by field_simp [hRxz_pos.ne']; ring
      _ ≤ M / (latticeNorm x / 2) := div_le_div_of_nonneg_left hM_nn (half_pos hRx_pos) hRxz_half
      _ = 2 * M / latticeNorm x := by ring
  have hlog_abs : |Real.log (latticeNorm (x - z)) - Real.log (latticeNorm x)| ≤
      2 * M / latticeNorm x := abs_le.mpr ⟨by linarith, hlog_up⟩
  have herr_x : C / latticeNormSq x ≤ C / latticeNorm x := by
    rw [← latticeNorm_sq]; exact div_le_div_of_nonneg_left hC_pos.le hRx_pos (by nlinarith)
  have herr_xz : C / latticeNormSq (x - z) ≤ 4 * C / latticeNorm x := by
    rw [← latticeNorm_sq]
    calc C / latticeNorm (x - z) ^ 2
        ≤ C / (latticeNorm x / 2) ^ 2 :=
          div_le_div_of_nonneg_left hC_pos.le (by positivity) (by nlinarith)
      _ = 4 * C / latticeNorm x ^ 2 := by field_simp [hRx_pos.ne']; ring
      _ ≤ 4 * C / latticeNorm x :=
          div_le_div_of_nonneg_left (by positivity) hRx_pos (by nlinarith)
  set exz : ℝ := latticePotentialKernel (x - z) -
    ((2 / Real.pi) * Real.log (latticeNorm (x - z)) + latticePotentialConst2D)
  set ex : ℝ := latticePotentialKernel x -
    ((2 / Real.pi) * Real.log (latticeNorm x) + latticePotentialConst2D)
  set dl : ℝ := Real.log (latticeNorm (x - z)) - Real.log (latticeNorm x)
  rw [Real.dist_eq, sub_zero, show latticePotentialKernel (x - z) - latticePotentialKernel x =
    (exz - ex) + (2 / Real.pi) * dl by dsimp [exz, ex, dl]; ring]
  have htri := (abs_add_le (exz - ex) ((2 / Real.pi) * dl)).trans
    (add_le_add (abs_sub exz ex) le_rfl)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)] at htri
  have hlog_term : (2 / Real.pi) * |dl| ≤ (4 / Real.pi) * M / latticeNorm x :=
    (mul_le_mul_of_nonneg_left hlog_abs (by positivity)).trans_eq (by ring)
  have htot : |(exz - ex) + (2 / Real.pi) * dl| ≤ K / latticeNorm x := by
    have hK_split : K / latticeNorm x =
        4 * C / latticeNorm x + C / latticeNorm x + (4 / Real.pi) * M / latticeNorm x +
          1 / latticeNorm x := by dsimp [K]; ring
    have h1_nn : 0 ≤ 1 / latticeNorm x := by positivity
    linarith [htri, he_xz, he_x, herr_x, herr_xz, hlog_term, hK_split]
  exact htot.trans_lt ((div_lt_iff₀ hRx_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hRx_gt_Kε]))

end Asymptotics

/-! ### Section 5: Exact Planar Hitting Formula and Distant-Vertex Hitting Lower Bound -/

section PlanarHitting

/-- Exact two-point hitting probability before the origin on `ℤ²`: for every `y ≠ 0` and every
starting point `x : Fin 2 → ℤ`,
`(latticeWalk 2).hitBeforeProb {y} {0} x = (a(x) + a(y) - a(x - y)) / (2 * a(y))`. -/
theorem latticeWalk_two_hitBeforeProb_singleton_origin {y : Fin 2 → ℤ} (hy : y ≠ 0)
    (x : Fin 2 → ℤ) :
    (latticeWalk 2).hitBeforeProb {y} {0} x =
      (latticePotentialKernel x + latticePotentialKernel y -
        latticePotentialKernel (x - y)) / (2 * latticePotentialKernel y) := by
  have hay_pos : 0 < latticePotentialKernel y := latticePotentialKernel_pos hy
  have h2ay_pos : 0 < 2 * latticePotentialKernel y := mul_pos zero_lt_two hay_pos
  let u : (Fin 2 → ℤ) → ℝ := fun z ↦
    (latticePotentialKernel z + latticePotentialKernel y -
      latticePotentialKernel (z - y)) / (2 * latticePotentialKernel y)
  have hhit : ∀ z : Fin 2 → ℤ,
      markovChainLaw (Measure.dirac z) (latticeWalk 2)
        {ω | hittingAfter (fun k ω ↦ ω k) ({y} ∪ {0}) 0 ω ≠ ⊤} = 1 := fun z ↦ by
    have hmeas : MeasurableSet
        {ω : ℕ → Fin 2 → ℤ | hittingAfter (fun k ω ↦ ω k) ({y} ∪ {0}) 0 ω ≠ ⊤} :=
      measurableSet_hittingAfter_coord_ne_top
        ((measurableSet_singleton y).union (measurableSet_singleton 0)) 0
    rw [← prob_compl_eq_zero_iff hmeas]
    exact ae_iff.mp ((latticeWalk_ae_forall_infinite_visits (d := 2) le_rfl
      (Measure.dirac z)).mono fun ω hinf ↦ by
      obtain ⟨m, hm⟩ := (hinf 0).nonempty
      exact ((hittingAfter_le_of_mem (Nat.zero_le m) (Or.inr hm)).trans_lt
        (WithTop.coe_lt_top m)).ne)
  have hbdd : ∃ M : ℝ, ∀ z : Fin 2 → ℤ, |u z| ≤ M := by
    have hev : ∀ᶠ z : Fin 2 → ℤ in Filter.cofinite,
        |latticePotentialKernel (z - y) - latticePotentialKernel z| < 1 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
        (tendsto_latticePotentialKernel_sub_cofinite y).eventually
          (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    rw [Filter.eventually_cofinite] at hev
    let F : Finset (Fin 2 → ℤ) := hev.toFinset
    let Mdiff : ℝ := 1 + ∑ z ∈ F, |latticePotentialKernel (z - y) - latticePotentialKernel z|
    have hdiff_le (z : Fin 2 → ℤ) :
        |latticePotentialKernel (z - y) - latticePotentialKernel z| ≤ Mdiff := by
      by_cases hz : z ∈ F
      · have := Finset.single_le_sum (fun w _ ↦ abs_nonneg
          (latticePotentialKernel (w - y) - latticePotentialKernel w)) hz
        dsimp [Mdiff]; linarith
      · have hlt : |latticePotentialKernel (z - y) - latticePotentialKernel z| < 1 := by
          by_contra hge; exact hz ((Set.Finite.mem_toFinset hev).mpr hge)
        have hsum_nn : 0 ≤ ∑ w ∈ F, |latticePotentialKernel (w - y) - latticePotentialKernel w| :=
          Finset.sum_nonneg fun w _ ↦ abs_nonneg _
        dsimp [Mdiff]; linarith
    refine ⟨(latticePotentialKernel y + Mdiff) / (2 * latticePotentialKernel y), fun z ↦ ?_⟩
    dsimp [u]
    rw [show latticePotentialKernel z + latticePotentialKernel y -
        latticePotentialKernel (z - y) =
      latticePotentialKernel y -
        (latticePotentialKernel (z - y) - latticePotentialKernel z) by ring,
      abs_div, abs_of_pos h2ay_pos]
    exact div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add (le_of_eq (abs_of_pos hay_pos)) (hdiff_le z))) h2ay_pos.le
  have huB : ∀ z ∈ ({y} : Set (Fin 2 → ℤ)), u z = 1 := by
    rintro z rfl; dsimp [u]
    rw [sub_self, latticePotentialKernel_zero, sub_zero, ← two_mul, div_self h2ay_pos.ne']
  have huC : ∀ z ∈ ({0} : Set (Fin 2 → ℤ)), u z = 0 := by
    rintro z rfl; dsimp [u]
    rw [latticePotentialKernel_zero, zero_add, zero_sub, latticePotentialKernel_neg, sub_self,
      zero_div]
  have hharm : ∀ z ∉ ({y} : Set (Fin 2 → ℤ)) ∪ {0}, u z = ∫ w, u w ∂(latticeWalk 2 z) := by
    intro z hz
    have hzy : z ≠ y := fun h ↦ hz (Or.inl h)
    have hz0 : z ≠ 0 := fun h ↦ hz (Or.inr h)
    have hp_z := sum_neighborFinset_latticePotentialKernel_sub z
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz0] at hp_z
    have hp_zy := sum_neighborFinset_latticePotentialKernel_sub (z - y)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (sub_ne_zero.mpr hzy)] at hp_zy
    have hshift : ∑ w ∈ (SimpleGraph.latticeGraph 2).neighborFinset z,
        latticePotentialKernel (w - y) =
      ∑ v ∈ (SimpleGraph.latticeGraph 2).neighborFinset (z - y), latticePotentialKernel v := by
      rw [sum_neighborFinset_latticeGraph_eq, sum_neighborFinset_latticeGraph_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1 <;> (congr 1; ext j; simp; ring)
    have hcard : (((SimpleGraph.latticeGraph 2).neighborFinset z).card : ℝ) = 4 := by
      exact_mod_cast card_neighborFinset_latticeGraph_two z
    rw [integral_latticeWalk_eq_sum_neighborFinset 2 u z, Nat.cast_ofNat]; dsimp [u]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, hcard, hshift]
    have h1 : ∑ w ∈ (SimpleGraph.latticeGraph 2).neighborFinset z, latticePotentialKernel w =
        4 * latticePotentialKernel z := by linarith
    have h2 : ∑ v ∈ (SimpleGraph.latticeGraph 2).neighborFinset (z - y), latticePotentialKernel v =
        4 * latticePotentialKernel (z - y) := by linarith
    rw [h1, h2]; field_simp [hay_pos.ne']; ring
  exact ((latticeWalk 2).eq_hitBeforeProb_of_bounded
    (measurableSet_singleton y) (measurableSet_singleton 0) (Set.disjoint_singleton.mpr hy)
    hhit Measurable.of_discrete hbdd huB huC hharm x).symm

private lemma intL1Norm_cast_two (z : Fin 2 → ℤ) :
    (Combinatorics.Grid.intL1Norm z : ℝ) = |(z 0 : ℝ)| + |(z 1 : ℝ)| := by
  rw [Combinatorics.Grid.intL1Norm_def, Fin.sum_univ_two, Nat.cast_add]
  congr 1 <;> rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private lemma latticeNorm_le_intL1Norm (z : Fin 2 → ℤ) :
    latticeNorm z ≤ (Combinatorics.Grid.intL1Norm z : ℝ) := by
  have hsq : latticeNorm z ^ 2 ≤ (Combinatorics.Grid.intL1Norm z : ℝ) ^ 2 := by
    rw [latticeNorm_sq, latticeNormSq_def, Fin.sum_univ_two, intL1Norm_cast_two]
    nlinarith [abs_nonneg (z 0 : ℝ), abs_nonneg (z 1 : ℝ), sq_abs (z 0 : ℝ), sq_abs (z 1 : ℝ)]
  nlinarith [latticeNorm_nonneg z, Nat.cast_nonneg (α := ℝ) (Combinatorics.Grid.intL1Norm z)]

private lemma intL1Norm_div_two_le_latticeNorm (z : Fin 2 → ℤ) :
    (Combinatorics.Grid.intL1Norm z : ℝ) / 2 ≤ latticeNorm z := by
  have hsq : (Combinatorics.Grid.intL1Norm z : ℝ) ^ 2 ≤ (2 * latticeNorm z) ^ 2 := by
    rw [mul_pow, latticeNorm_sq, latticeNormSq_def, Fin.sum_univ_two, intL1Norm_cast_two]
    nlinarith [sq_nonneg (|(z 0 : ℝ)| - |(z 1 : ℝ)|), sq_abs (z 0 : ℝ), sq_abs (z 1 : ℝ)]
  nlinarith [latticeNorm_nonneg z, Nat.cast_nonneg (α := ℝ) (Combinatorics.Grid.intL1Norm z)]

/-- Uniform lower bound on the probability that a 2D simple symmetric random walk hits a vertex on
the `ℓ₁`-sphere of radius `⌊λ N⌋₊` before the origin when started from the `ℓ₁`-sphere of radius
`⌊N⌋₊`, for any `λ > 11 / 10` and sufficiently large `N`. -/
theorem exists_planar_hitBeforeProb_origin_lower {lam : ℝ} (hlam : 11 / 10 < lam) :
    ∃ C₄ > 0, ∃ c₄ ∈ Ioo (0 : ℝ) 1,
      ∀ N : ℝ, C₄ < N → ∀ x₁ x₂ : Fin 2 → ℤ,
        Combinatorics.Grid.intL1Norm x₁ = ⌊N⌋₊ →
        Combinatorics.Grid.intL1Norm x₂ = ⌊lam * N⌋₊ →
        c₄ ≤ (latticeWalk 2).hitBeforeProb {x₂} {0} x₁ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_latticePotentialKernel_asymptotic
  have hlam_pos : 0 < lam := by linarith
  set κ₂ : ℝ := latticePotentialConst2D
  set A : ℝ := (2 / Real.pi) * |Real.log 4 - Real.log (lam / 4) + Real.log (1 + lam)| +
    |κ₂| + 3 * C + 1
  set B : ℝ := 2 * ((2 / Real.pi) * Real.log lam + |κ₂| + C) + 1
  set C₄ : ℝ := max 40 (Real.exp ((Real.pi / 4) * (4 * A + B)))
  refine ⟨C₄, lt_max_of_lt_left (by positivity), 1 / 4, ⟨by norm_num, by norm_num⟩,
    fun N hN x₁ x₂ hx₁ hx₂ ↦ ?_⟩
  have hN40 : 40 < N := (le_max_left _ _).trans_lt hN
  have hN_pos : 0 < N := by linarith
  have hlogN_big : 4 * A + B < (4 / Real.pi) * Real.log N := by
    have hlt := Real.log_lt_log (Real.exp_pos _) ((le_max_right _ _).trans_lt hN)
    rw [Real.log_exp] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 4 / Real.pi)
    linarith [show (4 / Real.pi) * ((Real.pi / 4) * (4 * A + B)) = 4 * A + B by
      field_simp [Real.pi_ne_zero]]
  have hL1_x₁_le : (Combinatorics.Grid.intL1Norm x₁ : ℝ) ≤ N := hx₁ ▸ Nat.floor_le hN_pos.le
  have hL1_x₁_gt : N - 1 < (Combinatorics.Grid.intL1Norm x₁ : ℝ) := hx₁ ▸ Nat.sub_one_lt_floor N
  have hL1_x₂_le : (Combinatorics.Grid.intL1Norm x₂ : ℝ) ≤ lam * N :=
    hx₂ ▸ Nat.floor_le (by positivity)
  have hL1_x₂_gt : lam * N - 1 < (Combinatorics.Grid.intL1Norm x₂ : ℝ) :=
    hx₂ ▸ Nat.sub_one_lt_floor (lam * N)
  have hRx₁_low : N / 4 ≤ latticeNorm x₁ := by linarith [intL1Norm_div_two_le_latticeNorm x₁]
  have hRx₁_up : latticeNorm x₁ ≤ N := (latticeNorm_le_intL1Norm x₁).trans hL1_x₁_le
  have hRx₂_low : (lam / 4) * N ≤ latticeNorm x₂ := by
    have hlamN : 2 ≤ (lam / 2) * N := by nlinarith
    linarith [intL1Norm_div_two_le_latticeNorm x₂]
  have hRx₂_up : latticeNorm x₂ ≤ lam * N := (latticeNorm_le_intL1Norm x₂).trans hL1_x₂_le
  have hL1_diff_gt : 3 < (Combinatorics.Grid.intL1Norm (x₁ - x₂) : ℝ) := by
    have htri : (Combinatorics.Grid.intL1Norm x₂ : ℝ) ≤
        (Combinatorics.Grid.intL1Norm x₁ : ℝ) + (Combinatorics.Grid.intL1Norm (x₁ - x₂) : ℝ) := by
      rw [intL1Norm_cast_two, intL1Norm_cast_two, intL1Norm_cast_two]
      simp only [Pi.sub_apply, Int.cast_sub]
      linarith [abs_sub_abs_le_abs_sub (x₂ 0 : ℝ) (x₁ 0 : ℝ),
        abs_sub_abs_le_abs_sub (x₂ 1 : ℝ) (x₁ 1 : ℝ),
        abs_sub_comm (x₁ 0 : ℝ) (x₂ 0 : ℝ), abs_sub_comm (x₁ 1 : ℝ) (x₂ 1 : ℝ)]
    nlinarith
  have hL1_diff_le : (Combinatorics.Grid.intL1Norm (x₁ - x₂) : ℝ) ≤ (1 + lam) * N := by
    have htri : (Combinatorics.Grid.intL1Norm (x₁ - x₂) : ℝ) ≤
        (Combinatorics.Grid.intL1Norm x₁ : ℝ) + (Combinatorics.Grid.intL1Norm x₂ : ℝ) := by
      rw [intL1Norm_cast_two, intL1Norm_cast_two, intL1Norm_cast_two]
      simp only [Pi.sub_apply, Int.cast_sub]
      linarith [abs_sub (x₁ 0 : ℝ) (x₂ 0 : ℝ), abs_sub (x₁ 1 : ℝ) (x₂ 1 : ℝ)]
    nlinarith
  have hRdiff_low : 1 ≤ latticeNorm (x₁ - x₂) := by
    linarith [intL1Norm_div_two_le_latticeNorm (x₁ - x₂)]
  have hRdiff_up : latticeNorm (x₁ - x₂) ≤ (1 + lam) * N :=
    (latticeNorm_le_intL1Norm (x₁ - x₂)).trans hL1_diff_le
  have hRx₁_ge1 : 1 ≤ latticeNorm x₁ := by linarith
  have hRx₂_ge1 : 1 ≤ latticeNorm x₂ := by nlinarith
  have hx₁_ne : x₁ ≠ 0 := fun h ↦ by rw [h, latticeNorm_zero] at hRx₁_ge1; linarith
  have hx₂_ne : x₂ ≠ 0 := fun h ↦ by rw [h, latticeNorm_zero] at hRx₂_ge1; linarith
  have hdiff_ne : x₁ - x₂ ≠ 0 := fun h ↦ by rw [h, latticeNorm_zero] at hRdiff_low; linarith
  have hR2_ge1 {z : Fin 2 → ℤ} (hz : 1 ≤ latticeNorm z) : 1 ≤ latticeNormSq z := by
    rw [← latticeNorm_sq]; nlinarith
  have he₁ := (hC x₁ hx₁_ne).trans (div_le_self hC_pos.le (hR2_ge1 hRx₁_ge1))
  have he₂ := (hC x₂ hx₂_ne).trans (div_le_self hC_pos.le (hR2_ge1 hRx₂_ge1))
  have he_d := (hC (x₁ - x₂) hdiff_ne).trans (div_le_self hC_pos.le (hR2_ge1 hRdiff_low))
  have hlog₁ : Real.log N - Real.log 4 ≤ Real.log (latticeNorm x₁) := by
    rw [← Real.log_div hN_pos.ne' (by norm_num)]; exact Real.log_le_log (by positivity) hRx₁_low
  have hlog₂_low : Real.log (lam / 4) + Real.log N ≤ Real.log (latticeNorm x₂) := by
    rw [← Real.log_mul (by positivity) hN_pos.ne']; exact Real.log_le_log (by positivity) hRx₂_low
  have hlog₂_up : Real.log (latticeNorm x₂) ≤ Real.log lam + Real.log N := by
    rw [← Real.log_mul hlam_pos.ne' hN_pos.ne']; exact Real.log_le_log (by linarith) hRx₂_up
  have hlog_d : Real.log (latticeNorm (x₁ - x₂)) ≤ Real.log (1 + lam) + Real.log N := by
    rw [← Real.log_mul (by positivity) hN_pos.ne']; exact Real.log_le_log (by linarith) hRdiff_up
  have hnum : (2 / Real.pi) * Real.log N - A ≤ latticePotentialKernel x₁ +
      latticePotentialKernel x₂ - latticePotentialKernel (x₁ - x₂) := by
    have hlog_comb : Real.log N - |Real.log 4 - Real.log (lam / 4) + Real.log (1 + lam)| ≤
        Real.log (latticeNorm x₁) + Real.log (latticeNorm x₂) -
          Real.log (latticeNorm (x₁ - x₂)) := by
      linarith [le_abs_self (Real.log 4 - Real.log (lam / 4) + Real.log (1 + lam))]
    have hlog_mul := mul_le_mul_of_nonneg_left hlog_comb (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    rw [mul_sub] at hlog_mul; dsimp [A]
    linarith [(abs_le.mp he₁).1, (abs_le.mp he₂).1, (abs_le.mp he_d).2, neg_abs_le κ₂, hlog_mul]
  have hden_pos : 0 < 2 * latticePotentialKernel x₂ :=
    mul_pos zero_lt_two (latticePotentialKernel_pos hx₂_ne)
  have hden_up : 2 * latticePotentialKernel x₂ ≤ (4 / Real.pi) * Real.log N + B := by
    have hlog_mul := mul_le_mul_of_nonneg_left hlog₂_up (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    rw [mul_add] at hlog_mul; dsimp [B]
    linarith [(abs_le.mp he₂).2, le_abs_self κ₂, hlog_mul,
      show 2 * (2 / Real.pi * Real.log N) = 4 / Real.pi * Real.log N by ring,
      show 2 * (2 / Real.pi * Real.log lam + |κ₂| + C) =
        2 * (2 / Real.pi * Real.log lam) + 2 * |κ₂| + 2 * C by ring]
  rw [latticeWalk_two_hitBeforeProb_singleton_origin hx₂_ne x₁, le_div_iff₀ hden_pos]
  calc (1 / 4 : ℝ) * (2 * latticePotentialKernel x₂)
      ≤ (1 / 4) * ((4 / Real.pi) * Real.log N + B) :=
        mul_le_mul_of_nonneg_left hden_up (by positivity)
    _ ≤ (2 / Real.pi) * Real.log N - A := by
        linarith [show 2 / Real.pi * Real.log N = (1 / 2) * (4 / Real.pi * Real.log N) by ring]
    _ ≤ latticePotentialKernel x₁ + latticePotentialKernel x₂ -
          latticePotentialKernel (x₁ - x₂) := hnum

/-- Concrete `[Nontrivial]` boundary witness: hitting `(1, 0)` before `(0, 0)` from `(1, 0)` has
probability `1`. -/
theorem latticeWalk_two_hitBeforeProb_cons_one_zero_self :
    (latticeWalk 2).hitBeforeProb {![1, 0]} {0} ![1, 0] = 1 := by
  have hne : (![1, 0] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  rw [latticeWalk_two_hitBeforeProb_singleton_origin hne, sub_self, latticePotentialKernel_zero,
    latticePotentialKernel_cons_one_zero]; norm_num

/-- Concrete `[Nontrivial]` interior witness: starting at `(1, 0)`, hitting `(1, 1)` before
`(0, 0)` has exact probability `1 / 2`. -/
theorem latticeWalk_two_hitBeforeProb_cons_one_one_from_one_zero :
    (latticeWalk 2).hitBeforeProb {![1, 1]} {0} ![1, 0] = 1 / 2 := by
  have hne : (![1, 1] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hdiff : (![1, 0] - ![1, 1] : Fin 2 → ℤ) = -![0, 1] := by ext i; fin_cases i <;> decide
  rw [latticeWalk_two_hitBeforeProb_singleton_origin hne, hdiff, latticePotentialKernel_neg,
    latticePotentialKernel_cons_one_zero, latticePotentialKernel_cons_zero_one]
  have hne0 : latticePotentialKernel ![1, 1] ≠ 0 := (latticePotentialKernel_pos hne).ne'
  field_simp [hne0]; ring

/-- Concrete `[Nontrivial]` zero witness: hitting `y ≠ 0` before `0` starting at `0` has
probability `0`. -/
theorem latticeWalk_two_hitBeforeProb_origin {y : Fin 2 → ℤ} (hy : y ≠ 0) :
    (latticeWalk 2).hitBeforeProb {y} {0} 0 = 0 := by
  rw [latticeWalk_two_hitBeforeProb_singleton_origin hy, latticePotentialKernel_zero, zero_add,
    zero_sub, latticePotentialKernel_neg, sub_self, zero_div]

end PlanarHitting

end ProbabilityTheory

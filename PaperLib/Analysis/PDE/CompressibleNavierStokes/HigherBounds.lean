module

public import PaperLib.Analysis.CompressibleNavierStokes.SlabPropagation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import PaperLib.Analysis.PDE.CompressibleNavierStokes.SobolevTools

/-!
# Uniform All-Order Sobolev Bootstrap and Local-Cauchy Bounds

This module proves time-horizon-uniform all-order $L^2(\mathbb{R})$ Sobolev bounds and uniform
$L^\infty$ bounds on `(v, v_x, v_{xx})` and `(u, u_x, u_{xx}, u_{xxx})` over all smooth slab
solutions `(v, u)` on `[0, T₁] × ℝ` (`0 < T₁ ≤ T`) with admissible initial data `(v₀, u₀)`.

The induction on derivative order `n : ℕ` advances three estimates in lockstep:
1. `uniform_sobolev_step_u`: parabolic gradient estimate for `φ = ∂_x^n u`, bounding `∂_x^{n+1} u`.
2. `uniform_sobolev_step_h`: ODE $L^2$ Grönwall estimate for `w = ∂_x^{n+1} h`.
3. `uniform_sobolev_step_v`: elliptic recovery from `γ v^{-α-1} v_x = u - h` for `∂_x^{n+2} v`.
4. `uniform_sobolev_bounds` and `uniform_local_cauchy_bounds`: assemble the induction and apply
   1D Agmon to supply the exact initial-data bounds required by `exists_smooth_slab_solution`.

## Main results

- `PaperLib.CompressibleNavierStokes.uniform_sobolev_step_u`: inductive parabolic $L^2(\mathbb{R})$
  gradient step advancing from `∂_x^m v` (`1 ≤ m ≤ n + 1`) and `∂_x^m u` (`1 ≤ m ≤ n`) to
  `∂_x^{n+1} u`.
- `PaperLib.CompressibleNavierStokes.uniform_sobolev_step_h`: inductive ODE Grönwall step bounding
  `∂_x^{n+1} h` in $L^2(\mathbb{R})$ from the velocity bound at order `n + 1`.
- `PaperLib.CompressibleNavierStokes.uniform_sobolev_step_v`: elliptic recovery step bounding
  `∂_x^{n+2} v` in $L^2(\mathbb{R})$ from the differentiated effective-velocity identity
  `a v_x = u - h`.
- `PaperLib.CompressibleNavierStokes.uniform_sobolev_bounds`: horizon-uniform all-order spatial
  $L^2(\mathbb{R})$ Sobolev bounds for `v`, `u`, and `h` over smooth slab solutions on `[0, T₁]`.
- `PaperLib.CompressibleNavierStokes.uniform_local_cauchy_bounds`: horizon-uniform pointwise bounds
  on `v` (`c_T ≤ v ≤ C_T`), `∂_x^i v` (`i ≤ 2`), and `∂_x^i u` (`i ≤ 3`) via the 1D Agmon
  inequality.

## References

- O. A. Ladyzhenskaya, V. A. Solonnikov, and N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, Amer. Math. Soc., 1968, `doi:10.1090/mmono/023`.
- A. V. Kazhikhov and V. V. Shelukhin, *Unique global solution with respect to time of
  initial-boundary value problems for one-dimensional equations of a viscous gas*, J. Appl. Math.
  Mech. **41** (1977), 273–282, `doi:10.1016/0021-8928(77)90011-9`.
- P.-L. Lions, *Mathematical Topics in Fluid Mechanics, Vol. 2: Compressible Models*, Oxford
  University Press, Oxford, 1998.
- E. Feireisl, *Dynamics of Viscous Compressible Fluids*, Oxford University Press, Oxford, 2003,
  `doi:10.1093/acprof:oso/9780198528388.001.0001`.
- A. Mellet and A. Vasseur, *On the barotropic compressible Navier–Stokes equations*, Comm. Partial
  Differential Equations **32** (2007), 431–452, `doi:10.1080/03605300600857079`.
- Q. Jiu and Z. Xin, *The Cauchy problem for 1D compressible flows with density-dependent viscosity
  coefficients*, Kinet. Relat. Models **1** (2008), 313–330, `doi:10.3934/krm.2008.1.313`.
- B. Haspot, *Existence of global strong solution for the compressible Navier–Stokes equations with
  degenerate viscosity coefficients in 1D*, Math. Nachr. **291** (2018), 2188–2203,
  `doi:10.1002/mana.201700050`.
- P. Constantin, T. D. Drivas, H. Q. Nguyen, and F. Pasqualotto, *Compressible fluids and active
  potentials*, Ann. Inst. H. Poincaré C Anal. Non Linéaire **37** (2020), 145–180,
  `doi:10.1016/j.anihpc.2019.04.001`.
-/

public section

noncomputable section

open CompressibleNavierStokes

namespace PaperLib.CompressibleNavierStokes

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

section HigherOrderSobolevBootstrap

/-- Helper: extracts uniform $L^\infty$ bounds on `∂_x^m v` for `m ≤ n` and `m ≤ 1` from
`c_T ≤ v ≤ C_T`, `|v_x| ≤ M_v1_inf`, and `L²` bounds on `∂_x^m v` (`1 ≤ m ≤ n + 1`). -/
private theorem slice_v_linf_of_l2 {c_T C_T M_v1_inf M_n : ℝ}
    (hcT : 0 < c_T) {n : ℕ} {v_s : ℝ → ℝ}
    (hv_cd : ContDiff ℝ ∞ v_s)
    (hv_cc : ∀ x, c_T ≤ v_s x ∧ v_s x ≤ C_T)
    (hvx_inf : ∀ x, |deriv v_s x| ≤ M_v1_inf)
    (hv_l2 : ∀ m ∈ Finset.Icc 1 (n + 1),
      MemLp (iteratedDeriv m v_s) 2 volume ∧ (∫ x : ℝ, iteratedDeriv m v_s x ^ 2) ≤ M_n) :
    let M_inf : ℝ := max (max C_T M_v1_inf) (2 * Real.sqrt M_n)
    (∀ m ≤ n, ∀ x, |iteratedDeriv m v_s x| ≤ M_inf) ∧
    (∀ m ≤ 1, ∀ x, |iteratedDeriv m v_s x| ≤ M_inf) := by
  intro M_inf
  have h0 : ∀ x, |iteratedDeriv 0 v_s x| ≤ M_inf := fun x ↦ by
    rw [iteratedDeriv_zero, abs_of_pos (hcT.trans_le (hv_cc x).1)]
    exact (hv_cc x).2.trans ((le_max_left _ _).trans (le_max_left _ _))
  have h1 : ∀ x, |iteratedDeriv 1 v_s x| ≤ M_inf := fun x ↦ by
    rw [iteratedDeriv_one]
    exact (hvx_inf x).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨fun m hm x ↦ ?_, fun m hm x ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact h0 x
    · have hm_mem : m ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.2 ⟨hm_pos, by omega⟩
      have hm1_mem : m + 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hcd1 : ContDiff ℝ 1 (iteratedDeriv m v_s) :=
        (contDiff_iteratedDeriv_infty hv_cd m).of_le (by simp)
      have hd_eq : deriv (iteratedDeriv m v_s) = iteratedDeriv (m + 1) v_s :=
        (iteratedDeriv_succ (f := v_s) (n := m)).symm
      have hag := abs_le_sqrt_integral_sq_add_sqrt_deriv hcd1 (hv_l2 m hm_mem).1
        (hd_eq ▸ (hv_l2 (m + 1) hm1_mem).1) x
      rw [hd_eq] at hag
      have hs1 : Real.sqrt (∫ y : ℝ, iteratedDeriv m v_s y ^ 2) ≤ Real.sqrt M_n :=
        Real.sqrt_le_sqrt (hv_l2 m hm_mem).2
      have hs2 : Real.sqrt (∫ y : ℝ, iteratedDeriv (m + 1) v_s y ^ 2) ≤ Real.sqrt M_n :=
        Real.sqrt_le_sqrt (hv_l2 (m + 1) hm1_mem).2
      have h2 : |iteratedDeriv m v_s x| ≤ 2 * Real.sqrt M_n := by linarith
      exact h2.trans (le_max_right _ _)
  · interval_cases m
    · exact h0 x
    · exact h1 x

/-- Extracts both the `L²` membership/norm family on `m ∈ [1, n + 1]` and the derived `L∞`
slice derivative bounds on `v(t, ·)` from slab admissibility and the inductive `L²` bound. -/
private lemma slab_slice_v_l2_and_linf
    {v_minus u_minus v_plus u_plus T₁ c_T C_T M_v1_inf M_n t : ℝ} {n : ℕ}
    {v u : ℝ × ℝ → ℝ}
    (hadm : SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u)
    (ht : t ∈ Icc 0 T₁) (hcT : 0 < c_T)
    (hv_sl : ContDiff ℝ ∞ (fun y ↦ v (t, y)))
    (hv_cc : ∀ x, c_T ≤ v (t, x) ∧ v (t, x) ≤ C_T)
    (hvx_inf : ∀ x, |deriv (fun y ↦ v (t, y)) x| ≤ M_v1_inf)
    (hv_l2 : ∀ m ∈ Finset.Icc 1 (n + 1),
      (∫ x : ℝ, iteratedDeriv m (fun y ↦ v (t, y)) x ^ 2) ≤ M_n) :
    let M_inf : ℝ := max (max C_T M_v1_inf) (2 * Real.sqrt M_n)
    (∀ m ∈ Finset.Icc 1 (n + 1),
      MemLp (iteratedDeriv m (fun y ↦ v (t, y))) 2 volume ∧
      (∫ x : ℝ, iteratedDeriv m (fun y ↦ v (t, y)) x ^ 2) ≤ M_n) ∧
    ((∀ m ≤ n, ∀ x, |iteratedDeriv m (fun y ↦ v (t, y)) x| ≤ M_inf) ∧
      (∀ m ≤ 1, ∀ x, |iteratedDeriv m (fun y ↦ v (t, y)) x| ≤ M_inf)) := by
  have hv_l2_t : ∀ m ∈ Finset.Icc 1 (n + 1),
      MemLp (iteratedDeriv m (fun y ↦ v (t, y))) 2 volume ∧
      (∫ x : ℝ, iteratedDeriv m (fun y ↦ v (t, y)) x ^ 2) ≤ M_n := fun m hm ↦
    ⟨(hadm.2 m (Finset.mem_Icc.1 hm).1).choose_spec.2 t ht |>.1, hv_l2 m hm⟩
  exact ⟨hv_l2_t, slice_v_linf_of_l2 hcT hv_sl hv_cc hvx_inf hv_l2_t⟩

/-- Inductive parabolic step for velocity: advances the uniform $L^2(\mathbb{R})$ bound from
`∂_x^m v` (`1 ≤ m ≤ n + 1`) and `∂_x^m u` (`1 ≤ m ≤ n`) to `∂_x^{n+1} u`. -/
theorem uniform_sobolev_step_u
    {γ α v_minus u_minus v_plus u_plus T c_T C_T M_v1_inf M_n : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hT : 0 < T)
    (hcT : 0 < c_T) (hCT : 0 < C_T) (hMn : 0 ≤ M_n)
    {v₀ u₀ : ℝ → ℝ}
    (n : ℕ) :
    ∃ M_u_next ≥ 0, ∀ {T₁ : ℝ} {v u : ℝ × ℝ → ℝ},
      0 < T₁ → T₁ ≤ T →
      IsSmoothSlabSolution γ α 0 T₁ v u →
      SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u →
      (∀ x, v (0, x) = v₀ x) →
      (∀ x, u (0, x) = u₀ x) →
      (∀ t ∈ Icc 0 T₁, ∀ x, c_T ≤ v (t, x) ∧ v (t, x) ≤ C_T ∧
        |deriv (fun y ↦ v (t, y)) x| ≤ M_v1_inf) →
      (∀ t ∈ Icc 0 T₁, ∀ m ∈ Finset.Icc 1 (n + 1),
        (∫ x : ℝ, iteratedDeriv m (fun y ↦ v (t, y)) x ^ 2) ≤ M_n) →
      (∀ t ∈ Icc 0 T₁, ∀ m ∈ Finset.Icc 1 n,
        (∫ x : ℝ, iteratedDeriv m (fun y ↦ u (t, y)) x ^ 2) ≤ M_n) →
      ∀ t ∈ Icc 0 T₁,
        (∫ x : ℝ, iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x ^ 2) ≤ M_u_next := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  let M_inf : ℝ := max (max C_T M_v1_inf) (2 * Real.sqrt M_n)
  have hMinf_nn : 0 ≤ M_inf := le_trans (by positivity) (le_max_right _ _)
  let a_min : ℝ := γ * C_T ^ (-α - 1)
  have hamin_pos : 0 < a_min := mul_pos hγ_pos (Real.rpow_pos_of_pos hCT _)
  obtain ⟨⟨K_a1_raw, hKa1r_nn, hKa1r_bd⟩, _⟩ :=
    exists_iteratedDeriv_rpow_bounds 1 (-α - 1) c_T C_T M_inf hcT hMinf_nn
  let K_a1 : ℝ := γ * K_a1_raw
  have hKa_ex : ∀ k : Fin (n + 2), ∃ K ≥ 0, ∀ (v_s : ℝ → ℝ), ContDiff ℝ ∞ v_s →
      (∀ x, c_T ≤ v_s x ∧ v_s x ≤ C_T) →
      (∀ m ≤ k.1 + 1, ∀ x, |iteratedDeriv m v_s x| ≤ M_inf) →
      ∀ x, |iteratedDeriv (k.1 + 1) (fun y ↦ v_s y ^ (-α - 1)) x| ≤ K := fun k ↦
    (exists_iteratedDeriv_rpow_bounds (k.1 + 1) (-α - 1) c_T C_T M_inf hcT hMinf_nn).1
  choose K_ar hKar_nn hKar_bd using hKa_ex
  obtain ⟨K_al2_raw, hKal2r_nn, hKal2r_bd⟩ :=
    rpow_iteratedDeriv_l2_bound (n + 1) (by omega) (-α - 1) c_T C_T M_inf M_n hcT hMinf_nn hMn
  let K_al2 : ℝ := γ ^ 2 * K_al2_raw
  obtain ⟨K_pl2, hKpl2_nn, hKpl2_bd⟩ :=
    rpow_iteratedDeriv_l2_bound (n + 1) (by omega) (-γ) c_T C_T M_inf M_n hcT hMinf_nn hMn
  let A_term : Fin (n + 2) → ℝ := fun k ↦
    if k.1 = 0 then ((n + 1 : ℝ) * K_a1) ^ 2
    else if k.1 = n then K_al2
    else 0
  let B_term : Fin (n + 2) → ℝ := fun k ↦
    if k.1 = 0 then 0
    else if k.1 < n then (((n + 1).choose (k.1 + 1) : ℝ) * (γ * K_ar k)) ^ 2 * M_n
    else if k.1 = n then 2 * M_n * K_al2
    else K_pl2
  have hA_nn : ∀ k : Fin (n + 2), 0 ≤ A_term k := fun k ↦ by
    dsimp only [A_term]; split_ifs <;> positivity
  have hB_nn : ∀ k : Fin (n + 2), 0 ≤ B_term k := fun k ↦ by
    dsimp only [B_term]; split_ifs <;> positivity
  let C₁ : ℝ := (n + 2 : ℝ) * ∑ k : Fin (n + 2), A_term k
  let C₂ : ℝ := (n + 2 : ℝ) * ∑ k : Fin (n + 2), B_term k
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hA_nn k)
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hB_nn k)
  let E₀ : ℝ := ∫ x : ℝ, iteratedDeriv (n + 1) u₀ x ^ 2
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let M_u_next : ℝ := (E₀ + (C₂ / (2 * a_min)) * T) * Real.exp ((C₁ / (2 * a_min)) * T)
  refine ⟨M_u_next, by dsimp only [M_u_next]; positivity, ?_⟩
  intro T₁ v u hT₁ hT₁_le hsol hadm _ hu0 hv_cc hv_l2 hu_l2
  have hqual_all := slab_qualitative_deriv_l2 hγ hα hT₁ hsol hadm n
  rcases hsol with ⟨hv_cd, hu_cd, ⟨c_s, hc_s, C_s, _, hv_bd⟩, _, _, hmom⟩
  have hv_pos : ∀ t ∈ Icc 0 T₁, ∀ x, 0 < v (t, x) := fun t ht x ↦
    hc_s.trans_le (hv_bd t ht x).1
  let a : ℝ × ℝ → ℝ := fun p ↦ γ * v p ^ (-α - 1)
  let ut_fn : ℝ × ℝ → ℝ := fun p ↦
    deriv (fun y ↦ γ * v (p.1, y) ^ (-α - 1) * deriv (fun z ↦ u (p.1, z)) y -
      v (p.1, y) ^ (-γ)) p.2
  have ha_cd : ContDiffOn ℝ ∞ a (Icc 0 T₁ ×ˢ univ) :=
    contDiffOn_const.mul (contDiffOn_rpow_of_pos hv_cd (fun p hp ↦ hv_pos p.1 hp.1 p.2) (-α - 1))
  have hut_cd : ContDiffOn ℝ ∞ ut_fn (Icc 0 T₁ ×ˢ univ) := by
    let G : ℝ × ℝ → ℝ := fun p ↦
      a p * deriv (fun z ↦ u (p.1, z)) p.2 - v p ^ (-γ)
    have hG_cd : ContDiffOn ℝ ∞ G (Icc 0 T₁ ×ˢ univ) :=
      (ha_cd.mul (by simpa only [iteratedDeriv_one] using
        contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd 1)).sub
        (contDiffOn_rpow_of_pos hv_cd (fun p hp ↦ hv_pos p.1 hp.1 p.2) (-γ))
    simpa only [ut_fn, G, a, iteratedDeriv_one] using
      contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hG_cd 1
  have hut_eq : ∀ t ∈ Icc 0 T₁, ∀ x,
      derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t = ut_fn (t, x) := by
    intro t ht x
    have hm := hmom t ht x
    have hfun : (fun y ↦ (polytropicViscosity γ α (v (t, y)) / v (t, y)) *
        deriv (fun z ↦ u (t, z)) y) =
        fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y := by
      ext y; rw [polytropicViscosity_div_self γ α (hv_pos t ht y)]
    have hp_eq : (fun y ↦ polytropicPressure γ (v (t, y))) = fun y ↦ v (t, y) ^ (-γ) := rfl
    have h1_cd : ContDiff ℝ ∞ (fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y) :=
      (contDiff_snd_slice_slab ha_cd ht).mul
        ((contDiff_infty_iff_deriv.1 (contDiff_snd_slice_slab hu_cd ht)).2)
    have h2_cd : ContDiff ℝ ∞ (fun y ↦ v (t, y) ^ (-γ)) :=
      contDiffOn_univ.1 (contDiffOn_rpow_of_pos (contDiff_snd_slice_slab hv_cd ht).contDiffOn
        (fun y _ ↦ hv_pos t ht y) (-γ))
    rw [hfun, hp_eq] at hm
    dsimp only [ut_fn]
    rw [deriv_fun_sub (h1_cd.differentiable (by simp) x) (h2_cd.differentiable (by simp) x)]
    linarith
  let φ : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv n (fun y ↦ u (p.1, y)) p.2
  let φt : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv n (fun y ↦ ut_fn (p.1, y)) p.2
  let f : ℝ × ℝ → ℝ := fun p ↦ φt p - a p * deriv (deriv (fun y ↦ φ (p.1, y))) p.2
  have hφ_cd : ContDiffOn ℝ ∞ φ (Icc 0 T₁ ×ˢ univ) :=
    contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd n
  have hφt_cd : ContDiffOn ℝ ∞ φt (Icc 0 T₁ ×ˢ univ) :=
    contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hut_cd n
  have hφx_eq : ∀ t x, deriv (fun y ↦ φ (t, y)) x = iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x :=
    fun t x ↦ by dsimp only [φ]; rw [← iteratedDeriv_succ]
  have hφxx_eq : ∀ t x,
      deriv (deriv (fun y ↦ φ (t, y))) x = iteratedDeriv (n + 2) (fun y ↦ u (t, y)) x :=
    fun t x ↦ by
      have h1 : deriv (fun y ↦ φ (t, y)) = iteratedDeriv (n + 1) (fun y ↦ u (t, y)) :=
        funext (hφx_eq t)
      rw [h1, ← iteratedDeriv_succ]
  have hφtx_eq : ∀ t x,
      deriv (fun y ↦ φt (t, y)) x = iteratedDeriv (n + 1) (fun y ↦ ut_fn (t, y)) x :=
    fun t x ↦ by dsimp only [φt]; rw [← iteratedDeriv_succ]
  have hdt_φx : ∀ t ∈ Icc 0 T₁, ∀ x,
      HasDerivWithinAt (fun s ↦ deriv (fun y ↦ φ (s, y)) x)
        (deriv (fun y ↦ φt (t, y)) x) (Icc 0 T₁) t := by
    intro t ht x
    have hd := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd (n + 1) t ht x
    have hfun : (fun y ↦ derivWithin (fun s ↦ u (s, y)) (Icc 0 T₁) t) = fun y ↦ ut_fn (t, y) :=
      funext (hut_eq t ht)
    rw [hfun] at hd
    have hfn : (fun s ↦ deriv (fun y ↦ φ (s, y)) x) =
        fun s ↦ iteratedDeriv (n + 1) (fun y ↦ u (s, y)) x := funext fun s ↦ hφx_eq s x
    rw [hfn, hφtx_eq t x]
    exact hd
  have ha_lo : ∀ t ∈ Icc 0 T₁, ∀ x, a_min ≤ a (t, x) := fun t ht x ↦
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hv_pos t ht x) (hv_cc t ht x).2.1 (by linarith)) hγ_pos.le
  have hqual : ∃ K_s ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ deriv (fun y ↦ φ (t, y)) x) 2 volume ∧
      MemLp (fun x ↦ deriv (deriv (fun y ↦ φ (t, y))) x) 2 volume ∧
      MemLp (fun x ↦ φt (t, x)) 2 volume ∧
      MemLp (fun x ↦ deriv (fun y ↦ φt (t, y)) x) 2 volume ∧
      (∫ x : ℝ, deriv (fun y ↦ φ (t, y)) x ^ 2) ≤ K_s ∧
      (∫ x : ℝ, deriv (fun y ↦ φt (t, y)) x ^ 2) ≤ K_s := by
    obtain ⟨K₁, hK₁_nn, hK₁_bd⟩ := hadm.2 (n + 1) (by omega)
    obtain ⟨K₂, _, hK₂_bd⟩ := hadm.2 (n + 2) (by omega)
    obtain ⟨K₃, _, hK₃_bd⟩ := hqual_all.2
    refine ⟨max K₁ K₃, le_trans hK₁_nn (le_max_left _ _), fun t ht ↦ ?_⟩
    have h1 := hK₁_bd t ht
    have h2 := hK₂_bd t ht
    have h3 := hK₃_bd t ht
    have hφx_fun : (fun x ↦ deriv (fun y ↦ φ (t, y)) x) =
        iteratedDeriv (n + 1) (fun y ↦ u (t, y)) := funext (hφx_eq t)
    have hφxx_fun : (fun x ↦ deriv (deriv (fun y ↦ φ (t, y))) x) =
        iteratedDeriv (n + 2) (fun y ↦ u (t, y)) := funext (hφxx_eq t)
    have hφtx_fun : (fun x ↦ deriv (fun y ↦ φt (t, y)) x) =
        iteratedDeriv (n + 1) (fun y ↦ ut_fn (t, y)) := funext (hφtx_eq t)
    have hle1 : (∫ x : ℝ, deriv (fun y ↦ φ (t, y)) x ^ 2) ≤ K₁ := by
      simp only [hφx_eq]
      exact (integral_mono h1.2.1.integrable_sq (h1.1.integrable_sq.add h1.2.1.integrable_sq)
        (fun x ↦ le_add_of_nonneg_left (sq_nonneg _))).trans h1.2.2
    have hle2 : (∫ x : ℝ, deriv (fun y ↦ φt (t, y)) x ^ 2) ≤ K₃ := by
      simp only [hφtx_eq]; exact h3.2.2.2
    exact ⟨hφx_fun ▸ h1.2.1, hφxx_fun ▸ h2.2.1, h3.1, hφtx_fun ▸ h3.2.1,
      hle1.trans (le_max_left _ _), hle2.trans (le_max_right _ _)⟩
  have hf_bd : ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ f (t, x)) 2 volume ∧
      (∫ x : ℝ, f (t, x) ^ 2) ≤ C₁ * (∫ x : ℝ, deriv (fun y ↦ φ (t, y)) x ^ 2) + C₂ := by
    intro t ht
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hu_sl := contDiff_snd_slice_slab hu_cd ht
    have ha_sl := contDiff_snd_slice_slab ha_cd ht
    have hux_sl : ContDiff ℝ ∞ (deriv (fun y ↦ u (t, y))) := (contDiff_infty_iff_deriv.1 hu_sl).2
    have hp_sl : ContDiff ℝ ∞ (fun y ↦ v (t, y) ^ (-γ)) :=
      contDiffOn_univ.1 (contDiffOn_rpow_of_pos hv_sl.contDiffOn (fun y _ ↦ hv_pos t ht y) (-γ))
    obtain ⟨hv_l2_t, hv_linf⟩ := slab_slice_v_l2_and_linf hadm ht hcT hv_sl
      (fun x ↦ ⟨(hv_cc t ht x).1, (hv_cc t ht x).2.1⟩) (fun x ↦ (hv_cc t ht x).2.2) (hv_l2 t ht)
    have hal2_t := hKal2r_bd (fun y ↦ v (t, y)) hv_sl
      (fun x ↦ ⟨(hv_cc t ht x).1, (hv_cc t ht x).2.1⟩)
      (fun m hm x ↦ hv_linf.1 m (Nat.le_of_lt_succ hm) x) hv_l2_t
    have hpl2_t := hKpl2_bd (fun y ↦ v (t, y)) hv_sl
      (fun x ↦ ⟨(hv_cc t ht x).1, (hv_cc t ht x).2.1⟩)
      (fun m hm x ↦ hv_linf.1 m (Nat.le_of_lt_succ hm) x) hv_l2_t
    have ha_n1_l2 : MemLp (iteratedDeriv (n + 1) (fun y ↦ a (t, y))) 2 volume ∧
        (∫ x : ℝ, iteratedDeriv (n + 1) (fun y ↦ a (t, y)) x ^ 2) ≤ K_al2 := by
      have heq : iteratedDeriv (n + 1) (fun y ↦ a (t, y)) =
          fun x ↦ γ * iteratedDeriv (n + 1) (fun y ↦ v (t, y) ^ (-α - 1)) x := by
        ext x; exact iteratedDeriv_const_mul_field γ _
      rw [heq]
      refine ⟨hal2_t.1.const_mul γ, ?_⟩
      have hsq : (fun x ↦ (γ * iteratedDeriv (n + 1) (fun y ↦ v (t, y) ^ (-α - 1)) x) ^ 2) =
          fun x ↦ γ ^ 2 * iteratedDeriv (n + 1) (fun y ↦ v (t, y) ^ (-α - 1)) x ^ 2 := by
        ext x; ring
      rw [hsq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hal2_t.2 (sq_nonneg γ)
    set E_φ := ∫ x : ℝ, deriv (fun y ↦ φ (t, y)) x ^ 2
    have hEφ_nn : 0 ≤ E_φ := integral_nonneg fun _ ↦ sq_nonneg _
    have hEφ_eq : E_φ = ∫ x : ℝ, iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x ^ 2 := by
      dsimp only [E_φ]; congr 1; ext x; exact congrArg (· ^ 2) (hφx_eq t x)
    have hux_inf : 1 ≤ n → ∀ x : ℝ, |deriv (fun y ↦ u (t, y)) x| ≤ Real.sqrt (2 * M_n + E_φ) := by
      intro hn1 x
      have hu1_mem : MemLp (deriv (fun y ↦ u (t, y))) 2 volume := by
        have heq : deriv (fun y ↦ u (t, y)) = iteratedDeriv 1 (fun y ↦ u (t, y)) :=
          (iteratedDeriv_one (f := fun y ↦ u (t, y))).symm
        rw [heq]; exact (hadm.2 1 le_rfl).choose_spec.2 t ht |>.2.1
      have hu2_mem : MemLp (deriv (deriv (fun y ↦ u (t, y)))) 2 volume := by
        have heq : deriv (deriv (fun y ↦ u (t, y))) = iteratedDeriv 2 (fun y ↦ u (t, y)) := by
          rw [iteratedDeriv_succ', iteratedDeriv_one]
        rw [heq]; exact (hadm.2 2 (by omega)).choose_spec.2 t ht |>.2.1
      have hag := abs_sq_le_two_mul_sqrt_integral_sq (hux_sl.of_le (by simp)) hu1_mem hu2_mem x
      have h1_le : (∫ y : ℝ, deriv (fun z ↦ u (t, z)) y ^ 2) ≤ M_n := by
        have heq : deriv (fun z ↦ u (t, z)) = iteratedDeriv 1 (fun z ↦ u (t, z)) :=
          (iteratedDeriv_one (f := fun z ↦ u (t, z))).symm
        rw [heq]; exact hu_l2 t ht 1 (Finset.mem_Icc.2 ⟨le_rfl, hn1⟩)
      have h2_le : (∫ y : ℝ, deriv (deriv (fun z ↦ u (t, z))) y ^ 2) ≤ M_n + E_φ := by
        have heq : deriv (deriv (fun z ↦ u (t, z))) = iteratedDeriv 2 (fun z ↦ u (t, z)) := by
          rw [iteratedDeriv_succ', iteratedDeriv_one]
        rw [heq]
        by_cases hn2 : n = 1
        · subst hn2; rw [hEφ_eq]; linarith
        · have hle := hu_l2 t ht 2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
          linarith
      have hsq_le : deriv (fun y ↦ u (t, y)) x ^ 2 ≤ 2 * M_n + E_φ := by
        set r1 := Real.sqrt (∫ y : ℝ, deriv (fun z ↦ u (t, z)) y ^ 2)
        set r2 := Real.sqrt (∫ y : ℝ, deriv (deriv (fun z ↦ u (t, z))) y ^ 2)
        have hrr : 2 * r1 * r2 ≤ r1 ^ 2 + r2 ^ 2 := by linarith [sq_nonneg (r1 - r2)]
        rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hrr
        linarith
      have hle_s : |deriv (fun y ↦ u (t, y)) x| ^ 2 ≤ Real.sqrt (2 * M_n + E_φ) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by linarith)]
        exact hsq_le
      nlinarith [abs_nonneg (deriv (fun y ↦ u (t, y)) x), Real.sqrt_nonneg (2 * M_n + E_φ)]
    have hf_leib : ∀ x : ℝ, f (t, x) =
        (∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
          iteratedDeriv (i + 1) (fun y ↦ a (t, y)) x *
          iteratedDeriv (n - i + 1) (fun y ↦ u (t, y)) x) -
        iteratedDeriv (n + 1) (fun y ↦ v (t, y) ^ (-γ)) x := fun x ↦ by
      have hut_slice : (fun y ↦ ut_fn (t, y)) =
          deriv (fun y ↦ a (t, y) * deriv (fun z ↦ u (t, z)) y - v (t, y) ^ (-γ)) := rfl
      have hφt_x : φt (t, x) =
          iteratedDeriv (n + 1) (fun y ↦ a (t, y) * deriv (fun z ↦ u (t, z)) y) x -
            iteratedDeriv (n + 1) (fun y ↦ v (t, y) ^ (-γ)) x := by
        dsimp only [φt]
        rw [hut_slice, ← iteratedDeriv_succ',
          iteratedDeriv_fun_sub ((ha_sl.mul hux_sl).of_le (by simp)).contDiffAt
            (hp_sl.of_le (by simp)).contDiffAt]
      have hmul_x := iteratedDeriv_fun_mul (n := n + 1) (x := x)
        (ha_sl.of_le (by simp)).contDiffAt (hux_sl.of_le (by simp)).contDiffAt
      rw [Finset.sum_range_succ'] at hmul_x
      have h0_term : ((n + 1).choose 0 : ℝ) * iteratedDeriv 0 (fun y ↦ a (t, y)) x *
          iteratedDeriv (n + 1 - 0) (deriv (fun z ↦ u (t, z))) x =
          a (t, x) * deriv (deriv (fun y ↦ φ (t, y))) x := by
        rw [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
          ← iteratedDeriv_succ', hφxx_eq t x]
      have hsum_eq : (∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
            iteratedDeriv (i + 1) (fun y ↦ a (t, y)) x *
            iteratedDeriv (n + 1 - (i + 1)) (deriv (fun z ↦ u (t, z))) x) =
          ∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
            iteratedDeriv (i + 1) (fun y ↦ a (t, y)) x *
            iteratedDeriv (n - i + 1) (fun y ↦ u (t, y)) x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.succ_sub_succ_eq_sub, ← iteratedDeriv_succ']
      dsimp only [f]
      rw [hφt_x, hmul_x, h0_term, hsum_eq]
      ring
    let Ck : Fin (n + 2) → ℝ := fun k ↦
      if k.1 = 0 then (n + 1 : ℝ) * K_a1
      else if k.1 < n then ((n + 1).choose (k.1 + 1) : ℝ) * (γ * K_ar k)
      else if k.1 = n then Real.sqrt (2 * M_n + E_φ)
      else 1
    let Mk : Fin (n + 2) → ℝ := fun k ↦
      if k.1 = 0 then E_φ
      else if k.1 < n then M_n
      else if k.1 = n then K_al2
      else K_pl2
    let fk : Fin (n + 2) → ℝ → ℝ := fun k ↦
      if k.1 = 0 then iteratedDeriv (n + 1) (fun y ↦ u (t, y))
      else if k.1 < n then iteratedDeriv (n - k.1 + 1) (fun y ↦ u (t, y))
      else if k.1 = n then iteratedDeriv (n + 1) (fun y ↦ a (t, y))
      else iteratedDeriv (n + 1) (fun y ↦ v (t, y) ^ (-γ))
    have hf_cont : Continuous (fun x ↦ f (t, x)) :=
      (contDiff_snd_slice_slab hφt_cd ht).continuous.sub
        (ha_sl.continuous.mul ((contDiff_iteratedDeriv_infty hu_sl (n + 2)).continuous.congr
          fun x ↦ (hφxx_eq t x).symm))
    have htr := memLp_two_and_integral_sq_le_of_abs_le_sum
      (Finset.univ : Finset (Fin (n + 2))) hf_cont (C := Ck) (M := Mk) (f := fk)
      (fun k _ ↦ by
        dsimp only [Ck]
        split_ifs
        · positivity
        · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hγ_pos.le (hKar_nn k))
        · positivity
        · positivity)
      (fun k _ ↦ by
        dsimp only [fk, Mk]
        split_ifs with h0 hlt heq
        · exact ⟨(hadm.2 (n + 1) (by omega)).choose_spec.2 t ht |>.2.1, hEφ_eq.ge⟩
        · exact ⟨(hadm.2 (n - k.1 + 1) (by omega)).choose_spec.2 t ht |>.2.1,
            hu_l2 t ht (n - k.1 + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)⟩
        · exact ha_n1_l2
        · exact hpl2_t)
      (fun x ↦ by
        rw [hf_leib x]
        have htri := abs_sub
          (∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
            iteratedDeriv (i + 1) (fun y ↦ a (t, y)) x *
            iteratedDeriv (n - i + 1) (fun y ↦ u (t, y)) x)
          (iteratedDeriv (n + 1) (fun y ↦ v (t, y) ^ (-γ)) x)
        have hsum_split : (∑ k : Fin (n + 2), Ck k * |fk k x|) =
            (∑ i : Fin (n + 1), Ck (Fin.castSucc i) * |fk (Fin.castSucc i) x|) +
              Ck (Fin.last (n + 1)) * |fk (Fin.last (n + 1)) x| := Fin.sum_univ_castSucc _
        rw [hsum_split]
        have hlast : |iteratedDeriv (n + 1) (fun y ↦ v (t, y) ^ (-γ)) x| ≤
            Ck (Fin.last (n + 1)) * |fk (Fin.last (n + 1)) x| := by
          have h1 : (Fin.last (n + 1) : Fin (n + 2)).1 ≠ 0 := by simp
          have h2 : ¬ (Fin.last (n + 1) : Fin (n + 2)).1 < n := by simp
          have h3 : (Fin.last (n + 1) : Fin (n + 2)).1 ≠ n := by simp
          simp only [Ck, fk, h1, h2, h3, ↓reduceIte, one_mul, le_rfl]
        have hhead : |∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
              iteratedDeriv (i + 1) (fun y ↦ a (t, y)) x *
              iteratedDeriv (n - i + 1) (fun y ↦ u (t, y)) x| ≤
            ∑ i : Fin (n + 1), Ck (Fin.castSucc i) * |fk (Fin.castSucc i) x| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          dsimp only [Ck, fk]
          simp only [Fin.val_castSucc]
          split_ifs with h0 hlt heq
          · have hi0 : i.1 = 0 := h0
            rw [hi0, zero_add, Nat.choose_one_right, Nat.sub_zero, abs_mul, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ))]
            have ha1 : |iteratedDeriv 1 (fun y ↦ a (t, y)) x| ≤ K_a1 := by
              rw [show iteratedDeriv 1 (fun y ↦ a (t, y)) x =
                γ * iteratedDeriv 1 (fun y ↦ v (t, y) ^ (-α - 1)) x from
                iteratedDeriv_const_mul_field γ _]
              rw [abs_mul, abs_of_pos hγ_pos]
              exact mul_le_mul_of_nonneg_left
                (hKa1r_bd (fun y ↦ v (t, y)) hv_sl
                  (fun y ↦ ⟨(hv_cc t ht y).1, (hv_cc t ht y).2.1⟩) hv_linf.2 x)
                hγ_pos.le
            have hnat : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; ring
            rw [hnat]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ha1 (by positivity)) (abs_nonneg _)
          · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have haj : |iteratedDeriv (i.1 + 1) (fun y ↦ a (t, y)) x| ≤
                γ * K_ar (Fin.castSucc i) := by
              rw [show iteratedDeriv (i.1 + 1) (fun y ↦ a (t, y)) x =
                γ * iteratedDeriv (i.1 + 1) (fun y ↦ v (t, y) ^ (-α - 1)) x from
                iteratedDeriv_const_mul_field γ _]
              rw [abs_mul, abs_of_pos hγ_pos]
              exact mul_le_mul_of_nonneg_left
                (hKar_bd (Fin.castSucc i) (fun y ↦ v (t, y)) hv_sl
                  (fun y ↦ ⟨(hv_cc t ht y).1, (hv_cc t ht y).2.1⟩)
                  (fun m hm y ↦ hv_linf.1 m (by simp only [Fin.val_castSucc] at hm; omega) y) x)
                hγ_pos.le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left haj (Nat.cast_nonneg _)) (abs_nonneg _)
          · have hin : i.1 = n := heq
            have hn1 : 1 ≤ n := by omega
            rw [hin, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, zero_add,
              iteratedDeriv_one, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hux_inf hn1 x) (abs_nonneg _)
          · omega
        linarith)
    refine ⟨htr.1, htr.2.trans ?_⟩
    have hcard : ((Finset.univ : Finset (Fin (n + 2))).card : ℝ) = (n + 2 : ℝ) := by
      simp [Nat.cast_add]
    rw [hcard]
    have hterm_le : ∀ k : Fin (n + 2), Ck k ^ 2 * Mk k ≤ A_term k * E_φ + B_term k := fun k ↦ by
      by_cases h0 : k.1 = 0
      · simp only [Ck, Mk, A_term, B_term, h0, ↓reduceIte, add_zero, le_rfl]
      · by_cases hlt : k.1 < n
        · have hne : k.1 ≠ n := by omega
          simp only [Ck, Mk, A_term, B_term, h0, hlt, hne, ↓reduceIte, zero_mul, zero_add, le_rfl]
        · by_cases heq : k.1 = n
          · have hn0 : n ≠ 0 := by omega
            simp only [Ck, Mk, A_term, B_term, heq, hn0, lt_irrefl, ↓reduceIte]
            rw [Real.sq_sqrt (by linarith)]; linarith
          · simp only [Ck, Mk, A_term, B_term, h0, hlt, heq, ↓reduceIte, one_pow, one_mul,
              zero_mul, zero_add, le_rfl]
    calc (n + 2 : ℝ) * ∑ k : Fin (n + 2), Ck k ^ 2 * Mk k
      _ ≤ (n + 2 : ℝ) * ∑ k : Fin (n + 2), (A_term k * E_φ + B_term k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm_le k) (by positivity)
      _ = C₁ * E_φ + C₂ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_add]
          dsimp only [C₁, C₂]; ring
  have hpar := slab_l2_parabolic_deriv_bound hT₁ hT₁_le hamin_pos hC₁_nn hC₂_nn
    hφ_cd hφt_cd hdt_φx (fun t _ x ↦ by dsimp only [f]; ring) ha_lo hqual hf_bd
  intro t ht
  have h1 := hpar t ht
  have h0_eq : (∫ x : ℝ, deriv (fun y ↦ φ (0, y)) x ^ 2) = E₀ := by
    dsimp only [E₀]; congr 1; ext x
    rw [hφx_eq 0 x, show (fun y ↦ u (0, y)) = u₀ from funext hu0]
  have ht_eq : (∫ x : ℝ, deriv (fun y ↦ φ (t, y)) x ^ 2) =
      ∫ x : ℝ, iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x ^ 2 := by
    congr 1; ext x; rw [hφx_eq t x]
  rwa [h0_eq, ht_eq] at h1

/-- Inductive ODE step for the Bresch–Desjardins effective velocity `h`: advances the uniform
$L^2(\mathbb{R})$ bound to `∂_x^{n+1} h` using the `L²` bound on `∂_x^{n+1} u` just obtained. -/
theorem uniform_sobolev_step_h
    {γ α v_minus u_minus v_plus u_plus T c_T C_T B_T M_v1_inf M_n M_u_next : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hT : 0 < T)
    (hcT : 0 < c_T) (hBT : 0 ≤ B_T)
    (hMn : 0 ≤ M_n) (hMun : 0 ≤ M_u_next)
    {v₀ u₀ : ℝ → ℝ}
    (n : ℕ) :
    ∃ M_h_next ≥ 0, ∀ {T₁ : ℝ} {v u : ℝ × ℝ → ℝ},
      0 < T₁ → T₁ ≤ T →
      IsSmoothSlabSolution γ α 0 T₁ v u →
      SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u →
      (∀ x, v (0, x) = v₀ x) →
      (∀ x, u (0, x) = u₀ x) →
      (∀ t ∈ Icc 0 T₁, ∀ x, c_T ≤ v (t, x) ∧ v (t, x) ≤ C_T ∧
        |u (t, x)| ≤ B_T ∧ |bdEffectiveVelocity γ α 1 v u (t, x)| ≤ B_T ∧
        |deriv (fun y ↦ v (t, y)) x| ≤ M_v1_inf) →
      (∀ t ∈ Icc 0 T₁, ∀ m ∈ Finset.Icc 1 (n + 1),
        (∫ x : ℝ, iteratedDeriv m (fun y ↦ v (t, y)) x ^ 2) ≤ M_n) →
      (∀ t ∈ Icc 0 T₁, ∀ m ∈ Finset.Icc 1 n,
        (∫ x : ℝ, iteratedDeriv m (fun y ↦ u (t, y)) x ^ 2) ≤ M_n ∧
        (∫ x : ℝ, iteratedDeriv m (fun y ↦ bdEffectiveVelocity γ α 1 v u (t, y)) x ^ 2) ≤ M_n) →
      (∀ t ∈ Icc 0 T₁, (∫ x : ℝ, iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x ^ 2) ≤ M_u_next) →
      ∀ t ∈ Icc 0 T₁,
        (∫ x : ℝ, iteratedDeriv (n + 1) (fun y ↦ bdEffectiveVelocity γ α 1 v u (t, y)) x ^ 2) ≤
          M_h_next := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  let M_inf : ℝ := max (max C_T M_v1_inf) (2 * Real.sqrt M_n)
  have hMinf_nn : 0 ≤ M_inf := le_trans (by positivity) (le_max_right _ _)
  let K_q0 : ℝ := c_T ^ (α - γ)
  have hKq0_nn : 0 ≤ K_q0 := (Real.rpow_pos_of_pos hcT _).le
  have hKq_ex : ∀ k : Fin (n + 2), ∃ K ≥ 0, ∀ (v_s : ℝ → ℝ), ContDiff ℝ ∞ v_s →
      (∀ x, c_T ≤ v_s x ∧ v_s x ≤ C_T) →
      (∀ m ≤ k.1, ∀ x, |iteratedDeriv m v_s x| ≤ M_inf) →
      ∀ x, |iteratedDeriv k.1 (fun y ↦ v_s y ^ (α - γ)) x| ≤ K := fun k ↦
    (exists_iteratedDeriv_rpow_bounds k.1 (α - γ) c_T C_T M_inf hcT hMinf_nn).1
  choose K_q hKq_nn hKq_bd using hKq_ex
  obtain ⟨K_ql2, hKql2_nn, hKql2_bd⟩ :=
    rpow_iteratedDeriv_l2_bound (n + 1) (by omega) (α - γ) c_T C_T M_inf M_n hcT hMinf_nn hMn
  let C_r : Fin (n + 2) → ℝ := fun k ↦
    if k.1 = 0 then K_q0
    else if k.1 ≤ n then ((n + 1).choose k.1 : ℝ) * K_q k
    else 2 * B_T
  let M_r : Fin (n + 2) → ℝ := fun k ↦
    if k.1 = 0 then M_u_next
    else if k.1 ≤ n then 4 * M_n
    else K_ql2
  have hCr_nn : ∀ k : Fin (n + 2), 0 ≤ C_r k := fun k ↦ by
    dsimp only [C_r]; split_ifs
    · exact hKq0_nn
    · exact mul_nonneg (Nat.cast_nonneg _) (hKq_nn k)
    · positivity
  have hMr_nn : ∀ k : Fin (n + 2), 0 ≤ M_r k := fun k ↦ by
    dsimp only [M_r]; split_ifs <;> positivity
  let B_r : ℝ := (n + 2 : ℝ) * ∑ k : Fin (n + 2), C_r k ^ 2 * M_r k
  have hBr_nn : 0 ≤ B_r := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (hMr_nn k))
  let h₀_fn : ℝ → ℝ := fun x ↦ u₀ x - γ * v₀ x ^ (-α - 1) * deriv v₀ x
  let E₀ : ℝ := ∫ x : ℝ, iteratedDeriv (n + 1) h₀_fn x ^ 2
  let M_h_next : ℝ := (E₀ + B_r * T) * Real.exp (1 * T)
  refine ⟨M_h_next, mul_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg hBr_nn hT.le)) (Real.exp_pos _).le, ?_⟩
  intro T₁ v u hT₁ hT₁_le hsol hadm hv0 hu0 hv_cc hv_l2 huh_l2 hu_next
  have hqual_all := slab_qualitative_deriv_l2 hγ hα hT₁ hsol hadm n
  have hh_mem_all : ∀ m ∈ Finset.Icc 1 n, ∀ t ∈ Icc 0 T₁,
      MemLp (iteratedDeriv m (fun y ↦ bdEffectiveVelocity γ α 1 v u (t, y))) 2 volume := by
    intro m hm t ht
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    obtain ⟨_, _, hbd⟩ := (slab_qualitative_deriv_l2 hγ hα hT₁ hsol hadm (m - 1)).1
    simpa only [Nat.sub_add_cancel hm1] using (hbd t ht).1
  rcases hsol with ⟨hv_cd, hu_cd, ⟨c_s, hc_s, C_s, _, hv_bd⟩, _, hmass, hmom⟩
  have hv_pos : ∀ t ∈ Icc 0 T₁, ∀ x, 0 < v (t, x) := fun t ht x ↦
    hc_s.trans_le (hv_bd t ht x).1
  let h_eff : ℝ × ℝ → ℝ := bdEffectiveVelocity γ α 1 v u
  have hh_eq : ∀ q ∈ Icc 0 T₁ ×ˢ (univ : Set ℝ),
      h_eff q = u q - γ * v q ^ (-α - 1) * deriv (fun y ↦ v (q.1, y)) q.2 := by
    intro q hq
    have hbd := bdEffectiveVelocity_eq_sub_rpow_deriv (ν := 1) (v := v) (p := q)
      hγ_pos.ne' hα.ne' u (Eventually.of_forall fun y ↦ hv_pos q.1 hq.1 y)
      ((contDiff_snd_slice_slab hv_cd hq.1).differentiable (by simp) q.2)
    dsimp only [h_eff]; rw [hbd]; ring
  have hh_cd : ContDiffOn ℝ ∞ h_eff (Icc 0 T₁ ×ˢ univ) := by
    have hrhs : ContDiffOn ℝ ∞ (fun q ↦ u q - γ * v q ^ (-α - 1) * deriv (fun y ↦ v (q.1, y)) q.2)
        (Icc 0 T₁ ×ˢ univ) :=
      hu_cd.sub ((contDiffOn_const.mul
        (contDiffOn_rpow_of_pos hv_cd (fun q hq ↦ hv_pos q.1 hq.1 q.2) (-α - 1))).mul
        (by simpa only [iteratedDeriv_one] using
          contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 1))
    exact hrhs.congr hh_eq
  let ht_fn : ℝ × ℝ → ℝ := fun p ↦ -deriv (fun y ↦ v (p.1, y) ^ (-γ)) p.2
  have hht_cd : ContDiffOn ℝ ∞ ht_fn (Icc 0 T₁ ×ˢ univ) := by
    have hp_cd := contDiffOn_rpow_of_pos hv_cd (fun p hp ↦ hv_pos p.1 hp.1 p.2) (-γ)
    simpa only [ht_fn, iteratedDeriv_one] using
      (contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hp_cd 1).neg
  have hht_eq_q : ∀ t ∈ Icc 0 T₁, ∀ x,
      ht_fn (t, x) = v (t, x) ^ (α - γ) * (u (t, x) - h_eff (t, x)) := by
    intro t ht x
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hdv : HasDerivAt (fun y ↦ v (t, y)) (deriv (fun y ↦ v (t, y)) x) x :=
      (hv_sl.differentiable (by simp) x).hasDerivAt
    have hr := (Real.hasDerivAt_rpow_const (Or.inl (hv_pos t ht x).ne') (p := -γ)).comp x hdv
    have hdr : deriv (fun y ↦ v (t, y) ^ (-γ)) x =
        (-γ) * v (t, x) ^ (-γ - 1) * deriv (fun y ↦ v (t, y)) x := by
      simpa only [Function.comp_def] using hr.deriv
    have hp : v (t, x) ^ (α - γ) * v (t, x) ^ (-α - 1) = v (t, x) ^ (-γ - 1) := by
      rw [← Real.rpow_add (hv_pos t ht x)]; congr 1; ring
    dsimp only [ht_fn]
    rw [hdr, hh_eq (t, x) ⟨ht, mem_univ x⟩]
    calc -(-γ * v (t, x) ^ (-γ - 1) * deriv (fun y ↦ v (t, y)) x)
      _ = γ * (v (t, x) ^ (α - γ) * v (t, x) ^ (-α - 1)) * deriv (fun y ↦ v (t, y)) x := by
          rw [hp]; ring
      _ = v (t, x) ^ (α - γ) *
            (u (t, x) - (u (t, x) - γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x)) := by
          ring
  let w : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv (n + 1) (fun y ↦ h_eff (p.1, y)) p.2
  let wt : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv (n + 1) (fun y ↦ ht_fn (p.1, y)) p.2
  let r : ℝ × ℝ → ℝ := fun p ↦ wt p + v p ^ (α - γ) * w p
  have hw_cd : ContDiffOn ℝ ∞ w (Icc 0 T₁ ×ˢ univ) :=
    contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hh_cd (n + 1)
  have hwt_cd : ContDiffOn ℝ ∞ wt (Icc 0 T₁ ×ˢ univ) :=
    contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hht_cd (n + 1)
  have hdt_w : ∀ t ∈ Icc 0 T₁, ∀ x,
      HasDerivWithinAt (fun s ↦ w (s, x)) (wt (t, x)) (Icc 0 T₁) t := by
    intro t ht x
    have hd := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hh_cd (n + 1) t ht x
    have hfun : (fun y ↦ derivWithin (fun s ↦ h_eff (s, y)) (Icc 0 T₁) t) =
        fun y ↦ ht_fn (t, y) := by
      ext y
      exact (hasDerivWithinAt_bdEffectiveVelocity_slab hγ_pos hα hT₁ hv_cd hu_cd hv_pos
        hmass hmom ht y).derivWithin (uniqueDiffOn_Icc hT₁ t ht)
    rwa [hfun] at hd
  have hr_l2 : ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ r (t, x)) 2 volume ∧ (∫ x : ℝ, r (t, x) ^ 2) ≤ B_r := by
    intro t ht
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hu_sl := contDiff_snd_slice_slab hu_cd ht
    have hh_sl := contDiff_snd_slice_slab hh_cd ht
    have hq_sl : ContDiff ℝ ∞ (fun y ↦ v (t, y) ^ (α - γ)) :=
      contDiffOn_univ.1 (contDiffOn_rpow_of_pos hv_sl.contDiffOn (fun y _ ↦ hv_pos t ht y) (α - γ))
    obtain ⟨hv_l2_t, hv_linf⟩ := slab_slice_v_l2_and_linf hadm ht hcT hv_sl
      (fun x ↦ ⟨(hv_cc t ht x).1, (hv_cc t ht x).2.1⟩) (fun x ↦ (hv_cc t ht x).2.2.2.2) (hv_l2 t ht)
    have hql2_t := hKql2_bd (fun y ↦ v (t, y)) hv_sl
      (fun x ↦ ⟨(hv_cc t ht x).1, (hv_cc t ht x).2.1⟩)
      (fun m hm x ↦ hv_linf.1 m (Nat.le_of_lt_succ hm) x) hv_l2_t
    have hr_leib : ∀ x : ℝ, r (t, x) =
        v (t, x) ^ (α - γ) * iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x +
        ∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
          iteratedDeriv (i + 1) (fun y ↦ v (t, y) ^ (α - γ)) x *
          iteratedDeriv (n - i) (fun y ↦ u (t, y) - h_eff (t, y)) x := fun x ↦ by
      have hslice : (fun y ↦ ht_fn (t, y)) =
          fun y ↦ v (t, y) ^ (α - γ) * (u (t, y) - h_eff (t, y)) := funext (hht_eq_q t ht)
      have hmul := iteratedDeriv_fun_mul (n := n + 1) (x := x)
        (hq_sl.of_le (by simp)).contDiffAt ((hu_sl.sub hh_sl).of_le (by simp)).contDiffAt
      rw [Finset.sum_range_succ'] at hmul
      have h0 : ((n + 1).choose 0 : ℝ) * iteratedDeriv 0 (fun y ↦ v (t, y) ^ (α - γ)) x *
          iteratedDeriv (n + 1 - 0) (fun y ↦ u (t, y) - h_eff (t, y)) x =
          v (t, x) ^ (α - γ) * (iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x - w (t, x)) := by
        rw [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
          iteratedDeriv_fun_sub (hu_sl.of_le (by simp)).contDiffAt
            (hh_sl.of_le (by simp)).contDiffAt]
      have hsub_idx : ∀ i ∈ Finset.range (n + 1), n + 1 - (i + 1) = n - i :=
        fun i _ ↦ Nat.succ_sub_succ_eq_sub n i
      have hwt_x : wt (t, x) =
          v (t, x) ^ (α - γ) * (iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x - w (t, x)) +
          ∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
            iteratedDeriv (i + 1) (fun y ↦ v (t, y) ^ (α - γ)) x *
            iteratedDeriv (n - i) (fun y ↦ u (t, y) - h_eff (t, y)) x := by
        dsimp only [wt]
        rw [hslice, hmul, h0, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hsub_idx i hi]
      dsimp only [r]; rw [hwt_x]; ring
    have hh_mem_m : ∀ m ∈ Finset.Icc 1 n,
        MemLp (iteratedDeriv m (fun y ↦ h_eff (t, y))) 2 volume := fun m hm ↦
      hh_mem_all m hm t ht
    let fr : Fin (n + 2) → ℝ → ℝ := fun k ↦
      if k.1 = 0 then iteratedDeriv (n + 1) (fun y ↦ u (t, y))
      else if k.1 ≤ n then iteratedDeriv (n + 1 - k.1) (fun y ↦ u (t, y) - h_eff (t, y))
      else iteratedDeriv (n + 1) (fun y ↦ v (t, y) ^ (α - γ))
    have hr_cont : Continuous (fun x ↦ r (t, x)) :=
      (contDiff_snd_slice_slab hwt_cd ht).continuous.add
        (hq_sl.continuous.mul (contDiff_snd_slice_slab hw_cd ht).continuous)
    have htr := memLp_two_and_integral_sq_le_of_abs_le_sum
      (Finset.univ : Finset (Fin (n + 2))) hr_cont (C := C_r) (M := M_r) (f := fr)
      (fun k _ ↦ hCr_nn k)
      (fun k _ ↦ by
        dsimp only [fr, M_r]
        split_ifs with h0 hle
        · exact ⟨(hadm.2 (n + 1) (by omega)).choose_spec.2 t ht |>.2.1, hu_next t ht⟩
        · have hm_mem : n + 1 - k.1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, by omega⟩
          have hu_m := (hadm.2 (n + 1 - k.1) (by omega)).choose_spec.2 t ht |>.2.1
          have hh_m := hh_mem_m (n + 1 - k.1) hm_mem
          have heq : iteratedDeriv (n + 1 - k.1) (fun y ↦ u (t, y) - h_eff (t, y)) =
              fun x ↦ iteratedDeriv (n + 1 - k.1) (fun y ↦ u (t, y)) x -
                iteratedDeriv (n + 1 - k.1) (fun y ↦ h_eff (t, y)) x := by
            ext x; exact iteratedDeriv_fun_sub (hu_sl.of_le (by simp)).contDiffAt
              (hh_sl.of_le (by simp)).contDiffAt
          rw [heq]
          refine ⟨hu_m.sub hh_m, ?_⟩
          have hpt : ∀ x, (iteratedDeriv (n + 1 - k.1) (fun y ↦ u (t, y)) x -
              iteratedDeriv (n + 1 - k.1) (fun y ↦ h_eff (t, y)) x) ^ 2 ≤
              2 * iteratedDeriv (n + 1 - k.1) (fun y ↦ u (t, y)) x ^ 2 +
              2 * iteratedDeriv (n + 1 - k.1) (fun y ↦ h_eff (t, y)) x ^ 2 := fun x ↦ by
            linarith [sq_nonneg (iteratedDeriv (n + 1 - k.1) (fun y ↦ u (t, y)) x +
              iteratedDeriv (n + 1 - k.1) (fun y ↦ h_eff (t, y)) x)]
          calc (∫ x : ℝ, (iteratedDeriv (n + 1 - k.1) (fun y ↦ u (t, y)) x -
                iteratedDeriv (n + 1 - k.1) (fun y ↦ h_eff (t, y)) x) ^ 2)
            _ ≤ ∫ x : ℝ, (2 * iteratedDeriv (n + 1 - k.1) (fun y ↦ u (t, y)) x ^ 2 +
                2 * iteratedDeriv (n + 1 - k.1) (fun y ↦ h_eff (t, y)) x ^ 2) :=
                integral_mono (hu_m.sub hh_m).integrable_sq
                  ((hu_m.integrable_sq.const_mul 2).add (hh_m.integrable_sq.const_mul 2)) hpt
            _ = 2 * (∫ x : ℝ, iteratedDeriv (n + 1 - k.1) (fun y ↦ u (t, y)) x ^ 2) +
                2 * (∫ x : ℝ, iteratedDeriv (n + 1 - k.1) (fun y ↦ h_eff (t, y)) x ^ 2) := by
                rw [integral_add (hu_m.integrable_sq.const_mul 2) (hh_m.integrable_sq.const_mul 2),
                  integral_const_mul, integral_const_mul]
            _ ≤ 4 * M_n := by linarith [(huh_l2 t ht (n + 1 - k.1) hm_mem).1,
                (huh_l2 t ht (n + 1 - k.1) hm_mem).2]
        · exact hql2_t)
      (fun x ↦ by
        rw [hr_leib x]
        have hsum_split : (∑ k : Fin (n + 2), C_r k * |fr k x|) =
            C_r 0 * |fr 0 x| + ∑ i : Fin (n + 1), C_r i.succ * |fr i.succ x| :=
          Fin.sum_univ_succ _
        rw [hsum_split]
        have h0 : |v (t, x) ^ (α - γ) * iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x| ≤
            C_r 0 * |fr 0 x| := by
          simp only [C_r, fr, Fin.val_zero, ↓reduceIte, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos (hv_pos t ht x) _)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hcT (hv_cc t ht x).1 (by linarith)) (abs_nonneg _)
        have htail : |∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
              iteratedDeriv (i + 1) (fun y ↦ v (t, y) ^ (α - γ)) x *
              iteratedDeriv (n - i) (fun y ↦ u (t, y) - h_eff (t, y)) x| ≤
            ∑ i : Fin (n + 1), C_r i.succ * |fr i.succ x| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hne0 : i.1 + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [C_r, fr, Fin.val_succ, hne0, ↓reduceIte]
          split_ifs with hle
          · rw [Nat.succ_sub_succ_eq_sub, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hq_b := hKq_bd i.succ (fun y ↦ v (t, y)) hv_sl
              (fun y ↦ ⟨(hv_cc t ht y).1, (hv_cc t ht y).2.1⟩)
              (fun m hm y ↦ hv_linf.1 m (by dsimp only [Fin.val_succ] at hm; omega) y) x
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hq_b (Nat.cast_nonneg _)) (abs_nonneg _)
          · have hin : i.1 = n := by omega
            rw [hin, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
              abs_mul, mul_comm]
            have huh : |u (t, x) - h_eff (t, x)| ≤ 2 * B_T := by
              have htri := abs_sub (u (t, x)) (h_eff (t, x))
              linarith [(hv_cc t ht x).2.2.1, (hv_cc t ht x).2.2.2.1]
            exact mul_le_mul_of_nonneg_right huh (abs_nonneg _)
        exact (abs_add_le _ _).trans (add_le_add h0 htail))
    refine ⟨htr.1, htr.2.trans ?_⟩
    have hcard : ((Finset.univ : Finset (Fin (n + 2))).card : ℝ) = (n + 2 : ℝ) := by
      simp [Nat.cast_add]
    rw [hcard]
  have hpt : ∀ t ∈ Icc 0 T₁, ∀ x, 2 * w (t, x) * wt (t, x) ≤ 1 * w (t, x) ^ 2 + r (t, x) ^ 2 := by
    intro t ht x
    have hq_nn : 0 ≤ v (t, x) ^ (α - γ) := (Real.rpow_pos_of_pos (hv_pos t ht x) _).le
    have hwt_r : wt (t, x) = r (t, x) - v (t, x) ^ (α - γ) * w (t, x) := by
      dsimp only [r]; ring
    rw [hwt_r]
    have h1 : 0 ≤ 2 * v (t, x) ^ (α - γ) * w (t, x) ^ 2 := by positivity
    linarith [sq_nonneg (w (t, x) - r (t, x))]
  have hode := slab_l2_ode_bound hT₁ hT₁_le zero_le_one hBr_nn hw_cd hwt_cd hdt_w
    hqual_all.1 hr_l2 hpt
  intro t ht
  have h1 := hode t ht
  have h0_eq : (∫ x : ℝ, w (0, x) ^ 2) = E₀ := by
    dsimp only [w, E₀]; congr 1; ext x
    have hslice0 : (fun y ↦ h_eff (0, y)) = h₀_fn := by
      ext y
      rw [hh_eq (0, y) ⟨left_mem_Icc.2 hT₁.le, mem_univ y⟩,
        show (fun z ↦ v (0, z)) = v₀ from funext hv0, hv0 y, hu0 y]
    rw [hslice0]
  rwa [h0_eq] at h1

/-- Algebraic elliptic recovery step: bounds `‖∂_x^{n+2} v‖_{L²}` from `a * v_x = u - h`
differentiated `n + 1` times. -/
theorem uniform_sobolev_step_v
    {γ α v_minus u_minus v_plus u_plus T c_T C_T M_v1_inf M_n M_u_next M_h_next : ℝ}
    (hγ : 1 < γ) (hα : 0 < α)
    (hcT : 0 < c_T) (hCT : 0 < C_T) (hMv1 : 0 ≤ M_v1_inf)
    (hMn : 0 ≤ M_n) (hMun : 0 ≤ M_u_next) (hMhn : 0 ≤ M_h_next)
    (n : ℕ) :
    ∃ M_v_next ≥ 0, ∀ {T₁ : ℝ} {v u : ℝ × ℝ → ℝ},
      0 < T₁ → T₁ ≤ T →
      IsSmoothSlabSolution γ α 0 T₁ v u →
      SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u →
      (∀ t ∈ Icc 0 T₁, ∀ x, c_T ≤ v (t, x) ∧ v (t, x) ≤ C_T ∧
        |deriv (fun y ↦ v (t, y)) x| ≤ M_v1_inf) →
      (∀ t ∈ Icc 0 T₁, ∀ m ∈ Finset.Icc 1 (n + 1),
        (∫ x : ℝ, iteratedDeriv m (fun y ↦ v (t, y)) x ^ 2) ≤ M_n) →
      (∀ t ∈ Icc 0 T₁, (∫ x : ℝ, iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x ^ 2) ≤ M_u_next) →
      (∀ t ∈ Icc 0 T₁,
        (∫ x : ℝ, iteratedDeriv (n + 1) (fun y ↦ bdEffectiveVelocity γ α 1 v u (t, y)) x ^ 2) ≤
          M_h_next) →
      ∀ t ∈ Icc 0 T₁,
        (∫ x : ℝ, iteratedDeriv (n + 2) (fun y ↦ v (t, y)) x ^ 2) ≤ M_v_next := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  let M_inf : ℝ := max (max C_T M_v1_inf) (2 * Real.sqrt M_n)
  have hMinf_nn : 0 ≤ M_inf := le_trans (by positivity) (le_max_right _ _)
  let a_min : ℝ := γ * C_T ^ (-α - 1)
  have hamin_pos : 0 < a_min := mul_pos hγ_pos (Real.rpow_pos_of_pos hCT _)
  have hKa_ex : ∀ k : Fin (n + 3), ∃ K ≥ 0, ∀ (v_s : ℝ → ℝ), ContDiff ℝ ∞ v_s →
      (∀ x, c_T ≤ v_s x ∧ v_s x ≤ C_T) →
      (∀ m ≤ k.1 - 1, ∀ x, |iteratedDeriv m v_s x| ≤ M_inf) →
      ∀ x, |iteratedDeriv (k.1 - 1) (fun y ↦ v_s y ^ (-α - 1)) x| ≤ K := fun k ↦
    (exists_iteratedDeriv_rpow_bounds (k.1 - 1) (-α - 1) c_T C_T M_inf hcT hMinf_nn).1
  choose K_ar hKar_nn hKar_bd using hKa_ex
  obtain ⟨K_al2_raw, hKal2r_nn, hKal2r_bd⟩ :=
    rpow_iteratedDeriv_l2_bound (n + 1) (by omega) (-α - 1) c_T C_T M_inf M_n hcT hMinf_nn hMn
  let K_al2 : ℝ := γ ^ 2 * K_al2_raw
  let C_v : Fin (n + 3) → ℝ := fun k ↦
    if k.1 = 0 then a_min⁻¹
    else if k.1 = 1 then a_min⁻¹
    else if k.1 ≤ n + 1 then a_min⁻¹ * (((n + 1).choose (k.1 - 1) : ℝ) * (γ * K_ar k))
    else a_min⁻¹ * M_v1_inf
  let M_v : Fin (n + 3) → ℝ := fun k ↦
    if k.1 = 0 then M_u_next
    else if k.1 = 1 then M_h_next
    else if k.1 ≤ n + 1 then M_n
    else K_al2
  have hCv_nn : ∀ k : Fin (n + 3), 0 ≤ C_v k := fun k ↦ by
    dsimp only [C_v]; split_ifs
    · positivity
    · positivity
    · exact mul_nonneg (inv_nonneg.2 hamin_pos.le)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hγ_pos.le (hKar_nn k)))
    · positivity
  have hMv_nn : ∀ k : Fin (n + 3), 0 ≤ M_v k := fun k ↦ by
    dsimp only [M_v]; split_ifs <;> positivity
  let M_v_next : ℝ := (n + 3 : ℝ) * ∑ k : Fin (n + 3), C_v k ^ 2 * M_v k
  refine ⟨M_v_next, mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (hMv_nn k)), ?_⟩
  intro T₁ v u hT₁ _ hsol hadm hv_cc hv_l2 hu_next hh_next t ht
  have hqual_all := slab_qualitative_deriv_l2 hγ hα hT₁ hsol hadm n
  rcases hsol with ⟨hv_cd, hu_cd, ⟨c_s, hc_s, _, _, hv_bd⟩, _, _, _⟩
  have hv_pos : ∀ x, 0 < v (t, x) := fun x ↦ hc_s.trans_le (hv_bd t ht x).1
  have hv_sl := contDiff_snd_slice_slab hv_cd ht
  have hu_sl := contDiff_snd_slice_slab hu_cd ht
  let a_s : ℝ → ℝ := fun y ↦ γ * v (t, y) ^ (-α - 1)
  have ha_sl : ContDiff ℝ ∞ a_s := contDiff_const.mul
    (contDiffOn_univ.1 (contDiffOn_rpow_of_pos hv_sl.contDiffOn (fun y _ ↦ hv_pos y) (-α - 1)))
  have hvx_sl : ContDiff ℝ ∞ (deriv (fun y ↦ v (t, y))) := (contDiff_infty_iff_deriv.1 hv_sl).2
  let h_eff : ℝ × ℝ → ℝ := bdEffectiveVelocity γ α 1 v u
  have hh_slice : (fun y ↦ a_s y * deriv (fun z ↦ v (t, z)) y) =
      fun y ↦ u (t, y) - h_eff (t, y) := by
    ext y
    have hbd := bdEffectiveVelocity_eq_sub_rpow_deriv (ν := 1) (v := v) (p := (t, y))
      hγ_pos.ne' hα.ne' u (Eventually.of_forall fun z ↦ hv_pos z)
      (hv_sl.differentiable (by simp) y)
    dsimp only [a_s, h_eff]; rw [hbd]; ring
  have hh_sl : ContDiff ℝ ∞ (fun y ↦ h_eff (t, y)) := by
    have heq : (fun y ↦ h_eff (t, y)) = fun y ↦ u (t, y) - a_s y * deriv (fun z ↦ v (t, z)) y := by
      ext y; linarith [congrFun hh_slice y]
    rw [heq]; exact hu_sl.sub (ha_sl.mul hvx_sl)
  obtain ⟨hv_l2_t, hv_linf⟩ := slab_slice_v_l2_and_linf hadm ht hcT hv_sl
    (fun x ↦ ⟨(hv_cc t ht x).1, (hv_cc t ht x).2.1⟩) (fun x ↦ (hv_cc t ht x).2.2) (hv_l2 t ht)
  have hal2_t := hKal2r_bd (fun y ↦ v (t, y)) hv_sl
    (fun x ↦ ⟨(hv_cc t ht x).1, (hv_cc t ht x).2.1⟩)
    (fun m hm x ↦ hv_linf.1 m (Nat.le_of_lt_succ hm) x) hv_l2_t
  have ha_n1_l2 : MemLp (iteratedDeriv (n + 1) a_s) 2 volume ∧
      (∫ x : ℝ, iteratedDeriv (n + 1) a_s x ^ 2) ≤ K_al2 := by
    have heq : iteratedDeriv (n + 1) a_s =
        fun x ↦ γ * iteratedDeriv (n + 1) (fun y ↦ v (t, y) ^ (-α - 1)) x := by
      ext x; exact iteratedDeriv_const_mul_field γ _
    rw [heq]
    refine ⟨hal2_t.1.const_mul γ, ?_⟩
    have hsq : (fun x ↦ (γ * iteratedDeriv (n + 1) (fun y ↦ v (t, y) ^ (-α - 1)) x) ^ 2) =
        fun x ↦ γ ^ 2 * iteratedDeriv (n + 1) (fun y ↦ v (t, y) ^ (-α - 1)) x ^ 2 := by
      ext x; ring
    rw [hsq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hal2_t.2 (sq_nonneg γ)
  have hleib : ∀ x : ℝ, a_s x * iteratedDeriv (n + 2) (fun y ↦ v (t, y)) x =
      iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x -
      iteratedDeriv (n + 1) (fun y ↦ h_eff (t, y)) x -
      ∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
        iteratedDeriv (i + 1) a_s x *
        iteratedDeriv (n - i + 1) (fun y ↦ v (t, y)) x := fun x ↦ by
    have h1 := congrArg (fun g ↦ iteratedDeriv (n + 1) g x) hh_slice
    rw [iteratedDeriv_fun_mul (ha_sl.of_le (by simp)).contDiffAt
      (hvx_sl.of_le (by simp)).contDiffAt,
      iteratedDeriv_fun_sub (hu_sl.of_le (by simp)).contDiffAt
      (hh_sl.of_le (by simp)).contDiffAt,
      Finset.sum_range_succ'] at h1
    have h0 : ((n + 1).choose 0 : ℝ) * iteratedDeriv 0 a_s x *
        iteratedDeriv (n + 1 - 0) (deriv (fun z ↦ v (t, z))) x =
        a_s x * iteratedDeriv (n + 2) (fun y ↦ v (t, y)) x := by
      rw [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
        ← iteratedDeriv_succ']
    have hsum : (∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
          iteratedDeriv (i + 1) a_s x *
          iteratedDeriv (n + 1 - (i + 1)) (deriv (fun z ↦ v (t, z))) x) =
        ∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
          iteratedDeriv (i + 1) a_s x *
          iteratedDeriv (n - i + 1) (fun y ↦ v (t, y)) x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, ← iteratedDeriv_succ']
    rw [h0, hsum] at h1
    linarith
  let fv : Fin (n + 3) → ℝ → ℝ := fun k ↦
    if k.1 = 0 then iteratedDeriv (n + 1) (fun y ↦ u (t, y))
    else if k.1 = 1 then iteratedDeriv (n + 1) (fun y ↦ h_eff (t, y))
    else if k.1 ≤ n + 1 then iteratedDeriv (n + 2 - (k.1 - 1)) (fun y ↦ v (t, y))
    else iteratedDeriv (n + 1) a_s
  have htr := memLp_two_and_integral_sq_le_of_abs_le_sum
    (Finset.univ : Finset (Fin (n + 3))) (contDiff_iteratedDeriv_infty hv_sl (n + 2)).continuous
    (C := C_v) (M := M_v) (f := fv) (fun k _ ↦ hCv_nn k)
    (fun k _ ↦ by
      dsimp only [fv, M_v]
      split_ifs with h0 h1 hle
      · exact ⟨(hadm.2 (n + 1) (by omega)).choose_spec.2 t ht |>.2.1, hu_next t ht⟩
      · exact ⟨(hqual_all.1.choose_spec.2 t ht).1, hh_next t ht⟩
      · exact hv_l2_t (n + 2 - (k.1 - 1)) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      · exact ha_n1_l2)
    (fun x ↦ by
      have ha_ge : a_min ≤ a_s x :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hv_pos x) (hv_cc t ht x).2.1 (by linarith)) hγ_pos.le
      have ha_pos : 0 < a_s x := lt_of_lt_of_le hamin_pos ha_ge
      have hdiv : |iteratedDeriv (n + 2) (fun y ↦ v (t, y)) x| ≤
          a_min⁻¹ * |a_s x * iteratedDeriv (n + 2) (fun y ↦ v (t, y)) x| := by
        rw [abs_mul, abs_of_pos ha_pos]
        have h1 : a_min * |iteratedDeriv (n + 2) (fun y ↦ v (t, y)) x| ≤
            a_s x * |iteratedDeriv (n + 2) (fun y ↦ v (t, y)) x| :=
          mul_le_mul_of_nonneg_right ha_ge (abs_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hamin_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hamin_pos.ne', one_mul] at h2
      have hsum_split : (∑ k : Fin (n + 3), C_v k * |fv k x|) =
          C_v 0 * |fv 0 x| + C_v 1 * |fv 1 x| +
            ∑ i : Fin (n + 1), C_v i.succ.succ * |fv i.succ.succ x| := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc, Fin.succ_zero_eq_one]
      rw [hsum_split]
      refine hdiv.trans ?_
      rw [hleib x]
      have habs_rhs : |iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x -
            iteratedDeriv (n + 1) (fun y ↦ h_eff (t, y)) x -
            ∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
              iteratedDeriv (i + 1) a_s x *
              iteratedDeriv (n - i + 1) (fun y ↦ v (t, y)) x| ≤
          |iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x| +
            |iteratedDeriv (n + 1) (fun y ↦ h_eff (t, y)) x| +
            ∑ i ∈ Finset.range (n + 1), |((n + 1).choose (i + 1) : ℝ) *
              iteratedDeriv (i + 1) a_s x *
              iteratedDeriv (n - i + 1) (fun y ↦ v (t, y)) x| := by
        have h1 := abs_sub
          (iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x -
            iteratedDeriv (n + 1) (fun y ↦ h_eff (t, y)) x)
          (∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ) *
            iteratedDeriv (i + 1) a_s x *
            iteratedDeriv (n - i + 1) (fun y ↦ v (t, y)) x)
        have h2 := abs_sub (iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x)
          (iteratedDeriv (n + 1) (fun y ↦ h_eff (t, y)) x)
        have h3 := Finset.abs_sum_le_sum_abs
          (fun i ↦ ((n + 1).choose (i + 1) : ℝ) * iteratedDeriv (i + 1) a_s x *
            iteratedDeriv (n - i + 1) (fun y ↦ v (t, y)) x) (Finset.range (n + 1))
        linarith
      refine (mul_le_mul_of_nonneg_left habs_rhs (inv_nonneg.2 hamin_pos.le)).trans ?_
      rw [mul_add, mul_add, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      have h0 : a_min⁻¹ * |iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x| = C_v 0 * |fv 0 x| := by
        dsimp only [C_v, fv]; simp
      have h1 : a_min⁻¹ * |iteratedDeriv (n + 1) (fun y ↦ h_eff (t, y)) x| = C_v 1 * |fv 1 x| := by
        dsimp only [C_v, fv]; simp
      rw [h0, h1]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
      dsimp only [C_v, fv, Fin.val_succ]
      have hne0 : i.1 + 1 + 1 ≠ 0 := by omega
      have hne1 : i.1 + 1 + 1 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte]
      split_ifs with hle
      · have hidx1 : i.1 + 1 + 1 - 1 = i.1 + 1 := by omega
        have hidx2 : n + 2 - (i.1 + 1) = n - i.1 + 1 := by omega
        rw [hidx1, hidx2, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc (a_min⁻¹)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hamin_pos.le)
        have haj : |iteratedDeriv (i.1 + 1) a_s x| ≤ γ * K_ar i.succ.succ := by
          rw [show iteratedDeriv (i.1 + 1) a_s x =
            γ * iteratedDeriv (i.1 + 1) (fun y ↦ v (t, y) ^ (-α - 1)) x from
            iteratedDeriv_const_mul_field γ _]
          rw [abs_mul, abs_of_pos hγ_pos]
          refine mul_le_mul_of_nonneg_left ?_ hγ_pos.le
          have hb := hKar_bd i.succ.succ (fun y ↦ v (t, y)) hv_sl
            (fun y ↦ ⟨(hv_cc t ht y).1, (hv_cc t ht y).2.1⟩)
            (fun m hm y ↦ hv_linf.1 m (by dsimp only [Fin.val_succ] at hm; omega) y) x
          simpa only [Fin.val_succ, hidx1] using hb
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left haj (Nat.cast_nonneg _)) (abs_nonneg _)
      · have hin : i.1 = n := by omega
        rw [hin, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, zero_add,
          iteratedDeriv_one, abs_mul, mul_comm (|iteratedDeriv (n + 1) a_s x|), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hv_cc t ht x).2.2 (inv_nonneg.2 hamin_pos.le))
          (abs_nonneg _))
  refine htr.2.trans ?_
  have hcard : ((Finset.univ : Finset (Fin (n + 3))).card : ℝ) = (n + 3 : ℝ) := by
    simp [Nat.cast_add]
  rw [hcard]

/-- Uniform-in-`T₁` all-order spatial $L^2(\mathbb{R})$ Sobolev bounds for `v`, `u`, and `h` on any
smooth slab solution `(v, u)` on `[0, T₁] × ℝ` (`0 < T₁ ≤ T`) with admissible initial data
`(v₀, u₀)`. -/
theorem uniform_sobolev_bounds
    {γ α v_minus u_minus v_plus u_plus T : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hT : 0 < T)
    {v₀ u₀ : ℝ → ℝ}
    (hinit : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀)
    (n : ℕ) :
    ∃ M_n ≥ 0, ∀ {T₁ : ℝ} {v u : ℝ × ℝ → ℝ},
      0 < T₁ → T₁ ≤ T →
      IsSmoothSlabSolution γ α 0 T₁ v u →
      (∀ x, v (0, x) = v₀ x) →
      (∀ x, u (0, x) = u₀ x) →
      ∀ t ∈ Icc 0 T₁,
        (∀ m ∈ Finset.Icc 1 (n + 1),
          (∫ x : ℝ, iteratedDeriv m (fun y ↦ v (t, y)) x ^ 2) ≤ M_n) ∧
        (∀ m ∈ Finset.Icc 1 n,
          (∫ x : ℝ, iteratedDeriv m (fun y ↦ u (t, y)) x ^ 2) ≤ M_n ∧
          (∫ x : ℝ,
            iteratedDeriv m (fun y ↦ bdEffectiveVelocity γ α 1 v u (t, y)) x ^ 2) ≤ M_n) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  obtain ⟨c_T, hcT_pos, C_T, hCT_pos, B_T, hBT_nn, M_v1_inf, hMv1_inf_nn, M_v1, hMv1_nn,
    _, _, hbase_unif⟩ := uniform_volume_and_energy_bounds hγ hα hαγ hT hinit
  have hget_adm : ∀ {T₁ : ℝ} {v u : ℝ × ℝ → ℝ}, 0 < T₁ → IsSmoothSlabSolution γ α 0 T₁ v u →
      (∀ x, v (0, x) = v₀ x) → (∀ x, u (0, x) = u₀ x) →
      SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u := by
    intro T₁ v u hT₁ hsol hv0 hu0
    rcases hinit with ⟨hv_m, hv_p, _, _, _, hv₀_hl, hu₀_hl, hd₀_lp⟩
    exact propagate_slab_admissibility hγ_pos hα hv_m hv_p hT₁ hsol
      (by simpa only [show (fun x ↦ v (0, x)) = v₀ from funext hv0] using hv₀_hl)
      (by simpa only [show (fun x ↦ u (0, x)) = u₀ from funext hu0] using hu₀_hl)
      (fun k hk ↦ by
        rw [show (fun x ↦ v (0, x)) = v₀ from funext hv0,
          show (fun x ↦ u (0, x)) = u₀ from funext hu0]
        exact ⟨(hd₀_lp k hk).1, (hd₀_lp k hk).2.2.1⟩)
  induction n with
  | zero =>
    refine ⟨M_v1, hMv1_nn, fun hT₁ hT₁_le hsol hv0 hu0 t ht ↦ ?_⟩
    have hb := hbase_unif hT₁ hT₁_le hsol hv0 hu0 t ht
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ by simp only [Finset.mem_Icc] at hm; omega⟩
    have hm1 : m = 1 := by simp only [Finset.mem_Icc] at hm; omega
    subst hm1
    simpa only [iteratedDeriv_one] using hb.2.1
  | succ n ih =>
    obtain ⟨M_n, hMn_nn, hMn_bd⟩ := ih
    obtain ⟨M_u_next, hMun_nn, hMun_bd⟩ := uniform_sobolev_step_u hγ hα hT hcT_pos hCT_pos
      hMn_nn n
    obtain ⟨M_h_next, hMhn_nn, hMhn_bd⟩ := uniform_sobolev_step_h hγ hα hαγ hT hcT_pos
      hBT_nn hMn_nn hMun_nn n
    obtain ⟨M_v_next, _, hMvn_bd⟩ := uniform_sobolev_step_v hγ hα hcT_pos hCT_pos
      hMv1_inf_nn hMn_nn hMun_nn hMhn_nn n
    let M_next : ℝ := max (max M_n M_v_next) (max M_u_next M_h_next)
    refine ⟨M_next, le_trans (le_trans hMn_nn (le_max_left _ _)) (le_max_left _ _), ?_⟩
    intro T₁ v u hT₁ hT₁_le hsol hv0 hu0 t ht
    have hadm := hget_adm hT₁ hsol hv0 hu0
    have hcc := fun s hs x ↦ (hbase_unif hT₁ hT₁_le hsol hv0 hu0 s hs).1 x
    have hprev := fun s hs ↦ hMn_bd hT₁ hT₁_le hsol hv0 hu0 s hs
    have hu_n1 : ∀ s ∈ Icc 0 T₁,
        (∫ x : ℝ, iteratedDeriv (n + 1) (fun y ↦ u (s, y)) x ^ 2) ≤ M_u_next :=
      hMun_bd hT₁ hT₁_le hsol hadm hv0 hu0
        (fun s hs x ↦ ⟨(hcc s hs x).1, (hcc s hs x).2.1, (hcc s hs x).2.2.2.2⟩)
        (fun s hs ↦ (hprev s hs).1) (fun s hs m hm ↦ ((hprev s hs).2 m hm).1)
    have hh_n1 : ∀ s ∈ Icc 0 T₁,
        (∫ x : ℝ, iteratedDeriv (n + 1) (fun y ↦ bdEffectiveVelocity γ α 1 v u (s, y)) x ^ 2) ≤
          M_h_next :=
      hMhn_bd hT₁ hT₁_le hsol hadm hv0 hu0 hcc (fun s hs ↦ (hprev s hs).1)
        (fun s hs ↦ (hprev s hs).2) hu_n1
    have hv_n2 : (∫ x : ℝ, iteratedDeriv (n + 2) (fun y ↦ v (t, y)) x ^ 2) ≤ M_v_next :=
      hMvn_bd hT₁ hT₁_le hsol hadm
        (fun s hs x ↦ ⟨(hcc s hs x).1, (hcc s hs x).2.1, (hcc s hs x).2.2.2.2⟩)
        (fun s hs ↦ (hprev s hs).1) hu_n1 hh_n1 t ht
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · simp only [Finset.mem_Icc] at hm
      by_cases hm_eq : m = n + 2
      · subst hm_eq
        exact hv_n2.trans ((le_max_right _ _).trans (le_max_left _ _))
      · exact ((hprev t ht).1 m (Finset.mem_Icc.2 ⟨hm.1, by omega⟩)).trans
          ((le_max_left _ _).trans (le_max_left _ _))
    · simp only [Finset.mem_Icc] at hm
      by_cases hm_eq : m = n + 1
      · subst hm_eq
        exact ⟨(hu_n1 t ht).trans ((le_max_left _ _).trans (le_max_right _ _)),
          (hh_n1 t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
      · have h1 := (hprev t ht).2 m (Finset.mem_Icc.2 ⟨hm.1, by omega⟩)
        exact ⟨h1.1.trans ((le_max_left _ _).trans (le_max_left _ _)),
          h1.2.trans ((le_max_left _ _).trans (le_max_left _ _))⟩

/-- Uniform-in-`T₁` local-Cauchy pointwise bounds (`c_T ≤ v ≤ C_T`, `|∂_x^i v| ≤ M_v` for `i ≤ 2`,
`|∂_x^i u| ≤ M_u` for `i ≤ 3`) over all smooth slab solutions `(v, u)` on `[0, T₁] × ℝ`
(`0 < T₁ ≤ T`) with admissible initial data `(v₀, u₀)`. -/
theorem uniform_local_cauchy_bounds
    {γ α v_minus u_minus v_plus u_plus T : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hT : 0 < T)
    {v₀ u₀ : ℝ → ℝ}
    (hinit : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    ∃ c_T > 0, ∃ C_T > 0, ∃ M_v ≥ 0, ∃ M_u ≥ 0,
      c_T ≤ C_T ∧
      ∀ {T₁ : ℝ} {v u : ℝ × ℝ → ℝ},
        0 < T₁ → T₁ ≤ T →
        IsSmoothSlabSolution γ α 0 T₁ v u →
        (∀ x, v (0, x) = v₀ x) →
        (∀ x, u (0, x) = u₀ x) →
        ∀ t ∈ Icc 0 T₁,
          (∀ x, c_T ≤ v (t, x) ∧ v (t, x) ≤ C_T) ∧
          (∀ i ≤ 2, ∀ x, |iteratedDeriv i (fun y ↦ v (t, y)) x| ≤ M_v) ∧
          (∀ i ≤ 3, ∀ x, |iteratedDeriv i (fun y ↦ u (t, y)) x| ≤ M_u) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  obtain ⟨c_T, hcT_pos, C_T₀, _, B_T, hBT_nn, _, _, _, _, _, _, hbase⟩ :=
    uniform_volume_and_energy_bounds hγ hα hαγ hT hinit
  obtain ⟨M₄, _, hM₄_bd⟩ := uniform_sobolev_bounds hγ hα hαγ hT hinit 4
  let C_T : ℝ := max c_T C_T₀
  let M_v : ℝ := max C_T (2 * Real.sqrt M₄)
  let M_u : ℝ := max B_T (2 * Real.sqrt M₄)
  refine ⟨c_T, hcT_pos, C_T, lt_of_lt_of_le hcT_pos (le_max_left _ _), M_v,
    le_trans (by positivity) (le_max_right _ _), M_u,
    le_trans hBT_nn (le_max_left _ _), le_max_left _ _, ?_⟩
  intro T₁ v u hT₁ hT₁_le hsol hv0 hu0 t ht
  have hadm : SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u := by
    rcases hinit with ⟨hv_m, hv_p, _, _, _, hv₀_hl, hu₀_hl, hd₀_lp⟩
    exact propagate_slab_admissibility hγ_pos hα hv_m hv_p hT₁ hsol
      (by simpa only [show (fun x ↦ v (0, x)) = v₀ from funext hv0] using hv₀_hl)
      (by simpa only [show (fun x ↦ u (0, x)) = u₀ from funext hu0] using hu₀_hl)
      (fun k hk ↦ by
        rw [show (fun x ↦ v (0, x)) = v₀ from funext hv0,
          show (fun x ↦ u (0, x)) = u₀ from funext hu0]
        exact ⟨(hd₀_lp k hk).1, (hd₀_lp k hk).2.2.1⟩)
  have hb := hbase hT₁ hT₁_le hsol hv0 hu0 t ht
  have hs := hM₄_bd hT₁ hT₁_le hsol hv0 hu0 t ht
  have hv_sl := contDiff_snd_slice_slab hsol.1 ht
  have hu_sl := contDiff_snd_slice_slab hsol.2.1 ht
  refine ⟨fun x ↦ ⟨(hb.1 x).1, (hb.1 x).2.1.trans (le_max_right _ _)⟩,
    fun i hi x ↦ ?_, fun i hi x ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [iteratedDeriv_zero, abs_of_pos (hcT_pos.trans_le (hb.1 x).1)]
      exact ((hb.1 x).2.1.trans (le_max_right _ _)).trans (le_max_left _ _)
    · have h1 := (hadm.2 i hi_pos).choose_spec.2 t ht |>.1
      have h2 := (hadm.2 (i + 1) (by omega)).choose_spec.2 t ht |>.1
      have hd_eq : deriv (iteratedDeriv i (fun y ↦ v (t, y))) =
          iteratedDeriv (i + 1) (fun y ↦ v (t, y)) :=
        (iteratedDeriv_succ (f := fun y ↦ v (t, y)) (n := i)).symm
      have hag := abs_le_sqrt_integral_sq_add_sqrt_deriv
        ((contDiff_iteratedDeriv_infty hv_sl i).of_le (by simp)) h1 (hd_eq ▸ h2) x
      rw [hd_eq] at hag
      have hs1 : Real.sqrt (∫ y : ℝ, iteratedDeriv i (fun z ↦ v (t, z)) y ^ 2) ≤ Real.sqrt M₄ :=
        Real.sqrt_le_sqrt (hs.1 i (Finset.mem_Icc.2 ⟨hi_pos, by omega⟩))
      have hs2 : Real.sqrt (∫ y : ℝ, iteratedDeriv (i + 1) (fun z ↦ v (t, z)) y ^ 2) ≤
          Real.sqrt M₄ :=
        Real.sqrt_le_sqrt (hs.1 (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
      exact (show |iteratedDeriv i (fun y ↦ v (t, y)) x| ≤ 2 * Real.sqrt M₄ by linarith).trans
        (le_max_right _ _)
  · rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [iteratedDeriv_zero]
      exact (hb.1 x).2.2.1.trans (le_max_left _ _)
    · have h1 := (hadm.2 i hi_pos).choose_spec.2 t ht |>.2.1
      have h2 := (hadm.2 (i + 1) (by omega)).choose_spec.2 t ht |>.2.1
      have hd_eq : deriv (iteratedDeriv i (fun y ↦ u (t, y))) =
          iteratedDeriv (i + 1) (fun y ↦ u (t, y)) :=
        (iteratedDeriv_succ (f := fun y ↦ u (t, y)) (n := i)).symm
      have hag := abs_le_sqrt_integral_sq_add_sqrt_deriv
        ((contDiff_iteratedDeriv_infty hu_sl i).of_le (by simp)) h1 (hd_eq ▸ h2) x
      rw [hd_eq] at hag
      have hs1 : Real.sqrt (∫ y : ℝ, iteratedDeriv i (fun z ↦ u (t, z)) y ^ 2) ≤ Real.sqrt M₄ :=
        Real.sqrt_le_sqrt ((hs.2 i (Finset.mem_Icc.2 ⟨hi_pos, by omega⟩)).1)
      have hs2 : Real.sqrt (∫ y : ℝ, iteratedDeriv (i + 1) (fun z ↦ u (t, z)) y ^ 2) ≤
          Real.sqrt M₄ :=
        Real.sqrt_le_sqrt ((hs.2 (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).1)
      exact (show |iteratedDeriv i (fun y ↦ u (t, y)) x| ≤ 2 * Real.sqrt M₄ by linarith).trans
        (le_max_right _ _)

end HigherOrderSobolevBootstrap

end PaperLib.CompressibleNavierStokes

end

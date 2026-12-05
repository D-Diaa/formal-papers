module

public import PaperLib.NumberTheory.ModularForms.HalfIntegral.LFunction
public import PaperLib.NumberTheory.ModularForms.HalfIntegral.ThetaWitness

import Mathlib.NumberTheory.ModularForms.Bounds
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Bundled Fricke Involution, Coefficient Reality, and Explicit $\pm 1$-Eigenforms

When $N \ge 1$ is a perfect square, the weight-$(k + 1/2)$ Fricke slash operator $W_{4N}$ preserves
$S_{k+1/2}(\Gamma_0(4N))$, defining an involutive $\mathbb{C}$-linear automorphism
`HalfIntegralCuspForm.fricke`. For all $N \ge 1$, $W_{4N}$ preserves cusp vanishing and real or
purely imaginary Fourier coefficients. For $g(z) = \theta(2z)\Delta(z) \in S_{12+1/2}(\Gamma_0(4))$,
$(g \mid W_4)(z) = 4096\,\theta(2z)\Delta(4z)$ and $g_{\pm} = g \pm g \mid W_4$ are nonzero
$\pm 1$-eigenforms with real Fourier coefficients and $a_{g_{\pm}}(1) = 1$.

## Main declarations

- `PaperLib.HalfIntegralModular.HalfIntegralCuspForm.frickeSlash_zero_at_cusps`,
  `PaperLib.HalfIntegralModular.HalfIntegralCuspForm.hasSum_frickeSlash_qExpansion`,
  `PaperLib.HalfIntegralModular.HalfIntegralCuspForm.exists_frickeSlash_coeff_bound`: cusp
  vanishing, Fourier $q$-expansion, and Hecke bound for $f \mid W_{4N}$ ($N \ge 1$).
- `PaperLib.HalfIntegralModular.HalfIntegralCuspForm.fricke`,
  `PaperLib.HalfIntegralModular.HalfIntegralCuspForm.frickeLinearEquiv`,
  `PaperLib.HalfIntegralModular.halfIntegralCompletedL_functional_eq`: bundled Fricke involution
  and Hecke functional equation when `1 ≤ N` and `IsSquare N`.
- `PaperLib.HalfIntegralModular.HalfIntegralCuspForm.fricke_coeff_im_eq_zero`,
  `PaperLib.HalfIntegralModular.HalfIntegralCuspForm.fricke_coeff_re_eq_zero`: preservation of
  real and purely imaginary Fourier coefficients under $W_{4N}$.
- `PaperLib.HalfIntegralModular.thetaMulDiscriminant_fricke_apply`,
  `PaperLib.HalfIntegralModular.thetaMulDiscriminantPlus`,
  `PaperLib.HalfIntegralModular.thetaMulDiscriminantMinus`: explicit Fricke image and nonzero
  $\pm 1$-eigenforms in $S_{12+1/2}(\Gamma_0(4))$.
-/

public section

open Complex CongruenceSubgroup Filter MeasureTheory Matrix Matrix.SpecialLinearGroup Set Topology
open UpperHalfPlane hiding I
open scoped Interval Manifold MatrixGroups ModularForm Pointwise Real

namespace PaperLib.HalfIntegralModular

/-! ### 1. Private principal-branch, GL-action, and conjugation helpers -/

private lemma pos_of_one_le_fricke {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < n := Nat.cast_pos.mpr hn

private lemma mem_gamma0_iff_fricke (M : ℕ) (γ : SL(2, ℤ)) :
    γ ∈ CongruenceSubgroup.Gamma0 M ↔ (M : ℤ) ∣ γ 1 0 := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma mapGL_smul_eq_fricke (γ : SL(2, ℤ)) (z : ℍ) :
    Matrix.SpecialLinearGroup.mapGL ℝ γ • z = γ • z := rfl

private lemma denom_mapGL_eq_fricke (γ : SL(2, ℤ)) (w : ℂ) :
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) w =
      UpperHalfPlane.denom γ w := by
  simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private lemma mul_cpow_of_re_pos_fricke {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) (s : ℂ) :
    (u * v) ^ s = u ^ s * v ^ s := by
  have hu0 := Complex.ne_zero_of_re_pos hu; have hv0 := Complex.ne_zero_of_re_pos hv
  have hau := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  have hav := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv))
  have hlog : Complex.log (u * v) = Complex.log u + Complex.log v := Complex.ext
    (by simp [Complex.log_re, Real.log_mul (norm_ne_zero_iff.mpr hu0) (norm_ne_zero_iff.mpr hv0)])
    (by simp [Complex.log_im, Complex.arg_mul hu0 hv0 ⟨by linarith, by linarith⟩])
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hu0 hv0), Complex.cpow_def_of_ne_zero hu0,
    Complex.cpow_def_of_ne_zero hv0, hlog, add_mul, Complex.exp_add]

private lemma norm_cpow_im_zero_fricke {w s : ℂ} (hw : w ≠ 0) (hs : s.im = 0) :
    ‖w ^ s‖ = ‖w‖ ^ s.re := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp]
  simp [Complex.mul_re, Complex.log_re, hs, Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

private lemma conj_conj_cpow_ofReal_of_re_pos {u : ℂ} (hu : 0 < u.re) (r : ℝ) :
    starRingEnd ℂ ((starRingEnd ℂ u) ^ (r : ℂ)) = u ^ (r : ℂ) := by
  have hu0 : u ≠ 0 := Complex.ne_zero_of_re_pos hu
  have hpi : u.arg ≠ Real.pi := fun h ↦ by linarith [(Complex.arg_eq_pi_iff.mp h).1]
  have hlog : Complex.log (starRingEnd ℂ u) = starRingEnd ℂ (Complex.log u) := Complex.ext
    (by simp [Complex.log_re]) (by simp [Complex.log_im, Complex.arg_conj, hpi])
  rw [Complex.cpow_def_of_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hu0),
    Complex.cpow_def_of_ne_zero hu0, hlog, ← Complex.exp_conj]
  congr 1; simp

private def uhpNegConj (z : ℍ) : ℍ := ⟨-starRingEnd ℂ (z : ℂ), by simpa using z.im_pos⟩

private lemma conj_qParam_one_uhpNegConj (z : ℍ) :
    starRingEnd ℂ (Function.Periodic.qParam 1 (uhpNegConj z)) = Function.Periodic.qParam 1 z := by
  simp only [uhpNegConj, Function.Periodic.qParam, ← Complex.exp_conj]; congr 1; simp [map_ofNat]

private lemma frickeInv_uhpNegConj {N : ℕ} (hN : 1 ≤ N) (z : ℍ) :
    frickeInv N hN (uhpNegConj z) = uhpNegConj (frickeInv N hN z) := by
  ext; simp only [uhpNegConj, coe_frickeInv, map_div₀, map_neg, map_one, map_mul, map_ofNat,
    map_natCast]; ring

private lemma mdiff_neg_I_mul_cpow_half :
    MDiff (fun z : ℍ ↦ (-I * (z : ℂ)) ^ (1 / 2 : ℂ)) := by
  intro z; rw [UpperHalfPlane.mdifferentiableAt_iff]
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ (-I * w) ^ (1 / 2 : ℂ)) (z : ℂ) :=
    ((differentiableAt_const (-I)).mul differentiableAt_id).cpow
      (differentiableAt_const (1 / 2 : ℂ)) (Or.inl (by simpa using z.im_pos))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

private lemma mdiff_frickeInv {N : ℕ} (hN : 1 ≤ N) : MDiff (frickeInv N hN) := by
  have h4N : (0 : ℝ) < 4 * (N : ℝ) := mul_pos (by positivity) (pos_of_one_le_fricke hN)
  let g : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![0, -1], ![4 * (N : ℝ), 0] ]) (by simp [Matrix.det_fin_two]; linarith)
  have hg_pos : 0 < g.val.det := by simp [g, Matrix.det_fin_two, h4N]
  have heq : frickeInv N hN = fun z : ℍ ↦ g • z := by
    ext z; rw [UpperHalfPlane.coe_smul]
    have hσ : UpperHalfPlane.σ g = ContinuousAlgEquiv.refl ℝ ℂ := by
      simp [UpperHalfPlane.σ, hg_pos]
    rw [hσ]; simp [g, UpperHalfPlane.num, UpperHalfPlane.denom, coe_frickeInv, neg_div, one_div,
      mul_comm]
  rw [heq]; exact UpperHalfPlane.mdifferentiable_smul
    (by rwa [Matrix.GeneralLinearGroup.val_det_apply])

private lemma mdiff_shimuraJ (γ : SL(2, ℤ)) : MDiff (shimuraJ γ) := by
  rw [show shimuraJ γ = fun z : ℍ ↦ ((TauCeti.kroneckerSym (γ 1 0) (γ 1 1) : ℂ) *
    (shimuraEps (γ 1 1))⁻¹) * (metaplecticOfSL γ).factor z from by
      ext z; simp [shimuraJ_def] ]
  exact mdifferentiable_const.mul (metaplecticOfSL γ).holo

private lemma mdiff_sl_smul (γ : SL(2, ℤ)) : MDiff (fun z : ℍ ↦ γ • z) :=
  UpperHalfPlane.mdifferentiable_smul (metaplecticOfSL γ).det_pos

/-! ### 2. Cusp vanishing and $q$-expansion of `frickeSlash` for general $N \ge 1$ -/

namespace HalfIntegralCuspForm

/-- The constant Fourier coefficient of $f \mid W_{4N}$ at $i\infty$ vanishes ($N \ge 1$). -/
@[simp, grind =] theorem frickeSlash_qExpansion_coeff_zero {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) :
    (UpperHalfPlane.qExpansion 1 (frickeSlash N k hN f)).coeff 0 = 0 := by
  have hg_per := UpperHalfPlane.periodic_comp_ofComplex (f.frickeSlash_periodic_one hN)
  have hg_zero := f.frickeSlash_zero_at_imInfty hN
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos (UpperHalfPlane.analyticAt_cuspFunction_zero
    one_pos hg_per (mdiff_frickeSlash (k := k) hN f.holo) hg_zero.isBoundedAtImInfty) hg_per,
    hg_zero.valueAtInfty_eq_zero]

/-- Convergent Fourier $q$-expansion of $f \mid W_{4N}$ on $\mathbb{H}$ ($N \ge 1$). -/
theorem hasSum_frickeSlash_qExpansion {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k)
    (z : ℍ) :
    HasSum (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 (frickeSlash N k hN f)).coeff n *
      Function.Periodic.qParam 1 z ^ n) (frickeSlash N k hN f z) := by
  simpa [smul_eq_mul] using UpperHalfPlane.hasSum_qExpansion one_pos
    (UpperHalfPlane.periodic_comp_ofComplex (f.frickeSlash_periodic_one hN))
    (mdiff_frickeSlash (k := k) hN f.holo) (f.frickeSlash_zero_at_imInfty hN).isBoundedAtImInfty z

/-- **Hecke coefficient bound** for $f \mid W_{4N}$ ($N \ge 1$). -/
theorem exists_frickeSlash_coeff_bound {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k) :
    ∃ B > 0, ∀ n : ℕ, ‖(UpperHalfPlane.qExpansion 1 (frickeSlash N k hN f)).coeff n‖ ≤
      B * (n : ℝ) ^ ((k : ℝ) / 2 + 1 / 4) := by
  let g := frickeSlash N k hN f; let e : ℝ := (k : ℝ) / 2 + 1 / 4
  obtain ⟨A, hA, hg_bd⟩ := f.exists_frickeSlash_uniform_bound hN
  have hg_per := UpperHalfPlane.periodic_comp_ofComplex (f.frickeSlash_periodic_one hN)
  have hg_hol := mdiff_frickeSlash (k := k) hN f.holo
  have hg_bdd := (f.frickeSlash_zero_at_imInfty hN).isBoundedAtImInfty
  refine ⟨Real.exp (4 * Real.pi) * A, by positivity, fun n ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [f.frickeSlash_qExpansion_coeff_zero hN, norm_zero, Nat.cast_zero]; positivity
  let y : ℝ := 1 / (n : ℝ); have hy : 0 < y := by dsimp [y]; positivity
  have hbes := UpperHalfPlane.sum_range_norm_sq_qExpansion_coeff_le one_pos hg_per hg_hol hg_bdd
    hy (n + 1)
  have hc : Continuous g := hg_hol.continuous
  have hint : ∫ u in (0 : ℝ)..1,
      ‖g ⟨(u : ℂ) + (y : ℂ) * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2 ≤
        (A * (n : ℝ) ^ e) ^ 2 :=
    (intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) 0 1)
      intervalIntegrable_const fun u _ ↦ by
        have hz := hg_bd ⟨(u : ℂ) + (y : ℂ) * UpperHalfPlane.I, by simpa using hy⟩
        rw [show (⟨(u : ℂ) + (y : ℂ) * UpperHalfPlane.I, by simpa using hy⟩ : ℍ).im =
          1 / n by simp [y], Real.div_rpow zero_le_one (Nat.cast_nonneg n), Real.one_rpow,
          div_div_eq_mul_div, div_one] at hz
        exact pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq (by norm_num [e])
  have hexp : Real.exp (4 * Real.pi * ↑(n + 1) * y / 1) ≤ (Real.exp (4 * Real.pi)) ^ 2 := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) * y ≤ 2 := by
      dsimp [y]; push_cast; rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr hn)]
      linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    have := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ 4 * Real.pi)
    push_cast at *; linarith
  have hsq_le : ‖(UpperHalfPlane.qExpansion 1 g).coeff n‖ ^ 2 ≤
      (Real.exp (4 * Real.pi) * A * (n : ℝ) ^ e) ^ 2 := by
    refine (Finset.single_le_sum (f := fun m ↦ ‖(UpperHalfPlane.qExpansion 1 g).coeff m‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (hbes.trans ?_)
    rw [inv_one, one_mul]
    exact (mul_le_mul hexp hint
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
      (by positivity)).trans_eq (by ring)
  exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2

/-- For any $f \in S_{k+1/2}(\Gamma_0(4N))$ ($N \ge 1$) and $\sigma \in \mathrm{SL}_2(\mathbb{Z})$,
$(f \mid W_{4N}) \mid_{k+1/2} \widetilde{\sigma}$ vanishes as $\mathrm{Im}\, z \to \infty$. -/
theorem frickeSlash_zero_at_cusps {N k : ℕ} (hN : 1 ≤ N) (f : HalfIntegralCuspForm N k)
    (σ : SL(2, ℤ)) :
    Tendsto (fun z : ℍ ↦ halfSlash k (frickeSlash N k hN f) (metaplecticOfSL σ) z)
      UpperHalfPlane.atImInfty (𝓝 0) := by
  let p : ℤ := σ 0 0; let q : ℤ := σ 0 1; let r : ℤ := σ 1 0; let s : ℤ := σ 1 1
  have hdet : p * s - q * r = 1 := by have h := σ.det_coe; rwa [Matrix.det_fin_two] at h
  let u_nat : ℕ := (-r).gcd (4 * (N : ℤ) * p)
  have hu_pos : 0 < u_nat := Nat.pos_of_ne_zero fun h0 ↦ by
    obtain ⟨hr0, hp0⟩ := Int.gcd_eq_zero_iff.mp h0
    rw [(mul_eq_zero.mp hp0).resolve_left (by omega), neg_eq_zero.mp hr0] at hdet; norm_num at hdet
  let u : ℤ := u_nat; have hu_pos_z : 0 < u := Nat.cast_pos.mpr hu_pos
  let a' : ℤ := (-r) / u; let c' : ℤ := (4 * (N : ℤ) * p) / u
  have ha'u : a' * u = -r := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hc'u : c' * u = 4 * (N : ℤ) * p := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have hcop : a'.gcd c' = 1 := Nat.mul_right_cancel hu_pos <| by
    calc a'.gcd c' * u_nat = Nat.gcd (a'.natAbs * u_nat) (c'.natAbs * u_nat) :=
          (Nat.gcd_mul_right a'.natAbs u_nat c'.natAbs).symm
      _ = (a' * u).gcd (c' * u) := by simp [Int.gcd, Int.natAbs_mul, show u.natAbs = u_nat from rfl]
      _ = 1 * u_nat := by rw [ha'u, hc'u, one_mul]
  let d' : ℤ := Int.gcdA a' c'; let b' : ℤ := -Int.gcdB a' c'
  have hdet' : a' * d' - b' * c' = 1 := by
    have h := Int.gcd_eq_gcd_ab a' c'; rw [hcop, Nat.cast_one] at h; dsimp [d', b']
    linear_combination -h
  let σ' : SL(2, ℤ) := ⟨Matrix.of ![![a', b'], ![c', d'] ],
    by simp [Matrix.det_fin_two, hdet']⟩
  let v : ℤ := d' * (-s) - b' * (4 * (N : ℤ) * q)
  let w : ℤ := -c' * (-s) + a' * (4 * (N : ℤ) * q)
  have hv_col : a' * v + b' * w = -s := by dsimp [v, w]; linear_combination (-s) * hdet'
  have hw_col : c' * v + d' * w = 4 * (N : ℤ) * q := by
    dsimp [v, w]; linear_combination (4 * (N : ℤ) * q) * hdet'
  have huw : u * w = 4 * (N : ℤ) := by
    dsimp [w]; linear_combination s * hc'u + (4 * (N : ℤ) * q) * ha'u + (4 * (N : ℤ)) * hdet
  have hw_pos : 0 < w := pos_of_mul_pos_right (by rw [huw]; omega) hu_pos_z.le
  have hu_r : (0 : ℝ) < (u : ℝ) := Int.cast_pos.mpr hu_pos_z
  have hw_r : (0 : ℝ) < (w : ℝ) := Int.cast_pos.mpr hw_pos
  have h4N_r : (0 : ℝ) < 4 * (N : ℝ) := mul_pos (by positivity) (pos_of_one_le_fricke hN)
  have him_τ (z : ℍ) : (((u : ℂ) * (z : ℂ) + (v : ℂ)) / (w : ℂ)).im =
      ((u : ℝ) / (w : ℝ)) * z.im := by
    rw [← Complex.ofReal_intCast w, Complex.div_ofReal_im, Complex.add_im, Complex.mul_im]
    simp; ring
  let τ : ℍ → ℍ := fun z ↦ ⟨((u : ℂ) * (z : ℂ) + (v : ℂ)) / (w : ℂ), by
    rw [him_τ z]; exact mul_pos (div_pos hu_r hw_r) z.im_pos⟩
  have hτ : Tendsto τ UpperHalfPlane.atImInfty UpperHalfPlane.atImInfty := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
    rw [show (UpperHalfPlane.im ∘ τ) = fun z : ℍ ↦ ((u : ℝ) / (w : ℝ)) * z.im from
      funext him_τ]
    exact Tendsto.const_mul_atTop (div_pos hu_r hw_r) tendsto_comap
  let C₀ : ℝ := (4 * (N : ℝ)) ^ (-(k : ℝ) / 2 - 1 / 4) * (u : ℝ) ^ ((k : ℝ) + 1 / 2)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim := (((f.zero_at_cusps σ').comp hτ).norm).const_mul C₀
  rw [norm_zero, mul_zero] at hlim; refine hlim.congr fun z ↦ ?_
  have hden_σ_eq : UpperHalfPlane.denom σ z = (r : ℂ) * (z : ℂ) + (s : ℂ) :=
    ModularGroup.denom_apply σ z
  have hrs_ne : (r : ℂ) * (z : ℂ) + (s : ℂ) ≠ 0 :=
    hden_σ_eq ▸ UpperHalfPlane.denom_ne_zero σ z
  have hsmul_σ_eq : ((σ • z : ℍ) : ℂ) = ((p : ℂ) * (z : ℂ) + (q : ℂ)) /
      ((r : ℂ) * (z : ℂ) + (s : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [p, q, r, s]
  have hw_c : (w : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hw_pos.ne'
  have h4N_c : (4 * (N : ℂ)) ≠ 0 := by exact_mod_cast (show (4 * N : ℕ) ≠ 0 by omega)
  have hc'u_c := congrArg (Int.cast : ℤ → ℂ) hc'u; push_cast at hc'u_c
  have hwc_c := congrArg (Int.cast : ℤ → ℂ) hw_col; push_cast at hwc_c
  have huw_c := congrArg (Int.cast : ℤ → ℂ) huw; push_cast at huw_c
  have ha'u_c := congrArg (Int.cast : ℤ → ℂ) ha'u; push_cast at ha'u_c
  have hvc_c := congrArg (Int.cast : ℤ → ℂ) hv_col; push_cast at hvc_c
  have hden_σ' : UpperHalfPlane.denom σ' (τ z) =
      (u : ℂ) * ((p : ℂ) * (z : ℂ) + (q : ℂ)) := by
    rw [ModularGroup.denom_apply, show (σ' 1 0 : ℂ) = c' by simp [σ'],
      show (σ' 1 1 : ℂ) = d' by simp [σ'] ]
    change (c' : ℂ) * (((u : ℂ) * (z : ℂ) + (v : ℂ)) / (w : ℂ)) + (d' : ℂ) = _
    field_simp [hw_c]
    linear_combination (z : ℂ) * hc'u_c + hwc_c - ((p : ℂ) * (z : ℂ) + q) * huw_c
  have hsmul_σ' : σ' • τ z = frickeInv N hN (σ • z) := by
    ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_frickeInv, hsmul_σ_eq]
    have hden' : (c' : ℂ) * (τ z : ℂ) + (d' : ℂ) =
        (u : ℂ) * ((p : ℂ) * (z : ℂ) + (q : ℂ)) := by
      rw [← hden_σ', ModularGroup.denom_apply]; simp [σ']
    have hnum_eq : (a' : ℂ) * (τ z : ℂ) + (b' : ℂ) =
        -((r : ℂ) * (z : ℂ) + (s : ℂ)) / (w : ℂ) := by
      change (a' : ℂ) * (((u : ℂ) * (z : ℂ) + (v : ℂ)) / (w : ℂ)) + (b' : ℂ) = _
      field_simp [hw_c]; linear_combination (z : ℂ) * ha'u_c + hvc_c
    simp only [σ', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, eq_intCast, Complex.ofReal_intCast]
    rw [hden', hnum_eq, div_div,
      show (w : ℂ) * ((u : ℂ) * ((p : ℂ) * (z : ℂ) + (q : ℂ))) =
        (4 * (N : ℂ)) * ((p : ℂ) * (z : ℂ) + (q : ℂ)) by
          linear_combination ((p : ℂ) * (z : ℂ) + (q : ℂ)) * huw_c,
      mul_div_assoc', div_div_eq_mul_div, neg_one_mul]
  have hnm_4N : ‖(4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4)‖ =
      (4 * (N : ℝ)) ^ (-(k : ℝ) / 2 - 1 / 4) := by
    rw [norm_cpow_im_zero_fricke h4N_c (by simp), show (-(k : ℂ) / 2 - 1 / 4).re =
      -(k : ℝ) / 2 - 1 / 4 by simp,
      show (4 * (N : ℂ)) = ((4 * (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg h4N_r.le]
  have hnm_I : ‖(-I * ((σ • z : ℍ) : ℂ)) ^ (-(k : ℂ) - 1 / 2)‖ =
      (‖(p : ℂ) * (z : ℂ) + (q : ℂ)‖ / ‖(r : ℂ) * (z : ℂ) + (s : ℂ)‖) ^
        (-(k : ℝ) - 1 / 2) := by
    rw [norm_cpow_im_zero_fricke (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (σ • z).ne_zero)
      (by simp), show (-(k : ℂ) - 1 / 2).re = -(k : ℝ) - 1 / 2 by simp, norm_mul, norm_neg,
      Complex.norm_I, one_mul, hsmul_σ_eq, norm_div]
  have hnm_fac_σ : ‖((metaplecticOfSL σ).factor z) ^ (-(2 * (k : ℤ) + 1))‖ =
      ‖(r : ℂ) * (z : ℂ) + (s : ℂ)‖ ^ (-(k : ℝ) - 1 / 2) := by
    rw [norm_zpow, metaplecticOfSL_factor, norm_cpow_im_zero_fricke
      (UpperHalfPlane.denom_ne_zero σ z) (by simp), ← Real.rpow_intCast,
      ← Real.rpow_mul (norm_nonneg _), hden_σ_eq,
      show (1 / 2 : ℂ).re * ((-(2 * (k : ℤ) + 1) : ℤ) : ℝ) = -(k : ℝ) - 1 / 2 by
        simp; ring]
  have hnm_fac_σ' : ‖((metaplecticOfSL σ').factor (τ z)) ^ (-(2 * (k : ℤ) + 1))‖ =
      (u : ℝ) ^ (-(k : ℝ) - 1 / 2) *
        ‖(p : ℂ) * (z : ℂ) + (q : ℂ)‖ ^ (-(k : ℝ) - 1 / 2) := by
    rw [norm_zpow, metaplecticOfSL_factor, norm_cpow_im_zero_fricke
      (UpperHalfPlane.denom_ne_zero σ' (τ z)) (by simp), ← Real.rpow_intCast,
      ← Real.rpow_mul (norm_nonneg _), hden_σ', norm_mul,
      show ‖(u : ℂ)‖ = (u : ℝ) by
        rw [← Complex.ofReal_intCast, Complex.norm_of_nonneg hu_r.le],
      show (1 / 2 : ℂ).re * ((-(2 * (k : ℤ) + 1) : ℤ) : ℝ) = -(k : ℝ) - 1 / 2 by
        simp; ring,
      Real.mul_rpow hu_r.le (norm_nonneg _)]
  have hu_cancel : (u : ℝ) ^ ((k : ℝ) + 1 / 2) * (u : ℝ) ^ (-(k : ℝ) - 1 / 2) = 1 := by
    rw [← Real.rpow_add hu_r, show (k : ℝ) + 1 / 2 + (-(k : ℝ) - 1 / 2) = 0 by ring,
      Real.rpow_zero]
  have hrs_cancel :
      (‖(p : ℂ) * (z : ℂ) + (q : ℂ)‖ / ‖(r : ℂ) * (z : ℂ) + (s : ℂ)‖) ^
        (-(k : ℝ) - 1 / 2) * ‖(r : ℂ) * (z : ℂ) + (s : ℂ)‖ ^ (-(k : ℝ) - 1 / 2) =
      ‖(p : ℂ) * (z : ℂ) + (q : ℂ)‖ ^ (-(k : ℝ) - 1 / 2) := by
    rw [Real.div_rpow (norm_nonneg _) (norm_nonneg _), div_mul_cancel₀ _
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hrs_ne) _).ne']
  simp only [Function.comp_apply, halfSlash_def, metaplecticOfSL_mat, mapGL_smul_eq_fricke,
    frickeSlash_def, norm_mul]
  rw [hsmul_σ', hnm_fac_σ', hnm_4N, hnm_I, hnm_fac_σ,
    show C₀ = (4 * (N : ℝ)) ^ (-(k : ℝ) / 2 - 1 / 4) * (u : ℝ) ^ ((k : ℝ) + 1 / 2)
      from rfl]
  linear_combination ‖f (frickeInv N hN (σ • z))‖ *
    ((4 * (N : ℝ)) ^ (-(k : ℝ) / 2 - 1 / 4) *
      (‖(p : ℂ) * (z : ℂ) + (q : ℂ)‖ ^ (-(k : ℝ) - 1 / 2) * hu_cancel - hrs_cancel))

end HalfIntegralCuspForm

/-! ### 3. $\Gamma_0(4N)$-automorphy of `frickeSlash` for square $N$ and bundled `fricke` -/

private lemma jacobiTheta_two_mul_frickeInv_one (z : ℍ) :
    jacobiTheta (2 * ((frickeInv 1 le_rfl z : ℍ) : ℂ)) =
      (2 : ℂ) ^ (1 / 2 : ℂ) * (-I * (z : ℂ)) ^ (1 / 2 : ℂ) *
        jacobiTheta (2 * (z : ℂ)) := by
  let w : ℍ := ⟨2 * (z : ℂ), by simpa using mul_pos two_pos z.im_pos⟩
  have hS : 2 * ((frickeInv 1 le_rfl z : ℍ) : ℂ) = ((ModularGroup.S • w : ℍ) : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, coe_frickeInv]; simp [w]; ring
  rw [hS, jacobiTheta_S_smul w,
    show -I * (w : ℂ) = (2 : ℂ) * (-I * (z : ℂ)) by dsimp [w]; ring,
    mul_cpow_of_re_pos_fricke (by norm_num) (by simpa using z.im_pos), mul_assoc]

private lemma shimuraJ_frickeInv_one {γ₀ : SL(2, ℤ)}
    (hγ₀ : γ₀ ∈ CongruenceSubgroup.Gamma0 4) :
    let γ₀' : SL(2, ℤ) :=
      ⟨Matrix.of ![![γ₀ 1 1, -(γ₀ 1 0 / 4)], ![-4 * γ₀ 0 1, γ₀ 0 0] ], by
        have hc' : (4 : ℤ) * (γ₀ 1 0 / 4) = γ₀ 1 0 :=
          Int.mul_ediv_cancel' ((mem_gamma0_iff_fricke 4 γ₀).mp hγ₀)
        have hd := γ₀.det_coe; rw [Matrix.det_fin_two] at hd
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination hd - γ₀ 0 1 * hc'⟩
    ∀ z : ℍ, frickeInv 1 le_rfl (γ₀ • z) = γ₀' • frickeInv 1 le_rfl z ∧
      shimuraJ γ₀' (frickeInv 1 le_rfl z) * (-I * (z : ℂ)) ^ (1 / 2 : ℂ) =
        (-I * ((γ₀ • z : ℍ) : ℂ)) ^ (1 / 2 : ℂ) * shimuraJ γ₀ z := by
  intro γ₀'
  have hc' : (4 : ℤ) * (γ₀ 1 0 / 4) = γ₀ 1 0 :=
    Int.mul_ediv_cancel' ((mem_gamma0_iff_fricke 4 γ₀).mp hγ₀)
  have hγ₀' : γ₀' ∈ CongruenceSubgroup.Gamma0 4 :=
    (mem_gamma0_iff_fricke 4 γ₀').mpr ⟨-γ₀ 0 1, by simp [γ₀']⟩
  have hinv_smul (z : ℍ) :
      frickeInv 1 le_rfl (γ₀ • z) = γ₀' • frickeInv 1 le_rfl z := by
    ext
    have hden0 : (γ₀ 1 0 : ℂ) * (z : ℂ) + (γ₀ 1 1 : ℂ) ≠ 0 :=
      ModularGroup.denom_apply γ₀ z ▸ UpperHalfPlane.denom_ne_zero γ₀ z
    have hsmul0 : ((γ₀ • z : ℍ) : ℂ) =
        ((γ₀ 0 0 : ℂ) * (z : ℂ) + (γ₀ 0 1 : ℂ)) /
          ((γ₀ 1 0 : ℂ) * (z : ℂ) + (γ₀ 1 1 : ℂ)) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp
    have hnum0 : (γ₀ 0 0 : ℂ) * (z : ℂ) + (γ₀ 0 1 : ℂ) ≠ 0 := fun h0 ↦
      (γ₀ • z).ne_zero (by rw [hsmul0, h0, zero_div])
    have hc'_c := congrArg (Int.cast : ℤ → ℂ) hc'; push_cast at hc'_c
    rw [coe_frickeInv, hsmul0, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [γ₀', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, coe_frickeInv, eq_intCast]
    push_cast
    simp only [mul_one]
    have hden' : -(4 : ℂ) * (γ₀ 0 1 : ℂ) * (-1 / (4 * (z : ℂ))) + (γ₀ 0 0 : ℂ) =
        ((γ₀ 0 0 : ℂ) * (z : ℂ) + (γ₀ 0 1 : ℂ)) / (z : ℂ) := by
      field_simp [z.ne_zero]; ring
    rw [hden', mul_div_assoc', div_div_eq_mul_div, neg_one_mul, ← hc'_c]
    field_simp [z.ne_zero, hden0, hnum0]; ring
  let A : ℍ → ℂ := fun z ↦
    shimuraJ γ₀' (frickeInv 1 le_rfl z) * (-I * (z : ℂ)) ^ (1 / 2 : ℂ)
  let B : ℍ → ℂ := fun z ↦
    (-I * ((γ₀ • z : ℍ) : ℂ)) ^ (1 / 2 : ℂ) * shimuraJ γ₀ z
  let θ₂ : ℍ → ℂ := fun z ↦ jacobiTheta (2 * (z : ℂ))
  have hA : MDiff A := ((mdiff_shimuraJ γ₀').comp (mdiff_frickeInv le_rfl)).mul
    mdiff_neg_I_mul_cpow_half
  have hB : MDiff B :=
    (mdiff_neg_I_mul_cpow_half.comp (mdiff_sl_smul γ₀)).mul (mdiff_shimuraJ γ₀)
  have hθ₂_mdiff : MDiff θ₂ := by
    intro z; rw [UpperHalfPlane.mdifferentiableAt_iff]
    refine ((differentiableAt_jacobiTheta (by simpa using mul_pos two_pos z.im_pos)).comp (z : ℂ)
      (differentiableAt_id.const_mul 2)).congr_of_eventuallyEq ?_
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [θ₂, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have hθ₂_ne : θ₂ ≠ 0 := fun h0 ↦ thetaMulDiscriminant_apply_half_I_re_pos.ne' <| by
    have hz0 : θ₂ ⟨I / 2, by norm_num⟩ = 0 := congrFun h0 _
    simp [thetaMulDiscriminant_apply, θ₂] at hz0 ⊢; simp [hz0]
  have h2_ne : (2 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr two_ne_zero
  have hmul : (A - B) * θ₂ = 0 := by
    ext z; simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply, sub_mul, sub_eq_zero]
    have h1 : jacobiTheta (2 * ((frickeInv 1 le_rfl (γ₀ • z) : ℍ) : ℂ)) =
        (2 : ℂ) ^ (1 / 2 : ℂ) * (A z * θ₂ z) := by
      rw [hinv_smul z, jacobiTheta_two_mul_slash hγ₀' (frickeInv 1 le_rfl z),
        jacobiTheta_two_mul_frickeInv_one z]; dsimp [A, θ₂]; ring
    have h2 : jacobiTheta (2 * ((frickeInv 1 le_rfl (γ₀ • z) : ℍ) : ℂ)) =
        (2 : ℂ) ^ (1 / 2 : ℂ) * (B z * θ₂ z) := by
      rw [jacobiTheta_two_mul_frickeInv_one (γ₀ • z), jacobiTheta_two_mul_slash hγ₀ z]
      dsimp [B, θ₂]; ring
    exact mul_left_cancel₀ h2_ne (h1.symm.trans h2)
  have hAB : A - B = 0 :=
    ((UpperHalfPlane.mul_eq_zero_iff (hA.sub hB) hθ₂_mdiff).mp hmul).resolve_right hθ₂_ne
  exact fun z ↦ ⟨hinv_smul z, sub_eq_zero.mp (congrFun hAB z)⟩

namespace HalfIntegralCuspForm

/-- When $N \ge 1$ is a perfect square, $f \mid W_{4N}$ transforms with weight $k + 1/2$ under
$\Gamma_0(4N)$. -/
theorem frickeSlash_slash_eq {N k : ℕ} (hN : 1 ≤ N) (hsq : IsSquare N)
    (f : HalfIntegralCuspForm N k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * N))
    (z : ℍ) : frickeSlash N k hN f (γ • z) = shimuraJ γ z ^ (2 * k + 1) *
      frickeSlash N k hN f z := by
  obtain ⟨m, hm⟩ := hsq
  have hm0 : (m : ℤ) ≠ 0 := fun h0 ↦ by have := Int.ofNat_eq_zero.mp h0; subst this; omega
  obtain ⟨c', hc'_dvd⟩ := (mem_gamma0_iff_fricke (4 * N) γ).mp hγ
  have hc' : (4 : ℤ) * (N : ℤ) * c' = γ 1 0 := by push_cast at hc'_dvd; linarith
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.det_coe; rwa [Matrix.det_fin_two] at h
  let γ₀ : SL(2, ℤ) := ⟨Matrix.of ![![γ 0 0, (N : ℤ) * γ 0 1], ![4 * c', γ 1 1] ], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination hdet - γ 0 1 * hc'⟩
  have hγ₀ : γ₀ ∈ CongruenceSubgroup.Gamma0 4 :=
    (mem_gamma0_iff_fricke 4 γ₀).mpr ⟨c', by simp [γ₀]⟩
  have hc'_div : γ₀ 1 0 / 4 = c' := Int.mul_ediv_cancel_left c' (by norm_num)
  let γ' : SL(2, ℤ) := ⟨Matrix.of ![![γ 1 1, -c'], ![-4 * (N : ℤ) * γ 0 1, γ 0 0] ], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination hdet - γ 0 1 * hc'⟩
  have hγ' : γ' ∈ CongruenceSubgroup.Gamma0 (4 * N) :=
    (mem_gamma0_iff_fricke (4 * N) γ').mpr ⟨-γ 0 1, by simp [γ']⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := pos_of_one_le_fricke hN
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let scaleN : ℍ → ℍ := fun w ↦ ⟨(N : ℂ) * (w : ℂ), by
    rw [show ((N : ℂ) * (w : ℂ)).im = (N : ℝ) * w.im by simp [Complex.mul_im] ]
    exact mul_pos hN_pos w.im_pos⟩
  have hinv_scale (w : ℍ) : frickeInv 1 le_rfl (scaleN w) = frickeInv N hN w := by
    ext; simp [scaleN, coe_frickeInv]; ring
  have hγ₀_smul : γ₀ • scaleN z = scaleN (γ • z) := by
    ext
    have hden0 : (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) ≠ 0 :=
      ModularGroup.denom_apply γ z ▸ UpperHalfPlane.denom_ne_zero γ z
    have hc'_c := congrArg (Int.cast : ℤ → ℂ) hc'; push_cast at hc'_c
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, show (scaleN (γ • z) : ℂ) =
      (N : ℂ) * ((γ • z : ℍ) : ℂ) from rfl, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [γ₀, scaleN, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, eq_intCast]
    push_cast
    rw [show (4 : ℂ) * (c' : ℂ) * ((N : ℂ) * (z : ℂ)) + (γ 1 1 : ℂ) =
      (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) by linear_combination (z : ℂ) * hc'_c]
    field_simp [hden0]
  have hJ_eq : shimuraJ γ₀ (scaleN z) = shimuraJ γ z := by
    have hcop : (m : ℤ).gcd (γ 1 1) = 1 := Int.isCoprime_iff_gcd_eq_one.mp
      ⟨-4 * γ 0 1 * c' * (m : ℤ), γ 0 0, by
        have hm_z : (N : ℤ) = (m : ℤ) ^ 2 := by rw [hm]; push_cast; ring
        linear_combination hdet - γ 0 1 * hc' + 4 * γ 0 1 * c' * hm_z⟩
    have hkr : TauCeti.kroneckerSym (γ 1 0) (γ 1 1) = TauCeti.kroneckerSym (4 * c') (γ 1 1) := by
      rw [show γ 1 0 = (4 * c') * (m : ℤ) ^ 2 by rw [← hc', hm]; push_cast; ring]
      exact TauCeti.kroneckerSym_mul_sq hm0 hcop
    have hc'_c := congrArg (Int.cast : ℤ → ℂ) hc'; push_cast at hc'_c
    have hden : UpperHalfPlane.denom γ₀ (scaleN z) = UpperHalfPlane.denom γ z := by
      rw [ModularGroup.denom_apply, ModularGroup.denom_apply]
      simp only [γ₀, scaleN, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Int.cast_mul, Int.cast_ofNat]
      linear_combination (z : ℂ) * hc'_c
    rw [shimuraJ_def, shimuraJ_def, hden, show γ₀ 1 0 = 4 * c' from rfl,
      show γ₀ 1 1 = γ 1 1 from rfl, hkr]
  obtain ⟨hinv1, hstep1⟩ := shimuraJ_frickeInv_one hγ₀ (scaleN z)
  have hγ'_eq : (⟨Matrix.of ![![γ₀ 1 1, -(γ₀ 1 0 / 4)], ![-4 * γ₀ 0 1, γ₀ 0 0] ], by
      have hdiv : 4 * c' / 4 = c' := Int.mul_ediv_cancel_left c' (by norm_num)
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, γ₀, hdiv]
      linear_combination hdet - γ 0 1 * hc'⟩ : SL(2, ℤ)) = γ' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [γ₀, γ']; ring
  rw [hγ'_eq, hγ₀_smul, hinv_scale (γ • z), hinv_scale z] at hinv1
  rw [hγ'_eq, hinv_scale z, hγ₀_smul, hJ_eq] at hstep1
  have hscale_cpow (w : ℍ) : (-I * ((scaleN w : ℍ) : ℂ)) ^ (1 / 2 : ℂ) =
      (N : ℂ) ^ (1 / 2 : ℂ) * (-I * (w : ℂ)) ^ (1 / 2 : ℂ) := by
    change (-I * ((N : ℂ) * (w : ℂ))) ^ (1 / 2 : ℂ) = _
    rw [show -I * ((N : ℂ) * (w : ℂ)) = (N : ℂ) * (-I * (w : ℂ)) by ring,
      mul_cpow_of_re_pos_fricke (by simpa using hN_pos) (by simpa using w.im_pos)]
  rw [hscale_cpow z, hscale_cpow (γ • z)] at hstep1
  have hN_half_ne : (N : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hN_c0
  have hpow := congrArg (· ^ (2 * k + 1))
    (mul_left_cancel₀ hN_half_ne (by linear_combination hstep1 :
      (N : ℂ) ^ (1 / 2 : ℂ) *
          (shimuraJ γ' (frickeInv N hN z) * (-I * (z : ℂ)) ^ (1 / 2 : ℂ)) =
        (N : ℂ) ^ (1 / 2 : ℂ) *
          ((-I * ((γ • z : ℍ) : ℂ)) ^ (1 / 2 : ℂ) * shimuraJ γ z)))
  rw [mul_pow, mul_pow, cpow_half_pow_two_mul_add_one (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    z.ne_zero) k, cpow_half_pow_two_mul_add_one (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (γ • z).ne_zero) k] at hpow
  have hexp_ne : ((k : ℂ) + 1 / 2) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hne_z := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero hexp_ne).mpr
    (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) z.ne_zero)
  have hne_γz := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero hexp_ne).mpr
    (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (γ • z).ne_zero)
  have hneg_exp (u : ℂ) : u ^ (-(k : ℂ) - 1 / 2) = (u ^ ((k : ℂ) + 1 / 2))⁻¹ := by
    rw [show -(k : ℂ) - 1 / 2 = -((k : ℂ) + 1 / 2) by ring, Complex.cpow_neg]
  have hinv_pow :
      ((-I * ((γ • z : ℍ) : ℂ)) ^ ((k : ℂ) + 1 / 2))⁻¹ *
          shimuraJ γ' (frickeInv N hN z) ^ (2 * k + 1) =
        shimuraJ γ z ^ (2 * k + 1) * ((-I * (z : ℂ)) ^ ((k : ℂ) + 1 / 2))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hne_z, mul_assoc, inv_mul_eq_iff_eq_mul₀ hne_γz]
    exact hpow
  rw [frickeSlash_def, frickeSlash_def, hinv1, f.slash_eq hγ' (frickeInv N hN z), hneg_exp,
    hneg_exp]
  linear_combination (4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) * f (frickeInv N hN z) * hinv_pow

/-- **Bundled Fricke involution** $W_{4N} : S_{k+1/2}(\Gamma_0(4N)) \to_{\mathbb{C}}
S_{k+1/2}(\Gamma_0(4N))$ when $N \ge 1$ is a perfect square. -/
@[expose] noncomputable def fricke {N k : ℕ} (hN : 1 ≤ N) (hsq : IsSquare N) :
    HalfIntegralCuspForm N k →ₗ[ℂ] HalfIntegralCuspForm N k where
  toFun f := ⟨frickeSlash N k hN f, mdiff_frickeSlash hN f.holo,
    fun _ hγ z ↦ f.frickeSlash_slash_eq hN hsq hγ z, f.frickeSlash_zero_at_cusps hN⟩
  map_add' f g := by ext z; exact congrFun (frickeSlash_add N k hN f g) z
  map_smul' c f := by ext z; exact congrFun (frickeSlash_smul N k hN c f) z

/-- Definitional equation for `HalfIntegralCuspForm.fricke` evaluated at `z : ℍ`. -/
lemma fricke_def {N k : ℕ} (hN : 1 ≤ N) (hsq : IsSquare N) (f : HalfIntegralCuspForm N k)
    (z : ℍ) : f.fricke hN hsq z = frickeSlash N k hN f z := rfl

/-- Coercion of `f.fricke hN hsq` to `ℍ → ℂ` is `frickeSlash N k hN f`. -/
@[simp] lemma coe_fricke {N k : ℕ} (hN : 1 ≤ N) (hsq : IsSquare N)
    (f : HalfIntegralCuspForm N k) : ((f.fricke hN hsq : HalfIntegralCuspForm N k) : ℍ → ℂ) =
      frickeSlash N k hN f := rfl

/-- Pointwise evaluation of `f.fricke hN hsq` at `z : ℍ`. -/
@[simp, grind =] lemma fricke_apply {N k : ℕ} (hN : 1 ≤ N) (hsq : IsSquare N)
    (f : HalfIntegralCuspForm N k) (z : ℍ) : f.fricke hN hsq z = frickeSlash N k hN f z := rfl

/-- **Involution property** of `HalfIntegralCuspForm.fricke`: $(f \mid W_{4N}) \mid W_{4N} = f$. -/
@[simp, grind =] theorem fricke_fricke {N k : ℕ} (hN : 1 ≤ N) (hsq : IsSquare N)
    (f : HalfIntegralCuspForm N k) : (f.fricke hN hsq).fricke hN hsq = f := by
  ext z; simp [fricke_apply, frickeSlash_frickeSlash]

/-- Linear-map composition form of `fricke_fricke`: `fricke ∘ₗ fricke = id`. -/
@[simp] theorem fricke_comp_fricke {N k : ℕ} (hN : 1 ≤ N) (hsq : IsSquare N) :
    (fricke (k := k) hN hsq).comp (fricke hN hsq) = LinearMap.id := by ext f z; simp

/-- `HalfIntegralCuspForm.fricke` is an involution on `HalfIntegralCuspForm N k`. -/
theorem fricke_involutive {N k : ℕ} (hN : 1 ≤ N) (hsq : IsSquare N) :
    Function.Involutive (fricke (k := k) hN hsq) := fricke_fricke hN hsq

/-- Bundled $\mathbb{C}$-linear equivalence induced by the Fricke involution ($N \ge 1$ square). -/
@[expose] noncomputable def frickeLinearEquiv {N k : ℕ} (hN : 1 ≤ N) (hsq : IsSquare N) :
    HalfIntegralCuspForm N k ≃ₗ[ℂ] HalfIntegralCuspForm N k :=
  LinearEquiv.ofInvolutive (fricke hN hsq) (fricke_involutive hN hsq)

/-- Evaluation of `frickeLinearEquiv` agrees with `fricke`. -/
@[simp, grind =] lemma frickeLinearEquiv_apply {N k : ℕ} (hN : 1 ≤ N) (hsq : IsSquare N)
    (f : HalfIntegralCuspForm N k) : frickeLinearEquiv hN hsq f = f.fricke hN hsq := rfl

/-- `frickeLinearEquiv` is equal to its own inverse. -/
@[simp, grind =] lemma frickeLinearEquiv_symm {N k : ℕ} (hN : 1 ≤ N) (hsq : IsSquare N) :
    (frickeLinearEquiv (k := k) hN hsq).symm = frickeLinearEquiv hN hsq := by ext f z; rfl

end HalfIntegralCuspForm

/-- When $N \ge 1$ is square, `frickeCompletedL hN f = halfIntegralCompletedL hN (f.fricke ...)`. -/
@[simp, grind =] theorem frickeCompletedL_eq_halfIntegralCompletedL_fricke {N k : ℕ}
    (hN : 1 ≤ N) (hsq : IsSquare N) (f : HalfIntegralCuspForm N k) :
    frickeCompletedL hN f = halfIntegralCompletedL hN (f.fricke hN hsq) :=
  frickeCompletedL_eq_of_coe_eq hN fun _ ↦ rfl

/-- **Hecke functional equation** for $f \in S_{k+1/2}(\Gamma_0(4N))$ ($N \ge 1$ square):
$\Lambda(s, f) = \Lambda(k + 1/2 - s, f \mid W_{4N})$. -/
theorem halfIntegralCompletedL_functional_eq {N k : ℕ} (hN : 1 ≤ N) (hsq : IsSquare N)
    (f : HalfIntegralCuspForm N k) (s : ℂ) : halfIntegralCompletedL hN f s =
      halfIntegralCompletedL hN (f.fricke hN hsq) ((k : ℂ) + 1 / 2 - s) :=
  halfIntegralCompletedL_functional_eq_of_frickeSlash hN (fun _ ↦ rfl) s

/-! ### 4. Preservation of real and purely imaginary Fourier coefficients -/

namespace HalfIntegralCuspForm

private lemma conj_apply_uhpNegConj_of_coeff_im_eq_zero {N k : ℕ} {f : HalfIntegralCuspForm N k}
    (hf : ∀ n : ℕ, (f.coeff n).im = 0) (w : ℍ) :
    starRingEnd ℂ (f (uhpNegConj w)) = f w := by
  have hs0 := Complex.conjCLE.hasSum'.mpr (f.hasSum_qExpansion (uhpNegConj w))
  simp only [Complex.conjCLE_apply] at hs0
  refine (hs0.congr_fun fun n ↦ ?_).unique (f.hasSum_qExpansion w)
  rw [map_mul, map_pow, conj_qParam_one_uhpNegConj, Complex.conj_eq_iff_im.mpr (hf n)]

private lemma conj_frickeSlash_uhpNegConj {N k : ℕ} (hN : 1 ≤ N) (g : ℍ → ℂ) (z : ℍ) :
    starRingEnd ℂ (frickeSlash N k hN g (uhpNegConj z)) =
      (4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) * (-I * (z : ℂ)) ^ (-(k : ℂ) - 1 / 2) *
        starRingEnd ℂ (g (uhpNegConj (frickeInv N hN z))) := by
  have h4N_pos : (0 : ℝ) < 4 * (N : ℝ) := mul_pos (by positivity) (pos_of_one_le_fricke hN)
  have h4N_conj : starRingEnd ℂ ((4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4)) =
      (4 * (N : ℂ)) ^ (-(k : ℂ) / 2 - 1 / 4) := by
    rw [show (4 * (N : ℂ)) = ((4 * (N : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      show -(k : ℂ) / 2 - 1 / 4 = ((-(k : ℝ) / 2 - 1 / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow h4N_pos.le, Complex.conj_ofReal]
  have hIz_conj : starRingEnd ℂ ((-I * ((uhpNegConj z : ℍ) : ℂ)) ^ (-(k : ℂ) - 1 / 2)) =
      (-I * (z : ℂ)) ^ (-(k : ℂ) - 1 / 2) := by
    rw [show -I * ((uhpNegConj z : ℍ) : ℂ) = starRingEnd ℂ (-I * (z : ℂ)) by
      change -I * -starRingEnd ℂ (z : ℂ) = _; simp,
      show -(k : ℂ) - 1 / 2 = ((-(k : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact conj_conj_cpow_ofReal_of_re_pos (by simpa using z.im_pos) (-(k : ℝ) - 1 / 2)
  rw [frickeSlash_def, map_mul, map_mul, h4N_conj, hIz_conj, frickeInv_uhpNegConj]

/-- If all Fourier coefficients of $f$ are real (`im = 0`), so are those of $f \mid W_{4N}$. -/
theorem frickeSlash_qExpansion_coeff_im_eq_zero {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) (hf : ∀ n : ℕ, (f.coeff n).im = 0) (n : ℕ) :
    ((UpperHalfPlane.qExpansion 1 (frickeSlash N k hN f)).coeff n).im = 0 := by
  let gC : C(ℍ, ℂ) :=
    ⟨frickeSlash N k hN f, (mdiff_frickeSlash (k := k) hN f.holo).continuous⟩
  refine Complex.conj_eq_iff_im.mp ?_
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 gC) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
      (UpperHalfPlane.periodic_comp_ofComplex (f.frickeSlash_periodic_one hN))
      (mdiff_frickeSlash (k := k) hN f.holo)
      (f.frickeSlash_zero_at_imInfty hN).isBoundedAtImInfty
  refine UpperHalfPlane.qExpansion_coeff_unique gC
    (c := fun m ↦ starRingEnd ℂ ((UpperHalfPlane.qExpansion 1 gC).coeff m))
    one_pos han (fun z ↦ ?_) n
  have hs0 := Complex.conjCLE.hasSum'.mpr (f.hasSum_frickeSlash_qExpansion hN (uhpNegConj z))
  simp only [Complex.conjCLE_apply] at hs0
  have hg_conj : starRingEnd ℂ (frickeSlash N k hN f (uhpNegConj z)) =
      frickeSlash N k hN f z := by
    rw [conj_frickeSlash_uhpNegConj hN f z,
      conj_apply_uhpNegConj_of_coeff_im_eq_zero hf (frickeInv N hN z), ← frickeSlash_def]
  rw [hg_conj] at hs0
  exact hs0.congr_fun fun m ↦ by simp [gC, smul_eq_mul, conj_qParam_one_uhpNegConj]

/-- If all Fourier coefficients of $f$ are purely imaginary (`re = 0`), so are those of
$f \mid W_{4N}$. -/
theorem frickeSlash_qExpansion_coeff_re_eq_zero {N k : ℕ} (hN : 1 ≤ N)
    (f : HalfIntegralCuspForm N k) (hf : ∀ n : ℕ, (f.coeff n).re = 0) (n : ℕ) :
    ((UpperHalfPlane.qExpansion 1 (frickeSlash N k hN f)).coeff n).re = 0 := by
  have h := frickeSlash_qExpansion_coeff_im_eq_zero hN ((-I) • f)
    (fun m ↦ by rw [coeff_smul]; simp [hf m]) n
  have han := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (UpperHalfPlane.periodic_comp_ofComplex (f.frickeSlash_periodic_one hN))
    (mdiff_frickeSlash (k := k) hN f.holo) (f.frickeSlash_zero_at_imInfty hN).isBoundedAtImInfty
  rw [coe_smul, frickeSlash_smul, UpperHalfPlane.qExpansion_smul han (-I), PowerSeries.coeff_smul,
    smul_eq_mul] at h
  simpa using h

/-- Bundled Fricke involution preserves real Fourier coefficients (`im = 0`). -/
theorem fricke_coeff_im_eq_zero {N k : ℕ} (hN : 1 ≤ N) (hsq : IsSquare N)
    (f : HalfIntegralCuspForm N k) (hf : ∀ n : ℕ, (f.coeff n).im = 0) (n : ℕ) :
    ((f.fricke hN hsq).coeff n).im = 0 := by
  rw [coeff_def, coe_fricke]; exact frickeSlash_qExpansion_coeff_im_eq_zero hN f hf n

/-- Bundled Fricke involution preserves purely imaginary Fourier coefficients (`re = 0`). -/
theorem fricke_coeff_re_eq_zero {N k : ℕ} (hN : 1 ≤ N) (hsq : IsSquare N)
    (f : HalfIntegralCuspForm N k) (hf : ∀ n : ℕ, (f.coeff n).re = 0) (n : ℕ) :
    ((f.fricke hN hsq).coeff n).re = 0 := by
  rw [coeff_def, coe_fricke]; exact frickeSlash_qExpansion_coeff_re_eq_zero hN f hf n

end HalfIntegralCuspForm

/-! ### 5. Explicit Fricke image of $\theta(2z)\Delta(z)$ and nonzero $\pm 1$-eigenforms -/

/-- Explicit formula $(\theta(2\,\cdot)\Delta \mid W_4)(z) = 4096\,\theta(2z)\,\Delta(4z)$. -/
theorem thetaMulDiscriminant_fricke_apply {hN : 1 ≤ 1} {hsq : IsSquare (1 : ℕ)} (z : ℍ) :
    thetaMulDiscriminant.fricke hN hsq z = 4096 * jacobiTheta (2 * (z : ℂ)) *
      CuspForm.discriminant ⟨4 * (z : ℂ), by
        simpa [Complex.mul_im] using mul_pos (by positivity : (0 : ℝ) < 4) z.im_pos⟩ := by
  let z₄ : ℍ := ⟨4 * (z : ℂ), by
    simpa [Complex.mul_im] using mul_pos (by positivity : (0 : ℝ) < 4) z.im_pos⟩
  have hinv_eq : frickeInv 1 hN z = ModularGroup.S • z₄ := by
    ext; rw [UpperHalfPlane.modular_S_smul, coe_frickeInv]; simp [z₄, neg_div, one_div]
  have hΔ_S : ModularForm.discriminant (frickeInv 1 hN z) =
      (4 : ℂ) ^ (12 : ℕ) * (-I * (z : ℂ)) ^ (12 : ℕ) * CuspForm.discriminant z₄ := by
    rw [← CuspForm.coe_discriminant]
    have hs := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant
      (Set.mem_range_self ModularGroup.S) z₄
    rw [mapGL_smul_eq_fricke, denom_mapGL_eq_fricke] at hs
    have hden : UpperHalfPlane.denom ModularGroup.S z₄ = 4 * (z : ℂ) := by
      rw [ModularGroup.denom_apply, show ModularGroup.S 1 0 = 1 from rfl,
        show ModularGroup.S 1 1 = 0 from rfl]; simp [z₄]
    have hpow12 : (4 * (z : ℂ)) ^ (12 : ℤ) =
        (4 : ℂ) ^ (12 : ℕ) * (-I * (z : ℂ)) ^ (12 : ℕ) := by
      norm_cast
      rw [mul_pow, mul_pow, show (-I : ℂ) ^ (12 : ℕ) = ((I ^ 2) ^ 6 : ℂ) by ring,
        Complex.I_sq]
      norm_num
    rw [hinv_eq, hs, hden, hpow12, mul_assoc]
  have hu0 : -I * (z : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) z.ne_zero
  have hu_pow : (-I * (z : ℂ)) ^ (-(12 : ℂ) - 1 / 2) * (-I * (z : ℂ)) ^ (1 / 2 : ℂ) *
      (-I * (z : ℂ)) ^ (12 : ℕ) = 1 := by
    rw [← Complex.cpow_natCast (-I * (z : ℂ)) 12, ← Complex.cpow_add _ _ hu0,
      ← Complex.cpow_add _ _ hu0]; norm_num
  have hconst_r : (4 : ℝ) ^ (-(12 : ℝ) / 2 - 1 / 4) * (2 : ℝ) ^ (1 / 2 : ℝ) *
      (4 : ℝ) ^ (12 : ℕ) = 4096 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [show (4 : ℝ) ^ (-(12 : ℝ) / 2 - 1 / 4) = (2 : ℝ) ^ (-25 / 2 : ℝ) by
        rw [h4, ← Real.rpow_mul zero_le_two]; congr 1; norm_num,
      show (4 : ℝ) ^ (12 : ℕ) = (2 : ℝ) ^ (24 : ℝ) by
        rw [← Real.rpow_natCast (4 : ℝ) 12, h4, ← Real.rpow_mul zero_le_two]
        congr 1; norm_num,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      show (-25 / 2 : ℝ) + 1 / 2 + 24 = (12 : ℕ) by push_cast; norm_num, Real.rpow_natCast]
    norm_num
  have hconst : (4 * ((1 : ℕ) : ℂ)) ^ (-((12 : ℕ) : ℂ) / 2 - 1 / 4) *
      (2 : ℂ) ^ (1 / 2 : ℂ) * (4 : ℂ) ^ (12 : ℕ) = 4096 := by
    have hc := congrArg (Complex.ofReal : ℝ → ℂ) hconst_r
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_cpow zero_le_two, Complex.ofReal_pow] at hc
    simpa [Nat.cast_one, mul_one] using hc
  rw [HalfIntegralCuspForm.fricke_apply, frickeSlash_def, thetaMulDiscriminant_apply,
    show frickeInv 1 hN z = frickeInv 1 le_rfl z from rfl, jacobiTheta_two_mul_frickeInv_one z,
    ← show frickeInv 1 hN z = frickeInv 1 le_rfl z from rfl, hΔ_S]
  calc _ = ((4 * ((1 : ℕ) : ℂ)) ^ (-((12 : ℕ) : ℂ) / 2 - 1 / 4) *
          (2 : ℂ) ^ (1 / 2 : ℂ) * (4 : ℂ) ^ (12 : ℕ)) *
          ((-I * (z : ℂ)) ^ (-(12 : ℂ) - 1 / 2) * (-I * (z : ℂ)) ^ (1 / 2 : ℂ) *
          (-I * (z : ℂ)) ^ (12 : ℕ)) *
          jacobiTheta (2 * (z : ℂ)) * CuspForm.discriminant z₄ := by push_cast; ring
    _ = 4096 * jacobiTheta (2 * (z : ℂ)) * CuspForm.discriminant z₄ := by
        rw [hconst, hu_pow, mul_one]

/-- The first Fourier coefficient of `thetaMulDiscriminant.fricke` vanishes. -/
@[simp, grind =] theorem thetaMulDiscriminant_fricke_coeff_one {hN : 1 ≤ 1}
    {hsq : IsSquare (1 : ℕ)} : (thetaMulDiscriminant.fricke hN hsq).coeff 1 = 0 := by
  let fθ' : ℍ → ℂ := fun z ↦ 4096 * jacobiTheta (2 * (z : ℂ))
  let scale₄ : ℍ → ℍ := fun z ↦ ⟨4 * (z : ℂ), by
    simpa [Complex.mul_im] using mul_pos (by positivity : (0 : ℝ) < 4) z.im_pos⟩
  let f₄ : ℍ → ℂ := fun z ↦ CuspForm.discriminant (scale₄ z)
  have hΔ_vadd1 (w : ℍ) :
      CuspForm.discriminant ((1 : ℝ) +ᵥ w) = CuspForm.discriminant w := by
    have h := congrFun ModularForm.discriminant_T_invariant w
    have hT : UpperHalfPlane.denom ModularGroup.T w = 1 := by
      rw [ModularGroup.denom_apply, show ModularGroup.T 1 0 = 0 from rfl,
        show ModularGroup.T 1 1 = 1 from rfl]; simp
    rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul] at h; simpa [hT] using h
  have hΔ_per : Function.Periodic (⇑CuspForm.discriminant ∘ UpperHalfPlane.ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex hΔ_vadd1
  have hf₄_per : Function.Periodic (f₄ ∘ UpperHalfPlane.ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
      have hw4 : scale₄ ((1 : ℝ) +ᵥ z) =
          (1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ scale₄ z))) := by
        ext; simp [scale₄, UpperHalfPlane.coe_vadd]; ring
      change CuspForm.discriminant (scale₄ ((1 : ℝ) +ᵥ z)) =
        CuspForm.discriminant (scale₄ z)
      rw [hw4, hΔ_vadd1, hΔ_vadd1, hΔ_vadd1, hΔ_vadd1]
  have hscale₄_hol : MDiff scale₄ := by
    let g₄ : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of ![![(4 : ℝ), 0], ![0, 1] ]) (by simp [Matrix.det_fin_two])
    have hg₄_pos : 0 < g₄.val.det := by simp [g₄, Matrix.det_fin_two]
    have heq : scale₄ = fun z : ℍ ↦ g₄ • z := by
      ext z; rw [UpperHalfPlane.coe_smul]
      have hσ : UpperHalfPlane.σ g₄ = ContinuousAlgEquiv.refl ℝ ℂ := by
        simp [UpperHalfPlane.σ, hg₄_pos]
      rw [hσ]; simp [g₄, scale₄, UpperHalfPlane.num, UpperHalfPlane.denom]
    rw [heq]; exact UpperHalfPlane.mdifferentiable_smul
      (by rwa [Matrix.GeneralLinearGroup.val_det_apply])
  have hf₄_hol : MDiff f₄ := CuspForm.discriminant.holo'.comp hscale₄_hol
  have hf₄_zero : UpperHalfPlane.IsZeroAtImInfty f₄ := by
    refine ModularForm.discriminant_isZeroAtImInfty.comp ?_
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
    rw [show (UpperHalfPlane.im ∘ scale₄) = fun z : ℍ ↦ 4 * z.im from by
      ext z; change (4 * (z : ℂ)).im = _; simp [Complex.mul_im] ]
    exact Tendsto.const_mul_atTop (by positivity) tendsto_comap
  have hf₄_an := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hf₄_per hf₄_hol
    hf₄_zero.isBoundedAtImInfty
  have hf₄_c0 : (UpperHalfPlane.qExpansion 1 f₄).coeff 0 = 0 := by
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos hf₄_an hf₄_per,
      hf₄_zero.valueAtInfty_eq_zero]
  let pow4 : ℂ → ℂ := fun q ↦ q ^ 4
  have hev_cusp : UpperHalfPlane.cuspFunction 1 f₄ =ᶠ[𝓝 0]
      UpperHalfPlane.cuspFunction 1 CuspForm.discriminant ∘ pow4 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [pow4, hf₄_zero.cuspFunction_apply_zero one_pos, CuspForm.coe_discriminant,
        ModularForm.discriminant_isZeroAtImInfty.cuspFunction_apply_zero one_pos]
    · have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0
      let τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
      have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q :=
        Function.Periodic.qParam_right_inv one_ne_zero hq0
      have hqτ₄ : Function.Periodic.qParam 1 ((scale₄ τ : ℍ) : ℂ) = pow4 q := by
        dsimp [pow4]; rw [← hqτ]
        simp only [scale₄, Function.Periodic.qParam, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      simp only [Function.comp_apply]
      rw [← hqτ, UpperHalfPlane.eq_cuspFunction τ one_ne_zero hf₄_per, hqτ, ← hqτ₄,
        UpperHalfPlane.eq_cuspFunction (scale₄ τ) one_ne_zero hΔ_per]
  have hf₄_c1 : (UpperHalfPlane.qExpansion 1 f₄).coeff 1 = 0 := by
    rw [UpperHalfPlane.qExpansion_coeff, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      iteratedDeriv_one, hev_cusp.deriv_eq]
    have hd0 : DifferentiableAt ℂ (UpperHalfPlane.cuspFunction 1 CuspForm.discriminant) 0 :=
      UpperHalfPlane.differentiableAt_cuspFunction one_pos hΔ_per CuspForm.discriminant.holo'
        ModularForm.discriminant_isZeroAtImInfty.isBoundedAtImInfty (by simp)
    have hd1 : HasDerivAt (UpperHalfPlane.cuspFunction 1 CuspForm.discriminant)
        (deriv (UpperHalfPlane.cuspFunction 1 CuspForm.discriminant) 0) (pow4 0) := by
      simpa [pow4] using hd0.hasDerivAt
    simpa using (hd1.comp (0 : ℂ) (hasDerivAt_pow 4 (0 : ℂ))).deriv
  have hfθ'_per : Function.Periodic (fθ' ∘ UpperHalfPlane.ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
      dsimp [fθ']; congr 1
      simpa [mul_add, mul_one, add_comm] using jacobiTheta_two_add (2 * (z : ℂ))
  have hfθ'_tend : Tendsto fθ' UpperHalfPlane.atImInfty (𝓝 (4096 * 1)) :=
    tendsto_const_nhds.mul <| TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp <|
      tendsto_comap_iff.mpr <| by
        simpa [UpperHalfPlane.atImInfty, Function.comp_def] using
          tendsto_comap.const_mul_atTop zero_lt_two
  have hfθ'_hol : MDiff fθ' := mdifferentiable_const.mul fun z ↦ by
    rw [UpperHalfPlane.mdifferentiableAt_iff]
    refine ((differentiableAt_jacobiTheta (by simpa using mul_pos two_pos z.im_pos)).comp (z : ℂ)
      (differentiableAt_id.const_mul 2)).congr_of_eventuallyEq ?_
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have hfθ'_an := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hfθ'_per hfθ'_hol
    (hfθ'_tend.isBigO_one ℝ)
  have hcoe_eq : ((thetaMulDiscriminant.fricke hN hsq : HalfIntegralCuspForm 1 12) : ℍ → ℂ) =
      fθ' * f₄ := funext thetaMulDiscriminant_fricke_apply
  rw [HalfIntegralCuspForm.coeff_def, hcoe_eq, UpperHalfPlane.qExpansion_mul hfθ'_an hf₄_an]
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, hf₄_c0, hf₄_c1]

/-- Explicit $+1$-eigenform $g_+ := g + g \mid W_4 \in S_{12+1/2}(\Gamma_0(4))$. -/
@[expose] noncomputable def thetaMulDiscriminantPlus : HalfIntegralCuspForm 1 12 :=
  thetaMulDiscriminant + thetaMulDiscriminant.fricke le_rfl IsSquare.one

/-- Explicit $-1$-eigenform $g_- := g - g \mid W_4 \in S_{12+1/2}(\Gamma_0(4))$. -/
@[expose] noncomputable def thetaMulDiscriminantMinus : HalfIntegralCuspForm 1 12 :=
  thetaMulDiscriminant - thetaMulDiscriminant.fricke le_rfl IsSquare.one

/-- Definitional equation for `thetaMulDiscriminantPlus`. -/
lemma thetaMulDiscriminantPlus_def : thetaMulDiscriminantPlus =
    thetaMulDiscriminant + thetaMulDiscriminant.fricke le_rfl IsSquare.one := rfl

/-- Definitional equation for `thetaMulDiscriminantMinus`. -/
lemma thetaMulDiscriminantMinus_def : thetaMulDiscriminantMinus =
    thetaMulDiscriminant - thetaMulDiscriminant.fricke le_rfl IsSquare.one := rfl

/-- Pointwise evaluation of `thetaMulDiscriminantPlus` at `z : ℍ`. -/
@[simp, grind =] lemma thetaMulDiscriminantPlus_apply (z : ℍ) :
    thetaMulDiscriminantPlus z = thetaMulDiscriminant z +
      4096 * jacobiTheta (2 * (z : ℂ)) * CuspForm.discriminant ⟨4 * (z : ℂ), by
        simpa [Complex.mul_im] using mul_pos (by positivity : (0 : ℝ) < 4) z.im_pos⟩ := by
  rw [thetaMulDiscriminantPlus_def, HalfIntegralCuspForm.add_apply,
    thetaMulDiscriminant_fricke_apply]

/-- Pointwise evaluation of `thetaMulDiscriminantMinus` at `z : ℍ`. -/
@[simp, grind =] lemma thetaMulDiscriminantMinus_apply (z : ℍ) :
    thetaMulDiscriminantMinus z = thetaMulDiscriminant z -
      4096 * jacobiTheta (2 * (z : ℂ)) * CuspForm.discriminant ⟨4 * (z : ℂ), by
        simpa [Complex.mul_im] using mul_pos (by positivity : (0 : ℝ) < 4) z.im_pos⟩ := by
  rw [thetaMulDiscriminantMinus_def, HalfIntegralCuspForm.sub_apply,
    thetaMulDiscriminant_fricke_apply]

/-- `thetaMulDiscriminantPlus` is a $+1$-eigenform of `HalfIntegralCuspForm.fricke`. -/
@[simp, grind =] theorem thetaMulDiscriminantPlus_fricke {hN : 1 ≤ 1} {hsq : IsSquare (1 : ℕ)} :
    thetaMulDiscriminantPlus.fricke hN hsq = thetaMulDiscriminantPlus := by
  obtain rfl : hN = le_rfl := Subsingleton.elim _ _
  obtain rfl : hsq = IsSquare.one := Subsingleton.elim _ _
  rw [thetaMulDiscriminantPlus_def, map_add, HalfIntegralCuspForm.fricke_fricke, add_comm]

/-- `thetaMulDiscriminantMinus` is a $-1$-eigenform of `HalfIntegralCuspForm.fricke`. -/
@[simp, grind =] theorem thetaMulDiscriminantMinus_fricke {hN : 1 ≤ 1}
    {hsq : IsSquare (1 : ℕ)} :
    thetaMulDiscriminantMinus.fricke hN hsq = -thetaMulDiscriminantMinus := by
  obtain rfl : hN = le_rfl := Subsingleton.elim _ _
  obtain rfl : hsq = IsSquare.one := Subsingleton.elim _ _
  rw [thetaMulDiscriminantMinus_def, map_sub, HalfIntegralCuspForm.fricke_fricke, neg_sub]

/-- Every Fourier coefficient of `thetaMulDiscriminantPlus` is real (`im = 0`). -/
theorem thetaMulDiscriminantPlus_coeff_im (n : ℕ) :
    (thetaMulDiscriminantPlus.coeff n).im = 0 := by
  rw [thetaMulDiscriminantPlus_def, HalfIntegralCuspForm.coeff_add, Complex.add_im,
    thetaMulDiscriminant_coeff_im, HalfIntegralCuspForm.fricke_coeff_im_eq_zero le_rfl IsSquare.one
      thetaMulDiscriminant thetaMulDiscriminant_coeff_im, add_zero]

/-- Every Fourier coefficient of `thetaMulDiscriminantMinus` is real (`im = 0`). -/
theorem thetaMulDiscriminantMinus_coeff_im (n : ℕ) :
    (thetaMulDiscriminantMinus.coeff n).im = 0 := by
  rw [thetaMulDiscriminantMinus_def, HalfIntegralCuspForm.coeff_sub, Complex.sub_im,
    thetaMulDiscriminant_coeff_im, HalfIntegralCuspForm.fricke_coeff_im_eq_zero le_rfl IsSquare.one
      thetaMulDiscriminant thetaMulDiscriminant_coeff_im, sub_zero]

/-- The leading Fourier coefficient of `thetaMulDiscriminantPlus` is `1`. -/
@[simp, grind =] theorem thetaMulDiscriminantPlus_coeff_one :
    thetaMulDiscriminantPlus.coeff 1 = 1 := by
  rw [thetaMulDiscriminantPlus_def, HalfIntegralCuspForm.coeff_add, thetaMulDiscriminant_coeff_one,
    thetaMulDiscriminant_fricke_coeff_one, add_zero]

/-- The leading Fourier coefficient of `thetaMulDiscriminantMinus` is `1`. -/
@[simp, grind =] theorem thetaMulDiscriminantMinus_coeff_one :
    thetaMulDiscriminantMinus.coeff 1 = 1 := by
  rw [thetaMulDiscriminantMinus_def, HalfIntegralCuspForm.coeff_sub, thetaMulDiscriminant_coeff_one,
    thetaMulDiscriminant_fricke_coeff_one, sub_zero]

/-- `thetaMulDiscriminantPlus` is nonzero in `HalfIntegralCuspForm 1 12`. -/
theorem thetaMulDiscriminantPlus_ne_zero : thetaMulDiscriminantPlus ≠ 0 := fun h ↦ by
  have := congrArg (fun f : HalfIntegralCuspForm 1 12 ↦ f.coeff 1) h
  simp [thetaMulDiscriminantPlus_coeff_one] at this

/-- `thetaMulDiscriminantMinus` is nonzero in `HalfIntegralCuspForm 1 12`. -/
theorem thetaMulDiscriminantMinus_ne_zero : thetaMulDiscriminantMinus ≠ 0 := fun h ↦ by
  have := congrArg (fun f : HalfIntegralCuspForm 1 12 ↦ f.coeff 1) h
  simp [thetaMulDiscriminantMinus_coeff_one] at this

/-- Self-dual functional equation of $\Lambda(s, g_+)$. -/
theorem halfIntegralCompletedL_thetaMulDiscriminantPlus {hN : 1 ≤ 1} (s : ℂ) :
    halfIntegralCompletedL hN thetaMulDiscriminantPlus s =
      halfIntegralCompletedL hN thetaMulDiscriminantPlus (12 + 1 / 2 - s) := by
  simpa using halfIntegralCompletedL_functional_eq hN IsSquare.one thetaMulDiscriminantPlus s

/-- Anti-self-dual functional equation of $\Lambda(s, g_-)$. -/
theorem halfIntegralCompletedL_thetaMulDiscriminantMinus {hN : 1 ≤ 1} (s : ℂ) :
    halfIntegralCompletedL hN thetaMulDiscriminantMinus s =
      -halfIntegralCompletedL hN thetaMulDiscriminantMinus (12 + 1 / 2 - s) := by
  simpa using halfIntegralCompletedL_functional_eq hN IsSquare.one thetaMulDiscriminantMinus s

end PaperLib.HalfIntegralModular

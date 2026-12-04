module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelZeros
public import PaperLib.Geometry.StrebelDessinModuli.StrebelWalk

import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strebel Critical Graph as a Finite Metric Graph

Constructs the canonical finite metric graph `StrebelAtlas.strebelMetricGraph : MetricGraph` on
the zero set `D.zeroSet` of a Strebel quadratic differential on `OnePoint ℂ`:
- `StrebelDart`, `dartDelta`, `dartLen`, `dartArc`, `dartRev`, `strebelMetricGraph`: oriented
  darts, fixed-point-free dart reversal involution, and induced `MetricGraph`.
- `outDart`, `existsUnique_outDart`, `dartArc_outDart_eq_ray`, `rho_le_dartLen_outDart`:
  bijection between sectors of a `CriticalChart` at a zero and outgoing darts.
- `dartRev_ne_nextDart` and `exists_boundaryWalk`: cyclically reduced closed boundary walk of
  exact length `L p` around every pole `p ∈ P` when `3 ≤ P.card`.
-/

@[expose] public noncomputable section

open Complex Metric Set Filter Topology Function OnePoint
open scoped Real

namespace TauCeti.RiemannSurface

/-! ### 1. Oriented Darts, Arc Lengths, and Reversal Involution -/

/-- An oriented dart of the Strebel critical graph: a pole `p ∈ P` together with a starting
boundary zero `u ∈ D.boundaryZeros p`. -/
abbrev StrebelDart {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) : Type :=
  Σ p : P, {u : ℂ // u ∈ D.boundaryZeros p}

/-- `StrebelDart D` is finite. -/
theorem finite_strebelDart {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) : Finite (StrebelDart D) := by
  let _ : ∀ p : P, Finite {u : ℂ // u ∈ D.boundaryZeros p} :=
    fun p ↦ (D.finite_boundaryZeros p).to_subtype
  exact inferInstance

namespace StrebelAtlas

variable {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
  {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)

private theorem exp_I_mul_two_pi :
    Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
  rw [mul_comm Complex.I]
  push_cast
  exact Complex.exp_two_pi_mul_I

private theorem extφ_criticalChart_circle_of_eq {p : P} {u : ℂ} (hu : ‖u‖ = 1)
    {x : OnePoint ℂ} (C : CriticalChart D x) (hx : D.extφ p u = x) :
    ∃ (j : Fin (C.k + 2)) (w : ℝ), C.pole j = p ∧
      Complex.exp (Complex.I * (C.angle j : ℂ)) = u ∧
      0 < w ∧ w < Real.pi / 2 ∧
      ∀ θ : ℝ, |θ| < w → (((L p.1 / (2 * Real.pi) * θ : ℝ) : ℂ) ∈ ball (0 : ℂ) C.ρ ∧
        D.extφ p (u * Complex.exp (Complex.I * (θ : ℂ))) =
          C.γ (sectorMap C.k j ((L p.1 / (2 * Real.pi) * θ : ℝ) : ℂ))) := by
  subst hx
  exact D.extφ_criticalChart_circle p hu C

/-- Set of positive angles `θ ∈ (0, 2π]` where rotating `e.2.1` hits `D.boundaryZeros e.1`. -/
def dartHitSet (e : StrebelDart D) : Set ℝ :=
  {θ : ℝ | 0 < θ ∧ θ ≤ 2 * Real.pi ∧
    e.2.1 * Complex.exp (Complex.I * (θ : ℂ)) ∈ D.boundaryZeros e.1}

/-- `2π` always belongs to `D.dartHitSet e`. -/
theorem two_pi_mem_dartHitSet (e : StrebelDart D) : 2 * Real.pi ∈ D.dartHitSet e := by
  refine ⟨by positivity, le_rfl, ?_⟩
  rw [exp_I_mul_two_pi, mul_one]
  exact e.2.2

/-- `D.dartHitSet e` is finite. -/
theorem finite_dartHitSet (e : StrebelDart D) : (D.dartHitSet e).Finite := by
  let f : ℝ → ℂ := fun θ ↦ e.2.1 * Complex.exp (Complex.I * (θ : ℂ))
  have hinj : InjOn f (D.dartHitSet e) := by
    intro θ₁ h₁ θ₂ h₂ heq
    have hu0 : e.2.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [e.2.2.1]; exact one_ne_zero)
    have hexp := mul_left_cancel₀ hu0 heq
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    have him := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, one_mul, mul_zero, add_zero, zero_add,
      mul_one] at him
    have hm0 : m = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hlt : |θ₁ - θ₂| < 2 * Real.pi := by
        rw [abs_lt]; constructor <;> linarith [h₁.1, h₁.2.1, h₂.1, h₂.2.1]
      have heq' : |θ₁ - θ₂| = |(m : ℝ)| * (2 * Real.pi) := by
        rw [show θ₁ - θ₂ = (m : ℝ) * (2 * Real.pi) by linarith, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at him
    exact him
  have himg : (f '' D.dartHitSet e).Finite :=
    (D.finite_boundaryZeros e.1).subset (fun _ ⟨_, hθ, h⟩ ↦ h ▸ hθ.2.2)
  exact Set.Finite.of_finite_image himg hinj

/-- Angular span `Δθ ∈ (0, 2π]` of dart `e` along the boundary of `D.U e.1`. -/
def dartDelta (e : StrebelDart D) : ℝ :=
  (D.finite_dartHitSet e).toFinset.min'
    ⟨2 * Real.pi, (D.finite_dartHitSet e).mem_toFinset.mpr (D.two_pi_mem_dartHitSet e)⟩

/-- `D.dartDelta e` belongs to `D.dartHitSet e`. -/
theorem dartDelta_mem_dartHitSet (e : StrebelDart D) : D.dartDelta e ∈ D.dartHitSet e :=
  (D.finite_dartHitSet e).mem_toFinset.mp (Finset.min'_mem _ _)

/-- `0 < D.dartDelta e`. -/
theorem dartDelta_pos (e : StrebelDart D) : 0 < D.dartDelta e :=
  (D.dartDelta_mem_dartHitSet e).1

/-- `D.dartDelta e ≤ 2π`. -/
theorem dartDelta_le_two_pi (e : StrebelDart D) : D.dartDelta e ≤ 2 * Real.pi :=
  (D.dartDelta_mem_dartHitSet e).2.1

/-- Minimality of `D.dartDelta e`: any `θ ∈ D.dartHitSet e` satisfies `D.dartDelta e ≤ θ`. -/
theorem dartDelta_le_of_mem (e : StrebelDart D) {θ : ℝ} (hθ : θ ∈ D.dartHitSet e) :
    D.dartDelta e ≤ θ :=
  Finset.min'_le _ _ ((D.finite_dartHitSet e).mem_toFinset.mpr hθ)

/-- Metric length `(L p / (2π)) * dartDelta e` of dart `e`. -/
def dartLen (e : StrebelDart D) : ℝ :=
  L e.1.1 / (2 * Real.pi) * D.dartDelta e

/-- Positivity of `D.dartLen e`. -/
theorem dartLen_pos (e : StrebelDart D) : 0 < D.dartLen e :=
  mul_pos (div_pos (D.L_pos e.1) (by positivity)) (D.dartDelta_pos e)

/-- Source zero of dart `e`. -/
def dartSrc (e : StrebelDart D) : {x : OnePoint ℂ // x ∈ D.zeroSet} :=
  ⟨D.extφ e.1 e.2.1, e.2.2.2⟩

/-- Target boundary zero on `sphere 0 1` of dart `e`. -/
def dartTgtEnd (e : StrebelDart D) : {u : ℂ // u ∈ D.boundaryZeros e.1} :=
  ⟨e.2.1 * Complex.exp (Complex.I * (D.dartDelta e : ℂ)), (D.dartDelta_mem_dartHitSet e).2.2⟩

/-- Target zero of dart `e`. -/
def dartTgt (e : StrebelDart D) : {x : OnePoint ℂ // x ∈ D.zeroSet} :=
  ⟨D.extφ e.1 (D.dartTgtEnd e).1, (D.dartTgtEnd e).2.2⟩

/-- Next dart around the same ring domain `D.U e.1`. -/
def nextDart (e : StrebelDart D) : StrebelDart D :=
  ⟨e.1, D.dartTgtEnd e⟩

/-- The source of `D.nextDart e` equals the target of `e`. -/
@[simp] theorem dartSrc_nextDart (e : StrebelDart D) :
    D.dartSrc (D.nextDart e) = D.dartTgt e := rfl

/-- Unit-speed parametrization of dart `e` along the boundary of `D.U e.1`. -/
def dartArc (e : StrebelDart D) (t : ℝ) : OnePoint ℂ :=
  D.extφ e.1 (e.2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L e.1.1 * t : ℝ) : ℂ)))

/-- `D.dartArc e 0 = (D.dartSrc e).1`. -/
@[simp] theorem dartArc_zero (e : StrebelDart D) : D.dartArc e 0 = (D.dartSrc e).1 := by
  simp [dartArc, dartSrc]

/-- `D.dartArc e (D.dartLen e) = (D.dartTgt e).1`. -/
theorem dartArc_len (e : StrebelDart D) : D.dartArc e (D.dartLen e) = (D.dartTgt e).1 := by
  have hcancel : 2 * Real.pi / L e.1.1 * D.dartLen e = D.dartDelta e := by
    simp only [dartLen]
    have hL : L e.1.1 ≠ 0 := (D.L_pos e.1).ne'
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp
  simp only [dartArc, dartTgt, dartTgtEnd, hcancel]

/-- Every point on `D.dartArc e` lies in `D.critGraph`. -/
theorem dartArc_mem_critGraph (e : StrebelDart D) (t : ℝ) : D.dartArc e t ∈ D.critGraph :=
  D.extφ_mem_critGraph e.1 (by rw [norm_mul, e.2.2.1, one_mul, norm_exp_I_mul_ofReal])

/-- Interior points of `D.dartArc e` (`0 < t < D.dartLen e`) avoid `D.zeroSet`. -/
theorem dartArc_notMem_zeroSet (e : StrebelDart D) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < D.dartLen e) : D.dartArc e t ∉ D.zeroSet := by
  intro hz
  let θ : ℝ := 2 * Real.pi / L e.1.1 * t
  have hθ_pos : 0 < θ := mul_pos (div_pos (by positivity) (D.L_pos e.1)) ht0
  have hθ_lt : θ < D.dartDelta e := by
    have hL : 0 < L e.1.1 := D.L_pos e.1
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    calc θ = 2 * Real.pi / L e.1.1 * t := rfl
      _ < 2 * Real.pi / L e.1.1 * D.dartLen e :=
        mul_lt_mul_of_pos_left ht1 (div_pos h2pi hL)
      _ = D.dartDelta e := by simp only [dartLen]; field_simp
  have hmem : θ ∈ D.dartHitSet e := ⟨hθ_pos, le_trans hθ_lt.le (D.dartDelta_le_two_pi e),
    ⟨by rw [norm_mul, e.2.2.1, one_mul, norm_exp_I_mul_ofReal], hz⟩⟩
  linarith [D.dartDelta_le_of_mem e hmem]

/-- Continuity of `D.dartArc e`. -/
theorem continuous_dartArc (e : StrebelDart D) : Continuous (D.dartArc e) := by
  let g : ℝ → ℂ := fun t ↦
    e.2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L e.1.1 * t : ℝ) : ℂ))
  have hg : Continuous g :=
    continuous_const.mul ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).cexp)
  have hmaps : ∀ t : ℝ, g t ∈ closedBall (0 : ℂ) 1 := fun t ↦ by
    rw [mem_closedBall_zero_iff]
    exact le_of_eq (by rw [norm_mul, e.2.2.1, one_mul, norm_exp_I_mul_ofReal])
  exact (D.continuousOn_extφ e.1).comp_continuous hg hmaps

/-- Existence of an opposite dart tracing `D.dartArc e` in reverse. -/
theorem exists_dartRev (e : StrebelDart D) :
    ∃ e' : StrebelDart D,
      e' ≠ e ∧ D.dartLen e' = D.dartLen e ∧
      ∀ t ∈ Icc 0 (D.dartLen e), D.dartArc e' t = D.dartArc e (D.dartLen e - t) := by
  let ℓ : ℝ := D.dartLen e
  have hℓ : 0 < ℓ := D.dartLen_pos e
  let tm : ℝ := ℓ / 2
  have htm_mem : tm ∈ Ioo 0 ℓ := ⟨half_pos hℓ, half_lt_self hℓ⟩
  let u : ℝ → ℂ := fun t ↦
    e.2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L e.1.1 * t : ℝ) : ℂ))
  have hu_norm : ∀ t, ‖u t‖ = 1 := fun t ↦ by
    rw [norm_mul, e.2.2.1, one_mul, norm_exp_I_mul_ofReal]
  have hu_shift : ∀ t s : ℝ, u (t + s) =
      u t * Complex.exp (Complex.I * ((2 * Real.pi / L e.1.1 * s : ℝ) : ℂ)) := fun t s ↦ by
    simp only [u, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hxm_crit : D.dartArc e tm ∈ D.critGraph := D.dartArc_mem_critGraph e tm
  have hxm_nz : D.dartArc e tm ∉ D.zeroSet := D.dartArc_notMem_zeroSet e htm_mem.1 htm_mem.2
  obtain ⟨Cm⟩ := D.exists_criticalChart hxm_crit
  have hkm0 : Cm.k = 0 := by
    by_contra hne
    have h0 : D.dartArc e tm ∈ D.zeroSet := by
      rw [← Cm.γ_zero]
      exact (Cm.mem_zeroSet_iff (mem_ball_self Cm.hR)).mpr ⟨Nat.pos_of_ne_zero hne, rfl⟩
    exact hxm_nz h0
  obtain ⟨j0, _, hj0_p, hj0_a, _, _, _⟩ := D.extφ_criticalChart_circle e.1 (hu_norm tm) Cm
  let j1 : Fin (Cm.k + 2) := ⟨1 - j0.1, by omega⟩
  have hj1_ne : j1 ≠ j0 := by intro h; have := congrArg Fin.val h; dsimp [j1] at this; omega
  let p₂ : P := Cm.pole j1
  let u₂m : ℂ := Complex.exp (Complex.I * (Cm.angle j1 : ℂ))
  have hu₂m_norm : ‖u₂m‖ = 1 := norm_exp_I_mul_ofReal _
  let v₂ : ℝ → ℂ := fun t ↦
    u₂m * Complex.exp (Complex.I * ((2 * Real.pi / L p₂.1 * (tm - t) : ℝ) : ℂ))
  have hv₂_norm : ∀ t, ‖v₂ t‖ = 1 := fun t ↦ by
    rw [norm_mul, hu₂m_norm, one_mul, norm_exp_I_mul_ofReal]
  have hv₂_shift : ∀ t s : ℝ, v₂ (t + s) =
      v₂ t * Complex.exp (Complex.I * ((2 * Real.pi / L p₂.1 * (-s) : ℝ) : ℂ)) :=
    fun t s ↦ by
      simp only [v₂, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
  let f₂ : ℝ → OnePoint ℂ := fun t ↦ D.extφ p₂ (v₂ t)
  have hv₂_cont : Continuous v₂ :=
    continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).cexp)
  have hu_cont : Continuous u :=
    continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id))).cexp)
  have hf₂_cont : Continuous f₂ :=
    (D.continuousOn_extφ p₂).comp_continuous hv₂_cont fun t ↦ by
      rw [mem_closedBall_zero_iff, hv₂_norm]
  let J : Set ℝ := {t ∈ Ioo 0 ℓ | f₂ t = D.dartArc e t ∧ (p₂, v₂ t) ≠ (e.1, u t)}
  have htm_J : tm ∈ J := by
    refine ⟨htm_mem, ?_, ?_⟩
    · have h0 := D.extφ_criticalChart_real_interval Cm j1 (s := 0) (by simpa using Cm.hρ_pos)
      simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, sectorMap_zero,
        Cm.γ_zero] at h0
      simp only [f₂, v₂, sub_self, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
      exact h0
    · intro heq
      have hpair : (Cm.pole j1, Complex.exp (Complex.I * (Cm.angle j1 : ℂ))) =
          (Cm.pole j0, Complex.exp (Complex.I * (Cm.angle j0 : ℂ))) := by
        rw [hj0_p, hj0_a]
        simpa [v₂, p₂, u₂m] using heq
      exact Cm.sector_pair_ne hj1_ne hpair
  have hJ_open : IsOpen J := by
    rw [Metric.isOpen_iff]
    intro t ⟨ht_ioo, ht_eq, ht_ne⟩
    obtain ⟨Ct⟩ := D.exists_criticalChart (D.dartArc_mem_critGraph e t)
    have hkt0 : Ct.k = 0 := by
      by_contra hne
      have hz : D.dartArc e t ∈ D.zeroSet := by
        rw [← Ct.γ_zero]
        exact (Ct.mem_zeroSet_iff (mem_ball_self Ct.hR)).mpr ⟨Nat.pos_of_ne_zero hne, rfl⟩
      exact D.dartArc_notMem_zeroSet e ht_ioo.1 ht_ioo.2 hz
    obtain ⟨ja, _, hja_p, hja_a, _, _, _⟩ := D.extφ_criticalChart_circle e.1 (hu_norm t) Ct
    obtain ⟨jb, _, hjb_p, hjb_a, _, _, _⟩ :=
      D.extφ_criticalChart_circle_of_eq (hv₂_norm t) Ct ht_eq
    have hjb_ne_ja : jb ≠ ja := by
      intro h; subst h
      exact ht_ne (Prod.ext (hjb_p.symm.trans hja_p) (hjb_a.symm.trans hja_a))
    have hne_nbhd : ∃ δ₁ > 0, ∀ t' ∈ ball t δ₁, (p₂, v₂ t') ≠ (e.1, u t') := by
      by_cases hp : p₂ = e.1
      · have hv_ne : v₂ t ≠ u t := fun h ↦ ht_ne (Prod.ext hp h)
        have hopen : IsOpen {s : ℝ | v₂ s ≠ u s} := isOpen_ne_fun hv₂_cont hu_cont
        obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.isOpen_iff.mp hopen t hv_ne
        exact ⟨δ₁, hδ₁, fun t' ht' heq ↦ hsub ht' (congrArg Prod.snd heq)⟩
      · exact ⟨1, one_pos, fun _ _ heq ↦ hp (congrArg Prod.fst heq)⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ne⟩ := hne_nbhd
    let δ : ℝ := min (min δ₁ Ct.ρ) (min t (ℓ - t))
    have hδ_pos : 0 < δ :=
      lt_min (lt_min hδ₁_pos Ct.hρ_pos) (lt_min ht_ioo.1 (sub_pos.mpr ht_ioo.2))
    refine ⟨δ, hδ_pos, fun t' ht' ↦ ?_⟩
    rw [mem_ball, Real.dist_eq] at ht'
    have ht'_ioo : t' ∈ Ioo 0 ℓ := by
      have := lt_of_lt_of_le ht' (min_le_right _ _)
      constructor <;> linarith [abs_lt.mp this, min_le_left t (ℓ - t), min_le_right t (ℓ - t)]
    have hs_lt : |t' - t| < Ct.ρ :=
      lt_of_lt_of_le ht' (le_trans (min_le_left _ _) (min_le_right _ _))
    have ht'_eq : f₂ t' = D.dartArc e t' := by
      have ha := D.extφ_criticalChart_real_interval Ct ja hs_lt
      have hb := D.extφ_criticalChart_real_interval Ct jb (s := -(t' - t)) (by rwa [abs_neg])
      rw [hja_p, hja_a, ← hu_shift t (t' - t), add_sub_cancel] at ha
      rw [hjb_p, hjb_a, ← hv₂_shift t (t' - t), add_sub_cancel] at hb
      have hsec_eq : sectorMap Ct.k jb ((-(t' - t) : ℝ) : ℂ) =
          sectorMap Ct.k ja ((t' - t : ℝ) : ℂ) := by
        rw [sectorMap_of_k_eq_zero hkt0 jb, sectorMap_of_k_eq_zero hkt0 ja]
        have : ja.1 < 2 ∧ jb.1 < 2 ∧ ja.1 ≠ jb.1 :=
          ⟨by omega, by omega, fun h ↦ hjb_ne_ja (Fin.ext h.symm)⟩
        split_ifs
        · omega
        · push_cast; ring
        · push_cast; ring
        · omega
      rw [show f₂ t' = D.extφ p₂ (v₂ t') from rfl, hb, hsec_eq, ← ha]
      rfl
    have ht'_δ₁ : t' ∈ ball t δ₁ := by
      rw [mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le ht' (le_trans (min_le_left _ _) (min_le_left _ _))
    exact ⟨ht'_ioo, ht'_eq, hδ₁_ne t' ht'_δ₁⟩
  have hcomp_open : IsOpen (Ioo 0 ℓ \ J) := by
    rw [Metric.isOpen_iff]
    intro t ⟨ht_ioo, ht_nJ⟩
    by_cases hfeq : f₂ t = D.dartArc e t
    · have hpeq : (p₂, v₂ t) = (e.1, u t) := by
        by_contra hne; exact ht_nJ ⟨ht_ioo, hfeq, hne⟩
      have hp_eq : p₂ = e.1 := congrArg Prod.fst hpeq
      have hv_eq : v₂ t = u t := congrArg Prod.snd hpeq
      obtain ⟨Ct⟩ := D.exists_criticalChart (D.dartArc_mem_critGraph e t)
      have hkt0 : Ct.k = 0 := by
        by_contra hne
        have hz : D.dartArc e t ∈ D.zeroSet := by
          rw [← Ct.γ_zero]
          exact (Ct.mem_zeroSet_iff (mem_ball_self Ct.hR)).mpr ⟨Nat.pos_of_ne_zero hne, rfl⟩
        exact D.dartArc_notMem_zeroSet e ht_ioo.1 ht_ioo.2 hz
      obtain ⟨ja, _, hja_p, hja_a, _, _, _⟩ := D.extφ_criticalChart_circle e.1 (hu_norm t) Ct
      let δ : ℝ := min Ct.ρ (min t (ℓ - t))
      have hδ_pos : 0 < δ := lt_min Ct.hρ_pos (lt_min ht_ioo.1 (sub_pos.mpr ht_ioo.2))
      refine ⟨δ, hδ_pos, fun t' ht' ↦ ?_⟩
      rw [mem_ball, Real.dist_eq] at ht'
      have ht'_ioo : t' ∈ Ioo 0 ℓ := by
        have := lt_of_lt_of_le ht' (min_le_right _ _)
        constructor <;> linarith [abs_lt.mp this, min_le_left t (ℓ - t), min_le_right t (ℓ - t)]
      refine ⟨ht'_ioo, fun ht'_J ↦ ?_⟩
      by_cases htt' : t' = t
      · exact ht_nJ (htt' ▸ ht'_J)
      · have hs_lt : |t' - t| < Ct.ρ := lt_of_lt_of_le ht' (min_le_left _ _)
        have ha := D.extφ_criticalChart_real_interval Ct ja hs_lt
        have hb := D.extφ_criticalChart_real_interval Ct ja (s := -(t' - t)) (by rwa [abs_neg])
        rw [hja_p, hja_a, ← hu_shift t (t' - t), add_sub_cancel] at ha
        have hv_eq' : v₂ t' = u t * Complex.exp (Complex.I *
            ((2 * Real.pi / L e.1.1 * (-(t' - t)) : ℝ) : ℂ)) := by
          have := hv₂_shift t (t' - t)
          rw [add_sub_cancel, hv_eq, hp_eq] at this
          exact this
        rw [hja_p, hja_a, ← hv_eq'] at hb
        have heq_γ : Ct.γ (sectorMap Ct.k ja ((-(t' - t) : ℝ) : ℂ)) =
            Ct.γ (sectorMap Ct.k ja ((t' - t : ℝ) : ℂ)) := by
          rw [← hb, ← ha]
          have h2 := ht'_J.2.1
          simp only [f₂, hp_eq] at h2
          exact h2
        have hsec_eq : sectorMap Ct.k ja ((-(t' - t) : ℝ) : ℂ) =
            sectorMap Ct.k ja ((t' - t : ℝ) : ℂ) := by
          have hm1 := sectorMap_mapsTo_ball ja Ct.hR Ct.hρ
            (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hs_lt)
          have hm2 := sectorMap_mapsTo_ball ja Ct.hR Ct.hρ
            (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs_lt)
          rw [← Ct.leftInvOn hm1, ← Ct.leftInvOn hm2, heq_γ]
        rw [sectorMap_of_k_eq_zero hkt0 ja, sectorMap_of_k_eq_zero hkt0 ja] at hsec_eq
        have hs0 : t' - t = 0 := by
          split_ifs at hsec_eq
          · have := congrArg Complex.re hsec_eq; simp at this; linarith
          · have := congrArg Complex.re hsec_eq; simp at this; linarith
        exact htt' (sub_eq_zero.mp hs0)
    · have hopen : IsOpen (Ioo 0 ℓ ∩ {s : ℝ | f₂ s ≠ D.dartArc e s}) :=
        isOpen_Ioo.inter (isOpen_ne_fun hf₂_cont (D.continuous_dartArc e))
      obtain ⟨δ, hδ_pos, hsub⟩ := Metric.isOpen_iff.mp hopen t ⟨ht_ioo, hfeq⟩
      exact ⟨δ, hδ_pos, fun t' ht' ↦ ⟨(hsub ht').1, fun hJ' ↦ (hsub ht').2 hJ'.2.1⟩⟩
  have hJ_eq : J = Ioo 0 ℓ := by
    have hconn := isConnected_Ioo hℓ
    have hcov : Ioo 0 ℓ ⊆ J ∪ (Ioo 0 ℓ \ J) := fun t ht ↦ by
      by_cases h : t ∈ J
      · exact Or.inl h
      · exact Or.inr ⟨ht, h⟩
    have hdisj : Ioo 0 ℓ ∩ (J ∩ (Ioo 0 ℓ \ J)) = ∅ := by ext t; simp
    have hne_comp : (Ioo 0 ℓ \ J) = ∅ := by
      by_contra hne
      change (Ioo 0 ℓ \ J) ≠ ∅ at hne
      rw [← Set.nonempty_iff_ne_empty] at hne
      have hne' : (Ioo 0 ℓ ∩ (Ioo 0 ℓ \ J)).Nonempty := by
        rwa [inter_eq_right.mpr sdiff_subset]
      have := hconn.2 J (Ioo 0 ℓ \ J) hJ_open hcomp_open hcov ⟨tm, htm_mem, htm_J⟩ hne'
      exact this.ne_empty hdisj
    exact Subset.antisymm (fun _ h ↦ h.1) (sdiff_eq_empty.mp hne_comp)
  have hf₂_eq_Icc : ∀ t ∈ Icc 0 ℓ, f₂ t = D.dartArc e t := by
    have hcl : Icc 0 ℓ = closure (Ioo 0 ℓ) := (closure_Ioo hℓ.ne).symm
    have hEqOn : EqOn f₂ (D.dartArc e) (Ioo 0 ℓ) := fun t ht ↦ by
      have : t ∈ J := hJ_eq ▸ ht
      exact this.2.1
    rw [hcl]
    exact hEqOn.closure hf₂_cont (D.continuous_dartArc e)
  have hv₂_ℓ_bz : v₂ ℓ ∈ D.boundaryZeros p₂ := by
    refine ⟨hv₂_norm ℓ, ?_⟩
    have h := hf₂_eq_Icc ℓ ⟨hℓ.le, le_rfl⟩
    change f₂ ℓ ∈ D.zeroSet
    rw [h, D.dartArc_len]
    exact (D.dartTgt e).2
  let e' : StrebelDart D := ⟨p₂, ⟨v₂ ℓ, hv₂_ℓ_bz⟩⟩
  have hℓ_le_Lp2 : ℓ ≤ L p₂.1 := by
    by_contra hgt
    push Not at hgt
    have hs_ioo : ℓ - L p₂.1 ∈ Ioo 0 ℓ := ⟨sub_pos.mpr hgt, by linarith [D.L_pos p₂]⟩
    have hv_eq : v₂ (ℓ - L p₂.1) = v₂ ℓ := by
      have h1 := hv₂_shift ℓ (-L p₂.1)
      rw [show ℓ + -L p₂.1 = ℓ - L p₂.1 by ring, neg_neg,
        div_mul_cancel₀ _ (D.L_pos p₂).ne'] at h1
      rw [exp_I_mul_two_pi, mul_one] at h1
      exact h1
    have hzero : D.dartArc e (ℓ - L p₂.1) ∈ D.zeroSet := by
      rw [← hf₂_eq_Icc (ℓ - L p₂.1) (Ioo_subset_Icc_self hs_ioo)]
      change D.extφ p₂ (v₂ (ℓ - L p₂.1)) ∈ D.zeroSet
      rw [hv_eq]
      exact hv₂_ℓ_bz.2
    exact D.dartArc_notMem_zeroSet e hs_ioo.1 hs_ioo.2 hzero
  have hv₂_sub : ∀ t : ℝ,
      e'.2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L p₂.1 * t : ℝ) : ℂ)) =
        v₂ (ℓ - t) := by
    intro t
    have h1 := hv₂_shift ℓ (-t)
    rw [show ℓ + -t = ℓ - t by ring, neg_neg] at h1
    exact h1.symm
  have hθ'_eq : D.dartDelta e' = 2 * Real.pi / L p₂.1 * ℓ := by
    let θ' : ℝ := 2 * Real.pi / L p₂.1 * ℓ
    have hθ'_pos : 0 < θ' := mul_pos (div_pos (by positivity) (D.L_pos p₂)) hℓ
    have hθ'_le : θ' ≤ 2 * Real.pi := by
      have hL : 0 < L p₂.1 := D.L_pos p₂
      calc θ' = 2 * Real.pi / L p₂.1 * ℓ := rfl
        _ ≤ 2 * Real.pi / L p₂.1 * L p₂.1 :=
          mul_le_mul_of_nonneg_left hℓ_le_Lp2 (by positivity)
        _ = 2 * Real.pi := div_mul_cancel₀ _ hL.ne'
    have hθ'_hit : θ' ∈ D.dartHitSet e' := by
      refine ⟨hθ'_pos, hθ'_le, ?_⟩
      change e'.2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L p₂.1 * ℓ : ℝ) : ℂ)) ∈
        D.boundaryZeros p₂
      rw [hv₂_sub ℓ, sub_self]
      refine ⟨hv₂_norm 0, ?_⟩
      have h0 := hf₂_eq_Icc 0 ⟨le_rfl, hℓ.le⟩
      change f₂ 0 ∈ D.zeroSet
      rw [h0, D.dartArc_zero]
      exact (D.dartSrc e).2
    refine le_antisymm (D.dartDelta_le_of_mem e' hθ'_hit) ?_
    by_contra hlt
    push Not at hlt
    let t0 : ℝ := L p₂.1 / (2 * Real.pi) * D.dartDelta e'
    have ht0_ioo : ℓ - t0 ∈ Ioo 0 ℓ := by
      have ht0_pos : 0 < t0 :=
        mul_pos (div_pos (D.L_pos p₂) (by positivity)) (D.dartDelta_pos e')
      have ht0_lt : t0 < ℓ := by
        have hL : 0 < L p₂.1 := D.L_pos p₂
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        calc t0 = L p₂.1 / (2 * Real.pi) * D.dartDelta e' := rfl
          _ < L p₂.1 / (2 * Real.pi) * (2 * Real.pi / L p₂.1 * ℓ) :=
            mul_lt_mul_of_pos_left hlt (div_pos hL h2pi)
          _ = ℓ := by field_simp
      exact ⟨sub_pos.mpr ht0_lt, by linarith⟩
    have hzero : D.dartArc e (ℓ - t0) ∈ D.zeroSet := by
      rw [← hf₂_eq_Icc (ℓ - t0) (Ioo_subset_Icc_self ht0_ioo)]
      change D.extφ p₂ (v₂ (ℓ - t0)) ∈ D.zeroSet
      rw [← hv₂_sub t0]
      have hcan : 2 * Real.pi / L p₂.1 * t0 = D.dartDelta e' := by
        simp only [t0]
        have hL : L p₂.1 ≠ 0 := (D.L_pos p₂).ne'
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hcan]
      exact (D.dartDelta_mem_dartHitSet e').2.2.2
    exact D.dartArc_notMem_zeroSet e ht0_ioo.1 ht0_ioo.2 hzero
  have hlen' : D.dartLen e' = ℓ := by
    simp only [dartLen, e', hθ'_eq]
    have hL : L p₂.1 ≠ 0 := (D.L_pos p₂).ne'
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp
  have harc' : ∀ t ∈ Icc 0 ℓ, D.dartArc e' t = D.dartArc e (ℓ - t) := fun t ht ↦ by
    simp only [dartArc, e']
    rw [hv₂_sub t]
    exact hf₂_eq_Icc (ℓ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hne' : e' ≠ e := by
    intro heq
    have hp_eq : p₂ = e.1 := congrArg Sigma.fst heq
    have hu_eq : v₂ ℓ = e.2.1 := by
      have h1 : (e' : StrebelDart D).2.1 = e.2.1 := by rw [heq]
      exact h1
    have hmid_eq : v₂ tm = u tm := by
      have h1 := hv₂_sub tm
      rw [show ℓ - tm = tm by simp [tm]; ring, show e'.2.1 = e.2.1 from hu_eq, hp_eq] at h1
      exact h1.symm
    exact htm_J.2.2 (Prod.ext hp_eq hmid_eq)
  exact ⟨e', hne', hlen', harc'⟩

/-- The opposite (reversed) dart `D.dartRev e` traversing the same critical trajectory segment
in the opposite direction. -/
def dartRev (e : StrebelDart D) : StrebelDart D :=
  (D.exists_dartRev e).choose

/-- `D.dartRev e ≠ e`. -/
theorem dartRev_ne (e : StrebelDart D) : D.dartRev e ≠ e :=
  (D.exists_dartRev e).choose_spec.1

/-- `D.dartLen (D.dartRev e) = D.dartLen e`. -/
theorem dartLen_rev (e : StrebelDart D) : D.dartLen (D.dartRev e) = D.dartLen e :=
  (D.exists_dartRev e).choose_spec.2.1

/-- `D.dartArc (D.dartRev e) t = D.dartArc e (D.dartLen e - t)` for `t ∈ [0, dartLen e]`. -/
theorem dartArc_rev (e : StrebelDart D) {t : ℝ} (ht : t ∈ Icc 0 (D.dartLen e)) :
    D.dartArc (D.dartRev e) t = D.dartArc e (D.dartLen e - t) :=
  (D.exists_dartRev e).choose_spec.2.2 t ht

/-- Source of `D.dartRev e` equals target of `e`. -/
theorem dartSrc_rev (e : StrebelDart D) : D.dartSrc (D.dartRev e) = D.dartTgt e := by
  apply Subtype.ext
  have h := D.dartArc_rev e ⟨le_rfl, (D.dartLen_pos e).le⟩
  rwa [D.dartArc_zero, sub_zero, D.dartArc_len] at h

/-- Target of `D.dartRev e` equals source of `e`. -/
theorem dartTgt_rev (e : StrebelDart D) : D.dartTgt (D.dartRev e) = D.dartSrc e := by
  apply Subtype.ext
  have h := D.dartArc_rev e ⟨(D.dartLen_pos e).le, le_rfl⟩
  rw [← D.dartLen_rev e] at h
  rwa [D.dartArc_len, D.dartLen_rev, sub_self, D.dartArc_zero] at h

/-- Uniqueness of the opposite dart: any dart `e₁` of length `D.dartLen e` tracing `D.dartArc e`
in reverse equals `D.dartRev e`. -/
theorem dartRev_unique (e e₁ : StrebelDart D) (hlen : D.dartLen e₁ = D.dartLen e)
    (harc : ∀ t ∈ Icc 0 (D.dartLen e), D.dartArc e₁ t = D.dartArc e (D.dartLen e - t)) :
    e₁ = D.dartRev e := by
  let ℓ : ℝ := D.dartLen e
  have hℓ : 0 < ℓ := D.dartLen_pos e
  let tm : ℝ := ℓ / 2
  have htm_ioo : tm ∈ Ioo 0 ℓ := ⟨half_pos hℓ, half_lt_self hℓ⟩
  have htm_icc : tm ∈ Icc 0 ℓ := Ioo_subset_Icc_self htm_ioo
  obtain ⟨Cm⟩ := D.exists_criticalChart (D.dartArc_mem_critGraph e tm)
  have hkm0 : Cm.k = 0 := by
    by_contra hne
    have hz : D.dartArc e tm ∈ D.zeroSet := by
      rw [← Cm.γ_zero]
      exact (Cm.mem_zeroSet_iff (mem_ball_self Cm.hR)).mpr ⟨Nat.pos_of_ne_zero hne, rfl⟩
    exact D.dartArc_notMem_zeroSet e htm_ioo.1 htm_ioo.2 hz
  let u_of : StrebelDart D → ℝ → ℂ := fun d t ↦
    d.2.1 * Complex.exp (Complex.I * ((2 * Real.pi / L d.1.1 * t : ℝ) : ℂ))
  have hun : ∀ d t, ‖u_of d t‖ = 1 := fun d t ↦ by
    rw [norm_mul, d.2.2.1, one_mul, norm_exp_I_mul_ofReal]
  have hushift : ∀ d t s, u_of d (t + s) =
      u_of d t * Complex.exp (Complex.I * ((2 * Real.pi / L d.1.1 * s : ℝ) : ℂ)) :=
    fun d t s ↦ by simp only [u_of, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hmid_e₁ : D.dartArc e₁ tm = D.dartArc e tm := by
    have := harc tm htm_icc
    rwa [show ℓ - tm = tm by simp [tm]; ring] at this
  have hmid_rev : D.dartArc (D.dartRev e) tm = D.dartArc e tm := by
    have := D.dartArc_rev e htm_icc
    rwa [show ℓ - tm = tm by simp [tm]; ring] at this
  obtain ⟨je, _, hje_p, hje_a, _, _, _⟩ := D.extφ_criticalChart_circle e.1 (hun e tm) Cm
  obtain ⟨j₁, _, hj₁_p, hj₁_a, _, _, _⟩ :=
    D.extφ_criticalChart_circle_of_eq (hun e₁ tm) Cm hmid_e₁
  obtain ⟨jr, _, hjr_p, hjr_a, _, _, _⟩ :=
    D.extφ_criticalChart_circle_of_eq (hun (D.dartRev e) tm) Cm hmid_rev
  have hnot_eq_e : ∀ d : StrebelDart D,
      (∀ t ∈ Icc 0 ℓ, D.dartArc d t = D.dartArc e (ℓ - t)) →
      ∀ j : Fin (Cm.k + 2), Cm.pole j = d.1 →
      Complex.exp (Complex.I * (Cm.angle j : ℂ)) = u_of d tm → j ≠ je := by
    intro d hd j hjp hja hjeq
    subst hjeq
    let s : ℝ := min (Cm.ρ / 2) (tm / 2)
    have hs_pos : 0 < s := lt_min (half_pos Cm.hρ_pos) (half_pos htm_ioo.1)
    have hs_lt : |s| < Cm.ρ := by
      rw [abs_of_pos hs_pos]; linarith [min_le_left (Cm.ρ / 2) (tm / 2), Cm.hρ_pos]
    have htm_sub_icc : tm - s ∈ Icc 0 ℓ :=
      ⟨by linarith [min_le_right (Cm.ρ / 2) (tm / 2)], by linarith [htm_ioo.2]⟩
    have h1 := D.extφ_criticalChart_real_interval Cm j (s := -s) (by rwa [abs_neg])
    have h2 := D.extφ_criticalChart_real_interval Cm j (s := s) hs_lt
    rw [hjp, hja, ← hushift d tm (-s), show tm + -s = tm - s by ring] at h1
    rw [hje_p, hje_a, ← hushift e tm s] at h2
    have h_eq : D.dartArc d (tm - s) = D.dartArc e (tm + s) := by
      have := hd (tm - s) htm_sub_icc
      rwa [show ℓ - (tm - s) = tm + s by simp [tm]; ring] at this
    have hγ_eq :
        Cm.γ (sectorMap Cm.k j ((-s : ℝ) : ℂ)) = Cm.γ (sectorMap Cm.k j (s : ℂ)) := by
      rw [← h1, ← h2]; exact h_eq
    have hm1 := sectorMap_mapsTo_ball j Cm.hR Cm.hρ
      (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hs_lt)
    have hm2 := sectorMap_mapsTo_ball j Cm.hR Cm.hρ
      (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hs_lt)
    have hsec_eq : sectorMap Cm.k j ((-s : ℝ) : ℂ) = sectorMap Cm.k j (s : ℂ) := by
      rw [← Cm.leftInvOn hm1, ← Cm.leftInvOn hm2, hγ_eq]
    rw [sectorMap_of_k_eq_zero hkm0 j, sectorMap_of_k_eq_zero hkm0 j] at hsec_eq
    split_ifs at hsec_eq
    · have := congrArg Complex.re hsec_eq; simp at this; linarith
    · have := congrArg Complex.re hsec_eq; simp at this; linarith
  have hj₁_ne : j₁ ≠ je := hnot_eq_e e₁ harc j₁ hj₁_p hj₁_a
  have hjr_ne : jr ≠ je :=
    hnot_eq_e (D.dartRev e) (fun t ht ↦ D.dartArc_rev e ht) jr hjr_p hjr_a
  have hj₁_eq_jr : j₁ = jr := by
    have h1 : j₁.1 < 2 := by omega
    have h2 : jr.1 < 2 := by omega
    have h3 : je.1 < 2 := by omega
    have hne1 : j₁.1 ≠ je.1 := fun h ↦ hj₁_ne (Fin.ext h)
    have hne2 : jr.1 ≠ je.1 := fun h ↦ hjr_ne (Fin.ext h)
    exact Fin.ext (by omega)
  subst hj₁_eq_jr
  have hp_eq : e₁.1 = (D.dartRev e).1 := hj₁_p.symm.trans hjr_p
  have hu_mid : u_of e₁ tm = u_of (D.dartRev e) tm := hj₁_a.symm.trans hjr_a
  have hu_start : e₁.2.1 = (D.dartRev e).2.1 := by
    simp only [u_of, hp_eq] at hu_mid
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) hu_mid
  rcases e₁ with ⟨p₁, ⟨u₁, hu₁⟩⟩
  rcases hrev : D.dartRev e with ⟨pr, ⟨ur, hur⟩⟩
  rw [hrev] at hp_eq hu_start
  dsimp only at hp_eq hu_start
  subst hp_eq
  exact congrArg (Sigma.mk p₁) (Subtype.ext hu_start)

/-- `D.dartRev` is an involution. -/
theorem dartRev_rev (e : StrebelDart D) : D.dartRev (D.dartRev e) = e := by
  symm
  refine D.dartRev_unique (D.dartRev e) e (D.dartLen_rev e).symm (fun t ht ↦ ?_)
  rw [D.dartLen_rev e] at ht ⊢
  have h := D.dartArc_rev e (t := D.dartLen e - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [show D.dartLen e - (D.dartLen e - t) = t by ring] at h
  exact h.symm

/-- The canonical finite `MetricGraph` structure on the zero set `D.zeroSet` of a Strebel
quadratic differential. -/
abbrev strebelMetricGraph : MetricGraph where
  V := {x : OnePoint ℂ // x ∈ D.zeroSet}
  D := StrebelDart D
  decEqD := Classical.decEq (StrebelDart D)
  src := D.dartSrc
  tgt := D.dartTgt
  rev := D.dartRev
  len := D.dartLen
  rev_rev := D.dartRev_rev
  rev_ne := D.dartRev_ne
  src_rev := D.dartSrc_rev
  tgt_rev := D.dartTgt_rev
  len_pos := D.dartLen_pos
  len_rev := D.dartLen_rev

/-- There is a strictly positive lower bound `ℓ_min > 0` on all dart lengths. -/
theorem exists_min_dartLen :
    ∃ ℓ_min : ℝ, 0 < ℓ_min ∧ ∀ e : StrebelDart D, ℓ_min ≤ D.dartLen e := by
  classical
  have hfin : (Set.univ : Set (StrebelDart D)).Finite := by
    have := finite_strebelDart D
    exact Set.finite_univ
  by_cases hne : hfin.toFinset.Nonempty
  · obtain ⟨e₀, _, hmin⟩ := Finset.exists_min_image hfin.toFinset D.dartLen hne
    exact ⟨D.dartLen e₀, D.dartLen_pos e₀,
      fun e ↦ hmin e (hfin.mem_toFinset.mpr (mem_univ e))⟩
  · exact ⟨1, one_pos, fun e ↦ absurd ⟨e, hfin.mem_toFinset.mpr (mem_univ e)⟩ hne⟩

/-! ### 2. Outgoing Darts at a Zero and Cyclically Reduced Boundary Walks -/

/-- The `j`-th outgoing dart at a zero `x₀ ∈ D.zeroSet` in a `CriticalChart C`. -/
def outDart {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.zeroSet) (C : CriticalChart D x₀)
    (j : Fin (C.k + 2)) : StrebelDart D :=
  ⟨C.pole j, ⟨Complex.exp (Complex.I * (C.angle j : ℂ)),
    ⟨norm_exp_I_mul_ofReal _, by
      rw [(D.extφ_criticalChart_of_sector C j).1]; exact hx₀⟩⟩⟩

/-- Source of `D.outDart hx₀ C j` is `⟨x₀, hx₀⟩`. -/
@[simp] theorem dartSrc_outDart {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.zeroSet)
    (C : CriticalChart D x₀) (j : Fin (C.k + 2)) :
    D.dartSrc (D.outDart hx₀ C j) = ⟨x₀, hx₀⟩ := by
  apply Subtype.ext
  exact (D.extφ_criticalChart_of_sector C j).1

/-- `j ↦ D.outDart hx₀ C j` is injective. -/
theorem injective_outDart {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.zeroSet)
    (C : CriticalChart D x₀) : Injective (D.outDart hx₀ C) := by
  intro j₁ j₂ h
  by_contra hne
  have hp : C.pole j₁ = C.pole j₂ := congrArg Sigma.fst h
  have ha : Complex.exp (Complex.I * (C.angle j₁ : ℂ)) =
      Complex.exp (Complex.I * (C.angle j₂ : ℂ)) := by
    have : (D.outDart hx₀ C j₁).2.1 = (D.outDart hx₀ C j₂).2.1 := by rw [h]
    exact this
  exact C.sector_pair_ne hne (Prod.ext hp ha)

/-- Every dart leaving `x₀ ∈ D.zeroSet` equals `D.outDart hx₀ C j` for a unique `j`. -/
theorem existsUnique_outDart {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.zeroSet)
    (C : CriticalChart D x₀) {e : StrebelDart D} (hsrc : D.dartSrc e = ⟨x₀, hx₀⟩) :
    ∃! j : Fin (C.k + 2), D.outDart hx₀ C j = e := by
  have he_eq : D.extφ e.1 e.2.1 = x₀ := congrArg Subtype.val hsrc
  obtain ⟨j, _, hjp, hja, _, _, _⟩ :=
    D.extφ_criticalChart_circle_of_eq e.2.2.1 C he_eq
  have hje : D.outDart hx₀ C j = e := by
    rcases e with ⟨p, ⟨u, hu⟩⟩
    dsimp only [outDart] at hjp hja ⊢
    subst hjp
    exact congrArg (Sigma.mk (C.pole j)) (Subtype.ext hja)
  exact ⟨j, hje, fun j' hj' ↦ D.injective_outDart hx₀ C (hj'.trans hje.symm)⟩

/-- Local ray formula for an outgoing dart `D.outDart hx₀ C j` for all `0 < t < C.ρ`. -/
theorem dartArc_outDart_eq_ray {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.zeroSet)
    (C : CriticalChart D x₀) (j : Fin (C.k + 2)) {t : ℝ} (ht0 : 0 < t) (htρ : t < C.ρ) :
    D.dartArc (D.outDart hx₀ C j) t =
      C.γ (C.ray j ((((((C.k + 2 : ℕ) : ℝ) / 2) * t) ^ (2 / ((C.k + 2 : ℕ) : ℝ))))) := by
  have h := D.extφ_criticalChart_real_interval C j (s := t) (by rwa [abs_of_pos ht0])
  rw [sectorMap_ofReal_pos C.k j ht0] at h
  simpa [dartArc, outDart, CriticalChart.ray_def] using h

private theorem ray_radius_lt_R {x₀ : OnePoint ℂ} (C : CriticalChart D x₀)
    {t : ℝ} (ht0 : 0 < t) (htρ : t < C.ρ) :
    (((((C.k + 2 : ℕ) : ℝ) / 2) * t) ^ (2 / ((C.k + 2 : ℕ) : ℝ))) < C.R := by
  have h1 : (((C.k + 2 : ℕ) : ℝ) / 2) * t < (((C.k + 2 : ℕ) : ℝ) / 2) * C.ρ :=
    mul_lt_mul_of_pos_left htρ (by positivity)
  have h2 : (((C.k + 2 : ℕ) : ℝ) / 2) * C.ρ = C.R ^ (((C.k + 2 : ℕ) : ℝ) / 2) := by
    rw [C.hρ]; field_simp
  rw [h2] at h1
  have hexp : (0 : ℝ) < 2 / ((C.k + 2 : ℕ) : ℝ) := by positivity
  have hpow := Real.rpow_lt_rpow (by positivity) h1 hexp
  have hcan : (C.R ^ (((C.k + 2 : ℕ) : ℝ) / 2)) ^ (2 / ((C.k + 2 : ℕ) : ℝ)) = C.R := by
    rw [← Real.rpow_mul C.hR.le]
    have : (((C.k + 2 : ℕ) : ℝ) / 2) * (2 / ((C.k + 2 : ℕ) : ℝ)) = 1 := by field_simp
    rw [this, Real.rpow_one]
  rwa [hcan] at hpow

/-- Every outgoing dart at `x₀` has length at least `C.ρ`. -/
theorem rho_le_dartLen_outDart {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.zeroSet)
    (C : CriticalChart D x₀) (j : Fin (C.k + 2)) :
    C.ρ ≤ D.dartLen (D.outDart hx₀ C j) := by
  by_contra hlt
  push Not at hlt
  let e := D.outDart hx₀ C j
  have hlen_pos : 0 < D.dartLen e := D.dartLen_pos e
  have hray := D.dartArc_outDart_eq_ray hx₀ C j hlen_pos hlt
  let r : ℝ := ((((C.k + 2 : ℕ) : ℝ) / 2) * D.dartLen e) ^ (2 / ((C.k + 2 : ℕ) : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < C.R := D.ray_radius_lt_R C hlen_pos hlt
  have hball : C.ray j r ∈ ball (0 : ℂ) C.R := by
    rw [mem_ball_zero_iff, CriticalChart.ray_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr_pos, norm_exp_I_mul_ofReal, mul_one]
    exact hr_lt
  have hz : C.γ (C.ray j r) ∈ D.zeroSet := by
    rw [← hray, D.dartArc_len]
    exact (D.dartTgt e).2
  have hray0 : C.ray j r = 0 := ((C.mem_zeroSet_iff hball).mp hz).2
  have hnorm0 := congrArg norm hray0
  simp only [CriticalChart.ray_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr_pos, norm_exp_I_mul_ofReal, mul_one, norm_zero] at hnorm0
  linarith

/-- Adjacent darts `e` and `D.nextDart e` around a pole boundary never backtrack:
`D.dartRev e ≠ D.nextDart e`. -/
theorem dartRev_ne_nextDart (e : StrebelDart D) : D.dartRev e ≠ D.nextDart e := by
  intro heq
  let e2 := D.nextDart e
  have hx₀ : (D.dartSrc e2).1 ∈ D.zeroSet := (D.dartSrc e2).2
  obtain ⟨C⟩ := D.exists_criticalChart (D.zeroSet_subset_critGraph hx₀)
  obtain ⟨j, hj, _⟩ := D.existsUnique_outDart hx₀ C rfl
  let t : ℝ := min (C.ρ / 2) (D.dartLen e / 2)
  have ht_pos : 0 < t := lt_min (half_pos C.hρ_pos) (half_pos (D.dartLen_pos e))
  have ht_ρ : t < C.ρ := by linarith [min_le_left (C.ρ / 2) (D.dartLen e / 2), C.hρ_pos]
  have ht_le : t ≤ D.dartLen e := by
    linarith [min_le_right (C.ρ / 2) (D.dartLen e / 2), D.dartLen_pos e]
  have h_e2 : D.dartArc e2 t =
      C.γ (C.ray j ((((((C.k + 2 : ℕ) : ℝ) / 2) * t) ^ (2 / ((C.k + 2 : ℕ) : ℝ))))) :=
    (congrArg (fun d ↦ D.dartArc d t) hj.symm).trans
      (D.dartArc_outDart_eq_ray hx₀ C j ht_pos ht_ρ)
  have h_rev : D.dartArc (D.dartRev e) t =
      C.γ (C.ray ⟨(j.1 + 1) % (C.k + 2), Nat.mod_lt _ (by omega)⟩
        ((((((C.k + 2 : ℕ) : ℝ) / 2) * t) ^ (2 / ((C.k + 2 : ℕ) : ℝ))))) := by
    rw [D.dartArc_rev e ⟨ht_pos.le, ht_le⟩]
    have hneg := D.extφ_criticalChart_real_interval C j (s := -t)
      (by rwa [abs_neg, abs_of_pos ht_pos])
    rw [sectorMap_ofReal_neg C.k j (neg_lt_zero.mpr ht_pos), neg_neg] at hneg
    have hp_eq : C.pole j = e.1 := congrArg Sigma.fst hj
    have ha_eq : Complex.exp (Complex.I * (C.angle j : ℂ)) = (D.dartTgtEnd e).1 := by
      have : (D.outDart hx₀ C j).2.1 = e2.2.1 := by rw [hj]
      exact this
    have hu_eq : Complex.exp (Complex.I * (C.angle j : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi / L (C.pole j).1 * (-t) : ℝ) : ℂ)) =
        e.2.1 * Complex.exp
          (Complex.I * ((2 * Real.pi / L e.1.1 * (D.dartLen e - t) : ℝ) : ℂ)) := by
      rw [hp_eq, ha_eq]
      simp only [dartTgtEnd, mul_assoc, ← Complex.exp_add]
      congr 2
      have hcan : 2 * Real.pi / L e.1.1 * D.dartLen e = D.dartDelta e := by
        simp only [dartLen]
        have hL : L e.1.1 ≠ 0 := (D.L_pos e.1).ne'
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp
      rw [← hcan]
      push_cast
      ring
    rw [hu_eq, hp_eq] at hneg
    change D.extφ e.1 _ = _
    rw [hneg]
    congr 1
    simp only [CriticalChart.ray_def]
    congr 1
    by_cases hwrap : j.1 + 1 < C.k + 2
    · rw [Nat.mod_eq_of_lt hwrap]
    · have hje : j.1 + 1 = C.k + 2 := by omega
      rw [hje, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero]
      have h2pi : (2 * Real.pi * ((C.k + 2 : ℕ) : ℝ) / ((C.k + 2 : ℕ) : ℝ) : ℝ) =
          2 * Real.pi := by
        have : ((C.k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      rw [h2pi, exp_I_mul_two_pi]
  let r : ℝ := ((((C.k + 2 : ℕ) : ℝ) / 2) * t) ^ (2 / ((C.k + 2 : ℕ) : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < C.R := D.ray_radius_lt_R C ht_pos ht_ρ
  have hball : ∀ idx : Fin (C.k + 2), C.ray idx r ∈ ball (0 : ℂ) C.R := fun idx ↦ by
    rw [mem_ball_zero_iff, CriticalChart.ray_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr_pos, norm_exp_I_mul_ofReal, mul_one]
    exact hr_lt
  let idx' : Fin (C.k + 2) := ⟨(j.1 + 1) % (C.k + 2), Nat.mod_lt _ (by omega)⟩
  have hγ_eq : C.γ (C.ray j r) = C.γ (C.ray idx' r) := by
    rw [← h_e2, ← h_rev, heq]
  have hray_eq : C.ray j r = C.ray idx' r := calc
    C.ray j r = C.ζInv (C.γ (C.ray j r)) := (C.leftInvOn (hball j)).symm
    _ = C.ζInv (C.γ (C.ray idx' r)) := congrArg C.ζInv hγ_eq
    _ = C.ray idx' r := C.leftInvOn (hball idx')
  have hidx_eq := ((C.ray_eq_iff hr_pos hr_pos).mp hray_eq).1
  have hval := congrArg Fin.val hidx_eq
  dsimp only [idx'] at hval
  by_cases hwrap : j.1 + 1 < C.k + 2
  · rw [Nat.mod_eq_of_lt hwrap] at hval; omega
  · have hje : j.1 + 1 = C.k + 2 := by omega
    rw [hje, Nat.mod_self] at hval; omega

/-- Accumulated boundary angle after `n` iterations of `D.nextDart` starting from `e₀`. -/
def orbitAngle (e₀ : StrebelDart D) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, D.dartDelta (D.nextDart^[i] e₀)

/-- `orbitAngle` at `0` is `0`. -/
@[simp] theorem orbitAngle_zero (e₀ : StrebelDart D) : D.orbitAngle e₀ 0 = 0 := by
  simp [orbitAngle]

/-- Step relation for `orbitAngle`. -/
theorem orbitAngle_succ (e₀ : StrebelDart D) (n : ℕ) :
    D.orbitAngle e₀ (n + 1) = D.orbitAngle e₀ n + D.dartDelta (D.nextDart^[n] e₀) := by
  simp [orbitAngle, Finset.sum_range_succ]

/-- The `n`-th iterate of `D.nextDart` stays on the same pole `e₀.1`. -/
theorem nextDart_iterate_fst (e₀ : StrebelDart D) (n : ℕ) :
    (D.nextDart^[n] e₀).1 = e₀.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih

/-- The `n`-th iterate of `D.nextDart` lies at angle `orbitAngle e₀ n` from `e₀.2.1`. -/
theorem nextDart_iterate_snd (e₀ : StrebelDart D) (n : ℕ) :
    (D.nextDart^[n] e₀).2.1 =
      e₀.2.1 * Complex.exp (Complex.I * (D.orbitAngle e₀ n : ℂ)) := by
  induction n with
  | zero => simp [orbitAngle]
  | succ n ih =>
    rw [Function.iterate_succ_apply', orbitAngle_succ]
    change (D.nextDart^[n] e₀).2.1 *
      Complex.exp (Complex.I * (D.dartDelta (D.nextDart^[n] e₀) : ℂ)) = _
    rw [ih, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

/-- Existence of the exact period `m > 0` such that `D.orbitAngle e₀ m = 2π`. -/
theorem exists_orbitAngle_eq_two_pi (e₀ : StrebelDart D) :
    ∃ m : ℕ, 0 < m ∧ D.orbitAngle e₀ m = 2 * Real.pi := by
  obtain ⟨ℓ_min, hℓ_min_pos, hℓ_min_le⟩ := D.exists_min_dartLen
  let δ_min : ℝ := 2 * Real.pi / L e₀.1.1 * ℓ_min
  have hδ_pos : 0 < δ_min := mul_pos (div_pos (by positivity) (D.L_pos e₀.1)) hℓ_min_pos
  have hstep_le : ∀ n : ℕ, δ_min ≤ D.dartDelta (D.nextDart^[n] e₀) := fun n ↦ by
    have h1 := hℓ_min_le (D.nextDart^[n] e₀)
    have hL : 0 < L e₀.1.1 := D.L_pos e₀.1
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hfst := D.nextDart_iterate_fst e₀ n
    have hlen_eq : D.dartLen (D.nextDart^[n] e₀) =
        L e₀.1.1 / (2 * Real.pi) * D.dartDelta (D.nextDart^[n] e₀) := by
      simp only [dartLen, hfst]
    rw [hlen_eq] at h1
    calc δ_min = 2 * Real.pi / L e₀.1.1 * ℓ_min := rfl
      _ ≤ 2 * Real.pi / L e₀.1.1 *
          (L e₀.1.1 / (2 * Real.pi) * D.dartDelta (D.nextDart^[n] e₀)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = D.dartDelta (D.nextDart^[n] e₀) := by field_simp
  have hge_mul : ∀ n : ℕ, (n : ℝ) * δ_min ≤ D.orbitAngle e₀ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [orbitAngle_succ, Nat.cast_succ, add_mul, one_mul]
      linarith [hstep_le n]
  have hex : ∃ n : ℕ, 2 * Real.pi ≤ D.orbitAngle e₀ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi / δ_min)
    refine ⟨n, ?_⟩
    have h1 : 2 * Real.pi < (n : ℝ) * δ_min := (div_lt_iff₀ hδ_pos).mp hn
    linarith [hge_mul n]
  classical
  let m : ℕ := Nat.find hex
  have hm_ge : 2 * Real.pi ≤ D.orbitAngle e₀ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, orbitAngle_zero] at hm_ge
    linarith [Real.pi_pos]
  have hprev_lt : D.orbitAngle e₀ (m - 1) < 2 * Real.pi := by
    have := Nat.find_min hex (Nat.sub_lt hm_pos one_pos)
    exact not_le.mp this
  have hstep_le_rem :
      D.dartDelta (D.nextDart^[m - 1] e₀) ≤ 2 * Real.pi - D.orbitAngle e₀ (m - 1) := by
    apply D.dartDelta_le_of_mem
    refine ⟨sub_pos.mpr hprev_lt, ?_, ?_⟩
    · have hnn : 0 ≤ D.orbitAngle e₀ (m - 1) := by
        have := hge_mul (m - 1)
        have : 0 ≤ ((m - 1 : ℕ) : ℝ) * δ_min := mul_nonneg (Nat.cast_nonneg _) hδ_pos.le
        linarith
      linarith
    · rw [D.nextDart_iterate_snd e₀ (m - 1), D.nextDart_iterate_fst e₀ (m - 1), mul_assoc,
        ← Complex.exp_add]
      have hsum : Complex.I * (D.orbitAngle e₀ (m - 1) : ℂ) +
          Complex.I * ((2 * Real.pi - D.orbitAngle e₀ (m - 1) : ℝ) : ℂ) =
          Complex.I * ((2 * Real.pi : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsum, exp_I_mul_two_pi, mul_one]
      exact e₀.2.2
  have hm_le : D.orbitAngle e₀ m ≤ 2 * Real.pi := by
    have : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
    rw [this, orbitAngle_succ]
    linarith
  exact ⟨m, hm_pos, le_antisymm hm_le hm_ge⟩

/-- Existence of a cyclically reduced closed boundary walk `W` around any pole `p ∈ P` of total
length `L p`, whose darts are the orbit iterates `D.nextDart^[i] e₀`. -/
theorem exists_boundaryWalk (hcard : 3 ≤ P.card) (p : P) :
    ∃ (e₀ : StrebelDart D) (W : List (StrebelDart D)),
      e₀.1 = p ∧
      W ≠ [] ∧
      D.strebelMetricGraph.IsWalkFrom (D.dartSrc e₀) W ∧
      D.strebelMetricGraph.walkTgt (D.dartSrc e₀) W = D.dartSrc e₀ ∧
      D.strebelMetricGraph.walkLen W = L p.1 ∧
      D.strebelMetricGraph.IsReduced (W ++ W) ∧
      ∀ (i : ℕ) (hi : i < W.length),
        W[i] = D.nextDart^[i] e₀ := by
  obtain ⟨u₀, hu₀⟩ := D.nonempty_boundaryZeros hcard p
  let e₀ : StrebelDart D := ⟨p, ⟨u₀, hu₀⟩⟩
  obtain ⟨m, hm_pos, hm_ang⟩ := D.exists_orbitAngle_eq_two_pi e₀
  let W : List (StrebelDart D) := (List.range m).map (fun i ↦ D.nextDart^[i] e₀)
  have hW_len : W.length = m := by simp [W]
  have hW_get : ∀ (i : ℕ) (hi : i < W.length), W[i] = D.nextDart^[i] e₀ := fun i hi ↦ by
    simp [W]
  have hW_ne : W ≠ [] := by
    intro h; rw [h] at hW_len; simp at hW_len; omega
  have hem_eq : D.nextDart^[m] e₀ = e₀ := by
    have hfst : (D.nextDart^[m] e₀).1 = e₀.1 := D.nextDart_iterate_fst e₀ m
    have hsnd : (D.nextDart^[m] e₀).2.1 = e₀.2.1 := by
      rw [D.nextDart_iterate_snd e₀ m, hm_ang, exp_I_mul_two_pi, mul_one]
    rcases hm_def : D.nextDart^[m] e₀ with ⟨pm, ⟨um, hum⟩⟩
    rw [hm_def] at hfst hsnd
    dsimp only [e₀] at hfst hsnd
    subst hfst
    exact congrArg (Sigma.mk pm) (Subtype.ext hsnd)
  have hwalk_aux : ∀ k : ℕ,
      D.strebelMetricGraph.IsWalkFrom (D.dartSrc e₀)
        ((List.range k).map (fun i ↦ D.nextDart^[i] e₀)) ∧
      D.strebelMetricGraph.walkTgt (D.dartSrc e₀)
        ((List.range k).map (fun i ↦ D.nextDart^[i] e₀)) = D.dartSrc (D.nextDart^[k] e₀) ∧
      D.strebelMetricGraph.walkLen
        ((List.range k).map (fun i ↦ D.nextDart^[i] e₀)) =
        L p.1 / (2 * Real.pi) * D.orbitAngle e₀ k := by
    intro k
    induction k with
    | zero =>
      simp only [List.range_zero, List.map_nil, Function.iterate_zero, id_eq,
        orbitAngle_zero, mul_zero]
      exact ⟨D.strebelMetricGraph.isWalkFrom_nil _,
        D.strebelMetricGraph.walkTgt_nil _, D.strebelMetricGraph.walkLen_nil⟩
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hsrc_k : D.strebelMetricGraph.src (D.nextDart^[k] e₀) =
          D.dartSrc (D.nextDart^[k] e₀) := rfl
      have htgt_k : D.strebelMetricGraph.tgt (D.nextDart^[k] e₀) =
          D.dartSrc (D.nextDart^[k + 1] e₀) := by
        rw [Function.iterate_succ_apply']; rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [D.strebelMetricGraph.isWalkFrom_append]
        refine ⟨ih.1, ?_⟩
        rw [ih.2.1, D.strebelMetricGraph.isWalkFrom_cons]
        exact ⟨hsrc_k, D.strebelMetricGraph.isWalkFrom_nil _⟩
      · rw [D.strebelMetricGraph.walkTgt_append, ih.2.1, MetricGraph.walkTgt_cons,
          MetricGraph.walkTgt_nil]
        exact htgt_k
      · rw [D.strebelMetricGraph.walkLen_append, ih.2.2, orbitAngle_succ, mul_add,
          MetricGraph.walkLen_cons, MetricGraph.walkLen_nil, add_zero]
        have hlen_k : D.strebelMetricGraph.len (D.nextDart^[k] e₀) =
            L p.1 / (2 * Real.pi) * D.dartDelta (D.nextDart^[k] e₀) := by
          change D.dartLen (D.nextDart^[k] e₀) = _
          simp only [dartLen, D.nextDart_iterate_fst e₀ k, e₀]
        rw [hlen_k]
  have hwm := hwalk_aux m
  have hW_walk : D.strebelMetricGraph.IsWalkFrom (D.dartSrc e₀) W := hwm.1
  have hW_tgt : D.strebelMetricGraph.walkTgt (D.dartSrc e₀) W = D.dartSrc e₀ := by
    rw [hwm.2.1, hem_eq]
  have hW_wlen : D.strebelMetricGraph.walkLen W = L p.1 := by
    rw [hwm.2.2, hm_ang]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp
  have hW_red : D.strebelMetricGraph.IsReduced W := by
    have haux : ∀ k : ℕ, D.strebelMetricGraph.IsReduced
        ((List.range k).map (fun i ↦ D.nextDart^[i] e₀)) := by
      intro k
      induction k with
      | zero =>
        simp only [List.range_zero, List.map_nil]
        exact MetricGraph.isReduced_nil _
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton,
          D.strebelMetricGraph.isReduced_append_singleton_iff ih]
        cases k with
        | zero => simp
        | succ k' =>
          rw [List.range_succ, List.map_append, List.map_singleton,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
          intro heq
          have h1 : D.dartRev (D.nextDart^[k'] e₀) = D.nextDart^[k' + 1] e₀ := by
            rw [← D.dartRev_rev (D.nextDart^[k' + 1] e₀)]
            exact congrArg D.dartRev heq
          rw [Function.iterate_succ_apply'] at h1
          exact D.dartRev_ne_nextDart (D.nextDart^[k'] e₀) h1
    exact haux m
  have hW_cyc : D.strebelMetricGraph.IsReduced (W ++ W) := by
    rw [D.strebelMetricGraph.isReduced_append_iff]
    refine ⟨hW_red, hW_red, fun d₁ d₂ hlast hhead ↦ ?_⟩
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
    have hd1 : d₁ = D.nextDart^[m - 1] e₀ := by
      have hW' : W = ((List.range (m - 1)).map (fun i ↦ D.nextDart^[i] e₀)) ++
          [D.nextDart^[m - 1] e₀] := by
        simp only [W]; conv_lhs => rw [hm1]
        rw [List.range_succ, List.map_append, List.map_singleton]
      rw [hW', List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact hlast.symm
    have hd2 : d₂ = e₀ := by
      have hW' : W = e₀ :: ((List.range (m - 1)).map (fun i ↦ D.nextDart^[i + 1] e₀)) := by
        simp only [W]; conv_lhs => rw [hm1]
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl
      rw [hW'] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact hhead.symm
    rw [hd1, hd2]
    intro heq
    have h1 : D.dartRev (D.nextDart^[m - 1] e₀) = D.nextDart (D.nextDart^[m - 1] e₀) := by
      rw [← Function.iterate_succ_apply' D.nextDart (m - 1) e₀, Nat.succ_eq_add_one,
        ← hm1, hem_eq]
      exact heq
    exact D.dartRev_ne_nextDart (D.nextDart^[m - 1] e₀) h1
  exact ⟨e₀, W, rfl, hW_ne, hW_walk, hW_tgt, hW_wlen, hW_cyc, hW_get⟩

end StrebelAtlas

end TauCeti.RiemannSurface

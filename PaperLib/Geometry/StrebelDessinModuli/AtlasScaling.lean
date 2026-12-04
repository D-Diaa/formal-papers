module

public import PaperLib.Geometry.StrebelDessinModuli.CriticalGraphIso

/-!
# Positive Real Scaling of Strebel Differentials and Critical Atlases

This module develops positive real scaling `q ↦ ((c : ℂ) ^ 2) • q` (`0 < c`) for Jenkins--Strebel
quadratic differentials and their critical metric ribbon graphs:

1. Positive real chart scaling (`scaleChart`) and its quadratic transformation law
   (`coeff_scaleChart`).
2. Preservation of `IsStrebelRingPole`, `IsStrebelOn`, `StrebelWitness`, and `IsRegularTraj` under
   scaling by `c ^ 2` (`0 < c`), multiplying all pole circumferences by `c` while leaving
   `W.criticalSet` unchanged.
3. Scaled vertex atlases (`CriticalAtlas.smulSq`) and the canonical ribbon-graph isomorphism
   multiplying every critical edge length by `c` (`CriticalAtlas.exists_iso_of_smulSq`).

## Main declarations

* `TauCeti.RiemannSurface.scaleChart`, `TauCeti.RiemannSurface.coeff_scaleChart`.
* `TauCeti.RiemannSurface.QuadraticDifferential.IsStrebelOn.smul_sq`,
  `TauCeti.RiemannSurface.StrebelWitness.smulSq`,
  `TauCeti.RiemannSurface.CriticalAtlas.smulSq`,
  `TauCeti.RiemannSurface.CriticalAtlas.exists_iso_of_smulSq`.
-/

@[expose] public noncomputable section

open Filter IsManifold Set Topology Metric
open scoped Manifold Pointwise

namespace TauCeti.RiemannSurface

/-! ### 1. Positive Real Chart Scaling -/

section ScaleChart

variable {X : Type*} [TopologicalSpace X]

/-- Positive real scaling of a complex chart `e`: sends `x ↦ (a : ℂ) * e x`. -/
def scaleChart (e : OpenPartialHomeomorph X ℂ) {a : ℝ} (ha : 0 < a) :
    OpenPartialHomeomorph X ℂ :=
  e.trans (Homeomorph.mulLeft₀ (a : ℂ) (Complex.ofReal_ne_zero.mpr ha.ne')).toOpenPartialHomeomorph

/-- The source of `scaleChart e ha` equals `e.source`. -/
@[simp] theorem scaleChart_source (e : OpenPartialHomeomorph X ℂ) {a : ℝ} (ha : 0 < a) :
    (scaleChart e ha).source = e.source := by
  simp [scaleChart]

/-- Forward evaluation of `scaleChart e ha` multiplies `e x` by `(a : ℂ)`. -/
@[simp] theorem scaleChart_apply (e : OpenPartialHomeomorph X ℂ) {a : ℝ} (ha : 0 < a) (x : X) :
    scaleChart e ha x = (a : ℂ) * e x := rfl

/-- Inverse evaluation of `scaleChart e ha` divides by `(a : ℂ)` before applying `e.symm`. -/
@[simp] theorem scaleChart_symm_apply (e : OpenPartialHomeomorph X ℂ) {a : ℝ} (ha : 0 < a)
    (w : ℂ) : (scaleChart e ha).symm w = e.symm ((a : ℂ)⁻¹ * w) := rfl

/-- When `e.target = Metric.ball 0 r`, `(scaleChart e ha).target = Metric.ball 0 (a * r)`. -/
theorem scaleChart_target {e : OpenPartialHomeomorph X ℂ} {r a : ℝ} (ha : 0 < a)
    (he : e.target = Metric.ball 0 r) :
    (scaleChart e ha).target = Metric.ball 0 (a * r) := by
  ext w
  simp only [scaleChart, OpenPartialHomeomorph.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_symm_apply,
    Homeomorph.mulLeft₀_symm_apply, he, mem_inter_iff, mem_univ, mem_preimage, true_and,
    mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
    inv_mul_lt_iff₀ ha]

/-- Scaling a chart in the holomorphic maximal atlas stays in the maximal atlas. -/
theorem scaleChart_mem_maximalAtlas [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {a : ℝ} (ha : 0 < a) :
    scaleChart e ha ∈ maximalAtlas 𝓘(ℂ) 1 X := by
  refine mem_maximalAtlas_one_of_mdifferentiableOn (fun x hx ↦ ?_) (fun w hw ↦ ?_)
  · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e x :=
      mdifferentiableAt_of_mem_maximalAtlas he (scaleChart_source e ha ▸ hx)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ (a : ℂ) * z) (e x) :=
      (differentiableAt_id.const_mul (a : ℂ)).mdifferentiableAt
    exact (h2.comp x h1).mdifferentiableWithinAt
  · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm ((a : ℂ)⁻¹ * w) :=
      mdifferentiableAt_symm_of_mem_maximalAtlas he hw.2
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ (a : ℂ)⁻¹ * z) w :=
      (differentiableAt_id.const_mul (a : ℂ)⁻¹).mdifferentiableAt
    exact (h1.comp w h2).mdifferentiableWithinAt

/-- Coefficient transformation under `scaleChart e ha`. -/
theorem coeff_scaleChart [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (q : QuadraticDifferential X)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {a : ℝ} (ha : 0 < a)
    {w : ℂ} (hw : w ∈ (scaleChart e ha).target) :
    q.coeff (scaleChart e ha) w = q.coeff e ((a : ℂ)⁻¹ * w) * ((a : ℂ)⁻¹) ^ 2 := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hy_s : (scaleChart e ha).symm w ∈ (scaleChart e ha).source := (scaleChart e ha).map_target hw
  have hy_e : e.symm ((a : ℂ)⁻¹ * w) ∈ e.source := scaleChart_source e ha ▸ hy_s
  have hmw : (a : ℂ)⁻¹ * w ∈ e.target := hw.2
  have htr := q.coeff_eq_coeff_mul_deriv_sq he (scaleChart_mem_maximalAtlas he ha) hy_e hy_s
  have h1 : (scaleChart e ha) (e.symm ((a : ℂ)⁻¹ * w)) = w := by
    rw [scaleChart_apply, e.right_inv hmw, mul_inv_cancel_left₀ haC]
  rw [h1, e.right_inv hmw] at htr
  have hcomp : (e ∘ (scaleChart e ha).symm) =ᶠ[𝓝 w] fun z : ℂ ↦ (a : ℂ)⁻¹ * z := by
    filter_upwards [(scaleChart e ha).open_target.mem_nhds hw] with z hz
    exact e.right_inv hz.2
  have hd : deriv (e ∘ (scaleChart e ha).symm) w = (a : ℂ)⁻¹ := by
    rw [hcomp.deriv_eq, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  rw [htr, hd]

end ScaleChart

/-! ### 2. Positive Real Scaling of Strebel Differentials and Critical Atlases -/

section PositiveScaling

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Scaling a Strebel ring pole of circumference `L` by `c ^ 2` (`0 < c`) yields a Strebel ring
pole of circumference `c * L`. -/
theorem QuadraticDifferential.IsStrebelRingPole.smul_sq
    {q : QuadraticDifferential X} {x : X} {L c : ℝ}
    (hp : q.IsStrebelRingPole x L) (hc : 0 < c) :
    (((c : ℂ) ^ 2) • q).IsStrebelRingPole x (c * L) := by
  have hc2 : (c : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc.ne')
  rw [QuadraticDifferential.isStrebelRingPole_iff] at hp ⊢
  refine ⟨mul_pos hc hp.1, hp.2.1.const_smul _, ?_, ?_⟩
  · rw [QuadraticDifferential.order_const_smul hc2]; exact hp.2.2.1
  · rw [QuadraticDifferential.quadResidue_const_smul, hp.2.2.2]; push_cast; ring

/-- Scaling a Strebel differential on `(P, L)` by `c ^ 2` (`0 < c`) yields a Strebel differential
on `(P, fun p ↦ c * L p)` with the same ring-domain charts. -/
theorem QuadraticDifferential.IsStrebelOn.smul_sq
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ} {c : ℝ}
    (hq : q.IsStrebelOn P L) (hc : 0 < c) :
    (((c : ℂ) ^ 2) • q).IsStrebelOn P (fun p ↦ c * L p) := by
  rw [QuadraticDifferential.isStrebelOn_iff] at hq ⊢
  obtain ⟨hmer, hhol, hpoles, hzero, U, φ, ψ, hU, hdisj, hdense, hcharts⟩ := hq
  refine ⟨fun x ↦ (hmer x).const_smul _, fun x hx ↦ (hhol x hx).const_smul _,
    fun p hp ↦ (hpoles p hp).smul_sq hc, fun p hp ↦ by simp [hzero p hp],
    U, φ, ψ, hU, hdisj, hdense, fun p ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcharts p
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun z hz ↦ ?_⟩
  rw [QuadraticDifferential.pullback_const_smul, QuadraticDifferential.coeff_const_smul,
    Pi.smul_apply, smul_eq_mul, h8 z hz]
  push_cast; ring

/-- Transporting a `StrebelWitness` under positive real scaling `((c : ℂ) ^ 2) • q`. -/
def StrebelWitness.smulSq
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (W : StrebelWitness q P L) {c : ℝ} (_hc : 0 < c) :
    StrebelWitness (((c : ℂ) ^ 2) • q) P (fun p ↦ c * L p) where
  U := W.U
  φ := W.φ
  ψ := W.ψ
  isOpen_U := W.isOpen_U
  mem_U := W.mem_U
  pairwise_disjoint := W.pairwise_disjoint
  dense_iUnion := W.dense_iUnion
  mapsTo_φ := W.mapsTo_φ
  mapsTo_ψ := W.mapsTo_ψ
  leftInvOn := W.leftInvOn
  rightInvOn := W.rightInvOn
  φ_zero := W.φ_zero
  mdiff_φ := W.mdiff_φ
  mdiff_ψ := W.mdiff_ψ
  coeff_pullback_φ := fun p z hz ↦ by
    rw [QuadraticDifferential.pullback_const_smul, QuadraticDifferential.coeff_const_smul,
      Pi.smul_apply, smul_eq_mul, W.coeff_pullback_φ p z hz]
    push_cast; ring

/-- Positive scaling preserves `StrebelWitness.criticalSet` identically. -/
@[simp] theorem StrebelWitness.criticalSet_smulSq
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (W : StrebelWitness q P L) {c : ℝ} (hc : 0 < c) :
    (W.smulSq hc).criticalSet = W.criticalSet := rfl

/-- Regular trajectories of `((c : ℂ) ^ 2) • q` are precisely `t ↦ γ (t / c)` for regular
trajectories `γ` of `q`. -/
theorem isRegularTraj_smulSq_iff [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (W : StrebelWitness q P L) (V : Finset X) {c : ℝ} (hc : 0 < c)
    {a b : ℝ} {γ : ℝ → X} :
    IsRegularTraj (W.smulSq hc) V (c * a) (c * b) (fun t ↦ γ (t / c)) ↔
      IsRegularTraj W V a b γ := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  constructor
  · intro hγ u hu
    have hcu : c * u ∈ Set.Ioo (c * a) (c * b) :=
      ⟨mul_lt_mul_of_pos_left hu.1 hc, mul_lt_mul_of_pos_left hu.2 hc⟩
    obtain ⟨hcrit, hnotV, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, hloc⟩ := hγ (c * u) hcu
    dsimp only at hcrit hnotV hsrc he0 hloc
    rw [mul_div_cancel_left₀ u hc.ne'] at hcrit hnotV hsrc he0
    let e' := scaleChart e (inv_pos.mpr hc)
    have htgt' : e'.target = Metric.ball 0 (c⁻¹ * r) := scaleChart_target (inv_pos.mpr hc) htgt
    refine ⟨hcrit, hnotV, c⁻¹ * r, e', mul_pos (inv_pos.mpr hc) hr,
      scaleChart_mem_maximalAtlas hmax _, by simpa [e'] using hsrc,
      by simp [e', he0], htgt', by simpa [e'] using hpol, fun w hw ↦ ?_, fun s hs hus ↦ ?_⟩
    · have hw_t : w ∈ e'.target := htgt'.symm ▸ hw
      have hcw_b : (c : ℂ) * w ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
        exact (lt_inv_mul_iff₀ hc).mp hw
      have hsc := coeff_scaleChart (((c : ℂ) ^ 2) • q) hmax (inv_pos.mpr hc) hw_t
      rw [QuadraticDifferential.coeff_const_smul, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_inv, inv_inv] at hsc
      have hce := hcoeff ((c : ℂ) * w) hcw_b
      rw [hce] at hsc
      have heq : (c : ℂ) ^ 2 * q.coeff e' w = (c : ℂ) ^ 2 := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hsc
      exact mul_left_cancel₀ (pow_ne_zero 2 hcC) (by simpa [mul_one] using heq)
    · have hcs : |c * s| < r := by
        rw [abs_mul, abs_of_pos hc]; exact (lt_inv_mul_iff₀ hc).mp hs
      have hmem : c * u + c * s ∈ Set.Ioo (c * a) (c * b) := by
        rw [← mul_add]; exact ⟨mul_lt_mul_of_pos_left hus.1 hc, mul_lt_mul_of_pos_left hus.2 hc⟩
      have h1 := hloc (c * s) hcs hmem
      have hdiv : (c * u + c * s) / c = u + s := by field_simp [hc.ne']
      rw [hdiv] at h1
      simpa [e', Complex.ofReal_inv, inv_inv] using h1
  · intro hγ t ht
    have hu : t / c ∈ Set.Ioo a b := ⟨(lt_div_iff₀ hc).mpr (by linarith [ht.1]),
      (div_lt_iff₀ hc).mpr (by linarith [ht.2])⟩
    obtain ⟨hcrit, hnotV, r, e, hr, hmax, hsrc, he0, htgt, hpol, hcoeff, hloc⟩ := hγ (t / c) hu
    let e' := scaleChart e hc
    have htgt' : e'.target = Metric.ball 0 (c * r) := scaleChart_target hc htgt
    refine ⟨hcrit, hnotV, c * r, e', mul_pos hc hr, scaleChart_mem_maximalAtlas hmax hc,
      by simpa [e'] using hsrc, by simp [e', he0], htgt', by simpa [e'] using hpol,
      fun w hw ↦ ?_, fun s hs hts ↦ ?_⟩
    · have hw_t : w ∈ e'.target := htgt'.symm ▸ hw
      have hcw_b : (c : ℂ)⁻¹ * w ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le, inv_mul_lt_iff₀ hc]
        exact hw
      rw [coeff_scaleChart (((c : ℂ) ^ 2) • q) hmax hc hw_t,
        QuadraticDifferential.coeff_const_smul, Pi.smul_apply, smul_eq_mul, hcoeff _ hcw_b]
      field_simp [hcC]
    · have hsc : |s / c| < r := by
        rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc]; linarith
      have hmem : t / c + s / c ∈ Set.Ioo a b := by
        rw [← add_div]; exact ⟨(lt_div_iff₀ hc).mpr (by linarith [hts.1]),
          (div_lt_iff₀ hc).mpr (by linarith [hts.2])⟩
      have h1 := hloc (s / c) hsc hmem
      rw [← add_div] at h1
      simpa [e', div_eq_inv_mul] using h1

/-- Scaling a `CriticalAtlas` by `c ^ 2` (`0 < c`): scales each vertex chart by `c ^ (2 / deg z)`
so the flat-metric radius and every edge length multiply by `c`. -/
def CriticalAtlas.smulSq [CompactSpace X] [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {hq : q.IsStrebelOn P L} {hP : 3 ≤ P.card}
    {W : StrebelWitness q P L} {V : Finset X}
    (A : CriticalAtlas hq hP W V) {c : ℝ} (hc : 0 < c) :
    CriticalAtlas (hq.smul_sq hc) hP (W.smulSq hc) V :=
  have hc2 : (c : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc.ne')
  have hord : ∀ x : X, ((((c : ℂ) ^ 2) • q).order x) = q.order x := fun _ ↦
    QuadraticDifferential.order_const_smul hc2
  have hpow_pos : ∀ z : V, 0 < c ^ ((2 : ℝ) / (A.deg z : ℝ)) := fun z ↦
    Real.rpow_pos_of_pos hc _
  { hV_zero := fun z hz ↦ A.hV_zero (by
      rw [QuadraticDifferential.mem_zeroFinset_iff (hq.smul_sq hc).meromorphicAt
        (hq.smul_sq hc).order_ne_top, hord] at hz
      exact (QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top).mpr hz)
    hV_crit := A.hV_crit
    rOf := fun z ↦ c ^ ((2 : ℝ) / (A.deg z : ℝ)) * A.rOf z
    eOf := fun z ↦ scaleChart (A.eOf z) (hpow_pos z)
    hr_pos := fun z ↦ mul_pos (hpow_pos z) (A.hr_pos z)
    he_max := fun z ↦ scaleChart_mem_maximalAtlas (A.he_max z) (hpow_pos z)
    hz_src := fun z ↦ by simpa using A.hz_src z
    he_zero := fun z ↦ by simp [A.he_zero z]
    he_tgt := fun z ↦ scaleChart_target (hpow_pos z) (A.he_tgt z)
    he_poles := fun z ↦ by simpa using A.he_poles z
    he_verts := fun z ↦ by simpa using A.he_verts z
    he_coeff := fun z w hw ↦ by
      set a : ℝ := c ^ ((2 : ℝ) / (A.deg z : ℝ))
      have ha : 0 < a := hpow_pos z
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have hdeg_pos : (0 : ℝ) < (A.deg z : ℝ) := by exact_mod_cast A.deg_pos z
      have hdeg_eq : (A.deg z : ℕ) = (q.order z.1).untop₀.toNat + 2 := rfl
      have hpow_eq : a ^ (A.deg z) = c ^ 2 := by
        rw [← Real.rpow_natCast, show a = c ^ ((2 : ℝ) / (A.deg z : ℝ)) from rfl,
          ← Real.rpow_mul hc.le, div_mul_cancel₀ _ hdeg_pos.ne']
        exact Real.rpow_two c
      have hw_t : w ∈ (scaleChart (A.eOf z) ha).target :=
        (scaleChart_target ha (A.he_tgt z)).symm ▸ hw
      have hwa : (a : ℂ)⁻¹ * w ∈ Metric.ball (0 : ℂ) (A.rOf z) := by
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, inv_mul_lt_iff₀ ha]
        exact hw
      rw [coeff_scaleChart (((c : ℂ) ^ 2) • q) (A.he_max z) ha hw_t,
        QuadraticDifferential.coeff_const_smul, Pi.smul_apply, smul_eq_mul,
        A.he_coeff z _ hwa, hord z.1]
      have hpowC : (a : ℂ) ^ ((q.order z.1).untop₀.toNat) * (a : ℂ) ^ 2 = (c : ℂ) ^ 2 := by
        rw [← pow_add, ← hdeg_eq]; exact_mod_cast hpow_eq
      rw [mul_pow, inv_pow, inv_pow]
      have hcancel : (c : ℂ) ^ 2 * ((a : ℂ) ^ (q.order z.1).untop₀.toNat)⁻¹ *
          ((a : ℂ) ^ 2)⁻¹ = 1 := by
        rw [← hpowC]; field_simp [haC]
      calc (c : ℂ) ^ 2 * (((((q.order z.1).untop₀.toNat + 2 : ℕ) : ℂ) / 2) ^ 2 *
              (((a : ℂ) ^ (q.order z.1).untop₀.toNat)⁻¹ * w ^ (q.order z.1).untop₀.toNat)) *
              ((a : ℂ) ^ 2)⁻¹
          = (((((q.order z.1).untop₀.toNat + 2 : ℕ) : ℂ) / 2) ^ 2 *
              w ^ (q.order z.1).untop₀.toNat) *
              ((c : ℂ) ^ 2 * ((a : ℂ) ^ (q.order z.1).untop₀.toNat)⁻¹ * ((a : ℂ) ^ 2)⁻¹) := by
            ring
        _ = _ := by rw [hcancel, mul_one] }

/-- Canonical ribbon-graph isomorphism `(A'.toRibbonGraph).Iso A.toRibbonGraph` scaling
every edge length by `c` when `A'` is any `CriticalAtlas` for `((c : ℂ) ^ 2) • q`. -/
theorem CriticalAtlas.exists_iso_of_smulSq [T2Space X] [CompactSpace X]
    [PreconnectedSpace X] [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {hq : q.IsStrebelOn P L} {hP : 3 ≤ P.card}
    {W : StrebelWitness q P L} {V : Finset X}
    (A : CriticalAtlas hq hP W V) {c : ℝ} (hc : 0 < c)
    {W' : StrebelWitness (((c : ℂ) ^ 2) • q) P (fun p ↦ c * L p)}
    (A' : CriticalAtlas (hq.smul_sq hc) hP W' V) :
    ∃ φ : A'.toRibbonGraph.Iso A.toRibbonGraph,
      ∀ ed : A'.toRibbonGraph.Edge, A'.edgeLen ed = c * A.edgeLen (φ.edgeEquiv ed) := by
  let As := A.smulSq hc
  have hc2 : (c : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc.ne')
  have hdeg : ∀ z : V, As.deg z = A.deg z := fun z ↦ by
    simp only [CriticalAtlas.deg_def, CriticalAtlas.ord_def,
      QuadraticDifferential.order_const_smul hc2]
  let dEquiv : As.Dart ≃ A.Dart :=
    Equiv.sigmaCongrRight fun z ↦ finCongr (hdeg z)
  have hrad : ∀ z : V, As.rad z = c * A.rad z := fun z ↦ by
    rw [As.rad_def, A.rad_def, hdeg z]
    have hk_pos : (0 : ℝ) < (A.deg z : ℝ) := by exact_mod_cast A.deg_pos z
    change (c ^ ((2 : ℝ) / (A.deg z : ℝ)) * A.rOf z) ^ ((A.deg z : ℝ) / 2) =
      c * (A.rOf z) ^ ((A.deg z : ℝ) / 2)
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hc _).le (A.hr_pos z).le,
      ← Real.rpow_mul hc.le, show (2 : ℝ) / (A.deg z : ℝ) * ((A.deg z : ℝ) / 2) = 1 by
        field_simp [hk_pos.ne'], Real.rpow_one]
  have hsec_eq : ∀ {m n : ℕ} (h : m = n) (i : Fin m) (w : ℂ),
      sectorCoord m i w = sectorCoord n (finCongr h i) w := by
    intro m n h i w; subst h; rfl
  have hray : ∀ (d : As.Dart) (t : ℝ), 0 < t →
      As.rayMap d t = A.rayMap (dEquiv d) (t / c) := by
    rintro ⟨z, j⟩ t ht
    change (A.eOf z).symm (((c ^ ((2 : ℝ) / (A.deg z : ℝ)) : ℝ) : ℂ)⁻¹ *
      sectorCoord (As.deg z) j (t : ℂ)) =
      (A.eOf z).symm (sectorCoord (A.deg z) (finCongr (hdeg z) j) ((t / c : ℝ) : ℂ))
    congr 1
    rw [hsec_eq (hdeg z) j (t : ℂ), sectorCoord_ofReal_pos _ ht,
      sectorCoord_ofReal_pos _ (div_pos ht hc), ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    rw [Real.div_rpow ht.le hc.le, show (2 : ℝ) / (A.deg z : ℝ) = (A.deg z : ℝ)⁻¹ * 2 by ring]
    ring
  have hgood : ∀ d : As.Dart, As.GoodSet d = (c * ·) '' A.GoodSet (dEquiv d) := fun d ↦ by
    ext b; constructor
    · rintro ⟨hb, γ, hγ, hEq⟩
      refine ⟨b / c, ⟨?_, fun u ↦ γ (c * u), ?_, ?_⟩, mul_div_cancel₀ b hc.ne'⟩
      · rw [hrad d.1] at hb; exact (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hb)
      · refine (isRegularTraj_smulSq_iff W V hc (a := 0) (b := b / c)
          (γ := fun u ↦ γ (c * u))).mp ?_
        rw [mul_zero, mul_div_cancel₀ b hc.ne']
        simpa only [mul_div_cancel₀ _ hc.ne'] using hγ
      · intro u hu
        have hcu : c * u ∈ Set.Ioo 0 (As.rad d.1) := by
          rw [hrad d.1]; exact ⟨mul_pos hc hu.1, mul_lt_mul_of_pos_left hu.2 hc⟩
        have h1 := hEq hcu
        rw [hray d (c * u) (mul_pos hc hu.1), mul_div_cancel_left₀ u hc.ne'] at h1
        exact h1
    · rintro ⟨b₀, ⟨hb₀, γ₀, hγ₀, hEq₀⟩, rfl⟩
      refine ⟨hrad d.1 ▸ mul_le_mul_of_nonneg_left hb₀ hc.le, fun t ↦ γ₀ (t / c), ?_, ?_⟩
      · simpa [mul_zero] using
          (isRegularTraj_smulSq_iff W V hc (a := 0) (b := b₀) (γ := γ₀)).mpr hγ₀
      · intro t ht
        have htc : t / c ∈ Set.Ioo 0 (A.rad d.1) := by
          rw [hrad d.1] at ht
          exact ⟨div_pos ht.1 hc, (div_lt_iff₀ hc).mpr (by linarith [ht.2])⟩
        dsimp only
        rw [hEq₀ htc, hray d t ht.1]
  have hlen : ∀ d : As.Dart, As.dartLen d = c * A.dartLen (dEquiv d) := fun d ↦ by
    change sSup (As.GoodSet d) = c * sSup (A.GoodSet (dEquiv d))
    rw [hgood d]
    change sSup (c • A.GoodSet (dEquiv d)) = c • sSup (A.GoodSet (dEquiv d))
    exact Real.sSup_smul_of_nonneg hc.le _
  have htraj : ∀ (d : As.Dart) (t : ℝ), t ∈ Set.Ioo 0 (As.dartLen d) →
      As.dartTraj d t = A.dartTraj (dEquiv d) (t / c) := by
    intro d t ht
    have hreg : IsRegularTraj (W.smulSq hc) V 0 (As.dartLen d)
        (fun s ↦ A.dartTraj (dEquiv d) (s / c)) := by
      rw [hlen d]
      simpa [mul_zero] using
        (isRegularTraj_smulSq_iff W V hc (a := 0) (b := A.dartLen (dEquiv d))
          (γ := A.dartTraj (dEquiv d))).mpr (A.dartTraj_isRegularTraj (dEquiv d))
    have hEq_ray : Set.EqOn (fun s ↦ A.dartTraj (dEquiv d) (s / c)) (As.rayMap d)
        (Set.Ioo 0 (As.rad d.1)) := fun s hs ↦ by
      have hsc : s / c ∈ Set.Ioo 0 (A.rad d.1) := by
        rw [hrad d.1] at hs
        exact ⟨div_pos hs.1 hc, (div_lt_iff₀ hc).mpr (by linarith [hs.2])⟩
      dsimp only
      rw [A.dartTraj_eqOn_rayMap (dEquiv d) hsc, hray d s hs.1]
    exact ((As.dartTraj_unique (As.rad_pos d.1) (As.rad_le_dartLen d) (le_refl _)
      hreg hEq_ray).2 ht).symm
  have hfinRot : ∀ {m n : ℕ} (h : m = n) (i : Fin m),
      finCongr h (finRotate m i) = finRotate n (finCongr h i) := by
    intro m n h i; subst h; rfl
  have hrot : ∀ d : As.Dart, dEquiv (As.rotPerm d) = A.rotPerm (dEquiv d) := by
    rintro ⟨z, j⟩
    refine Sigma.ext rfl (heq_of_eq (hfinRot (hdeg z) j))
  have hrev : ∀ d : As.Dart, dEquiv (As.dartRev d) = A.dartRev (dEquiv d) := fun d ↦ by
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hterm₁⟩ := As.dartTraj_terminal d
    obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hterm₂⟩ := A.dartTraj_terminal (dEquiv d)
    refine A.dart_eq_of_rayMap_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min (div_pos hδ₁_pos hc) hδ₂_pos)] with s hs
    have hcs₁ : c * s ∈ Set.Ioo 0 δ₁ :=
      ⟨mul_pos hc hs.1, (lt_div_iff₀' hc).mp (lt_of_lt_of_le hs.2 (min_le_left _ _))⟩
    have hs₂ : s ∈ Set.Ioo 0 δ₂ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
    have hsub : As.dartLen d - c * s ∈ Set.Ioo 0 (As.dartLen d) :=
      ⟨sub_pos.mpr (lt_of_lt_of_le hcs₁.2 (le_trans hδ₁_le (min_le_left _ _))),
        sub_lt_self _ (mul_pos hc hs.1)⟩
    have hdiv_sub : (As.dartLen d - c * s) / c = A.dartLen (dEquiv d) - s := by
      rw [hlen d]; field_simp [hc.ne']
    calc A.rayMap (dEquiv (As.dartRev d)) s
        = A.rayMap (dEquiv (As.dartRev d)) ((c * s) / c) := by rw [mul_div_cancel_left₀ s hc.ne']
      _ = As.rayMap (As.dartRev d) (c * s) := (hray (As.dartRev d) (c * s) (mul_pos hc hs.1)).symm
      _ = As.dartTraj d (As.dartLen d - c * s) := (hterm₁ (c * s) hcs₁).symm
      _ = A.dartTraj (dEquiv d) ((As.dartLen d - c * s) / c) := htraj d _ hsub
      _ = A.dartTraj (dEquiv d) (A.dartLen (dEquiv d) - s) := by rw [hdiv_sub]
      _ = A.rayMap (A.dartRev (dEquiv d)) s := hterm₂ s hs₂
  let ψs : As.toRibbonGraph.Iso A.toRibbonGraph :=
    { dart := dEquiv
      map_rot := fun d ↦ hrot (As.ofD d)
      map_edgeRev := fun d ↦ hrev (As.ofD d) }
  let φ₀ : A'.toRibbonGraph.Iso As.toRibbonGraph := A'.isoOfCriticalAtlas As
  have hφ₀ := A'.isMetricIso_isoOfCriticalAtlas As
  refine ⟨φ₀.trans ψs, fun ed ↦ ?_⟩
  obtain ⟨d', rfl⟩ := A'.toRibbonGraph.edgeOf_surjective ed
  have htrans_edge : (φ₀.trans ψs).edgeEquiv (A'.toRibbonGraph.edgeOf d') =
      ψs.edgeEquiv (φ₀.edgeEquiv (A'.toRibbonGraph.edgeOf d')) := by
    rw [PaperLib.RibbonGraph.Iso.edgeEquiv_edgeOf, PaperLib.RibbonGraph.Iso.trans_dart_apply,
      PaperLib.RibbonGraph.Iso.edgeEquiv_edgeOf, PaperLib.RibbonGraph.Iso.edgeEquiv_edgeOf]
  rw [htrans_edge,
    ← (PaperLib.RibbonGraph.Iso.isMetricIso_iff _ _ _).mp hφ₀ (A'.toRibbonGraph.edgeOf d'),
    PaperLib.RibbonGraph.Iso.edgeEquiv_edgeOf, PaperLib.RibbonGraph.Iso.edgeEquiv_edgeOf]
  let d := φ₀.dart d'
  change As.edgeLen (As.toRibbonGraph.edgeOf (As.toD (As.ofD d))) =
    c * A.edgeLen (A.toRibbonGraph.edgeOf (A.toD (dEquiv (As.ofD d))))
  rw [As.edgeLen_edgeOf, A.edgeLen_edgeOf]
  exact hlen (As.ofD d)

end PositiveScaling

end TauCeti.RiemannSurface

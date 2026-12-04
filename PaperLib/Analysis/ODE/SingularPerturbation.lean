module

public import PaperLib.Analysis.ODE.GlobalRay
public import PaperLib.Analysis.ODE.PeanoDissipative
public import PaperLib.Analysis.Real.DiniDeriv
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Contraction Theory and Two-Timescale Singular Perturbation for ODEs

Contraction theory on real inner product and Hilbert spaces together with two-timescale singular
perturbation theory via contraction and upper-right Dini differential comparison:

1. **Contraction theory (`ODE.IsContractingOn`)**: strictly positive strong dissipativity
   `0 < c ∧ IsOneSidedLipschitzOn v (-c) S`, trajectory contraction, and equilibrium existence,
   uniqueness, and global exponential stability via Banach contraction on the time-`1` flow map.
2. **Dini exponential comparison**: inhomogeneous and homogeneous upper-right Dini comparison
   (`ODE.le_exp_add_exp_of_upperRightDini_le`, `ODE.le_mul_exp_of_upperRightDini_le`) via
   `Real.antitoneOn_of_lowerRightDini_nonpos_off_countable`.
3. **Quasi-steady-state manifold and two-timescale well-posedness**: existence, uniqueness, and
   `(L_gx / c_fast)`-Lipschitz continuity of `κ : E → F` solving `g x (κ x) = 0`, and global
   well-posedness of `ẋ = f x y`, `ẏ = τ⁻¹ • g x y` on `WithLp 2 (E × F)`.
4. **Singular perturbation stability and boundary-layer decay**: coupled norm comparison for
   `φ(t) = ‖x t - xStar‖` and `ψ(t) = ‖y t - κ (x t)‖` yielding global exponential stability of
   `(xStar, κ xStar)` for `0 < τ < τ*`, an explicit boundary-layer decay bound, finite-time entry
   into `Z_ε = {(x, y) | ‖y - κ x‖ ≤ ε}`, and a uniform small-`τ` bound on bounded initial sets.
5. **Weighted-norm global contraction**: quadratic weighted-norm contraction for all `τ > 0` under
   uniform slow/fast contraction and `L_fy * L_gx < c_x * c_fast`, plus `IsContractingOn` of the
   rescaled product field.
6. **Concrete `[Nontrivial]` witnesses**: positive and negative witnesses on `ℝ` and
   `EuclideanSpace ℝ (Fin 2)` separating `c > 0`, small-`τ` stability, large-`τ` instability, and
   small-gain weighted contraction.

## Main declarations

* `ODE.IsContractingOn`, `ODE.isContractingOn_def`, `ODE.isContractingOn_iff`,
  `ODE.norm_sub_le_mul_exp_of_isContractingOn`, `ODE.existsUnique_eq_zero_of_isContractingOn_univ`,
  `ODE.existsUnique_equilibrium_exp_stable_of_isContractingOn_univ`
* `ODE.le_exp_add_exp_of_upperRightDini_le`, `ODE.le_mul_exp_of_upperRightDini_le`
* `ODE.norm_sub_le_div_mul_of_isContractingOn_eq_zero`, `ODE.existsUnique_quasiSteadyState`,
  `ODE.twoTimescaleField`, `ODE.isGlobalODESolutionIci_twoTimescaleField_iff`,
  `ODE.existsUnique_twoTimescale_solution`
* `ODE.singularPerturbationThreshold`, `ODE.twoTimescale_joint_equilibrium_exp_stable`,
  `ODE.twoTimescale_boundaryLayer_exp_bound`, `ODE.twoTimescale_boundaryLayer_tau_bound`,
  `ODE.twoTimescale_exists_entryTime_quasiSteadyState`, `ODE.twoTimescale_small_tau_uniform_bound`
* `ODE.weighted_norm_sq_contraction_of_twoTimescale`,
  `ODE.exists_weighted_norm_sq_contraction_of_small_gain`,
  `ODE.rescaledTwoTimescaleField`, `ODE.isContractingOn_rescaledTwoTimescaleField`
* `ODE.isContractingOn_neg_id_euclidean`, `ODE.not_isContractingOn_zero`,
  `ODE.twoTimescale_stable_witness`, `ODE.twoTimescale_large_tau_instability_witness`,
  `ODE.weighted_contraction_witness`
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped NNReal Topology RealInnerProductSpace

namespace ODE

/-! ## 1. Contraction Theory on Real Inner Product Spaces -/

section ContractionDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector field `v : E → E` is **`c`-contracting** on `S : Set E` if `0 < c` and
`IsOneSidedLipschitzOn v (-c) S`, i.e., `⟪v x - v y, x - y⟫ ≤ -c * ‖x - y‖ ^ 2` on `S`. -/
def IsContractingOn (v : E → E) (S : Set E) (c : ℝ) : Prop :=
  0 < c ∧ IsOneSidedLipschitzOn v (-c) S

/-- Defining equality for `ODE.IsContractingOn`. -/
theorem isContractingOn_def (v : E → E) (S : Set E) (c : ℝ) :
    IsContractingOn v S c = (0 < c ∧ IsOneSidedLipschitzOn v (-c) S) := rfl

/-- Unfolding characterization of `ODE.IsContractingOn`. -/
@[simp, grind =]
theorem isContractingOn_iff {v : E → E} {S : Set E} {c : ℝ} :
    IsContractingOn v S c ↔
      0 < c ∧ ∀ x ∈ S, ∀ y ∈ S, ⟪v x - v y, x - y⟫ ≤ -(c * ‖x - y‖ ^ 2) := by
  simp only [isContractingOn_def, isOneSidedLipschitzOn_iff, neg_mul]

/-- The contraction rate of a contracting vector field is strictly positive. -/
theorem IsContractingOn.pos {v : E → E} {S : Set E} {c : ℝ} (h : IsContractingOn v S c) :
    0 < c := h.1

/-- Every `c`-contracting vector field on `S` is `(-c)`-one-sided Lipschitz on `S`. -/
theorem IsContractingOn.isOneSidedLipschitzOn {v : E → E} {S : Set E} {c : ℝ}
    (h : IsContractingOn v S c) : IsOneSidedLipschitzOn v (-c) S := h.2

/-- Monotonicity of `ODE.IsContractingOn` in the contraction rate `c`. -/
theorem IsContractingOn.mono_const {v : E → E} {S : Set E} {c c' : ℝ}
    (h : IsContractingOn v S c) (hc' : 0 < c') (hle : c' ≤ c) : IsContractingOn v S c' :=
  ⟨hc', h.2.mono_const (neg_le_neg hle)⟩

/-- Restriction of a contracting vector field to a smaller subset. -/
theorem IsContractingOn.mono_set {v : E → E} {S₁ S₂ : Set E} {c : ℝ}
    (h : IsContractingOn v S₂ c) (hS : S₁ ⊆ S₂) : IsContractingOn v S₁ c :=
  ⟨h.1, h.2.mono_set hS⟩

/-- Pointwise sums of contracting vector fields add their contraction rates. -/
theorem IsContractingOn.add {v₁ v₂ : E → E} {S : Set E} {c₁ c₂ : ℝ}
    (h₁ : IsContractingOn v₁ S c₁) (h₂ : IsContractingOn v₂ S c₂) :
    IsContractingOn (fun x ↦ v₁ x + v₂ x) S (c₁ + c₂) :=
  ⟨add_pos h₁.1 h₂.1, by simpa only [neg_add] using h₁.2.add h₂.2⟩

/-- Scaling a `c`-contracting vector field by `a > 0` yields an `(a * c)`-contracting field. -/
theorem IsContractingOn.smul {v : E → E} {S : Set E} {c a : ℝ}
    (h : IsContractingOn v S c) (ha : 0 < a) : IsContractingOn (fun x ↦ a • v x) S (a * c) :=
  ⟨mul_pos ha h.1, by simpa only [mul_neg] using h.2.smul ha.le⟩

/-- The linear damping field `x ↦ -c • x` is `c`-contracting on every subset `S` for `0 < c`. -/
theorem isContractingOn_neg_smul_id {c : ℝ} (hc : 0 < c) (S : Set E) :
    IsContractingOn (fun x : E ↦ -c • x) S c :=
  ⟨hc, by simpa only [neg_smul] using isOneSidedLipschitzOn_smul_id (-c) S⟩

/-- **Trajectory contraction**: any two continuous forward solutions `x, y` on `[0, ∞)` of a
`c`-contracting vector field `v` staying in `S` obey `‖x t - y t‖ ≤ ‖x 0 - y 0‖ * exp (-c * t)`. -/
theorem norm_sub_le_mul_exp_of_isContractingOn {v : E → E} {S : Set E} {c : ℝ} {x y : ℝ → E}
    (hv : IsContractingOn v S c) (hx : ContinuousOn x (Ici 0))
    (hx' : ∀ t ∈ Ici 0, HasDerivWithinAt x (v (x t)) (Ici t) t) (hxS : ∀ t ∈ Ici 0, x t ∈ S)
    (hy : ContinuousOn y (Ici 0)) (hy' : ∀ t ∈ Ici 0, HasDerivWithinAt y (v (y t)) (Ici t) t)
    (hyS : ∀ t ∈ Ici 0, y t ∈ S) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - y t‖ ≤ ‖x 0 - y 0‖ * Real.exp (-c * t) := by
  simpa only [sub_zero] using norm_sub_le_mul_exp_of_isOneSidedLipschitzOn (v := fun _ ↦ v)
    (s := fun _ ↦ S) (L := -c) (a := 0) (b := t) (fun _ _ ↦ hv.2) (hx.mono Icc_subset_Ici_self)
    (fun s hs ↦ hx' s hs.1) (fun s hs ↦ hxS s hs.1) (hy.mono Icc_subset_Ici_self)
    (fun s hs ↦ hy' s hs.1) (fun s hs ↦ hyS s hs.1) t ⟨ht, le_rfl⟩

/-- **Global trajectory contraction** for `ODE.IsGlobalODESolutionIci` solutions. -/
theorem IsGlobalODESolutionIci.norm_sub_le_mul_exp_of_isContractingOn {v : E → E} {c : ℝ}
    {x₀ y₀ : E} {x y : ℝ → E} (hv : IsContractingOn v univ c)
    (hx : IsGlobalODESolutionIci (fun _ ↦ v) x₀ x)
    (hy : IsGlobalODESolutionIci (fun _ ↦ v) y₀ y) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - y t‖ ≤ ‖x₀ - y₀‖ * Real.exp (-c * t) := by
  simpa only [hx.apply_zero, hy.apply_zero] using ODE.norm_sub_le_mul_exp_of_isContractingOn hv
    hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt_Ici hs) (fun _ _ ↦ mem_univ _)
    hy.continuousOn (fun s hs ↦ hy.hasDerivWithinAt_Ici hs) (fun _ _ ↦ mem_univ _) ht

/-- **Equilibrium existence, uniqueness, and global exponential stability for contracting ODEs** on
a real Hilbert space: every globally Lipschitz `c`-contracting field `v` on `Set.univ` has a unique
zero `xStar`, and every global solution contracts exponentially to `xStar` at rate `c`. -/
theorem existsUnique_equilibrium_exp_stable_of_isContractingOn_univ [CompleteSpace E]
    {v : E → E} {L c : ℝ} (hv_lip : ∀ x y : E, ‖v x - v y‖ ≤ L * ‖x - y‖)
    (hv_con : IsContractingOn v univ c) :
    ∃ xStar : E, v xStar = 0 ∧ (∀ y : E, v y = 0 → y = xStar) ∧
      ∀ (x₀ : E) (x : ℝ → E), IsGlobalODESolutionIci (fun _ ↦ v) x₀ x →
        ∀ t ≥ 0, ‖x t - xStar‖ ≤ ‖x₀ - xStar‖ * Real.exp (-c * t) := by
  classical
  choose Φ hΦ_sol hΦ_uniq using fun x₀ : E ↦ existsUnique_isGlobalODESolutionIci (f := fun _ ↦ v)
    (L := fun _ ↦ max L 0) continuousOn_const (fun _ ↦ continuousOn_const)
    (fun _ _ x y ↦ (hv_lip x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _))) x₀
  have hsemi : ∀ (x₀ : E) {t s : ℝ}, 0 ≤ t → 0 ≤ s → Φ x₀ (t + s) = Φ (Φ x₀ s) t :=
    fun x₀ {t s} ht hs ↦ by
      have hm : MapsTo (fun u : ℝ ↦ u + s) (Ici 0) (Ici 0) := fun _ hu ↦ add_nonneg hu hs
      have hsh : IsGlobalODESolutionIci (fun _ ↦ v) (Φ x₀ s) (fun u ↦ Φ x₀ (u + s)) :=
        ⟨(hΦ_sol x₀).continuousOn.comp (continuous_id.add continuous_const).continuousOn hm,
          by simp, fun u hu ↦ by
            simpa only [one_smul, Function.comp_def] using
              ((hΦ_sol x₀).hasDerivWithinAt (hm hu)).scomp u
                ((hasDerivAt_id' u).add_const s).hasDerivWithinAt hm⟩
      exact hΦ_uniq (Φ x₀ s) (fun u ↦ Φ x₀ (u + s)) hsh ht
  let T : E → E := fun x₀ ↦ Φ x₀ 1
  let K : ℝ≥0 := ⟨Real.exp (-c), (Real.exp_pos _).le⟩
  have hT_con : ContractingWith K T := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv_con.1),
      LipschitzWith.of_dist_le_mul fun x₀ y₀ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have h := (hΦ_sol x₀).norm_sub_le_mul_exp_of_isContractingOn hv_con (hΦ_sol y₀) zero_le_one
    rw [mul_one, mul_comm] at h; exact h
  let xStar : E := hT_con.fixedPoint T
  have hxStar_fix : T xStar = xStar := hT_con.fixedPoint_isFixedPt
  have hflow_const : ∀ t ≥ (0 : ℝ), Φ xStar t = xStar := fun t ht ↦ hT_con.fixedPoint_unique <| by
    change Φ (Φ xStar t) 1 = Φ xStar t
    calc Φ (Φ xStar t) 1 = Φ xStar (1 + t) := (hsemi xStar zero_le_one ht).symm
      _ = Φ xStar (t + 1) := by rw [add_comm]
      _ = Φ (Φ xStar 1) t := hsemi xStar ht zero_le_one
      _ = Φ xStar t := by rw [show Φ xStar 1 = xStar from hxStar_fix]
  have hv_zero : v xStar = 0 := by
    have h1 := (hΦ_sol xStar).hasDerivAt zero_lt_one
    have h2 : HasDerivAt (Φ xStar) 0 1 := (hasDerivAt_const 1 xStar).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ici_mem_nhds zero_lt_one) fun t ht ↦ hflow_const t ht)
    rw [← hflow_const 1 zero_le_one]; exact h1.unique h2
  refine ⟨xStar, hv_zero, fun y hy ↦ eq_of_isOneSidedLipschitzOn_neg_of_apply_eq_zero hv_con.2
    hv_con.1 (mem_univ _) hv_zero (mem_univ _) hy, fun x₀ x hx t ht ↦ ?_⟩
  simpa only [hx.apply_zero, sub_zero] using
    norm_sub_equilibrium_le_mul_exp_of_isOneSidedLipschitzOn hv_con.2 hv_zero hx.continuousOn
      (fun s hs ↦ hx.hasDerivWithinAt_Ici hs) ht

/-- **Equilibrium existence and uniqueness for contracting ODEs** on a real Hilbert space. -/
theorem existsUnique_eq_zero_of_isContractingOn_univ [CompleteSpace E] {v : E → E} {L c : ℝ}
    (hv_lip : ∀ x y : E, ‖v x - v y‖ ≤ L * ‖x - y‖) (hv_con : IsContractingOn v univ c) :
    ∃! xStar : E, v xStar = 0 := by
  obtain ⟨xStar, hx0, huniq, _⟩ :=
    existsUnique_equilibrium_exp_stable_of_isContractingOn_univ hv_lip hv_con
  exact ⟨xStar, hx0, huniq⟩

end ContractionDefs

/-! ## 2. Dini Exponential Differential Comparison -/

section DiniComparison

private lemma upperRightDini_le_zero_of_forall_pos {f : ℝ → ℝ} {t : ℝ}
    (h : ∀ r : ℝ, 0 < r → ∀ᶠ s in 𝓝[>] t, slope f t s < r) : Real.upperRightDini f t ≤ 0 := by
  by_contra hnot
  obtain ⟨r, hr0, hr_lt⟩ := EReal.exists_between_coe_real (not_le.mp hnot)
  exact not_le_of_gt hr_lt <| Filter.limsup_le_of_le (by isBoundedDefault)
    ((h r (EReal.coe_pos.mp hr0)).mono fun _ hs ↦ EReal.coe_le_coe_iff.mpr hs.le)

private lemma upperRightDini_le_of_eventually_le_tendsto {f g : ℝ → ℝ} {t L B : ℝ}
    (hle : ∀ᶠ s in 𝓝[>] t, slope f t s ≤ g s) (hg : Tendsto g (𝓝[>] t) (𝓝 L)) (hLB : L ≤ B) :
    Real.upperRightDini f t ≤ (B : EReal) :=
  (Filter.limsup_le_limsup (hle.mono fun _ hs ↦ EReal.coe_le_coe_iff.mpr hs)
    (by isBoundedDefault) (by isBoundedDefault)).trans <|
    (EReal.tendsto_coe.mpr hg).limsup_eq.trans_le (EReal.coe_le_coe_iff.mpr hLB)

/-- **Inhomogeneous upper-right Dini exponential comparison**: if `u` is continuous on `[0, ∞)`,
`lam < d`, and `Real.upperRightDini u t ≤ -d * u t + A * exp (-lam * t)` on `[0, ∞)`, then
`u t ≤ u 0 * exp (-d * t) + (A / (d - lam)) * (exp (-lam * t) - exp (-d * t))` for all `t ≥ 0`. -/
theorem le_exp_add_exp_of_upperRightDini_le {u : ℝ → ℝ} {d A lam : ℝ} (hlam : lam < d)
    (hu_cont : ContinuousOn u (Ici 0))
    (hu_dini : ∀ t ∈ Ici 0,
      Real.upperRightDini u t ≤ ((-d * u t + A * Real.exp (-lam * t) : ℝ) : EReal))
    {t : ℝ} (ht : 0 ≤ t) :
    u t ≤ u 0 * Real.exp (-d * t) +
      (A / (d - lam)) * (Real.exp (-lam * t) - Real.exp (-d * t)) := by
  have hdl : 0 < d - lam := sub_pos.mpr hlam
  let p : ℝ → ℝ := fun s ↦ Real.exp (d * s)
  let q : ℝ → ℝ := fun s ↦ (A / (d - lam)) * Real.exp ((d - lam) * s)
  let F : ℝ → ℝ := fun s ↦ p s * u s - q s
  have hF_cont : ContinuousOn F (Ici 0) :=
    ((Continuous.continuousOn (by fun_prop)).mul hu_cont).sub
      (Continuous.continuousOn (by fun_prop))
  have hF_dini : ∀ x ∈ Ici (0 : ℝ) \ (∅ : Set ℝ), Real.lowerRightDini F x ≤ 0 := by
    intro x hx
    refine (Real.lowerRightDini_le_upperRightDini F x).trans
      (upperRightDini_le_zero_of_forall_pos fun r hr ↦ ?_)
    let M : ℝ := -d * u x + A * Real.exp (-lam * x); let δ : ℝ := r / (2 * p x)
    have hpx : 0 < p x := Real.exp_pos _; have hδ : 0 < δ := div_pos hr (mul_pos zero_lt_two hpx)
    have hev_u : ∀ᶠ s in 𝓝[>] x, slope u x s < M + δ :=
      (Filter.eventually_lt_of_limsup_lt
        ((hu_dini x hx.1).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith)))
        (by isBoundedDefault)).mono fun _ hs ↦ EReal.coe_lt_coe_iff.mp hs
    have hp_d : HasDerivAt p (d * p x) x := by
      simpa [p, mul_comm] using ((hasDerivAt_id x).const_mul d).exp
    have hq_d : HasDerivAt q (A * Real.exp ((d - lam) * x)) x := by
      have h1 : HasDerivAt (fun s ↦ Real.exp ((d - lam) * s))
          ((d - lam) * Real.exp ((d - lam) * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (d - lam)).exp
      refine (h1.const_mul (A / (d - lam))).congr_deriv ?_; field_simp [hdl.ne']
    have hmono : 𝓝[>] x ≤ 𝓝[≠] x := nhdsWithin_mono x fun _ (h : x < _) ↦ ne_of_gt h
    have hrhs_t : Tendsto (fun s ↦ p s * (M + δ) + slope p x s * u x - slope q x s) (𝓝[>] x)
        (𝓝 (p x * (M + δ) + (d * p x) * u x - A * Real.exp ((d - lam) * x))) :=
      (((hp_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul_const (M + δ)).add
        ((hasDerivAt_iff_tendsto_slope.mp hp_d).mono_left hmono |>.mul_const (u x))).sub
        ((hasDerivAt_iff_tendsto_slope.mp hq_d).mono_left hmono)
    have hlim_eq : p x * (M + δ) + (d * p x) * u x - A * Real.exp ((d - lam) * x) = r / 2 := by
      have h1 : p x * Real.exp (-lam * x) = Real.exp ((d - lam) * x) := by
        dsimp [p]; rw [← Real.exp_add]; congr 1; ring
      have h2 : p x * δ = r / 2 := by dsimp [δ]; field_simp [hpx.ne']
      calc p x * (M + δ) + (d * p x) * u x - A * Real.exp ((d - lam) * x)
        _ = A * (p x * Real.exp (-lam * x)) - A * Real.exp ((d - lam) * x) + p x * δ := by
            dsimp [M]; ring
        _ = r / 2 := by rw [h1, sub_self, zero_add, h2]
    rw [hlim_eq] at hrhs_t
    filter_upwards [hev_u, hrhs_t.eventually (Iio_mem_nhds (half_lt_self hr)),
      self_mem_nhdsWithin] with s hsu hs_lt (hxs : x < s)
    have hslope_eq : slope F x s = p s * slope u x s + slope p x s * u x - slope q x s := by
      have hne : s - x ≠ 0 := sub_ne_zero.mpr hxs.ne'
      simp only [slope_def_field, F]; field_simp [hne]; ring
    linarith [mul_lt_mul_of_pos_left hsu (Real.exp_pos (d * s))]
  have hle : F t ≤ u 0 - A / (d - lam) := by
    simpa [F, p, q] using Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Ici 0)
      hF_cont countable_empty hF_dini (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-d * t)).le
  have h1 : p t * u t * Real.exp (-d * t) = u t := by
    dsimp [p]; rw [mul_right_comm, ← Real.exp_add, show d * t + -d * t = 0 by ring,
      Real.exp_zero, one_mul]
  have h2 : q t * Real.exp (-d * t) = (A / (d - lam)) * Real.exp (-lam * t) := by
    dsimp [q]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [show F t * Real.exp (-d * t) = u t - (A / (d - lam)) * Real.exp (-lam * t) by
    dsimp [F]; rw [sub_mul, h1, h2]] at hmul
  linarith

/-- **Homogeneous upper-right Dini exponential comparison**: `u t ≤ u 0 * exp (-d * t)`. -/
theorem le_mul_exp_of_upperRightDini_le {u : ℝ → ℝ} {d : ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu_dini : ∀ t ∈ Ici 0, Real.upperRightDini u t ≤ ((-d * u t : ℝ) : EReal))
    {t : ℝ} (ht : 0 ≤ t) : u t ≤ u 0 * Real.exp (-d * t) := by
  simpa only [zero_div, zero_mul, add_zero] using le_exp_add_exp_of_upperRightDini_le (u := u)
    (d := d) (A := 0) (lam := d - 1) (by linarith) hu_cont
    (fun s hs ↦ by simpa only [zero_mul, add_zero] using hu_dini s hs) ht

end DiniComparison

/-! ## 3. Quasi-Steady-State Manifold and Two-Timescale Global Well-Posedness -/

section QuasiSteadyState

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Lipschitz regularity of the quasi-steady-state map**: any map `κ : E → F` solving
`g x (κ x) = 0` for `L_gx`-Lipschitz-in-`x`, uniformly `c_fast`-contracting-in-`y` `g` is
`(L_gx / c_fast)`-Lipschitz. -/
theorem norm_sub_le_div_mul_of_isContractingOn_eq_zero {g : E → F → F} {κ : E → F}
    {L_gx c_fast : ℝ} (hg_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L_gx * ‖x₁ - x₂‖)
    (hg_con : ∀ x, IsContractingOn (g x) univ c_fast) (hκ : ∀ x, g x (κ x) = 0) (x₁ x₂ : E) :
    ‖κ x₁ - κ x₂‖ ≤ (L_gx / c_fast) * ‖x₁ - x₂‖ := by
  have hc : 0 < c_fast := (hg_con x₁).1
  by_cases h0 : ‖κ x₁ - κ x₂‖ = 0
  · rw [h0, div_mul_eq_mul_div]
    exact div_nonneg ((norm_nonneg _).trans (hg_x x₁ x₂ (κ x₂))) hc.le
  · have hpos : 0 < ‖κ x₁ - κ x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hcon := (hg_con x₁).2 (κ x₁) (mem_univ _) (κ x₂) (mem_univ _)
    rw [show g x₁ (κ x₁) - g x₁ (κ x₂) = -(g x₁ (κ x₂) - g x₂ (κ x₂)) by
      rw [hκ x₁, hκ x₂]; abel, inner_neg_left] at hcon
    have hcs := (real_inner_le_norm (g x₁ (κ x₂) - g x₂ (κ x₂)) (κ x₁ - κ x₂)).trans
      (mul_le_mul_of_nonneg_right (hg_x x₁ x₂ (κ x₂)) hpos.le)
    have hle : c_fast * ‖κ x₁ - κ x₂‖ ≤ L_gx * ‖x₁ - x₂‖ :=
      le_of_mul_le_mul_right (by nlinarith) hpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith

/-- **Existence, uniqueness, and Lipschitz regularity of the quasi-steady-state manifold** on a
real Hilbert space `F`. -/
theorem existsUnique_quasiSteadyState [CompleteSpace F] {g : E → F → F} {L_gx L_gy c_fast : ℝ}
    (hg_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L_gx * ‖x₁ - x₂‖)
    (hg_y : ∀ x y₁ y₂, ‖g x y₁ - g x y₂‖ ≤ L_gy * ‖y₁ - y₂‖)
    (hg_con : ∀ x, IsContractingOn (g x) univ c_fast) :
    ∃ κ : E → F, (∀ x, g x (κ x) = 0) ∧
      (∀ κ' : E → F, (∀ x, g x (κ' x) = 0) → κ' = κ) ∧
      ∀ x₁ x₂, ‖κ x₁ - κ x₂‖ ≤ (L_gx / c_fast) * ‖x₁ - x₂‖ := by
  classical
  choose κ hκ_zero hκ_uniq using fun x : E ↦
    existsUnique_eq_zero_of_isContractingOn_univ (hg_y x) (hg_con x)
  exact ⟨κ, hκ_zero, fun κ' hκ' ↦ funext fun x ↦ hκ_uniq x (κ' x) (hκ' x),
    norm_sub_le_div_mul_of_isContractingOn_eq_zero hg_x hg_con hκ_zero⟩

end QuasiSteadyState

section TwoTimescaleFieldDefs

variable {E F : Type*} [SMul ℝ F]

/-- The coupled two-timescale vector field `(x, y) ↦ (f x y, τ⁻¹ • g x y)` on `WithLp 2 (E × F)`. -/
noncomputable def twoTimescaleField (f : E → F → E) (g : E → F → F) (τ : ℝ) :
    WithLp 2 (E × F) → WithLp 2 (E × F) :=
  fun z ↦ WithLp.toLp 2 (f (WithLp.ofLp z).1 (WithLp.ofLp z).2,
    τ⁻¹ • g (WithLp.ofLp z).1 (WithLp.ofLp z).2)

/-- Defining equality for `ODE.twoTimescaleField`. -/
theorem twoTimescaleField_def (f : E → F → E) (g : E → F → F) (τ : ℝ) (z : WithLp 2 (E × F)) :
    twoTimescaleField f g τ z = WithLp.toLp 2 (f (WithLp.ofLp z).1 (WithLp.ofLp z).2,
      τ⁻¹ • g (WithLp.ofLp z).1 (WithLp.ofLp z).2) := rfl

/-- Evaluation formula for `ODE.twoTimescaleField`. -/
@[simp, grind =]
theorem twoTimescaleField_apply (f : E → F → E) (g : E → F → F) (τ : ℝ) (x : E) (y : F) :
    twoTimescaleField f g τ (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (f x y, τ⁻¹ • g x y) := rfl

/-- The `√w`-rescaled two-timescale vector field on `WithLp 2 (E × F)`, conjugate to
`ODE.twoTimescaleField f g τ` via `(x, y) ↦ (x, √w • y)`. -/
noncomputable def rescaledTwoTimescaleField (f : E → F → E) (g : E → F → F) (τ w : ℝ) :
    WithLp 2 (E × F) → WithLp 2 (E × F) :=
  fun z ↦ WithLp.toLp 2 (f (WithLp.ofLp z).1 ((Real.sqrt w)⁻¹ • (WithLp.ofLp z).2),
    (Real.sqrt w / τ) • g (WithLp.ofLp z).1 ((Real.sqrt w)⁻¹ • (WithLp.ofLp z).2))

/-- Defining equality for `ODE.rescaledTwoTimescaleField`. -/
theorem rescaledTwoTimescaleField_def (f : E → F → E) (g : E → F → F) (τ w : ℝ)
    (z : WithLp 2 (E × F)) :
    rescaledTwoTimescaleField f g τ w z =
      WithLp.toLp 2 (f (WithLp.ofLp z).1 ((Real.sqrt w)⁻¹ • (WithLp.ofLp z).2),
        (Real.sqrt w / τ) • g (WithLp.ofLp z).1 ((Real.sqrt w)⁻¹ • (WithLp.ofLp z).2)) := rfl

/-- Evaluation formula for `ODE.rescaledTwoTimescaleField`. -/
@[simp, grind =]
theorem rescaledTwoTimescaleField_apply (f : E → F → E) (g : E → F → F) (τ w : ℝ) (x : E) (y : F) :
    rescaledTwoTimescaleField f g τ w (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (f x ((Real.sqrt w)⁻¹ • y), (Real.sqrt w / τ) • g x ((Real.sqrt w)⁻¹ • y)) :=
  rfl

end TwoTimescaleFieldDefs

section TwoTimescaleWellPosed

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Component characterization of global solutions on `[0, ∞)` of `ODE.twoTimescaleField`. -/
theorem isGlobalODESolutionIci_twoTimescaleField_iff {f : E → F → E} {g : E → F → F} {τ : ℝ}
    {x₀ : E} {y₀ : F} {x : ℝ → E} {y : ℝ → F} :
    IsGlobalODESolutionIci (fun _ ↦ twoTimescaleField f g τ) (WithLp.toLp 2 (x₀, y₀))
        (fun t ↦ WithLp.toLp 2 (x t, y t)) ↔
      ContinuousOn x (Ici 0) ∧ ContinuousOn y (Ici 0) ∧ x 0 = x₀ ∧ y 0 = y₀ ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t) (y t)) (Ici 0) t) ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt y (τ⁻¹ • g (x t) (y t)) (Ici 0) t) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  constructor
  · intro h
    have hprod := e.continuous.comp_continuousOn h.continuousOn
    have h0 : (x 0, y 0) = (x₀, y₀) := congrArg WithLp.ofLp h.apply_zero
    exact ⟨continuous_fst.comp_continuousOn hprod, continuous_snd.comp_continuousOn hprod,
      congrArg Prod.fst h0, congrArg Prod.snd h0,
      fun t ht ↦ (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t
        (e.hasFDerivAt.comp_hasDerivWithinAt t (h.hasDerivWithinAt ht)),
      fun t ht ↦ (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t
        (e.hasFDerivAt.comp_hasDerivWithinAt t (h.hasDerivWithinAt ht))⟩
  · rintro ⟨hx_cont, hy_cont, hx0, hy0, hxd, hyd⟩
    exact ⟨e.symm.continuous.comp_continuousOn (hx_cont.prodMk hy_cont), by simp [hx0, hy0],
      fun t ht ↦ e.symm.hasFDerivAt.comp_hasDerivWithinAt t ((hxd t ht).prodMk (hyd t ht))⟩

/-- **Global existence and uniqueness for the two-timescale ODE** on `WithLp 2 (E × F)` for every
`τ > 0` and globally Lipschitz `f`, `g`. -/
theorem existsUnique_twoTimescale_solution [CompleteSpace E] [CompleteSpace F]
    {f : E → F → E} {g : E → F → F} {L_fx L_fy L_gx L_gy τ : ℝ}
    (hL_fx : 0 ≤ L_fx) (hL_fy : 0 ≤ L_fy) (hL_gx : 0 ≤ L_gx) (hL_gy : 0 ≤ L_gy) (hτ : 0 < τ)
    (hf_x : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ L_fx * ‖x₁ - x₂‖)
    (hf_y : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hg_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L_gx * ‖x₁ - x₂‖)
    (hg_y : ∀ x y₁ y₂, ‖g x y₁ - g x y₂‖ ≤ L_gy * ‖y₁ - y₂‖) (x₀ : E) (y₀ : F) :
    ∃ z : ℝ → WithLp 2 (E × F),
      IsGlobalODESolutionIci (fun _ ↦ twoTimescaleField f g τ) (WithLp.toLp 2 (x₀, y₀)) z ∧
      ∀ w : ℝ → WithLp 2 (E × F),
        IsGlobalODESolutionIci (fun _ ↦ twoTimescaleField f g τ) (WithLp.toLp 2 (x₀, y₀)) w →
        EqOn w z (Ici 0) := by
  let L : ℝ := L_fx + L_fy + τ⁻¹ * (L_gx + L_gy)
  refine existsUnique_isGlobalODESolutionIci (f := fun _ ↦ twoTimescaleField f g τ)
    (L := fun _ ↦ L) continuousOn_const (fun _ ↦ continuousOn_const) (fun _ _ u v ↦ ?_)
    (WithLp.toLp 2 (x₀, y₀))
  have hfst : ‖u.fst - v.fst‖ ≤ ‖u - v‖ := le_of_sq_le_sq
    (by rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst]; linarith [sq_nonneg ‖(u - v).snd‖])
    (norm_nonneg _)
  have hsnd : ‖u.snd - v.snd‖ ≤ ‖u - v‖ := le_of_sq_le_sq
    (by rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_snd]; linarith [sq_nonneg ‖(u - v).fst‖])
    (norm_nonneg _)
  have hf_bd : ‖f u.fst u.snd - f v.fst v.snd‖ ≤ (L_fx + L_fy) * ‖u - v‖ := by
    calc ‖f u.fst u.snd - f v.fst v.snd‖
      _ ≤ ‖f u.fst u.snd - f v.fst u.snd‖ + ‖f v.fst u.snd - f v.fst v.snd‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L_fx * ‖u - v‖ + L_fy * ‖u - v‖ := add_le_add
          ((hf_x _ _ _).trans (mul_le_mul_of_nonneg_left hfst hL_fx))
          ((hf_y _ _ _).trans (mul_le_mul_of_nonneg_left hsnd hL_fy))
      _ = (L_fx + L_fy) * ‖u - v‖ := by ring
  have hg_bd : ‖τ⁻¹ • g u.fst u.snd - τ⁻¹ • g v.fst v.snd‖ ≤ τ⁻¹ * (L_gx + L_gy) * ‖u - v‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
    have h1 : ‖g u.fst u.snd - g v.fst v.snd‖ ≤ (L_gx + L_gy) * ‖u - v‖ := by
      calc ‖g u.fst u.snd - g v.fst v.snd‖
        _ ≤ ‖g u.fst u.snd - g v.fst u.snd‖ + ‖g v.fst u.snd - g v.fst v.snd‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ L_gx * ‖u - v‖ + L_gy * ‖u - v‖ := add_le_add
            ((hg_x _ _ _).trans (mul_le_mul_of_nonneg_left hfst hL_gx))
            ((hg_y _ _ _).trans (mul_le_mul_of_nonneg_left hsnd hL_gy))
        _ = (L_gx + L_gy) * ‖u - v‖ := by ring
    linarith [mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hτ.le)]
  have hsub : ‖twoTimescaleField f g τ u - twoTimescaleField f g τ v‖ ≤
      ‖f u.fst u.snd - f v.fst v.snd‖ + ‖τ⁻¹ • g u.fst u.snd - τ⁻¹ • g v.fst v.snd‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖f u.fst u.snd - f v.fst v.snd‖ ^ 2 + ‖τ⁻¹ • g u.fst u.snd - τ⁻¹ • g v.fst v.snd‖ ^ 2 ≤ _
    nlinarith [norm_nonneg (f u.fst u.snd - f v.fst v.snd),
      norm_nonneg (τ⁻¹ • g u.fst u.snd - τ⁻¹ • g v.fst v.snd)]
  calc ‖twoTimescaleField f g τ u - twoTimescaleField f g τ v‖
    _ ≤ (L_fx + L_fy) * ‖u - v‖ + τ⁻¹ * (L_gx + L_gy) * ‖u - v‖ :=
        hsub.trans (add_le_add hf_bd hg_bd)
    _ = L * ‖u - v‖ := by dsimp [L]; ring

end TwoTimescaleWellPosed

/-! ## 4. Two-Timescale Singular Perturbation Stability and Boundary-Layer Decay -/

section SingularPerturbation

/-- Explicit timescale stability threshold
`τ* = c_slow * c_fast / ((L_gx / c_fast) * L_fy * (c_slow + L_fx + L_fy * (L_gx / c_fast)))`
for coupled contracting two-timescale ODEs with nonzero cross-coupling (`0 < L_gx`, `0 < L_fy`). -/
noncomputable def singularPerturbationThreshold (c_slow c_fast L_fx L_fy L_gx : ℝ) : ℝ :=
  c_slow * c_fast / ((L_gx / c_fast) * L_fy * (c_slow + L_fx + L_fy * (L_gx / c_fast)))

/-- Defining equality for `ODE.singularPerturbationThreshold`. -/
theorem singularPerturbationThreshold_def (c_slow c_fast L_fx L_fy L_gx : ℝ) :
    singularPerturbationThreshold c_slow c_fast L_fx L_fy L_gx =
      c_slow * c_fast / ((L_gx / c_fast) * L_fy * (c_slow + L_fx + L_fy * (L_gx / c_fast))) := rfl

/-- Characterization of `τ < ODE.singularPerturbationThreshold` as the denominator-free algebraic
smallness inequality when `0 < c_slow`, `0 < c_fast`, `0 ≤ L_fx`, `0 < L_fy`, and `0 < L_gx`. -/
theorem lt_singularPerturbationThreshold_iff {c_slow c_fast L_fx L_fy L_gx τ : ℝ}
    (hc_slow : 0 < c_slow) (hc_fast : 0 < c_fast) (hL_fx : 0 ≤ L_fx)
    (hL_fy : 0 < L_fy) (hL_gx : 0 < L_gx) :
    τ < singularPerturbationThreshold c_slow c_fast L_fx L_fy L_gx ↔
      τ * ((L_gx / c_fast) * L_fy * (c_slow + L_fx + L_fy * (L_gx / c_fast))) <
        c_slow * c_fast := by
  have hden : 0 < (L_gx / c_fast) * L_fy * (c_slow + L_fx + L_fy * (L_gx / c_fast)) := by
    positivity
  rw [singularPerturbationThreshold_def, lt_div_iff₀ hden]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
private lemma normTangentPos_slow_le {f : E → F → E} {κ : E → F} {xStar : E} {L_fy c_slow : ℝ}
    (hf_y : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hred : IsContractingOn (fun x ↦ f x (κ x)) univ c_slow) (hf_eq : f xStar (κ xStar) = 0)
    (x : E) (y : F) :
    NormedSpace.normTangentPos (x - xStar) (f x y) ≤ -c_slow * ‖x - xStar‖ + L_fy * ‖y - κ x‖ := by
  by_cases h0 : x - xStar = 0
  · have hx : x = xStar := sub_eq_zero.mp h0
    rw [h0, NormedSpace.normTangentPos_zero_left, norm_zero, mul_zero, zero_add, hx,
      show f xStar y = f xStar y - f xStar (κ xStar) by rw [hf_eq, sub_zero]]
    exact hf_y xStar y (κ xStar)
  · have hpos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr h0
    rw [normTangentPos_eq_inner_div_norm h0, div_le_iff₀ hpos, real_inner_comm]
    rw [show f x y = (f x (κ x) - f xStar (κ xStar)) + (f x y - f x (κ x)) by rw [hf_eq]; abel,
      inner_add_left]
    have h1 := hred.2 x (mem_univ _) xStar (mem_univ _)
    have h2 := (real_inner_le_norm (f x y - f x (κ x)) (x - xStar)).trans
      (mul_le_mul_of_nonneg_right (hf_y x y (κ x)) hpos.le)
    nlinarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma normTangentPos_fast_le {g : E → F → F} {κ : E → F} {c_fast τ : ℝ} (hτ : 0 < τ)
    (hg_con : ∀ x, IsContractingOn (g x) univ c_fast) (hκ : ∀ x, g x (κ x) = 0) (x : E) (y : F) :
    NormedSpace.normTangentPos (y - κ x) (τ⁻¹ • g x y) ≤ -(c_fast / τ) * ‖y - κ x‖ := by
  by_cases h0 : y - κ x = 0
  · rw [h0, NormedSpace.normTangentPos_zero_left, sub_eq_zero.mp h0, hκ x, smul_zero, norm_zero,
      mul_zero]
  · have hpos : 0 < ‖y - κ x‖ := norm_pos_iff.mpr h0
    rw [normTangentPos_eq_inner_div_norm h0, div_le_iff₀ hpos, real_inner_comm,
      inner_smul_left, conj_trivial]
    have hcon := (hg_con x).2 y (mem_univ _) (κ x) (mem_univ _)
    rw [hκ x, sub_zero] at hcon
    have hmul := mul_le_mul_of_nonneg_left hcon (inv_nonneg.mpr hτ.le)
    have hrhs : τ⁻¹ * (-c_fast * ‖y - κ x‖ ^ 2) = -(c_fast / τ) * ‖y - κ x‖ * ‖y - κ x‖ := by
      field_simp [hτ.ne']
    linarith

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
private lemma norm_slow_field_le {f : E → F → E} {κ : E → F} {xStar : E} {L_fx L_fy L_κ : ℝ}
    (hL_fy : 0 ≤ L_fy) (hf_x : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ L_fx * ‖x₁ - x₂‖)
    (hf_y : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hκ_lip : ∀ x₁ x₂, ‖κ x₁ - κ x₂‖ ≤ L_κ * ‖x₁ - x₂‖) (hf_eq : f xStar (κ xStar) = 0)
    (x : E) (y : F) :
    ‖f x y‖ ≤ (L_fx + L_fy * L_κ) * ‖x - xStar‖ + L_fy * ‖y - κ x‖ := by
  have h1 : ‖f x y‖ ≤ ‖f x y - f x (κ x)‖ + (‖f x (κ x) - f xStar (κ x)‖ +
      ‖f xStar (κ x) - f xStar (κ xStar)‖) := by
    calc ‖f x y‖ = ‖(f x y - f x (κ x)) + ((f x (κ x) - f xStar (κ x)) +
          (f xStar (κ x) - f xStar (κ xStar)))‖ := by rw [hf_eq]; congr 1; abel
      _ ≤ ‖f x y - f x (κ x)‖ + ‖(f x (κ x) - f xStar (κ x)) +
          (f xStar (κ x) - f xStar (κ xStar))‖ := norm_add_le _ _
      _ ≤ ‖f x y - f x (κ x)‖ + (‖f x (κ x) - f xStar (κ x)‖ +
          ‖f xStar (κ x) - f xStar (κ xStar)‖) := add_le_add le_rfl (norm_add_le _ _)
  have h2 := hf_y x y (κ x); have h3 := hf_x x xStar (κ x)
  have h4 := (hf_y xStar (κ x) (κ xStar)).trans (mul_le_mul_of_nonneg_left (hκ_lip x xStar) hL_fy)
  linarith

omit [InnerProductSpace ℝ F] in
private lemma slope_psi_le {x : ℝ → E} {y : ℝ → F} {κ : E → F} {L_κ t s : ℝ}
    (hκ_lip : ∀ x₁ x₂, ‖κ x₁ - κ x₂‖ ≤ L_κ * ‖x₁ - x₂‖) (hts : t < s) :
    slope (fun u ↦ ‖y u - κ (x u)‖) t s ≤
      slope (fun u ↦ ‖y u - κ (x t)‖) t s + L_κ * ‖slope x t s‖ := by
  have hpos : 0 < s - t := sub_pos.mpr hts
  have htri : ‖y s - κ (x s)‖ ≤ ‖y s - κ (x t)‖ + ‖κ (x s) - κ (x t)‖ := by
    rw [show y s - κ (x s) = (y s - κ (x t)) - (κ (x s) - κ (x t)) by abel]; exact norm_sub_le _ _
  have hnorm_slope : ‖slope x t s‖ = ‖x s - x t‖ / (s - t) := by
    rw [slope_def_module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
  rw [slope_def_field, slope_def_field, hnorm_slope, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith [hκ_lip (x s) (x t)]) hpos.le

private lemma tendsto_slope_fast_bound {f : E → F → E} {g : E → F → F} {κ : E → F}
    {x : ℝ → E} {y : ℝ → F} {L_κ τ t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    (hxd : HasDerivWithinAt x (f (x t) (y t)) (Ici 0) t)
    (hyd : HasDerivWithinAt y (τ⁻¹ • g (x t) (y t)) (Ici 0) t) :
    Tendsto (fun s ↦ slope (fun u ↦ ‖y u - κ (x t)‖) t s + L_κ * ‖slope x t s‖) (𝓝[>] t)
      (𝓝 (NormedSpace.normTangentPos (y t - κ (x t)) (τ⁻¹ • g (x t) (y t)) +
        L_κ * ‖f (x t) (y t)‖)) := by
  have hsub : Ioi t ⊆ Ici t \ {t} := fun _ (hs : t < _) ↦ ⟨hs.le, ne_of_gt hs⟩
  have hq_d := hasDerivWithinAt_norm ((hyd.mono (Ici_subset_Ici.mpr ht)).sub_const (κ (x t)))
  exact ((hasDerivWithinAt_iff_tendsto_slope.mp hq_d).mono_left (nhdsWithin_mono t hsub)).add
    (((hasDerivWithinAt_iff_tendsto_slope.mp (hxd.mono (Ici_subset_Ici.mpr ht))).mono_left
      (nhdsWithin_mono t hsub)).norm.const_mul L_κ)

private lemma singpert_rates_aux {c_slow c_fast L_fx L_fy L_gx τ : ℝ}
    (hc_slow : 0 < c_slow) (hc_fast : 0 < c_fast) (hL_fx : 0 ≤ L_fx) (hL_fy : 0 ≤ L_fy)
    (hL_gx : 0 ≤ L_gx) (hτ : 0 < τ)
    (hτ_small : τ * ((L_gx / c_fast) * L_fy * (c_slow + (L_fx + L_fy * (L_gx / c_fast)))) <
      c_slow * c_fast) :
    let L_κ := L_gx / c_fast; let L_red := L_fx + L_fy * L_κ
    let d := c_fast / τ - L_κ * L_fy; let η := (c_slow + L_fy) / (d + L_κ * L_red)
    let lam := (c_slow * d - L_fy * (L_κ * L_red)) / max (c_slow + L_fy) (d + L_κ * L_red)
    0 < c_slow * d - L_fy * (L_κ * L_red) ∧ 0 < d ∧ 0 < η ∧ 0 < lam ∧ lam ≤ d := by
  intro L_κ L_red d η lam
  have hL_κ : 0 ≤ L_κ := div_nonneg hL_gx hc_fast.le
  have hL_red : 0 ≤ L_red := by positivity
  have hdet : 0 < c_slow * d - L_fy * (L_κ * L_red) := by
    have hmul : τ * (c_slow * d - L_fy * (L_κ * L_red)) =
        c_slow * c_fast - τ * (L_κ * L_fy * (c_slow + L_red)) := by
      dsimp [d]; field_simp [hτ.ne']; ring
    exact pos_of_mul_pos_right (by linarith) hτ.le
  have hd_pos : 0 < d := pos_of_mul_pos_right
    (by nlinarith [mul_nonneg hL_fy (mul_nonneg hL_κ hL_red)]) hc_slow.le
  have hlam_le_d : lam ≤ d := by
    have h1 : lam ≤ (c_slow * d - L_fy * (L_κ * L_red)) / (c_slow + L_fy) :=
      div_le_div_of_nonneg_left hdet.le (by positivity) (le_max_left _ _)
    have h2 : (c_slow * d - L_fy * (L_κ * L_red)) / (c_slow + L_fy) ≤ d := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hL_fy (mul_nonneg hL_κ hL_red)]
    exact h1.trans h2
  exact ⟨hdet, hd_pos, by positivity, div_pos hdet (lt_max_of_lt_left (by positivity)), hlam_le_d⟩

private lemma singpert_half_aux {c_slow c_fast L_fx L_fy L_gx τ : ℝ}
    (hc_slow : 0 < c_slow) (hc_fast : 0 < c_fast) (hL_fx : 0 ≤ L_fx) (hL_fy : 0 ≤ L_fy)
    (hL_gx : 0 ≤ L_gx) (hτ : 0 < τ)
    (hτ_half : τ * ((L_gx / c_fast) * L_fy * (c_slow + (L_fx + L_fy * (L_gx / c_fast)))) ≤
      c_slow * c_fast / 2) :
    (c_fast / 2) / τ ≤ c_fast / τ - (L_gx / c_fast) * L_fy := by
  have hL_κ : 0 ≤ L_gx / c_fast := div_nonneg hL_gx hc_fast.le
  have hL_red : 0 ≤ L_fx + L_fy * (L_gx / c_fast) := by positivity
  have h2 : τ * ((L_gx / c_fast) * L_fy) ≤ c_fast / 2 := by
    nlinarith [mul_nonneg hL_κ (mul_nonneg hL_fy hL_red)]
  have h3 : (L_gx / c_fast) * L_fy ≤ c_fast / (2 * τ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  rw [show c_fast / 2 / τ = c_fast / τ - c_fast / (2 * τ) by field_simp [hτ.ne']; ring]
  linarith

/-- **Global exponential stability of the joint equilibrium `(xStar, κ xStar)`** for two-timescale
contracting ODEs below `τ * (L_κ * L_fy * (c_slow + L_red)) < c_slow * c_fast`: `φ(t) + η * ψ(t)`
decays exponentially at rate `lam > 0`, yielding exponential convergence of `(x t, y t)` to
`(xStar, κ xStar)`. -/
theorem twoTimescale_joint_equilibrium_exp_stable
    {f : E → F → E} {g : E → F → F} {κ : E → F} {xStar : E} {L_fx L_fy L_gx c_fast c_slow τ : ℝ}
    (hL_fx : 0 ≤ L_fx) (hL_fy : 0 ≤ L_fy) (hL_gx : 0 ≤ L_gx) (hτ : 0 < τ)
    (hf_x : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ L_fx * ‖x₁ - x₂‖)
    (hf_y : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hg_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L_gx * ‖x₁ - x₂‖)
    (hg_con : ∀ x, IsContractingOn (g x) univ c_fast) (hκ : ∀ x, g x (κ x) = 0)
    (hred : IsContractingOn (fun x ↦ f x (κ x)) univ c_slow) (hf_eq : f xStar (κ xStar) = 0)
    (hτ_small : τ * ((L_gx / c_fast) * L_fy * (c_slow + (L_fx + L_fy * (L_gx / c_fast)))) <
      c_slow * c_fast)
    {x : ℝ → E} {y : ℝ → F} (hx_cont : ContinuousOn x (Ici 0)) (hy_cont : ContinuousOn y (Ici 0))
    (hxd : ∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t) (y t)) (Ici 0) t)
    (hyd : ∀ t ∈ Ici 0, HasDerivWithinAt y (τ⁻¹ • g (x t) (y t)) (Ici 0) t) :
    let L_κ := L_gx / c_fast; let L_red := L_fx + L_fy * L_κ
    let d := c_fast / τ - L_κ * L_fy; let η := (c_slow + L_fy) / (d + L_κ * L_red)
    let lam := (c_slow * d - L_fy * (L_κ * L_red)) / max (c_slow + L_fy) (d + L_κ * L_red)
    0 < η ∧ 0 < lam ∧ ∀ t ≥ 0,
      ‖x t - xStar‖ + η * ‖y t - κ (x t)‖ ≤
        (‖x 0 - xStar‖ + η * ‖y 0 - κ (x 0)‖) * Real.exp (-lam * t) ∧
      ‖y t - κ xStar‖ ≤
        ((η⁻¹ + L_κ) * ‖x 0 - xStar‖ + (1 + L_κ * η) * ‖y 0 - κ (x 0)‖) * Real.exp (-lam * t) := by
  intro L_κ L_red d η lam
  have hc_fast : 0 < c_fast := (hg_con xStar).1; have hc_slow : 0 < c_slow := hred.1
  have hL_κ : 0 ≤ L_κ := div_nonneg hL_gx hc_fast.le; have hL_red : 0 ≤ L_red := by positivity
  obtain ⟨hdet, hd_pos, hη_pos, hlam_pos, _⟩ :=
    singpert_rates_aux hc_slow hc_fast hL_fx hL_fy hL_gx hτ hτ_small
  have hden_d : 0 < d + L_κ * L_red := by positivity
  have hden_s : 0 < c_slow + L_fy := by positivity
  have hκ_lip := norm_sub_le_div_mul_of_isContractingOn_eq_zero hg_x hg_con hκ
  have hκ_cont : Continuous κ := (LipschitzWith.of_dist_le_mul (K := L_κ.toNNReal) fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL_κ]; exact hκ_lip x₁ x₂).continuous
  let φ : ℝ → ℝ := fun t ↦ ‖x t - xStar‖; let ψ : ℝ → ℝ := fun t ↦ ‖y t - κ (x t)‖
  let V : ℝ → ℝ := fun t ↦ φ t + η * ψ t
  have hV_cont : ContinuousOn V (Ici 0) :=
    (hx_cont.sub continuousOn_const).norm.add
      (continuousOn_const.mul (hy_cont.sub (hκ_cont.comp_continuousOn hx_cont)).norm)
  have hcoeff1 : -c_slow + η * (L_κ * L_red) ≤ -lam := by
    rw [show -c_slow + η * (L_κ * L_red) = -(c_slow * d - L_fy * (L_κ * L_red)) / (d + L_κ * L_red)
      by dsimp [η]; field_simp [hden_d.ne']; ring, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left hdet.le hden_d (le_max_right _ _))
  have hcoeff2 : L_fy - η * d ≤ -lam * η := by
    rw [show L_fy - η * d = -η * ((c_slow * d - L_fy * (L_κ * L_red)) / (c_slow + L_fy))
      by dsimp [η]; field_simp [hden_d.ne', hden_s.ne']; ring]
    have hle : lam ≤ (c_slow * d - L_fy * (L_κ * L_red)) / (c_slow + L_fy) :=
      div_le_div_of_nonneg_left hdet.le hden_s (le_max_left _ _)
    nlinarith
  have hV_dini : ∀ t ∈ Ici (0 : ℝ), Real.upperRightDini V t ≤ ((-lam * V t : ℝ) : EReal) := by
    intro t ht
    have hsub : Ioi t ⊆ Ici t \ {t} := fun _ (hs : t < _) ↦ ⟨hs.le, ne_of_gt hs⟩
    have hφ_d := hasDerivWithinAt_norm (((hxd t ht).mono (Ici_subset_Ici.mpr ht)).sub_const xStar)
    have hφ_t := (hasDerivWithinAt_iff_tendsto_slope.mp hφ_d).mono_left (nhdsWithin_mono t hsub)
    have hψ_t := tendsto_slope_fast_bound (κ := κ) (L_κ := L_κ) ht (hxd t ht) (hyd t ht)
    refine upperRightDini_le_of_eventually_le_tendsto ?_ (hφ_t.add (hψ_t.const_mul η)) ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hts : t < s)
      rw [show slope V t s = slope φ t s + η * slope ψ t s by simp only [V, slope_def_field]; ring]
      gcongr; exact slope_psi_le hκ_lip hts
    · have h1 := normTangentPos_slow_le hf_y hred hf_eq (x t) (y t)
      have h2 := normTangentPos_fast_le hτ hg_con hκ (x t) (y t)
      have h3 : ‖f (x t) (y t)‖ ≤ L_red * φ t + L_fy * ψ t :=
        norm_slow_field_le hL_fy hf_x hf_y hκ_lip hf_eq (x t) (y t)
      have h4 : NormedSpace.normTangentPos (y t - κ (x t)) (τ⁻¹ • g (x t) (y t)) +
          L_κ * ‖f (x t) (y t)‖ ≤ -d * ψ t + (L_κ * L_red) * φ t := by dsimp [d, φ, ψ]; nlinarith
      have hφ_nn : 0 ≤ φ t := norm_nonneg _; have hψ_nn : 0 ≤ ψ t := norm_nonneg _
      dsimp [V]; nlinarith
  refine ⟨hη_pos, hlam_pos, fun t ht ↦ ?_⟩
  have hVt := le_mul_exp_of_upperRightDini_le hV_cont hV_dini ht
  refine ⟨hVt, ?_⟩
  have hφ_le : φ t ≤ V t := le_add_of_nonneg_right (mul_nonneg hη_pos.le (norm_nonneg _))
  have hψ_le : ψ t ≤ η⁻¹ * V t := by
    rw [inv_mul_eq_div, le_div_iff₀ hη_pos]; dsimp [V]; linarith [norm_nonneg (x t - xStar)]
  have htri : ‖y t - κ xStar‖ ≤ ψ t + L_κ * φ t := by
    rw [show y t - κ xStar = (y t - κ (x t)) + (κ (x t) - κ xStar) by abel]
    exact (norm_add_le _ _).trans (by gcongr; exact hκ_lip (x t) xStar)
  calc ‖y t - κ xStar‖ ≤ η⁻¹ * V t + L_κ * V t :=
        htri.trans (add_le_add hψ_le (mul_le_mul_of_nonneg_left hφ_le hL_κ))
    _ = (η⁻¹ + L_κ) * V t := by ring
    _ ≤ (η⁻¹ + L_κ) * (V 0 * Real.exp (-lam * t)) := mul_le_mul_of_nonneg_left hVt (by positivity)
    _ = ((η⁻¹ + L_κ) * φ 0 + (1 + L_κ * η) * ψ 0) * Real.exp (-lam * t) := by
        have hη_ne : η ≠ 0 := hη_pos.ne'
        dsimp [V]
        have h1 : (η⁻¹ + L_κ) * (φ 0 + η * ψ 0) = (η⁻¹ + L_κ) * φ 0 + (1 + L_κ * η) * ψ 0 := by
          have hinv : η⁻¹ * η = 1 := inv_mul_cancel₀ hη_ne
          linear_combination ψ 0 * hinv
        rw [← mul_assoc, h1]

/-- **Exact boundary-layer exponential decay bound**: with `lam' = lam / 2 < d`, the fast-manifold
defect `‖y t - κ (x t)‖` satisfies the two-scale decay bound for every `t ≥ 0`. -/
theorem twoTimescale_boundaryLayer_exp_bound
    {f : E → F → E} {g : E → F → F} {κ : E → F} {xStar : E} {L_fx L_fy L_gx c_fast c_slow τ : ℝ}
    (hL_fx : 0 ≤ L_fx) (hL_fy : 0 ≤ L_fy) (hL_gx : 0 ≤ L_gx) (hτ : 0 < τ)
    (hf_x : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ L_fx * ‖x₁ - x₂‖)
    (hf_y : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hg_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L_gx * ‖x₁ - x₂‖)
    (hg_con : ∀ x, IsContractingOn (g x) univ c_fast) (hκ : ∀ x, g x (κ x) = 0)
    (hred : IsContractingOn (fun x ↦ f x (κ x)) univ c_slow) (hf_eq : f xStar (κ xStar) = 0)
    (hτ_small : τ * ((L_gx / c_fast) * L_fy * (c_slow + (L_fx + L_fy * (L_gx / c_fast)))) <
      c_slow * c_fast)
    {x : ℝ → E} {y : ℝ → F} (hx_cont : ContinuousOn x (Ici 0)) (hy_cont : ContinuousOn y (Ici 0))
    (hxd : ∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t) (y t)) (Ici 0) t)
    (hyd : ∀ t ∈ Ici 0, HasDerivWithinAt y (τ⁻¹ • g (x t) (y t)) (Ici 0) t) :
    let L_κ := L_gx / c_fast; let L_red := L_fx + L_fy * L_κ
    let d := c_fast / τ - L_κ * L_fy; let η := (c_slow + L_fy) / (d + L_κ * L_red)
    let lam' := ((c_slow * d - L_fy * (L_κ * L_red)) / max (c_slow + L_fy) (d + L_κ * L_red)) / 2
    0 < η ∧ 0 < lam' ∧ lam' < d ∧ ∀ t ≥ 0,
      ‖y t - κ (x t)‖ ≤ ‖y 0 - κ (x 0)‖ * Real.exp (-d * t) +
        (L_κ * L_red / (d - lam')) * (‖x 0 - xStar‖ + η * ‖y 0 - κ (x 0)‖) *
          Real.exp (-lam' * t) := by
  intro L_κ L_red d η lam'
  obtain ⟨hη_pos, hlam_pos, hdecay⟩ := twoTimescale_joint_equilibrium_exp_stable hL_fx hL_fy hL_gx
    hτ hf_x hf_y hg_x hg_con hκ hred hf_eq hτ_small hx_cont hy_cont hxd hyd
  obtain ⟨_, _, _, _, hlam_le_d⟩ :=
    singpert_rates_aux hred.1 (hg_con xStar).1 hL_fx hL_fy hL_gx hτ hτ_small
  have hL_κ : 0 ≤ L_κ := div_nonneg hL_gx (hg_con xStar).1.le
  have hL_red : 0 ≤ L_red := by positivity
  have hlam'_pos : 0 < lam' := half_pos hlam_pos
  have hlam'_lt_d : lam' < d := by dsimp [lam']; linarith
  have hκ_lip := norm_sub_le_div_mul_of_isContractingOn_eq_zero hg_x hg_con hκ
  have hκ_cont : Continuous κ := (LipschitzWith.of_dist_le_mul (K := L_κ.toNNReal) fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL_κ]; exact hκ_lip x₁ x₂).continuous
  let ψ : ℝ → ℝ := fun t ↦ ‖y t - κ (x t)‖; let V₀ : ℝ := ‖x 0 - xStar‖ + η * ‖y 0 - κ (x 0)‖
  have hV₀_nn : 0 ≤ V₀ := by positivity
  have hψ_cont : ContinuousOn ψ (Ici 0) := (hy_cont.sub (hκ_cont.comp_continuousOn hx_cont)).norm
  have hψ_dini : ∀ t ∈ Ici (0 : ℝ),
      Real.upperRightDini ψ t ≤ ((-d * ψ t + (L_κ * L_red * V₀) * Real.exp (-lam' * t) : ℝ) :
        EReal) := by
    intro t ht
    refine upperRightDini_le_of_eventually_le_tendsto
      (by filter_upwards [self_mem_nhdsWithin] with s (hts : t < s); exact slope_psi_le hκ_lip hts)
      (tendsto_slope_fast_bound (κ := κ) (L_κ := L_κ) ht (hxd t ht) (hyd t ht)) ?_
    have h2 := normTangentPos_fast_le hτ hg_con hκ (x t) (y t)
    have h3 : ‖f (x t) (y t)‖ ≤ L_red * ‖x t - xStar‖ + L_fy * ψ t :=
      norm_slow_field_le hL_fy hf_x hf_y hκ_lip hf_eq (x t) (y t)
    have hφ_bd : ‖x t - xStar‖ ≤ V₀ * Real.exp (-lam' * t) := by
      have h1 := (le_add_of_nonneg_right (mul_nonneg hη_pos.le (norm_nonneg _))).trans
        (hdecay t ht).1
      rw [show (c_slow * d - L_fy * (L_κ * L_red)) / max (c_slow + L_fy) (d + L_κ * L_red) =
        2 * lam' by dsimp [lam']; ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ t from ht])) hV₀_nn)
    have hmul : L_κ * L_red * ‖x t - xStar‖ ≤ (L_κ * L_red * V₀) * Real.exp (-lam' * t) := by
      linarith [mul_le_mul_of_nonneg_left hφ_bd (mul_nonneg hL_κ hL_red)]
    dsimp [d, ψ]; nlinarith
  refine ⟨hη_pos, hlam'_pos, hlam'_lt_d, fun t ht ↦ ?_⟩
  have hcomp := le_exp_add_exp_of_upperRightDini_le hlam'_lt_d hψ_cont hψ_dini ht
  have hdl : 0 < d - lam' := sub_pos.mpr hlam'_lt_d
  have hcoeff_nn : 0 ≤ (L_κ * L_red * V₀) / (d - lam') := by positivity
  have hsub_le : Real.exp (-lam' * t) - Real.exp (-d * t) ≤ Real.exp (-lam' * t) := by
    linarith [Real.exp_pos (-d * t)]
  calc ψ t ≤ ψ 0 * Real.exp (-d * t) + ((L_κ * L_red * V₀) / (d - lam')) * Real.exp (-lam' * t) :=
        hcomp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub_le hcoeff_nn))
    _ = ‖y 0 - κ (x 0)‖ * Real.exp (-d * t) +
        (L_κ * L_red / (d - lam')) * V₀ * Real.exp (-lam' * t) := by dsimp [ψ]; ring

/-- **Explicit `τ`-scaled boundary-layer decay bound**: whenever
`τ * (L_κ * L_fy * (c_slow + L_red)) ≤ (c_slow * c_fast) / 2`, with `c_b = c_fast / 2` and
`C = 4 * L_κ * L_red / c_fast`, every trajectory obeys
`‖y t - κ (x t)‖ ≤ ‖y 0 - κ (x 0)‖ * exp (-(c_b / τ) * t) + C * τ * V₀ * exp (-lam' * t)`. -/
theorem twoTimescale_boundaryLayer_tau_bound
    {f : E → F → E} {g : E → F → F} {κ : E → F} {xStar : E} {L_fx L_fy L_gx c_fast c_slow τ : ℝ}
    (hL_fx : 0 ≤ L_fx) (hL_fy : 0 ≤ L_fy) (hL_gx : 0 ≤ L_gx) (hτ : 0 < τ)
    (hf_x : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ L_fx * ‖x₁ - x₂‖)
    (hf_y : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hg_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L_gx * ‖x₁ - x₂‖)
    (hg_con : ∀ x, IsContractingOn (g x) univ c_fast) (hκ : ∀ x, g x (κ x) = 0)
    (hred : IsContractingOn (fun x ↦ f x (κ x)) univ c_slow) (hf_eq : f xStar (κ xStar) = 0)
    (hτ_half : τ * ((L_gx / c_fast) * L_fy * (c_slow + (L_fx + L_fy * (L_gx / c_fast)))) ≤
      c_slow * c_fast / 2)
    {x : ℝ → E} {y : ℝ → F} (hx_cont : ContinuousOn x (Ici 0)) (hy_cont : ContinuousOn y (Ici 0))
    (hxd : ∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t) (y t)) (Ici 0) t)
    (hyd : ∀ t ∈ Ici 0, HasDerivWithinAt y (τ⁻¹ • g (x t) (y t)) (Ici 0) t) :
    let L_κ := L_gx / c_fast; let L_red := L_fx + L_fy * L_κ
    let d := c_fast / τ - L_κ * L_fy; let η := (c_slow + L_fy) / (d + L_κ * L_red)
    let lam' := ((c_slow * d - L_fy * (L_κ * L_red)) / max (c_slow + L_fy) (d + L_κ * L_red)) / 2
    let c_b := c_fast / 2; let C := 4 * L_κ * L_red / c_fast
    0 < η ∧ 0 < lam' ∧ ∀ t ≥ 0,
      ‖y t - κ (x t)‖ ≤ ‖y 0 - κ (x 0)‖ * Real.exp (-(c_b / τ) * t) +
        C * τ * (‖x 0 - xStar‖ + η * ‖y 0 - κ (x 0)‖) * Real.exp (-lam' * t) := by
  intro L_κ L_red d η lam' c_b C
  have hc_fast : 0 < c_fast := (hg_con xStar).1; have hc_slow : 0 < c_slow := hred.1
  have hL_κ : 0 ≤ L_κ := div_nonneg hL_gx hc_fast.le; have hL_red : 0 ≤ L_red := by positivity
  have hτ_small : τ * (L_κ * L_fy * (c_slow + L_red)) < c_slow * c_fast :=
    hτ_half.trans_lt (half_lt_self (mul_pos hc_slow hc_fast))
  obtain ⟨hη_pos, hlam'_pos, _, hbd⟩ := twoTimescale_boundaryLayer_exp_bound
    hL_fx hL_fy hL_gx hτ hf_x hf_y hg_x hg_con hκ hred hf_eq hτ_small hx_cont hy_cont hxd hyd
  obtain ⟨_, _, _, _, hlam_le_d⟩ :=
    singpert_rates_aux hc_slow hc_fast hL_fx hL_fy hL_gx hτ hτ_small
  have hd_ge : c_b / τ ≤ d := singpert_half_aux hc_slow hc_fast hL_fx hL_fy hL_gx hτ hτ_half
  have hd_sub_ge : c_fast / (4 * τ) ≤ d - lam' := by
    have : 2 * lam' ≤ d := by dsimp [lam']; linarith
    have : c_fast / (4 * τ) = (c_b / τ) / 2 := by dsimp [c_b]; ring
    linarith
  have hC_ge : L_κ * L_red / (d - lam') ≤ C * τ :=
    (div_le_div_of_nonneg_left (mul_nonneg hL_κ hL_red) (by positivity) hd_sub_ge).trans_eq
      (by dsimp [C]; field_simp [hc_fast.ne', hτ.ne'])
  refine ⟨hη_pos, hlam'_pos, fun t ht ↦ (hbd t ht).trans ?_⟩
  have hV₀_nn : 0 ≤ ‖x 0 - xStar‖ + η * ‖y 0 - κ (x 0)‖ := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hV₀_nn) (Real.exp_pos _).le)

/-- **Finite-time entry into `Z_ε = {(x, y) | ‖y - κ x‖ ≤ ε}`**: for every `ε > 0`, there exists
`T ≥ 0` such that `‖y t - κ (x t)‖ ≤ ε` for all `t ≥ T`. -/
theorem twoTimescale_exists_entryTime_quasiSteadyState
    {f : E → F → E} {g : E → F → F} {κ : E → F} {xStar : E} {L_fx L_fy L_gx c_fast c_slow τ ε : ℝ}
    (hL_fx : 0 ≤ L_fx) (hL_fy : 0 ≤ L_fy) (hL_gx : 0 ≤ L_gx) (hτ : 0 < τ) (hε : 0 < ε)
    (hf_x : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ L_fx * ‖x₁ - x₂‖)
    (hf_y : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hg_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L_gx * ‖x₁ - x₂‖)
    (hg_con : ∀ x, IsContractingOn (g x) univ c_fast) (hκ : ∀ x, g x (κ x) = 0)
    (hred : IsContractingOn (fun x ↦ f x (κ x)) univ c_slow) (hf_eq : f xStar (κ xStar) = 0)
    (hτ_small : τ * ((L_gx / c_fast) * L_fy * (c_slow + (L_fx + L_fy * (L_gx / c_fast)))) <
      c_slow * c_fast)
    {x : ℝ → E} {y : ℝ → F} (hx_cont : ContinuousOn x (Ici 0)) (hy_cont : ContinuousOn y (Ici 0))
    (hxd : ∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t) (y t)) (Ici 0) t)
    (hyd : ∀ t ∈ Ici 0, HasDerivWithinAt y (τ⁻¹ • g (x t) (y t)) (Ici 0) t) :
    ∃ T ≥ (0 : ℝ), ∀ t ≥ T, ‖y t - κ (x t)‖ ≤ ε := by
  obtain ⟨hη_pos, hlam_pos, hdecay⟩ := twoTimescale_joint_equilibrium_exp_stable
    hL_fx hL_fy hL_gx hτ hf_x hf_y hg_x hg_con hκ hred hf_eq hτ_small hx_cont hy_cont hxd hyd
  set L_κ := L_gx / c_fast; set L_red := L_fx + L_fy * L_κ
  set d := c_fast / τ - L_κ * L_fy; set η := (c_slow + L_fy) / (d + L_κ * L_red)
  set lam := (c_slow * d - L_fy * (L_κ * L_red)) / max (c_slow + L_fy) (d + L_κ * L_red)
  let M : ℝ := η⁻¹ * ‖x 0 - xStar‖ + ‖y 0 - κ (x 0)‖
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨M / (lam * ε), by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hψ_le : ‖y t - κ (x t)‖ ≤ M * Real.exp (-lam * t) := by
    have h1 := (le_add_of_nonneg_left (norm_nonneg (x t - xStar))).trans (hdecay t ht0).1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hη_pos.le)
    have h3 : η⁻¹ * (η * ‖y t - κ (x t)‖) = ‖y t - κ (x t)‖ := by field_simp [hη_pos.ne']
    have h4 : η⁻¹ * ((‖x 0 - xStar‖ + η * ‖y 0 - κ (x 0)‖) * Real.exp (-lam * t)) =
        M * Real.exp (-lam * t) := by dsimp [M]; field_simp [hη_pos.ne']
    linarith
  have hexp_inv : Real.exp (-lam * t) ≤ (lam * t + 1)⁻¹ := by
    rw [show -lam * t = -(lam * t) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) (Real.add_one_le_exp (lam * t))
  have hMt : M ≤ ε * (lam * t + 1) := by nlinarith [(div_le_iff₀ (mul_pos hlam_pos hε)).mp ht]
  calc ‖y t - κ (x t)‖ ≤ M / (lam * t + 1) := by
        rw [div_eq_mul_inv]; exact hψ_le.trans (mul_le_mul_of_nonneg_left hexp_inv hM_nn)
    _ ≤ ε := (div_le_iff₀ (by positivity)).mpr hMt

/-- **Explicit small-`τ` uniform quasi-steady-state bound on bounded initial sets**: for any
`R ≥ 0`, `ε > 0`, and `t₀ > 0`, there exists `τ₀ > 0` such that for all `τ ∈ (0, τ₀)` and every
trajectory with `‖x 0 - xStar‖ ≤ R` and `‖y 0 - κ (x 0)‖ ≤ R`, `‖y t - κ (x t)‖ < ε` holds for all
`t ≥ t₀` (and for all `t ≥ 0` if `y 0 = κ (x 0)`). -/
theorem twoTimescale_small_tau_uniform_bound
    {f : E → F → E} {g : E → F → F} {κ : E → F} {xStar : E}
    {L_fx L_fy L_gx c_fast c_slow R ε t₀ : ℝ}
    (hL_fx : 0 ≤ L_fx) (hL_fy : 0 ≤ L_fy) (hL_gx : 0 ≤ L_gx)
    (hR : 0 ≤ R) (hε : 0 < ε) (ht₀ : 0 < t₀)
    (hf_x : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ L_fx * ‖x₁ - x₂‖)
    (hf_y : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hg_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L_gx * ‖x₁ - x₂‖)
    (hg_con : ∀ x, IsContractingOn (g x) univ c_fast) (hκ : ∀ x, g x (κ x) = 0)
    (hred : IsContractingOn (fun x ↦ f x (κ x)) univ c_slow) (hf_eq : f xStar (κ xStar) = 0) :
    ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Ioo 0 τ₀, ∀ (x : ℝ → E) (y : ℝ → F),
      ContinuousOn x (Ici 0) → ContinuousOn y (Ici 0) →
      (∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t) (y t)) (Ici 0) t) →
      (∀ t ∈ Ici 0, HasDerivWithinAt y (τ⁻¹ • g (x t) (y t)) (Ici 0) t) →
      ‖x 0 - xStar‖ ≤ R → ‖y 0 - κ (x 0)‖ ≤ R →
      (∀ t ≥ t₀, ‖y t - κ (x t)‖ < ε) ∧ (y 0 = κ (x 0) → ∀ t ≥ 0, ‖y t - κ (x t)‖ < ε) := by
  have hc_fast : 0 < c_fast := (hg_con xStar).1; have hc_slow : 0 < c_slow := hred.1
  let L_κ : ℝ := L_gx / c_fast; let L_red : ℝ := L_fx + L_fy * L_κ
  let c_b : ℝ := c_fast / 2; let C : ℝ := 4 * L_κ * L_red / c_fast
  have hL_κ : 0 ≤ L_κ := div_nonneg hL_gx hc_fast.le; have hL_red : 0 ≤ L_red := by positivity
  have hc_b : 0 < c_b := half_pos hc_fast; have hC : 0 ≤ C := by positivity
  let τ₁ : ℝ := (c_slow * c_fast) / (2 * (L_κ * L_fy * (c_slow + L_red) + 1))
  let τ₂ : ℝ := c_fast / (2 * (c_slow + L_fy))
  let τ₃ : ℝ := ε / (4 * (C * R + 1)); let τ₄ : ℝ := (ε * c_b * t₀) / (2 * (R + 1))
  let τ₀ : ℝ := min (min τ₁ τ₂) (min τ₃ τ₄)
  have hτ₀_pos : 0 < τ₀ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  refine ⟨τ₀, hτ₀_pos, fun τ hτ x y hx_cont hy_cont hxd hyd hx0 hy0 ↦ ?_⟩
  have hτ_pos : 0 < τ := hτ.1
  have hτ_lt1 : τ < τ₁ := hτ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hτ_lt2 : τ < τ₂ := hτ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hτ_lt3 : τ < τ₃ := hτ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_lt4 : τ < τ₄ := hτ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hτ_half : τ * (L_κ * L_fy * (c_slow + L_red)) ≤ c_slow * c_fast / 2 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * (L_κ * L_fy * (c_slow + L_red) + 1))).mp hτ_lt1
    nlinarith
  obtain ⟨hη_pos, hlam'_pos, hbd⟩ := twoTimescale_boundaryLayer_tau_bound
    hL_fx hL_fy hL_gx hτ_pos hf_x hf_y hg_x hg_con hκ hred hf_eq hτ_half hx_cont hy_cont hxd hyd
  set d := c_fast / τ - L_κ * L_fy; set η := (c_slow + L_fy) / (d + L_κ * L_red)
  set lam' := ((c_slow * d - L_fy * (L_κ * L_red)) / max (c_slow + L_fy) (d + L_κ * L_red)) / 2
  have hd_ge : c_b / τ ≤ d := singpert_half_aux hc_slow hc_fast hL_fx hL_fy hL_gx hτ_pos hτ_half
  have hη_le : η ≤ 1 := by
    have h2 : c_slow + L_fy ≤ c_b / τ := by
      have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * (c_slow + L_fy))).mp hτ_lt2
      rw [le_div_iff₀ hτ_pos]; dsimp [c_b]; linarith
    have hden_pos : 0 < d + L_κ * L_red := by linarith [div_pos hc_b hτ_pos, mul_nonneg hL_κ hL_red]
    rw [show η = (c_slow + L_fy) / (d + L_κ * L_red) from rfl, div_le_one hden_pos]
    linarith [mul_nonneg hL_κ hL_red]
  have hCτ_lt : C * τ * (2 * R) < ε / 2 := by
    have h3 := (lt_div_iff₀ (by positivity : 0 < 4 * (C * R + 1))).mp hτ_lt3; nlinarith
  have hV₀_le : ‖x 0 - xStar‖ + η * ‖y 0 - κ (x 0)‖ ≤ 2 * R := by
    nlinarith [norm_nonneg (y 0 - κ (x 0))]
  constructor
  · intro t ht
    have h2 : C * τ * (‖x 0 - xStar‖ + η * ‖y 0 - κ (x 0)‖) * Real.exp (-lam' * t) < ε / 2 := by
      have hexp1 : Real.exp (-lam' * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht₀])
      calc C * τ * (‖x 0 - xStar‖ + η * ‖y 0 - κ (x 0)‖) * Real.exp (-lam' * t)
        _ ≤ C * τ * (2 * R) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hV₀_le (by positivity))
            hexp1 (Real.exp_pos _).le (by positivity)
        _ < ε / 2 := by rwa [mul_one]
    have h1 : ‖y 0 - κ (x 0)‖ * Real.exp (-(c_b / τ) * t) < ε / 2 := by
      have hexp_le : Real.exp (-(c_b / τ) * t) ≤ Real.exp (-(c_b * t₀ / τ)) :=
        Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_left ht (div_pos hc_b hτ_pos).le
          rw [show c_b * t₀ / τ = (c_b / τ) * t₀ by ring]; linarith)
      have hexp_inv : Real.exp (-(c_b * t₀ / τ)) ≤ (c_b * t₀ / τ + 1)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (Real.add_one_le_exp _)
      have hinv_lt : (c_b * t₀ / τ + 1)⁻¹ < τ / (c_b * t₀) := by
        simpa only [inv_div] using inv_strictAnti₀ (by positivity : 0 < c_b * t₀ / τ) (lt_add_one _)
      have hR_lt : R * (τ / (c_b * t₀)) < ε / 2 := by
        have h4 := (lt_div_iff₀ (by positivity : 0 < 2 * (R + 1))).mp hτ_lt4
        rw [mul_div_assoc', div_lt_iff₀ (mul_pos hc_b ht₀)]; nlinarith
      calc ‖y 0 - κ (x 0)‖ * Real.exp (-(c_b / τ) * t)
        _ ≤ R * Real.exp (-(c_b * t₀ / τ)) := mul_le_mul hy0 hexp_le (Real.exp_pos _).le hR
        _ ≤ R * (τ / (c_b * t₀)) := mul_le_mul_of_nonneg_left (hexp_inv.trans hinv_lt.le) hR
        _ < ε / 2 := hR_lt
    linarith [hbd t (ht₀.le.trans ht)]
  · intro hy_eq t ht
    have hbd_t := hbd t ht
    rw [hy_eq, sub_self, norm_zero, zero_mul, zero_add, mul_zero, add_zero] at hbd_t
    have hexp1 : Real.exp (-lam' * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : C * τ * ‖x 0 - xStar‖ ≤ C * τ * (2 * R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : C * τ * ‖x 0 - xStar‖ * Real.exp (-lam' * t) < ε / 2 := by
      calc C * τ * ‖x 0 - xStar‖ * Real.exp (-lam' * t)
        _ ≤ C * τ * (2 * R) * 1 := mul_le_mul h1 hexp1 (Real.exp_pos _).le (by positivity)
        _ < ε / 2 := by rwa [mul_one]
    linarith

end SingularPerturbation

/-! ## 5. Weighted-Norm Global Contraction -/

section WeightedContraction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma coupled_weighted_inner_le {f : E → F → E} {g : E → F → F}
    {c_x c_fast L_fy L_gx τ w : ℝ} (hτ : 0 < τ) (hw : 0 < w)
    (hf_con : ∀ y, IsContractingOn (fun x ↦ f x y) univ c_x)
    (hf_y : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hg_con : ∀ x, IsContractingOn (g x) univ c_fast)
    (hg_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L_gx * ‖x₁ - x₂‖)
    (hdisc : (L_fy + (w / τ) * L_gx) ^ 2 < 4 * (w / τ) * c_x * c_fast)
    (x₁ x₂ : E) (y₁ y₂ : F) :
    let γ := ((4 * (w / τ) * c_x * c_fast - (L_fy + (w / τ) * L_gx) ^ 2) /
        (8 * (w / τ) * c_x * c_fast)) * min c_x (c_fast / τ)
    0 < γ ∧ ⟪f x₁ y₁ - f x₂ y₂, x₁ - x₂⟫ + (w / τ) * ⟪g x₁ y₁ - g x₂ y₂, y₁ - y₂⟫ ≤
      -γ * (‖x₁ - x₂‖ ^ 2 + w * ‖y₁ - y₂‖ ^ 2) := by
  intro γ
  have hc_x : 0 < c_x := (hf_con 0).1; have hc_fast : 0 < c_fast := (hg_con 0).1
  let q : ℝ := (w / τ) * c_fast; let β : ℝ := L_fy + (w / τ) * L_gx
  have hq_pos : 0 < q := by positivity
  let θ : ℝ := (4 * (w / τ) * c_x * c_fast - β ^ 2) / (8 * (w / τ) * c_x * c_fast)
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hdisc) (by positivity)
  have hθ_le : θ ≤ 1 / 2 := by
    dsimp [θ]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [sq_nonneg β]
  have h1θ_pos : 0 < 1 - θ := by linarith
  have hdisc' : β ^ 2 ≤ 4 * ((1 - θ) * c_x) * ((1 - θ) * q) := by
    have h1 : 1 - 2 * θ = β ^ 2 / (4 * c_x * q) := by
      dsimp [θ, q]; field_simp [hc_x.ne', hc_fast.ne', hw.ne', hτ.ne']; ring
    have h2 : β ^ 2 / (4 * c_x * q) ≤ (1 - θ) ^ 2 := by rw [← h1]; nlinarith [sq_nonneg θ]
    have h3 := (div_le_iff₀ (by positivity : 0 < 4 * c_x * q)).mp h2
    linarith [show 4 * ((1 - θ) * c_x) * ((1 - θ) * q) = (1 - θ) ^ 2 * (4 * c_x * q) by ring]
  have hquad : -c_x * ‖x₁ - x₂‖ ^ 2 + β * ‖x₁ - x₂‖ * ‖y₁ - y₂‖ - q * ‖y₁ - y₂‖ ^ 2 ≤
      -(θ * c_x) * ‖x₁ - x₂‖ ^ 2 - (θ * q) * ‖y₁ - y₂‖ ^ 2 := by
    have h4 : 0 ≤ 4 * ((1 - θ) * c_x) * ((1 - θ) * c_x * ‖x₁ - x₂‖ ^ 2 -
        β * ‖x₁ - x₂‖ * ‖y₁ - y₂‖ + (1 - θ) * q * ‖y₁ - y₂‖ ^ 2) := by
      rw [show 4 * ((1 - θ) * c_x) * ((1 - θ) * c_x * ‖x₁ - x₂‖ ^ 2 -
          β * ‖x₁ - x₂‖ * ‖y₁ - y₂‖ + (1 - θ) * q * ‖y₁ - y₂‖ ^ 2) =
        (2 * ((1 - θ) * c_x) * ‖x₁ - x₂‖ - β * ‖y₁ - y₂‖) ^ 2 +
          (4 * ((1 - θ) * c_x) * ((1 - θ) * q) - β ^ 2) * ‖y₁ - y₂‖ ^ 2 by ring]
      nlinarith [sq_nonneg (2 * ((1 - θ) * c_x) * ‖x₁ - x₂‖ - β * ‖y₁ - y₂‖), sq_nonneg ‖y₁ - y₂‖]
    linarith [nonneg_of_mul_nonneg_right h4 (by positivity)]
  have h1 : ⟪f x₁ y₁ - f x₂ y₂, x₁ - x₂⟫ ≤
      -c_x * ‖x₁ - x₂‖ ^ 2 + L_fy * ‖x₁ - x₂‖ * ‖y₁ - y₂‖ := by
    rw [show f x₁ y₁ - f x₂ y₂ = (f x₁ y₁ - f x₂ y₁) + (f x₂ y₁ - f x₂ y₂) by abel,
      inner_add_left]
    have ha := (hf_con y₁).2 x₁ (mem_univ _) x₂ (mem_univ _)
    have hb := (real_inner_le_norm (f x₂ y₁ - f x₂ y₂) (x₁ - x₂)).trans
      (mul_le_mul_of_nonneg_right (hf_y x₂ y₁ y₂) (norm_nonneg _))
    linarith
  have h2 : (w / τ) * ⟪g x₁ y₁ - g x₂ y₂, y₁ - y₂⟫ ≤
      -((w / τ) * c_fast) * ‖y₁ - y₂‖ ^ 2 + ((w / τ) * L_gx) * ‖x₁ - x₂‖ * ‖y₁ - y₂‖ := by
    rw [show g x₁ y₁ - g x₂ y₂ = (g x₁ y₁ - g x₁ y₂) + (g x₁ y₂ - g x₂ y₂) by abel,
      inner_add_left]
    have ha := (hg_con x₁).2 y₁ (mem_univ _) y₂ (mem_univ _)
    have hb := (real_inner_le_norm (g x₁ y₂ - g x₂ y₂) (y₁ - y₂)).trans
      (mul_le_mul_of_nonneg_right (hg_x x₁ x₂ y₂) (norm_nonneg _))
    linarith [mul_le_mul_of_nonneg_left (add_le_add ha hb) (div_pos hw hτ).le]
  have hγ1 : γ ≤ θ * c_x := mul_le_mul_of_nonneg_left (min_le_left _ _) hθ_pos.le
  have hγ2 : γ * w ≤ θ * q := by
    have hγ_le : γ ≤ θ * (c_fast / τ) := mul_le_mul_of_nonneg_left (min_le_right _ _) hθ_pos.le
    have hmul := mul_le_mul_of_nonneg_right hγ_le hw.le
    dsimp [q]; linarith [show θ * (c_fast / τ) * w = θ * ((w / τ) * c_fast) by ring]
  refine ⟨mul_pos hθ_pos (lt_min hc_x (div_pos hc_fast hτ)), ?_⟩
  have hcomb : ⟪f x₁ y₁ - f x₂ y₂, x₁ - x₂⟫ + (w / τ) * ⟪g x₁ y₁ - g x₂ y₂, y₁ - y₂⟫ ≤
      -c_x * ‖x₁ - x₂‖ ^ 2 + β * ‖x₁ - x₂‖ * ‖y₁ - y₂‖ - q * ‖y₁ - y₂‖ ^ 2 := by
    dsimp [q, β]; linarith
  nlinarith [sq_nonneg ‖x₁ - x₂‖, sq_nonneg ‖y₁ - y₂‖]

private lemma exists_weight_of_small_gain {c_x c_fast L_fy L_gx τ : ℝ}
    (hc_x : 0 < c_x) (hc_fast : 0 < c_fast) (hL_gx : 0 ≤ L_gx) (hτ : 0 < τ)
    (hsg : L_fy * L_gx < c_x * c_fast) :
    ∃ w > (0 : ℝ), (L_fy + (w / τ) * L_gx) ^ 2 < 4 * (w / τ) * c_x * c_fast := by
  rcases hL_gx.eq_or_lt with rfl | hL_gx_pos
  · let α : ℝ := (L_fy ^ 2 + c_x * c_fast) / (2 * c_x * c_fast)
    refine ⟨α * τ, mul_pos (by positivity) hτ, ?_⟩
    rw [mul_div_cancel_right₀ _ hτ.ne', mul_zero, add_zero]
    have h4 : 4 * α * c_x * c_fast = 2 * (L_fy ^ 2 + c_x * c_fast) := by
      dsimp [α]; field_simp [hc_x.ne', hc_fast.ne']; ring
    nlinarith [sq_nonneg L_fy, mul_pos hc_x hc_fast]
  · let α : ℝ := (2 * c_x * c_fast - L_fy * L_gx) / L_gx ^ 2
    have hnum : 0 < 2 * c_x * c_fast - L_fy * L_gx := by nlinarith [mul_pos hc_x hc_fast]
    refine ⟨α * τ, mul_pos (div_pos hnum (sq_pos_of_pos hL_gx_pos)) hτ, ?_⟩
    rw [mul_div_cancel_right₀ _ hτ.ne']
    have hdiff : 4 * α * c_x * c_fast - (L_fy + α * L_gx) ^ 2 =
        4 * c_x * c_fast * (c_x * c_fast - L_fy * L_gx) / L_gx ^ 2 := by
      dsimp [α]; field_simp [hL_gx_pos.ne']; ring
    linarith [div_pos (mul_pos (by positivity : 0 < 4 * c_x * c_fast) (sub_pos.mpr hsg))
      (sq_pos_of_pos hL_gx_pos)]

/-- **Quadratic weighted-norm global contraction** for any `w > 0`, `τ > 0` satisfying
`(L_fy + (w / τ) * L_gx) ^ 2 < 4 * (w / τ) * c_x * c_fast`. -/
theorem weighted_norm_sq_contraction_of_twoTimescale
    {f : E → F → E} {g : E → F → F} {c_x c_fast L_fy L_gx τ w : ℝ} (hτ : 0 < τ) (hw : 0 < w)
    (hf_con : ∀ y, IsContractingOn (fun x ↦ f x y) univ c_x)
    (hf_y : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hg_con : ∀ x, IsContractingOn (g x) univ c_fast)
    (hg_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L_gx * ‖x₁ - x₂‖)
    (hdisc : (L_fy + (w / τ) * L_gx) ^ 2 < 4 * (w / τ) * c_x * c_fast)
    {x₁ x₂ : ℝ → E} {y₁ y₂ : ℝ → F}
    (hx₁_c : ContinuousOn x₁ (Ici 0)) (hy₁_c : ContinuousOn y₁ (Ici 0))
    (hx₁_d : ∀ t ∈ Ici 0, HasDerivWithinAt x₁ (f (x₁ t) (y₁ t)) (Ici 0) t)
    (hy₁_d : ∀ t ∈ Ici 0, HasDerivWithinAt y₁ (τ⁻¹ • g (x₁ t) (y₁ t)) (Ici 0) t)
    (hx₂_c : ContinuousOn x₂ (Ici 0)) (hy₂_c : ContinuousOn y₂ (Ici 0))
    (hx₂_d : ∀ t ∈ Ici 0, HasDerivWithinAt x₂ (f (x₂ t) (y₂ t)) (Ici 0) t)
    (hy₂_d : ∀ t ∈ Ici 0, HasDerivWithinAt y₂ (τ⁻¹ • g (x₂ t) (y₂ t)) (Ici 0) t) :
    let γ := ((4 * (w / τ) * c_x * c_fast - (L_fy + (w / τ) * L_gx) ^ 2) /
        (8 * (w / τ) * c_x * c_fast)) * min c_x (c_fast / τ)
    0 < γ ∧ ∀ t ≥ 0,
      ‖x₁ t - x₂ t‖ ^ 2 + w * ‖y₁ t - y₂ t‖ ^ 2 ≤
        (‖x₁ 0 - x₂ 0‖ ^ 2 + w * ‖y₁ 0 - y₂ 0‖ ^ 2) * Real.exp (-(2 * γ) * t) := by
  intro γ
  have hγ_pos := (coupled_weighted_inner_le hτ hw hf_con hf_y hg_con hg_x hdisc 0 0 0 0).1
  let W : ℝ → ℝ := fun t ↦ ‖x₁ t - x₂ t‖ ^ 2 + w * ‖y₁ t - y₂ t‖ ^ 2
  let W' : ℝ → ℝ := fun t ↦
    2 * ⟪x₁ t - x₂ t, f (x₁ t) (y₁ t) - f (x₂ t) (y₂ t)⟫ +
      w * (2 * ⟪y₁ t - y₂ t, τ⁻¹ • g (x₁ t) (y₁ t) - τ⁻¹ • g (x₂ t) (y₂ t)⟫)
  have hW_cont : ContinuousOn W (Ici 0) :=
    ((hx₁_c.sub hx₂_c).norm.pow 2).add (continuousOn_const.mul ((hy₁_c.sub hy₂_c).norm.pow 2))
  have hW_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' t) (Ici t) t := fun t ht ↦
    (hasDerivWithinAt_norm_sq
        (((hx₁_d t ht).sub (hx₂_d t ht)).mono (Ici_subset_Ici.mpr ht))).add
      ((hasDerivWithinAt_norm_sq
        (((hy₁_d t ht).sub (hy₂_d t ht)).mono (Ici_subset_Ici.mpr ht))).const_mul w)
  have hW_le : ∀ t ∈ Ici (0 : ℝ), W' t ≤ -(2 * γ) * W t := fun t _ ↦ by
    have hbd := (coupled_weighted_inner_le hτ hw hf_con hf_y hg_con hg_x hdisc
      (x₁ t) (x₂ t) (y₁ t) (y₂ t)).2
    have heq : W' t = 2 * (⟪f (x₁ t) (y₁ t) - f (x₂ t) (y₂ t), x₁ t - x₂ t⟫ +
        (w / τ) * ⟪g (x₁ t) (y₁ t) - g (x₂ t) (y₂ t), y₁ t - y₂ t⟫) := by
      dsimp [W']
      rw [real_inner_comm (f (x₁ t) (y₁ t) - f (x₂ t) (y₂ t)), ← smul_sub,
        real_inner_comm (τ⁻¹ • (g (x₁ t) (y₁ t) - g (x₂ t) (y₂ t))),
        inner_smul_left, conj_trivial, div_eq_mul_inv]; ring
    rw [heq]; dsimp [W]; linarith
  exact ⟨hγ_pos, fun t ht ↦ by
    simpa only [W, sub_zero] using le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_d hW_le ht⟩

/-- **Weighted-norm global contraction under the small-gain condition** `L_fy * L_gx < c_x * c_fast`
for every `τ > 0`. -/
theorem exists_weighted_norm_sq_contraction_of_small_gain
    {f : E → F → E} {g : E → F → F} {c_x c_fast L_fy L_gx τ : ℝ} (hL_gx : 0 ≤ L_gx) (hτ : 0 < τ)
    (hf_con : ∀ y, IsContractingOn (fun x ↦ f x y) univ c_x)
    (hf_y : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hg_con : ∀ x, IsContractingOn (g x) univ c_fast)
    (hg_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L_gx * ‖x₁ - x₂‖)
    (hsg : L_fy * L_gx < c_x * c_fast) :
    ∃ w > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ (x₁ x₂ : ℝ → E) (y₁ y₂ : ℝ → F),
      ContinuousOn x₁ (Ici 0) → ContinuousOn y₁ (Ici 0) →
      (∀ t ∈ Ici 0, HasDerivWithinAt x₁ (f (x₁ t) (y₁ t)) (Ici 0) t) →
      (∀ t ∈ Ici 0, HasDerivWithinAt y₁ (τ⁻¹ • g (x₁ t) (y₁ t)) (Ici 0) t) →
      ContinuousOn x₂ (Ici 0) → ContinuousOn y₂ (Ici 0) →
      (∀ t ∈ Ici 0, HasDerivWithinAt x₂ (f (x₂ t) (y₂ t)) (Ici 0) t) →
      (∀ t ∈ Ici 0, HasDerivWithinAt y₂ (τ⁻¹ • g (x₂ t) (y₂ t)) (Ici 0) t) →
      ∀ t ≥ 0, ‖x₁ t - x₂ t‖ ^ 2 + w * ‖y₁ t - y₂ t‖ ^ 2 ≤
        (‖x₁ 0 - x₂ 0‖ ^ 2 + w * ‖y₁ 0 - y₂ 0‖ ^ 2) * Real.exp (-(2 * γ) * t) := by
  obtain ⟨w, hw, hdisc⟩ := exists_weight_of_small_gain (hf_con 0).1 (hg_con 0).1 hL_gx hτ hsg
  have hγ_pos := (coupled_weighted_inner_le hτ hw hf_con hf_y hg_con hg_x hdisc 0 0 0 0).1
  exact ⟨w, hw, _, hγ_pos, fun x₁ x₂ y₁ y₂ hx₁_c hy₁_c hx₁_d hy₁_d hx₂_c hy₂_c hx₂_d hy₂_d t ht ↦
    (weighted_norm_sq_contraction_of_twoTimescale hτ hw hf_con hf_y hg_con hg_x hdisc
      hx₁_c hy₁_c hx₁_d hy₁_d hx₂_c hy₂_c hx₂_d hy₂_d).2 t ht⟩

/-- **Hilbert contraction of `ODE.rescaledTwoTimescaleField`** under uniform contraction in `x`
and `y` and the small-gain condition `L_fy * L_gx < c_x * c_fast` for every `τ > 0`. -/
theorem isContractingOn_rescaledTwoTimescaleField
    {f : E → F → E} {g : E → F → F} {c_x c_fast L_fy L_gx τ : ℝ} (hL_gx : 0 ≤ L_gx) (hτ : 0 < τ)
    (hf_con : ∀ y, IsContractingOn (fun x ↦ f x y) univ c_x)
    (hf_y : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L_fy * ‖y₁ - y₂‖)
    (hg_con : ∀ x, IsContractingOn (g x) univ c_fast)
    (hg_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ L_gx * ‖x₁ - x₂‖)
    (hsg : L_fy * L_gx < c_x * c_fast) :
    ∃ w > (0 : ℝ), ∃ γ > (0 : ℝ), IsContractingOn (rescaledTwoTimescaleField f g τ w) univ γ := by
  obtain ⟨w, hw, hdisc⟩ := exists_weight_of_small_gain (hf_con 0).1 (hg_con 0).1 hL_gx hτ hsg
  have hγ_pos := (coupled_weighted_inner_le hτ hw hf_con hf_y hg_con hg_x hdisc 0 0 0 0).1
  refine ⟨w, hw, _, hγ_pos, hγ_pos, fun z₁ _ z₂ _ ↦ ?_⟩
  let x₁ := (WithLp.ofLp z₁).1; let x₂ := (WithLp.ofLp z₂).1
  let y₁ := (Real.sqrt w)⁻¹ • (WithLp.ofLp z₁).2; let y₂ := (Real.sqrt w)⁻¹ • (WithLp.ofLp z₂).2
  have hsq_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hy_rec : (WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2 = Real.sqrt w • (y₁ - y₂) := by
    dsimp [y₁, y₂]; rw [← smul_sub, smul_smul, mul_inv_cancel₀ hsq_pos.ne', one_smul]
  have hnorm_y : ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ ^ 2 = w * ‖y₁ - y₂‖ ^ 2 := by
    rw [hy_rec, norm_smul, Real.norm_of_nonneg hsq_pos.le, mul_pow, Real.sq_sqrt hw.le]
  rw [WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2]
  change ⟪f x₁ y₁ - f x₂ y₂, x₁ - x₂⟫ +
      ⟪(Real.sqrt w / τ) • g x₁ y₁ - (Real.sqrt w / τ) • g x₂ y₂,
        (WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2⟫ ≤
      _ * (‖x₁ - x₂‖ ^ 2 + ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ ^ 2)
  rw [hnorm_y, hy_rec, ← smul_sub, inner_smul_left, inner_smul_right, conj_trivial]
  have hscale : (Real.sqrt w / τ) * (Real.sqrt w * ⟪g x₁ y₁ - g x₂ y₂, y₁ - y₂⟫) =
      (w / τ) * ⟪g x₁ y₁ - g x₂ y₂, y₁ - y₂⟫ := by
    rw [← mul_assoc, div_mul_eq_mul_div, Real.mul_self_sqrt hw.le]
  rw [hscale]
  exact (coupled_weighted_inner_le hτ hw hf_con hf_y hg_con hg_x hdisc x₁ x₂ y₁ y₂).2

end WeightedContraction

/-! ## 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness for `ODE.IsContractingOn` on `EuclideanSpace ℝ (Fin 2)`: `x ↦ -x` is
`1`-contracting on `Set.univ`. -/
theorem isContractingOn_neg_id_euclidean :
    IsContractingOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) univ 1 := by
  simpa only [one_smul, neg_smul] using
    isContractingOn_neg_smul_id (E := EuclideanSpace ℝ (Fin 2)) zero_lt_one univ

/-- Negative witness showing the necessity of `c > 0` in `ODE.IsContractingOn`: on any nontrivial
real inner product space, the zero vector field fails `ODE.IsContractingOn _ Set.univ c`. -/
theorem not_isContractingOn_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (c : ℝ) : ¬ IsContractingOn (fun _ : E ↦ (0 : E)) univ c := by
  rintro ⟨hc, hlip⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h := hlip x (mem_univ _) 0 (mem_univ _)
  rw [sub_self, sub_zero, inner_zero_left] at h
  linarith [mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx))]

/-- Positive two-timescale contracting equilibrium witness on `ℝ`: for `f(x, y) = x - 2 y` and
`g(x, y) = x - y` (`κ(x) = x`, reduced field `f(x, x) = -x`), at `τ = 1 / 16 < 1 / 8 = τ*` every
global solution decays exponentially to `(0, 0)`. -/
theorem twoTimescale_stable_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x - 2 * y
    let g : ℝ → ℝ → ℝ := fun x y ↦ x - y
    ∀ (x y : ℝ → ℝ),
      ContinuousOn x (Ici 0) → ContinuousOn y (Ici 0) →
      (∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t) (y t)) (Ici 0) t) →
      (∀ t ∈ Ici 0, HasDerivWithinAt y ((1 / 16 : ℝ)⁻¹ • g (x t) (y t)) (Ici 0) t) →
      ∃ η > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ t ≥ 0,
        ‖x t‖ + η * ‖y t - x t‖ ≤ (‖x 0‖ + η * ‖y 0 - x 0‖) * Real.exp (-lam * t) := by
  intro f g x y hx_c hy_c hxd hyd
  have hf_x : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ 1 * ‖x₁ - x₂‖ := fun x₁ x₂ y ↦ by
    dsimp [f]; rw [show x₁ - 2 * y - (x₂ - 2 * y) = x₁ - x₂ by ring, one_mul]
  have hf_y : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ 2 * ‖y₁ - y₂‖ := fun x y₁ y₂ ↦ by
    dsimp [f]; rw [show x - 2 * y₁ - (x - 2 * y₂) = (-2 : ℝ) * (y₁ - y₂) by ring]
    simp only [abs_mul]; norm_num
  have hg_x : ∀ x₁ x₂ y, ‖g x₁ y - g x₂ y‖ ≤ 1 * ‖x₁ - x₂‖ := fun x₁ x₂ y ↦ by
    dsimp [g]; rw [show x₁ - y - (x₂ - y) = x₁ - x₂ by ring, one_mul]
  have hg_con : ∀ x, IsContractingOn (g x) univ 1 := fun x ↦ ⟨zero_lt_one, fun y₁ _ y₂ _ ↦ by
    dsimp [g]; simp only [conj_trivial, sq_abs]; nlinarith⟩
  have hred : IsContractingOn (fun x ↦ f x x) univ 1 := ⟨zero_lt_one, fun x₁ _ x₂ _ ↦ by
    dsimp [f]; simp only [conj_trivial, sq_abs]; nlinarith⟩
  obtain ⟨hη, hlam, hbd⟩ := twoTimescale_joint_equilibrium_exp_stable
    (κ := id) (xStar := (0 : ℝ)) (L_fx := 1) (L_fy := 2) (L_gx := 1) (c_fast := 1) (c_slow := 1)
    (τ := 1 / 16) zero_le_one (by norm_num) zero_le_one (by norm_num) hf_x hf_y hg_x hg_con
    (fun x ↦ by simp [g]) hred (by simp [f]) (by norm_num) hx_c hy_c hxd hyd
  exact ⟨_, hη, _, hlam, fun t ht ↦ by simpa only [sub_zero, id_eq] using (hbd t ht).1⟩

/-- Negative sharpness witness showing instability for overly large `τ`: for the same system
`f(x, y) = x - 2 y`, `g(x, y) = x - y` (`c_fast = 1`, `c_slow = 1`), at `τ = 6` the global solution
`(4 exp (t / 2), exp (t / 2))` diverges to `+∞`. -/
theorem twoTimescale_large_tau_instability_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x - 2 * y
    let g : ℝ → ℝ → ℝ := fun x y ↦ x - y
    let x : ℝ → ℝ := fun t ↦ 4 * Real.exp (t / 2)
    let y : ℝ → ℝ := fun t ↦ Real.exp (t / 2)
    (∀ x₀, IsContractingOn (g x₀) univ 1) ∧ IsContractingOn (fun x₀ ↦ f x₀ x₀) univ 1 ∧
      IsGlobalODESolutionIci (fun _ ↦ twoTimescaleField f g 6) (WithLp.toLp 2 (4, 1))
        (fun t ↦ WithLp.toLp 2 (x t, y t)) ∧
      Tendsto (fun t ↦ ‖x t‖) atTop atTop := by
  intro f g x y
  refine ⟨fun x₀ ↦ ⟨zero_lt_one, fun y₁ _ y₂ _ ↦ by
      dsimp [g]; simp only [conj_trivial, sq_abs]; nlinarith⟩,
    ⟨zero_lt_one, fun x₁ _ x₂ _ ↦ by dsimp [f]; simp only [conj_trivial, sq_abs]; nlinarith⟩,
    ?_, ?_⟩
  · rw [isGlobalODESolutionIci_twoTimescaleField_iff]
    refine ⟨Continuous.continuousOn (by fun_prop), Continuous.continuousOn (by fun_prop),
      by simp [x], by simp [y], fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hd : HasDerivAt x (4 * ((1 / 2 : ℝ) * Real.exp (t / 2))) t := by
        simpa [x, mul_comm] using (((hasDerivAt_id t).div_const 2).exp).const_mul 4
      exact (hd.congr_deriv (by dsimp [f, x, y]; ring)).hasDerivWithinAt
    · have hd : HasDerivAt y ((1 / 2 : ℝ) * Real.exp (t / 2)) t := by
        simpa [y, mul_comm] using ((hasDerivAt_id t).div_const 2).exp
      exact (hd.congr_deriv (by dsimp [g, x, y, smul_eq_mul]; ring)).hasDerivWithinAt
  · have heq : (fun t ↦ ‖x t‖) = fun t ↦ 4 * Real.exp (t / 2) := funext fun t ↦ by
      dsimp [x]; exact Real.norm_of_nonneg (by positivity)
    rw [heq]
    exact (Real.tendsto_exp_atTop.comp
      (tendsto_id.atTop_div_const zero_lt_two)).const_mul_atTop (by norm_num)

/-- Positive witness for weighted-norm global contraction on `ℝ`: for `f(x, y) = -2 x + y` and
`g(x, y) = x - 2 y` (`c_x = 2`, `c_fast = 2`, `L_fy = 1`, `L_gx = 1`), for every `τ > 0` the
rescaled system is contracting on `WithLp 2 (ℝ × ℝ)`. -/
theorem weighted_contraction_witness {τ : ℝ} (hτ : 0 < τ) :
    ∃ w > (0 : ℝ), ∃ γ > (0 : ℝ), IsContractingOn
      (rescaledTwoTimescaleField (fun x y : ℝ ↦ -2 * x + y) (fun x y : ℝ ↦ x - 2 * y) τ w)
      univ γ :=
  isContractingOn_rescaledTwoTimescaleField (c_x := 2) (c_fast := 2) (L_fy := 1) (L_gx := 1)
    zero_le_one hτ
    (fun y ↦ ⟨zero_lt_two, fun x₁ _ x₂ _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; nlinarith⟩)
    (fun x y₁ y₂ ↦ by rw [show -2 * x + y₁ - (-2 * x + y₂) = y₁ - y₂ by ring, one_mul])
    (fun x ↦ ⟨zero_lt_two, fun y₁ _ y₂ _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; nlinarith⟩)
    (fun x₁ x₂ y ↦ by rw [show x₁ - 2 * y - (x₂ - 2 * y) = x₁ - x₂ by ring, one_mul])
    (by norm_num)

end Witnesses

end ODE

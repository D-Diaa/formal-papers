module

public import PaperLib.Analysis.LongRangeQuantumDynamics.MultiscaleLDTStep
public import PaperLib.Dynamics.Torus.KroneckerClosure

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Cube Covering, Torus-Orbit Volume, Single-Scale Semialgebraic Reduction, and Weighted Perturbation

Under standard Lean axioms, this module develops cube-level, torus-orbit, single-scale
analytic-to-semialgebraic, and Diophantine visiting estimates for long-range lattice Hamiltonians:

- Asymptotic comparison and decay-monotonicity lemmas (`exists_poly_lt_exp_rpow`,
  `exists_mul_rpow_lt_rpow`, `log_le_rpow_div`, `isStronglyGoodRegion_mono_decay`).
- 1D lattice-box cardinality and centered elementary regions (`card_latticeBox_one`,
  `mem_centeredElementaryRegions_one_iff`).
- Torus Haar orbit-preimage volume bound on `(-1, 2)^b` (`volume_cube_inter_orbit_bad_le`),
  cocycle translation covariance of `IsStronglyGoodRegion`
  (`isStronglyGoodRegion_translate_of_dynamics`), and uniform grid cube covering of `[0, 1]^b`
  (`exists_grid_cube_covering`).
- Uniform single-scale analytic-to-semialgebraic LDT bad-set reduction
  (`exists_semialgebraic_badSet_of_single_scale`).
- Exponentially-weighted diagonal perturbation on a good union (`greenEntry_goodUnion_perturb`).
- Diophantine sublinear semialgebraic visiting bound (`kronecker_diophantine_sublinear_visiting`).
- Multiscale contraction and covering-volume asymptotic threshold helpers
  (`exists_thresholds_scales_contraction`, `exists_thresholds_cover_volume`).

## References

* J. Bourgain and M. Goldstein, *On Nonperturbative Localization with Quasi-Periodic Potential*,
  Annals of Mathematics 152 (2000), 835–879, DOI `10.2307/2661356`.
* J. Bourgain, *Anderson Localization for Quasi-Periodic Lattice Schrödinger Operators on
  $\mathbb{Z}^d$, $d$ Arbitrary*, Geometric and Functional Analysis 17 (2007), 682–706,
  DOI `10.1007/s00039-007-0610-2`.
* S. Jitomirskaya, W. Liu, and Y. Shi, *Anderson localization for multi-frequency quasi-periodic
  operators on $\mathbb{Z}^d$*, Geometric and Functional Analysis 30 (2020), 457–481,
  DOI `10.1007/s00039-020-00530-8`.
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  DOI `10.1007/978-3-662-03718-8`.
* H. L. Cycon, R. G. Froese, W. Kirsch, and B. Simon, *Schrödinger Operators*, Springer, 1987,
  DOI `10.1007/978-3-540-77522-5`.
-/

noncomputable section

open Filter Set Topology MeasureTheory Metric PaperLib.Analysis.LongRangeQuantumDynamics
open scoped ENNReal InnerProductSpace ComplexConjugate
open Dynamics UnitAddTorus

namespace PaperLib.Dynamics

/-! ### 1. Asymptotic Helpers, 1D Boxes, Torus Orbit Volume, and Cube Covering -/

/-- Polynomial-vs-stretched-exponential threshold: `C * N ^ p < exp (c * N ^ γ)` for `N ≥ N₀`. -/
public theorem exists_poly_lt_exp_rpow {C p c γ : ℝ} (hC : 0 < C)
    (hc : 0 < c) (hγ : 0 < γ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ p < Real.exp (c * (N : ℝ) ^ γ) := by
  let k : ℕ := Nat.ceil ((p + 1) / γ)
  have hk_ge : p + 1 ≤ (k : ℝ) * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  let M : ℝ := C * (k.factorial : ℝ) / c ^ k
  refine ⟨max 1 (Nat.ceil M + 1), le_max_left _ _, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left 1 _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hMlt : M < (N : ℝ) := by
    have h1 : (Nat.ceil M : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (le_max_right 1 _).trans hN
    linarith [Nat.le_ceil M]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  have hck_pos : (0 : ℝ) < c ^ k := pow_pos hc k
  have h1 : C < (c ^ k / (k.factorial : ℝ)) * (N : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hMlt (div_pos hck_pos hfac_pos)
    rwa [show (c ^ k / (k.factorial : ℝ)) * M = C by
      dsimp only [M]; field_simp [hfac_pos.ne', hck_pos.ne']] at hmul
  have h2 : (N : ℝ) * (N : ℝ) ^ p ≤ ((N : ℝ) ^ γ) ^ k := by
    rw [show (N : ℝ) * (N : ℝ) ^ p = (N : ℝ) ^ (p + 1) by
      rw [Real.rpow_add hNpos, Real.rpow_one, mul_comm],
      ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, mul_comm γ (k : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hk_ge
  calc C * (N : ℝ) ^ p
      < ((c ^ k / (k.factorial : ℝ)) * (N : ℝ)) * (N : ℝ) ^ p :=
        mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hNpos p)
    _ = (c ^ k / (k.factorial : ℝ)) * ((N : ℝ) * (N : ℝ) ^ p) := by ring
    _ ≤ (c ^ k / (k.factorial : ℝ)) * ((N : ℝ) ^ γ) ^ k :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (c * (N : ℝ) ^ γ) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
    _ ≤ Real.exp (c * (N : ℝ) ^ γ) :=
        Real.pow_div_factorial_le_exp _ (by positivity) k

/-- Power-gap threshold: `C * N ^ e₁ < N ^ e₂` for `e₁ < e₂` and `N ≥ N₀`. -/
public theorem exists_mul_rpow_lt_rpow {C e₁ e₂ : ℝ} (hC : 0 < C) (he : e₁ < e₂) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ e₁ < (N : ℝ) ^ e₂ := by
  have hgap : 0 < e₂ - e₁ := sub_pos.2 he
  refine ⟨max 1 (Nat.ceil (C ^ (1 / (e₂ - e₁))) + 1), le_max_left _ _, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left 1 _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hlt : C ^ (1 / (e₂ - e₁)) < (N : ℝ) := by
    have h1 : (Nat.ceil (C ^ (1 / (e₂ - e₁))) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right 1 _).trans hN
    linarith [Nat.le_ceil (C ^ (1 / (e₂ - e₁)))]
  have hC_lt : C < (N : ℝ) ^ (e₂ - e₁) := by
    have hr := Real.rpow_lt_rpow (by positivity) hlt hgap
    rwa [← Real.rpow_mul hC.le, one_div_mul_cancel hgap.ne', Real.rpow_one] at hr
  exact (mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hNpos e₁)).trans_eq
    (by rw [← Real.rpow_add hNpos, sub_add_cancel])

/-- Logarithmic upper bound `log x ≤ x ^ ε / ε` for `1 ≤ x` and `0 < ε`. -/
public theorem log_le_rpow_div {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : ε * Real.log x = Real.log (x ^ ε) := by rw [Real.log_rpow hx0]
  have h2 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 ε)
  have h3 : ε * Real.log x ≤ x ^ ε := by linarith
  exact (le_div_iff₀ hε).2 (by linarith)

/-- Decay-rate monotonicity of `IsStronglyGoodRegion` on a fixed region. -/
public theorem isStronglyGoodRegion_mono_decay {d N : ℕ} {c₂ c₂' σ₁ : ℝ}
    {H : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2}
    {z : ℂ} {Λ : Finset (Fin d → ℤ)}
    (hSG : IsStronglyGoodRegion c₂ σ₁ H z N Λ) (hc : c₂' ≤ c₂) :
    IsStronglyGoodRegion c₂' σ₁ H z N Λ := by
  rw [isStronglyGoodRegion_iff] at hSG ⊢
  refine ⟨hSG.1, fun n hn n' hn' hdist ↦ (hSG.2 n hn n' hn' hdist).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hc) (norm_nonneg _)))⟩

/-- Cardinality of the 1D centered lattice box `latticeBox 1 N`. -/
public theorem card_latticeBox_one (N : ℕ) : (latticeBox 1 N).card = 2 * N + 1 := by
  rw [latticeBox_def, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]; omega

/-- In dimension `d = 1`, the only centered elementary region of scale `N` is `latticeBox 1 N`. -/
@[simp]
public theorem mem_centeredElementaryRegions_one_iff {N : ℕ} {Q : Finset (Fin 1 → ℤ)} :
    Q ∈ centeredElementaryRegions 1 N ↔ Q = latticeBox 1 N := by
  rw [centeredElementaryRegions_def]; simp

private lemma measurePreserving_torusMk_piIoc {b : ℕ} (s : Fin b → ℝ) :
    MeasurePreserving (torusMk (d := Fin b))
      (volume.restrict (Set.pi Set.univ fun i ↦ Set.Ioc (s i) (s i + 1))) volume := by
  have h1 := MeasureTheory.measurePreserving_pi
    (fun i : Fin b ↦ (volume : Measure ℝ).restrict (Set.Ioc (s i) (s i + 1)))
    (fun _ : Fin b ↦ (volume : Measure UnitAddCircle))
    (fun i ↦ UnitAddCircle.measurePreserving_mk (s i))
  have h2 : (volume : Measure (Fin b → ℝ)).restrict
        (Set.pi Set.univ fun i ↦ Set.Ioc (s i) (s i + 1)) =
      Measure.pi (fun i : Fin b ↦ (volume : Measure ℝ).restrict (Set.Ioc (s i) (s i + 1))) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [h2, volume_pi]; exact h1

/-- Orbit-preimage volume bound on a cube `Q ⊆ (-1, 2)^b` for a Haar measure-preserving torus map
lifting `f : ℝ^b → ℝ^b` and a target bad set `X ⊆ [0, 1]^b`. -/
public theorem volume_cube_inter_orbit_bad_le {b : ℕ}
    {f : (Fin b → ℝ) → (Fin b → ℝ)}
    {fTorus : UnitAddTorus (Fin b) → UnitAddTorus (Fin b)}
    (hfTorus_mk : ∀ x, fTorus (torusMk x) = torusMk (f x))
    (hfTorus_mp : MeasurePreserving fTorus volume volume)
    {X Q : Set (Fin b → ℝ)}
    (hX : X ⊆ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1))
    (hQ : Q ⊆ Set.pi Set.univ (fun _ : Fin b ↦ Set.Ioo (-1 : ℝ) 2)) :
    volume (Q ∩ {x : Fin b → ℝ | ∃ k : Fin b → ℤ, (fun i ↦ f x i - (k i : ℝ)) ∈ X}) ≤
      (3 : ℝ≥0∞) ^ b * volume X := by
  classical
  let E : Set (Fin b → ℝ) := toMeasurable volume X ∩ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc 0 1)
  have hE_meas : MeasurableSet E :=
    (measurableSet_toMeasurable volume X).inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
  have hE_vol : volume E ≤ volume X :=
    (measure_mono Set.inter_subset_left).trans_eq (measure_toMeasurable X)
  let J : (Fin b → ℝ) → Set (Fin b → ℝ) := fun s ↦ Set.pi Set.univ fun i ↦ Set.Ioc (s i) (s i + 1)
  let e := measurableEquivPiIoc (fun _ : Fin b ↦ (0 : ℝ))
  let A_tor : Set (UnitAddTorus (Fin b)) := (Subtype.val ∘ e) ⁻¹' E
  let Z_tor : Set (UnitAddTorus (Fin b)) := ⋃ i : Fin b, {z : UnitAddTorus (Fin b) | z i = 0}
  let E_tor : Set (UnitAddTorus (Fin b)) := A_tor ∪ Z_tor
  have hA_meas : MeasurableSet A_tor := (measurable_subtype_coe.comp e.measurable) hE_meas
  have hEtor_meas : MeasurableSet E_tor := hA_meas.union <|
    MeasurableSet.iUnion fun i ↦ (isClosed_singleton.preimage (continuous_apply i)).measurableSet
  have hZ_zero : volume Z_tor = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    have hsub : {z : UnitAddTorus (Fin b) | z i = 0} =
        Set.pi Set.univ
          (Function.update (fun _ : Fin b ↦ Set.univ) i ({0} : Set UnitAddCircle)) := by
      ext z; simp [Function.update_apply]
    rw [hsub, volume_pi, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Function.update_self])
  have hA_le : volume A_tor ≤ volume E := by
    rw [← (measurePreserving_torusMk_piIoc (b := b) 0).measure_preimage hA_meas.nullMeasurableSet,
      Measure.restrict_apply (hA_meas.preimage continuous_torusMk.measurable)]
    refine measure_mono fun x ⟨hxA, hxJ⟩ ↦ ?_
    have hxIoc : ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1) := fun i ↦ hxJ i (Set.mem_univ i)
    have heq : e (torusMk x) = ⟨x, hxIoc⟩ := by
      have : e.symm ⟨x, hxIoc⟩ = torusMk x := rfl
      rw [← this, MeasurableEquiv.apply_symm_apply]
    simpa only [A_tor, Set.mem_preimage, Function.comp_apply, heq] using hxA
  have hEtor_le : volume E_tor ≤ volume X :=
    ((measure_union_le A_tor Z_tor).trans (by rw [hZ_zero, add_zero]; exact hA_le)).trans hE_vol
  have hsub_pre : Q ∩ {x : Fin b → ℝ | ∃ k : Fin b → ℤ, (fun i ↦ f x i - (k i : ℝ)) ∈ X} ⊆
      ⋃ s : Fin b → Fin 3,
        J (fun i ↦ (s i : ℝ) - 1) ∩ (torusMk ⁻¹' (fTorus ⁻¹' E_tor)) := by
    intro x ⟨hxQ, k, hkx⟩
    have hcoord (i : Fin b) : ∃ t : Fin 3, x i ∈ Set.Ioc ((t : ℝ) - 1) ((t : ℝ) - 1 + 1) := by
      have ⟨h1, h2⟩ := hQ hxQ i (Set.mem_univ i)
      by_cases c0 : x i ≤ 0
      · exact ⟨⟨0, by omega⟩, by simp; constructor <;> linarith⟩
      · by_cases c1 : x i ≤ 1
        · exact ⟨⟨1, by omega⟩, by simp; constructor <;> linarith⟩
        · exact ⟨⟨2, by omega⟩, by simp; constructor <;> linarith⟩
    choose s hs using hcoord
    refine Set.mem_iUnion.2 ⟨s, fun i _ ↦ hs i, ?_⟩
    change fTorus (torusMk x) ∈ E_tor
    rw [hfTorus_mk x]
    let y : Fin b → ℝ := fun i ↦ f x i - (k i : ℝ)
    have htor_eq : torusMk (f x) = torusMk y := by
      rw [show f x = y + fun i ↦ (k i : ℝ) by ext i; simp [y], torusMk_add_intCast]
    rw [htor_eq]
    by_cases hzero : ∃ i : Fin b, y i = 0
    · obtain ⟨i, hi⟩ := hzero
      exact Or.inr (Set.mem_iUnion.2 ⟨i, by simp [torusMk_apply, hi]⟩)
    · push Not at hzero
      have hyIoc : ∀ i, y i ∈ Set.Ioc (0 : ℝ) (0 + 1) := fun i ↦ by
        have hcc := (hX hkx) i (Set.mem_univ i)
        exact ⟨lt_of_le_of_ne hcc.1 (Ne.symm (hzero i)), by linarith [hcc.2]⟩
      have heq : e (torusMk y) = ⟨y, hyIoc⟩ := by
        have : e.symm ⟨y, hyIoc⟩ = torusMk y := rfl
        rw [← this, MeasurableEquiv.apply_symm_apply]
      exact Or.inl (by
        simpa only [A_tor, Set.mem_preimage, Function.comp_apply, heq] using
          (Set.subset_inter (subset_toMeasurable volume X) hX) hkx)
  have hpiece (s : Fin b → Fin 3) :
      volume (J (fun i ↦ (s i : ℝ) - 1) ∩ (torusMk ⁻¹' (fTorus ⁻¹' E_tor))) ≤
        volume X := by
    have hpre_meas : MeasurableSet (fTorus ⁻¹' E_tor) := hfTorus_mp.measurable hEtor_meas
    rw [Set.inter_comm,
      ← Measure.restrict_apply (hpre_meas.preimage continuous_torusMk.measurable),
      (measurePreserving_torusMk_piIoc (fun i ↦ (s i : ℝ) - 1)).measure_preimage
        hpre_meas.nullMeasurableSet,
      hfTorus_mp.measure_preimage hEtor_meas.nullMeasurableSet]
    exact hEtor_le
  exact ((measure_mono hsub_pre).trans (measure_iUnion_fintype_le _ _)).trans <|
    (Finset.sum_le_sum fun s _ ↦ hpiece s).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl)

/-- Translation covariance of `IsStronglyGoodRegion` under a translation-invariant kernel `A`,
a `ℤ^b`-periodic potential `v`, and a torus cocycle `f` on an arbitrary finite region `Λ`. -/
public theorem isStronglyGoodRegion_translate_of_dynamics {d b N : ℕ} {C₁ c₁ c₂ σ₁ : ℝ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hA : IsLongRangeKernel C₁ c₁ A)
    (hA_tr : IsTranslationInvariantKernel A)
    {v : (Fin b → ℝ) → ℝ} (hv : IsRealAnalyticPeriodic b v)
    {f : (Fin d → ℤ) → (Fin b → ℝ) → (Fin b → ℝ)}
    (hf_add : ∀ m n x, torusMk (f (m + n) x) = torusMk (f m (f n x)))
    {z : ℂ} (hz : z.im ≠ 0) (x : Fin b → ℝ) (c : Fin d → ℤ) {Λ : Finset (Fin d → ℤ)}
    (hgood : IsStronglyGoodRegion c₂ σ₁ (longRangeOp A (fun m ↦ v (f m (f c x)))) z N Λ) :
    let Q := Λ.image (fun q ↦ c + q)
    ‖greenOp (longRangeOp A (fun m ↦ v (f m x))) (Q : Set (Fin d → ℤ)) z‖ ≤
        Real.exp ((N : ℝ) ^ σ₁) ∧
      ∀ a ∈ Q, ∀ c' ∈ Q, (N : ℝ) / 10 ≤ ‖a - c'‖ →
        ‖greenEntry (longRangeOp A (fun m ↦ v (f m x))) (Q : Set (Fin d → ℤ)) z a c'‖ ≤
          Real.exp (-c₂ * ‖a - c'‖) := by
  classical
  intro Q
  obtain ⟨M_b, _, hMv⟩ := hv.exists_forall_abs_le
  have hVx : BddAbove (Set.range fun m ↦ |v (f m x)|) :=
    ⟨M_b, by rintro _ ⟨m, rfl⟩; exact hMv (f m x)⟩
  have hVcx : BddAbove (Set.range fun m ↦ |v (f m (f c x))|) :=
    ⟨M_b, by rintro _ ⟨m, rfl⟩; exact hMv (f m (f c x))⟩
  have hv_shift (q : Fin d → ℤ) : v (f (c + q) x) = v (f q (f c x)) := by
    have htor : torusMk (f (c + q) x) = torusMk (f q (f c x)) := by
      rw [add_comm c q, hf_add q c x]
    obtain ⟨k, hk⟩ := torusMk_eq_iff.1 htor
    rw [hk]; exact (hv.periodic (f (c + q) x) k).symm
  let Λ₀ : Set (Fin d → ℤ) := (Λ : Set (Fin d → ℤ))
  let Q' : Set (Fin d → ℤ) := (Q : Set (Fin d → ℤ))
  let e : Λ₀ ≃ Q' :=
    { toFun := fun q ↦ ⟨c + q.1, Finset.mem_coe.2 (Finset.mem_image.2 ⟨q.1, q.2, rfl⟩)⟩
      invFun := fun p ↦ ⟨p.1 - c, by
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 (Finset.mem_coe.1 p.2)
        exact Finset.mem_coe.2 (by rw [← hqp, add_sub_cancel_left]; exact hq)⟩
      left_inv := fun q ↦ Subtype.ext (add_sub_cancel_left c q.1)
      right_inv := fun p ↦ Subtype.ext (add_sub_cancel c p.1) }
  have hmem {α β : Type} (φ : α ≃ β) (u : lp (fun _ : β ↦ ℂ) 2) :
      Memℓp (fun a : α ↦ u (φ a)) 2 := by
    have hsum : Summable (fun b : β ↦ ‖u b‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp u).summable
        (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine memℓp_gen ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_def] using
      hsum.comp_injective φ.injective
  let U : lp (fun _ : Λ₀ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Q' ↦ ℂ) 2 :=
    { toFun := fun u ↦ ⟨fun m ↦ u (e.symm m), hmem e.symm u⟩
      invFun := fun w ↦ ⟨fun q ↦ w (e q), hmem e w⟩
      left_inv := fun _ ↦ by ext q; simp [e]
      right_inv := fun _ ↦ by ext m; simp [e]
      map_add' := fun _ _ ↦ by ext m; rfl
      map_smul' := fun _ _ ↦ by ext m; rfl
      norm_map' := fun u ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          (⟨fun m ↦ u (e.symm m), hmem e.symm u⟩ : lp (fun _ : Q' ↦ ℂ) 2)
        have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
        change ‖(⟨fun m ↦ u (e.symm m), hmem e.symm u⟩ : lp (fun _ : Q' ↦ ℂ) 2)‖ ^ 2 = ‖u‖ ^ 2
        rw [h1, h2]
        exact e.symm.tsum_eq fun q ↦ ‖u q‖ ^ 2 }
  let H₁ := longRangeOp A (fun m ↦ v (f m x))
  let H₂ := longRangeOp A (fun m ↦ v (f m (f c x)))
  let T₁ := restrictedOp H₁ Q'; let T₂ := restrictedOp H₂ Λ₀
  have hconj_T (u : lp (fun _ : Λ₀ ↦ ℂ) 2) : U.symm (T₁ (U u)) = T₂ u := by
    ext q; change (T₁ (U u)) (e q) = (T₂ u) q
    rw [restrictedOp_apply, restrictedOp_apply, latticeRestriction_apply, latticeRestriction_apply,
      longRangeOp_apply hA hVx, longRangeOp_apply hA hVcx,
      latticeSubspaceIncl_apply_of_mem _ (e q).2, latticeSubspaceIncl_apply_of_mem _ q.2]
    have hpot : (v (f (c + q.1) x) : ℂ) * (U u) (e q) = (v (f q.1 (f c x)) : ℂ) * u q := by
      rw [hv_shift q.1]; change _ * u (e.symm (e q)) = _; rw [e.symm_apply_apply]
    have hhop : ∑' m' : Fin d → ℤ, A (c + q.1) m' * latticeSubspaceIncl Q' (U u) m' =
        ∑' q' : Fin d → ℤ, A q.1 q' * latticeSubspaceIncl Λ₀ u q' := by
      rw [← (Equiv.addLeft c).tsum_eq]; refine tsum_congr fun q' ↦ ?_
      change A (c + q.1) (c + q') * latticeSubspaceIncl Q' (U u) (c + q') = _
      rw [show A (c + q.1) (c + q') = A q.1 q' by
        simpa only [add_comm] using (isTranslationInvariantKernel_iff.1 hA_tr) q.1 q' c]
      congr 1; by_cases hq' : q' ∈ Λ₀
      · have hm' : c + q' ∈ Q' := (e ⟨q', hq'⟩).2
        rw [latticeSubspaceIncl_apply_of_mem _ hq', latticeSubspaceIncl_apply_of_mem _ hm']
        change u (e.symm ⟨c + q', hm'⟩) = u ⟨q', hq'⟩
        rw [show e.symm ⟨c + q', hm'⟩ = ⟨q', hq'⟩ from Subtype.ext (add_sub_cancel_left c q')]
      · have hm' : c + q' ∉ Q' := fun h ↦ by
          obtain ⟨r, hr, hrn⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
          exact hq' ((add_left_cancel hrn.symm : q' = r) ▸ hr)
        rw [latticeSubspaceIncl_apply_of_notMem _ hq', latticeSubspaceIncl_apply_of_notMem _ hm']
    change (∑' m', A (c + q.1) m' * latticeSubspaceIncl Q' (U u) m') +
        (v (f (c + q.1) x) : ℂ) * (U u) (e q) =
      (∑' q', A q.1 q' * latticeSubspaceIncl Λ₀ u q') + (v (f q.1 (f c x)) : ℂ) * u q
    rw [hhop, hpot]
  have hconj_G (w : lp (fun _ : Q' ↦ ℂ) 2) :
      greenOp H₁ Q' z w = U (greenOp H₂ Λ₀ z (U.symm w)) := by
    let w' : lp (fun _ : Q' ↦ ℂ) 2 := U (greenOp H₂ Λ₀ z (U.symm w))
    have hw'_eq : (T₁ - z • ContinuousLinearMap.id ℂ (lp (fun _ : Q' ↦ ℂ) 2)) w' = w := by
      have h2 := sub_apply_saResolvent
        (isSelfAdjoint_restrictedOp (isSelfAdjoint_longRangeOp hA (fun m ↦ v (f m (f c x)))) Λ₀)
        hz (U.symm w)
      have hT1 : T₁ w' = U (T₂ (greenOp H₂ Λ₀ z (U.symm w))) := by
        rw [← U.apply_symm_apply (T₁ w')]; exact congrArg U (hconj_T (greenOp H₂ Λ₀ z (U.symm w)))
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, hT1, ← map_smul, ← map_sub]
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, ← greenOp_def] at h2
      rw [h2, U.apply_symm_apply]
    have h1 := saResolvent_sub_apply
      (isSelfAdjoint_restrictedOp (isSelfAdjoint_longRangeOp hA (fun m ↦ v (f m x))) Q')
      hz w'
    rw [← greenOp_def] at h1
    dsimp only [T₁, H₁] at hw'_eq; dsimp only [H₁]; rwa [hw'_eq] at h1
  obtain ⟨hop_good, hdec_good⟩ := isStronglyGoodRegion_iff.1 hgood
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun w ↦ ?_,
      fun a ha c' hc' hdist ↦ ?_⟩
  · rw [hconj_G w, U.norm_map]
    exact ((greenOp H₂ Λ₀ z).le_opNorm (U.symm w)).trans
      ((mul_le_mul_of_nonneg_right hop_good (norm_nonneg _)).trans_eq (by rw [U.symm.norm_map]))
  · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.1 hc'
    have hsub : (c + q₁) - (c + q₂) = q₁ - q₂ := add_sub_add_left_eq_sub q₁ q₂ c
    have ha' : c + q₁ ∈ Q' := Finset.mem_coe.2 ha
    have hc'' : c + q₂ ∈ Q' := Finset.mem_coe.2 hc'
    have hsingle : U.symm (lp.single (E := fun _ : Q' ↦ ℂ) 2 ⟨c + q₂, hc''⟩ 1) =
        lp.single (E := fun _ : Λ₀ ↦ ℂ) 2 ⟨q₂, Finset.mem_coe.2 hq₂⟩ 1 := by
      ext r; change (lp.single (E := fun _ : Q' ↦ ℂ) 2 ⟨c + q₂, hc''⟩ 1) (e r) = _
      by_cases hr : r = ⟨q₂, Finset.mem_coe.2 hq₂⟩
      · subst hr; simp [e]
      · have hne : e r ≠ ⟨c + q₂, hc''⟩ :=
          fun h ↦ hr (Subtype.ext (add_left_cancel (congrArg Subtype.val h)))
        rw [lp.single_apply_ne _ _ _ hne, lp.single_apply_ne _ _ _ hr]
    have hentry_eq : greenEntry H₁ Q' z (c + q₁) (c + q₂) =
        greenEntry H₂ Λ₀ z q₁ q₂ := by
      rw [greenEntry_apply_of_mem _ _ ha' hc'',
        greenEntry_apply_of_mem _ _ (Finset.mem_coe.2 hq₁) (Finset.mem_coe.2 hq₂),
        hconj_G, hsingle]
      change greenOp H₂ Λ₀ z _ (e.symm ⟨c + q₁, ha'⟩) = _
      rw [show e.symm ⟨c + q₁, ha'⟩ = ⟨q₁, Finset.mem_coe.2 hq₁⟩ from
        Subtype.ext (add_sub_cancel_left c q₁)]
    rw [hentry_eq, hsub]
    exact hdec_good q₁ hq₁ q₂ hq₂ (by rwa [hsub] at hdist)

/-- Uniform grid covering of `[0, 1]^b` by at most `(5 / r)^b` cubes of half-width `r / 3`
centered in `[0, 1]^b`. -/
public theorem exists_grid_cube_covering (b : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    let M : ℕ := Nat.ceil (3 / r) + 1
    ∃ x_c : (Fin b → Fin M) → (Fin b → ℝ),
      (∀ k i, x_c k i ∈ Set.Icc (0 : ℝ) 1) ∧
      ((M : ℝ) ≤ 5 / r) ∧
      ∀ x : Fin b → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
        ∃ k : Fin b → Fin M, ∀ i, x i ∈ Set.Icc (x_c k i - r / 3) (x_c k i + r / 3) := by
  intro M
  let x_c : (Fin b → Fin M) → (Fin b → ℝ) := fun k i ↦ min (((k i : ℕ) : ℝ) * (r / 3)) 1
  have hr3 : 0 < r / 3 := by positivity
  have hMle : (M : ℝ) ≤ 5 / r := by
    dsimp only [M]; push_cast
    have hceil : (Nat.ceil (3 / r) : ℝ) < 3 / r + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (2 : ℝ) ≤ 2 / r := (le_div_iff₀ hr).2 (by linarith)
    have h5 : 3 / r + 2 / r = 5 / r := by ring
    linarith
  refine ⟨x_c, fun k i ↦ ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩, hMle,
    fun x hx ↦ ?_⟩
  have hk_lt : ∀ i : Fin b, Nat.floor (x i / (r / 3)) < M := fun i ↦ by
    refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
    have hdiv : x i / (r / 3) ≤ 3 / r :=
      (div_le_div_of_nonneg_right (hx i).2 hr3.le).trans_eq (by field_simp [hr.ne'])
    exact hdiv.trans (Nat.le_ceil _)
  refine ⟨fun i ↦ ⟨Nat.floor (x i / (r / 3)), hk_lt i⟩, fun i ↦ ?_⟩
  have hfl : ((Nat.floor (x i / (r / 3)) : ℕ) : ℝ) ≤ x i / (r / 3) :=
    Nat.floor_le (div_nonneg (hx i).1 hr3.le)
  have hfl_mul : ((Nat.floor (x i / (r / 3)) : ℕ) : ℝ) * (r / 3) ≤ x i :=
    (le_div_iff₀ hr3).1 hfl
  have hlt : x i / (r / 3) < ((Nat.floor (x i / (r / 3)) : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlt_mul : x i < ((Nat.floor (x i / (r / 3)) : ℕ) : ℝ) * (r / 3) + r / 3 := by
    have h1 := (div_lt_iff₀ hr3).1 hlt
    linarith
  have hmin : x_c (fun j ↦ ⟨Nat.floor (x j / (r / 3)), hk_lt j⟩) i =
      ((Nat.floor (x i / (r / 3)) : ℕ) : ℝ) * (r / 3) :=
    min_eq_left (hfl_mul.trans (hx i).2)
  rw [hmin]
  exact ⟨by linarith, hlt_mul.le⟩

/-! ### 2. Single-Scale Analytic-to-Semialgebraic Reduction -/

/-- **Single-scale analytic-to-semialgebraic reduction (1D)**: for fixed `(C_p, C_e)`, uniform
polynomial approximability `happrox`, `0 < σ₁ < 1`, and upper decay cap `c_hi > 0`, there exist
universal constants `C_deg, C_exp, N_as` (with `C_exp = 4 + C_e`, independent of `A`, `c_in`,
`c_out`, `E`, `ε`, and `N₁`) converting any single-scale LDT bad set `X₁ ⊆ [0, 1]^b` at `(c_in, σ₁)`
into a degree-bounded closed semialgebraic bad set `S ⊆ [0, 1]^b` with `volume S ≤ volume X₁` off
which every `Q ∈ centeredElementaryRegions 1 N₁` is `(c_out, (1 + σ₁) / 2)`-strongly good. -/
public theorem exists_semialgebraic_badSet_of_single_scale {b : ℕ}
    {v : (Fin b → ℝ) → ℝ} (hv : IsRealAnalyticPeriodic b v)
    {f : (Fin 1 → ℤ) → (Fin b → ℝ) → (Fin b → ℝ)}
    (C_p C_e : ℕ)
    (happrox : ∀ (N : ℕ) (B : ℝ), 1 ≤ B →
      ∃ P : (Fin 1 → ℤ) → MvPolynomial (Fin b) ℝ,
        (∀ n ∈ latticeBox 1 N, (P n).totalDegree ≤ C_p * (N + 1) ^ C_e * (Nat.ceil B + 1)) ∧
        (∀ n ∈ latticeBox 1 N, ∀ x ∈ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1),
          |v (f n x) - MvPolynomial.eval x (P n)| ≤ Real.exp (-B)))
    {σ₁ c_hi : ℝ} (hσ₁ : 0 < σ₁) (hσ₁lt : σ₁ < 1) (hc_hi : 0 < c_hi) :
    ∃ C_deg C_exp N_as : ℕ, 1 ≤ C_deg ∧ 1 ≤ N_as ∧ C_exp = 4 + C_e ∧
      ∀ {C₁ c₁ : ℝ} {A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ}, IsLongRangeKernel C₁ c₁ A →
      ∀ {E ε c_in c_out : ℝ} {N₁ : ℕ} {X₁ : Set (Fin b → ℝ)},
        0 < ε → N_as ≤ N₁ → 0 < c_out → c_out < c_in → c_in ≤ c_hi →
        (5 / 4 : ℝ) * Real.exp (-(c_in - c_out) * ((N₁ : ℝ) / 10)) < 1 / 2 →
        X₁ ⊆ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) →
        (∀ x : Fin b → ℝ, (∀ k : Fin b → ℤ, (fun i ↦ x i - (k i : ℝ)) ∉ X₁) →
          ∀ Q ∈ centeredElementaryRegions 1 N₁,
            IsStronglyGoodRegion c_in σ₁ (longRangeOp A (fun n ↦ v (f n x)))
              (E + ε * Complex.I) N₁ Q) →
        ∃ S ⊆ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1),
          MvPolynomial.IsSemialgebraicOfDegree b (C_deg * (N₁ + 1) ^ C_exp) S ∧
          volume S ≤ volume X₁ ∧
          ∀ x ∈ Set.pi Set.univ (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1) \ S,
            ∀ Q ∈ centeredElementaryRegions 1 N₁,
              IsStronglyGoodRegion c_out ((1 + σ₁) / 2)
                (longRangeOp A (fun n ↦ v (f n x))) (E + ε * Complex.I) N₁ Q := by
  classical
  let σ₁' : ℝ := (1 + σ₁) / 2
  have hσ₁'_pos : 0 < σ₁' := by dsimp only [σ₁']; linarith
  have hσ₁'_lt1 : σ₁' < 1 := by dsimp only [σ₁']; linarith
  have hσ₁_lt' : σ₁ < σ₁' := by dsimp only [σ₁']; linarith
  obtain ⟨Na, _, hNa⟩ := exists_mul_rpow_lt_rpow (C := 4) (by norm_num) hσ₁'_lt1
  obtain ⟨Nb, _, hNb⟩ := exists_mul_rpow_lt_rpow (C := 2) (by norm_num) hσ₁_lt'
  obtain ⟨Nc, _, hNc⟩ := exists_poly_lt_exp_rpow (C := 12) (p := 1) (c := 1 / 2) (γ := σ₁')
    (by norm_num) (by norm_num) hσ₁'_pos
  let N_as : ℕ := max 4 (max Na (max Nb Nc))
  let C_B : ℕ := Nat.ceil (3 * c_hi + 6)
  let C_s : ℕ := 2 * b + (3 ^ 1 + 1) * (1 + 3 ^ (2 * 1))
  let C_d : ℕ := max 1 (2 * 3 ^ 1 * (C_p * C_B))
  refine ⟨C_s * C_d, 4 + C_e, N_as, Nat.mul_pos (by dsimp only [C_s]; omega) (le_max_left 1 _),
    le_trans (by omega) (le_max_left 4 _), rfl, ?_⟩
  intro C₁ c₁ A hA E ε c_in c_out N₁ X₁ hεpos hN₁ hc_out0 hc_out_lt hc_in_le hExp3 hX₁sub hX₁good
  have hN₁_4 : 4 ≤ N₁ := le_trans (le_max_left _ _) hN₁
  have hN₁_1 : 1 ≤ N₁ := by omega
  have hN₁_a : Na ≤ N₁ := le_trans (le_max_left _ _) ((le_max_right _ _).trans hN₁)
  have hN₁_b : Nb ≤ N₁ := le_trans (le_max_left _ _)
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN₁))
  have hN₁_c : Nc ≤ N₁ := le_trans (le_max_right _ _)
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN₁))
  have hN₁R : (4 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁_4
  have hExp1 : 2 * (N₁ : ℝ) ^ σ₁' + 2 ≤ (N₁ : ℝ) := by
    have h1 := hNa N₁ hN₁_a; rw [Real.rpow_one] at h1; linarith
  have hExp2 : 4 * ((2 * (N₁ : ℝ) + 1) ^ 1) * Real.exp ((N₁ : ℝ) ^ σ₁) <
      Real.exp ((N₁ : ℝ) ^ σ₁') := by
    have h1 := hNb N₁ hN₁_b
    have h2 := hNc N₁ hN₁_c; rw [Real.rpow_one] at h2
    have hpoly : 4 * ((2 * (N₁ : ℝ) + 1) ^ 1) ≤ 12 * (N₁ : ℝ) := by rw [pow_one]; linarith
    exact ((mul_lt_mul_of_pos_right (hpoly.trans_lt h2) (Real.exp_pos _)).trans_eq
      (Real.exp_add _ _).symm).trans_le (Real.exp_le_exp.2 (by linarith))
  let z : ℂ := (E : ℂ) + (ε : ℂ) * Complex.I
  have hzim : z.im ≠ 0 := by simp [z, hεpos.ne']
  let B_N : ℝ := (3 * c_hi + 3) * (N₁ : ℝ) + 4
  let δ_N : ℝ := Real.exp (-B_N)
  obtain ⟨vtildePoly, hvdeg, hvapprox⟩ := happrox N₁ B_N (by dsimp only [B_N]; nlinarith)
  have hBN_ceil : Nat.ceil B_N + 1 ≤ C_B * (N₁ + 1) := (Nat.cast_le (α := ℝ)).1 <| by
    push_cast
    have hlt := (Nat.ceil_lt_add_one (by dsimp only [B_N]; positivity : 0 ≤ B_N)).le
    exact (by dsimp only [B_N] at hlt ⊢; nlinarith :
      (Nat.ceil B_N : ℝ) + 1 ≤ (3 * c_hi + 6) * ((N₁ : ℝ) + 1)).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  let M_mid : ℝ := (1 / 2 : ℝ) * Real.exp ((N₁ : ℝ) ^ σ₁')
  let θ_mid (a c : Fin 1 → ℤ) : ℝ := (1 / 2 : ℝ) * Real.exp (-c_out * ‖a - c‖)
  obtain ⟨S, hSsub, hSdeg, hSiff⟩ := exists_semialgebraic_badSet_for_approx (N := N₁) hA vtildePoly
    hvdeg z hzim M_mid θ_mid fun _ _ ↦ by positivity
  let vtilde (x : Fin b → ℝ) (n : Fin 1 → ℤ) : ℝ :=
    if n ∈ latticeBox 1 N₁ then MvPolynomial.eval x (vtildePoly n) else 0
  have hvtilde_bdd (x : Fin b → ℝ) : BddAbove (Set.range fun n ↦ |vtilde x n|) := by
    let t := insert (0 : ℝ) ((latticeBox 1 N₁).image fun n ↦ |MvPolynomial.eval x (vtildePoly n)|)
    refine ⟨t.max' (Finset.insert_nonempty _ _), ?_⟩
    rintro _ ⟨n, rfl⟩; dsimp only [vtilde]; split_ifs with hn
    · exact Finset.le_max' t _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨n, hn, rfl⟩))
    · rw [abs_zero]; exact Finset.le_max' t _ (Finset.mem_insert_self _ _)
  have hv_bdd (x : Fin b → ℝ) : BddAbove (Set.range fun n ↦ |v (f n x)|) :=
    let ⟨M, hM⟩ := hv.bddAbove_abs; ⟨M, by rintro _ ⟨n, rfl⟩; exact hM ⟨f n x, rfl⟩⟩
  have hvtilde_close : ∀ x ∈ Set.univ.pi (fun _ : Fin b ↦ Set.Icc (0 : ℝ) 1),
      ∀ n ∈ latticeBox 1 N₁, |vtilde x n - v (f n x)| ≤ δ_N := fun x hx n hn ↦ by
    simp only [vtilde, hn, ↓reduceIte]; rw [abs_sub_comm]; exact hvapprox n hn x hx
  have hsmall1 : δ_N * Real.exp ((N₁ : ℝ) ^ σ₁) ≤ 1 / 2 := by
    have hpow := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN₁_1 : (1 : ℝ) ≤ N₁)
      hσ₁_lt'.le
    exact ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.2 (by dsimp only [B_N]; nlinarith :
      -B_N + (N₁ : ℝ) ^ σ₁ ≤ -1))).trans <| by
        rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsmall2 : δ_N * M_mid ≤ 1 / 2 := (by dsimp only [M_mid, δ_N]; rw [← mul_assoc,
    mul_comm (Real.exp _), mul_assoc, ← Real.exp_add] : δ_N * M_mid = (1 / 2 : ℝ) *
      Real.exp (-B_N + (N₁ : ℝ) ^ σ₁')).trans_le ((mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by dsimp only [B_N]; nlinarith :
          -B_N + (N₁ : ℝ) ^ σ₁' ≤ 0)) (by norm_num)).trans_eq (by simp))
  have herr_hi : 2 * (Real.exp ((N₁ : ℝ) ^ σ₁')) ^ 2 * δ_N ≤
      (1 / 4 : ℝ) * Real.exp (-2 * c_hi * (N₁ : ℝ)) := by
    have hexp4 : Real.exp (-4 : ℝ) ≤ 1 / 8 := by
      have h4 : (16 : ℝ) ≤ Real.exp 4 := (by norm_num : (16 : ℝ) = 2 ^ 4).trans_le <|
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] :
          (2 : ℝ) ≤ Real.exp 1) 4).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
      rw [Real.exp_neg, show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num]
      exact (inv_le_inv₀ (Real.exp_pos 4) (by norm_num)).2 (by linarith)
    exact (by dsimp only [δ_N, B_N]; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_assoc,
        ← Real.exp_add]; congr 2; push_cast; ring :
      2 * (Real.exp ((N₁ : ℝ) ^ σ₁')) ^ 2 * δ_N = (2 * Real.exp (-4)) *
        Real.exp (2 * (N₁ : ℝ) ^ σ₁' - (3 * c_hi + 3) * (N₁ : ℝ))).trans_le <|
      mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by norm_num)
  refine ⟨S, hSsub, hSdeg.mono_degree ?_, ?_, ?_⟩
  · have hpow2 := Nat.one_le_pow (2 * 1) (N₁ + 1) (Nat.succ_pos N₁)
    have hs_le : 2 * b + (3 ^ 1 + 1) * (1 + 3 ^ (2 * 1) * (N₁ + 1) ^ (2 * 1)) ≤
        C_s * (N₁ + 1) ^ (2 * 1) := (Nat.add_le_add (Nat.le_mul_of_pos_right _ hpow2)
      (Nat.mul_le_mul_left _ ((Nat.add_le_add_right hpow2 _).trans_eq (by ring :
        (N₁ + 1) ^ (2 * 1) + 3 ^ (2 * 1) * (N₁ + 1) ^ (2 * 1) =
          (1 + 3 ^ (2 * 1)) * (N₁ + 1) ^ (2 * 1))))).trans_eq (by dsimp only [C_s]; ring)
    have hd_le : max 1 (2 * (3 ^ 1 * (N₁ + 1) ^ 1) *
        (C_p * (N₁ + 1) ^ C_e * (Nat.ceil B_N + 1))) ≤ C_d * (N₁ + 1) ^ (1 + C_e + 1) :=
      max_le (le_trans (le_max_left 1 _)
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow (1 + C_e + 1) (N₁ + 1) (Nat.succ_pos N₁))))
        (((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBN_ceil)).trans_eq (by
          rw [pow_add, pow_add, pow_one]; ring)).trans (Nat.mul_le_mul_right _ (le_max_right 1 _)))
    exact (Nat.mul_le_mul hs_le hd_le).trans_eq (by
      rw [show 4 + C_e = 2 * 1 + (1 + C_e + 1) by omega, pow_add]; ring)
  · refine (measure_mono ?_).trans (volume_periodicShiftBadSet_le hX₁sub)
    intro x hxS; refine ⟨hSsub hxS, ?_⟩; by_contra hno; push Not at hno
    obtain ⟨Q, hQ, hbad⟩ := (hSiff x (hSsub hxS)).1 hxS
    exact not_bad_approx_of_stronglyGood_of_params hA (hv_bdd x) (hvtilde_bdd x) hzim hN₁_1
      hσ₁_lt'.le (hc_out0.trans hc_out_lt) hc_out_lt (Real.exp_pos _).le hQ
      (fun n hn ↦ hvtilde_close x (hSsub hxS) n
        (subset_latticeBox_of_mem_centeredElementaryRegions hQ hn))
      (hX₁good x hno Q hQ) hsmall1
      (herr_hi.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by norm_num)))
      hExp2 hExp3 hbad
  · rintro x ⟨hxcube, hxnotS⟩ Q hQ
    have hnot := mt (fun h ↦ (hSiff x hxcube).2 ⟨Q, hQ, h⟩) hxnotS; push Not at hnot
    exact stronglyGood_of_not_bad_approx_of_params hA (hv_bdd x) (hvtilde_bdd x) hzim
      hc_out0 (Real.exp_pos _).le hQ
      (fun n hn ↦ hvtilde_close x hxcube n
        (subset_latticeBox_of_mem_centeredElementaryRegions hQ hn))
      hsmall2
      (herr_hi.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by norm_num)))
      hnot.1 hnot.2

/-! ### 3. Exponentially-Weighted Good-Union Perturbation -/

/-- **Exponentially-weighted diagonal perturbation on a good union**: if `M₀ : Matrix G G ℂ` has
`M₀.det ≠ 0` and exponentially decaying inverse `‖M₀⁻¹ a c‖ ≤ K_entry * exp (-η * ‖a - c‖)`, and
`M` is a diagonal perturbation of `M₀` with `‖M a a - M₀ a a‖ ≤ δ_pert` satisfying
`G.card * K_entry * δ_pert ≤ 1 / 2`, then `M.det ≠ 0` and
`‖M⁻¹ a c‖ ≤ 2 * K_entry * exp (-η * ‖a - c‖)` for all `a, c : G`. -/
public theorem greenEntry_goodUnion_perturb {d : ℕ} {G : Finset (Fin d → ℤ)}
    (M₀ M : Matrix G G ℂ) (hM₀ : M₀.det ≠ 0) {η K_entry δ_pert : ℝ}
    (hη : 0 ≤ η) (hK : 0 ≤ K_entry)
    (hinv : ∀ a c : G, ‖M₀⁻¹ a c‖ ≤ K_entry * Real.exp (-η * ‖a.1 - c.1‖))
    (hdiag : ∀ a c : G, a ≠ c → M a c = M₀ a c)
    (hpert : ∀ a : G, ‖M a a - M₀ a a‖ ≤ δ_pert)
    (hsmall : (G.card : ℝ) * K_entry * δ_pert ≤ 1 / 2) :
    M.det ≠ 0 ∧ ∀ a c : G, ‖M⁻¹ a c‖ ≤ 2 * K_entry * Real.exp (-η * ‖a.1 - c.1‖) := by
  classical
  have hinv_plain (a c : G) : ‖M₀⁻¹ a c‖ ≤ K_entry :=
    (hinv a c).trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hη) (norm_nonneg _)))
      hK).trans_eq (mul_one _))
  have hMdet : M.det ≠ 0 := (det_ne_zero_of_diag_perturb_le M₀ M hM₀ hK hinv_plain hdiag hpert
    (by simpa [Fintype.card_coe] using hsmall)).1
  refine ⟨hMdet, fun a c ↦ ?_⟩
  let dPos : G → ℂ := fun x ↦ Complex.exp ((η * ‖x.1 - c.1‖ : ℝ) : ℂ)
  let dNeg : G → ℂ := fun x ↦ Complex.exp ((-η * ‖x.1 - c.1‖ : ℝ) : ℂ)
  let D := Matrix.diagonal dPos; let Dinv := Matrix.diagonal dNeg
  have hd_prod (x : G) : dPos x * dNeg x = 1 := by
    dsimp only [dPos, dNeg]; rw [← Complex.exp_add]; simp
  have hD1 : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext x y
    by_cases h : x = y <;> simp [h, Matrix.one_apply, hd_prod]
  have hD2 : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext x y
    by_cases h : x = y <;> simp [h, Matrix.one_apply, mul_comm (dNeg _), hd_prod]
  have hDdet : D.det * Dinv.det = 1 := by rw [← Matrix.det_mul, hD1, Matrix.det_one]
  let A₀ : Matrix G G ℂ := D * M₀ * Dinv
  let A : Matrix G G ℂ := D * M * Dinv
  have hA₀_det : A₀.det = M₀.det := by
    dsimp only [A₀]; rw [Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm M₀.det, ← mul_assoc,
      hDdet, one_mul]
  have hA₀_inv : A₀⁻¹ = D * M₀⁻¹ * Dinv := Matrix.inv_eq_right_inv (by
    rw [show A₀ * (D * M₀⁻¹ * Dinv) = D * (M₀ * ((Dinv * D) * M₀⁻¹)) * Dinv by
        dsimp only [A₀]; simp only [Matrix.mul_assoc],
      hD2, Matrix.one_mul, Matrix.mul_nonsing_inv M₀ (Ne.isUnit hM₀), Matrix.mul_one, hD1])
  have hA_inv : A⁻¹ = D * M⁻¹ * Dinv := Matrix.inv_eq_right_inv (by
    rw [show A * (D * M⁻¹ * Dinv) = D * (M * ((Dinv * D) * M⁻¹)) * Dinv by
        dsimp only [A]; simp only [Matrix.mul_assoc],
      hD2, Matrix.one_mul, Matrix.mul_nonsing_inv M (Ne.isUnit hMdet), Matrix.mul_one, hD1])
  have hA₀_inv_le (x y : G) : ‖A₀⁻¹ x y‖ ≤ K_entry := by
    rw [hA₀_inv, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, norm_mul, norm_mul,
      ← mul_assoc, mul_right_comm ‖dPos x‖]
    have htri : ‖x.1 - c.1‖ - ‖y.1 - c.1‖ ≤ ‖x.1 - y.1‖ := by
      have := norm_sub_norm_le (x.1 - c.1) (y.1 - c.1); rwa [sub_sub_sub_cancel_right] at this
    rw [show ‖dPos x‖ * ‖dNeg y‖ = Real.exp (η * (‖x.1 - c.1‖ - ‖y.1 - c.1‖)) by
      dsimp only [dPos, dNeg]; rw [Complex.norm_exp_ofReal, Complex.norm_exp_ofReal, ← Real.exp_add]
      congr 1; ring]
    exact (mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htri hη)) (hinv x y)
      (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by
        rw [mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one])
  have hAdiag (x y : G) (hxy : x ≠ y) : A x y = A₀ x y := by
    dsimp only [A, A₀]; rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.diagonal_mul,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_diagonal, hdiag x y hxy]
  have hApert (x : G) : ‖A x x - A₀ x x‖ ≤ δ_pert := by
    dsimp only [A, A₀]; rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.diagonal_mul,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_diagonal,
      show dPos x * (M x x * dNeg x) - dPos x * (M₀ x x * dNeg x) =
        (dPos x * dNeg x) * (M x x - M₀ x x) by ring, hd_prod, one_mul]
    exact hpert x
  have hbound := (det_ne_zero_of_diag_perturb_le A₀ A (hA₀_det ▸ hM₀) hK hA₀_inv_le hAdiag hApert
    (by simpa [Fintype.card_coe] using hsmall)).2 a c
  rw [hA_inv, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal,
    show dNeg c = 1 by simp [dNeg], mul_one, norm_mul, Complex.norm_exp_ofReal] at hbound
  exact ((le_inv_mul_iff₀ (Real.exp_pos _)).2 hbound).trans_eq
    (by rw [← Real.exp_neg, mul_comm (Real.exp _), neg_mul])

/-! ### 4. Diophantine Sublinear Visiting Bound and Non-Vacuity Examples -/

/-- Sublinear semialgebraic visiting bound (with `δ_sub = 1`) for the 1D Diophantine torus
shift `f n x i = x i + (n 0 : ℝ) * α` satisfying `γ / |k| ^ τ ≤ |k * α - m|`, via
semialgebraic ball covering whenever `M_sub * τ < 1`. -/
public theorem kronecker_diophantine_sublinear_visiting {α γ τ M_sub : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ)
    (hdioph : ∀ k : ℤ, k ≠ 0 → ∀ m : ℤ, γ / |(k : ℝ)| ^ τ ≤ |(k : ℝ) * α - (m : ℝ)|)
    (hM0 : 0 < M_sub) (hM_lt : M_sub * τ < 1) :
    ∃ C_sub : ℝ, ∃ C_b : ℕ, 0 < C_sub ∧ 0 < C_b ∧
      ∀ {B : ℕ} {S : Set (Fin 1 → ℝ)} {η : ℝ} (x : Fin 1 → ℝ) (N : ℕ)
        [DecidablePred fun n : Fin 1 → ℤ ↦
          torusMk (fun i ↦ x i + (n 0 : ℝ) * α) ∈ torusMk '' S],
        1 ≤ B → S ⊆ Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) →
        MvPolynomial.IsSemialgebraicOfDegree 1 B S → 0 < η →
        MeasureTheory.volume S < ENNReal.ofReal η → 1 ≤ N →
        Real.log (N : ℝ) < M_sub * Real.log (1 / η) →
        (((latticeBox 1 N).filter fun n ↦
          torusMk (fun i ↦ x i + (n 0 : ℝ) * α) ∈ torusMk '' S).card : ℝ) ≤
          C_sub * (B : ℝ) ^ C_b * (N : ℝ) ^ (1 - (1 : ℝ)) := by
  let f : (Fin 1 → ℤ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun n x i ↦ x i + (n 0 : ℝ) * α
  let ε_gap : ℝ := 1 / M_sub - τ
  have hε_gap : 0 < ε_gap := by
    dsimp only [ε_gap]
    rw [sub_pos, lt_div_iff₀ hM0]
    linarith
  obtain ⟨N₀, _, hN₀⟩ := exists_mul_rpow_lt_rpow
    (C := 2 * (2 : ℝ) ^ τ / γ) (e₁ := 0) (e₂ := ε_gap) (by positivity) hε_gap
  obtain ⟨C₀, C₁_cov, _, hC₁_cov, hcov⟩ :=
    MvPolynomial.exists_finset_ball_cover_of_isSemialgebraicOfDegree 1 le_rfl
  let C_sub : ℝ := max (2 * (N₀ : ℝ) + 1) ((C₀ : ℝ) * 2 ^ C₁_cov)
  have hCsub_pos : 0 < C_sub := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_sub, C₁_cov, hCsub_pos, hC₁_cov, fun {B S η} x N _ hB1 hSsub hSdeg hη0 hSvol
      hN1 hlog ↦ ?_⟩
  have hB_pow : (1 : ℝ) ≤ (B : ℝ) ^ C₁_cov := one_le_pow₀ (by exact_mod_cast hB1)
  by_cases hN_lt : N < N₀
  · have hcard : (((latticeBox 1 N).filter fun n ↦
        torusMk (f n x) ∈ torusMk '' S).card : ℝ) ≤ 2 * (N₀ : ℝ) + 1 := by
      have h1 : ((latticeBox 1 N).filter fun n ↦
          torusMk (f n x) ∈ torusMk '' S).card ≤
          (latticeBox 1 N).card := Finset.card_filter_le _ _
      rw [card_latticeBox_one] at h1
      exact_mod_cast h1.trans (by omega)
    rw [sub_self, Real.rpow_zero, mul_one]
    have hle : 2 * (N₀ : ℝ) + 1 ≤ C_sub := le_max_left _ _
    nlinarith [hcard, hle, hB_pow]
  · have hN₀_le : N₀ ≤ N := Nat.le_of_not_lt hN_lt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hτ_gap_eq : τ + ε_gap = 1 / M_sub := by dsimp only [ε_gap]; ring
    have hlog_pow : Real.log ((N : ℝ) ^ (τ + ε_gap)) < Real.log (1 / η) := by
      rw [Real.log_rpow hN_pos, hτ_gap_eq, one_div]
      have h1 := mul_lt_mul_of_pos_left hlog (inv_pos.2 hM0)
      rwa [← mul_assoc, inv_mul_cancel₀ hM0.ne', one_mul] at h1
    have hNpow_lt : (N : ℝ) ^ (τ + ε_gap) < 1 / η :=
      (Real.log_lt_log_iff (Real.rpow_pos_of_pos hN_pos _) (by positivity)).1 hlog_pow
    have hη_lt : η < 1 / (N : ℝ) ^ (τ + ε_gap) :=
      (lt_div_iff₀ (Real.rpow_pos_of_pos hN_pos _)).2 <| by
        have h := (lt_div_iff₀ hη0).1 hNpow_lt; linarith
    have hη1 : η ≤ 1 := hη_lt.le.trans ((div_le_one (Real.rpow_pos_of_pos hN_pos _)).2
      (Real.one_le_rpow hN_ge1 (by positivity)))
    have h2η : 2 * η < γ / (2 * (N : ℝ)) ^ τ := by
      have h1 : 2 * η < 2 / (N : ℝ) ^ (τ + ε_gap) := by
        rw [show (2 : ℝ) / (N : ℝ) ^ (τ + ε_gap) = 2 * (1 / (N : ℝ) ^ (τ + ε_gap)) by ring]
        exact mul_lt_mul_of_pos_left hη_lt two_pos
      have hgap_lt : 2 * (2 : ℝ) ^ τ / γ < (N : ℝ) ^ ε_gap := by
        have h := hN₀ N hN₀_le
        rwa [Real.rpow_zero, mul_one] at h
      have h2N_pow : (2 * (N : ℝ)) ^ τ = (2 : ℝ) ^ τ * (N : ℝ) ^ τ :=
        Real.mul_rpow (by norm_num) hN_pos.le
      have hN_add : (N : ℝ) ^ (τ + ε_gap) = (N : ℝ) ^ τ * (N : ℝ) ^ ε_gap :=
        Real.rpow_add hN_pos _ _
      have hmul : 2 * (2 * (N : ℝ)) ^ τ < γ * (N : ℝ) ^ (τ + ε_gap) := by
        have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ hγ).1 hgap_lt)
          (Real.rpow_pos_of_pos hN_pos τ)
        calc 2 * (2 * (N : ℝ)) ^ τ
            = 2 * (2 : ℝ) ^ τ * (N : ℝ) ^ τ := by rw [h2N_pow, mul_assoc]
          _ < (N : ℝ) ^ ε_gap * γ * (N : ℝ) ^ τ := h
          _ = γ * ((N : ℝ) ^ τ * (N : ℝ) ^ ε_gap) := by ring
          _ = γ * (N : ℝ) ^ (τ + ε_gap) := by rw [hN_add]
      refine h1.trans ?_
      rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hN_pos _) (Real.rpow_pos_of_pos (by positivity) _)]
      exact hmul
    obtain ⟨T, _, hTcov, hTcard⟩ := hcov hSsub hSdeg hη0 hη1 (by simpa using hSvol.le)
    let F := (latticeBox 1 N).filter fun n ↦ torusMk (f n x) ∈ torusMk '' S
    have hF_sub : ∀ n ∈ F, ∃ c ∈ T,
        torusMk (f n x) ∈ torusMk '' Metric.ball c η := fun n hn ↦ by
      obtain ⟨y, hyS, hy_tor⟩ := (Finset.mem_filter.1 hn).2
      obtain ⟨c, hcT, hyc⟩ := Set.mem_iUnion₂.1 (hTcov hyS)
      exact ⟨c, hcT, y, hyc, hy_tor⟩
    choose φ hφT hφmem using fun n : F ↦ hF_sub n.1 n.2
    have hφ_inj : Function.Injective (fun n : F ↦ (⟨φ n, hφT n⟩ : T)) := by
      intro n₁ n₂ heq
      have hc_eq : φ n₁ = φ n₂ := congrArg Subtype.val heq
      obtain ⟨y₁, hy₁_ball, hy₁_tor⟩ := hφmem n₁
      obtain ⟨y₂, hy₂_ball, hy₂_tor⟩ := hφmem n₂
      rw [← hc_eq] at hy₂_ball
      obtain ⟨m₁, hm₁⟩ := torusMk_eq_iff.1 hy₁_tor
      obtain ⟨m₂, hm₂⟩ := torusMk_eq_iff.1 hy₂_tor
      let k : ℤ := n₁.1 0 - n₂.1 0
      let m0 : ℤ := m₁ 0 - m₂ 0
      have hm1_0 := congrFun hm₁ 0
      have hm2_0 := congrFun hm₂ 0
      have hdiff_eq : (k : ℝ) * α - (m0 : ℝ) = y₁ 0 - y₂ 0 := by
        have h1 : f n₁.1 x 0 - f n₂.1 x 0 = (k : ℝ) * α := by
          dsimp only [f, k]; push_cast; ring
        simp only [Pi.add_apply] at hm1_0 hm2_0
        dsimp only [m0]; push_cast; linarith
      have hy_dist : |y₁ 0 - y₂ 0| < 2 * η := by
        have hcoord {y : Fin 1 → ℝ} (hy : y ∈ Metric.ball (φ n₁) η) : |y 0 - φ n₁ 0| < η := by
          simpa [Real.norm_eq_abs, Pi.sub_apply] using (norm_le_pi_norm (y - φ n₁) 0).trans_lt
            (dist_eq_norm y (φ n₁) ▸ Metric.mem_ball.1 hy)
        have htri : |y₁ 0 - y₂ 0| ≤ |y₁ 0 - φ n₁ 0| + |y₂ 0 - φ n₁ 0| :=
          abs_sub_comm (y₂ 0) (φ n₁ 0) ▸ abs_sub_le (y₁ 0) (φ n₁ 0) (y₂ 0)
        linarith [hcoord hy₁_ball, hcoord hy₂_ball]
      have hsmall : |(k : ℝ) * α - (m0 : ℝ)| < γ / (2 * (N : ℝ)) ^ τ :=
        hdiff_eq ▸ hy_dist.trans h2η
      by_contra hne
      have hk_ne : k ≠ 0 := fun h0 ↦ hne (Subtype.ext (funext fun i ↦ by
        fin_cases i; exact sub_eq_zero.1 h0))
      have hn₁_bd : |n₁.1 0| ≤ (N : ℤ) :=
        abs_le.2 (mem_latticeBox_iff.1 (Finset.mem_filter.1 n₁.2).1 0)
      have hn₂_bd : |n₂.1 0| ≤ (N : ℤ) :=
        abs_le.2 (mem_latticeBox_iff.1 (Finset.mem_filter.1 n₂.2).1 0)
      have hk_bd : |k| ≤ 2 * (N : ℤ) := (abs_sub _ _).trans (by linarith)
      have hkR : |(k : ℝ)| ≤ 2 * (N : ℝ) := by exact_mod_cast hk_bd
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
      have hk_pos : (0 : ℝ) < |(k : ℝ)| := lt_of_lt_of_le zero_lt_one hk1
      have hpow_le : |(k : ℝ)| ^ τ ≤ (2 * (N : ℝ)) ^ τ := Real.rpow_le_rpow hk_pos.le hkR hτ.le
      have hdioph_bd : γ / (2 * (N : ℝ)) ^ τ ≤ |(k : ℝ) * α - (m0 : ℝ)| :=
        (div_le_div_of_nonneg_left hγ.le (Real.rpow_pos_of_pos hk_pos τ) hpow_le).trans
          (hdioph k hk_ne m0)
      linarith
    have hcard_le : F.card ≤ T.card := by simpa using Fintype.card_le_of_injective _ hφ_inj
    have hcardR : (F.card : ℝ) ≤ (C₀ : ℝ) * ((B : ℝ) + 1) ^ C₁_cov := by
      have h1 : (F.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard_le
      rw [Nat.cast_one, sub_self, Real.rpow_zero, mul_one] at hTcard
      exact h1.trans hTcard
    have hB2 : ((B : ℝ) + 1) ^ C₁_cov ≤ (2 * (B : ℝ)) ^ C₁_cov :=
      pow_le_pow_left₀ (by positivity)
        (by linarith [show (1 : ℝ) ≤ (B : ℝ) by exact_mod_cast hB1]) _
    rw [sub_self, Real.rpow_zero, mul_one]
    calc (F.card : ℝ) ≤ (C₀ : ℝ) * ((B : ℝ) + 1) ^ C₁_cov := hcardR
      _ ≤ (C₀ : ℝ) * (2 * (B : ℝ)) ^ C₁_cov := by gcongr
      _ = ((C₀ : ℝ) * 2 ^ C₁_cov) * (B : ℝ) ^ C₁_cov := by rw [mul_pow]; ring
      _ ≤ C_sub * (B : ℝ) ^ C₁_cov := by gcongr; exact le_max_right _ _

private example :
    let G : Finset (Fin 1 → ℤ) := {0}
    let M₀ : Matrix G G ℂ := fun _ _ ↦ 2
    let M : Matrix G G ℂ := fun _ _ ↦ (3 / 2 : ℂ)
    M₀.det ≠ 0 ∧ M.det ≠ 0 ∧
      ∀ a c : G, ‖M⁻¹ a c‖ ≤ 2 * (1 / 2 : ℝ) * Real.exp (-1 * ‖a.1 - c.1‖) := by
  intro G M₀ M
  have h0 : (0 : Fin 1 → ℤ) ∈ G := Finset.mem_singleton_self 0
  have hM₀_det : M₀.det ≠ 0 := by
    have : Unique G := ⟨⟨⟨0, h0⟩⟩, fun a ↦ Subtype.ext (Finset.mem_singleton.1 a.2)⟩
    rw [Matrix.det_unique]; simp [M₀]
  refine ⟨hM₀_det, greenEntry_goodUnion_perturb M₀ M hM₀_det zero_le_one (by norm_num) ?_
    (fun a c hac ↦ absurd (Subtype.ext ((Finset.mem_singleton.1 a.2).trans
      (Finset.mem_singleton.1 c.2).symm)) hac)
    (fun _ ↦ by
      dsimp only [M, M₀]
      rw [show ((3 / 2 : ℂ) - 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_eq_abs])
    (by rw [Finset.card_singleton 0]; norm_num)⟩
  intro a c
  have ha : a = ⟨0, h0⟩ := Subtype.ext (Finset.mem_singleton.1 a.2)
  have hc : c = ⟨0, h0⟩ := Subtype.ext (Finset.mem_singleton.1 c.2)
  subst ha hc
  have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv M₀ (Ne.isUnit hM₀_det)) ⟨0, h0⟩) ⟨0, h0⟩
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single (⟨0, h0⟩ : G)
    (fun k _ hk ↦ absurd (Subtype.ext (Finset.mem_singleton.1 k.2)) hk)
    (fun h ↦ absurd (Finset.mem_univ _) h)] at hmul
  have hinv_eq : M₀⁻¹ ⟨0, h0⟩ ⟨0, h0⟩ = (1 / 2 : ℂ) := by
    calc M₀⁻¹ ⟨0, h0⟩ ⟨0, h0⟩ = (1 / 2 : ℂ) * (2 * M₀⁻¹ ⟨0, h0⟩ ⟨0, h0⟩) := by ring
      _ = (1 / 2 : ℂ) := by rw [hmul, mul_one]
  rw [hinv_eq]; norm_num

private example :
    ∃ C_deg C_exp N_as : ℕ, 1 ≤ C_deg ∧ 1 ≤ N_as ∧ C_exp = 4 ∧
      ∃ S ⊆ Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
        MvPolynomial.IsSemialgebraicOfDegree 1 (C_deg * (max N_as 20 + 1) ^ C_exp) S ∧
        volume S = 0 := by
  obtain ⟨C_deg, C_exp, N_as, hCdeg, hNas, hCexp, hred⟩ :=
    exists_semialgebraic_badSet_of_single_scale (b := 1) (isRealAnalyticPeriodic_const 1 2)
      (f := fun _ x ↦ x) 1 0
      (fun N B _ ↦ ⟨fun _ ↦ MvPolynomial.C 2, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by
        simp only [MvPolynomial.eval_C, sub_self, abs_zero]; positivity⟩)
      (σ₁ := 1 / 2) (c_hi := 1) (by norm_num) (by norm_num) zero_lt_one
  have hA := isLongRangeKernel_zero 1
  let N₁ : ℕ := max N_as 20
  have hexp : (5 / 4 : ℝ) * Real.exp (-(1 - 1 / 2) * ((N₁ : ℝ) / 10)) < 1 / 2 := by
    have hge20 : (20 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast le_max_right N_as 20
    have h1 : Real.exp (-(1 - 1 / 2) * ((N₁ : ℝ) / 10)) ≤ Real.exp (-1 : ℝ) :=
      Real.exp_le_exp.2 (by linarith)
    have hinv : Real.exp (-1 : ℝ) ≤ 10 / 27 := by
      rw [Real.exp_neg, show (10 / 27 : ℝ) = (27 / 10 : ℝ)⁻¹ by norm_num]
      exact (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).2 (by linarith [Real.exp_one_gt_d9])
    linarith
  have hgood : ∀ x : Fin 1 → ℝ, (∀ k : Fin 1 → ℤ, (fun i ↦ x i - (k i : ℝ)) ∉ (∅ : Set _)) →
      ∀ Q ∈ centeredElementaryRegions 1 N₁,
        IsStronglyGoodRegion 1 (1 / 2) (longRangeOp (fun _ _ ↦ (0 : ℂ)) fun _ ↦ (2 : ℝ))
          (0 + 1 * Complex.I) N₁ Q := fun x _ Q _ ↦ by
    rw [isStronglyGoodRegion_iff]
    refine ⟨?_, fun a ha c hc hdist ↦ ?_⟩
    · refine (norm_greenOp_le (isSelfAdjoint_longRangeOp hA _) _ (by simp)).trans ?_
      rw [show ((0 : ℂ) + 1 * Complex.I).im = 1 by simp, abs_one, inv_one]
      exact Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have ha' : a ∈ (Q : Set (Fin 1 → ℤ)) := ha
      have hc' : c ∈ (Q : Set (Fin 1 → ℤ)) := hc
      have hV2 : BddAbove (Set.range fun _ : Fin 1 → ℤ ↦ |(2 : ℝ)|) := ⟨2, by simp⟩
      have hsub := sub_apply_saResolvent
        (isSelfAdjoint_restrictedOp (isSelfAdjoint_longRangeOp hA fun _ ↦ (2 : ℝ)) (Q : Set _))
        (by simp : (0 + 1 * Complex.I : ℂ).im ≠ 0)
        (lp.single (E := fun _ : (Q : Set (Fin 1 → ℤ)) ↦ ℂ) 2 ⟨c, hc'⟩ 1)
      have hres := congrArg (fun g : lp (fun _ : (Q : Set (Fin 1 → ℤ)) ↦ ℂ) 2 ↦ g ⟨a, ha'⟩) hsub
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, restrictedOp_apply, latticeRestriction_apply,
        longRangeOp_apply hA hV2, latticeSubspaceIncl_apply_of_mem _ ha', ← greenOp_def,
        ← greenEntry_apply_of_mem (longRangeOp (fun _ _ ↦ (0 : ℂ)) fun _ ↦ (2 : ℝ))
          (0 + 1 * Complex.I) ha' hc'] at hres
      simp only [zero_mul, tsum_zero, zero_add] at hres
      have hne : a ≠ c := by
        intro heq; rw [heq, sub_self, norm_zero] at hdist
        have hN20 : (20 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast le_max_right N_as 20
        linarith
      rw [lp.single_apply_ne _ _ _ (fun h ↦ hne (Subtype.mk.inj h))] at hres
      have hz0 : (2 : ℂ) - Complex.I ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
      have hge0 : greenEntry (longRangeOp (fun _ _ ↦ (0 : ℂ)) fun _ ↦ (2 : ℝ))
          (Q : Set (Fin 1 → ℤ)) (0 + 1 * Complex.I) a c = 0 :=
        (mul_eq_zero.1 (show ((2 : ℂ) - Complex.I) * _ = 0 by
          calc ((2 : ℂ) - Complex.I) * _
              = ((2 : ℝ) : ℂ) * greenEntry _ _ _ a c - (1 * Complex.I) * greenEntry _ _ _ a c := by
                  simp only [Complex.ofReal_ofNat, one_mul]; ring
            _ = 0 := by simpa using hres)).resolve_left hz0
      rw [hge0, norm_zero]; positivity
  obtain ⟨S, hSsub, hSdeg, hSvol, _⟩ := hred hA zero_lt_one (le_max_left N_as 20)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) le_rfl hexp
    (Set.empty_subset _) hgood
  exact ⟨C_deg, C_exp, N_as, hCdeg, hNas, hCexp, S, hSsub, hSdeg,
    le_antisymm (hSvol.trans (by simp)) bot_le⟩

private example :
    ∃ C_sub : ℝ, ∃ C_b : ℕ, 0 < C_sub ∧ 0 < C_b ∧
      ∀ {B : ℕ} {S : Set (Fin 1 → ℝ)} {η : ℝ} (x : Fin 1 → ℝ) (N : ℕ)
        [DecidablePred fun n : Fin 1 → ℤ ↦
          torusMk (fun i ↦ x i + (n 0 : ℝ) * Real.sqrt 2) ∈ torusMk '' S],
        1 ≤ B → S ⊆ Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) →
        MvPolynomial.IsSemialgebraicOfDegree 1 B S → 0 < η →
        MeasureTheory.volume S < ENNReal.ofReal η → 1 ≤ N →
        Real.log (N : ℝ) < (1 / 3 : ℝ) * Real.log (1 / η) →
        (((latticeBox 1 N).filter fun n ↦
          torusMk (fun i ↦ x i + (n 0 : ℝ) * Real.sqrt 2) ∈ torusMk '' S).card : ℝ) ≤
          C_sub * (B : ℝ) ^ C_b * (N : ℝ) ^ (1 - (1 : ℝ)) := by
  refine kronecker_diophantine_sublinear_visiting (α := Real.sqrt 2) (γ := 1 / 4) (τ := 1)
    (M_sub := 1 / 3) (by norm_num) zero_lt_one (fun k hk m ↦ ?_) (by norm_num) (by norm_num)
  rw [Real.rpow_one]
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := lt_of_lt_of_le zero_lt_one hk1
  by_cases hbig : (1 / 4 : ℝ) ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)|
  · exact (div_le_self (by norm_num) hk1).trans hbig
  · push Not at hbig
    have hZ_ne : k ^ 2 * 2 - m ^ 2 ≠ 0 := by
      intro h0
      have hR : ((k : ℝ) * Real.sqrt 2) ^ 2 = (m : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact_mod_cast sub_eq_zero.1 h0
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hR.symm with h | h
      · exact irrational_sqrt_two ⟨(m : ℚ) / (k : ℚ), by
          push_cast; exact ((eq_div_iff hkR).2 (by linarith)).symm⟩
      · exact irrational_sqrt_two ⟨-(m : ℚ) / (k : ℚ), by
          push_cast; exact ((eq_div_iff hkR).2 (by linarith)).symm⟩
    have hZ_ge1 : (1 : ℝ) ≤ |(k : ℝ) ^ 2 * 2 - (m : ℝ) ^ 2| := by
      exact_mod_cast Int.one_le_abs hZ_ne
    have hprod_eq : |(k : ℝ) ^ 2 * 2 - (m : ℝ) ^ 2| =
        |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| * |(k : ℝ) * Real.sqrt 2 + (m : ℝ)| := by
      rw [← abs_mul]; congr 1
      calc (k : ℝ) ^ 2 * 2 - (m : ℝ) ^ 2 = ((k : ℝ) * Real.sqrt 2) ^ 2 - (m : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
        _ = ((k : ℝ) * Real.sqrt 2 - (m : ℝ)) * ((k : ℝ) * Real.sqrt 2 + (m : ℝ)) := by ring
    have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hplus_bd : |(k : ℝ) * Real.sqrt 2 + (m : ℝ)| ≤ 4 * |(k : ℝ)| := by
      rw [show (k : ℝ) * Real.sqrt 2 + (m : ℝ) =
        2 * ((k : ℝ) * Real.sqrt 2) - ((k : ℝ) * Real.sqrt 2 - (m : ℝ)) by ring]
      have htri := abs_sub (2 * ((k : ℝ) * Real.sqrt 2)) ((k : ℝ) * Real.sqrt 2 - (m : ℝ))
      rw [abs_mul, abs_two, abs_mul, abs_of_pos (Real.sqrt_pos.2 (by norm_num))] at htri
      nlinarith [hk_pos, hsq2]
    have hprod_le : (1 : ℝ) ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| * (4 * |(k : ℝ)|) :=
      hZ_ge1.trans (hprod_eq ▸ mul_le_mul_of_nonneg_left hplus_bd (abs_nonneg _))
    rw [div_le_iff₀ hk_pos]; linarith

/-! ### 5. Multiscale Scale-Contraction and Covering-Volume Threshold Helpers -/

/-- Scale, contraction, and semialgebraic-sublinearity asymptotic thresholds for 1D multiscale
Schur–Cartan induction. -/
public theorem exists_thresholds_scales_contraction (b C_e C_b : ℕ)
    {C₁ c₁ δ_sub M_sub c_base : ℝ} (hb : 1 ≤ b) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁)
    (hδ0 : 0 < δ_sub) (hδ1 : δ_sub ≤ 1) (hMsub : 0 < M_sub)
    (hcbase0 : 0 < c_base) (hcbase_le : c_base ≤ c₁ / 4) :
    let σ₁ : ℝ := 1 - δ_sub / 8
    let σ₂ : ℝ := δ_sub / (8 * (b : ℝ))
    let β : ℝ := δ_sub / 16
    let α : ℝ := min (δ_sub / (8 * (1 + ((4 + C_e : ℕ) : ℝ) * (C_b : ℝ)))) (β * σ₂ / 2)
    ∃ N_t1 : ℕ, 64 ≤ N_t1 ∧ ∀ N : ℕ, N_t1 ≤ N →
      let N₁ : ℕ := Nat.floor ((N : ℝ) ^ α)
      let M_sc : ℕ := Nat.floor ((N : ℝ) ^ β)
      let Δc : ℝ := (c_base / 4) * (1 / (N₁ : ℝ)) ^ (1 / 2 : ℝ)
      4 * N₁ ≤ N ∧ 2 * M_sc ≤ N ∧ 1 ≤ N₁ ∧ 1 ≤ M_sc ∧
      ((1 / 2 : ℝ) * (N : ℝ) ^ α ≤ (N₁ : ℝ)) ∧ ((1 / 2 : ℝ) * (N : ℝ) ^ β ≤ (M_sc : ℝ)) ∧
      ((5 / 4 : ℝ) * Real.exp (-(Δc / 3) * ((N₁ : ℝ) / 10)) < 1 / 2) ∧
      Real.log (N : ℝ) < M_sub * Real.log (1 / (2 * Real.exp (-((N₁ : ℝ) ^ σ₂)))) ∧
      ((2 * (N₁ : ℝ) + 1) * C₁ * (∑' m : Fin 1 → ℤ, Real.exp (-(c₁ / 2) * ‖m‖)) *
        (Real.exp ((N₁ : ℝ) ^ ((1 + σ₁) / 2)) *
            Real.exp (-(c₁ / 2) * (9 * (N₁ : ℝ) / 10) + c_base * ((N₁ : ℝ) / 10)) +
          1 * Real.exp (-(Δc / 3) * ((N₁ : ℝ) / 10))) ≤ 1 / 2) ∧
      ((2 * (M_sc : ℝ) + 1) * C₁ * (∑' m : Fin 1 → ℤ, Real.exp (-(c₁ / 2) * ‖m‖)) *
        (Real.exp ((M_sc : ℝ) ^ σ₁) *
            Real.exp (-(c₁ / 2) * (9 * (M_sc : ℝ) / 10) + (c_base / 2) * ((M_sc : ℝ) / 10)) +
          1 * Real.exp (-(c_base / 4) * ((M_sc : ℝ) / 10))) ≤ 1 / 2) := by
  intro σ₁ σ₂ β α
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hσ₁1 : σ₁ < 1 := by dsimp only [σ₁]; linarith only [hδ0]
  have hσ₂0 : 0 < σ₂ := by dsimp only [σ₂]; positivity
  have hβ0 : 0 < β := by dsimp only [β]; positivity
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα_lt_β : α < β := by
    refine (min_le_right _ _).trans_lt ?_
    have hσ₂_lt1 : σ₂ < 1 :=
      (div_lt_one (by positivity)).2 (by nlinarith only [hb1, hδ0, hδ1])
    nlinarith only [hβ0, hσ₂_lt1]
  have hα_lt1 : α < 1 := hα_lt_β.trans (by dsimp only [β]; linarith only [hδ0, hδ1])
  have hβ_lt1 : β < 1 := by dsimp only [β]; linarith only [hδ0, hδ1]
  let S_c1 : ℝ := ∑' m : Fin 1 → ℤ, Real.exp (-(c₁ / 2) * ‖m‖)
  have hSc1_pos : 0 < S_c1 := lt_of_lt_of_le (Real.exp_pos _)
    ((summable_exp_neg_mul_norm (d := 1) (half_pos hc₁)).le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)
  let σ₁' : ℝ := (1 + σ₁) / 2
  have hσ₁'_lt1 : σ₁' < 1 := by dsimp only [σ₁']; linarith only [hσ₁1]
  have hα2 : 0 < α / 2 := half_pos hα0
  obtain ⟨N_n1, _, hN_n1⟩ := exists_mul_rpow_lt_rpow (C := 4) (by norm_num) hα_lt1
  obtain ⟨N_m1, _, hN_m1⟩ := exists_mul_rpow_lt_rpow (C := 2) (by norm_num) hβ_lt1
  obtain ⟨N_a1, _, hN_a1⟩ := exists_mul_rpow_lt_rpow (C := 2) (by norm_num) hα0
  obtain ⟨N_b1, _, hN_b1⟩ := exists_mul_rpow_lt_rpow (C := 2) (by norm_num) hβ0
  obtain ⟨N_gap, _, hN_gap⟩ := exists_poly_lt_exp_rpow
    (C := 5 / 2) (p := 0) (c := c_base / 240) (γ := α / 2) (by norm_num) (by positivity) hα2
  obtain ⟨N_c1a, _, hN_c1a⟩ := exists_poly_lt_exp_rpow
    (C := 12 * C₁ * S_c1) (p := α) (c := c_base / 240) (γ := α / 2)
    (by positivity) (by positivity) hα2
  obtain ⟨N_c1b, _, hN_c1b⟩ := exists_mul_rpow_lt_rpow (C := 40 / c₁) (by positivity) hσ₁'_lt1
  obtain ⟨N_c1b_N, _, hN_c1b_N⟩ :=
    exists_mul_rpow_lt_rpow (C := 2 * (N_c1b : ℝ)) (by positivity) hα0
  obtain ⟨N_c1b_e, _, hN_c1b_e⟩ := exists_poly_lt_exp_rpow
    (C := 12 * C₁ * S_c1) (p := α) (c := c₁ / 40) (γ := α) (by positivity) (by positivity) hα0
  obtain ⟨N_c2a, _, hN_c2a⟩ := exists_poly_lt_exp_rpow
    (C := 12 * C₁ * S_c1) (p := β) (c := c_base / 80) (γ := β) (by positivity) (by positivity) hβ0
  obtain ⟨N_c2b, _, hN_c2b⟩ := exists_mul_rpow_lt_rpow (C := 40 / c₁) (by positivity) hσ₁1
  obtain ⟨N_c2b_N, _, hN_c2b_N⟩ :=
    exists_mul_rpow_lt_rpow (C := 2 * (N_c2b : ℝ)) (by positivity) hβ0
  obtain ⟨N_c2b_e, _, hN_c2b_e⟩ := exists_poly_lt_exp_rpow
    (C := 12 * C₁ * S_c1) (p := β) (c := c₁ / 40) (γ := β) (by positivity) (by positivity) hβ0
  obtain ⟨N_sub1, _, hN_sub1⟩ := exists_mul_rpow_lt_rpow
    (C := 2 * (2 : ℝ) ^ σ₂) (by positivity) (show (0 : ℝ) < α * σ₂ by positivity)
  obtain ⟨N_sub2, _, hN_sub2⟩ := exists_mul_rpow_lt_rpow
    (C := (2 / M_sub) * (2 ^ σ₂) * (2 / (α * σ₂))) (by positivity)
    (show (α * σ₂ / 2) < α * σ₂ by nlinarith only [mul_pos hα0 hσ₂0])
  let A₁ := max (max N_n1 N_m1) (max N_a1 N_b1)
  let A₂ := max (max N_gap N_c1a) (max N_c1b_N N_c1b_e)
  let A₃ := max (max N_c2a N_c2b_N) (max N_c2b_e (max N_sub1 N_sub2))
  refine ⟨max 64 (max A₁ (max A₂ A₃)), le_max_left _ _, fun N hN ↦ ?_⟩
  simp only [A₁, A₂, A₃, max_le_iff] at hN
  rcases hN with ⟨hN64, ⟨⟨hNn1', hNm1'⟩, ⟨hNa1', hNb1'⟩⟩,
    ⟨⟨hNgap', hNc1a'⟩, ⟨hNc1bN', hNc1be'⟩⟩, ⟨⟨hNc2a', hNc2bN'⟩, ⟨hNc2be', hNsub1', hNsub2'⟩⟩⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 64) hN64
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  intro N₁ M_sc Δc
  have hNa_gt2 : 2 < (N : ℝ) ^ α := by simpa using hN_a1 N hNa1'
  have hNb_gt2 : 2 < (N : ℝ) ^ β := by simpa using hN_b1 N hNb1'
  have hN1_ge1 : 1 ≤ N₁ := Nat.floor_pos.2 (by linarith only [hNa_gt2])
  have hMsc_ge1 : 1 ≤ M_sc := Nat.floor_pos.2 (by linarith only [hNb_gt2])
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN1_ge1
  have hN1_lb : (1 / 2 : ℝ) * (N : ℝ) ^ α ≤ (N₁ : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((N : ℝ) ^ α), hNa_gt2]
  have hN1_ub : (N₁ : ℝ) ≤ (N : ℝ) ^ α := Nat.floor_le (by positivity)
  have hMsc_lb : (1 / 2 : ℝ) * (N : ℝ) ^ β ≤ (M_sc : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((N : ℝ) ^ β), hNb_gt2]
  have hMsc_ub : (M_sc : ℝ) ≤ (N : ℝ) ^ β := Nat.floor_le (by positivity)
  have h4N1 : 4 * N₁ ≤ N := by
    have h1 := hN_n1 N hNn1'; rw [Real.rpow_one] at h1
    exact_mod_cast (by linarith only [h1, hN1_ub] : (4 * (N₁ : ℝ)) < (N : ℝ)).le
  have h2Msc : 2 * M_sc ≤ N := by
    have h1 := hN_m1 N hNm1'; rw [Real.rpow_one] at h1
    exact_mod_cast (by linarith only [h1, hMsc_ub] : (2 * (M_sc : ℝ)) < (N : ℝ)).le
  have hΔc_lb : (c_base / 4) * (N : ℝ) ^ (-(α / 2)) ≤ Δc := by
    dsimp only [Δc]
    have hrp := Real.rpow_le_rpow (by positivity)
      (one_div_le_one_div_of_le hN1_pos hN1_ub) (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [one_div, ← Real.rpow_neg hNpos.le, ← Real.rpow_mul hNpos.le,
      show -α * (1 / 2) = -(α / 2) by ring] at hrp
    exact mul_le_mul_of_nonneg_left hrp (by positivity)
  have hΔc_N1_lb : (c_base / 8) * (N : ℝ) ^ (α / 2) ≤ Δc * (N₁ : ℝ) := by
    have h1 : (N : ℝ) ^ (-(α / 2)) * (N : ℝ) ^ α = (N : ℝ) ^ (α / 2) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    calc (c_base / 8) * (N : ℝ) ^ (α / 2)
        = ((c_base / 4) * (N : ℝ) ^ (-(α / 2))) * ((1 / 2 : ℝ) * (N : ℝ) ^ α) := by
          rw [mul_assoc _ ((N : ℝ) ^ (-(α / 2))), ← mul_assoc ((N : ℝ) ^ (-(α / 2))),
            mul_comm ((N : ℝ) ^ (-(α / 2))) (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ), h1]; ring
      _ ≤ Δc * (N₁ : ℝ) := mul_le_mul hΔc_lb hN1_lb (by positivity) (by positivity)
  have h54_lt : (5 / 4 : ℝ) * Real.exp (-(Δc / 3) * ((N₁ : ℝ) / 10)) < 1 / 2 := by
    have h1 := hN_gap N hNgap'; rw [Real.rpow_zero, mul_one] at h1
    have hle : (c_base / 240) * (N : ℝ) ^ (α / 2) ≤ (Δc / 3) * ((N₁ : ℝ) / 10) := by
      linarith only [div_le_div_of_nonneg_right hΔc_N1_lb (by norm_num : (0 : ℝ) ≤ 30)]
    have hexp_inv : Real.exp (-(Δc / 3) * ((N₁ : ℝ) / 10)) ≤
        (Real.exp ((c_base / 240) * (N : ℝ) ^ (α / 2)))⁻¹ := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith only [hle])
    have hinv_lt : (Real.exp ((c_base / 240) * (N : ℝ) ^ (α / 2)))⁻¹ < 2 / 5 := by
      rw [show (2 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) h1
    linarith only [hexp_inv.trans_lt hinv_lt]
  have hsub_cond : Real.log (N : ℝ) <
      M_sub * Real.log (1 / (2 * Real.exp (-((N₁ : ℝ) ^ σ₂)))) := by
    have hN1_rpow : ((1 / 2 : ℝ) ^ σ₂) * (N : ℝ) ^ (α * σ₂) ≤ (N₁ : ℝ) ^ σ₂ := by
      rw [Real.rpow_mul hNpos.le, ← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hN1_lb hσ₂0.le
    have hN1_ge2 : (2 : ℝ) ≤ (N₁ : ℝ) ^ σ₂ := by
      have h1 := hN_sub1 N hNsub1'; rw [Real.rpow_zero, mul_one] at h1
      have h2s : (0 : ℝ) < (2 : ℝ) ^ σ₂ := by positivity
      have h2_lt : (2 : ℝ) * (2 ^ σ₂) < (N : ℝ) ^ (α * σ₂) := by simpa using h1
      have h3 : (2 : ℝ) ≤ ((1 / 2 : ℝ) ^ σ₂) * (N : ℝ) ^ (α * σ₂) := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith only [mul_inv_cancel₀ h2s.ne', h2_lt, inv_pos.2 h2s]
      exact h3.trans hN1_rpow
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith only [Real.exp_one_gt_d9]
    have hlog_ge : (1 / 2 : ℝ) * (N₁ : ℝ) ^ σ₂ ≤
        Real.log (1 / (2 * Real.exp (-((N₁ : ℝ) ^ σ₂)))) := by
      rw [one_div (2 * Real.exp _), Real.log_inv,
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      linarith only [hN1_ge2, hlog2]
    have hN_sub_le : (N : ℝ) ^ (α * σ₂ / 2) / (α * σ₂ / 2) <
        M_sub * ((1 / 2 : ℝ) * (N₁ : ℝ) ^ σ₂) := by
      have h2s : (0 : ℝ) < (2 : ℝ) ^ σ₂ := by positivity
      have hmul := mul_lt_mul_of_pos_left (hN_sub2 N hNsub2') (div_pos hMsub (mul_pos two_pos h2s))
      have hlhs : (M_sub / (2 * (2 : ℝ) ^ σ₂)) *
          ((2 / M_sub * (2 : ℝ) ^ σ₂ * (2 / (α * σ₂))) * (N : ℝ) ^ (α * σ₂ / 2)) =
          (N : ℝ) ^ (α * σ₂ / 2) / (α * σ₂ / 2) := by
        field_simp [hMsub.ne', h2s.ne', hα0.ne', hσ₂0.ne']
      rw [hlhs] at hmul
      refine hmul.trans_le ?_
      rw [show (M_sub / (2 * (2 : ℝ) ^ σ₂)) * (N : ℝ) ^ (α * σ₂) =
        M_sub * ((1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ σ₂) * (N : ℝ) ^ (α * σ₂))) by
          rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]; ring]
      gcongr
    exact ((log_le_rpow_div hN1 (by positivity)).trans_lt hN_sub_le).trans_le
      (mul_le_mul_of_nonneg_left hlog_ge hMsub.le)
  have hN1_mul_le : (2 * (N₁ : ℝ) + 1) * C₁ * S_c1 ≤ 3 * C₁ * S_c1 * (N : ℝ) ^ α := by
    have h1 : 2 * (N₁ : ℝ) + 1 ≤ 3 * (N : ℝ) ^ α := by
      linarith only [hN1_ub, show (1 : ℝ) ≤ (N : ℝ) ^ α by exact Real.one_le_rpow hN1 hα0.le]
    calc (2 * (N₁ : ℝ) + 1) * C₁ * S_c1 ≤ (3 * (N : ℝ) ^ α) * C₁ * S_c1 := by gcongr
      _ = 3 * C₁ * S_c1 * (N : ℝ) ^ α := by ring
  have hcontr_N1 : (2 * (N₁ : ℝ) + 1) * C₁ * S_c1 *
      (Real.exp ((N₁ : ℝ) ^ σ₁') *
          Real.exp (-(c₁ / 2) * (9 * (N₁ : ℝ) / 10) + c_base * ((N₁ : ℝ) / 10)) +
        1 * Real.exp (-(Δc / 3) * ((N₁ : ℝ) / 10))) ≤ 1 / 2 := by
    have ht2 : (2 * (N₁ : ℝ) + 1) * C₁ * S_c1 *
        (1 * Real.exp (-(Δc / 3) * ((N₁ : ℝ) / 10))) ≤ 1 / 4 := by
      rw [one_mul]
      have hle : (c_base / 240) * (N : ℝ) ^ (α / 2) ≤ (Δc / 3) * ((N₁ : ℝ) / 10) := by
        linarith only [div_le_div_of_nonneg_right hΔc_N1_lb (by norm_num : (0 : ℝ) ≤ 30)]
      have hexp : Real.exp (-(Δc / 3) * ((N₁ : ℝ) / 10)) ≤
          (Real.exp ((c_base / 240) * (N : ℝ) ^ (α / 2)))⁻¹ := by
        rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith only [hle])
      have hprod := mul_le_mul hN1_mul_le hexp (Real.exp_pos _).le (by positivity)
      have hdiv : (12 * C₁ * S_c1 * (N : ℝ) ^ α) /
          Real.exp ((c_base / 240) * (N : ℝ) ^ (α / 2)) < 1 :=
        (div_lt_one (Real.exp_pos _)).2 (hN_c1a N hNc1a')
      linarith only [hprod, hdiv, show 3 * C₁ * S_c1 * (N : ℝ) ^ α *
          (Real.exp ((c_base / 240) * (N : ℝ) ^ (α / 2)))⁻¹ =
        ((12 * C₁ * S_c1 * (N : ℝ) ^ α) /
          Real.exp ((c_base / 240) * (N : ℝ) ^ (α / 2))) / 4 by ring]
    have ht1 : (2 * (N₁ : ℝ) + 1) * C₁ * S_c1 * (Real.exp ((N₁ : ℝ) ^ σ₁') *
        Real.exp (-(c₁ / 2) * (9 * (N₁ : ℝ) / 10) + c_base * ((N₁ : ℝ) / 10))) ≤ 1 / 4 := by
      have hN1_ge_nc1b : N_c1b ≤ N₁ := by
        have h1 := hN_c1b_N N hNc1bN'; rw [Real.rpow_zero, mul_one] at h1
        exact_mod_cast (by linarith only [h1, hN1_lb] : (N_c1b : ℝ) ≤ (N₁ : ℝ))
      have hexp_c1 : (N₁ : ℝ) ^ σ₁' ≤ (c₁ / 40) * (N₁ : ℝ) := by
        have h1 := hN_c1b N₁ hN1_ge_nc1b; rw [Real.rpow_one] at h1
        have hmul := mul_le_mul_of_nonneg_left h1.le
          (div_nonneg hc₁.le (by norm_num : (0 : ℝ) ≤ 40))
        rwa [show (c₁ / 40) * ((40 / c₁) * (N₁ : ℝ) ^ σ₁') = (N₁ : ℝ) ^ σ₁' by
          field_simp [hc₁.ne']] at hmul
      have hexp_bd : (N₁ : ℝ) ^ σ₁' +
          (-(c₁ / 2) * (9 * (N₁ : ℝ) / 10) + c_base * ((N₁ : ℝ) / 10)) ≤
          -(c₁ / 40) * (N : ℝ) ^ α := by
        have hcb_mul : c_base * ((N₁ : ℝ) / 10) ≤ (c₁ / 40) * (N₁ : ℝ) := by
          nlinarith only [hcbase_le, hN1_pos]
        have h1 : (N₁ : ℝ) ^ σ₁' +
            (-(c₁ / 2) * (9 * (N₁ : ℝ) / 10) + c_base * ((N₁ : ℝ) / 10)) ≤
            -(2 * c₁ / 5) * (N₁ : ℝ) := by linarith only [hexp_c1, hcb_mul]
        have h2 : -(2 * c₁ / 5) * (N₁ : ℝ) ≤ -(2 * c₁ / 5) * ((1 / 2 : ℝ) * (N : ℝ) ^ α) :=
          mul_le_mul_of_nonpos_left hN1_lb (by linarith only [hc₁])
        have hNα_pos : 0 ≤ (N : ℝ) ^ α := (Real.rpow_pos_of_pos hNpos α).le
        nlinarith only [h1, h2, hc₁, hNα_pos]
      have hexp : Real.exp ((N₁ : ℝ) ^ σ₁') *
          Real.exp (-(c₁ / 2) * (9 * (N₁ : ℝ) / 10) + c_base * ((N₁ : ℝ) / 10)) ≤
          (Real.exp ((c₁ / 40) * (N : ℝ) ^ α))⁻¹ := by
        rw [← Real.exp_add, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith only [hexp_bd])
      have hprod := mul_le_mul hN1_mul_le hexp
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
      have hdiv : (12 * C₁ * S_c1 * (N : ℝ) ^ α) / Real.exp ((c₁ / 40) * (N : ℝ) ^ α) < 1 :=
        (div_lt_one (Real.exp_pos _)).2 (hN_c1b_e N hNc1be')
      linarith only [hprod, hdiv, show 3 * C₁ * S_c1 * (N : ℝ) ^ α *
          (Real.exp ((c₁ / 40) * (N : ℝ) ^ α))⁻¹ =
        ((12 * C₁ * S_c1 * (N : ℝ) ^ α) / Real.exp ((c₁ / 40) * (N : ℝ) ^ α)) / 4 by ring]
    rw [mul_add]; linarith only [ht1, ht2]
  have hMsc_mul_le : (2 * (M_sc : ℝ) + 1) * C₁ * S_c1 ≤ 3 * C₁ * S_c1 * (N : ℝ) ^ β := by
    have h1 : 2 * (M_sc : ℝ) + 1 ≤ 3 * (N : ℝ) ^ β := by
      linarith only [hMsc_ub, show (1 : ℝ) ≤ (N : ℝ) ^ β by exact Real.one_le_rpow hN1 hβ0.le]
    calc (2 * (M_sc : ℝ) + 1) * C₁ * S_c1 ≤ (3 * (N : ℝ) ^ β) * C₁ * S_c1 := by gcongr
      _ = 3 * C₁ * S_c1 * (N : ℝ) ^ β := by ring
  have hcontr_M : (2 * (M_sc : ℝ) + 1) * C₁ * S_c1 *
      (Real.exp ((M_sc : ℝ) ^ σ₁) *
          Real.exp (-(c₁ / 2) * (9 * (M_sc : ℝ) / 10) + (c_base / 2) * ((M_sc : ℝ) / 10)) +
        1 * Real.exp (-(c_base / 4) * ((M_sc : ℝ) / 10))) ≤ 1 / 2 := by
    have mt2 : (2 * (M_sc : ℝ) + 1) * C₁ * S_c1 *
        (1 * Real.exp (-(c_base / 4) * ((M_sc : ℝ) / 10))) ≤ 1 / 4 := by
      rw [one_mul]
      have hexp : Real.exp (-(c_base / 4) * ((M_sc : ℝ) / 10)) ≤
          (Real.exp ((c_base / 80) * (N : ℝ) ^ β))⁻¹ := by
        rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by
          linarith only [mul_le_mul_of_nonneg_left hMsc_lb (by positivity : 0 ≤ c_base / 40)])
      have hprod := mul_le_mul hMsc_mul_le hexp (Real.exp_pos _).le (by positivity)
      have hdiv : (12 * C₁ * S_c1 * (N : ℝ) ^ β) / Real.exp ((c_base / 80) * (N : ℝ) ^ β) < 1 :=
        (div_lt_one (Real.exp_pos _)).2 (hN_c2a N hNc2a')
      linarith only [hprod, hdiv, show 3 * C₁ * S_c1 * (N : ℝ) ^ β *
          (Real.exp ((c_base / 80) * (N : ℝ) ^ β))⁻¹ =
        ((12 * C₁ * S_c1 * (N : ℝ) ^ β) / Real.exp ((c_base / 80) * (N : ℝ) ^ β)) / 4 by ring]
    have mt1 : (2 * (M_sc : ℝ) + 1) * C₁ * S_c1 * (Real.exp ((M_sc : ℝ) ^ σ₁) *
        Real.exp (-(c₁ / 2) * (9 * (M_sc : ℝ) / 10) + (c_base / 2) * ((M_sc : ℝ) / 10))) ≤
        1 / 4 := by
      have hMsc_ge_nc2b : N_c2b ≤ M_sc := by
        have h1 := hN_c2b_N N hNc2bN'; rw [Real.rpow_zero, mul_one] at h1
        exact_mod_cast (by linarith only [h1, hMsc_lb] : (N_c2b : ℝ) ≤ (M_sc : ℝ))
      have hexp_c1 : (M_sc : ℝ) ^ σ₁ ≤ (c₁ / 40) * (M_sc : ℝ) := by
        have h1 := hN_c2b M_sc hMsc_ge_nc2b; rw [Real.rpow_one] at h1
        have hmul := mul_le_mul_of_nonneg_left h1.le
          (div_nonneg hc₁.le (by norm_num : (0 : ℝ) ≤ 40))
        rwa [show (c₁ / 40) * ((40 / c₁) * (M_sc : ℝ) ^ σ₁) = (M_sc : ℝ) ^ σ₁ by
          field_simp [hc₁.ne']] at hmul
      have hexp_bd : (M_sc : ℝ) ^ σ₁ +
          (-(c₁ / 2) * (9 * (M_sc : ℝ) / 10) + (c_base / 2) * ((M_sc : ℝ) / 10)) ≤
          -(c₁ / 40) * (N : ℝ) ^ β := by
        have hMsc_pos : (0 : ℝ) < (M_sc : ℝ) := by exact_mod_cast hMsc_ge1
        have hcb_mul : (c_base / 2) * ((M_sc : ℝ) / 10) ≤ (c₁ / 80) * (M_sc : ℝ) := by
          nlinarith only [hcbase_le, hMsc_pos]
        have h1 : (M_sc : ℝ) ^ σ₁ +
            (-(c₁ / 2) * (9 * (M_sc : ℝ) / 10) + (c_base / 2) * ((M_sc : ℝ) / 10)) ≤
            -(15 * c₁ / 40) * (M_sc : ℝ) := by
          nlinarith only [hexp_c1, hcb_mul, hc₁, hMsc_pos]
        have h2 : -(15 * c₁ / 40) * (M_sc : ℝ) ≤ -(15 * c₁ / 40) * ((1 / 2 : ℝ) * (N : ℝ) ^ β) :=
          mul_le_mul_of_nonpos_left hMsc_lb (by linarith only [hc₁])
        have hNβ_pos : 0 ≤ (N : ℝ) ^ β := (Real.rpow_pos_of_pos hNpos β).le
        nlinarith only [h1, h2, hc₁, hNβ_pos]
      have hexp : Real.exp ((M_sc : ℝ) ^ σ₁) *
          Real.exp (-(c₁ / 2) * (9 * (M_sc : ℝ) / 10) + (c_base / 2) * ((M_sc : ℝ) / 10)) ≤
          (Real.exp ((c₁ / 40) * (N : ℝ) ^ β))⁻¹ := by
        rw [← Real.exp_add, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith only [hexp_bd])
      have hprod := mul_le_mul hMsc_mul_le hexp
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
      have hdiv : (12 * C₁ * S_c1 * (N : ℝ) ^ β) / Real.exp ((c₁ / 40) * (N : ℝ) ^ β) < 1 :=
        (div_lt_one (Real.exp_pos _)).2 (hN_c2b_e N hNc2be')
      linarith only [hprod, hdiv, show 3 * C₁ * S_c1 * (N : ℝ) ^ β *
          (Real.exp ((c₁ / 40) * (N : ℝ) ^ β))⁻¹ =
        ((12 * C₁ * S_c1 * (N : ℝ) ^ β) / Real.exp ((c₁ / 40) * (N : ℝ) ^ β)) / 4 by ring]
    rw [mul_add]; linarith only [mt1, mt2]
  exact ⟨h4N1, h2Msc, hN1_ge1, hMsc_ge1, hN1_lb, hMsc_lb, h54_lt, hsub_cond, hcontr_N1, hcontr_M⟩

/-- Covering-cube good-point existence and total exceptional-set volume thresholds for 1D
multiscale Schur–Cartan induction. -/
public theorem exists_thresholds_cover_volume (b C_e C_b d_lip : ℕ)
    {c₁ ρ L_V C_lip δ_sub c_base : ℝ}
    (hb : 1 ≤ b) (hc₁ : 0 < c₁) (hρ : 0 < ρ) (hLV : 0 ≤ L_V)
    (hClip : 0 < C_lip) (hδ0 : 0 < δ_sub) (hcbase0 : 0 < c_base) :
    let σ₁ : ℝ := 1 - δ_sub / 8
    let σ₂ : ℝ := δ_sub / (8 * (b : ℝ))
    let β : ℝ := δ_sub / 16
    let α : ℝ := min (δ_sub / (8 * (1 + ((4 + C_e : ℕ) : ℝ) * (C_b : ℝ)))) (β * σ₂ / 2)
    ∃ N_t3 : ℕ, 1 ≤ N_t3 ∧ ∀ N : ℕ, N_t3 ≤ N →
      ∀ {M_sc : ℕ} {K_G D_cart r : ℝ},
      0 < K_G → 0 < D_cart →
      (1 / 2 : ℝ) * (N : ℝ) ^ β ≤ (M_sc : ℝ) →
      K_G ≤ 4 * Real.exp ((1 + c₁ / 40) * (N : ℝ) ^ α) →
      D_cart ≤ (5 + c_base / 20) * (N : ℝ) ^ (1 - 3 * δ_sub / 4 + β) →
      r = min (1 / 2) (min (ρ / (8 * (C_lip * (1 + (N : ℝ)) ^ d_lip)))
        (1 / (4 * (2 * (N : ℝ) + 1) * K_G * (L_V + 1) * (C_lip * (1 + (N : ℝ)) ^ d_lip)))) →
      ((3 : ℝ) ^ b * (2 * (N : ℝ) + 1) * Real.exp (-((M_sc : ℝ) ^ σ₂)) < (2 * r / 3) ^ b) ∧
      ((5 / r) ^ b * (200 * (b : ℝ) * r ^ b *
        Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1)) *
          (((1 / 4 : ℝ) * (N : ℝ) ^ σ₁) / D_cart) ^ ((b : ℝ)⁻¹))) ≤
        Real.exp (-((N : ℝ) ^ σ₂))) := by
  intro σ₁ σ₂ β α
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le zero_lt_one hb1
  have hσ₂0 : 0 < σ₂ := by dsimp only [σ₂]; positivity
  have hβ0 : 0 < β := by dsimp only [β]; positivity
  have hα0 : 0 < α := by dsimp only [α]; positivity
  let C_D : ℝ := 5 + c_base / 20
  let c_cart : ℝ := (1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1)
  let γ_cart : ℝ := δ_sub / (4 * (b : ℝ))
  have hγ_cart_pos : 0 < γ_cart := by positivity
  have hσ₂_lt_γ : σ₂ < γ_cart :=
    div_lt_div_of_pos_left hδ0 (by positivity) (by linarith only [hbpos])
  have hbγ_eq : (b : ℝ) * γ_cart = δ_sub / 4 := by dsimp only [γ_cart]; field_simp [hbpos.ne']
  have hγ_lt_diff : 1 - 3 * δ_sub / 4 + β + (b : ℝ) * γ_cart < σ₁ := by
    rw [hbγ_eq]; dsimp only [β, σ₁]; linarith only [hδ0]
  have hα_lt_βσ₂ : α < β * σ₂ := by
    refine (min_le_right _ _).trans_lt ?_; linarith only [mul_pos hβ0 hσ₂0]
  let C_inv_r : ℝ := 2 + 8 * C_lip * 2 ^ d_lip / ρ + 48 * (L_V + 1) * C_lip * 2 ^ d_lip
  obtain ⟨N_cd, _, hN_cd⟩ := exists_mul_rpow_lt_rpow (C := 4 * C_D) (by positivity) hγ_lt_diff
  obtain ⟨N_cv, _, hN_cv⟩ := exists_poly_lt_exp_rpow
    (C := 200 * (b : ℝ) * (5 : ℝ) ^ b) (p := 0) (c := c_cart / 2) (γ := γ_cart)
    (by positivity) (by positivity) hγ_cart_pos
  obtain ⟨N_vc, _, hN_vc⟩ := exists_mul_rpow_lt_rpow (C := 2 / c_cart) (by positivity) hσ₂_lt_γ
  obtain ⟨N_r_exp, _, hN_rexp⟩ := exists_mul_rpow_lt_rpow
    (C := 2 * (2 : ℝ) ^ σ₂ * (b : ℝ) * (1 + c₁ / 40)) (by positivity) hα_lt_βσ₂
  obtain ⟨N_r_poly, _, hN_rpoly⟩ := exists_poly_lt_exp_rpow
    (C := ((9 / 2 : ℝ) * C_inv_r) ^ b * 3) (p := (b : ℝ) * (d_lip + 1) + 1)
    (c := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ σ₂) (γ := β * σ₂)
    (by positivity) (by positivity) (mul_pos hβ0 hσ₂0)
  refine ⟨max 1 (max (max N_cd N_cv) (max N_vc (max N_r_exp N_r_poly))), le_max_left _ _,
    fun N hN ↦ ?_⟩
  simp only [max_le_iff] at hN
  rcases hN with ⟨hN1_nat, ⟨hNcd', hNcv'⟩, ⟨hNvc', hNrexp', hNrpoly'⟩⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1_nat
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  intro M_sc K_G D_cart r hKG_pos hD_pos hMsc_lb hKG_exp_alpha hDcart_le hr_def
  have hr_pos : 0 < r := by rw [hr_def]; positivity
  have hx0_bd : (3 : ℝ) ^ b * (2 * (N : ℝ) + 1) * Real.exp (-((M_sc : ℝ) ^ σ₂)) <
      (2 * r / 3) ^ b := by
    have h1r : 1 / r ≤ C_inv_r * (N : ℝ) ^ (d_lip + 1) *
        Real.exp ((1 + c₁ / 40) * (N : ℝ) ^ α) := by
      have hNpow : (1 + (N : ℝ)) ^ d_lip ≤ 2 ^ d_lip * (N : ℝ) ^ d_lip := by
        calc (1 + (N : ℝ)) ^ d_lip ≤ (2 * (N : ℝ)) ^ d_lip :=
              pow_le_pow_left₀ (by positivity) (by linarith only [hN1]) _
          _ = 2 ^ d_lip * (N : ℝ) ^ d_lip := by rw [mul_pow]
      have hN_d : 1 ≤ (N : ℝ) ^ (d_lip + 1) := one_le_pow₀ hN1
      have hE_ge1 : 1 ≤ Real.exp ((1 + c₁ / 40) * (N : ℝ) ^ α) := Real.one_le_exp (by positivity)
      have hNd_le : (N : ℝ) ^ d_lip ≤ (N : ℝ) ^ (d_lip + 1) :=
        pow_le_pow_right₀ hN1 (Nat.le_succ d_lip)
      let B_prod : ℝ := C_inv_r * (N : ℝ) ^ (d_lip + 1) *
        Real.exp ((1 + c₁ / 40) * (N : ℝ) ^ α)
      have hB_pos : 0 < B_prod := by dsimp only [B_prod, C_inv_r]; positivity
      have hC_ge2 : 2 ≤ C_inv_r := by
        dsimp only [C_inv_r]
        linarith only [show 0 ≤ 8 * C_lip * 2 ^ d_lip / ρ +
          48 * (L_V + 1) * C_lip * 2 ^ d_lip by positivity]
      have h1 : 2 ≤ B_prod := by
        calc (2 : ℝ) ≤ C_inv_r := hC_ge2
          _ ≤ C_inv_r * (N : ℝ) ^ (d_lip + 1) := le_mul_of_one_le_right (by positivity) hN_d
          _ ≤ B_prod :=
            le_mul_of_one_le_right (mul_nonneg (by positivity) (pow_nonneg hNpos.le _)) hE_ge1
      have h2 : 8 * (C_lip * (1 + (N : ℝ)) ^ d_lip) / ρ ≤ B_prod := by
        have hle1 : 8 * (C_lip * (1 + (N : ℝ)) ^ d_lip) / ρ ≤
            (8 * C_lip * 2 ^ d_lip / ρ) * (N : ℝ) ^ (d_lip + 1) := by
          calc 8 * (C_lip * (1 + (N : ℝ)) ^ d_lip) / ρ
              ≤ 8 * (C_lip * (2 ^ d_lip * (N : ℝ) ^ d_lip)) / ρ := by gcongr
            _ = (8 * C_lip * 2 ^ d_lip / ρ) * (N : ℝ) ^ d_lip := by ring
            _ ≤ (8 * C_lip * 2 ^ d_lip / ρ) * (N : ℝ) ^ (d_lip + 1) := by gcongr
        have hle2 : 8 * C_lip * 2 ^ d_lip / ρ ≤ C_inv_r := by
          dsimp only [C_inv_r]
          linarith only [show 0 ≤ 2 + 48 * (L_V + 1) * C_lip * 2 ^ d_lip by positivity]
        calc 8 * (C_lip * (1 + (N : ℝ)) ^ d_lip) / ρ
            ≤ C_inv_r * (N : ℝ) ^ (d_lip + 1) :=
              hle1.trans (mul_le_mul_of_nonneg_right hle2 (pow_nonneg hNpos.le _))
          _ ≤ B_prod := le_mul_of_one_le_right
              (mul_nonneg (by dsimp only [C_inv_r]; positivity) (pow_nonneg hNpos.le _)) hE_ge1
      have h3 : 4 * (2 * (N : ℝ) + 1) * K_G * (L_V + 1) * (C_lip * (1 + (N : ℝ)) ^ d_lip) ≤
          B_prod := by
        have h2N : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by linarith only [hN1]
        have hC2 : 48 * (L_V + 1) * C_lip * 2 ^ d_lip ≤ C_inv_r := by
          dsimp only [C_inv_r]
          linarith only [show 0 ≤ 2 + 8 * C_lip * 2 ^ d_lip / ρ by positivity]
        calc 4 * (2 * (N : ℝ) + 1) * K_G * (L_V + 1) * (C_lip * (1 + (N : ℝ)) ^ d_lip)
            ≤ 4 * (3 * (N : ℝ)) * (4 * Real.exp ((1 + c₁ / 40) * (N : ℝ) ^ α)) *
                (L_V + 1) * (C_lip * (2 ^ d_lip * (N : ℝ) ^ d_lip)) := by gcongr
          _ = (48 * (L_V + 1) * C_lip * 2 ^ d_lip) * (N : ℝ) ^ (d_lip + 1) *
                Real.exp ((1 + c₁ / 40) * (N : ℝ) ^ α) := by rw [pow_succ']; ring
          _ ≤ B_prod := by dsimp only [B_prod]; gcongr
      rw [one_div_le hr_pos hB_pos, hr_def]
      refine le_min (one_div_le_one_div_of_le two_pos h1) (le_min ?_ ?_)
      · rw [div_le_div_iff₀ hB_pos (by positivity), one_mul]
        exact ((div_le_iff₀ hρ).1 h2).trans_eq (mul_comm _ _)
      · exact one_div_le_one_div_of_le (by positivity) h3
    have hpow_le : (3 : ℝ) ^ b * (2 * (N : ℝ) + 1) * (3 / (2 * r)) ^ b <
        Real.exp ((M_sc : ℝ) ^ σ₂) := by
      have h92 : (3 : ℝ) ^ b * (2 * (N : ℝ) + 1) * (3 / (2 * r)) ^ b =
          ((9 / 2 : ℝ) * (1 / r)) ^ b * (2 * (N : ℝ) + 1) := by
        rw [show (9 / 2 : ℝ) * (1 / r) = 3 * (3 / (2 * r)) by ring, mul_pow]; ring
      have h2N : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by linarith only [hN1]
      have hB_pow : ((9 / 2 : ℝ) * (1 / r)) ^ b * (2 * (N : ℝ) + 1) ≤
          (((9 / 2 : ℝ) * C_inv_r) ^ b * 3 * (N : ℝ) ^ ((b : ℝ) * (d_lip + 1) + 1)) *
            Real.exp ((b : ℝ) * (1 + c₁ / 40) * (N : ℝ) ^ α) := by
        have hmul : (9 / 2 : ℝ) * (1 / r) ≤
            (9 / 2 : ℝ) * C_inv_r * (N : ℝ) ^ (d_lip + 1) *
              Real.exp ((1 + c₁ / 40) * (N : ℝ) ^ α) := by
          calc (9 / 2 : ℝ) * (1 / r)
              ≤ (9 / 2 : ℝ) * (C_inv_r * (N : ℝ) ^ (d_lip + 1) *
                  Real.exp ((1 + c₁ / 40) * (N : ℝ) ^ α)) := by gcongr
            _ = _ := by ring
        have hpow := pow_le_pow_left₀ (by positivity) hmul b
        have hrhs : ((9 / 2 : ℝ) * C_inv_r * (N : ℝ) ^ (d_lip + 1) *
              Real.exp ((1 + c₁ / 40) * (N : ℝ) ^ α)) ^ b =
            ((9 / 2 : ℝ) * C_inv_r) ^ b * (N : ℝ) ^ ((b : ℝ) * (d_lip + 1)) *
              Real.exp ((b : ℝ) * (1 + c₁ / 40) * (N : ℝ) ^ α) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
          congr 1
          · congr 1; rw [mul_comm, ← pow_mul, ← Real.rpow_natCast (N : ℝ)]; push_cast; ring_nf
          · congr 1; ring
        rw [hrhs] at hpow
        have hN_pow_eq : (N : ℝ) ^ ((b : ℝ) * (d_lip + 1)) * (N : ℝ) =
            (N : ℝ) ^ ((b : ℝ) * (d_lip + 1) + 1) := by
          calc (N : ℝ) ^ ((b : ℝ) * (d_lip + 1)) * (N : ℝ)
              = (N : ℝ) ^ ((b : ℝ) * (d_lip + 1)) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ ((b : ℝ) * (d_lip + 1) + 1) := by rw [← Real.rpow_add hNpos]
        calc ((9 / 2 : ℝ) * (1 / r)) ^ b * (2 * (N : ℝ) + 1)
            ≤ (((9 / 2 : ℝ) * C_inv_r) ^ b * (N : ℝ) ^ ((b : ℝ) * (d_lip + 1)) *
                Real.exp ((b : ℝ) * (1 + c₁ / 40) * (N : ℝ) ^ α)) * (3 * (N : ℝ)) := by gcongr
          _ = (((9 / 2 : ℝ) * C_inv_r) ^ b * 3 *
                ((N : ℝ) ^ ((b : ℝ) * (d_lip + 1)) * (N : ℝ))) *
                Real.exp ((b : ℝ) * (1 + c₁ / 40) * (N : ℝ) ^ α) := by ring
          _ = _ := by rw [hN_pow_eq]
      have hexp_lt : (b : ℝ) * (1 + c₁ / 40) * (N : ℝ) ^ α <
          ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ σ₂) * (N : ℝ) ^ (β * σ₂) := by
        have h2s : (0 : ℝ) < (2 : ℝ) ^ σ₂ := by positivity
        have hmul := mul_lt_mul_of_pos_left (hN_rexp N hNrexp') (div_pos one_half_pos h2s)
        have hlhs : ((1 / 2 : ℝ) / (2 : ℝ) ^ σ₂) *
            (2 * (2 : ℝ) ^ σ₂ * (b : ℝ) * (1 + c₁ / 40) * (N : ℝ) ^ α) =
            (b : ℝ) * (1 + c₁ / 40) * (N : ℝ) ^ α := by field_simp [h2s.ne']
        have hrhs : ((1 / 2 : ℝ) / (2 : ℝ) ^ σ₂) * (N : ℝ) ^ (β * σ₂) =
            ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ σ₂) * (N : ℝ) ^ (β * σ₂) := by
          rw [one_div (2 : ℝ), Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]; ring
        linarith only [hmul, hlhs, hrhs]
      have hMsc_rpow : (1 / 2 : ℝ) ^ σ₂ * (N : ℝ) ^ (β * σ₂) ≤ (M_sc : ℝ) ^ σ₂ := by
        rw [Real.rpow_mul hNpos.le,
          ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hMsc_lb hσ₂0.le
      have hmul_lt : (((9 / 2 : ℝ) * C_inv_r) ^ b * 3 * (N : ℝ) ^ ((b : ℝ) * (d_lip + 1) + 1)) *
            Real.exp ((b : ℝ) * (1 + c₁ / 40) * (N : ℝ) ^ α) < Real.exp ((M_sc : ℝ) ^ σ₂) := by
        have hlt1 := mul_lt_mul_of_pos_right (hN_rpoly N hNrpoly')
          (Real.exp_pos ((b : ℝ) * (1 + c₁ / 40) * (N : ℝ) ^ α))
        have hle2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_lt.le)
          (Real.exp_pos ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ σ₂ * (N : ℝ) ^ (β * σ₂))).le
        exact (hlt1.trans_le hle2).trans_le ((Real.exp_add _ _).symm.trans_le
          (Real.exp_le_exp.2 (by linarith only [hMsc_rpow])))
      exact (h92 ▸ hB_pow).trans_lt hmul_lt
    have hlt := mul_lt_mul_of_pos_right hpow_le
      (show 0 < (2 * r / 3) ^ b * Real.exp (-((M_sc : ℝ) ^ σ₂)) by positivity)
    have h1 : (3 / (2 * r)) ^ b * (2 * r / 3) ^ b = 1 := by
      rw [← mul_pow, show (3 / (2 * r)) * (2 * r / 3) = 1 by field_simp [hr_pos.ne'], one_pow]
    have hlhs_eq : (3 : ℝ) ^ b * (2 * (N : ℝ) + 1) * (3 / (2 * r)) ^ b *
        ((2 * r / 3) ^ b * Real.exp (-((M_sc : ℝ) ^ σ₂))) =
        (3 : ℝ) ^ b * (2 * (N : ℝ) + 1) * Real.exp (-((M_sc : ℝ) ^ σ₂)) := by
      calc (3 : ℝ) ^ b * (2 * (N : ℝ) + 1) * (3 / (2 * r)) ^ b *
            ((2 * r / 3) ^ b * Real.exp (-((M_sc : ℝ) ^ σ₂)))
          = (3 : ℝ) ^ b * (2 * (N : ℝ) + 1) * ((3 / (2 * r)) ^ b * (2 * r / 3) ^ b) *
              Real.exp (-((M_sc : ℝ) ^ σ₂)) := by ring
        _ = _ := by rw [h1, mul_one]
    have hrhs_eq : Real.exp ((M_sc : ℝ) ^ σ₂) *
        ((2 * r / 3) ^ b * Real.exp (-((M_sc : ℝ) ^ σ₂))) = (2 * r / 3) ^ b := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith only [hlt, hlhs_eq, hrhs_eq]
  have hvol_tot : (5 / r) ^ b * (200 * (b : ℝ) * r ^ b *
      Real.exp (-((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1)) *
        (((1 / 4 : ℝ) * (N : ℝ) ^ σ₁) / D_cart) ^ ((b : ℝ)⁻¹))) ≤
      Real.exp (-((N : ℝ) ^ σ₂)) := by
    have hcancel : (5 / r) ^ b * (200 * (b : ℝ) * r ^ b *
        Real.exp (-c_cart * (((1 / 4 : ℝ) * (N : ℝ) ^ σ₁) / D_cart) ^ ((b : ℝ)⁻¹))) =
        (200 * (b : ℝ) * (5 : ℝ) ^ b) *
          Real.exp (-c_cart * (((1 / 4 : ℝ) * (N : ℝ) ^ σ₁) / D_cart) ^ ((b : ℝ)⁻¹)) := by
      rw [div_pow]; field_simp [hr_pos.ne']
    rw [show ((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - 1)) = c_cart from rfl, hcancel]
    have harg_ge : (N : ℝ) ^ γ_cart ≤ (((1 / 4 : ℝ) * (N : ℝ) ^ σ₁) / D_cart) ^ ((b : ℝ)⁻¹) := by
      have hcd := (hN_cd N hNcd').le
      rw [Real.rpow_add hNpos] at hcd
      have h4D : 4 * D_cart * (N : ℝ) ^ ((b : ℝ) * γ_cart) ≤ (N : ℝ) ^ σ₁ := by
        calc 4 * D_cart * (N : ℝ) ^ ((b : ℝ) * γ_cart)
            ≤ 4 * (C_D * (N : ℝ) ^ (1 - 3 * δ_sub / 4 + β)) * (N : ℝ) ^ ((b : ℝ) * γ_cart) := by
              gcongr
          _ = 4 * C_D * ((N : ℝ) ^ (1 - 3 * δ_sub / 4 + β) * (N : ℝ) ^ ((b : ℝ) * γ_cart)) := by
              ring
          _ ≤ (N : ℝ) ^ σ₁ := hcd
      have hdiv : (N : ℝ) ^ ((b : ℝ) * γ_cart) ≤ ((1 / 4 : ℝ) * (N : ℝ) ^ σ₁) / D_cart :=
        (le_div_iff₀ hD_pos).2 (by linarith only [h4D])
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hdiv
        (by positivity : 0 ≤ (b : ℝ)⁻¹)
      rwa [← Real.rpow_mul hNpos.le, mul_right_comm, mul_inv_cancel₀ hbpos.ne', one_mul] at hrp
    have hcv := hN_cv N hNcv'; rw [Real.rpow_zero, mul_one] at hcv
    have hvc : (N : ℝ) ^ σ₂ ≤ (c_cart / 2) * (N : ℝ) ^ γ_cart := by
      have hcc_pos : 0 < c_cart := by dsimp only [c_cart]; positivity
      have hmul := mul_le_mul_of_nonneg_left (hN_vc N hNvc').le (div_nonneg hcc_pos.le two_pos.le)
      have hlhs : ((c_cart / 2) * ((2 / c_cart) * (N : ℝ) ^ σ₂)) = (N : ℝ) ^ σ₂ := by
        field_simp [hcc_pos.ne']
      linarith only [hmul, hlhs]
    have hexp_le : Real.exp (-c_cart * (((1 / 4 : ℝ) * (N : ℝ) ^ σ₁) / D_cart) ^ ((b : ℝ)⁻¹)) ≤
        Real.exp (-c_cart * (N : ℝ) ^ γ_cart) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left harg_ge
        (neg_nonpos.2 (by dsimp only [c_cart]; positivity)))
    calc (200 * (b : ℝ) * (5 : ℝ) ^ b) *
          Real.exp (-c_cart * (((1 / 4 : ℝ) * (N : ℝ) ^ σ₁) / D_cart) ^ ((b : ℝ)⁻¹))
        ≤ Real.exp ((c_cart / 2) * (N : ℝ) ^ γ_cart) * Real.exp (-c_cart * (N : ℝ) ^ γ_cart) :=
          mul_le_mul hcv.le hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-(c_cart / 2) * (N : ℝ) ^ γ_cart) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-((N : ℝ) ^ σ₂)) := Real.exp_le_exp.2 (by linarith only [hvc])
  exact ⟨hx0_bd, hvol_tot⟩

end PaperLib.Dynamics

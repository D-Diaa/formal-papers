module

public import PaperLib.Analysis.Spectral.DiscreteSchrodinger.Gordon
public import PaperLib.Dynamics.Ergodic.Repetition.Torus

import PaperLib.Dynamics.Torus.KroneckerApprox
import Mathlib.Topology.TietzeExtension

/-!
# Generic Gordon Potentials and Purely Continuous Spectra from Topological Repetition

This module establishes the Boshernitzan--Damanik (2008) generic Gordon theorems for discrete 1D
Schrödinger operators with dynamically defined potentials on compact metric spaces, together with
spectral applications to minimal isometries, non-resonant torus translations, and two-torus skew
shifts:

1. **Dynamically defined bounded potentials (`PaperLib.Dynamics.dynamicPotential`)**: bundling
   `n ↦ f ((T.toEquiv ^ n) ω)` in `lp (fun _ : ℤ ↦ ℝ) ⊤` for a continuous observable
   `f : C(Ω, ℝ)` on a compact space `Ω` under a homeomorphism `T : Ω ≃ₜ Ω`.
2. **General generic Gordon theorems**:
   - **Boshernitzan--Damanik (2008), Theorem B**
     (`PaperLib.Dynamics.exists_residual_isGordonPotential_of_hasTopologicalRepetition` and filter
     form `PaperLib.Dynamics.eventually_eventually_isGordonPotential_of_hasTopologicalRepetition`):
     if `T : Ω ≃ₜ Ω` on a compact metric space satisfies
     `PaperLib.Dynamics.HasTopologicalRepetition T` (`TRP`), then for a residual set
     `ℱ ∈ residual C(Ω, ℝ)` and every `f ∈ ℱ`, there exists a residual set `Ω_f ∈ residual Ω`
     such that `n ↦ f ((T.toEquiv ^ n) ω)` is a Gordon potential for all `ω ∈ Ω_f`.
   - **Boshernitzan--Damanik (2008), Theorem A**
     (`PaperLib.Dynamics.exists_residual_isGordonPotential_of_mem_dense_orbit` and
     filter form `PaperLib.Dynamics.eventually_eventually_isGordonPotential_of_mem_dense_orbit`):
     the same conclusion whenever some `α ∈ pointwiseRepetitionSet T` has a dense forward orbit.
   - Immediate purely continuous spectrum corollaries for both `JacobiOperator.discreteSchrodinger`
     and `PaperLib.JacobiOperator.discreteSchrodingerPMap`, plus Baire non-vacuity
     (`PaperLib.Dynamics.exists_isGordonPotential_of_hasTopologicalRepetition`).
3. **Applications**:
   - Minimal isometries on compact metric spaces
     (`PaperLib.Dynamics.exists_residual_isPurelyContinuousSpectrum_of_isMinimal_of_isometry`).
   - Non-resonant torus translations on `UnitAddTorus (Fin d)`
     (`PaperLib.Dynamics.exists_residual_isPurelyContinuousSpectrum_unitAddTorus_add`).
   - Two-torus skew shifts `PaperLib.Dynamics.torusTwoSkewShift α` whenever
     `¬ TauCeti.BadlyApproximable α`
     (`PaperLib.Dynamics.exists_residual_isPurelyContinuousSpectrum_torusTwoSkewShift`).
4. **Concrete positive and sharpness witnesses**: `√2` circle translation, `liouvilleNumber 2`
   two-torus skew shift, rational `1 / 2` two-torus skew shift, and a sharpness counterexample on
   `unitInterval` showing that failure of `TRP` for the squaring homeomorphism prevents generic
   Gordon potentials.

## Main definitions

- `PaperLib.Dynamics.dynamicPotential`, `PaperLib.Dynamics.unitIntervalSquaringHomeomorph`.

## Main results

- `PaperLib.Dynamics.dynamicPotential_def`, `PaperLib.Dynamics.dynamicPotential_apply`,
  `PaperLib.Dynamics.norm_dynamicPotential_le`.
- `PaperLib.Dynamics.exists_residual_isGordonPotential_of_hasTopologicalRepetition`,
  `PaperLib.Dynamics.eventually_eventually_isGordonPotential_of_hasTopologicalRepetition`,
  `PaperLib.Dynamics.discreteSchrodingerPMap_isPurelyContinuousSpectrum_of_hasTopologicalRepetition`
  and
  `PaperLib.Dynamics.discreteSchrodinger_isPurelyContinuousSpectrum_of_hasTopologicalRepetition`,
  `PaperLib.Dynamics.exists_isGordonPotential_of_hasTopologicalRepetition`.
- `PaperLib.Dynamics.exists_residual_isGordonPotential_of_mem_dense_orbit`,
  `PaperLib.Dynamics.eventually_eventually_isGordonPotential_of_mem_dense_orbit`,
  `PaperLib.Dynamics.discreteSchrodingerPMap_isPurelyContinuousSpectrum_of_mem_dense_orbit`,
  `PaperLib.Dynamics.discreteSchrodinger_isPurelyContinuousSpectrum_of_mem_dense_orbit`.
- `PaperLib.Dynamics.exists_residual_isGordonPotential_of_isMinimal_of_isometry`,
  `PaperLib.Dynamics.exists_residual_isPurelyContinuousSpectrum_of_isMinimal_of_isometry`,
  `PaperLib.Dynamics.discreteSchrodingerPMap_isPurelyContinuous_of_isMinimal_of_isometry`.
- `PaperLib.Dynamics.exists_residual_isGordonPotential_unitAddTorus_add`,
  `PaperLib.Dynamics.exists_residual_isPurelyContinuousSpectrum_unitAddTorus_add`,
  `PaperLib.Dynamics.discreteSchrodingerPMap_isPurelyContinuous_unitAddTorus_add`.
- `PaperLib.Dynamics.exists_residual_isGordonPotential_torusTwoSkewShift`,
  `PaperLib.Dynamics.exists_residual_isPurelyContinuousSpectrum_torusTwoSkewShift`,
  `PaperLib.Dynamics.discreteSchrodingerPMap_isPurelyContinuous_torusTwoSkewShift`.
- `PaperLib.Dynamics.exists_residual_isPurelyContinuousSpectrum_sqrt_two_fin_one`,
  `PaperLib.Dynamics.exists_isPurelyContinuousSpectrum_sqrt_two_fin_one`,
  `PaperLib.Dynamics.exists_residual_isPurelyContinuousSpectrum_torusTwoSkewShift_liouville`,
  `PaperLib.Dynamics.exists_isPurelyContinuousSpectrum_torusTwoSkewShift_liouville`,
  `PaperLib.Dynamics.exists_residual_isPurelyContinuousSpectrum_torusTwoSkewShift_half`,
  `PaperLib.Dynamics.not_exists_residual_isGordonPotential_sq_unitInterval`.

## References

- Michael D. Boshernitzan and David Damanik, *Generic Continuous Spectrum for Ergodic Schrödinger
  Operators*, Comm. Math. Phys. (2008), DOI `10.1007/s00220-008-0537-y`.
- David Damanik and Jake Fillman, *One-Dimensional Ergodic Schrödinger Operators*, Graduate Studies
  in Mathematics **221**, Amer. Math. Soc., Providence, RI (2022), ISBN `978-1-4704-6540-7`,
  DOI `10.1090/gsm/221`.
-/

public section

noncomputable section

namespace PaperLib.Dynamics

open Filter Function Set TopologicalSpace
open scoped BoundedContinuousFunction Topology

/-! ### 1. Dynamically Defined Bounded Potentials -/

section DynamicPotential

/-- The dynamically defined bounded real potential `n ↦ f ((T.toEquiv ^ n) ω)` in
`lp (fun _ : ℤ ↦ ℝ) ⊤` associated with a continuous observable `f : C(Ω, ℝ)` on a compact space
`Ω`, a homeomorphism `T : Ω ≃ₜ Ω`, and a base point `ω : Ω`. -/
@[expose]
def dynamicPotential {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (T : Ω ≃ₜ Ω) (f : C(Ω, ℝ)) (ω : Ω) : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨fun n : ℤ ↦ f ((T.toEquiv ^ n) ω), memℓp_infty ⟨‖f‖, by
    rintro _ ⟨n, rfl⟩
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm ((T.toEquiv ^ n) ω)⟩⟩

/-- Definitional unfolding of `PaperLib.Dynamics.dynamicPotential`. -/
theorem dynamicPotential_def {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (T : Ω ≃ₜ Ω) (f : C(Ω, ℝ)) (ω : Ω) :
    (dynamicPotential T f ω : ℤ → ℝ) = fun n : ℤ ↦ f ((T.toEquiv ^ n) ω) :=
  rfl

/-- Coordinate evaluation of `PaperLib.Dynamics.dynamicPotential`. -/
@[simp, grind =]
theorem dynamicPotential_apply {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (T : Ω ≃ₜ Ω) (f : C(Ω, ℝ)) (ω : Ω) (n : ℤ) :
    dynamicPotential T f ω n = f ((T.toEquiv ^ n) ω) :=
  rfl

/-- The `ℓ^∞` norm of `PaperLib.Dynamics.dynamicPotential T f ω` is bounded by `‖f‖`. -/
theorem norm_dynamicPotential_le {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (T : Ω ≃ₜ Ω) (f : C(Ω, ℝ)) (ω : Ω) :
    ‖dynamicPotential T f ω‖ ≤ ‖f‖ :=
  lp.norm_le_of_forall_le (norm_nonneg f) fun n ↦ by
    simpa only [dynamicPotential_apply, Real.norm_eq_abs] using
      f.norm_coe_le_norm ((T.toEquiv ^ n) ω)

end DynamicPotential

/-! ### 2. General Generic Gordon Theorems (Boshernitzan--Damanik 2008, Theorems B and A) -/

section GenericGordon

private lemma continuous_homeomorph_zpow {Ω : Type*} [TopologicalSpace Ω]
    (T : Ω ≃ₜ Ω) (n : ℤ) : Continuous (fun ω : Ω ↦ (T.toEquiv ^ n) ω) := by
  induction n using Int.induction_on with
  | zero => simp only [zpow_zero, Equiv.Perm.coe_one, id_eq]; exact continuous_id
  | succ k ih =>
    have hfun : (fun ω : Ω ↦ (T.toEquiv ^ ((k : ℤ) + 1)) ω) =
        fun ω ↦ T ((T.toEquiv ^ (k : ℤ)) ω) := by
      ext ω; rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; rfl
    rw [hfun]; exact T.continuous.comp ih
  | pred k ih =>
    have hfun : (fun ω : Ω ↦ (T.toEquiv ^ (-(k : ℤ) - 1)) ω) =
        fun ω ↦ T.symm ((T.toEquiv ^ (-(k : ℤ))) ω) := by
      ext ω; rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; rfl
    rw [hfun]; exact T.symm.continuous.comp ih

private lemma continuous_eval_compact {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (x : Ω) : Continuous (fun f : C(Ω, ℝ) ↦ f x) :=
  Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ hgf ↦
    (ContinuousMap.dist_apply_le_dist x).trans_lt hgf⟩

private lemma equiv_perm_zpow_apply_eq_self {Ω : Type*} (e : Equiv.Perm Ω) {α : Ω}
    (h : e α = α) (k : ℤ) : (e ^ k) α = α := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, h]
  | pred m ih =>
    have hsymm : (e⁻¹) α = α := by
      calc (e⁻¹) α = (e⁻¹) (e α) := by rw [h]
        _ = α := e.symm_apply_apply α
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih, hsymm]

private lemma iterate_injective_of_not_isPeriodicPt {Ω : Type*} {T : Ω → Ω}
    (hT : Function.Injective T) {α : Ω} (hper : ∀ p : ℕ, 0 < p → T^[p] α ≠ α) :
    Function.Injective (fun n : ℕ ↦ T^[n] α) := by
  intro a b hab
  rcases le_total a b with hle | hle
  · by_contra hne
    have hlt : a < b := lt_of_le_of_ne hle hne
    have heq : T^[a] α = T^[a] (T^[b - a] α) := by
      simpa only [← iterate_add_apply, Nat.add_sub_cancel' hlt.le] using hab
    exact hper (b - a) (Nat.sub_pos_of_lt hlt) ((hT.iterate a heq).symm)
  · by_contra hne
    have hlt : b < a := lt_of_le_of_ne hle (Ne.symm hne)
    have heq : T^[b] α = T^[b] (T^[a - b] α) := by
      simpa only [← iterate_add_apply, Nat.add_sub_cancel' hlt.le] using hab.symm
    exact hper (a - b) (Nat.sub_pos_of_lt hlt) ((hT.iterate b heq).symm)

private def approxPeriodicSet {Ω : Type*} [TopologicalSpace Ω]
    (T : Ω ≃ₜ Ω) (m : ℕ) (U : Set Ω) : Set C(Ω, ℝ) :=
  {f : C(Ω, ℝ) | ∃ ω ∈ U, ∃ q ≥ m + 1,
    ∀ n ∈ Finset.Icc (-(2 * (q : ℤ))) (2 * (q : ℤ)),
      |f ((T.toEquiv ^ (n % (q : ℤ))) ω) - f ((T.toEquiv ^ n) ω)| <
        ((m + 1 : ℕ) : ℝ) ^ (-(q : ℤ))}

private lemma isOpen_approxPeriodicSet {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    (T : Ω ≃ₜ Ω) (m : ℕ) (U : Set Ω) : IsOpen (approxPeriodicSet T m U) := by
  have hEq : approxPeriodicSet T m U =
      ⋃ ω ∈ U, ⋃ q ≥ m + 1, ⋂ n ∈ Finset.Icc (-(2 * (q : ℤ))) (2 * (q : ℤ)),
        {f : C(Ω, ℝ) | |f ((T.toEquiv ^ (n % (q : ℤ))) ω) - f ((T.toEquiv ^ n) ω)| <
          ((m + 1 : ℕ) : ℝ) ^ (-(q : ℤ))} := by
    ext f; simp [approxPeriodicSet]
  rw [hEq]
  refine isOpen_biUnion fun ω _ ↦ isOpen_iUnion fun q ↦ isOpen_iUnion fun _ ↦
    isOpen_biInter_finset fun n _ ↦ ?_
  exact isOpen_lt ((continuous_eval_compact _).sub (continuous_eval_compact _)).abs
    continuous_const

private lemma dense_approxPeriodicSet_periodic_case {Ω : Type*} [MetricSpace Ω]
    (T : Ω ≃ₜ Ω) (m : ℕ) {U : Set Ω} {α : Ω} (hαU : α ∈ U)
    {p : ℕ} (hp_pos : 0 < p) (hp_eq : T^[p] α = α) (h : C(Ω, ℝ)) :
    h ∈ approxPeriodicSet T m U := by
  let q : ℕ := (m + 1) * p
  have hq_ge : m + 1 ≤ q := Nat.le_mul_of_pos_right (m + 1) hp_pos
  have hcoe : (T.toEquiv : Ω → Ω) = T := rfl
  have hper_p : (T.toEquiv ^ (p : ℤ)) α = α := by
    rw [zpow_natCast, Equiv.Perm.coe_pow, hcoe, hp_eq]
  have hper_q : (T.toEquiv ^ (q : ℤ)) α = α := by
    rw [show (q : ℤ) = (p : ℤ) * ((m + 1 : ℕ) : ℤ) by
      rw [show q = (m + 1) * p from rfl, Nat.cast_mul, mul_comm], zpow_mul]
    exact equiv_perm_zpow_apply_eq_self _ hper_p ((m + 1 : ℕ) : ℤ)
  refine ⟨α, hαU, q, hq_ge, fun n _ ↦ ?_⟩
  have hstep : (T.toEquiv ^ n) α = (T.toEquiv ^ (n % (q : ℤ))) α := by
    conv_lhs => rw [← Int.emod_add_mul_ediv n (q : ℤ)]
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_mul,
      equiv_perm_zpow_apply_eq_self _ hper_q (n / (q : ℤ))]
  rw [hstep, sub_self, abs_zero]
  positivity

private lemma dist_iterate_mod_lt {Ω : Type*} [MetricSpace Ω] (T : Ω → Ω) (α : Ω)
    {k q s : ℕ} (_hk : 1 ≤ k) (hq_pos : 0 < q) (hs : s ≤ 4 * q)
    (hq : ∀ j ≤ 4 * q, dist (T^[j] α) (T^[j + q] α) < (k : ℝ)⁻¹) :
    dist (T^[s % q] α) (T^[s] α) < 4 * (k : ℝ)⁻¹ := by
  let l : ℕ := s / q
  have hl_le : l ≤ 4 := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self s q).trans hs) hq_pos
  rcases Nat.eq_zero_or_pos l with hl0 | hl_pos
  · have hs_lt : s < q := by
      by_contra hge
      have h1 : 1 ≤ l := Nat.div_pos (not_lt.mp hge) hq_pos
      omega
    rw [Nat.mod_eq_of_lt hs_lt, dist_self]
    positivity
  · have hs_eq : s = s % q + l * q := by
      dsimp [l]; rw [add_comm, mul_comm]; exact (Nat.div_add_mod s q).symm
    have hpoly : dist (T^[s % q] α) (T^[s] α) ≤
        ∑ i ∈ Finset.range l, dist (T^[s % q + i * q] α) (T^[s % q + (i + 1) * q] α) := by
      nth_rw 2 [hs_eq]
      simpa only [zero_mul, add_zero] using
        dist_le_range_sum_dist (fun i : ℕ ↦ T^[s % q + i * q] α) l
    have hlt_sum :
        (∑ i ∈ Finset.range l, dist (T^[s % q + i * q] α) (T^[s % q + (i + 1) * q] α)) <
          ∑ _i ∈ Finset.range l, (k : ℝ)⁻¹ := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hl_pos.ne') fun i hi ↦ ?_
      have hil : i < l := Finset.mem_range.mp hi
      have hle_j : s % q + i * q ≤ 4 * q := by
        have hstep : (i + 1) * q ≤ l * q := Nat.mul_le_mul_right q hil
        have h1 : s % q + i * q + q = s % q + (i + 1) * q := by ring
        omega
      simpa only [Nat.add_mul, one_mul, Nat.add_assoc] using hq (s % q + i * q) hle_j
    have hsum_le : (∑ _i ∈ Finset.range l, (k : ℝ)⁻¹) ≤ 4 * (k : ℝ)⁻¹ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl_le) (by positivity)
    exact (hpoly.trans_lt hlt_sum).trans_le hsum_le

private lemma dense_approxPeriodicSet_nonperiodic_case {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    (T : Ω ≃ₜ Ω) (m : ℕ) {U : Set Ω} (hUo : IsOpen U) {α : Ω} (hαU : α ∈ U)
    (hα_prp : α ∈ pointwiseRepetitionSet T) (hnonper : ∀ p : ℕ, 0 < p → T^[p] α ≠ α)
    (h : C(Ω, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ approxPeriodicSet T m U, dist g h < ε := by
  classical
  obtain ⟨δU, hδU, hballU⟩ := Metric.isOpen_iff.mp hUo α hαU
  obtain ⟨δh, hδh, hunif⟩ := h.uniform_continuity (ε / 2) (half_pos hε)
  let δ : ℝ := min δU δh
  have hδ : 0 < δ := lt_min hδU hδh
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (div_pos hδ (by norm_num : (0 : ℝ) < 5))
  let k₁ : ℕ := k₀ + 1
  have hk₁_pos : 0 < k₁ := Nat.succ_pos k₀
  obtain ⟨qSeq, hq_bound, hq_tend⟩ :=
    exists_seq_tendsto_atTop_of_mem_pointwiseRepetitionSet_of_not_isPeriodicPt hα_prp hnonper
      (by decide : 0 < 4)
  obtain ⟨k, hk_ge, hq_ge⟩ :=
    ((eventually_ge_atTop k₁).and (hq_tend.eventually_ge_atTop (m + 1))).exists
  have hk1 : 1 ≤ k := le_trans hk₁_pos hk_ge
  let q : ℕ := qSeq k
  obtain ⟨hq_pos, hq_dist⟩ := hq_bound k hk1
  change m + 1 ≤ q at hq_ge
  have hk_inv : 5 * (k : ℝ)⁻¹ < δ := by
    have hk_le : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hinv_le : (k : ℝ)⁻¹ ≤ (k₁ : ℝ)⁻¹ :=
      (inv_le_inv₀ (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr hk₁_pos)).mpr hk_le
    rw [one_div] at hk₀
    have hk₀' : (k₁ : ℝ)⁻¹ < δ / 5 := by dsimp [k₁]; push_cast; exact hk₀
    linarith
  let ω : Ω := T^[2 * q] α
  have hωU : ω ∈ U := by
    apply hballU
    rw [Metric.mem_ball, dist_comm]
    have h0q : dist (T^[0] α) (T^[q] α) < (k : ℝ)⁻¹ := by
      simpa only [zero_add] using hq_dist 0 (Nat.zero_le _)
    have hqq : dist (T^[q] α) (T^[2 * q] α) < (k : ℝ)⁻¹ := by
      simpa only [two_mul] using hq_dist q (by omega)
    have htri : dist α (T^[2 * q] α) ≤
        dist (T^[0] α) (T^[q] α) + dist (T^[q] α) (T^[2 * q] α) := dist_triangle _ _ _
    exact (show dist α ω < δ by linarith).trans_le (min_le_left _ _)
  let Sfin : Finset Ω := (Finset.range (4 * q + 1)).image (fun s : ℕ ↦ T^[s] α)
  let S : Set Ω := (Sfin : Set Ω)
  have hinj : Function.Injective (fun s : ℕ ↦ T^[s] α) :=
    iterate_injective_of_not_isPeriodicPt T.injective hnonper
  have hmemS : ∀ s ≤ 4 * q, T^[s] α ∈ S := fun s hs ↦
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (Nat.lt_succ_of_le hs), rfl⟩)
  have hidx_spec : ∀ x : S, ∃ s ≤ 4 * q, T^[s] α = x.1 := fun x ↦ by
    obtain ⟨s, hs_range, hs_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp x.2)
    exact ⟨s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_range), hs_eq⟩
  let idx : S → ℕ := fun x ↦ Classical.choose (hidx_spec x)
  have hidx_eq : ∀ s ≤ 4 * q, (hx : T^[s] α ∈ S) → idx ⟨T^[s] α, hx⟩ = s := fun s _ hx ↦
    hinj (Classical.choose_spec (hidx_spec ⟨T^[s] α, hx⟩)).2
  let η₀Fun : S → ℝ := fun x ↦ h (T^[idx x % q] α) - h x.1
  have hη₀_bound : ∀ x : S, |η₀Fun x| < ε / 2 := fun x ↦ by
    have hspec := Classical.choose_spec (hidx_spec x)
    have hdist_pt : dist (T^[idx x % q] α) (T^[idx x] α) < δh := by
      have h4 := dist_iterate_mod_lt T α hk1 hq_pos hspec.1 hq_dist
      have h1k : 0 < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hk1)
      exact h4.trans ((by linarith : 4 * (k : ℝ)⁻¹ < δ).trans_le (min_le_right _ _))
    have hdiff_h := hunif hdist_pt
    rw [Real.dist_eq, hspec.2] at hdiff_h
    exact hdiff_h
  have hη₀_cont : Continuous η₀Fun := by
    have : Finite S := Sfin.finite_toSet; exact continuous_of_discreteTopology
  let η₀ : S →ᵇ ℝ :=
    { toFun := η₀Fun
      continuous_toFun := hη₀_cont
      map_bounded' := ⟨ε, fun x y ↦ by
        rw [Real.dist_eq]
        calc |η₀Fun x - η₀Fun y| ≤ |η₀Fun x| + |η₀Fun y| := abs_sub _ _
          _ ≤ ε / 2 + ε / 2 := add_le_add (hη₀_bound x).le (hη₀_bound y).le
          _ = ε := add_halves ε⟩ }
  have hη₀_norm : ‖η₀‖ ≤ ε / 2 :=
    (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x ↦ (hη₀_bound x).le
  obtain ⟨η, hη_norm, hη_ext⟩ :=
    BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed η₀ Sfin.finite_toSet.isClosed
  let g : C(Ω, ℝ) := h + η.toContinuousMap
  have hg_dist : dist g h < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, BoundedContinuousFunction.norm_toContinuousMap_eq,
      hη_norm]
    exact hη₀_norm.trans_lt (half_lt_self hε)
  have hg_val : ∀ s ≤ 4 * q, g (T^[s] α) = h (T^[s % q] α) := fun s hs ↦ by
    have hmem := hmemS s hs
    have hext := congrArg (fun φ : S →ᵇ ℝ ↦ φ ⟨T^[s] α, hmem⟩) hη_ext
    change η (T^[s] α) = η₀Fun ⟨T^[s] α, hmem⟩ at hext
    rw [ContinuousMap.add_apply, BoundedContinuousFunction.coe_toContinuousMap, hext]
    dsimp [η₀Fun]; rw [hidx_eq s hs hmem]; ring
  refine ⟨g, ⟨ω, hωU, q, hq_ge, fun n hn ↦ ?_⟩, hg_dist⟩
  rw [Finset.mem_Icc] at hn
  have hω_zpow : ω = (T.toEquiv ^ (2 * (q : ℤ))) α := by
    dsimp [ω]; rw [show (2 * (q : ℤ)) = ((2 * q : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rfl
  let s₁ : ℕ := (2 * (q : ℤ) + n).toNat
  have hs₁_cast : (s₁ : ℤ) = 2 * (q : ℤ) + n := Int.toNat_of_nonneg (by omega)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq_pos
  have hmod_nonneg : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hqZ_pos.ne'
  have hmod_lt : n % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos n hqZ_pos
  let s₂ : ℕ := 2 * q + (n % (q : ℤ)).toNat
  have hs₂_cast : (s₂ : ℤ) = 2 * (q : ℤ) + n % (q : ℤ) := by
    dsimp [s₂]; rw [Int.toNat_of_nonneg hmod_nonneg]
  have hpow₁ : (T.toEquiv ^ n) ω = T^[s₁] α := by
    rw [hω_zpow, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm n, ← hs₁_cast, zpow_natCast]; rfl
  have hpow₂ : (T.toEquiv ^ (n % (q : ℤ))) ω = T^[s₂] α := by
    rw [hω_zpow, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm (n % (q : ℤ)), ← hs₂_cast,
      zpow_natCast]; rfl
  have hmod_eq : s₁ % q = s₂ % q := by
    apply Int.natCast_inj.mp
    rw [Int.natCast_emod, Int.natCast_emod, hs₁_cast, hs₂_cast, add_comm (2 * (q : ℤ)),
      add_comm (2 * (q : ℤ)), Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
      Int.emod_emod]
  rw [hpow₁, hpow₂, hg_val s₁ (by omega), hg_val s₂ (by omega), hmod_eq, sub_self, abs_zero]
  positivity

private lemma dense_approxPeriodicSet {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    (T : Ω ≃ₜ Ω) (hT : HasTopologicalRepetition T) (m : ℕ) {U : Set Ω}
    (hUo : IsOpen U) (hUne : U.Nonempty) :
    Dense (approxPeriodicSet T m U) := by
  rw [Metric.dense_iff]
  intro h ε hε
  rw [hasTopologicalRepetition_iff] at hT
  obtain ⟨α, hαU, hα_prp⟩ := hT.inter_open_nonempty U hUo hUne
  by_cases hper : ∃ p : ℕ, 0 < p ∧ T^[p] α = α
  · obtain ⟨p, hp_pos, hp_eq⟩ := hper
    exact ⟨h, Metric.mem_ball_self hε,
      dense_approxPeriodicSet_periodic_case T m hαU hp_pos hp_eq h⟩
  · push Not at hper
    obtain ⟨g, hg_mem, hg_dist⟩ :=
      dense_approxPeriodicSet_nonperiodic_case T m hUo hαU hα_prp hper h hε
    exact ⟨g, Metric.mem_ball.mpr hg_dist, hg_mem⟩

private lemma isGordonPotential_of_forall_approx {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    (T : Ω ≃ₜ Ω) {f : C(Ω, ℝ)} {ω : Ω}
    (hω : ∀ m : ℕ, ∃ q ≥ m + 1,
      ∀ n ∈ Finset.Icc (-(2 * (q : ℤ))) (2 * (q : ℤ)),
        |f ((T.toEquiv ^ (n % (q : ℤ))) ω) - f ((T.toEquiv ^ n) ω)| <
          ((m + 1 : ℕ) : ℝ) ^ (-(q : ℤ))) :
    PaperLib.JacobiOperator.IsGordonPotential (fun n : ℤ ↦ f ((T.toEquiv ^ n) ω)) := by
  have hex : ∀ m : ℕ, ∃ q : ℕ, 1 ≤ m → m ≤ q ∧
      ∀ n : ℤ, |n| ≤ 2 * (q : ℤ) →
        |f ((T.toEquiv ^ (n % (q : ℤ))) ω) - f ((T.toEquiv ^ n) ω)| < (m : ℝ) ^ (-(q : ℤ)) := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨q, hq_ge, hq_bound⟩ := hω (m - 1)
      have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
      rw [hm1] at hq_ge hq_bound
      exact ⟨q, fun _ ↦ ⟨hq_ge, fun n hn ↦ hq_bound n (Finset.mem_Icc.mpr (abs_le.mp hn))⟩⟩
    · exact ⟨1, fun hm1 ↦ absurd hm1 hm⟩
  choose q hq using hex
  let V_approx : ℕ → ℤ → ℝ := fun m n ↦ if m = 0 then 0 else f ((T.toEquiv ^ (n % (q m : ℤ))) ω)
  rw [PaperLib.JacobiOperator.isGordonPotential_iff]
  refine ⟨⟨‖f‖, fun n ↦ f.norm_coe_le_norm _⟩, V_approx, q, ?_, ?_, ?_, 1, one_pos, ?_⟩
  · intro m hm
    refine ⟨lt_of_lt_of_le hm (hq m hm).1, fun n ↦ ?_⟩
    simp only [V_approx, show m ≠ 0 by omega, ↓reduceIte, Int.add_emod_right]
  · rw [tendsto_atTop_atTop]
    exact fun b ↦ ⟨max b 1, fun m hm ↦ le_trans (le_max_left b 1)
      (le_trans hm (hq m (le_trans (le_max_right b 1) hm)).1)⟩
  · refine ⟨‖f‖, fun m hm n ↦ ?_⟩
    simp only [V_approx, show m ≠ 0 by omega, ↓reduceIte]
    exact f.norm_coe_le_norm _
  · intro m hm n hn
    simp only [V_approx, show m ≠ 0 by omega, ↓reduceIte, one_mul]
    exact ((hq m hm).2 n hn).le

/-- **Generic Gordon Theorem (Boshernitzan--Damanik 2008, Theorem B)**:
if `T : Ω ≃ₜ Ω` is a homeomorphism of a compact metric space `Ω` satisfying
`PaperLib.Dynamics.HasTopologicalRepetition T` (`TRP`), then there exists a residual subset
`ℱ ∈ residual C(Ω, ℝ)` such that for every `f ∈ ℱ`, there exists a residual subset
`Ω_f ∈ residual Ω` for which `n ↦ f ((T.toEquiv ^ n) ω)` is a Gordon potential for every
`ω ∈ Ω_f`. -/
theorem exists_residual_isGordonPotential_of_hasTopologicalRepetition
    {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] (T : Ω ≃ₜ Ω)
    (hT : HasTopologicalRepetition T) :
    ∃ ℱ : Set C(Ω, ℝ), ℱ ∈ residual C(Ω, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set Ω, Ω_f ∈ residual Ω ∧
        ∀ ω ∈ Ω_f,
          PaperLib.JacobiOperator.IsGordonPotential (fun n : ℤ ↦ f ((T.toEquiv ^ n) ω)) := by
  rcases isEmpty_or_nonempty Ω with h_empty | _
  · refine ⟨Set.univ, Filter.univ_mem, fun f _ ↦ ⟨Set.univ, Filter.univ_mem, fun ω _ ↦ ?_⟩⟩
    exact isEmptyElim ω
  let B : Set (Set Ω) := countableBasis Ω
  have hB_ct : Countable B := (countable_countableBasis Ω).to_subtype
  let ℱ : Set C(Ω, ℝ) := ⋂ m : ℕ, ⋂ U : B, approxPeriodicSet T m U.1
  have hℱ_res : ℱ ∈ residual C(Ω, ℝ) := by
    refine countable_iInter_mem.mpr fun m ↦ countable_iInter_mem.mpr fun U ↦ ?_
    exact residual_of_dense_open (isOpen_approxPeriodicSet T m U.1)
      (dense_approxPeriodicSet T hT m (isOpen_of_mem_countableBasis U.2)
        (nonempty_of_mem_countableBasis U.2))
  refine ⟨ℱ, hℱ_res, fun f hf ↦ ?_⟩
  let W : ℕ → Set Ω := fun m ↦
    ⋃ q ≥ m + 1, ⋂ n ∈ Finset.Icc (-(2 * (q : ℤ))) (2 * (q : ℤ)),
      {ω : Ω | |f ((T.toEquiv ^ (n % (q : ℤ))) ω) - f ((T.toEquiv ^ n) ω)| <
        ((m + 1 : ℕ) : ℝ) ^ (-(q : ℤ))}
  have hW_open : ∀ m : ℕ, IsOpen (W m) := fun m ↦
    isOpen_iUnion fun q ↦ isOpen_iUnion fun _ ↦ isOpen_biInter_finset fun n _ ↦
      isOpen_lt
        ((f.continuous.comp (continuous_homeomorph_zpow T _)).sub
          (f.continuous.comp (continuous_homeomorph_zpow T _))).abs
        continuous_const
  have hW_dense : ∀ m : ℕ, Dense (W m) := fun m ↦ by
    rw [(isBasis_countableBasis Ω).dense_iff]
    intro U hU _
    have hfU : f ∈ approxPeriodicSet T m U := by
      have hf_m := (mem_iInter.mp hf) m
      exact (mem_iInter.mp hf_m) ⟨U, hU⟩
    obtain ⟨ω, hωU, q, hq_ge, hq_bound⟩ := hfU
    refine ⟨ω, hωU, ?_⟩
    simp only [W, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
    exact ⟨q, hq_ge, hq_bound⟩
  let Ω_f : Set Ω := ⋂ m : ℕ, W m
  have hΩ_res : Ω_f ∈ residual Ω :=
    countable_iInter_mem.mpr fun m ↦ residual_of_dense_open (hW_open m) (hW_dense m)
  refine ⟨Ω_f, hΩ_res, fun ω hω ↦ isGordonPotential_of_forall_approx T fun m ↦ ?_⟩
  have hωm := (mem_iInter.mp hω) m
  simpa only [W, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop] using hωm

/-- Filter-`Eventually` formulation of
`PaperLib.Dynamics.exists_residual_isGordonPotential_of_hasTopologicalRepetition`. -/
theorem eventually_eventually_isGordonPotential_of_hasTopologicalRepetition
    {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] (T : Ω ≃ₜ Ω)
    (hT : HasTopologicalRepetition T) :
    ∀ᶠ f : C(Ω, ℝ) in residual C(Ω, ℝ),
      ∀ᶠ ω : Ω in residual Ω,
        PaperLib.JacobiOperator.IsGordonPotential (fun n : ℤ ↦ f ((T.toEquiv ^ n) ω)) := by
  obtain ⟨ℱ, hℱ, hprop⟩ := exists_residual_isGordonPotential_of_hasTopologicalRepetition T hT
  refine Filter.mem_of_superset hℱ fun f hf ↦ ?_
  obtain ⟨Ω_f, hΩ_f, hG⟩ := hprop f hf
  exact Filter.mem_of_superset hΩ_f hG

/-- Spectral corollary of Boshernitzan--Damanik (2008), Theorem B for the unbounded discrete
Schrödinger operator `PaperLib.JacobiOperator.discreteSchrodingerPMap`. -/
theorem discreteSchrodingerPMap_isPurelyContinuousSpectrum_of_hasTopologicalRepetition
    {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] (T : Ω ≃ₜ Ω)
    (hT : HasTopologicalRepetition T) :
    ∃ ℱ : Set C(Ω, ℝ), ℱ ∈ residual C(Ω, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set Ω, Ω_f ∈ residual Ω ∧
        ∀ ω ∈ Ω_f,
          PaperLib.LinearPMap.IsPurelyContinuousSpectrum
            (PaperLib.JacobiOperator.discreteSchrodingerPMap
              (fun n : ℤ ↦ f ((T.toEquiv ^ n) ω))) := by
  obtain ⟨ℱ, hℱ, hprop⟩ := exists_residual_isGordonPotential_of_hasTopologicalRepetition T hT
  exact ⟨ℱ, hℱ, fun f hf ↦ let ⟨Ω_f, hΩ, hG⟩ := hprop f hf; ⟨Ω_f, hΩ, fun ω hω ↦
    PaperLib.JacobiOperator.isPurelyContinuousSpectrum_discreteSchrodingerPMap_of_isGordonPotential
      (hG ω hω)⟩⟩

/-- Spectral corollary of Boshernitzan--Damanik (2008), Theorem B for the bounded discrete
Schrödinger operator `JacobiOperator.discreteSchrodinger`. -/
theorem discreteSchrodinger_isPurelyContinuousSpectrum_of_hasTopologicalRepetition
    {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] (T : Ω ≃ₜ Ω)
    (hT : HasTopologicalRepetition T) :
    ∃ ℱ : Set C(Ω, ℝ), ℱ ∈ residual C(Ω, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set Ω, Ω_f ∈ residual Ω ∧
        ∀ ω ∈ Ω_f,
          PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum
            (_root_.JacobiOperator.discreteSchrodinger
              (dynamicPotential T f ω)) := by
  obtain ⟨ℱ, hℱ, hprop⟩ := exists_residual_isGordonPotential_of_hasTopologicalRepetition T hT
  exact ⟨ℱ, hℱ, fun f hf ↦ let ⟨Ω_f, hΩ, hG⟩ := hprop f hf; ⟨Ω_f, hΩ, fun ω hω ↦
    PaperLib.JacobiOperator.isPurelyContinuousSpectrum_discreteSchrodinger_of_isGordonPotential
      (hG ω hω)⟩⟩

/-- Baire-category non-vacuity witness for Boshernitzan--Damanik (2008), Theorem B: on any
nonempty compact metric space `Ω`, `TRP` yields at least one pair `(f, ω)` whose dynamically defined
potential is Gordon. -/
theorem exists_isGordonPotential_of_hasTopologicalRepetition
    {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [Nonempty Ω] (T : Ω ≃ₜ Ω)
    (hT : HasTopologicalRepetition T) :
    ∃ (f : C(Ω, ℝ)) (ω : Ω),
      PaperLib.JacobiOperator.IsGordonPotential (fun n : ℤ ↦ f ((T.toEquiv ^ n) ω)) := by
  obtain ⟨ℱ, hℱ, hprop⟩ := exists_residual_isGordonPotential_of_hasTopologicalRepetition T hT
  obtain ⟨f, hf⟩ := (dense_of_mem_residual hℱ).nonempty
  obtain ⟨Ω_f, hΩ_f, hG⟩ := hprop f hf
  obtain ⟨ω, hω⟩ := (dense_of_mem_residual hΩ_f).nonempty
  exact ⟨f, ω, hG ω hω⟩

/-- **Generic Gordon Theorem from a Dense Orbit in `PRP(T)` (Boshernitzan--Damanik 2008,
Theorem A)**: if `α ∈ pointwiseRepetitionSet T` has a dense forward orbit under `T : Ω ≃ₜ Ω` on a
compact metric space `Ω`, then for a residual set `ℱ ∈ residual C(Ω, ℝ)` and every `f ∈ ℱ`, there
exists a residual set `Ω_f ∈ residual Ω` such that `n ↦ f ((T.toEquiv ^ n) ω)` is a Gordon
potential for every `ω ∈ Ω_f`. -/
theorem exists_residual_isGordonPotential_of_mem_dense_orbit
    {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] (T : Ω ≃ₜ Ω) {α : Ω}
    (hα : α ∈ pointwiseRepetitionSet T) (hd : DenseRange (fun n : ℕ ↦ T^[n] α)) :
    ∃ ℱ : Set C(Ω, ℝ), ℱ ∈ residual C(Ω, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set Ω, Ω_f ∈ residual Ω ∧
        ∀ ω ∈ Ω_f,
          PaperLib.JacobiOperator.IsGordonPotential (fun n : ℤ ↦ f ((T.toEquiv ^ n) ω)) :=
  exists_residual_isGordonPotential_of_hasTopologicalRepetition T
    (hasTopologicalRepetition_of_mem_dense_orbit hα hd)

/-- Filter-`Eventually` formulation of
`PaperLib.Dynamics.exists_residual_isGordonPotential_of_mem_dense_orbit`. -/
theorem eventually_eventually_isGordonPotential_of_mem_dense_orbit
    {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] (T : Ω ≃ₜ Ω) {α : Ω}
    (hα : α ∈ pointwiseRepetitionSet T) (hd : DenseRange (fun n : ℕ ↦ T^[n] α)) :
    ∀ᶠ f : C(Ω, ℝ) in residual C(Ω, ℝ),
      ∀ᶠ ω : Ω in residual Ω,
        PaperLib.JacobiOperator.IsGordonPotential (fun n : ℤ ↦ f ((T.toEquiv ^ n) ω)) :=
  eventually_eventually_isGordonPotential_of_hasTopologicalRepetition T
    (hasTopologicalRepetition_of_mem_dense_orbit hα hd)

/-- Spectral corollary of Boshernitzan--Damanik (2008), Theorem A for the unbounded discrete
Schrödinger operator `PaperLib.JacobiOperator.discreteSchrodingerPMap`. -/
theorem discreteSchrodingerPMap_isPurelyContinuousSpectrum_of_mem_dense_orbit
    {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] (T : Ω ≃ₜ Ω) {α : Ω}
    (hα : α ∈ pointwiseRepetitionSet T) (hd : DenseRange (fun n : ℕ ↦ T^[n] α)) :
    ∃ ℱ : Set C(Ω, ℝ), ℱ ∈ residual C(Ω, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set Ω, Ω_f ∈ residual Ω ∧
        ∀ ω ∈ Ω_f,
          PaperLib.LinearPMap.IsPurelyContinuousSpectrum
            (PaperLib.JacobiOperator.discreteSchrodingerPMap
              (fun n : ℤ ↦ f ((T.toEquiv ^ n) ω))) :=
  discreteSchrodingerPMap_isPurelyContinuousSpectrum_of_hasTopologicalRepetition T
    (hasTopologicalRepetition_of_mem_dense_orbit hα hd)

/-- Spectral corollary of Boshernitzan--Damanik (2008), Theorem A for the bounded discrete
Schrödinger operator `JacobiOperator.discreteSchrodinger`. -/
theorem discreteSchrodinger_isPurelyContinuousSpectrum_of_mem_dense_orbit
    {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] (T : Ω ≃ₜ Ω) {α : Ω}
    (hα : α ∈ pointwiseRepetitionSet T) (hd : DenseRange (fun n : ℕ ↦ T^[n] α)) :
    ∃ ℱ : Set C(Ω, ℝ), ℱ ∈ residual C(Ω, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set Ω, Ω_f ∈ residual Ω ∧
        ∀ ω ∈ Ω_f,
          PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum
            (_root_.JacobiOperator.discreteSchrodinger
              (dynamicPotential T f ω)) :=
  discreteSchrodinger_isPurelyContinuousSpectrum_of_hasTopologicalRepetition T
    (hasTopologicalRepetition_of_mem_dense_orbit hα hd)

end GenericGordon

/-! ### 3. Applications to Minimal Isometries, Torus Translations, and Skew Shifts -/

section Applications

/-- Generic Gordon potential theorem for minimal isometries on compact metric spaces
(Boshernitzan--Damanik 2008, Theorem C). -/
theorem exists_residual_isGordonPotential_of_isMinimal_of_isometry
    {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] (T : Ω ≃ₜ Ω)
    (hiso : Isometry T) (hmin : ∀ ω : Ω, DenseRange (fun n : ℕ ↦ T^[n] ω)) :
    ∃ ℱ : Set C(Ω, ℝ), ℱ ∈ residual C(Ω, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set Ω, Ω_f ∈ residual Ω ∧
        ∀ ω ∈ Ω_f,
          PaperLib.JacobiOperator.IsGordonPotential (fun n : ℤ ↦ f ((T.toEquiv ^ n) ω)) :=
  exists_residual_isGordonPotential_of_hasTopologicalRepetition T
    (hasTopologicalRepetition_of_isMinimal_of_isometry hiso hmin)

/-- Purely continuous spectrum for generic bounded discrete Schrödinger operators induced by a
minimal isometry on a compact metric space (Boshernitzan--Damanik 2008, Theorem C). -/
theorem exists_residual_isPurelyContinuousSpectrum_of_isMinimal_of_isometry
    {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] (T : Ω ≃ₜ Ω)
    (hiso : Isometry T) (hmin : ∀ ω : Ω, DenseRange (fun n : ℕ ↦ T^[n] ω)) :
    ∃ ℱ : Set C(Ω, ℝ), ℱ ∈ residual C(Ω, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set Ω, Ω_f ∈ residual Ω ∧
        ∀ ω ∈ Ω_f,
          PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum
            (_root_.JacobiOperator.discreteSchrodinger
              (dynamicPotential T f ω)) :=
  discreteSchrodinger_isPurelyContinuousSpectrum_of_hasTopologicalRepetition T
    (hasTopologicalRepetition_of_isMinimal_of_isometry hiso hmin)

/-- Unbounded purely continuous spectrum for generic discrete Schrödinger operators induced by a
minimal isometry on a compact metric space. -/
theorem discreteSchrodingerPMap_isPurelyContinuous_of_isMinimal_of_isometry
    {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] (T : Ω ≃ₜ Ω)
    (hiso : Isometry T) (hmin : ∀ ω : Ω, DenseRange (fun n : ℕ ↦ T^[n] ω)) :
    ∃ ℱ : Set C(Ω, ℝ), ℱ ∈ residual C(Ω, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set Ω, Ω_f ∈ residual Ω ∧
        ∀ ω ∈ Ω_f,
          PaperLib.LinearPMap.IsPurelyContinuousSpectrum
            (PaperLib.JacobiOperator.discreteSchrodingerPMap
              (fun n : ℤ ↦ f ((T.toEquiv ^ n) ω))) :=
  discreteSchrodingerPMap_isPurelyContinuousSpectrum_of_hasTopologicalRepetition T
    (hasTopologicalRepetition_of_isMinimal_of_isometry hiso hmin)

private lemma homeomorph_addRight_zpow_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [ContinuousAdd G] (a : G) (n : ℤ) (ω : G) :
    ((Homeomorph.addRight a).toEquiv ^ n) ω = ω + n • a := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
    change (ω + (k : ℤ) • a) + a = _
    rw [add_zsmul, one_zsmul]; abel
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
    change (ω + (-(k : ℤ)) • a) + (-a) = _
    rw [add_zsmul, neg_one_zsmul]; abel

/-- Generic Gordon potential theorem for quasi-periodic translations `ω ↦ ω + torusMk θ` on
`UnitAddTorus (Fin d)` when `Fin.cons (1 : ℝ) θ` is linearly independent over `ℚ`
(Boshernitzan--Damanik 2008, Theorem 3). -/
theorem exists_residual_isGordonPotential_unitAddTorus_add
    {d : ℕ} {θ : Fin d → ℝ} (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) :
    ∃ ℱ : Set C(_root_.UnitAddTorus (Fin d), ℝ),
      ℱ ∈ residual C(_root_.UnitAddTorus (Fin d), ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set (_root_.UnitAddTorus (Fin d)),
        Ω_f ∈ residual (_root_.UnitAddTorus (Fin d)) ∧
        ∀ ω ∈ Ω_f,
          PaperLib.JacobiOperator.IsGordonPotential
            (fun n : ℤ ↦ f (ω + n • _root_.UnitAddTorus.torusMk θ)) := by
  let T : _root_.UnitAddTorus (Fin d) ≃ₜ _root_.UnitAddTorus (Fin d) :=
    Homeomorph.addRight (_root_.UnitAddTorus.torusMk θ)
  have htrp : HasTopologicalRepetition T :=
    PaperLib.UnitAddTorus.hasTopologicalRepetition_add_torusMk_of_linearIndependent hθ
  obtain ⟨ℱ, hℱ, hprop⟩ := exists_residual_isGordonPotential_of_hasTopologicalRepetition T htrp
  refine ⟨ℱ, hℱ, fun f hf ↦ let ⟨Ω_f, hΩ, hG⟩ := hprop f hf; ⟨Ω_f, hΩ, fun ω hω ↦ ?_⟩⟩
  have hfun : (fun n : ℤ ↦ f ((T.toEquiv ^ n) ω)) =
      fun n : ℤ ↦ f (ω + n • _root_.UnitAddTorus.torusMk θ) :=
    funext fun n ↦ congrArg f (homeomorph_addRight_zpow_apply _ n ω)
  rw [← hfun]
  exact hG ω hω

/-- Purely continuous spectrum for generic bounded quasi-periodic discrete Schrödinger operators
on `UnitAddTorus (Fin d)` when `Fin.cons (1 : ℝ) θ` is linearly independent over `ℚ`
(Boshernitzan--Damanik 2008, Theorem 3). -/
theorem exists_residual_isPurelyContinuousSpectrum_unitAddTorus_add
    {d : ℕ} {θ : Fin d → ℝ} (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) :
    ∃ ℱ : Set C(_root_.UnitAddTorus (Fin d), ℝ),
      ℱ ∈ residual C(_root_.UnitAddTorus (Fin d), ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set (_root_.UnitAddTorus (Fin d)),
        Ω_f ∈ residual (_root_.UnitAddTorus (Fin d)) ∧
        ∀ ω ∈ Ω_f,
          PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum
            (_root_.JacobiOperator.discreteSchrodinger
              (dynamicPotential (Homeomorph.addRight (_root_.UnitAddTorus.torusMk θ)) f ω)) :=
  discreteSchrodinger_isPurelyContinuousSpectrum_of_hasTopologicalRepetition
    (Homeomorph.addRight (_root_.UnitAddTorus.torusMk θ))
    (PaperLib.UnitAddTorus.hasTopologicalRepetition_add_torusMk_of_linearIndependent hθ)

/-- Unbounded purely continuous spectrum for generic quasi-periodic discrete Schrödinger operators
on `UnitAddTorus (Fin d)` with explicit translation potential `n ↦ f (ω + n • torusMk θ)`. -/
theorem discreteSchrodingerPMap_isPurelyContinuous_unitAddTorus_add
    {d : ℕ} {θ : Fin d → ℝ} (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) :
    ∃ ℱ : Set C(_root_.UnitAddTorus (Fin d), ℝ),
      ℱ ∈ residual C(_root_.UnitAddTorus (Fin d), ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set (_root_.UnitAddTorus (Fin d)),
        Ω_f ∈ residual (_root_.UnitAddTorus (Fin d)) ∧
        ∀ ω ∈ Ω_f,
          PaperLib.LinearPMap.IsPurelyContinuousSpectrum
            (PaperLib.JacobiOperator.discreteSchrodingerPMap
              (fun n : ℤ ↦ f (ω + n • _root_.UnitAddTorus.torusMk θ))) := by
  obtain ⟨ℱ, hℱ, hprop⟩ := exists_residual_isGordonPotential_unitAddTorus_add hθ
  exact ⟨ℱ, hℱ, fun f hf ↦ let ⟨Ω_f, hΩ, hG⟩ := hprop f hf; ⟨Ω_f, hΩ, fun ω hω ↦
    PaperLib.JacobiOperator.isPurelyContinuousSpectrum_discreteSchrodingerPMap_of_isGordonPotential
      (hG ω hω)⟩⟩

/-- Generic Gordon potential theorem for the two-torus skew shift
`PaperLib.Dynamics.torusTwoSkewShift α` whenever `¬ TauCeti.BadlyApproximable α`
(Boshernitzan--Damanik 2008, Corollary 4.1). -/
theorem exists_residual_isGordonPotential_torusTwoSkewShift
    {α : ℝ} (hα : ¬ TauCeti.BadlyApproximable α) :
    ∃ ℱ : Set C(UnitAddCircle × UnitAddCircle, ℝ),
      ℱ ∈ residual C(UnitAddCircle × UnitAddCircle, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set (UnitAddCircle × UnitAddCircle),
        Ω_f ∈ residual (UnitAddCircle × UnitAddCircle) ∧
        ∀ ω ∈ Ω_f,
          PaperLib.JacobiOperator.IsGordonPotential
            (fun n : ℤ ↦ f (((torusTwoSkewShift α).toEquiv ^ n) ω)) :=
  exists_residual_isGordonPotential_of_hasTopologicalRepetition (torusTwoSkewShift α)
    (hasGlobalRepetition_torusTwoSkewShift_of_not_badlyApproximable hα).hasTopologicalRepetition

/-- Purely continuous spectrum for generic bounded discrete Schrödinger operators driven by
`PaperLib.Dynamics.torusTwoSkewShift α` whenever `¬ TauCeti.BadlyApproximable α`
(Boshernitzan--Damanik 2008, Corollary 4.1). -/
theorem exists_residual_isPurelyContinuousSpectrum_torusTwoSkewShift
    {α : ℝ} (hα : ¬ TauCeti.BadlyApproximable α) :
    ∃ ℱ : Set C(UnitAddCircle × UnitAddCircle, ℝ),
      ℱ ∈ residual C(UnitAddCircle × UnitAddCircle, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set (UnitAddCircle × UnitAddCircle),
        Ω_f ∈ residual (UnitAddCircle × UnitAddCircle) ∧
        ∀ ω ∈ Ω_f,
          PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum
            (_root_.JacobiOperator.discreteSchrodinger
              (dynamicPotential (torusTwoSkewShift α) f ω)) :=
  discreteSchrodinger_isPurelyContinuousSpectrum_of_hasTopologicalRepetition
    (torusTwoSkewShift α)
    (hasGlobalRepetition_torusTwoSkewShift_of_not_badlyApproximable hα).hasTopologicalRepetition

/-- Unbounded purely continuous spectrum for generic discrete Schrödinger operators driven by
`PaperLib.Dynamics.torusTwoSkewShift α`, written with the explicit skew-shift orbit coordinates. -/
theorem discreteSchrodingerPMap_isPurelyContinuous_torusTwoSkewShift
    {α : ℝ} (hα : ¬ TauCeti.BadlyApproximable α) :
    ∃ ℱ : Set C(UnitAddCircle × UnitAddCircle, ℝ),
      ℱ ∈ residual C(UnitAddCircle × UnitAddCircle, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set (UnitAddCircle × UnitAddCircle),
        Ω_f ∈ residual (UnitAddCircle × UnitAddCircle) ∧
        ∀ ω ∈ Ω_f,
          PaperLib.LinearPMap.IsPurelyContinuousSpectrum
            (PaperLib.JacobiOperator.discreteSchrodingerPMap
              (fun n : ℤ ↦ f
                (ω.1 + ((2 * (n : ℝ) * α : ℝ) : UnitAddCircle),
                  ω.2 + n • ω.1 +
                    ((((n * (n - 1) : ℤ) : ℝ) * α : ℝ) : UnitAddCircle)))) := by
  obtain ⟨ℱ, hℱ, hprop⟩ := exists_residual_isGordonPotential_torusTwoSkewShift hα
  refine ⟨ℱ, hℱ, fun f hf ↦ let ⟨Ω_f, hΩ, hG⟩ := hprop f hf; ⟨Ω_f, hΩ, fun ω hω ↦ ?_⟩⟩
  refine
    PaperLib.JacobiOperator.isPurelyContinuousSpectrum_discreteSchrodingerPMap_of_isGordonPotential
      ?_
  have hpot := hG ω hω
  have hfun :
      (fun n : ℤ ↦ f (((torusTwoSkewShift α).toEquiv ^ n) ω)) =
        fun n : ℤ ↦ f
          (ω.1 + ((2 * (n : ℝ) * α : ℝ) : UnitAddCircle),
            ω.2 + n • ω.1 + ((((n * (n - 1) : ℤ) : ℝ) * α : ℝ) : UnitAddCircle)) := by
    ext n
    rw [show ω = (ω.1, ω.2) from rfl, torusTwoSkewShift_zpow_apply]
  rwa [← hfun]

end Applications

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Concrete positive witness: for the irrational circle rotation by `√2` on `UnitAddTorus (Fin 1)`,
purely continuous spectrum is generic in both `C(UnitAddTorus (Fin 1), ℝ)` and
`UnitAddTorus (Fin 1)`. -/
theorem exists_residual_isPurelyContinuousSpectrum_sqrt_two_fin_one :
    ∃ ℱ : Set C(_root_.UnitAddTorus (Fin 1), ℝ),
      ℱ ∈ residual C(_root_.UnitAddTorus (Fin 1), ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set (_root_.UnitAddTorus (Fin 1)),
        Ω_f ∈ residual (_root_.UnitAddTorus (Fin 1)) ∧
        ∀ ω ∈ Ω_f,
          PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum
            (_root_.JacobiOperator.discreteSchrodinger
              (dynamicPotential
                (Homeomorph.addRight (_root_.UnitAddTorus.torusMk (fun _ : Fin 1 ↦ √2)))
                f ω)) :=
  exists_residual_isPurelyContinuousSpectrum_unitAddTorus_add
    _root_.UnitAddTorus.linearIndependent_cons_one_sqrt_two_fin_one

/-- Baire non-vacuity witness for the `√2` circle rotation: there actually exist
`f : C(UnitAddTorus (Fin 1), ℝ)` and `ω : UnitAddTorus (Fin 1)` whose bounded discrete Schrödinger
operator has purely continuous spectrum via Gordon's lemma. -/
theorem exists_isPurelyContinuousSpectrum_sqrt_two_fin_one :
    ∃ (f : C(_root_.UnitAddTorus (Fin 1), ℝ)) (ω : _root_.UnitAddTorus (Fin 1)),
      PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum
        (_root_.JacobiOperator.discreteSchrodinger
          (dynamicPotential
            (Homeomorph.addRight (_root_.UnitAddTorus.torusMk (fun _ : Fin 1 ↦ √2))) f ω)) := by
  obtain ⟨ℱ, hℱ, hprop⟩ := exists_residual_isPurelyContinuousSpectrum_sqrt_two_fin_one
  obtain ⟨f, hf⟩ := (dense_of_mem_residual hℱ).nonempty
  obtain ⟨Ω_f, hΩ_f, hspec⟩ := hprop f hf
  obtain ⟨ω, hω⟩ := (dense_of_mem_residual hΩ_f).nonempty
  exact ⟨f, ω, hspec ω hω⟩

/-- Concrete positive witness: for the two-torus skew shift at Liouville's constant
`α = liouvilleNumber 2`, purely continuous spectrum is generic. -/
theorem exists_residual_isPurelyContinuousSpectrum_torusTwoSkewShift_liouville :
    ∃ ℱ : Set C(UnitAddCircle × UnitAddCircle, ℝ),
      ℱ ∈ residual C(UnitAddCircle × UnitAddCircle, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set (UnitAddCircle × UnitAddCircle),
        Ω_f ∈ residual (UnitAddCircle × UnitAddCircle) ∧
        ∀ ω ∈ Ω_f,
          PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum
            (_root_.JacobiOperator.discreteSchrodinger
              (dynamicPotential (torusTwoSkewShift (liouvilleNumber 2)) f ω)) :=
  exists_residual_isPurelyContinuousSpectrum_torusTwoSkewShift fun hbad ↦
    hbad.not_liouville (liouville_liouvilleNumber (m := 2) le_rfl)

/-- Baire non-vacuity witness for `PaperLib.Dynamics.torusTwoSkewShift (liouvilleNumber 2)`. -/
theorem exists_isPurelyContinuousSpectrum_torusTwoSkewShift_liouville :
    ∃ (f : C(UnitAddCircle × UnitAddCircle, ℝ)) (ω : UnitAddCircle × UnitAddCircle),
      PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum
        (_root_.JacobiOperator.discreteSchrodinger
          (dynamicPotential (torusTwoSkewShift (liouvilleNumber 2)) f ω)) := by
  obtain ⟨ℱ, hℱ, hprop⟩ := exists_residual_isPurelyContinuousSpectrum_torusTwoSkewShift_liouville
  obtain ⟨f, hf⟩ := (dense_of_mem_residual hℱ).nonempty
  obtain ⟨Ω_f, hΩ_f, hspec⟩ := hprop f hf
  obtain ⟨ω, hω⟩ := (dense_of_mem_residual hΩ_f).nonempty
  exact ⟨f, ω, hspec ω hω⟩

/-- Rational skew-shift witness: `α = 1 / 2` is not badly approximable, so
`PaperLib.Dynamics.torusTwoSkewShift (1 / 2)` also exhibits generic purely continuous spectrum. -/
theorem exists_residual_isPurelyContinuousSpectrum_torusTwoSkewShift_half :
    ∃ ℱ : Set C(UnitAddCircle × UnitAddCircle, ℝ),
      ℱ ∈ residual C(UnitAddCircle × UnitAddCircle, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set (UnitAddCircle × UnitAddCircle),
        Ω_f ∈ residual (UnitAddCircle × UnitAddCircle) ∧
        ∀ ω ∈ Ω_f,
          PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum
            (_root_.JacobiOperator.discreteSchrodinger
              (dynamicPotential (torusTwoSkewShift (1 / 2)) f ω)) := by
  refine exists_residual_isPurelyContinuousSpectrum_torusTwoSkewShift fun hbad ↦ ?_
  obtain ⟨c, hc, hqc⟩ := badlyApproximable_iff_forall_norm_unitAddCircle.mp hbad
  have h2 := hqc 2 (by decide)
  have hz : (((2 : ℝ) * (1 / 2 : ℝ) : ℝ) : UnitAddCircle) = 0 := by
    norm_num [AddCircle.coe_period]
  rw [Nat.cast_ofNat, hz, norm_zero, mul_zero] at h2
  linarith

/-- The squaring homeomorphism `x ↦ x ^ 2` on the unit interval `[0, 1]`. -/
@[expose]
def unitIntervalSquaringHomeomorph : unitInterval ≃ₜ unitInterval where
  toEquiv :=
    { toFun := fun y ↦ y ^ 2
      invFun := fun y ↦ ⟨Real.sqrt (y : ℝ), Real.sqrt_nonneg _, Real.sqrt_le_one.mpr y.2.2⟩
      left_inv := fun y ↦ Subtype.ext (by simp [Real.sqrt_sq y.2.1])
      right_inv := fun y ↦ Subtype.ext (by simp [Real.sq_sqrt y.2.1]) }
  continuous_toFun := continuous_pow 2
  continuous_invFun := Real.continuous_sqrt.comp continuous_subtype_val |>.subtype_mk _

@[simp]
theorem unitIntervalSquaringHomeomorph_apply (y : unitInterval) :
    unitIntervalSquaringHomeomorph y = y ^ 2 := rfl

@[simp]
theorem unitIntervalSquaringHomeomorph_symm_apply (y : unitInterval) :
    (unitIntervalSquaringHomeomorph.symm y : ℝ) = Real.sqrt (y : ℝ) := rfl

private lemma unitInterval_sq_pow_coe (x : unitInterval) (k : ℕ) :
    (((unitIntervalSquaringHomeomorph.toEquiv ^ (k : ℤ)) x : unitInterval) : ℝ) =
      (x : ℝ) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    change (((unitIntervalSquaringHomeomorph
      ((unitIntervalSquaringHomeomorph.toEquiv ^ (k : ℤ)) x) : unitInterval)) : ℝ) = _
    change (((unitIntervalSquaringHomeomorph.toEquiv ^ (k : ℤ)) x : unitInterval) : ℝ) ^ 2 = _
    rw [ih, ← pow_mul, pow_succ]

private lemma unitInterval_sq_neg_pow_coe (x : unitInterval) (k : ℕ) :
    (((unitIntervalSquaringHomeomorph.toEquiv ^ (-(k : ℤ))) x : unitInterval) : ℝ) =
      (x : ℝ) ^ ((2 : ℝ) ^ (-(k : ℤ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, neg_add, add_comm, zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply]
    change (((unitIntervalSquaringHomeomorph.symm
      ((unitIntervalSquaringHomeomorph.toEquiv ^ (-(k : ℤ))) x) : unitInterval)) : ℝ) = _
    change Real.sqrt
      (((unitIntervalSquaringHomeomorph.toEquiv ^ (-(k : ℤ))) x : unitInterval) : ℝ) = _
    rw [ih, Real.sqrt_eq_rpow, ← Real.rpow_mul x.2.1,
      show (-1 + -(k : ℤ) : ℤ) = (-(k : ℤ)) + (-1 : ℤ) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]
    ring_nf

/-- Sharpness witness for Boshernitzan--Damanik (2008), Theorem B: for the squaring homeomorphism
`x ↦ x ^ 2` on `unitInterval` (which fails `TRP`), no residual pair `(ℱ, Ω_f)` produces Gordon
potentials everywhere on `ℱ × Ω_f`, because any `f` with `f 0 ≠ f 1` (open dense) and `ω ∈ (0, 1)`
(open dense) violates the periodic-difference condition `|V(q_m) - V(-2q_m)| → 0`. -/
theorem not_exists_residual_isGordonPotential_sq_unitInterval :
    ¬ ∃ ℱ : Set C(unitInterval, ℝ), ℱ ∈ residual C(unitInterval, ℝ) ∧
      ∀ f ∈ ℱ, ∃ Ω_f : Set unitInterval, Ω_f ∈ residual unitInterval ∧
        ∀ ω ∈ Ω_f, PaperLib.JacobiOperator.IsGordonPotential
          (fun n : ℤ ↦ f ((unitIntervalSquaringHomeomorph.toEquiv ^ n) ω)) := by
  rintro ⟨ℱ, hℱ, hprop⟩
  let Uf : Set C(unitInterval, ℝ) := {f : C(unitInterval, ℝ) | f 0 ≠ f 1}
  have hUf_eq : Uf = (fun f : C(unitInterval, ℝ) ↦ f 0 - f 1) ⁻¹' {y : ℝ | y ≠ 0} := by
    ext f; simp [Uf, sub_ne_zero]
  have hUf_open : IsOpen Uf := hUf_eq ▸ isOpen_ne.preimage
    ((continuous_eval_compact (0 : unitInterval)).sub (continuous_eval_compact (1 : unitInterval)))
  obtain ⟨f, hf01, hfℱ⟩ := (dense_of_mem_residual hℱ).inter_open_nonempty Uf hUf_open
    ⟨⟨fun x ↦ (x : ℝ), continuous_subtype_val⟩, by simp [Uf]⟩
  obtain ⟨Ω_f, hΩ_f, hG⟩ := hprop f hfℱ
  let Uω : Set unitInterval := {ω : unitInterval | 0 < (ω : ℝ) ∧ (ω : ℝ) < 1}
  have hUω_open : IsOpen Uω := isOpen_Ioo.preimage continuous_subtype_val
  obtain ⟨ω, ⟨hω0, hω1⟩, hωΩ⟩ := (dense_of_mem_residual hΩ_f).inter_open_nonempty Uω hUω_open
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  obtain ⟨_, q, C, hq_pos, hq_tend, hC, hdiff⟩ :=
    (PaperLib.JacobiOperator.isGordonPotential_iff_periodicDiff _).mp (hG ω hωΩ)
  have h2_tend : Tendsto (fun m : ℕ ↦ (2 : ℕ) ^ (q m)) atTop atTop :=
    (tendsto_atTop_mono (fun n ↦ Nat.lt_two_pow_self.le) tendsto_id).comp hq_tend
  have hpow_pos : Tendsto (fun m : ℕ ↦ (unitIntervalSquaringHomeomorph.toEquiv ^ (q m : ℤ)) ω)
      atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    have hcoe : (fun m : ℕ ↦ ((unitIntervalSquaringHomeomorph.toEquiv ^ (q m : ℤ)) ω : ℝ)) =
        fun m ↦ (ω : ℝ) ^ ((2 : ℕ) ^ (q m)) := by
      ext m; exact unitInterval_sq_pow_coe ω (q m)
    rw [hcoe, Set.Icc.coe_zero]
    exact (tendsto_pow_atTop_nhds_zero_iff.mpr (by rw [abs_of_pos hω0]; exact hω1)).comp h2_tend
  have hpow_neg :
      Tendsto (fun m : ℕ ↦ (unitIntervalSquaringHomeomorph.toEquiv ^ (-2 * (q m : ℤ))) ω)
        atTop (𝓝 1) := by
    rw [tendsto_subtype_rng]
    have hcoe :
        (fun m : ℕ ↦ ((unitIntervalSquaringHomeomorph.toEquiv ^ (-2 * (q m : ℤ))) ω : ℝ)) =
          fun m ↦ (ω : ℝ) ^ ((2 : ℝ) ^ (-((2 * q m : ℕ) : ℤ))) := by
      ext m
      rw [show (-2 * (q m : ℤ)) = -((2 * q m : ℕ) : ℤ) by push_cast; ring]
      exact unitInterval_sq_neg_pow_coe ω (2 * q m)
    rw [hcoe, Set.Icc.coe_one]
    have hexp : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-((2 * q m : ℕ) : ℤ))) atTop (𝓝 0) := by
      have heq : (fun m : ℕ ↦ (2 : ℝ) ^ (-((2 * q m : ℕ) : ℤ))) =
          fun m ↦ (1 / 2 : ℝ) ^ (2 * q m) := by
        ext m; rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]
      rw [heq]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_atTop_mono (fun m ↦ by omega) hq_tend)
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hω0.ne').tendsto.comp hexp
  have hlim_val :
      Tendsto (fun m : ℕ ↦
        |f ((unitIntervalSquaringHomeomorph.toEquiv ^ (q m : ℤ)) ω) -
          f ((unitIntervalSquaringHomeomorph.toEquiv ^ (-2 * (q m : ℤ))) ω)|)
        atTop (𝓝 |f 0 - f 1|) :=
    ((f.continuous.tendsto 0).comp hpow_pos).sub ((f.continuous.tendsto 1).comp hpow_neg) |>.abs
  have hlim_zero :
      Tendsto (fun m : ℕ ↦
        |f ((unitIntervalSquaringHomeomorph.toEquiv ^ (q m : ℤ)) ω) -
          f ((unitIntervalSquaringHomeomorph.toEquiv ^ (-2 * (q m : ℤ))) ω)|)
        atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (eventually_atTop.mpr ⟨1, fun m hm ↦ (hdiff m hm).2⟩) ?_
    have hlim_c : Tendsto (fun m : ℕ ↦ C * (m : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun m ↦ by positivity) ?_ hlim_c
    refine eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩
    have hinv : (m : ℝ) ^ (-(q m : ℤ)) ≤ (m : ℝ)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
      exact inv_anti₀ (by positivity)
        (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ m)) (hq_pos m (by omega)).ne')
    exact mul_le_mul_of_nonneg_left hinv hC.le
  exact hf01 (sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique hlim_val hlim_zero)))

end Witnesses

end PaperLib.Dynamics

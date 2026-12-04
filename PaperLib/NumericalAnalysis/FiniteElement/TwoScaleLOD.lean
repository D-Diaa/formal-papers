module

public import PaperLib.NumericalAnalysis.FiniteElement.QuasiInterpolationCutoff

import Mathlib.Algebra.Order.Chebyshev

/-!
# Energy Norms, Localized Fine-Scale Correctors, and Exponential Decay

This module develops the foundational Hilbert-space infrastructure for Localized Orthogonal
Decomposition (LOD) on real inner product spaces, building on `MultiscaleVariational` and
`QuasiInterpolationCutoff`:

1. **Energy seminorms**: `FiniteElement.energyNorm` together with positivity, homogeneity,
   Cauchy–Schwarz (`FiniteElement.abs_apply_le_energyNorm_mul`), triangle inequalities, and
   coercivity/boundedness equivalence lemmas.
2. **Finite-overlap patch summation**: `FiniteElement.energy_sum_le_overlap_sum`, bounding the
   energy of a sum of locally supported functions by `C_ovl` times the sum of their energies.
3. **Ideal and localized fine-scale correctors**: `FiniteElement.idealCorrector`,
   `FiniteElement.localCorrector`, and `FiniteElement.sumLocalCorrector`, together with energy
   Pythagoras (`FiniteElement.sq_energyNorm_eq_sub_add_idealCorrector`), energy non-expansiveness,
   and local-energy `ℓ²` stability (`FiniteElement.sum_energyNorm_localCorrector_sq_le`).
4. **Exponential corrector decay**: `FiniteElement.exponential_corrector_decay_of_cutoff`, iterating
   Widman hole-filling (`FiniteElement.annular_energy_contraction_of_cutoff`) to establish
   geometric decay in the oversampling layer parameter `k`.
5. **Non-vacuity witness**: `FiniteElement.exists_twoScaleLOD_witness`.

## References

* A. Målqvist and D. Peterseim, *Localization of elliptic multiscale problems*,
  Math. Comp. 83(290):2583–2603, 2014.
* D. Peterseim, *Variational multiscale stabilization and the exponential decay of fine-scale
  correctors*, ESAIM Math. Model. Numer. Anal. 51(4):1341–1362, 2017.
-/

public section

noncomputable section

namespace FiniteElement

open scoped InnerProductSpace BigOperators

universe u v w z

section EnergyNorm

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The energy seminorm `‖v‖_a := √(a v v)` induced by a bilinear form
`a : V →L[ℝ] V →L[ℝ] ℝ`. -/
def energyNorm (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V) : ℝ :=
  Real.sqrt (a v v)

/-- Definitional unfolding of `FiniteElement.energyNorm`. -/
theorem energyNorm_def (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    energyNorm a v = Real.sqrt (a v v) := by
  rfl

/-- `energyNorm a v` is nonnegative for every vector `v`. -/
@[simp]
theorem energyNorm_nonneg (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V) : 0 ≤ energyNorm a v :=
  Real.sqrt_nonneg _

/-- Squaring `energyNorm a v` recovers `a v v` whenever `0 ≤ a v v`. -/
@[simp]
theorem sq_energyNorm {a : V →L[ℝ] V →L[ℝ] ℝ} (hpsd : ∀ x : V, 0 ≤ a x x) (v : V) :
    energyNorm a v ^ 2 = a v v :=
  Real.sq_sqrt (hpsd v)

/-- Energy norm at zero vanishes. -/
@[simp]
theorem energyNorm_zero (a : V →L[ℝ] V →L[ℝ] ℝ) : energyNorm a 0 = 0 := by
  simp [energyNorm_def]

/-- Negation invariance for `energyNorm`. -/
@[simp]
theorem energyNorm_neg (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    energyNorm a (-v) = energyNorm a v := by
  simp [energyNorm_def]

/-- Symmetry of difference for `energyNorm`. -/
theorem energyNorm_sub_comm (a : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) :
    energyNorm a (u - v) = energyNorm a (v - u) := by
  rw [← energyNorm_neg, neg_sub]

/-- Positive homogeneity of `energyNorm`. -/
theorem energyNorm_smul (a : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) (v : V) :
    energyNorm a (c • v) = |c| * energyNorm a v := by
  rw [energyNorm_def, map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, energyNorm_def]

/-- Cauchy–Schwarz inequality for symmetric positive semidefinite continuous bilinear forms. -/
theorem abs_apply_le_energyNorm_mul {a : V →L[ℝ] V →L[ℝ] ℝ}
    (hsym : ∀ x y : V, a x y = a y x) (hpsd : ∀ x : V, 0 ≤ a x x) (u v : V) :
    |a u v| ≤ energyNorm a u * energyNorm a v := by
  have hdisc : a u v ^ 2 ≤ a u u * a v v := by
    have hpoly : ∀ t : ℝ, 0 ≤ a v v * t ^ 2 + (2 * a u v) * t + a u u := by
      intro t
      have hnonneg := hpsd (u + t • v)
      have hexp : a (u + t • v) (u + t • v) = a v v * t ^ 2 + (2 * a u v) * t + a u u := by
        simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hsym v u]
        ring
      linarith
    rcases eq_or_lt_of_le (hpsd v) with hv0 | hvpos
    · have hvz : a v v = 0 := hv0.symm
      by_contra hlt
      push Not at hlt
      have huv : a u v ≠ 0 := by
        intro h0
        rw [h0, hvz] at hlt
        linarith [hpsd u]
      have hp := hpoly (-(a u u + 1) / (2 * a u v))
      rw [hvz, zero_mul, zero_add] at hp
      have hmul : (2 * a u v) * (-(a u u + 1) / (2 * a u v)) = -(a u u + 1) := by
        field_simp [huv]
      rw [hmul] at hp
      linarith
    · have hp := hpoly (-a u v / a v v)
      have hsimp : a v v * (-a u v / a v v) ^ 2 + 2 * a u v * (-a u v / a v v) + a u u =
          (a u u * a v v - a u v ^ 2) / a v v := by
        field_simp [hvpos.ne']
        ring
      rw [hsimp, div_nonneg_iff] at hp
      rcases hp with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  have hsqrt := Real.sqrt_le_sqrt hdisc
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (hpsd u)] at hsqrt
  exact hsqrt

/-- Triangle inequality for `energyNorm` of a symmetric positive semidefinite bilinear form. -/
theorem energyNorm_add_le {a : V →L[ℝ] V →L[ℝ] ℝ}
    (hsym : ∀ x y : V, a x y = a y x) (hpsd : ∀ x : V, 0 ≤ a x x) (u v : V) :
    energyNorm a (u + v) ≤ energyNorm a u + energyNorm a v := by
  have hcs := abs_apply_le_energyNorm_mul hsym hpsd u v
  have hle : a (u + v) (u + v) ≤ (energyNorm a u + energyNorm a v) ^ 2 := by
    have hexp : a (u + v) (u + v) = a u u + 2 * a u v + a v v := by
      simp only [map_add, add_apply, hsym v u]
      ring
    rw [hexp, ← sq_energyNorm hpsd u, ← sq_energyNorm hpsd v]
    have h2 := le_abs_self (a u v)
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hle
  rw [energyNorm_def]
  exact hsqrt.trans_eq (Real.sqrt_sq (add_nonneg (energyNorm_nonneg a u) (energyNorm_nonneg a v)))

/-- Triangle inequality for the energy norm of a difference. -/
theorem energyNorm_sub_le {a : V →L[ℝ] V →L[ℝ] ℝ}
    (hsym : ∀ x y : V, a x y = a y x) (hpsd : ∀ x : V, 0 ≤ a x x) (u v : V) :
    energyNorm a (u - v) ≤ energyNorm a u + energyNorm a v := by
  rw [sub_eq_add_neg, ← energyNorm_neg a v]
  exact energyNorm_add_le hsym hpsd u (-v)

/-- Reverse triangle inequality for `energyNorm`. -/
theorem abs_energyNorm_sub_energyNorm_le {a : V →L[ℝ] V →L[ℝ] ℝ}
    (hsym : ∀ x y : V, a x y = a y x) (hpsd : ∀ x : V, 0 ≤ a x x) (u v : V) :
    |energyNorm a u - energyNorm a v| ≤ energyNorm a (u - v) := by
  rw [abs_sub_le_iff]
  constructor
  · have := energyNorm_add_le hsym hpsd (u - v) v
    simpa only [sub_add_cancel] using sub_le_iff_le_add.mpr this
  · have := energyNorm_add_le hsym hpsd (v - u) u
    rw [sub_add_cancel, energyNorm_sub_comm] at this
    exact sub_le_iff_le_add.mpr this

/-- Lower equivalence `√α * ‖v‖ ≤ energyNorm a v` under coercivity `α * ‖v‖ ^ 2 ≤ a v v`. -/
theorem sqrt_mul_norm_le_energyNorm {a : V →L[ℝ] V →L[ℝ] ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) (v : V) :
    Real.sqrt α * ‖v‖ ≤ energyNorm a v := by
  rw [energyNorm_def, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hα]
  exact Real.sqrt_le_sqrt (hcoer v)

/-- Upper equivalence `energyNorm a v ≤ √β * ‖v‖` under boundedness `a v v ≤ β * ‖v‖ ^ 2`. -/
theorem energyNorm_le_sqrt_mul_norm {a : V →L[ℝ] V →L[ℝ] ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2) (v : V) :
    energyNorm a v ≤ Real.sqrt β * ‖v‖ := by
  rw [energyNorm_def, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hβ]
  exact Real.sqrt_le_sqrt (hbdd v)

/-- **Finite-overlap patch summation bound**: if a bilinear form `a` decomposes as a finite sum
of symmetric positive semidefinite cell forms `∑ k, a_cell k`, and each cell `k` interacts with
at most `C_ovl` patch vectors `v t`, then
`a (∑ t, v t) (∑ t, v t) ≤ C_ovl * ∑ t, a (v t) (v t)`. -/
theorem energy_sum_le_overlap_sum {ι_T : Type w} {ι_K : Type z}
    [Fintype ι_T] [Fintype ι_K]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (a_cell : ι_K → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum : ∀ u v : V, ∑ k : ι_K, a_cell k u v = a u v)
    (hsym : ∀ k : ι_K, ∀ u v : V, a_cell k u v = a_cell k v u)
    (hpsd : ∀ k : ι_K, ∀ u : V, 0 ≤ a_cell k u u)
    (active : ι_K → ι_T → Prop) [DecidableRel active] (C_ovl : ℕ)
    (hcard : ∀ k : ι_K, (Finset.univ.filter (active k)).card ≤ C_ovl)
    (v : ι_T → V)
    (hsupp : ∀ k : ι_K, ∀ t : ι_T, ¬ active k t → ∀ w : V, a_cell k (v t) w = 0) :
    a (∑ t : ι_T, v t) (∑ t : ι_T, v t) ≤ (C_ovl : ℝ) * ∑ t : ι_T, a (v t) (v t) := by
  rw [← hsum]
  have hcell : ∀ k : ι_K, a_cell k (∑ t : ι_T, v t) (∑ t : ι_T, v t) ≤
      (C_ovl : ℝ) * ∑ t : ι_T, a_cell k (v t) (v t) := by
    intro k
    let S_k : Finset ι_T := Finset.univ.filter (active k)
    have hact_sum : ∀ w : V, a_cell k (∑ t : ι_T, v t) w =
        ∑ t ∈ S_k, a_cell k (v t) w := by
      intro w
      rw [map_sum, sum_apply, ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset ι_T) (active k)]
      have hzero : ∑ t ∈ Finset.univ.filter (fun t ↦ ¬ active k t), a_cell k (v t) w = 0 :=
        Finset.sum_eq_zero fun t ht ↦ hsupp k t (Finset.mem_filter.mp ht).2 w
      rw [hzero, add_zero]
    have hact_bilin : a_cell k (∑ t : ι_T, v t) (∑ t : ι_T, v t) =
        ∑ t ∈ S_k, ∑ s ∈ S_k, a_cell k (v t) (v s) := by
      rw [hact_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hsym k, hact_sum]
      refine Finset.sum_congr rfl fun s _ ↦ hsym k _ _
    rw [hact_bilin]
    have hcs1 : ∑ t ∈ S_k, ∑ s ∈ S_k, a_cell k (v t) (v s) ≤
        (∑ t ∈ S_k, energyNorm (a_cell k) (v t)) ^ 2 := by
      calc ∑ t ∈ S_k, ∑ s ∈ S_k, a_cell k (v t) (v s)
          ≤ ∑ t ∈ S_k, ∑ s ∈ S_k,
              energyNorm (a_cell k) (v t) * energyNorm (a_cell k) (v s) := by
            refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
            exact (le_abs_self _).trans (abs_apply_le_energyNorm_mul (hsym k) (hpsd k) _ _)
        _ = (∑ t ∈ S_k, energyNorm (a_cell k) (v t)) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.mul_sum]
    have hcs2 : (∑ t ∈ S_k, energyNorm (a_cell k) (v t)) ^ 2 ≤
        (S_k.card : ℝ) * ∑ t ∈ S_k, energyNorm (a_cell k) (v t) ^ 2 := by
      simpa [one_mul, sq] using sq_sum_le_card_mul_sum_sq (s := S_k)
        (f := fun t ↦ energyNorm (a_cell k) (v t))
    have hcard_r : (S_k.card : ℝ) ≤ C_ovl := by exact_mod_cast hcard k
    have hsub : ∑ t ∈ S_k, energyNorm (a_cell k) (v t) ^ 2 ≤
        ∑ t : ι_T, a_cell k (v t) (v t) := by
      have heq : ∑ t ∈ S_k, energyNorm (a_cell k) (v t) ^ 2 =
          ∑ t ∈ S_k, a_cell k (v t) (v t) :=
        Finset.sum_congr rfl fun t _ ↦ sq_energyNorm (hpsd k) (v t)
      rw [heq]
      exact Finset.sum_le_univ_sum_of_nonneg fun t ↦ hpsd k (v t)
    have hpos : 0 ≤ ∑ t ∈ S_k, energyNorm (a_cell k) (v t) ^ 2 :=
      Finset.sum_nonneg fun t _ ↦ sq_nonneg _
    exact hcs1.trans (hcs2.trans (mul_le_mul hcard_r hsub hpos (Nat.cast_nonneg C_ovl)))
  calc ∑ k : ι_K, a_cell k (∑ t : ι_T, v t) (∑ t : ι_T, v t)
      ≤ ∑ k : ι_K, (C_ovl : ℝ) * ∑ t : ι_T, a_cell k (v t) (v t) :=
        Finset.sum_le_sum fun k _ ↦ hcell k
    _ = (C_ovl : ℝ) * ∑ t : ι_T, ∑ k : ι_K, a_cell k (v t) (v t) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (C_ovl : ℝ) * ∑ t : ι_T, a (v t) (v t) := by
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ hsum (v t) (v t)

end EnergyNorm

section IdealAndLocalCorrectors

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The ideal LOD fine-scale corrector `Q : V →L[ℝ] V_f`, mapping `w : V` to the unique element
`Q w ∈ V_f` solving `a (Q w) z = a w z` for all `z ∈ V_f`. With respect to
`MultiscaleVariational.fineScaleCorrector` on `V_f = fineScaleSubmodule ι hι V_h`, this adopts the
standard LOD subtraction convention `u_H^{ms} = (I - Q) u_H`. -/
def idealCorrector {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (V_f : Submodule ℝ V) [CompleteSpace V_f] : V →L[ℝ] V_f :=
  (h_a.restrictSubmodule V_f).solutionOfFunctional.comp
    (((ContinuousLinearMap.compL ℝ V_f V ℝ).flip V_f.subtypeL).comp a)

/-- Definitional unfolding of `FiniteElement.idealCorrector`. -/
theorem idealCorrector_def {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (V_f : Submodule ℝ V) [CompleteSpace V_f] (w : V) :
    idealCorrector h_a V_f w =
      (h_a.restrictSubmodule V_f).solutionOfFunctional ((a w).comp V_f.subtypeL) := by
  rfl

/-- Variational characterization of `idealCorrector`: `a (Q w) z = a w z` for all `z ∈ V_f`. -/
@[simp]
theorem apply_idealCorrector_eq {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (V_f : Submodule ℝ V) [CompleteSpace V_f] (w : V) {z : V} (hz : z ∈ V_f) :
    a (idealCorrector h_a V_f w : V) z = a w z := by
  rw [idealCorrector_def]
  have h := (h_a.restrictSubmodule V_f).apply_solutionOfFunctional_eq
    ((a w).comp V_f.subtypeL) ⟨z, hz⟩
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.comp_apply] using h

/-- Uniqueness of the ideal fine-scale corrector in `V_f`. -/
theorem eq_idealCorrector {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (V_f : Submodule ℝ V) [CompleteSpace V_f] {w : V} {φ : V_f}
    (hφ : ∀ z ∈ V_f, a (φ : V) z = a w z) :
    φ = idealCorrector h_a V_f w := by
  rw [idealCorrector_def]
  exact (h_a.restrictSubmodule V_f).eq_solutionOfFunctional fun z ↦ hφ z.1 z.2

/-- Sign bridge between `FiniteElement.idealCorrector` and
`FiniteElement.fineScaleCorrector` on `V_f = fineScaleSubmodule ι hι V_h`. -/
theorem idealCorrector_fineScaleSubmodule_eq_neg [CompleteSpace V] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)] (w : V) :
    idealCorrector h_a (fineScaleSubmodule ι hι V_h) w =
      -fineScaleCorrector h_a ι hι V_h w := by
  refine (eq_idealCorrector h_a (fineScaleSubmodule ι hι V_h) fun z hz ↦ ?_).symm
  rw [Submodule.coe_neg, map_neg, neg_apply,
    apply_fineScaleCorrector_eq h_a ι hι V_h w hz, neg_neg]

/-- Fine-scale `a`-orthogonality `a ((I - Q) w) z = 0` for all `z ∈ V_f`. -/
theorem apply_sub_idealCorrector_eq_zero {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (V_f : Submodule ℝ V) [CompleteSpace V_f] (w : V) {z : V} (hz : z ∈ V_f) :
    a (w - (idealCorrector h_a V_f w : V)) z = 0 := by
  rw [map_sub, sub_apply, apply_idealCorrector_eq h_a V_f w hz, sub_self]

/-- Energy Pythagoras identity `‖w‖_a^2 = ‖w - Q w‖_a^2 + ‖Q w‖_a^2` for symmetric `a`. -/
theorem sq_energyNorm_eq_sub_add_idealCorrector {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (hsym : ∀ x y : V, a x y = a y x) (V_f : Submodule ℝ V) [CompleteSpace V_f] (w : V) :
    energyNorm a w ^ 2 =
      energyNorm a (w - (idealCorrector h_a V_f w : V)) ^ 2 +
        energyNorm a (idealCorrector h_a V_f w : V) ^ 2 := by
  have hpsd : ∀ x, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  rw [sq_energyNorm hpsd, sq_energyNorm hpsd, sq_energyNorm hpsd]
  have horth : a (w - (idealCorrector h_a V_f w : V)) (idealCorrector h_a V_f w : V) = 0 :=
    apply_sub_idealCorrector_eq_zero h_a V_f w (idealCorrector h_a V_f w).2
  have horth' : a (idealCorrector h_a V_f w : V) (w - (idealCorrector h_a V_f w : V)) = 0 := by
    rw [hsym, horth]
  have hw : w = (w - (idealCorrector h_a V_f w : V)) + (idealCorrector h_a V_f w : V) :=
    (sub_add_cancel _ _).symm
  conv_lhs => rw [hw]
  simp only [map_add, add_apply, horth, horth', add_zero, zero_add]

/-- Energy non-expansiveness `‖Q w‖_a ≤ ‖w‖_a` for symmetric coercive `a`. -/
theorem energyNorm_idealCorrector_le {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (hsym : ∀ x y : V, a x y = a y x) (V_f : Submodule ℝ V) [CompleteSpace V_f] (w : V) :
    energyNorm a (idealCorrector h_a V_f w : V) ≤ energyNorm a w := by
  have hsq := sq_energyNorm_eq_sub_add_idealCorrector h_a hsym V_f w
  have hle : energyNorm a (idealCorrector h_a V_f w : V) ^ 2 ≤ energyNorm a w ^ 2 := by
    nlinarith [sq_nonneg (energyNorm a (w - (idealCorrector h_a V_f w : V)))]
  have hsqrt := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq (energyNorm_nonneg _ _), Real.sqrt_sq (energyNorm_nonneg _ _)] at hsqrt

/-- The elementwise localized fine-scale corrector `Q_{ℓ,T} : V →L[ℝ] W_loc t`, solving
`a (Q_{ℓ,T} w) z = a_loc t w z` for all `z ∈ W_loc t`. -/
def localCorrector {ι_T : Type w} {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (t : ι_T) : V →L[ℝ] W_loc t :=
  (h_a.restrictSubmodule (W_loc t)).solutionOfFunctional.comp
    (((ContinuousLinearMap.compL ℝ (W_loc t) V ℝ).flip (W_loc t).subtypeL).comp (a_loc t))

/-- Definitional unfolding of `FiniteElement.localCorrector`. -/
theorem localCorrector_def {ι_T : Type w} {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (t : ι_T) (w : V) :
    localCorrector h_a W_loc a_loc t w =
      (h_a.restrictSubmodule (W_loc t)).solutionOfFunctional
        ((a_loc t w).comp (W_loc t).subtypeL) := by
  rfl

/-- Variational characterization of `localCorrector`: `a (Q_{ℓ,T} w) z = a_loc t w z`
for all `z ∈ W_loc t`. -/
@[simp]
theorem apply_localCorrector_eq {ι_T : Type w} {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (t : ι_T) (w : V) {z : V} (hz : z ∈ W_loc t) :
    a (localCorrector h_a W_loc a_loc t w : V) z = a_loc t w z := by
  rw [localCorrector_def]
  have h := (h_a.restrictSubmodule (W_loc t)).apply_solutionOfFunctional_eq
    ((a_loc t w).comp (W_loc t).subtypeL) ⟨z, hz⟩
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.comp_apply] using h

/-- Uniqueness of `localCorrector`. -/
theorem eq_localCorrector {ι_T : Type w} {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (t : ι_T) {w : V} {φ : W_loc t}
    (hφ : ∀ z ∈ W_loc t, a (φ : V) z = a_loc t w z) :
    φ = localCorrector h_a W_loc a_loc t w := by
  rw [localCorrector_def]
  exact (h_a.restrictSubmodule (W_loc t)).eq_solutionOfFunctional fun z ↦ hφ z.1 z.2

/-- Total localized corrector `Q_ℓ = ∑ t, Q_{ℓ,t} : V →L[ℝ] V`. -/
def sumLocalCorrector {ι_T : Type w} [Fintype ι_T] {a : V →L[ℝ] V →L[ℝ] ℝ}
    (h_a : IsCoercive a) (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] V :=
  ∑ t : ι_T, (W_loc t).subtypeL.comp (localCorrector h_a W_loc a_loc t)

/-- Definitional unfolding of `FiniteElement.sumLocalCorrector`. -/
theorem sumLocalCorrector_def {ι_T : Type w} [Fintype ι_T] {a : V →L[ℝ] V →L[ℝ] ℝ}
    (h_a : IsCoercive a) (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) :
    sumLocalCorrector h_a W_loc a_loc =
      ∑ t : ι_T, (W_loc t).subtypeL.comp (localCorrector h_a W_loc a_loc t) := by
  rfl

/-- Pointwise evaluation of `FiniteElement.sumLocalCorrector`. -/
@[simp]
theorem sumLocalCorrector_apply {ι_T : Type w} [Fintype ι_T] {a : V →L[ℝ] V →L[ℝ] ℝ}
    (h_a : IsCoercive a) (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (w : V) :
    sumLocalCorrector h_a W_loc a_loc w =
      ∑ t : ι_T, (localCorrector h_a W_loc a_loc t w : V) := by
  simp [sumLocalCorrector_def]

/-- When all patch spaces `W_loc t` lie in `V_f`, `sumLocalCorrector w` lies in `V_f`. -/
theorem sumLocalCorrector_mem {ι_T : Type w} [Fintype ι_T] {a : V →L[ℝ] V →L[ℝ] ℝ}
    (h_a : IsCoercive a) {V_f : Submodule ℝ V} {W_loc : ι_T → Submodule ℝ V}
    [∀ t, CompleteSpace (W_loc t)] (hsub : ∀ t, W_loc t ≤ V_f)
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) (w : V) :
    sumLocalCorrector h_a W_loc a_loc w ∈ V_f := by
  rw [sumLocalCorrector_apply]
  exact Submodule.sum_mem V_f fun t _ ↦ hsub t (localCorrector h_a W_loc a_loc t w).2

/-- **Local-energy `ℓ²` stability of localized correctors**: if local bilinear forms `a_loc t`
are symmetric positive semidefinite and sum to `a`, then
`∑ t, energyNorm a (localCorrector h_a W_loc a_loc t w) ^ 2 ≤ energyNorm a w ^ 2`. -/
theorem sum_energyNorm_localCorrector_sq_le {ι_T : Type w} [Fintype ι_T]
    {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a) (W_loc : ι_T → Submodule ℝ V)
    [∀ t, CompleteSpace (W_loc t)] (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum : ∀ u v : V, ∑ t : ι_T, a_loc t u v = a u v)
    (hsym : ∀ t : ι_T, ∀ u v : V, a_loc t u v = a_loc t v u)
    (hpsd : ∀ t : ι_T, ∀ u : V, 0 ≤ a_loc t u u) (w : V) :
    ∑ t : ι_T, energyNorm a (localCorrector h_a W_loc a_loc t w : V) ^ 2 ≤
      energyNorm a w ^ 2 := by
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  set q : ι_T → V := fun t ↦ (localCorrector h_a W_loc a_loc t w : V)
  have hterm : ∀ t : ι_T, energyNorm a (q t) ^ 2 ≤
      energyNorm (a_loc t) w * energyNorm a (q t) := by
    intro t
    rw [sq_energyNorm hapsd]
    have heq : a (q t) (q t) = a_loc t w (q t) :=
      apply_localCorrector_eq h_a W_loc a_loc t w (localCorrector h_a W_loc a_loc t w).2
    rw [heq]
    have hcs := (le_abs_self _).trans (abs_apply_le_energyNorm_mul (hsym t) (hpsd t) w (q t))
    have hle_a : a_loc t (q t) (q t) ≤ a (q t) (q t) := by
      rw [← hsum (q t) (q t)]
      exact Finset.single_le_sum (fun s _ ↦ hpsd s (q t)) (Finset.mem_univ t)
    have hsqrt_le : energyNorm (a_loc t) (q t) ≤ energyNorm a (q t) :=
      Real.sqrt_le_sqrt hle_a
    exact hcs.trans (mul_le_mul_of_nonneg_left hsqrt_le (energyNorm_nonneg _ _))
  set S : ℝ := ∑ t : ι_T, energyNorm a (q t) ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun t _ ↦ sq_nonneg _
  have hbound : S ≤ energyNorm a w * Real.sqrt S := by
    have hsum_le : S ≤ ∑ t : ι_T, energyNorm (a_loc t) w * energyNorm a (q t) :=
      Finset.sum_le_sum fun t _ ↦ hterm t
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι_T)
      (fun t ↦ energyNorm (a_loc t) w) (fun t ↦ energyNorm a (q t))
    have hloc_sum : ∑ t : ι_T, energyNorm (a_loc t) w ^ 2 = energyNorm a w ^ 2 := by
      have heq1 : ∑ t : ι_T, energyNorm (a_loc t) w ^ 2 = ∑ t : ι_T, a_loc t w w :=
        Finset.sum_congr rfl fun t _ ↦ sq_energyNorm (hpsd t) w
      rw [heq1, hsum w w, sq_energyNorm hapsd]
    rw [hloc_sum] at hcs
    have hsum_nonneg : 0 ≤ ∑ t : ι_T, energyNorm (a_loc t) w * energyNorm a (q t) :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (energyNorm_nonneg _ _) (energyNorm_nonneg _ _)
    have hsqrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq hsum_nonneg, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (energyNorm_nonneg _ _)] at hsqrt
    exact hsum_le.trans hsqrt
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · rw [← hS0]
    exact sq_nonneg _
  · have hdiv : Real.sqrt S ≤ energyNorm a w := by
      have hsqS : S = Real.sqrt S * Real.sqrt S := (Real.mul_self_sqrt hS_nonneg).symm
      conv_lhs at hbound => rw [hsqS]
      exact le_of_mul_le_mul_right hbound (Real.sqrt_pos.mpr hSpos)
    have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg S) hdiv 2
    rwa [Real.sq_sqrt hS_nonneg] at hsq2

/-- **Exponential decay of localized fine-scale correctors**: iterating Widman hole-filling
(`FiniteElement.annular_energy_contraction_of_cutoff`) over `3`-layer rings yields explicit
geometric decay `energyNorm a (φ_i - φ_{i,k}) ≤ C * θ ^ k * E_compl i 1 φ_i` with `0 < θ < 1`
for all oversampling radii `k ≥ 4`. -/
theorem exponential_corrector_decay_of_cutoff [CompleteSpace V]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (hι : Function.Injective ι)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] [CompleteSpace (V_h.map ι.toLinearMap)]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha_coer : IsCoercive a)
    {ι_idx : Type*} (ψ : ι_idx → V_h)
    (W_patch : ι_idx → ℕ → Submodule ℝ V)
    (E_compl : ι_idx → ℕ → V → ℝ)
    {C_stab C_cut : ℝ}
    (hcut : LocalFineScaleCutoffHypothesis ι hι V_h a ha_coer ψ W_patch E_compl C_stab C_cut)
    (hnonneg : ∀ i m v, 0 ≤ E_compl i m v)
    (hanti : ∀ i m v, E_compl i (m + 3) v ≤ E_compl i (m + 1) v)
    (hdec : ∀ i m v, E_compl i (m + 1) v ≤ E_compl i m v) :
    ∃ (C θ : ℝ), 0 < C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (i : ι_idx) (k : ℕ), 4 ≤ k →
        ∀ (φ_ik : V), φ_ik ∈ fineScaleSubmodule ι hι V_h ⊓ W_patch i k →
          (∀ w ∈ fineScaleSubmodule ι hι V_h ⊓ W_patch i k, a φ_ik w = -a (ψ i : V) w) →
          let φ_i : V := (fineScaleCorrector ha_coer ι hι V_h (ψ i) : V)
          energyNorm a (φ_i - φ_ik) ≤ C * θ ^ k * E_compl i 1 φ_i := by
  obtain ⟨hCstab_pos, hCcut_pos, _, htrunc⟩ :=
    (localFineScaleCutoffHypothesis_iff ι hι V_h a ha_coer ψ W_patch E_compl C_stab C_cut).mp
      hcut
  let ρ : ℝ := C_stab / (1 + C_stab)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let θ : ℝ := ρ ^ (1 / 6 : ℝ)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hρ_pos _
  have hθ_lt1 : θ < 1 := Real.rpow_lt_one hρ_pos.le hρ_lt1 (by norm_num)
  have hθ_sq : θ ^ 6 = ρ := by
    dsimp [θ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    norm_num
  have hanti_step : ∀ (i : ι_idx) (a b : ℕ) (v : V),
      a ≤ b → E_compl i b v ≤ E_compl i a v := by
    intro i a b v hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact (hdec i m v).trans ih
  have hstep : ∀ (i : ι_idx) (n : ℕ),
      let φ_i : V := (fineScaleCorrector ha_coer ι hι V_h (ψ i) : V)
      E_compl i (3 * n + 1) φ_i ^ 2 ≤ ρ ^ n * E_compl i 1 φ_i ^ 2 := by
    intro i n
    dsimp only
    induction n with
    | zero => simp
    | @succ n ih =>
      have hm : 1 ≤ 3 * n + 1 := by omega
      have h1 := annular_energy_contraction_of_cutoff ι hι V_h a ha_coer ψ W_patch E_compl
        hcut hnonneg hanti i (3 * n + 1) hm
      set φ_i : V := (fineScaleCorrector ha_coer ι hι V_h (ψ i) : V)
      have h1' : E_compl i ((3 * n + 1) + 3) φ_i ^ 2 ≤ ρ * E_compl i (3 * n + 1) φ_i ^ 2 := h1
      have hadd : 3 * (n + 1) + 1 = (3 * n + 1) + 3 := by ring
      rw [hadd]
      conv_rhs => rw [pow_succ', mul_assoc]
      exact h1'.trans (mul_le_mul_of_nonneg_left ih hρ_pos.le)
  have hsqrt_pow : ∀ m : ℕ, Real.sqrt (ρ ^ m) = Real.sqrt ρ ^ m := by
    intro m
    induction m with
    | zero => simp
    | @succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hρ_pos.le m), ih, pow_succ]
  refine ⟨C_cut / θ ^ 5, θ, by positivity, hθ_pos, hθ_lt1, ?_⟩
  intro i k hk φ_ik hmem hvar
  dsimp only
  set φ_i : V := (fineScaleCorrector ha_coer ι hι V_h (ψ i) : V)
  have htrunc_k := htrunc i k hk φ_ik hmem hvar
  let n : ℕ := (k - 3) / 3
  have hn_le : 3 * n + 1 ≤ k - 2 := by omega
  have hk_le_5 : k - 5 ≤ 3 * n := by omega
  have hE_mono : E_compl i (k - 2) φ_i ≤ E_compl i (3 * n + 1) φ_i :=
    hanti_step i (3 * n + 1) (k - 2) φ_i hn_le
  have hsq_n := hstep i n
  have hE_sqrt : E_compl i (3 * n + 1) φ_i ≤ Real.sqrt ρ ^ n * E_compl i 1 φ_i := by
    have hs := Real.sqrt_le_sqrt hsq_n
    rw [Real.sqrt_sq (hnonneg i _ φ_i), Real.sqrt_mul (pow_nonneg hρ_pos.le n),
      Real.sqrt_sq (hnonneg i 1 φ_i), hsqrt_pow] at hs
    exact hs
  have hsqrt_ρ : Real.sqrt ρ = θ ^ 3 := by
    rw [← hθ_sq]
    have hpos : 0 ≤ θ ^ 3 := pow_nonneg hθ_pos.le 3
    have h6 : θ ^ 6 = (θ ^ 3) ^ 2 := by ring
    rw [h6, Real.sqrt_sq hpos]
  rw [hsqrt_ρ, ← pow_mul] at hE_sqrt
  have hpow_mono : θ ^ (3 * n) ≤ θ ^ (k - 5) :=
    pow_le_pow_of_le_one hθ_pos.le hθ_lt1.le hk_le_5
  have hE_k5 : E_compl i (k - 2) φ_i ≤ θ ^ (k - 5) * E_compl i 1 φ_i := by
    have h1 := hE_mono.trans hE_sqrt
    exact h1.trans (mul_le_mul_of_nonneg_right hpow_mono (hnonneg i 1 φ_i))
  have hk_le_add : k ≤ (k - 5) + 5 := by omega
  have hpow_k : C_cut * θ ^ (k - 5) ≤ (C_cut / θ ^ 5) * θ ^ k := by
    have hpow_le : θ ^ ((k - 5) + 5) ≤ θ ^ k :=
      pow_le_pow_of_le_one hθ_pos.le hθ_lt1.le hk_le_add
    have hden : (0 : ℝ) < θ ^ 5 := pow_pos hθ_pos 5
    have hdiv_le : θ ^ (k - 5) ≤ θ ^ k / θ ^ 5 := by
      rw [le_div_iff₀ hden, ← pow_add]
      exact hpow_le
    calc C_cut * θ ^ (k - 5)
        ≤ C_cut * (θ ^ k / θ ^ 5) := mul_le_mul_of_nonneg_left hdiv_le hCcut_pos.le
      _ = (C_cut / θ ^ 5) * θ ^ k := by ring
  rw [energyNorm_def]
  calc Real.sqrt (a (φ_i - φ_ik) (φ_i - φ_ik))
      ≤ C_cut * E_compl i (k - 2) φ_i := htrunc_k
    _ ≤ C_cut * (θ ^ (k - 5) * E_compl i 1 φ_i) := mul_le_mul_of_nonneg_left hE_k5 hCcut_pos.le
    _ = (C_cut * θ ^ (k - 5)) * E_compl i 1 φ_i := by ring
    _ ≤ ((C_cut / θ ^ 5) * θ ^ k) * E_compl i 1 φ_i :=
        mul_le_mul_of_nonneg_right hpow_k (hnonneg i 1 φ_i)

end IdealAndLocalCorrectors

section NonVacuityWitness

private def witnessProj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) 0

private def witnessProj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) 1

private def witnessBilin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  witnessProj0.smulRight witnessProj0 +
    (2 : ℝ) • witnessProj1.smulRight witnessProj1 +
    witnessProj0.smulRight witnessProj1 +
    witnessProj1.smulRight witnessProj0

private theorem witnessBilin_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    witnessBilin u v = u 0 * v 0 + 2 * (u 1 * v 1) + u 0 * v 1 + u 1 * v 0 := by
  simp only [witnessBilin, witnessProj0, witnessProj1, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul]

private theorem witnessBilin_symm (u v : EuclideanSpace ℝ (Fin 2)) :
    witnessBilin u v = witnessBilin v u := by
  rw [witnessBilin_apply, witnessBilin_apply]
  ring

private theorem witnessBilin_isCoercive : IsCoercive witnessBilin := by
  refine ⟨1 / 3, by norm_num, fun u ↦ ?_⟩
  rw [witnessBilin_apply, mul_assoc, ← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (2 * u 0 + 3 * u 1), sq_nonneg (u 1)]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: there exist a symmetric coercive bilinear
form `a`, coarse vector `e₀`, and fine subspace `V_f = span{e₁}` such that the localized
corrector `localCorrector` equals `idealCorrector` (`(1 / 2) e₁ ≠ 0` on `e₀`), and satisfies
energy non-expansiveness. -/
theorem exists_twoScaleLOD_witness :
    ∃ (a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (h_a : IsCoercive a)
      (V_f : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : CompleteSpace V_f)
      (w : EuclideanSpace ℝ (Fin 2)),
      (idealCorrector h_a V_f w : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      sumLocalCorrector h_a (fun _ : Unit ↦ V_f) (fun _ ↦ a) w =
        (idealCorrector h_a V_f w : EuclideanSpace ℝ (Fin 2)) ∧
      energyNorm a (idealCorrector h_a V_f w : EuclideanSpace ℝ (Fin 2)) ≤ energyNorm a w := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let V_f : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e1}
  have hcomp : CompleteSpace V_f := by
    have : FiniteDimensional ℝ V_f := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton e1)
    exact FiniteDimensional.completeSpace ℝ _
  refine ⟨witnessBilin, witnessBilin_isCoercive, V_f, hcomp, e0, ?_, ?_, ?_⟩
  · intro hz
    have h1 := apply_idealCorrector_eq witnessBilin_isCoercive V_f e0
      (Submodule.subset_span (Set.mem_singleton e1))
    rw [hz, map_zero, zero_apply, witnessBilin_apply] at h1
    have he00 : e0 0 = 1 := by simp [e0]
    have he01 : e0 1 = 0 := by simp [e0]
    have he10 : e1 0 = 0 := by simp [e1]
    have he11 : e1 1 = 1 := by simp [e1]
    rw [he00, he01, he10, he11] at h1
    norm_num at h1
  · rw [sumLocalCorrector_apply, Finset.univ_unique, Finset.sum_singleton]
    rfl
  · exact energyNorm_idealCorrector_le witnessBilin_isCoercive witnessBilin_symm V_f e0

end NonVacuityWitness

end FiniteElement

end

end

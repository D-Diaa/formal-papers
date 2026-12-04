module

public import PaperLib.Dynamics.Billiard.LazutkinTwistGlobal
import PaperLib.Dynamics.Billiard.LazutkinMap
import PaperLib.Dynamics.Hamiltonian.TwistMap.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reduction of Billiard Whispering-Gallery Caustics to Global Exact Twist Maps

This module completes the rigorous reduction from Lazutkin's whispering-gallery caustic theorem
to Moser's differentiable twist theorem for global exact monotone twist maps:

- **Irrational rotation density** (`dense_irrational_orbit_mod_two_pi`): a continuous `2π`-periodic
  function vanishing along a forward irrational rotation orbit `{x₀ + 2π k Ω : k ∈ ℕ}` vanishes
  identically on `ℝ`.
- **Birkhoff slope bound** (`birkhoff_slope_bound_of_invariantCurve`): every `C¹` invariant
  rotational graph `y = u(ξ)` in `ℝ × (1, 4)` of a `C²` exact monotone twist map `C¹`-close to
  `(x + 2π √y, y)` satisfies `|u'(ξ)| ≤ 3`.
- **Single-step `T_δ`-invariance and Kronecker commutation**
  (`invariant_under_single_step_of_exact`):
  any irrational invariant rotational curve `(u, ψ)` of rotation number `Ω` for the global exact
  twist extension `F_glob` (which equals `T_δ^[N]` on `ℝ × (31/32, 129/32)`) is invariant under
  the single rescaled Lazutkin step `T_δ` with exact conjugacy
  `T_δ (ψ t, u (ψ t)) = (ψ (t + 2π (Ω / N)), u (ψ (t + 2π (Ω / N))))`.
- **Main reduction theorem**
  (`PaperLib.Dynamics.Billiard.exists_global_twist_reduction_of_billiard`):
  given a strictly convex `C^∞` planar billiard curve `γ` of period `L > 0` and any `ε > 0`,
  produces a global `C^∞` twist profile `α_sqrt` (agreeing with `2π √y` on `[1/2, 5]`, with
  `1 / 4 ≤ deriv α_sqrt`) such that for every `C^{333}` perturbation tolerance `ε₀ > 0`, there
  exist an integer `N ≥ 1` and a global `C^∞` exact monotone twist map `(F_glob, S_glob)` within
  `ε₀` of `(x + α_sqrt y, y)` in `C^{333}` on `ℝ × [1, 4]` for which every irrational invariant
  rotational curve `(u, ψ)` of `F_glob` in `ℝ × (1, 4)` with rotation number `Ω ∈ [3/2, 7/4]`
  pulls back to a `C¹` whispering-gallery caustic `(u_b, ψ_b)` of `γ` with rotation number `Ω / N`
  and grazing angles `u_b(s) < ε`.

## References

- V. F. Lazutkin, *The existence of caustics for a billiard problem in a convex domain*,
  *Izv. Akad. Nauk SSSR Ser. Mat.* 37 (1973), 186–216; English transl. *Math. USSR-Izv.* 7 (1973),
  185–214, §§1–4.
- J. Moser, *On invariant curves of area-preserving mappings of an annulus*, *Nachr. Akad. Wiss.
  Göttingen Math.-Phys. Kl. II* (1962), 1–20.
-/

public section

namespace PaperLib.Dynamics.Billiard

open Filter Function MeasureTheory Set Topology

/-! ### Periodicity, surjectivity, and irrational rotation density -/

/-- Integer-periodicity of a `2π`-periodic function on `ℝ`. -/
private lemma periodic_two_pi_int {f : ℝ → ℝ} (hf : ∀ x : ℝ, f (x + 2 * Real.pi) = f x)
    (m : ℤ) (x : ℝ) : f (x + (m : ℝ) * (2 * Real.pi)) = f x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have harg : x + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (x + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [harg, hf, ih]
  | pred n ih =>
    have harg : (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
        x + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have h1 := hf (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    rw [harg, ih] at h1
    exact h1.symm

/-- Integer-equivariance of a `2π`-equivariant function `ψ (x + 2π) = ψ x + 2π`. -/
private lemma equivariant_two_pi_int {ψ : ℝ → ℝ}
    (hψ : ∀ x : ℝ, ψ (x + 2 * Real.pi) = ψ x + 2 * Real.pi) (m : ℤ) (x : ℝ) :
    ψ (x + (m : ℝ) * (2 * Real.pi)) = ψ x + (m : ℝ) * (2 * Real.pi) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have harg : x + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (x + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [harg, hψ, ih]
    push_cast; ring
  | pred n ih =>
    have harg : (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
        x + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have h1 := hψ (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    rw [harg, ih] at h1
    push_cast at h1 ⊢; linarith

/-- Every continuous `2π`-equivariant strictly increasing lift `ψ : ℝ → ℝ` is surjective and
admits a continuous `2π`-equivariant strictly increasing two-sided inverse. -/
private lemma exists_inv_of_equivariant_strictMono {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_mono : StrictMono ψ)
    (hψ_per : ∀ x : ℝ, ψ (x + 2 * Real.pi) = ψ x + 2 * Real.pi) :
    ∃ ψ_inv : ℝ → ℝ,
      Continuous ψ_inv ∧ StrictMono ψ_inv ∧
      (∀ t : ℝ, ψ_inv (ψ t) = t) ∧
      (∀ x : ℝ, ψ (ψ_inv x) = x) ∧
      (∀ x : ℝ, ψ_inv (x + 2 * Real.pi) = ψ_inv x + 2 * Real.pi) := by
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨M, hM⟩ := exists_nat_gt ((|y - ψ 0| + 1) / (2 * Real.pi))
    have hM_mul : |y - ψ 0| + 1 < (M : ℝ) * (2 * Real.pi) :=
      (div_lt_iff₀ Real.two_pi_pos).mp hM
    have habs : -((M : ℝ) * (2 * Real.pi)) < y - ψ 0 ∧ y - ψ 0 < (M : ℝ) * (2 * Real.pi) :=
      abs_lt.mp (by linarith)
    have hlo : ψ (-(M : ℝ) * (2 * Real.pi)) ≤ y := by
      have h1 := equivariant_two_pi_int hψ_per (-(M : ℤ)) 0
      simp only [zero_add, Int.cast_neg, Int.cast_natCast, neg_mul] at h1
      rw [neg_mul, h1]; linarith [habs.1]
    have hhi : y ≤ ψ ((M : ℝ) * (2 * Real.pi)) := by
      have h1 := equivariant_two_pi_int hψ_per (M : ℤ) 0
      simp only [zero_add, Int.cast_natCast] at h1
      rw [h1]; linarith [habs.2]
    have hle : -(M : ℝ) * (2 * Real.pi) ≤ (M : ℝ) * (2 * Real.pi) := by
      have : 0 ≤ (M : ℝ) * (2 * Real.pi) := by positivity
      linarith
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hle hψ_cont.continuousOn ⟨hlo, hhi⟩
    exact ⟨t, ht⟩
  let eqv : ℝ ≃ ℝ := Equiv.ofBijective ψ ⟨hψ_mono.injective, hsurj⟩
  let oiso : ℝ ≃o ℝ :=
    { toEquiv := eqv
      map_rel_iff' := fun {a b} ↦ hψ_mono.le_iff_le }
  refine ⟨oiso.symm, oiso.symm.continuous, oiso.symm.strictMono,
    fun t ↦ oiso.symm_apply_apply t, fun x ↦ oiso.apply_symm_apply x, fun x ↦ ?_⟩
  apply hψ_mono.injective
  have h1 : ψ (oiso.symm (x + 2 * Real.pi)) = x + 2 * Real.pi := oiso.apply_symm_apply _
  have h0 : ψ (oiso.symm x) = x := oiso.apply_symm_apply x
  have h2 : ψ (oiso.symm x + 2 * Real.pi) = x + 2 * Real.pi := by
    rw [hψ_per, h0]
  exact h1.trans h2.symm

/-- **Irrational rotation density modulo `2π`.** If `Ω` is irrational and `f : ℝ → ℝ` is continuous
and `2π`-periodic with `f (x₀ + k * (2π Ω)) = 0` for all `k : ℕ`, then `f = 0` everywhere. -/
private lemma dense_irrational_orbit_mod_two_pi {Ω x₀ : ℝ} (hΩ : Irrational Ω)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : ∀ x : ℝ, f (x + 2 * Real.pi) = f x)
    (hzero : ∀ k : ℕ, f (x₀ + (k : ℝ) * (2 * Real.pi * Ω)) = 0) :
    ∀ x : ℝ, f x = 0 := by
  -- First prove: for every `x` and `ε > 0`, `∃ k : ℕ, ∃ m : ℤ, |(x₀ + k*2πΩ + m*2π) - x| < ε`.
  have happrox : ∀ (x ε : ℝ), 0 < ε →
      ∃ (k : ℕ) (m : ℤ),
        |(x₀ + (k : ℝ) * (2 * Real.pi * Ω) + (m : ℝ) * (2 * Real.pi)) - x| < ε := by
    intro x ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / ε)
    have hM_pos : 0 < M := by
      have hpos : (0 : ℝ) < 2 * Real.pi / ε := div_pos Real.two_pi_pos hε
      exact_mod_cast hpos.trans hM
    have hM_lt : 2 * Real.pi / (M : ℝ) < ε := by
      have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      rw [div_lt_iff₀ hMr]
      have := (div_lt_iff₀ hε).mp hM
      linarith
    -- Pigeonhole on `k ↦ ⌊M * fract (k * Ω)⌋₊ : Fin (M + 1) → Fin M`.
    let bin : Fin (M + 1) → Fin M := fun k ↦
      ⟨⌊(M : ℝ) * Int.fract ((k.1 : ℝ) * Ω)⌋₊, by
        have hlt : (M : ℝ) * Int.fract ((k.1 : ℝ) * Ω) < (M : ℝ) := by
          have hfr : Int.fract ((k.1 : ℝ) * Ω) < 1 := Int.fract_lt_one _
          have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
          nlinarith
        exact Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _)) |>.mpr hlt⟩
    have hnot_inj : ¬ Function.Injective bin := by
      intro hinj
      have hle := Fintype.card_le_of_injective bin hinj
      simp only [Fintype.card_fin] at hle
      omega
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨k₁, k₂, hbin_eq, hne⟩ := hnot_inj
    have hord : ∃ a b : ℕ, a < b ∧
        ⌊(M : ℝ) * Int.fract ((a : ℝ) * Ω)⌋₊ = ⌊(M : ℝ) * Int.fract ((b : ℝ) * Ω)⌋₊ := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ⟨k₁.1, k₂.1, hlt, congrArg Fin.val hbin_eq⟩
      · exact ⟨k₂.1, k₁.1, hgt, (congrArg Fin.val hbin_eq).symm⟩
    obtain ⟨a, b, hab, hfl_eq⟩ := hord
    let d : ℕ := b - a
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hab
    let p : ℤ := ⌊(b : ℝ) * Ω⌋ - ⌊(a : ℝ) * Ω⌋
    let r : ℝ := (d : ℝ) * Ω - (p : ℝ)
    have hr_eq : r = Int.fract ((b : ℝ) * Ω) - Int.fract ((a : ℝ) * Ω) := by
      have hba : (d : ℝ) = (b : ℝ) - (a : ℝ) := by
        dsimp only [d]; exact Nat.cast_sub hab.le
      dsimp only [r, p, Int.fract]
      rw [hba]; push_cast; ring
    have hr_abs_lt : |r| < 1 / (M : ℝ) := by
      have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      set q : ℕ := ⌊(M : ℝ) * Int.fract ((a : ℝ) * Ω)⌋₊
      have ha1 : (q : ℝ) ≤ (M : ℝ) * Int.fract ((a : ℝ) * Ω) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))
      have ha2 : (M : ℝ) * Int.fract ((a : ℝ) * Ω) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      have hb1 : (q : ℝ) ≤ (M : ℝ) * Int.fract ((b : ℝ) * Ω) := by
        rw [hfl_eq]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))
      have hb2 : (M : ℝ) * Int.fract ((b : ℝ) * Ω) < (q : ℝ) + 1 := by
        rw [hfl_eq]; exact Nat.lt_floor_add_one _
      have hMabs : (M : ℝ) * |r| < 1 := by
        rw [hr_eq, ← abs_of_pos hMr, ← abs_mul, mul_sub]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [lt_div_iff₀ hMr]; linarith
    have hr_ne : r ≠ 0 := by
      intro hr0
      have hrat : Ω = ((p : ℚ) / (d : ℚ) : ℝ) := by
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        push_cast
        rw [eq_div_iff hd_ne]
        dsimp only [r] at hr0; linarith
      exact hΩ ⟨(p : ℚ) / (d : ℚ), by push_cast; exact hrat.symm⟩
    -- Step from `t₀ := fract (x₀ / 2π)` to `t := fract (x / 2π)` using `n : ℕ` multiples of `r`.
    let t₀ : ℝ := Int.fract (x₀ / (2 * Real.pi))
    let t : ℝ := Int.fract (x / (2 * Real.pi))
    have ht₀_0 : 0 ≤ t₀ := Int.fract_nonneg _
    have ht₀_1 : t₀ < 1 := Int.fract_lt_one _
    have ht_0 : 0 ≤ t := Int.fract_nonneg _
    have ht_1 : t < 1 := Int.fract_lt_one _
    have hstep : ∃ (n : ℕ) (s : ℤ), |(t₀ + (n : ℝ) * r + (s : ℝ)) - t| < 1 / (M : ℝ) := by
      rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
      · have hpos : 0 < -r := neg_pos.mpr hr_neg
        let n : ℕ := ⌊(t₀ + 1 - t) / (-r)⌋₊
        have hnum_nn : 0 ≤ (t₀ + 1 - t) / (-r) := div_nonneg (by linarith) hpos.le
        have h1 : (n : ℝ) * (-r) ≤ t₀ + 1 - t :=
          (le_div_iff₀ hpos).mp (Nat.floor_le hnum_nn)
        have h2 : t₀ + 1 - t < ((n : ℝ) + 1) * (-r) :=
          (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
        refine ⟨n, 1, ?_⟩
        have habs_r : -r = |r| := (abs_of_neg hr_neg).symm
        have hdiff : |(t₀ + (n : ℝ) * r + ((1 : ℤ) : ℝ)) - t| < |r| := by
          push_cast
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        exact hdiff.trans hr_abs_lt
      · let n : ℕ := ⌊(t + 1 - t₀) / r⌋₊
        have hnum_nn : 0 ≤ (t + 1 - t₀) / r := div_nonneg (by linarith) hr_pos.le
        have h1 : (n : ℝ) * r ≤ t + 1 - t₀ :=
          (le_div_iff₀ hr_pos).mp (Nat.floor_le hnum_nn)
        have h2 : t + 1 - t₀ < ((n : ℝ) + 1) * r :=
          (div_lt_iff₀ hr_pos).mp (Nat.lt_floor_add_one _)
        refine ⟨n, -1, ?_⟩
        have habs_r : r = |r| := (abs_of_pos hr_pos).symm
        have hdiff : |(t₀ + (n : ℝ) * r + ((-1 : ℤ) : ℝ)) - t| < |r| := by
          push_cast
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        exact hdiff.trans hr_abs_lt
    obtain ⟨n, s, hn⟩ := hstep
    let m : ℤ := -(n : ℤ) * p + s - ⌊x₀ / (2 * Real.pi)⌋ + ⌊x / (2 * Real.pi)⌋
    refine ⟨n * d, m, ?_⟩
    have hmul_eq : (x₀ + ((n * d : ℕ) : ℝ) * (2 * Real.pi * Ω) + (m : ℝ) * (2 * Real.pi)) - x =
        2 * Real.pi * ((t₀ + (n : ℝ) * r + (s : ℝ)) - t) := by
      have hx₀ : x₀ = 2 * Real.pi * (t₀ + (⌊x₀ / (2 * Real.pi)⌋ : ℝ)) := by
        dsimp only [t₀, Int.fract]
        field_simp [Real.two_pi_pos.ne']; ring
      have hx : x = 2 * Real.pi * (t + (⌊x / (2 * Real.pi)⌋ : ℝ)) := by
        dsimp only [t, Int.fract]
        field_simp [Real.two_pi_pos.ne']; ring
      rw [hx₀, hx]
      dsimp only [m, r]
      push_cast; ring
    rw [hmul_eq, abs_mul, abs_of_pos Real.two_pi_pos]
    calc 2 * Real.pi * |(t₀ + (n : ℝ) * r + (s : ℝ)) - t|
        < 2 * Real.pi * (1 / (M : ℝ)) := mul_lt_mul_of_pos_left hn Real.two_pi_pos
      _ = 2 * Real.pi / (M : ℝ) := by ring
      _ < ε := hM_lt
  intro x
  by_contra hfx
  have hpos : 0 < |f x| := abs_pos.mpr hfx
  rw [Metric.continuous_iff] at hf_cont
  obtain ⟨δ, hδ, hclose⟩ := hf_cont x |f x| hpos
  obtain ⟨k, m, hkm⟩ := happrox x δ hδ
  have hf_val : f (x₀ + (k : ℝ) * (2 * Real.pi * Ω) + (m : ℝ) * (2 * Real.pi)) = 0 := by
    rw [periodic_two_pi_int hf_per m, hzero k]
  have hdist := hclose (x₀ + (k : ℝ) * (2 * Real.pi * Ω) + (m : ℝ) * (2 * Real.pi))
    (by simpa [Real.dist_eq] using hkm)
  rw [Real.dist_eq, hf_val, zero_sub, abs_neg] at hdist
  exact lt_irrefl _ hdist

/-! ### Birkhoff slope bound for invariant rotational graphs -/

/-- **Birkhoff slope bound.** If `F` is a `C²` exact monotone twist map whose derivative on
`ℝ × (1, 4)` is within `1 / 4` of the derivative of `(x + 2π √y, y)`, then every `C¹` invariant
rotational graph `(u, ψ)` of `F` inside `ℝ × (1, 4)` satisfies `|deriv u ξ| ≤ 3` everywhere. -/
private lemma birkhoff_slope_bound_of_invariantCurve
    {F : ℝ × ℝ → ℝ × ℝ} {S : ℝ × ℝ → ℝ} {Ω : ℝ} {u ψ : ℝ → ℝ}
    (hExact : _root_.Dynamics.IsExactMonotoneTwistMap F S (1 / 4))
    (hF_cd : ContDiff ℝ 2 F)
    (hF_c1 : ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 : ℝ) 4,
      ‖fderiv ℝ F z - fderiv ℝ (fun w : ℝ × ℝ ↦ (w.1 + 2 * Real.pi * √w.2, w.2)) z‖ ≤ 1 / 4)
    (hcurve : _root_.Dynamics.IsInvariantRotationalCurve F 1 4 Ω u ψ) :
    ∀ ξ : ℝ, |deriv u ξ| ≤ 3 := by
  have hS_cd : ContDiff ℝ 2 S := by
    have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
    rw [h2, contDiff_succ_iff_fderiv]
    refine ⟨hExact.contDiff_potential.differentiable one_ne_zero, by simp, ?_⟩
    have hfd_eq : fderiv ℝ S = fun z : ℝ × ℝ ↦
        (F z).2 • fderiv ℝ (Prod.fst ∘ F) z - z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      funext z
      apply ContinuousLinearMap.ext
      intro dz
      simpa [sub_apply, smul_apply, smul_eq_mul] using hExact.fderiv_potential_apply z dz
    rw [hfd_eq]
    have hF1_cd2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (Prod.fst ∘ F) := by
      simpa [h2] using contDiff_fst.comp hF_cd
    have hF1_fd : ContDiff ℝ 1 (fderiv ℝ (Prod.fst ∘ F)) :=
      (contDiff_succ_iff_fderiv.mp hF1_cd2).2.2
    exact ((contDiff_snd.comp (hF_cd.of_le (by simp))).smul hF1_fd).sub
      (contDiff_snd.smul contDiff_const)
  obtain ⟨ψ_inv, _, hψi_mono, hψi_left, hψi_right, _⟩ :=
    exists_inv_of_equivariant_strictMono hcurve.contDiff_conj.continuous
      hcurve.strictMono_conj hcurve.conj_add_two_pi
  let X : ℝ → ℝ := fun ξ ↦ (F (ξ, u ξ)).1
  have hF_conj_ξ : ∀ ξ : ℝ, F (ξ, u ξ) =
      (ψ (ψ_inv ξ + 2 * Real.pi * Ω), u (ψ (ψ_inv ξ + 2 * Real.pi * Ω))) := fun ξ ↦ by
    have h1 := hcurve.conjugacy (ψ_inv ξ)
    rwa [hψi_right ξ] at h1
  have hX_eq : ∀ ξ : ℝ, X ξ = ψ (ψ_inv ξ + 2 * Real.pi * Ω) := fun ξ ↦
    congrArg Prod.fst (hF_conj_ξ ξ)
  have hY_eq : ∀ ξ : ℝ, (F (ξ, u ξ)).2 = u (X ξ) := fun ξ ↦ by
    rw [hX_eq ξ]; exact congrArg Prod.snd (hF_conj_ξ ξ)
  have hX_mono : Monotone X := fun ξ₁ ξ₂ hle ↦ by
    rw [hX_eq ξ₁, hX_eq ξ₂]
    exact hcurve.strictMono_conj.monotone (by linarith [hψi_mono.monotone hle])
  have hX_surj : Function.Surjective X := fun η ↦
    ⟨ψ (ψ_inv η - 2 * Real.pi * Ω), by
      rw [hX_eq, hψi_left, sub_add_cancel, hψi_right]⟩
  have hF_diff : Differentiable ℝ F := hF_cd.differentiable two_ne_zero
  have hu_diff : Differentiable ℝ u := hcurve.contDiff_graph.differentiable one_ne_zero
  -- Pointwise bounds on `a = ∂₁ F₁`, `b = ∂₂ F₁`, `d = ∂₂ F₂` at `(ξ, u ξ)`.
  have hbounds : ∀ ξ : ℝ,
      let y := u ξ
      let a := deriv (fun x' ↦ (F (x', y)).1) ξ
      let b := deriv (fun y' ↦ (F (ξ, y')).1) y
      let c := deriv (fun x' ↦ (F (x', y)).2) ξ
      let d := deriv (fun y' ↦ (F (ξ, y')).2) y
      a ≤ 5 / 4 ∧ 1 ≤ b ∧ d ≤ 5 / 4 ∧ a * d - b * c = 1 ∧
      deriv X ξ = a + b * deriv u ξ ∧
      deriv u (X ξ) * deriv X ξ = c + d * deriv u ξ := by
    intro ξ
    set y : ℝ := u ξ
    have hy : y ∈ Set.Ioo (1 : ℝ) 4 := hcurve.graph_mem_Ioo ξ
    have hy_pos : 0 < y := by linarith [hy.1]
    have hF0_fd : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1 + 2 * Real.pi * √w.2, w.2))
        (((ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (Real.pi / √y) • (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (ξ, y) := by
      have hsq : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * √t) (Real.pi / √y) y := by
        have h1 := (Real.hasDerivAt_sqrt hy_pos.ne').const_mul (2 * Real.pi)
        refine h1.congr_deriv ?_
        field_simp [(Real.sqrt_pos.mpr hy_pos).ne']
      have hsq2 : HasFDerivAt (fun w : ℝ × ℝ ↦ 2 * Real.pi * √w.2)
          ((Real.pi / √y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, y) :=
        HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ ↦ 2 * Real.pi * √t)
          (ξ, y) hsq (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add hsq2).prodMk
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hc1 := hF_c1 (ξ, y) ⟨trivial, hy⟩
    rw [hF0_fd.fderiv] at hc1
    set D := fderiv ℝ F (ξ, y) -
      (((ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (Real.pi / √y) • (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hD10 : ‖D (1, 0)‖ ≤ 1 / 4 := by
      calc ‖D (1, 0)‖ ≤ ‖D‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm D _
        _ ≤ (1 / 4) * 1 := by
            have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by norm_num [Prod.norm_def]
            rw [h10]; exact mul_le_mul_of_nonneg_right hc1 zero_le_one
        _ = 1 / 4 := mul_one _
    have hD01 : ‖D (0, 1)‖ ≤ 1 / 4 := by
      calc ‖D (0, 1)‖ ≤ ‖D‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm D _
        _ ≤ (1 / 4) * 1 := by
            have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by norm_num [Prod.norm_def]
            rw [h01]; exact mul_le_mul_of_nonneg_right hc1 zero_le_one
        _ = 1 / 4 := mul_one _
    have hslice_l : HasDerivAt (fun x' : ℝ ↦ F (x', y)) (fderiv ℝ F (ξ, y) (1, 0)) ξ :=
      (hF_diff (ξ, y)).hasFDerivAt.comp_hasDerivAt ξ
        ((hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ y))
    have hslice_r : HasDerivAt (fun y' : ℝ ↦ F (ξ, y')) (fderiv ℝ F (ξ, y) (0, 1)) y :=
      (hF_diff (ξ, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y ξ).prodMk (hasDerivAt_id y))
    have ha_eq : deriv (fun x' ↦ (F (x', y)).1) ξ = (fderiv ℝ F (ξ, y) (1, 0)).1 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ hslice_l).deriv
    have hb_eq : deriv (fun y' ↦ (F (ξ, y')).1) y = (fderiv ℝ F (ξ, y) (0, 1)).1 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y hslice_r).deriv
    have hc_eq : deriv (fun x' ↦ (F (x', y)).2) ξ = (fderiv ℝ F (ξ, y) (1, 0)).2 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ hslice_l).deriv
    have hd_eq : deriv (fun y' ↦ (F (ξ, y')).2) y = (fderiv ℝ F (ξ, y) (0, 1)).2 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y hslice_r).deriv
    have ha_close : |deriv (fun x' ↦ (F (x', y)).1) ξ - 1| ≤ 1 / 4 := by
      have h1 : |(D (1, 0)).1| ≤ 1 / 4 := by
        simpa [Real.norm_eq_abs] using (norm_fst_le (D (1, 0))).trans hD10
      simpa [D, ha_eq] using h1
    have hb_close : |deriv (fun y' ↦ (F (ξ, y')).1) y - Real.pi / √y| ≤ 1 / 4 := by
      have h1 : |(D (0, 1)).1| ≤ 1 / 4 := by
        simpa [Real.norm_eq_abs] using (norm_fst_le (D (0, 1))).trans hD01
      simpa [D, hb_eq] using h1
    have hd_close : |deriv (fun y' ↦ (F (ξ, y')).2) y - 1| ≤ 1 / 4 := by
      have h1 : |(D (0, 1)).2| ≤ 1 / 4 := by
        simpa [Real.norm_eq_abs] using (norm_snd_le (D (0, 1))).trans hD01
      simpa [D, hd_eq] using h1
    have hb_ge1 : 1 ≤ deriv (fun y' ↦ (F (ξ, y')).1) y := by
      have hsq_lt : √y < 2 := by
        rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt hy_pos.le hy.2
      have hpi_div : 3 / 2 < Real.pi / √y := by
        rw [lt_div_iff₀ (Real.sqrt_pos.mpr hy_pos)]
        linarith [Real.pi_gt_three]
      linarith [(abs_le.mp hb_close).1]
    have hdet := _root_.Dynamics.jacobian_det_eq_one_of_exact hF_cd hS_cd
      hExact.fderiv_potential_apply ξ y
    have hpath : HasDerivAt (fun t : ℝ ↦ (t, u t)) ((1 : ℝ), deriv u ξ) ξ :=
      (hasDerivAt_id ξ).prodMk (hu_diff ξ).hasDerivAt
    have hF_comp : HasDerivAt (fun t : ℝ ↦ F (t, u t))
        (fderiv ℝ F (ξ, y) (1, deriv u ξ)) ξ :=
      (hF_diff (ξ, y)).hasFDerivAt.comp_hasDerivAt ξ hpath
    have hsplit : ((1 : ℝ), deriv u ξ) = ((1 : ℝ), (0 : ℝ)) + deriv u ξ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hX_d : HasDerivAt X
        (deriv (fun x' ↦ (F (x', y)).1) ξ +
          deriv (fun y' ↦ (F (ξ, y')).1) y * deriv u ξ) ξ := by
      have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ hF_comp
      refine h1.congr_deriv ?_
      simp only [ContinuousLinearMap.coe_fst', hsplit, map_add, map_smul,
        smul_eq_mul, ha_eq, hb_eq]
      ring
    have hY_d : HasDerivAt (fun t : ℝ ↦ (F (t, u t)).2)
        (deriv (fun x' ↦ (F (x', y)).2) ξ +
          deriv (fun y' ↦ (F (ξ, y')).2) y * deriv u ξ) ξ := by
      have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ hF_comp
      refine h1.congr_deriv ?_
      simp only [ContinuousLinearMap.coe_snd', hsplit, map_add, map_smul,
        smul_eq_mul, hc_eq, hd_eq]
      ring
    have huX_d : HasDerivAt (fun t : ℝ ↦ u (X t)) (deriv u (X ξ) * deriv X ξ) ξ := by
      have h1 := (hu_diff (X ξ)).hasDerivAt.comp ξ hX_d
      simpa [Function.comp_def, hX_d.deriv] using h1
    have hY_eq_fn : (fun t : ℝ ↦ (F (t, u t)).2) = fun t : ℝ ↦ u (X t) := funext hY_eq
    rw [hY_eq_fn] at hY_d
    exact ⟨by linarith [(abs_le.mp ha_close).2], hb_ge1, by linarith [(abs_le.mp hd_close).2],
      hdet, hX_d.deriv, huX_d.unique hY_d⟩
  -- Deduce `-3 ≤ deriv u ξ` and `deriv u (X ξ) ≤ 3` for all `ξ`, then use surjectivity of `X`.
  have hlower : ∀ ξ : ℝ, -3 ≤ deriv u ξ := by
    intro ξ
    obtain ⟨ha_le, hb_ge, hd_le, hdet, hXd, huXd⟩ := hbounds ξ
    have hXd_nn : 0 ≤ deriv X ξ := hX_mono.deriv_nonneg
    have hprod : deriv X ξ * (deriv (fun y' ↦ (F (ξ, y')).2) (u ξ) -
        deriv (fun y' ↦ (F (ξ, y')).1) (u ξ) * deriv u (X ξ)) = 1 := by
      linear_combination hdet + deriv (fun y' ↦ (F (ξ, y')).2) (u ξ) * hXd -
        deriv (fun y' ↦ (F (ξ, y')).1) (u ξ) * huXd
    have hXd_pos : 0 < deriv X ξ := by
      rcases eq_or_lt_of_le hXd_nn with h0 | hpos
      · rw [← h0, zero_mul] at hprod; norm_num at hprod
      · exact hpos
    nlinarith
  have hupper : ∀ ξ : ℝ, deriv u (X ξ) ≤ 3 := by
    intro ξ
    obtain ⟨ha_le, hb_ge, hd_le, hdet, hXd, huXd⟩ := hbounds ξ
    have hXd_nn : 0 ≤ deriv X ξ := hX_mono.deriv_nonneg
    have hprod : deriv X ξ * (deriv (fun y' ↦ (F (ξ, y')).2) (u ξ) -
        deriv (fun y' ↦ (F (ξ, y')).1) (u ξ) * deriv u (X ξ)) = 1 := by
      linear_combination hdet + deriv (fun y' ↦ (F (ξ, y')).2) (u ξ) * hXd -
        deriv (fun y' ↦ (F (ξ, y')).1) (u ξ) * huXd
    have hXd_pos : 0 < deriv X ξ := by
      rcases eq_or_lt_of_le hXd_nn with h0 | hpos
      · rw [← h0, zero_mul] at hprod; norm_num at hprod
      · exact hpos
    have hfac_pos : 0 < deriv (fun y' ↦ (F (ξ, y')).2) (u ξ) -
        deriv (fun y' ↦ (F (ξ, y')).1) (u ξ) * deriv u (X ξ) := by
      by_contra hle
      push Not at hle
      have : deriv X ξ * (deriv (fun y' ↦ (F (ξ, y')).2) (u ξ) -
          deriv (fun y' ↦ (F (ξ, y')).1) (u ξ) * deriv u (X ξ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hXd_pos.le hle
      linarith
    nlinarith
  intro ξ
  obtain ⟨ξ', hξ'⟩ := hX_surj ξ
  exact abs_le.mpr ⟨hlower ξ, hξ' ▸ hupper ξ'⟩

/-! ### Single-step `T_δ`-invariance and Kronecker commutation -/

/-- **Single-step invariance and Kronecker conjugacy.** Let `(F_glob, S_glob)` be a global `C^∞`
exact monotone twist map agreeing with `T_δ^[N]` on `ℝ × (31/32, 129/32)`, where `(T_δ, S_δ)` is
exact and `2π`-equivariant on `ℝ × (1/4, 6)` and close to `(x + δ 2π √y, y)`. Then every `C¹`
invariant rotational curve `(u, ψ)` of `F_glob` in `ℝ × (1, 4)` with irrational rotation number `Ω`
is invariant under the single step `T_δ` with exact conjugacy
`T_δ (ψ t, u (ψ t)) = (ψ (t + 2π (Ω / N)), u (ψ (t + 2π (Ω / N))))`. -/
private lemma invariant_under_single_step_of_exact
    {N : ℕ} (hN_pos : 0 < N) {C_E : ℝ}
    {T_δ F_glob : ℝ × ℝ → ℝ × ℝ} {S_δ S_glob : ℝ × ℝ → ℝ}
    (hTδ_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_δ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6))
    (hSδ_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_δ ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6))
    (hTδ_per : ∀ ξ : ℝ, ∀ y ∈ Set.Ioo (1 / 4 : ℝ) 6,
      (T_δ (ξ + 2 * Real.pi, y)).1 = (T_δ (ξ, y)).1 + 2 * Real.pi ∧
      (T_δ (ξ + 2 * Real.pi, y)).2 = (T_δ (ξ, y)).2 ∧
      S_δ (ξ + 2 * Real.pi, y) = S_δ (ξ, y))
    (hSδ_exact : ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6, ∀ dz : ℝ × ℝ,
      fderiv ℝ S_δ z dz = (T_δ z).2 * fderiv ℝ (Prod.fst ∘ T_δ) z dz - z.2 * dz.1)
    (hTδ_diff : ∀ m ≤ 1, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / 2 : ℝ) 5,
      ‖iteratedFDeriv ℝ m
        (fun w : ℝ × ℝ ↦ T_δ w - (w.1 + (N : ℝ)⁻¹ * (2 * Real.pi * √w.2), w.2)) z‖ ≤
        ((N : ℝ)⁻¹) ^ 2 * C_E)
    (hδ_c0 : ((N : ℝ)⁻¹) ^ 2 * C_E < 1 / 32)
    (hδ_c1 : 3 * (N : ℝ)⁻¹ * Real.pi + 4 * ((N : ℝ)⁻¹) ^ 2 * C_E ≤ 1 / 2)
    (hExact : _root_.Dynamics.IsExactMonotoneTwistMap F_glob S_glob (1 / 4))
    (hFg_cd : ContDiff ℝ (⊤ : ℕ∞) F_glob)
    (hFg_agree : ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (31 / 32 : ℝ) (129 / 32),
      F_glob z = T_δ^[N] z)
    (hFg_c1 : ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 : ℝ) 4,
      ‖fderiv ℝ F_glob z -
        fderiv ℝ (fun w : ℝ × ℝ ↦ (w.1 + 2 * Real.pi * √w.2, w.2)) z‖ ≤ 1 / 4)
    {Ω : ℝ} (hΩ : Irrational Ω) {u ψ : ℝ → ℝ}
    (hcurve : _root_.Dynamics.IsInvariantRotationalCurve F_glob 1 4 Ω u ψ) :
    ∀ t : ℝ, T_δ (ψ t, u (ψ t)) =
      (ψ (t + 2 * Real.pi * (Ω / (N : ℝ))), u (ψ (t + 2 * Real.pi * (Ω / (N : ℝ))))) := by
  set δ : ℝ := (N : ℝ)⁻¹
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hδ_pos : 0 < δ := inv_pos.mpr hN_rpos
  have hU₁_open : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6) :=
    isOpen_univ.prod isOpen_Ioo
  have hslope : ∀ ξ : ℝ, |deriv u ξ| ≤ 3 :=
    birkhoff_slope_bound_of_invariantCurve hExact (hFg_cd.of_le (by simp)) hFg_c1 hcurve
  obtain ⟨ψ_inv, hψi_cont, hψi_mono, hψi_left, hψi_right, hψi_per⟩ :=
    exists_inv_of_equivariant_strictMono hcurve.contDiff_conj.continuous
      hcurve.strictMono_conj hcurve.conj_add_two_pi
  -- Step B: `φ(ξ) = (T_δ (ξ, u ξ)).1` is a `C¹` `2π`-equivariant diffeomorphism with `φ' ≥ 1/2`.
  let φ : ℝ → ℝ := fun ξ ↦ (T_δ (ξ, u ξ)).1
  have hu_mem : ∀ ξ : ℝ, (ξ, u ξ) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) 6 := fun ξ ↦
    ⟨trivial, by linarith [(hcurve.graph_mem_Ioo ξ).1], by linarith [(hcurve.graph_mem_Ioo ξ).2]⟩
  have hu_Icc : ∀ ξ : ℝ, (ξ, u ξ) ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 / 2 : ℝ) 5 := fun ξ ↦
    ⟨trivial, by linarith [(hcurve.graph_mem_Ioo ξ).1], by linarith [(hcurve.graph_mem_Ioo ξ).2]⟩
  have hφ_cd : ContDiff ℝ 1 φ := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    have hT_at : ContDiffAt ℝ 1 T_δ (ξ, u ξ) :=
      (hTδ_cd.contDiffAt (hU₁_open.mem_nhds (hu_mem ξ))).of_le (by simp)
    have hT_comp : ContDiffAt ℝ 1 (fun x : ℝ ↦ T_δ (x, u x)) ξ :=
      hT_at.comp ξ (contDiffAt_id.prodMk hcurve.contDiff_graph.contDiffAt)
    exact contDiffAt_fst.comp ξ hT_comp
  have hφ_per : ∀ ξ : ℝ, φ (ξ + 2 * Real.pi) = φ ξ + 2 * Real.pi := fun ξ ↦ by
    dsimp only [φ]
    rw [hcurve.graph_add_two_pi ξ]
    exact (hTδ_per ξ (u ξ) (hu_mem ξ).2).1
  have hφ_deriv_ge : ∀ ξ : ℝ, 1 / 2 ≤ deriv φ ξ := by
    intro ξ
    set y : ℝ := u ξ
    have hy : y ∈ Set.Ioo (1 : ℝ) 4 := hcurve.graph_mem_Ioo ξ
    have hy_pos : 0 < y := by linarith [hy.1]
    have h1 := hTδ_diff 1 (by omega) (ξ, y) (hu_Icc ξ)
    rw [norm_iteratedFDeriv_one] at h1
    let G : ℝ × ℝ → ℝ × ℝ := fun w ↦ T_δ w - (w.1 + δ * (2 * Real.pi * √w.2), w.2)
    have hT_at : DifferentiableAt ℝ T_δ (ξ, y) :=
      (hTδ_cd.contDiffAt (hU₁_open.mem_nhds (hu_mem ξ))).differentiableAt (by simp)
    have hM_fd : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1 + δ * (2 * Real.pi * √w.2), w.2))
        (((ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (δ * Real.pi / √y) • (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (ξ, y) := by
      have hsq : HasDerivAt (fun t : ℝ ↦ δ * (2 * Real.pi * √t)) (δ * Real.pi / √y) y := by
        have hd := ((Real.hasDerivAt_sqrt hy_pos.ne').const_mul (2 * Real.pi)).const_mul δ
        refine hd.congr_deriv ?_
        field_simp [(Real.sqrt_pos.mpr hy_pos).ne']
      have hsq2 : HasFDerivAt (fun w : ℝ × ℝ ↦ δ * (2 * Real.pi * √w.2))
          ((δ * Real.pi / √y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, y) :=
        HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ ↦ δ * (2 * Real.pi * √t))
          (ξ, y) hsq (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add hsq2).prodMk
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hG_fd : HasFDerivAt G (fderiv ℝ T_δ (ξ, y) -
        (((ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (δ * Real.pi / √y) • (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ))) (ξ, y) :=
      hT_at.hasFDerivAt.sub hM_fd
    have hpath : HasDerivAt (fun t : ℝ ↦ (t, u t)) ((1 : ℝ), deriv u ξ) ξ :=
      (hasDerivAt_id ξ).prodMk (hcurve.contDiff_graph.differentiable one_ne_zero ξ).hasDerivAt
    have hφ_d : HasDerivAt φ (fderiv ℝ T_δ (ξ, y) (1, deriv u ξ)).1 ξ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ
        (hT_at.hasFDerivAt.comp_hasDerivAt ξ hpath)
    have hnorm_v : ‖((1 : ℝ), deriv u ξ)‖ ≤ 3 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_one]
      exact max_le (by norm_num) (hslope ξ)
    have hG_val : |(fderiv ℝ G (ξ, y) (1, deriv u ξ)).1| ≤ 3 * (δ ^ 2 * C_E) := by
      calc |(fderiv ℝ G (ξ, y) (1, deriv u ξ)).1|
          ≤ ‖fderiv ℝ G (ξ, y) (1, deriv u ξ)‖ := by
            simpa [Real.norm_eq_abs] using norm_fst_le (fderiv ℝ G (ξ, y) (1, deriv u ξ))
        _ ≤ ‖fderiv ℝ G (ξ, y)‖ * ‖((1 : ℝ), deriv u ξ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (δ ^ 2 * C_E) * 3 := mul_le_mul h1 hnorm_v (norm_nonneg _)
            ((norm_nonneg _).trans h1)
        _ = 3 * (δ ^ 2 * C_E) := mul_comm _ _
    rw [hG_fd.fderiv] at hG_val
    simp only [sub_apply, ContinuousLinearMap.prod_apply,
      add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_apply, smul_eq_mul, Prod.fst_sub] at hG_val
    rw [hφ_d.deriv]
    have hsq_ge1 : 1 < √y := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hy.1
    have hterm : |δ * Real.pi / √y * deriv u ξ| ≤ 3 * δ * Real.pi := by
      rw [abs_mul, abs_of_pos (div_pos (mul_pos hδ_pos Real.pi_pos) (by linarith))]
      have hdiv_le : δ * Real.pi / √y ≤ δ * Real.pi :=
        div_le_self (mul_pos hδ_pos Real.pi_pos).le hsq_ge1.le
      calc δ * Real.pi / √y * |deriv u ξ|
          ≤ (δ * Real.pi) * 3 := mul_le_mul hdiv_le (hslope ξ) (abs_nonneg _)
            (mul_pos hδ_pos Real.pi_pos).le
        _ = 3 * δ * Real.pi := by ring
    have h1_nn : 0 ≤ δ ^ 2 * C_E := (norm_nonneg _).trans h1
    linarith [(abs_le.mp hG_val).1, (abs_le.mp hterm).1, hδ_c1]
  have hφ_mono : StrictMono φ :=
    strictMono_of_deriv_pos fun ξ ↦ lt_of_lt_of_le (by norm_num) (hφ_deriv_ge ξ)
  obtain ⟨φ_inv, hφi_cont, _, hφi_left, hφi_right, hφi_per⟩ :=
    exists_inv_of_equivariant_strictMono hφ_cd.continuous hφ_mono hφ_per
  let v : ℝ → ℝ := fun η ↦ (T_δ (φ_inv η, u (φ_inv η))).2
  have hv_cont : Continuous v := by
    have hT_cont : Continuous fun ξ : ℝ ↦ (T_δ (ξ, u ξ)).2 := by
      rw [continuous_iff_continuousAt]
      intro ξ
      have hpath_cont : ContinuousAt (fun x : ℝ ↦ (x, u x)) ξ :=
        continuousAt_id.prodMk hcurve.contDiff_graph.continuous.continuousAt
      have hT_at : ContinuousAt T_δ (ξ, u ξ) :=
        hTδ_cd.continuousOn.continuousAt (hU₁_open.mem_nhds (hu_mem ξ))
      have hT_comp : ContinuousAt (fun x : ℝ ↦ T_δ (x, u x)) ξ :=
        ContinuousAt.comp (g := T_δ) (f := fun x : ℝ ↦ (x, u x)) hT_at hpath_cont
      exact continuousAt_snd.comp hT_comp
    exact hT_cont.comp hφi_cont
  have hv_per : ∀ η : ℝ, v (η + 2 * Real.pi) = v η := fun η ↦ by
    dsimp only [v]
    rw [hφi_per η, hcurve.graph_add_two_pi]
    exact (hTδ_per (φ_inv η) (u (φ_inv η)) (hu_mem _).2).2.1
  have hv_eq_T : ∀ ξ : ℝ, (T_δ (ξ, u ξ)).2 = v (φ ξ) := fun ξ ↦ by
    dsimp only [v]; rw [hφi_left ξ]
  -- Step C: Exactness implies `∫_0^{2π} (v - u) = 0`, so `∃ ξ₀, v ξ₀ = u ξ₀`.
  have hintersect : ∃ ξ₀ : ℝ, v ξ₀ = u ξ₀ := by
    let G : ℝ → ℝ := fun ξ ↦ S_δ (ξ, u ξ)
    have hG_per : G (2 * Real.pi) = G 0 := by
      dsimp only [G]
      have h0 : u (2 * Real.pi) = u 0 := by simpa using hcurve.graph_add_two_pi 0
      rw [h0]
      simpa using (hTδ_per 0 (u 0) (hu_mem 0).2).2.2
    have hG_deriv : ∀ ξ : ℝ, HasDerivAt G (v (φ ξ) * deriv φ ξ - u ξ) ξ := by
      intro ξ
      have hS_at : DifferentiableAt ℝ S_δ (ξ, u ξ) :=
        (hSδ_cd.contDiffAt (hU₁_open.mem_nhds (hu_mem ξ))).differentiableAt (by simp)
      have hT1_at : DifferentiableAt ℝ (Prod.fst ∘ T_δ) (ξ, u ξ) :=
        (contDiffAt_fst.comp (ξ, u ξ)
          (hTδ_cd.contDiffAt (hU₁_open.mem_nhds (hu_mem ξ)))).differentiableAt (by simp)
      have hpath : HasDerivAt (fun t : ℝ ↦ (t, u t)) ((1 : ℝ), deriv u ξ) ξ :=
        (hasDerivAt_id ξ).prodMk (hcurve.contDiff_graph.differentiable one_ne_zero ξ).hasDerivAt
      have hGd := hS_at.hasFDerivAt.comp_hasDerivAt ξ hpath
      have hφd := hT1_at.hasFDerivAt.comp_hasDerivAt ξ hpath
      have hφd' : fderiv ℝ (Prod.fst ∘ T_δ) (ξ, u ξ) (1, deriv u ξ) = deriv φ ξ := hφd.deriv.symm
      refine hGd.congr_deriv ?_
      rw [hSδ_exact (ξ, u ξ) (hu_mem ξ) (1, deriv u ξ), hv_eq_T ξ, hφd']
      ring
    have hcont_integrand : Continuous (fun ξ : ℝ ↦ v (φ ξ) * deriv φ ξ - u ξ) :=
      ((hv_cont.comp hφ_cd.continuous).mul (hφ_cd.continuous_deriv le_rfl)).sub
        hcurve.contDiff_graph.continuous
    have hint_zero : ∫ ξ in (0 : ℝ)..(2 * Real.pi), (v (φ ξ) * deriv φ ξ - u ξ) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hG_deriv ξ)
        (hcont_integrand.intervalIntegrable 0 (2 * Real.pi)), hG_per, sub_self]
    have hchg : ∫ ξ in (0 : ℝ)..(2 * Real.pi), v (φ ξ) * deriv φ ξ =
        ∫ η in (0 : ℝ)..(2 * Real.pi), v η := by
      have h1 := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := φ) (f' := deriv φ) (g := v)
        (fun ξ _ ↦ (hφ_cd.differentiable one_ne_zero ξ).hasDerivAt)
        (hφ_cd.continuous_deriv le_rfl).continuousOn hv_cont
      change ∫ ξ in (0 : ℝ)..(2 * Real.pi), (v ∘ φ) ξ * deriv φ ξ = _
      rw [h1, show φ (2 * Real.pi) = φ 0 + 2 * Real.pi by simpa using hφ_per 0]
      simpa using Function.Periodic.intervalIntegral_add_eq hv_per (φ 0) 0
    have hint_sub : ∫ ξ in (0 : ℝ)..(2 * Real.pi), (v ξ - u ξ) = 0 := by
      have hsplit : ∫ ξ in (0 : ℝ)..(2 * Real.pi), (v (φ ξ) * deriv φ ξ - u ξ) =
          (∫ ξ in (0 : ℝ)..(2 * Real.pi), v (φ ξ) * deriv φ ξ) -
          ∫ ξ in (0 : ℝ)..(2 * Real.pi), u ξ :=
        intervalIntegral.integral_sub
          (((hv_cont.comp hφ_cd.continuous).mul (hφ_cd.continuous_deriv le_rfl)).intervalIntegrable
            0 (2 * Real.pi))
          (hcurve.contDiff_graph.continuous.intervalIntegrable 0 (2 * Real.pi))
      have hsplit2 : ∫ ξ in (0 : ℝ)..(2 * Real.pi), (v ξ - u ξ) =
          (∫ ξ in (0 : ℝ)..(2 * Real.pi), v ξ) - ∫ ξ in (0 : ℝ)..(2 * Real.pi), u ξ :=
        intervalIntegral.integral_sub (hv_cont.intervalIntegrable 0 (2 * Real.pi))
          (hcurve.contDiff_graph.continuous.intervalIntegrable 0 (2 * Real.pi))
      linarith
    by_contra hno
    push Not at hno
    have hcont_d : Continuous (fun ξ ↦ v ξ - u ξ) := hv_cont.sub hcurve.contDiff_graph.continuous
    have hsign : (∀ ξ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < v ξ - u ξ) ∨
        (∀ ξ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), v ξ - u ξ < 0) := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr (hno 0)) with hneg | hpos
      · right; intro ξ hξ
        by_contra hge; push Not at hge
        obtain ⟨c, _, hc⟩ := intermediate_value_Icc hξ.1 hcont_d.continuousOn ⟨hneg.le, hge⟩
        exact hno c (sub_eq_zero.mp hc)
      · left; intro ξ hξ
        by_contra hle; push Not at hle
        obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hξ.1 hcont_d.continuousOn ⟨hle, hpos.le⟩
        exact hno c (sub_eq_zero.mp hc)
    rcases hsign with hpos | hneg
    · have hgt := intervalIntegral.integral_pos Real.two_pi_pos hcont_d.continuousOn
        (fun ξ hξ ↦ (hpos ξ (Set.Ioc_subset_Icc_self hξ)).le)
        ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le,
          hpos 0 (left_mem_Icc.mpr Real.two_pi_pos.le)⟩
      linarith
    · have hgt := intervalIntegral.integral_pos Real.two_pi_pos hcont_d.neg.continuousOn
        (fun ξ hξ ↦ by dsimp only [Pi.neg_apply]; linarith [hneg ξ (Set.Ioc_subset_Icc_self hξ)])
        ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le,
          by dsimp only [Pi.neg_apply]; linarith [hneg 0 (left_mem_Icc.mpr Real.two_pi_pos.le)]⟩
      have hgt' : 0 < ∫ ξ in (0 : ℝ)..(2 * Real.pi), -(v ξ - u ξ) := hgt
      have hneg_int : ∫ ξ in (0 : ℝ)..(2 * Real.pi), -(v ξ - u ξ) =
          -(∫ ξ in (0 : ℝ)..(2 * Real.pi), (v ξ - u ξ)) := intervalIntegral.integral_neg
      linarith
  -- Step D & E: Commutation `F_glob (T_δ z) = T_δ (F_glob z)` along `Γ` + irrational density.
  have hcomm : ∀ ξ : ℝ, F_glob (T_δ (ξ, u ξ)) = T_δ (F_glob (ξ, u ξ)) := by
    intro ξ
    have h0 := hTδ_diff 0 (by omega) (ξ, u ξ) (hu_Icc ξ)
    rw [norm_iteratedFDeriv_zero] at h0
    have hy_shift : |(T_δ (ξ, u ξ)).2 - u ξ| ≤ δ ^ 2 * C_E := by
      simpa [Real.norm_eq_abs] using (norm_snd_le _).trans h0
    have hz1 : (ξ, u ξ) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (31 / 32 : ℝ) (129 / 32) :=
      ⟨trivial, by linarith [(hcurve.graph_mem_Ioo ξ).1], by linarith [(hcurve.graph_mem_Ioo ξ).2]⟩
    have hz2 : T_δ (ξ, u ξ) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (31 / 32 : ℝ) (129 / 32) :=
      ⟨trivial, by linarith [(hcurve.graph_mem_Ioo ξ).1, (abs_le.mp hy_shift).1],
        by linarith [(hcurve.graph_mem_Ioo ξ).2, (abs_le.mp hy_shift).2]⟩
    rw [hFg_agree _ hz2, hFg_agree _ hz1]
    exact (Function.iterate_succ_apply T_δ N (ξ, u ξ)).symm.trans
      (Function.iterate_succ_apply' T_δ N (ξ, u ξ))
  obtain ⟨ξ₀, hξ₀⟩ := hintersect
  set ξ_star : ℝ := φ_inv ξ₀
  set t_star : ℝ := ψ_inv ξ_star
  set t₀ : ℝ := ψ_inv ξ₀
  have hT_orbit : ∀ k : ℕ,
      T_δ (ψ (t_star + (k : ℝ) * (2 * Real.pi * Ω)), u (ψ (t_star + (k : ℝ) * (2 * Real.pi * Ω)))) =
        (ψ (t₀ + (k : ℝ) * (2 * Real.pi * Ω)), u (ψ (t₀ + (k : ℝ) * (2 * Real.pi * Ω)))) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, t_star, t₀, hψi_right]
      exact Prod.ext (hφi_right ξ₀) (by rw [hv_eq_T ξ_star, hφi_right ξ₀, hξ₀])
    | succ k ih =>
      have harg1 : t_star + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi * Ω) =
          (t_star + (k : ℝ) * (2 * Real.pi * Ω)) + 2 * Real.pi * Ω := by push_cast; ring
      have harg2 : t₀ + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi * Ω) =
          (t₀ + (k : ℝ) * (2 * Real.pi * Ω)) + 2 * Real.pi * Ω := by push_cast; ring
      rw [harg1, harg2, ← hcurve.conjugacy (t_star + (k : ℝ) * (2 * Real.pi * Ω)),
        ← hcomm (ψ (t_star + (k : ℝ) * (2 * Real.pi * Ω))), ih,
        hcurve.conjugacy (t₀ + (k : ℝ) * (2 * Real.pi * Ω))]
  have hv_eq_u : ∀ ξ : ℝ, v ξ = u ξ := by
    have hfn_zero := dense_irrational_orbit_mod_two_pi (x₀ := t₀) hΩ
      (f := fun t ↦ v (ψ t) - u (ψ t))
      ((hv_cont.comp hcurve.contDiff_conj.continuous).sub
        (hcurve.contDiff_graph.continuous.comp hcurve.contDiff_conj.continuous))
      (fun t ↦ by rw [hcurve.conj_add_two_pi, hv_per, hcurve.graph_add_two_pi])
      (fun k ↦ by
        have h1 := hT_orbit k
        have hfst : φ (ψ (t_star + (k : ℝ) * (2 * Real.pi * Ω))) =
            ψ (t₀ + (k : ℝ) * (2 * Real.pi * Ω)) := congrArg Prod.fst h1
        have hsnd : v (φ (ψ (t_star + (k : ℝ) * (2 * Real.pi * Ω)))) =
            u (ψ (t₀ + (k : ℝ) * (2 * Real.pi * Ω))) := by
          rw [← hv_eq_T]; exact congrArg Prod.snd h1
        rw [hfst] at hsnd; linarith)
    intro ξ
    have h1 := hfn_zero (ψ_inv ξ)
    rw [hψi_right ξ] at h1; linarith
  let g : ℝ → ℝ := fun t ↦ ψ_inv (φ (ψ t))
  have hg_cont : Continuous g :=
    hψi_cont.comp (hφ_cd.continuous.comp hcurve.contDiff_conj.continuous)
  have hg_per : ∀ t : ℝ, g (t + 2 * Real.pi) = g t + 2 * Real.pi := fun t ↦ by
    dsimp only [g]; rw [hcurve.conj_add_two_pi, hφ_per, hψi_per]
  have hg_const : ∀ t : ℝ, g t = t + (t₀ - t_star) := by
    have hfn_zero := dense_irrational_orbit_mod_two_pi (x₀ := t_star) hΩ
      (f := fun t ↦ g t - t - (t₀ - t_star))
      ((hg_cont.sub continuous_id).sub continuous_const)
      (fun t ↦ by rw [hg_per t]; ring)
      (fun k ↦ by
        have hfst : φ (ψ (t_star + (k : ℝ) * (2 * Real.pi * Ω))) =
            ψ (t₀ + (k : ℝ) * (2 * Real.pi * Ω)) := congrArg Prod.fst (hT_orbit k)
        dsimp only [g]
        rw [hfst, hψi_left]; ring)
    intro t; linarith [hfn_zero t]
  set c : ℝ := t₀ - t_star
  have hT_step : ∀ t : ℝ, T_δ (ψ t, u (ψ t)) = (ψ (t + c), u (ψ (t + c))) := fun t ↦ by
    have hfst : (T_δ (ψ t, u (ψ t))).1 = ψ (t + c) := by
      have h1 : ψ_inv (φ (ψ t)) = t + c := hg_const t
      have := congrArg ψ h1
      rwa [hψi_right] at this
    have hφ_eq : φ (ψ t) = ψ (t + c) := hfst
    exact Prod.ext hfst (by rw [hv_eq_T, hv_eq_u, hφ_eq])
  have hT_iter : ∀ (j : ℕ) (t : ℝ),
      T_δ^[j] (ψ t, u (ψ t)) = (ψ (t + (j : ℝ) * c), u (ψ (t + (j : ℝ) * c))) := by
    intro j
    induction j with
    | zero => intro t; simp
    | succ j ih =>
      intro t
      rw [Function.iterate_succ_apply', ih t, hT_step (t + (j : ℝ) * c)]
      have harg : t + (j : ℝ) * c + c = t + ((j + 1 : ℕ) : ℝ) * c := by push_cast; ring
      rw [harg]
  have hc_eq : c = 2 * Real.pi * (Ω / (N : ℝ)) := by
    have h1 := hT_iter N 0
    have hz : (ψ 0, u (ψ 0)) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (31 / 32 : ℝ) (129 / 32) :=
      ⟨trivial, by linarith [(hcurve.graph_mem_Ioo (ψ 0)).1],
        by linarith [(hcurve.graph_mem_Ioo (ψ 0)).2]⟩
    rw [← hFg_agree _ hz, hcurve.conjugacy 0] at h1
    have h2 : ψ (0 + 2 * Real.pi * Ω) = ψ (0 + (N : ℝ) * c) := congrArg Prod.fst h1
    have h3 : (N : ℝ) * c = 2 * Real.pi * Ω := by
      linarith [hcurve.strictMono_conj.injective h2]
    field_simp [hN_rpos.ne']; linarith
  intro t
  rw [← hc_eq]
  exact hT_step t

/-! ### Main global twist reduction theorem for strictly convex planar billiards -/

/-- **Reduction of strictly convex planar billiards to global exact monotone twist maps.**
Given any smooth strictly convex planar billiard curve `γ` of period `L > 0` and any grazing-angle
threshold `ε > 0`, there exists a global `C^∞` twist profile `α_sqrt : ℝ → ℝ` with
`1 / 4 ≤ deriv α_sqrt y` everywhere and `α_sqrt y = 2π √y` on `[1/2, 5]` such that for every
`C^{333}` perturbation tolerance `ε₀ > 0`, there exist an integer `N ≥ 1` and a global `C^∞`
exact monotone twist map `(F_glob, S_glob)` on `ℝ × ℝ` with twist constant `1 / 4` satisfying:
1. `2 / (N : ℝ) < ε`,
2. `‖iteratedFDeriv ℝ k F_glob z - iteratedFDeriv ℝ k (fun p ↦ (p.1 + α_sqrt p.2, p.2)) z‖ < ε₀`
   for all `k ≤ 333` and `z ∈ ℝ × [1, 4]`,
3. every `C¹` invariant rotational curve `(u, ψ)` of `F_glob` in `ℝ × (1, 4)` with irrational
   rotation number `Ω` pulls back to a `C¹` whispering-gallery caustic `(u_b, ψ_b)` of `γ` with
   rotation number `Ω / N` and grazing angles `u_b(s) < ε`. -/
theorem exists_global_twist_reduction_of_billiard
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {L ε : ℝ}
    (hγ : _root_.Dynamics.IsStrictlyConvexBilliardCurve γ L)
    (hε : 0 < ε) :
    ∃ α_sqrt : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) α_sqrt ∧
      (∀ y : ℝ, (1 / 4 : ℝ) ≤ deriv α_sqrt y) ∧
      (∀ y ∈ Set.Icc (1 / 2 : ℝ) 5, α_sqrt y = 2 * Real.pi * √y) ∧
      ∀ ε₀ > (0 : ℝ),
        ∃ (N : ℕ) (F_glob : ℝ × ℝ → ℝ × ℝ) (S_glob : ℝ × ℝ → ℝ),
          1 ≤ N ∧
          2 / (N : ℝ) < ε ∧
          _root_.Dynamics.IsExactMonotoneTwistMap F_glob S_glob (1 / 4) ∧
          ContDiff ℝ 333 F_glob ∧
          (∀ k ≤ 333, ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 : ℝ) 4,
            ‖iteratedFDeriv ℝ k F_glob z -
              iteratedFDeriv ℝ k (fun p : ℝ × ℝ ↦ (p.1 + α_sqrt p.2, p.2)) z‖ < ε₀) ∧
          ∀ (Ω : ℝ) (u ψ : ℝ → ℝ),
            Irrational Ω →
            _root_.Dynamics.IsInvariantRotationalCurve F_glob 1 4 Ω u ψ →
            ∃ u_b ψ_b : ℝ → ℝ,
              _root_.Dynamics.IsBilliardWhisperingCurve γ L (Ω / (N : ℝ)) u_b ψ_b ∧
              ∀ s : ℝ, u_b s < ε := by
  obtain ⟨s_inv, y₀, C_θ, θ_inv, R_X, R_Y, T_act, S_act,
      hy₀_pos, hCθ_pos, hs_cd, hs_mono, hs_per, hs_left, hs_right,
      hθ_cd, hθ_per, hθ_bounds, hRX_cd, hRY_cd, hR_per, hT_cd, hS_cd,
      hT_nf, hT_per, hS_exact, hT_col⟩ := exists_smooth_lazutkin_action_map hγ
  obtain ⟨α_sqrt, N₀, C_E, K_iter, hN₀_ge1, hCE_nn, hKiter_nn, hα_cd, hα_lo, hα_eq, hglob⟩ :=
    exists_global_twist_extension_of_lazutkin hy₀_pos hRX_cd hRY_cd hR_per hT_cd hS_cd hT_nf
      hT_per hS_exact
  refine ⟨α_sqrt, hα_cd, hα_lo, hα_eq, fun ε₀ hε₀ ↦ ?_⟩
  let η_req : ℝ := min ε₀ (1 / 4)
  have hη_pos : 0 < η_req := lt_min hε₀ (by norm_num)
  let B_N : ℝ := max (max ((K_iter + 1) / η_req) ((2 + 2 * C_θ) / ε))
    (max (√(32 * (C_E + 1)) + 1) (12 * Real.pi + 16 * C_E + 1))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt B_N
  let N : ℕ := max N₀ N₁
  have hN_geN₀ : N₀ ≤ N := le_max_left _ _
  have hN_ge1 : 1 ≤ N := hN₀_ge1.trans hN_geN₀
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN_ge1
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_gt_B : B_N < (N : ℝ) :=
    hN₁.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  set δ : ℝ := (N : ℝ)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hN_rpos
  have hKδ_lt : K_iter * δ < η_req := by
    have h1 : (K_iter + 1) / η_req < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hN_gt_B
    have h2 : K_iter + 1 < (N : ℝ) * η_req := (div_lt_iff₀ hη_pos).mp h1
    rw [mul_comm K_iter δ]
    exact (inv_mul_lt_iff₀ hN_rpos).mpr (by linarith)
  have h2δ_lt : 2 / (N : ℝ) < ε := by
    have h1 : (2 + 2 * C_θ) / ε < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hN_gt_B
    have h2 : 2 + 2 * C_θ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ hN_rpos]; nlinarith
  have h2Cθδ_lt : 2 * C_θ * δ < ε := by
    have h1 : (2 + 2 * C_θ) / ε < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hN_gt_B
    have h2 : 2 + 2 * C_θ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    have h3 : 2 * C_θ < (N : ℝ) * ε := by linarith
    rw [mul_comm (2 * C_θ) δ]
    exact (inv_mul_lt_iff₀ hN_rpos).mpr h3
  have hδ2CE_lt : δ ^ 2 * C_E < 1 / 32 := by
    have h1 : √(32 * (C_E + 1)) + 1 < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN_gt_B
    have h2 : √(32 * (C_E + 1)) < (N : ℝ) := by linarith
    have hsq : 32 * (C_E + 1) < (N : ℝ) ^ 2 := by
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (32 * (C_E + 1))]) h2
      rwa [Real.sq_sqrt (by linarith)] at this
    rw [show δ ^ 2 * C_E = C_E / (N : ℝ) ^ 2 by
      dsimp only [δ]; rw [inv_pow, div_eq_inv_mul, mul_comm]]
    rw [div_lt_iff₀ (sq_pos_of_pos hN_rpos)]
    linarith
  have hδc1 : 3 * δ * Real.pi + 4 * δ ^ 2 * C_E ≤ 1 / 2 := by
    have h1 : 12 * Real.pi + 16 * C_E + 1 < (N : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN_gt_B
    have hN_ge1r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_ge1
    have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ hN_ge1r
    have hδ2_le : δ ^ 2 ≤ δ := by nlinarith
    have h3 : 3 * δ * Real.pi + 4 * δ ^ 2 * C_E ≤ (3 * Real.pi + 4 * C_E) * δ := by nlinarith
    have h4 : (3 * Real.pi + 4 * C_E) * δ ≤ 1 / 4 := by
      rw [mul_comm, inv_mul_le_iff₀ hN_rpos]; linarith
    linarith
  obtain ⟨F_glob, S_glob, h6δ2, hTδ_cd, hSδ_cd, hTδ_per, hSδ_exact, hTδ_diff,
      hExact, hFg_cd, hFg_agree, hFg_prox⟩ := hglob N hN_geN₀
  let T_δ : ℝ × ℝ → ℝ × ℝ := fun z ↦
    ((T_act (z.1, δ ^ 2 * z.2)).1, (T_act (z.1, δ ^ 2 * z.2)).2 / δ ^ 2)
  refine ⟨N, F_glob, S_glob, hN_ge1, h2δ_lt, hExact, hFg_cd.of_le (by simp),
    fun k hk z hz ↦ (hFg_prox k hk z hz).trans_lt (hKδ_lt.trans_le (min_le_left _ _)),
    fun Ω u ψ hΩ hcurve ↦ ?_⟩
  have hFg_c1 : ∀ z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 : ℝ) 4,
      ‖fderiv ℝ F_glob z -
        fderiv ℝ (fun w : ℝ × ℝ ↦ (w.1 + 2 * Real.pi * √w.2, w.2)) z‖ ≤ 1 / 4 := by
    intro z hz
    have hz_Icc : z ∈ (Set.univ : Set ℝ) ×ˢ Set.Icc (1 : ℝ) 4 := ⟨trivial, hz.2.1.le, hz.2.2.le⟩
    have h1 := (hFg_prox 1 (by omega) z hz_Icc).trans (hKδ_lt.trans_le (min_le_right _ _)).le
    have hev : (fun p : ℝ × ℝ ↦ (p.1 + α_sqrt p.2, p.2)) =ᶠ[𝓝 z]
        fun w : ℝ × ℝ ↦ (w.1 + 2 * Real.pi * √w.2, w.2) := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
        (show z ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 2 : ℝ) 5 from
          ⟨trivial, by linarith [hz.2.1], by linarith [hz.2.2]⟩)] with w hw
      rw [hα_eq w.2 ⟨hw.2.1.le, hw.2.2.le⟩]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev 1).eq_of_nhds] at h1
    have hnorm_eq : ‖iteratedFDeriv ℝ 1 F_glob z -
        iteratedFDeriv ℝ 1 (fun w : ℝ × ℝ ↦ (w.1 + 2 * Real.pi * √w.2, w.2)) z‖ =
        ‖fderiv ℝ F_glob z -
          fderiv ℝ (fun w : ℝ × ℝ ↦ (w.1 + 2 * Real.pi * √w.2, w.2)) z‖ := by
      have hsub : iteratedFDeriv ℝ 1 F_glob z -
          iteratedFDeriv ℝ 1 (fun w : ℝ × ℝ ↦ (w.1 + 2 * Real.pi * √w.2, w.2)) z =
          iteratedFDeriv ℝ 1
            (fun w : ℝ × ℝ ↦ F_glob w - (w.1 + 2 * Real.pi * √w.2, w.2)) z := by
        have hF_at : ContDiffAt ℝ 1 F_glob z := (hFg_cd.contDiffAt).of_le (by simp)
        have hM_at : ContDiffAt ℝ 1 (fun w : ℝ × ℝ ↦ (w.1 + 2 * Real.pi * √w.2, w.2)) z :=
          (contDiffAt_fst.add (contDiffAt_const.mul
            ((Real.contDiffAt_sqrt (x := z.2)
              (by linarith [hz.2.1] : (0 : ℝ) < z.2).ne').comp
              z contDiffAt_snd))).prodMk contDiffAt_snd
        exact (iteratedFDeriv_sub_apply hF_at hM_at).symm
      have hfd_sub : fderiv ℝ F_glob z -
          fderiv ℝ (fun w : ℝ × ℝ ↦ (w.1 + 2 * Real.pi * √w.2, w.2)) z =
          fderiv ℝ (fun w : ℝ × ℝ ↦ F_glob w - (w.1 + 2 * Real.pi * √w.2, w.2)) z := by
        have hF_d : DifferentiableAt ℝ F_glob z := (hFg_cd.differentiable (by simp)) z
        have hsq_d : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ √w.2) z :=
          (Real.hasDerivAt_sqrt (by linarith [hz.2.1] : (0 : ℝ) < z.2).ne').differentiableAt.comp
            z differentiableAt_snd
        have hM_d : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ (w.1 + 2 * Real.pi * √w.2, w.2)) z :=
          (differentiableAt_fst.add (hsq_d.const_mul (2 * Real.pi))).prodMk differentiableAt_snd
        exact (fderiv_sub hF_d hM_d).symm
      rw [hsub, hfd_sub, norm_iteratedFDeriv_one]
    rwa [← hnorm_eq]
  have hstep := invariant_under_single_step_of_exact hN_pos hTδ_cd hSδ_cd hTδ_per hSδ_exact
    (fun m hm z hz ↦ hTδ_diff m (by omega) z hz) hδ2CE_lt hδc1 hExact hFg_cd hFg_agree hFg_c1
    hΩ hcurve
  -- Step F: Pull back `(u, ψ)` from action-angle coordinates to billiard `(s, θ)` coordinates.
  let ψ_b : ℝ → ℝ := fun t ↦ s_inv (ψ (2 * Real.pi * t / L) / (2 * Real.pi))
  let u_b : ℝ → ℝ := fun s ↦
    θ_inv (_root_.Dynamics.lazutkinArcCoord γ L s)
      (δ * √(u (2 * Real.pi * _root_.Dynamics.lazutkinArcCoord γ L s)))
  have h2δ_lt_y0 : 2 * δ < y₀ := by
    have hsq : (2 * δ) ^ 2 < y₀ ^ 2 := by nlinarith [sq_pos_of_pos hδ_pos]
    have := Real.sqrt_lt_sqrt (by positivity : 0 ≤ (2 * δ) ^ 2) hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hy₀_pos.le] at this
  have hsqrt_u_bounds : ∀ ξ : ℝ, 0 < δ * √(u ξ) ∧ δ * √(u ξ) < 2 * δ := fun ξ ↦ by
    have hu := hcurve.graph_mem_Ioo ξ
    have hsq_pos : 0 < √(u ξ) := Real.sqrt_pos.mpr (by linarith [hu.1])
    have hsq_lt2 : √(u ξ) < 2 := by
      have h2eq : (2 : ℝ) = √4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h2eq]
      exact Real.sqrt_lt_sqrt (by linarith [hu.1]) hu.2
    exact ⟨mul_pos hδ_pos hsq_pos, by nlinarith⟩
  have h_arc_cd : ContDiff ℝ 1 (_root_.Dynamics.lazutkinArcCoord γ L) := by
    have hκ23_cont : Continuous (fun s : ℝ ↦
        (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3)) :=
      (contDiff_signedCurvature2D hγ).continuous.rpow_const fun s ↦
        Or.inl (hγ.signedCurvature2D_pos s).ne'
    have hderiv : ∀ s : ℝ, HasDerivAt (_root_.Dynamics.lazutkinArcCoord γ L)
        ((_root_.Dynamics.lazutkinPerimeter γ L)⁻¹ *
          (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3)) s := fun s ↦ by
      have hftc := intervalIntegral.integral_hasDerivAt_right
        (hκ23_cont.intervalIntegrable 0 s)
        (hκ23_cont.stronglyMeasurableAtFilter volume (𝓝 s))
        hκ23_cont.continuousAt
      change HasDerivAt (fun y : ℝ ↦ (_root_.Dynamics.lazutkinPerimeter γ L)⁻¹ *
        ∫ t in (0 : ℝ)..y, (_root_.Dynamics.signedCurvature2D γ t) ^ ((2 : ℝ) / 3)) _ s
      exact hftc.const_mul (_root_.Dynamics.lazutkinPerimeter γ L)⁻¹
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hderiv s).differentiableAt, ?_⟩
    have heq : deriv (_root_.Dynamics.lazutkinArcCoord γ L) = fun s ↦
        (_root_.Dynamics.lazutkinPerimeter γ L)⁻¹ *
          (_root_.Dynamics.signedCurvature2D γ s) ^ ((2 : ℝ) / 3) :=
      funext fun s ↦ (hderiv s).deriv
    rw [heq]
    exact continuous_const.mul hκ23_cont
  have hu_b_cd : ContDiff ℝ 1 u_b := by
    rw [contDiff_iff_contDiffAt]
    intro s
    set x : ℝ := _root_.Dynamics.lazutkinArcCoord γ L s
    set y : ℝ := δ * √(u (2 * Real.pi * x))
    have hy_in : y ∈ Set.Ioo (-y₀) y₀ :=
      ⟨by linarith [(hsqrt_u_bounds (2 * Real.pi * x)).1],
        (hsqrt_u_bounds (2 * Real.pi * x)).2.trans h2δ_lt_y0⟩
    have hx_cd : ContDiffAt ℝ 1 (_root_.Dynamics.lazutkinArcCoord γ L) s := h_arc_cd.contDiffAt
    have hu_comp_cd : ContDiffAt ℝ 1
        (fun t : ℝ ↦ u (2 * Real.pi * _root_.Dynamics.lazutkinArcCoord γ L t)) s :=
      hcurve.contDiff_graph.contDiffAt.comp s (contDiffAt_const.mul hx_cd)
    have hsq_cd : ContDiffAt ℝ 1
        (fun t : ℝ ↦ δ * √(u (2 * Real.pi * _root_.Dynamics.lazutkinArcCoord γ L t))) s :=
      contDiffAt_const.mul
        ((Real.contDiffAt_sqrt (x := u (2 * Real.pi * x))
          (by linarith [(hcurve.graph_mem_Ioo (2 * Real.pi * x)).1] : (0 : ℝ) < _).ne').comp
          s hu_comp_cd)
    have hθ_at : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ θ_inv p.1 p.2) (x, y) :=
      (hθ_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hy_in⟩)).of_le (by simp)
    exact hθ_at.comp s (hx_cd.prodMk hsq_cd)
  have hψ_b_cd : ContDiff ℝ 1 ψ_b :=
    (hs_cd.of_le (by simp)).comp
      ((hcurve.contDiff_conj.comp ((contDiff_const.mul contDiff_id).div_const L)).div_const
        (2 * Real.pi))
  have hu_b_per : ∀ s : ℝ, u_b (s + L) = u_b s := fun s ↦ by
    dsimp only [u_b]
    rw [_root_.Dynamics.lazutkinArcCoord_add_period hγ s, mul_add, mul_one,
      hcurve.graph_add_two_pi, hθ_per]
  have hψ_b_per : ∀ t : ℝ, ψ_b (t + L) = ψ_b t + L := fun t ↦ by
    dsimp only [ψ_b]
    have harg : 2 * Real.pi * (t + L) / L = 2 * Real.pi * t / L + 2 * Real.pi := by
      field_simp [hγ.period_pos.ne']
    rw [harg, hcurve.conj_add_two_pi, add_div, div_self Real.two_pi_pos.ne', hs_per]
  have hψ_b_mono : StrictMono ψ_b := fun t₁ t₂ ht ↦ by
    dsimp only [ψ_b]
    exact hs_mono (div_lt_div_of_pos_right
      (hcurve.strictMono_conj (div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left ht Real.two_pi_pos) hγ.period_pos)) Real.two_pi_pos)
  have hu_b_range : ∀ s : ℝ, u_b s ∈ Set.Ioo 0 Real.pi ∧ u_b s < ε := fun s ↦ by
    set x := _root_.Dynamics.lazutkinArcCoord γ L s
    set y := δ * √(u (2 * Real.pi * x))
    have hy : y ∈ Set.Ioo 0 y₀ :=
      ⟨(hsqrt_u_bounds (2 * Real.pi * x)).1, (hsqrt_u_bounds (2 * Real.pi * x)).2.trans h2δ_lt_y0⟩
    have hb := hθ_bounds x y hy
    refine ⟨⟨hb.1, hb.2.1⟩, hb.2.2.trans_lt ?_⟩
    have : C_θ * y < C_θ * (2 * δ) := mul_lt_mul_of_pos_left (hsqrt_u_bounds _).2 hCθ_pos
    linarith
  refine ⟨u_b, ψ_b, ⟨hu_b_cd, hψ_b_cd, hu_b_per, hψ_b_per, hψ_b_mono,
    fun s ↦ (hu_b_range s).1, fun t ↦ ?_⟩, fun s ↦ (hu_b_range s).2⟩
  set r : ℝ := 2 * Real.pi * t / L
  set ξ : ℝ := ψ r
  set η : ℝ := δ ^ 2 * u ξ
  have hu_pos : 0 < u ξ := by linarith [(hcurve.graph_mem_Ioo ξ).1]
  have hη_mem : η ∈ Set.Ioo 0 (y₀ ^ 2) :=
    ⟨mul_pos (sq_pos_of_pos hδ_pos) hu_pos,
      by nlinarith [sq_pos_of_pos hδ_pos, (hcurve.graph_mem_Ioo ξ).2, h6δ2]⟩
  have hcol := (hT_col ξ η hη_mem).2
  have harg_next : 2 * Real.pi * (t + L * (Ω / (N : ℝ))) / L =
      r + 2 * Real.pi * (Ω / (N : ℝ)) := by
    dsimp only [r]; field_simp [hγ.period_pos.ne']
  have hstep_t := hstep r
  have hTact1 : (T_act (ξ, η)).1 = ψ (r + 2 * Real.pi * (Ω / (N : ℝ))) :=
    congrArg Prod.fst hstep_t
  have hTact2 : (T_act (ξ, η)).2 = δ ^ 2 * u (ψ (r + 2 * Real.pi * (Ω / (N : ℝ)))) := by
    have hsnd : (T_act (ξ, η)).2 / δ ^ 2 = u (ψ (r + 2 * Real.pi * (Ω / (N : ℝ)))) :=
      congrArg Prod.snd hstep_t
    rw [mul_comm]
    exact (div_eq_iff (sq_pos_of_pos hδ_pos).ne').mp hsnd
  have hsqrt_η : √η = δ * √(u ξ) := by
    dsimp only [η]; rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ_pos.le]
  have hsqrt_next : √((T_act (ξ, η)).2) = δ * √(u (ψ (r + 2 * Real.pi * (Ω / (N : ℝ))))) := by
    rw [hTact2, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ_pos.le]
  have hs1 : s_inv (ξ / (2 * Real.pi)) = ψ_b t := rfl
  have hs2 : s_inv ((T_act (ξ, η)).1 / (2 * Real.pi)) = ψ_b (t + L * (Ω / (N : ℝ))) := by
    dsimp only [ψ_b]; rw [hTact1, harg_next]
  have hθ1 : θ_inv (ξ / (2 * Real.pi)) √η = u_b (ψ_b t) := by
    dsimp only [u_b, ψ_b]
    rw [hs_right, mul_div_cancel₀ _ Real.two_pi_pos.ne', hsqrt_η]
  have hθ2 : θ_inv ((T_act (ξ, η)).1 / (2 * Real.pi)) √((T_act (ξ, η)).2) =
      u_b (ψ_b (t + L * (Ω / (N : ℝ)))) := by
    dsimp only [u_b, ψ_b]
    rw [hTact1, harg_next, hs_right, mul_div_cancel₀ _ Real.two_pi_pos.ne', hsqrt_next]
  rwa [hs1, hs2, hθ1, hθ2] at hcol

end PaperLib.Dynamics.Billiard

end

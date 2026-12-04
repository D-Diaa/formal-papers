module

public import PaperLib.Dynamics.NonautonomousDichotomy.SectorDecomposition

import PaperLib.Dynamics.NonautonomousDichotomy.FlatFlowSmooth
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Improper Sector-Integral Conjugacy Map $G_2$ and $C^{\max(\ell, 1)}$ Estimates

This module constructs the explicit improper-integral conjugacy map $G_2(t, z)$ for $k$-flat
perturbations of hyperbolic exponential dichotomies and establishes its global spatial
$C^{\max(\ell, 1)}$ regularity, uniform near-identity derivative estimate, global intertwining
identity, and joint space-time continuity under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Dynamics.Nonautonomous.flatConjFlatnessOrder`: explicit flatness threshold
  $k(\ell, K, a, \nu) = \max(\ell, 1) + 1 +
  \lceil (\max(a, 1) + \max(\ell, 1)(\max(a, 1) + \max(K, 1) + 1) + 1) / (\nu / 4) \rceil$,
  depending only on $(\ell, K, a, \nu)$.
- `PaperLib.Dynamics.Nonautonomous.flatConjG₂`: improper Bochner integral conjugacy map
  $G_2(t, z) = z + \int_t^\infty T(t, \tau) f^+(\tau, \overline{U}(\tau, t) z)\,d\tau
  - \int_{-\infty}^t T(t, \tau) f^-(\tau, \overline{U}(\tau, t) z)\,d\tau$.

## Main results

- `PaperLib.Dynamics.Nonautonomous.growth_sub_decay_le_neg_one` and
  `PaperLib.Dynamics.Nonautonomous.flatConjFlatnessOrder_exponent_le_neg_one`:
  general decay-rate threshold inequality and its specialization to `flatConjFlatnessOrder`.
- `PaperLib.Dynamics.Nonautonomous.iteratedFDeriv_fPlus_eq_zero_of_two_mul_VPlus_le_VMinus` and
  `PaperLib.Dynamics.Nonautonomous.iteratedFDeriv_fMinus_eq_zero_of_two_mul_VMinus_le_VPlus`:
  vanishing of all spatial derivatives up to order $k$ outside the strict Lyapunov cones, handled on
  the cone boundary via projection-scaled sequences $c_n P(\tau) w + Q(\tau) w$.
- `PaperLib.Dynamics.Nonautonomous.exists_cutoff_radius_flatConjG₂_properties`: for sufficiently
  small cutoff radius $0 < \rho \le \rho_0$, $G_2(t, \cdot)$ is globally $C^{\max(\ell, 1)}$ with
  $G_2(t, 0) = 0$, satisfies $\|D_z G_2(t, z) - \mathrm{Id}\| \le 1/2$ uniformly for
  $t \in \mathbb{R}$ and $z \in B_1(0)$, intertwines
  $T(t, s) G_2(s, z) = G_2(t, \overline{U}(t, s) z)$ identically, and is jointly continuous on
  $\mathbb{R} \times E$.
- `PaperLib.Dynamics.Nonautonomous.flatConjG₂_zero_perturbation` and
  `PaperLib.Dynamics.Nonautonomous.lt_flatConjFlatnessOrder_of_pos`:
  identity evaluation at zero perturbation and strict lower bound for `flatConjFlatnessOrder`.

## References

- Shlomo Sternberg, *On the Structure of Local Homeomorphisms of Euclidean $n$-Space, II*, American
  Journal of Mathematics 80 (1958), 623–631, DOI `10.2307/2372774`.
- Stefan Siegmund, *Normal Forms for Nonautonomous Differential Equations*, Journal of Differential
  Equations 178 (2002), 541–573, DOI `10.1006/jdeq.2000.4008`.
- Hildebrando M. Rodrigues and Joan Solà-Morales, *Smooth Linearization for a Saddle on Banach
  Spaces*, Journal of Dynamics and Differential Equations 16 (2004), 767–793,
  DOI `10.1007/s10884-004-6116-9`.
- Luis Barreira and Claudia Valls, *Stability of Nonautonomous Differential Equations*, Lecture
  Notes in Mathematics 1926, Springer, Berlin, 2007, DOI `10.1007/978-3-540-74775-8`.
-/

public section

open Dynamics Filter Function MeasureTheory Set
open scoped ContDiff Interval NNReal Pointwise Topology

namespace PaperLib.Dynamics.Nonautonomous

/-! ### 1. Explicit flatness order threshold $k(\ell, K, a, \nu)$ -/

section FlatnessOrder

/-- Explicit flatness threshold $k(\ell, K, a, \nu)$ balancing linear growth constants $(K, a)$
against an exponential dichotomy decay rate $\nu > 0$ for $C^{\max(\ell, 1)}$ sector-integral
estimates. -/
@[expose]
noncomputable def flatConjFlatnessOrder (ℓ : ℕ) (K a ν : ℝ) : ℕ :=
  max ℓ 1 + 1 + Nat.ceil ((max a 1 + ((max ℓ 1 : ℕ) : ℝ) * (max a 1 + max K 1 + 1) + 1) / (ν / 4))

/-- Unfolding formula for `flatConjFlatnessOrder`. -/
lemma flatConjFlatnessOrder_def (ℓ : ℕ) (K a ν : ℝ) :
    flatConjFlatnessOrder ℓ K a ν =
      max ℓ 1 + 1 +
        Nat.ceil ((max a 1 + ((max ℓ 1 : ℕ) : ℝ) * (max a 1 + max K 1 + 1) + 1) / (ν / 4)) :=
  rfl

lemma le_flatConjFlatnessOrder (ℓ : ℕ) (K a ν : ℝ) :
    max ℓ 1 + 1 ≤ flatConjFlatnessOrder ℓ K a ν :=
  Nat.le_add_right _ _

lemma ell_le_flatConjFlatnessOrder (ℓ : ℕ) (K a ν : ℝ) :
    ℓ ≤ flatConjFlatnessOrder ℓ K a ν :=
  (le_max_left ℓ 1).trans ((Nat.le_succ _).trans (le_flatConjFlatnessOrder ℓ K a ν))

lemma one_le_flatConjFlatnessOrder (ℓ : ℕ) (K a ν : ℝ) :
    1 ≤ flatConjFlatnessOrder ℓ K a ν :=
  (le_max_right ℓ 1).trans ((Nat.le_succ _).trans (le_flatConjFlatnessOrder ℓ K a ν))

/-- General decay-rate threshold inequality: for an arbitrary decay rate `δ > 0`, upper growth
bound `g ≤ G`, and indices `i ≤ m` with `m + 1 + Nat.ceil ((G + 1) / δ) ≤ k`, the net exponent
satisfies `g - (k - i) * δ ≤ -1`. -/
lemma growth_sub_decay_le_neg_one {m k i : ℕ} {g G δ : ℝ}
    (hδ : 0 < δ) (hgG : g ≤ G) (hi : i ≤ m)
    (hk : m + 1 + Nat.ceil ((G + 1) / δ) ≤ k) :
    g - ((k - i : ℕ) : ℝ) * δ ≤ -1 := by
  have hceil_le : Nat.ceil ((G + 1) / δ) ≤ k - i := by omega
  have hdiv_le : (G + 1) / δ ≤ ((k - i : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  have hmul := (div_le_iff₀ hδ).mp hdiv_le
  linarith

/-- Key exponent inequality: for $k \ge \text{flatConjFlatnessOrder}(\ell, K, a, \nu)$, $\nu > 0$,
$K \ge 1$, $a \ge 1$, and $i, j \le \max(\ell, 1)$, the combined growth rate satisfies
$a + j (a + K + 1) - (k - i) (\nu / 4) \le -1$. -/
lemma flatConjFlatnessOrder_exponent_le_neg_one {ℓ k i j : ℕ} {K a ν : ℝ}
    (hK1 : 1 ≤ K) (ha1 : 1 ≤ a) (hν : 0 < ν) (hk : flatConjFlatnessOrder ℓ K a ν ≤ k)
    (hi : i ≤ max ℓ 1) (hj : j ≤ max ℓ 1) :
    a + (j : ℝ) * (a + K + 1) - ((k - i : ℕ) : ℝ) * (ν / 4) ≤ -1 := by
  have hk' :
      max ℓ 1 + 1 + Nat.ceil ((a + ((max ℓ 1 : ℕ) : ℝ) * (a + K + 1) + 1) / (ν / 4)) ≤ k := by
    rwa [flatConjFlatnessOrder_def, max_eq_left hK1, max_eq_left ha1] at hk
  have hgG : a + (j : ℝ) * (a + K + 1) ≤ a + ((max ℓ 1 : ℕ) : ℝ) * (a + K + 1) := by
    have hj' : (j : ℝ) ≤ ((max ℓ 1 : ℕ) : ℝ) := Nat.cast_le.mpr hj
    nlinarith
  exact growth_sub_decay_le_neg_one (by positivity : 0 < ν / 4) hgG hi hk'

end FlatnessOrder

/-! ### 2. Sector-cone vanishing of iterated derivatives of $f^+$ and $f^-$ -/

section ConeSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma P_Q_apply_eq_zero (D : FlatConjLyapEquiv E) (t : ℝ) (w : E) :
    D.P t (D.Q t w) = 0 := by
  have hPP : D.P t (D.P t w) = D.P t w := DFunLike.congr_fun (D.hidem t).eq w
  change D.P t ((ContinuousLinearMap.id ℝ E - D.P t) w) = 0
  rw [sub_apply, ContinuousLinearMap.id_apply, map_sub, hPP, sub_self]

private lemma Q_P_apply_eq_zero (D : FlatConjLyapEquiv E) (t : ℝ) (w : E) :
    D.Q t (D.P t w) = 0 := by
  have hPP : D.P t (D.P t w) = D.P t w := DFunLike.congr_fun (D.hidem t).eq w
  change (ContinuousLinearMap.id ℝ E - D.P t) (D.P t w) = 0
  rw [sub_apply, ContinuousLinearMap.id_apply, hPP, sub_self]

private lemma Q_idem_apply (D : FlatConjLyapEquiv E) (t : ℝ) (w : E) :
    D.Q t (D.Q t w) = D.Q t w :=
  DFunLike.congr_fun (D.Q_idem t).eq w

private lemma VPlus_smul_P_add_Q (D : FlatConjLyapEquiv E) (t c : ℝ) (w : E) :
    D.VPlus t (c • D.P t w + D.Q t w) = c ^ 2 * D.VPlus t w := by
  have hP : D.P t (c • D.P t w + D.Q t w) = D.P t (c • w) := by
    have hPP : D.P t (D.P t w) = D.P t w := DFunLike.congr_fun (D.hidem t).eq w
    rw [map_add, map_smul, hPP, P_Q_apply_eq_zero D, add_zero, map_smul]
  rw [← D.VPlus_smul, D.VPlus_eq_integral, D.VPlus_eq_integral, hP]

private lemma VMinus_P_add_Q (D : FlatConjLyapEquiv E) (t : ℝ) (c : ℝ) (w : E) :
    D.VMinus t (c • D.P t w + D.Q t w) = D.VMinus t w := by
  have hQ : D.Q t (c • D.P t w + D.Q t w) = D.Q t w := by
    rw [map_add, map_smul, Q_P_apply_eq_zero D, smul_zero, zero_add, Q_idem_apply D]
  rw [D.VMinus_eq_integral, D.VMinus_eq_integral, hQ]

private lemma VPlus_P_add_smul_Q (D : FlatConjLyapEquiv E) (t c : ℝ) (w : E) :
    D.VPlus t (D.P t w + c • D.Q t w) = D.VPlus t w := by
  have hP : D.P t (D.P t w + c • D.Q t w) = D.P t w := by
    have hPP : D.P t (D.P t w) = D.P t w := DFunLike.congr_fun (D.hidem t).eq w
    rw [map_add, hPP, map_smul, P_Q_apply_eq_zero D, smul_zero, add_zero]
  rw [D.VPlus_eq_integral, D.VPlus_eq_integral, hP]

private lemma VMinus_P_add_smul_Q (D : FlatConjLyapEquiv E) (t c : ℝ) (w : E) :
    D.VMinus t (D.P t w + c • D.Q t w) = c ^ 2 * D.VMinus t w := by
  have hQ : D.Q t (D.P t w + c • D.Q t w) = D.Q t (c • w) := by
    rw [map_add, Q_P_apply_eq_zero D, zero_add, map_smul, Q_idem_apply D, map_smul]
  rw [← D.VMinus_smul, D.VMinus_eq_integral, D.VMinus_eq_integral, hQ]

/-- Outside the strict forward sector $\{V_- < 2 V_+\}$, every spatial derivative of
$f^+(\tau, \cdot)$ up to order $k$ vanishes. -/
theorem iteratedFDeriv_fPlus_eq_zero_of_two_mul_VPlus_le_VMinus (D : FlatConjLyapEquiv E)
    {ρ : ℝ} {f_hat : ℝ → E → E} {τ : ℝ} {k : ℕ}
    (hcd : ContDiff ℝ (k : ℕ) (D.fPlus ρ f_hat τ))
    (h0_deriv : ∀ j ≤ k, iteratedFDeriv ℝ j (D.fPlus ρ f_hat τ) 0 = 0)
    {w : E} (hcone : 2 * D.VPlus τ w ≤ D.VMinus τ w) {j : ℕ} (hj : j ≤ k) :
    iteratedFDeriv ℝ j (D.fPlus ρ f_hat τ) w = 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact h0_deriv j hj
  · have hzero_strict : ∀ y : E, y ≠ 0 → 2 * D.VPlus τ y < D.VMinus τ y →
        iteratedFDeriv ℝ j (D.fPlus ρ f_hat τ) y = 0 := fun y hy hlt ↦ by
      have hopen : IsOpen {x : E | x ≠ 0 ∧ 2 * D.VPlus τ x < D.VMinus τ x} :=
        isOpen_ne.inter (isOpen_lt (continuous_const.mul (D.contDiff_VPlus τ).continuous)
          (D.contDiff_VMinus τ).continuous)
      have hev : D.fPlus ρ f_hat τ =ᶠ[𝓝 y] fun _ ↦ (0 : E) := by
        filter_upwards [hopen.mem_nhds ⟨hy, hlt⟩] with x hx
        have hpos := D.VPlus_add_VMinus_pos (t := τ) hx.1
        have hrat : 2 / 3 ≤ D.VMinus τ x / (D.VPlus τ x + D.VMinus τ x) := by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hpos]; linarith [hx.2]
        change D.sectorOmega τ x • flatConjCutoff ρ f_hat τ x = 0
        rw [D.sectorOmega_of_ne hx.1, flatConjThetaSector_eq_zero hrat, zero_smul]
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]; simp
    rcases lt_or_eq_of_le hcone with hlt | heq
    · exact hzero_strict w hw hlt
    · have hsum_pos := D.VPlus_add_VMinus_pos (t := τ) hw
      have hVP_pos : 0 < D.VPlus τ w := by linarith
      set c_seq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
      set w_seq : ℕ → E := fun n ↦ c_seq n • D.P τ w + D.Q τ w
      have hc_tend : Tendsto c_seq atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (Tendsto.inv_tendsto_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
        simpa only [sub_zero] using h1
      have hw_tend : Tendsto w_seq atTop (𝓝 w) := by
        have hw_decomp : (1 : ℝ) • D.P τ w + D.Q τ w = w := by
          change (1 : ℝ) • D.P τ w + (ContinuousLinearMap.id ℝ E - D.P τ) w = w
          rw [one_smul, sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
        simpa only [hw_decomp] using
          (hc_tend.smul_const (D.P τ w)).add (tendsto_const_nhds (x := D.Q τ w))
      have hcont := hcd.continuous_iteratedFDeriv (by exact_mod_cast hj)
      have hseq_zero : ∀ n : ℕ, iteratedFDeriv ℝ j (D.fPlus ρ f_hat τ) (w_seq n) = 0 := fun n ↦ by
        have hc_lt1 : c_seq n < 1 := by
          have : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
          dsimp only [c_seq]; linarith
        have hc_pos : 0 < c_seq n := by
          have hle_half : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
            rw [inv_le_comm₀ (by positivity) (by norm_num)]
            linarith [Nat.cast_nonneg (α := ℝ) n]
          dsimp only [c_seq]; linarith
        have hVM_wn : D.VMinus τ (w_seq n) = D.VMinus τ w := VMinus_P_add_Q D τ (c_seq n) w
        have hVP_wn : D.VPlus τ (w_seq n) = (c_seq n) ^ 2 * D.VPlus τ w :=
          VPlus_smul_P_add_Q D τ (c_seq n) w
        have hwn_ne : w_seq n ≠ 0 := by
          intro h0
          have hvm0 : D.VMinus τ (w_seq n) = 0 := by
            rw [h0, ← zero_smul ℝ (0 : E), D.VMinus_smul]; ring
          linarith
        refine hzero_strict (w_seq n) hwn_ne ?_
        have hsq_lt : (c_seq n) ^ 2 < 1 := by nlinarith
        nlinarith
      have htend0 : Tendsto (fun n ↦ iteratedFDeriv ℝ j (D.fPlus ρ f_hat τ) (w_seq n))
          atTop (𝓝 0) := by
        simp_rw [hseq_zero]; exact tendsto_const_nhds
      exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hw_tend) htend0

/-- Outside the strict backward sector $\{V_+ < 2 V_-\}$, every spatial derivative of
$f^-(\tau, \cdot)$ up to order $k$ vanishes. -/
theorem iteratedFDeriv_fMinus_eq_zero_of_two_mul_VMinus_le_VPlus (D : FlatConjLyapEquiv E)
    {ρ : ℝ} {f_hat : ℝ → E → E} {τ : ℝ} {k : ℕ}
    (hcd : ContDiff ℝ (k : ℕ) (D.fMinus ρ f_hat τ))
    (h0_deriv : ∀ j ≤ k, iteratedFDeriv ℝ j (D.fMinus ρ f_hat τ) 0 = 0)
    {w : E} (hcone : 2 * D.VMinus τ w ≤ D.VPlus τ w) {j : ℕ} (hj : j ≤ k) :
    iteratedFDeriv ℝ j (D.fMinus ρ f_hat τ) w = 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact h0_deriv j hj
  · have hzero_strict : ∀ y : E, y ≠ 0 → 2 * D.VMinus τ y < D.VPlus τ y →
        iteratedFDeriv ℝ j (D.fMinus ρ f_hat τ) y = 0 := fun y hy hlt ↦ by
      have hopen : IsOpen {x : E | x ≠ 0 ∧ 2 * D.VMinus τ x < D.VPlus τ x} :=
        isOpen_ne.inter (isOpen_lt (continuous_const.mul (D.contDiff_VMinus τ).continuous)
          (D.contDiff_VPlus τ).continuous)
      have hev : D.fMinus ρ f_hat τ =ᶠ[𝓝 y] fun _ ↦ (0 : E) := by
        filter_upwards [hopen.mem_nhds ⟨hy, hlt⟩] with x hx
        have hpos := D.VPlus_add_VMinus_pos (t := τ) hx.1
        have hrat : D.VMinus τ x / (D.VPlus τ x + D.VMinus τ x) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]; linarith [hx.2]
        change (1 - D.sectorOmega τ x) • flatConjCutoff ρ f_hat τ x = 0
        rw [D.sectorOmega_of_ne hx.1, flatConjThetaSector_eq_one hrat, sub_self, zero_smul]
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]; simp
    rcases lt_or_eq_of_le hcone with hlt | heq
    · exact hzero_strict w hw hlt
    · have hsum_pos := D.VPlus_add_VMinus_pos (t := τ) hw
      have hVM_pos : 0 < D.VMinus τ w := by linarith
      set c_seq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
      set w_seq : ℕ → E := fun n ↦ D.P τ w + c_seq n • D.Q τ w
      have hc_tend : Tendsto c_seq atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (Tendsto.inv_tendsto_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
        simpa only [sub_zero] using h1
      have hw_tend : Tendsto w_seq atTop (𝓝 w) := by
        have hw_decomp : D.P τ w + (1 : ℝ) • D.Q τ w = w := by
          change D.P τ w + (1 : ℝ) • (ContinuousLinearMap.id ℝ E - D.P τ) w = w
          rw [one_smul, sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
        simpa only [hw_decomp] using
          (tendsto_const_nhds (x := D.P τ w)).add (hc_tend.smul_const (D.Q τ w))
      have hcont := hcd.continuous_iteratedFDeriv (by exact_mod_cast hj)
      have hseq_zero : ∀ n : ℕ, iteratedFDeriv ℝ j (D.fMinus ρ f_hat τ) (w_seq n) = 0 := fun n ↦ by
        have hc_lt1 : c_seq n < 1 := by
          have : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
          dsimp only [c_seq]; linarith
        have hc_pos : 0 < c_seq n := by
          have hle_half : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
            rw [inv_le_comm₀ (by positivity) (by norm_num)]
            linarith [Nat.cast_nonneg (α := ℝ) n]
          dsimp only [c_seq]; linarith
        have hVP_wn : D.VPlus τ (w_seq n) = D.VPlus τ w := VPlus_P_add_smul_Q D τ (c_seq n) w
        have hVM_wn : D.VMinus τ (w_seq n) = (c_seq n) ^ 2 * D.VMinus τ w :=
          VMinus_P_add_smul_Q D τ (c_seq n) w
        have hwn_ne : w_seq n ≠ 0 := by
          intro h0
          have hvp0 : D.VPlus τ (w_seq n) = 0 := by
            rw [h0, ← zero_smul ℝ (0 : E), D.VPlus_smul]; ring
          linarith
        refine hzero_strict (w_seq n) hwn_ne ?_
        have hsq_lt : (c_seq n) ^ 2 < 1 := by nlinarith
        nlinarith
      have htend0 : Tendsto (fun n ↦ iteratedFDeriv ℝ j (D.fMinus ρ f_hat τ) (w_seq n))
          atTop (𝓝 0) := by
        simp_rw [hseq_zero]; exact tendsto_const_nhds
      exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hw_tend) htend0

end ConeSupport

/-! ### 3. Improper Bochner integral conjugacy map $G_2(t, z)$ and its $C^{\max(\ell, 1)}$ API -/

section SectorConjugacyMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Measurability and pointwise Faà di Bruno decay bound on `Ioi t` (when `sg = 1`) or `Iic t`
(when `sg = -1`) for `z ↦ T(t, τ)(f_sec(τ, U(τ, t) z))` when `f_sec` vanishes outside a strict
exponentially decaying cone along `U(τ, t) z`. -/
private lemma flatConj_sector_integrand_estimates {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsInvertibleWholeLineEvol T) {K a γ₀ C_cdc : ℝ}
    (hK : 0 < K) (hK1 : 1 ≤ K) (ha1 : 1 ≤ a) (hγ₀ : 0 < γ₀)
    (hbound : ∀ t s : ℝ, ‖T t s‖ ≤ K * Real.exp (a * |t - s|))
    {ℓ k : ℕ} (hk : flatConjFlatnessOrder ℓ K a γ₀ ≤ k)
    {f_sec : ℝ → E → E} {Csec : ℕ → ℝ} (hCsec_nn : ∀ i, 0 ≤ Csec i) {M ρ : ℝ}
    (hM_nn : 0 ≤ M) (hρ : 0 < ρ)
    (hf_meas : ∀ y : E, AEStronglyMeasurable (fun τ ↦ f_sec τ y) volume)
    (hf_diff : ∀ᵐ τ ∂volume, ContDiff ℝ (k : ℕ) (f_sec τ))
    (hf_bd : ∀ᵐ τ ∂volume, ∀ i ≤ k, ∀ w : E,
      ‖iteratedFDeriv ℝ i (f_sec τ) w‖ ≤ Csec i * M * ρ * ‖w‖ ^ (k - i))
    {U : ℝ → ℝ → E → E} (hU_cd : ∀ τ t : ℝ, ContDiff ℝ ((max ℓ 1 : ℕ) : ℕ∞) (U τ t))
    (hU_cont_z : ∀ t : ℝ, ∀ y : E, Continuous (fun τ ↦ U τ t y))
    (hU_d1 : ∀ τ t : ℝ, ∀ z : E,
      ‖iteratedFDeriv ℝ 1 (U τ t) z‖ ≤ K * Real.exp ((a + K + 1) * |τ - t|))
    {B_fl : ℝ} (hB_fl_ge1 : 1 ≤ B_fl)
    (hU_fl_bd : ∀ j, 1 ≤ j → j ≤ max ℓ 1 → ∀ τ t : ℝ, ∀ z : E,
      ‖iteratedFDeriv ℝ j (U τ t) z‖ ≤ B_fl * Real.exp ((j : ℝ) * (a + K + 1) * |τ - t|))
    {S : ℝ → Set ℝ}
    (hcone_or_zero : ∀ t : ℝ, ∀ᵐ τ ∂volume.restrict (S t), ∀ z : E,
      (‖U τ t z‖ ≤ C_cdc * Real.exp (-(γ₀ / 4) * |τ - t|) * ‖z‖) ∨
        (∀ i ≤ k, iteratedFDeriv ℝ i (f_sec τ) (U τ t z) = 0)) :
    let m := max ℓ 1
    let C_sec_max := 1 + ∑ i ∈ Finset.range (m + 1), Csec i
    let C_dom := K * ((Finset.univ (α := OrderedFinpartition m)).card + 1 +
      ∑ j ∈ Finset.range (m + 1), (Finset.univ (α := OrderedFinpartition j)).card) *
      C_sec_max * M * max C_cdc 1 ^ k * B_fl ^ m
    let C_g1 := K ^ 2 * Csec 1 * M * max C_cdc 1 ^ (k - 1) + 1
    ∀ t : ℝ,
      (∀ j ≤ m, ∀ z : E,
        AEStronglyMeasurable (fun τ ↦ iteratedFDeriv ℝ j (fun y ↦ T t τ (f_sec τ (U τ t y))) z)
          (volume.restrict (S t))) ∧
      (∀ᵐ τ ∂volume.restrict (S t), ∀ z : E,
        (∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y ↦ T t τ (f_sec τ (U τ t y))) z‖ ≤
          C_dom * ρ * max ‖z‖ 1 ^ k * Real.exp (-|τ - t|)) ∧
        (z ∈ Metric.ball (0 : E) 1 →
          ‖iteratedFDeriv ℝ 1 (fun y ↦ T t τ (f_sec τ (U τ t y))) z‖ ≤
            C_g1 * ρ * Real.exp (-|τ - t|))) := by
  intro m C_sec_max C_dom C_g1 t
  have hm1 : 1 ≤ m := le_max_right ℓ 1
  have hmk1 : m + 1 ≤ k := (le_flatConjFlatnessOrder ℓ K a γ₀).trans hk
  have hC_sec_nn : 0 ≤ C_sec_max := by
    have : 0 ≤ ∑ i ∈ Finset.range (m + 1), Csec i := Finset.sum_nonneg fun i _ ↦ hCsec_nn i
    dsimp only [C_sec_max]; linarith
  let F (τ : ℝ) (y : E) : E := T t τ (f_sec τ (U τ t y))
  have hF_meas0 : ∀ y : E, AEStronglyMeasurable (fun τ ↦ F τ y) volume := fun y ↦ by
    have hcomp := (hU_cont_z t y).aestronglyMeasurable.apply_of_forall_of_continuousAt hf_meas
      (hf_diff.mono fun _ hτ ↦ hτ.continuous.continuousAt)
    exact (ContinuousLinearMap.id ℝ
      (E →L[ℝ] E)).isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      ((flatConj_continuous_evol_snd hT t).aestronglyMeasurable.prodMk hcomp)
  have hF_diff : ∀ᵐ τ ∂volume, ContDiff ℝ (m : ℕ∞) (F τ) := by
    filter_upwards [hf_diff] with τ hτ
    have hmk_le : (m : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast (Nat.le_succ m).trans hmk1
    exact (T t τ).contDiff.comp ((hτ.of_le (mod_cast hmk_le)).comp (hU_cd τ t))
  refine ⟨fun j hj z ↦ (aestronglyMeasurable_iteratedFDeriv_of_contDiff_ae
    hF_meas0 hF_diff hj z).restrict, ?_⟩
  filter_upwards [ae_restrict_of_ae hf_diff, ae_restrict_of_ae hf_bd, hcone_or_zero t]
    with τ hτ_cd hτ_bd hτ_cone z
  have habs_sym : |t - τ| = |τ - t| := abs_sub_comm t τ
  have hf_cone_bd : ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (f_sec τ) (U τ t z)‖ ≤
        Csec i * M * ρ * (max C_cdc 1 ^ (k - i) * max ‖z‖ 1 ^ k) *
          Real.exp (-((k - i : ℕ) : ℝ) * (γ₀ / 4) * |τ - t|) := by
    intro i hi
    rcases hτ_cone z with hdec | hzero
    · have hsec_i := hτ_bd i (hi.trans (by omega)) (U τ t z)
      have hdec' : ‖U τ t z‖ ≤ max C_cdc 1 * max ‖z‖ 1 * Real.exp (-(γ₀ / 4) * |τ - t|) := by
        calc ‖U τ t z‖
            ≤ C_cdc * Real.exp (-(γ₀ / 4) * |τ - t|) * ‖z‖ := hdec
          _ ≤ max C_cdc 1 * Real.exp (-(γ₀ / 4) * |τ - t|) * max ‖z‖ 1 :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
                (le_max_left _ _) (norm_nonneg _) (by positivity)
          _ = max C_cdc 1 * max ‖z‖ 1 * Real.exp (-(γ₀ / 4) * |τ - t|) := by ring
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hdec' (k - i)
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at hpow
      have hz_pow : max ‖z‖ 1 ^ (k - i) ≤ max ‖z‖ 1 ^ k :=
        pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le k i)
      have hexp_eq : Real.exp ((k - i : ℕ) * (-(γ₀ / 4) * |τ - t|)) =
          Real.exp (-((k - i : ℕ) : ℝ) * (γ₀ / 4) * |τ - t|) := by
        congr 1; ring
      rw [hexp_eq] at hpow
      refine hsec_i.trans ?_
      calc Csec i * M * ρ * ‖U τ t z‖ ^ (k - i)
          ≤ Csec i * M * ρ * (max C_cdc 1 ^ (k - i) * max ‖z‖ 1 ^ (k - i) *
              Real.exp (-((k - i : ℕ) : ℝ) * (γ₀ / 4) * |τ - t|)) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg (hCsec_nn i) hM_nn) hρ.le)
        _ ≤ Csec i * M * ρ * (max C_cdc 1 ^ (k - i) * max ‖z‖ 1 ^ k *
              Real.exp (-((k - i : ℕ) : ℝ) * (γ₀ / 4) * |τ - t|)) := by
            gcongr
            exact mul_nonneg (mul_nonneg (hCsec_nn i) hM_nn) hρ.le
        _ = Csec i * M * ρ * (max C_cdc 1 ^ (k - i) * max ‖z‖ 1 ^ k) *
              Real.exp (-((k - i : ℕ) : ℝ) * (γ₀ / 4) * |τ - t|) := by ring
    · rw [hzero i (hi.trans (by omega)), norm_zero]
      have := hCsec_nn i; positivity
  refine ⟨fun j hj ↦ ?_, fun hz_ball ↦ ?_⟩
  · have hj_le_k : (j : ℕ∞ω) ≤ (k : ℕ) := by exact_mod_cast (hj.trans (by omega))
    have hcomp_T : iteratedFDeriv ℝ j (F τ) z =
        (T t τ).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (fun y ↦ f_sec τ (U τ t y)) z) :=
      (T t τ).iteratedFDeriv_comp_left
        ((hτ_cd.of_le hj_le_k).contDiffAt.comp z ((hU_cd τ t).contDiffAt.of_le (mod_cast hj)))
        le_rfl
    have hfaa : iteratedFDeriv ℝ j (fun y ↦ f_sec τ (U τ t y)) z =
        ∑ p : OrderedFinpartition j,
          p.compAlongOrderedFinpartition
            (iteratedFDeriv ℝ p.length (f_sec τ) (U τ t z))
            (fun r ↦ iteratedFDeriv ℝ (p.partSize r) (U τ t) z) :=
      iteratedFDeriv_comp ((hτ_cd.of_le hj_le_k).contDiffAt)
        ((hU_cd τ t).contDiffAt.of_le (mod_cast hj)) le_rfl
    change ‖iteratedFDeriv ℝ j (F τ) z‖ ≤ _
    rw [hcomp_T]
    refine ((T t τ).norm_compContinuousMultilinearMap_le _).trans ?_
    have hT_le : ‖T t τ‖ ≤ K * Real.exp (a * |τ - t|) := by
      simpa only [habs_sym] using hbound t τ
    rw [hfaa]
    have hsum_le : ‖∑ p : OrderedFinpartition j,
          p.compAlongOrderedFinpartition
            (iteratedFDeriv ℝ p.length (f_sec τ) (U τ t z))
            (fun r ↦ iteratedFDeriv ℝ (p.partSize r) (U τ t) z)‖ ≤
        ((Finset.univ (α := OrderedFinpartition j)).card : ℝ) *
          C_sec_max * M * ρ * max C_cdc 1 ^ k * max ‖z‖ 1 ^ k * B_fl ^ m *
          Real.exp ((-1 - a) * |τ - t|) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p : OrderedFinpartition j,
            ‖p.compAlongOrderedFinpartition
              (iteratedFDeriv ℝ p.length (f_sec τ) (U τ t z))
              (fun r ↦ iteratedFDeriv ℝ (p.partSize r) (U τ t) z)‖
          ≤ ∑ _p : OrderedFinpartition j,
              C_sec_max * M * ρ * max C_cdc 1 ^ k * max ‖z‖ 1 ^ k * B_fl ^ m *
                Real.exp ((-1 - a) * |τ - t|) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            refine (p.norm_compAlongOrderedFinpartition_le _ _).trans ?_
            have hp_len : p.length ≤ m := p.length_le.trans hj
            have hf_p := hf_cone_bd p.length hp_len
            have hprod_p : ∏ r : Fin p.length,
                  ‖iteratedFDeriv ℝ (p.partSize r) (U τ t) z‖ ≤
                B_fl ^ m * Real.exp ((j : ℝ) * (a + K + 1) * |τ - t|) := by
              calc ∏ r : Fin p.length, ‖iteratedFDeriv ℝ (p.partSize r) (U τ t) z‖
                  ≤ ∏ r : Fin p.length,
                      (B_fl * Real.exp ((p.partSize r : ℝ) * (a + K + 1) * |τ - t|)) := by
                    gcongr with r
                    exact hU_fl_bd (p.partSize r) (p.partSize_pos r) ((p.partSize_le r).trans hj)
                      τ t z
                _ = B_fl ^ p.length * Real.exp
                      ((∑ r : Fin p.length, (p.partSize r : ℝ)) * (a + K + 1) * |τ - t|) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                      Fintype.card_fin, ← Real.exp_sum, Finset.sum_mul, Finset.sum_mul]
                _ ≤ B_fl ^ m * Real.exp ((j : ℝ) * (a + K + 1) * |τ - t|) := by
                    have hsum_ps : ∑ r : Fin p.length, (p.partSize r : ℝ) = (j : ℝ) := by
                      exact_mod_cast orderedFinpartition_sum_partSize p
                    rw [hsum_ps]
                    exact mul_le_mul_of_nonneg_right
                      (pow_le_pow_right₀ hB_fl_ge1 hp_len) (Real.exp_pos _).le
            have hCsec_le : Csec p.length ≤ C_sec_max := by
              have hs := Finset.single_le_sum (fun i _ ↦ hCsec_nn i)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hp_len))
              dsimp only [C_sec_max]; linarith
            have hcdc_le : max C_cdc 1 ^ (k - p.length) ≤ max C_cdc 1 ^ k :=
              pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le k p.length)
            have hexp_rate := flatConjFlatnessOrder_exponent_le_neg_one hK1 ha1 hγ₀ hk hp_len hj
            have hexp_prod :
                Real.exp (-((k - p.length : ℕ) : ℝ) * (γ₀ / 4) * |τ - t|) *
                  Real.exp ((j : ℝ) * (a + K + 1) * |τ - t|) ≤
                Real.exp ((-1 - a) * |τ - t|) := by
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have h_nn : 0 ≤ |τ - t| := abs_nonneg _
              nlinarith
            calc ‖iteratedFDeriv ℝ p.length (f_sec τ) (U τ t z)‖ *
                  ∏ r : Fin p.length, ‖iteratedFDeriv ℝ (p.partSize r) (U τ t) z‖
                ≤ (Csec p.length * M * ρ * (max C_cdc 1 ^ (k - p.length) * max ‖z‖ 1 ^ k) *
                    Real.exp (-((k - p.length : ℕ) : ℝ) * (γ₀ / 4) * |τ - t|)) *
                  (B_fl ^ m * Real.exp ((j : ℝ) * (a + K + 1) * |τ - t|)) :=
                  mul_le_mul hf_p hprod_p (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                    (by have := hCsec_nn p.length; positivity)
              _ = (Csec p.length * max C_cdc 1 ^ (k - p.length)) *
                    (M * ρ * max ‖z‖ 1 ^ k * B_fl ^ m) *
                    (Real.exp (-((k - p.length : ℕ) : ℝ) * (γ₀ / 4) * |τ - t|) *
                      Real.exp ((j : ℝ) * (a + K + 1) * |τ - t|)) := by ring
              _ ≤ (C_sec_max * max C_cdc 1 ^ k) *
                    (M * ρ * max ‖z‖ 1 ^ k * B_fl ^ m) *
                    Real.exp ((-1 - a) * |τ - t|) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right
                    (mul_le_mul hCsec_le hcdc_le (by positivity) hC_sec_nn) (by positivity))
                    hexp_prod (by positivity) (by positivity)
              _ = C_sec_max * M * ρ * max C_cdc 1 ^ k * max ‖z‖ 1 ^ k * B_fl ^ m *
                    Real.exp ((-1 - a) * |τ - t|) := by ring
        _ = ((Finset.univ (α := OrderedFinpartition j)).card : ℝ) *
              C_sec_max * M * ρ * max C_cdc 1 ^ k * max ‖z‖ 1 ^ k * B_fl ^ m *
              Real.exp ((-1 - a) * |τ - t|) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hcard_le : ((Finset.univ (α := OrderedFinpartition j)).card : ℝ) ≤
        (Finset.univ (α := OrderedFinpartition m)).card + 1 +
          ∑ i ∈ Finset.range (m + 1), (Finset.univ (α := OrderedFinpartition i)).card := by
      have hs : ((Finset.univ (α := OrderedFinpartition j)).card : ℝ) ≤
          ∑ i ∈ Finset.range (m + 1), ((Finset.univ (α := OrderedFinpartition i)).card : ℝ) :=
        Finset.single_le_sum
          (f := fun i : ℕ ↦ ((Finset.univ (α := OrderedFinpartition i)).card : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      have hpos : (0 : ℝ) ≤ (Finset.univ (α := OrderedFinpartition m)).card + 1 := by positivity
      push_cast at hs ⊢; linarith
    have hexp_cancel : Real.exp (a * |τ - t|) * Real.exp ((-1 - a) * |τ - t|) =
        Real.exp (-|τ - t|) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖T t τ‖ * ‖∑ p : OrderedFinpartition j,
          p.compAlongOrderedFinpartition
            (iteratedFDeriv ℝ p.length (f_sec τ) (U τ t z))
            (fun r ↦ iteratedFDeriv ℝ (p.partSize r) (U τ t) z)‖
        ≤ (K * Real.exp (a * |τ - t|)) *
            (((Finset.univ (α := OrderedFinpartition j)).card : ℝ) *
              C_sec_max * M * ρ * max C_cdc 1 ^ k * max ‖z‖ 1 ^ k * B_fl ^ m *
              Real.exp ((-1 - a) * |τ - t|)) :=
          mul_le_mul hT_le hsum_le (norm_nonneg _) (by positivity)
      _ ≤ C_dom * ρ * max ‖z‖ 1 ^ k *
            (Real.exp (a * |τ - t|) * Real.exp ((-1 - a) * |τ - t|)) := by
          dsimp only [C_dom]
          have hprod_nn : 0 ≤ K * C_sec_max * M * ρ * max C_cdc 1 ^ k * max ‖z‖ 1 ^ k * B_fl ^ m *
              (Real.exp (a * |τ - t|) * Real.exp ((-1 - a) * |τ - t|)) := by positivity
          linarith [mul_le_mul_of_nonneg_right hcard_le hprod_nn]
      _ = C_dom * ρ * max ‖z‖ 1 ^ k * Real.exp (-|τ - t|) := by rw [hexp_cancel]
  · rw [mem_ball_zero_iff] at hz_ball
    have hz_max : max ‖z‖ 1 = 1 := max_eq_right hz_ball.le
    change ‖iteratedFDeriv ℝ 1 (F τ) z‖ ≤ _
    rw [norm_iteratedFDeriv_one]
    have hfd : fderiv ℝ (F τ) z =
        (T t τ).comp ((fderiv ℝ (f_sec τ) (U τ t z)).comp (fderiv ℝ (U τ t) z)) := by
      have hd1 : DifferentiableAt ℝ (U τ t) z :=
        (hU_cd τ t).differentiable (by exact_mod_cast (by omega : m ≠ 0)) z
      have hd2 : DifferentiableAt ℝ (f_sec τ) (U τ t z) :=
        hτ_cd.differentiable (by exact_mod_cast (by omega : k ≠ 0)) (U τ t z)
      change fderiv ℝ ((T t τ) ∘ (f_sec τ) ∘ (U τ t)) z = _
      rw [fderiv_comp z (T t τ).differentiableAt (hd2.comp z hd1), (T t τ).fderiv,
        fderiv_comp z hd2 hd1]
    rw [hfd]
    have hT_le : ‖T t τ‖ ≤ K * Real.exp (a * |τ - t|) := by
      simpa only [habs_sym] using hbound t τ
    have hf1 : ‖fderiv ℝ (f_sec τ) (U τ t z)‖ ≤
        Csec 1 * M * ρ * max C_cdc 1 ^ (k - 1) *
          Real.exp (-((k - 1 : ℕ) : ℝ) * (γ₀ / 4) * |τ - t|) := by
      rw [← norm_iteratedFDeriv_one]
      simpa only [hz_max, one_pow, mul_one] using hf_cone_bd 1 hm1
    have hU1 : ‖fderiv ℝ (U τ t) z‖ ≤ K * Real.exp ((a + K + 1) * |τ - t|) := by
      rw [← norm_iteratedFDeriv_one]; exact hU_d1 τ t z
    have hexp_rate := flatConjFlatnessOrder_exponent_le_neg_one hK1 ha1 hγ₀ hk hm1 hm1
    have hexp_le : Real.exp (a * |τ - t|) *
          Real.exp (-((k - 1 : ℕ) : ℝ) * (γ₀ / 4) * |τ - t|) *
          Real.exp ((a + K + 1) * |τ - t|) ≤
        Real.exp (-|τ - t|) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h_nn : 0 ≤ |τ - t| := abs_nonneg _
      push_cast at hexp_rate
      nlinarith
    calc ‖(T t τ).comp ((fderiv ℝ (f_sec τ) (U τ t z)).comp (fderiv ℝ (U τ t) z))‖
        ≤ ‖T t τ‖ * (‖fderiv ℝ (f_sec τ) (U τ t z)‖ * ‖fderiv ℝ (U τ t) z‖) :=
          ((T t τ).opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (K * Real.exp (a * |τ - t|)) *
            ((Csec 1 * M * ρ * max C_cdc 1 ^ (k - 1) *
              Real.exp (-((k - 1 : ℕ) : ℝ) * (γ₀ / 4) * |τ - t|)) *
              (K * Real.exp ((a + K + 1) * |τ - t|))) :=
          mul_le_mul hT_le (mul_le_mul hf1 hU1 (norm_nonneg _) (by have := hCsec_nn 1; positivity))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = (K ^ 2 * Csec 1 * M * max C_cdc 1 ^ (k - 1)) * ρ *
            (Real.exp (a * |τ - t|) *
              Real.exp (-((k - 1 : ℕ) : ℝ) * (γ₀ / 4) * |τ - t|) *
              Real.exp ((a + K + 1) * |τ - t|)) := by ring
      _ ≤ C_g1 * ρ * Real.exp (-|τ - t|) := by
          have hC_g1_nn : 0 ≤ C_g1 := by dsimp only [C_g1]; have := hCsec_nn 1; positivity
          refine mul_le_mul ?_ hexp_le (by positivity) (by positivity)
          dsimp only [C_g1]; linarith

/-- Explicit improper Bochner integral map
$G_2(t, z) = z + \int_t^{+\infty} T(t, \tau) f^+(\tau, \overline{U}(\tau, t) z)\,d\tau
- \int_{-\infty}^t T(t, \tau) f^-(\tau, \overline{U}(\tau, t) z)\,d\tau$
conjugating the localized $k$-flat flow $\overline{U}$ to the linear evolution family $T$. -/
@[expose]
noncomputable def flatConjG₂ (D : FlatConjLyapEquiv E) (ρ : ℝ) (f_hat : ℝ → E → E)
    (U_bar : ℝ → ℝ → E → E) (t : ℝ) (z : E) : E :=
  z + (∫ τ in Ioi t, D.T t τ (D.fPlus ρ f_hat τ (U_bar τ t z))) -
    (∫ τ in Iic t, D.T t τ (D.fMinus ρ f_hat τ (U_bar τ t z)))

/-- Unfolding formula for `flatConjG₂`. -/
lemma flatConjG₂_def (D : FlatConjLyapEquiv E) (ρ : ℝ) (f_hat : ℝ → E → E)
    (U_bar : ℝ → ℝ → E → E) (t : ℝ) (z : E) :
    flatConjG₂ D ρ f_hat U_bar t z =
      z + (∫ τ in Ioi t, D.T t τ (D.fPlus ρ f_hat τ (U_bar τ t z))) -
        (∫ τ in Iic t, D.T t τ (D.fMinus ρ f_hat τ (U_bar τ t z))) :=
  rfl

/-- Master analytical theorem for the sector-integral conjugacy map $G_2(t, z)$:
assuming $1 \le D.K$, $1 \le D.a$, $k \ge \text{flatConjFlatnessOrder}(\ell, D.K, D.a, D.\gamma_0)$,
and $\widehat{f} \in \mathcal{O}^{k+2}$ vanishing to order $k$ at $0$ a.e., there exists a cutoff
threshold $\rho_0 \in (0, 1]$ such that for every $0 < \rho \le \rho_0$, the cutoff perturbation
$\overline{f}_\rho = \chi_\rho \widehat{f}$ generates a unique global mild Carathéodory flow
$\overline{U}$, and for any mild Carathéodory flow $\overline{U}$ of $(D.T, \overline{f}_\rho)$:
1. $\overline{f}_\rho$ is globally $L$-Lipschitz a.e. with
   $L \le \min(1, D.\varepsilon_{\text{cone}})$;
2. $G_2(t, 0) = 0$ for all $t \in \mathbb{R}$;
3. $z \mapsto G_2(t, z)$ is globally $C^{\max(\ell, 1)}$ on $E$ for every $t \in \mathbb{R}$;
4. $\|D_z G_2(t, z) - \mathrm{Id}\| \le 1 / 2$ uniformly for all $t \in \mathbb{R}$ and
   $z \in B_1(0)$;
5. $D.T(t, s)(G_2(s, z)) = G_2(t, \overline{U}(t, s) z)$ identically for all $t, s \in \mathbb{R}$
   and $z \in E$;
6. $(t, z) \mapsto G_2(t, z)$ is jointly continuous on $\mathbb{R} \times E$. -/
theorem exists_cutoff_radius_flatConjG₂_properties (D : FlatConjLyapEquiv E)
    (hK1 : 1 ≤ D.K) (ha1 : 1 ≤ D.a) (ℓ k : ℕ)
    (hk : flatConjFlatnessOrder ℓ D.K D.a D.γ₀ ≤ k)
    {f_hat : ℝ → E → E} (hf_class : MemExpCaratheodoryClass (k + 2) f_hat)
    (hf_flat : ∀ᵐ t ∂volume, ∀ j ≤ k, iteratedFDeriv ℝ j (f_hat t) 0 = 0) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ρ₀ →
        (∃ L : ℝ, 0 ≤ L ∧ L ≤ min 1 D.coneEps ∧
          (∀ᵐ r ∂volume, ∀ x y : E,
            ‖flatConjCutoff ρ f_hat r x - flatConjCutoff ρ f_hat r y‖ ≤ L * ‖x - y‖) ∧
          (∃ U_bar : ℝ → ℝ → E → E, IsMildCaratheodoryFlow D.T (flatConjCutoff ρ f_hat) U_bar)) ∧
        ∀ {U_bar : ℝ → ℝ → E → E},
          IsMildCaratheodoryFlow D.T (flatConjCutoff ρ f_hat) U_bar →
            (∀ t : ℝ, flatConjG₂ D ρ f_hat U_bar t 0 = 0) ∧
            (∀ t : ℝ, ContDiff ℝ ((max ℓ 1 : ℕ) : ℕ∞) (flatConjG₂ D ρ f_hat U_bar t)) ∧
            (∀ t : ℝ, ∀ z ∈ Metric.ball (0 : E) 1,
              ‖fderiv ℝ (flatConjG₂ D ρ f_hat U_bar t) z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) ∧
            (∀ t s : ℝ, ∀ z : E,
              D.T t s (flatConjG₂ D ρ f_hat U_bar s z) =
                flatConjG₂ D ρ f_hat U_bar t (U_bar t s z)) ∧
            Continuous (fun p : ℝ × E ↦ flatConjG₂ D ρ f_hat U_bar p.1 p.2) := by
  set m : ℕ := max ℓ 1
  have hm1 : 1 ≤ m := le_max_right ℓ 1
  have hmk1 : m + 1 ≤ k := (le_flatConjFlatnessOrder ℓ D.K D.a D.γ₀).trans hk
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hcar, hf0, -, M, hM_pos, hM_ae⟩ := memExpCaratheodoryClass_iff.mp hf_class
  obtain ⟨Cbar, Csec, hCbar_nn, hCsec_nn, hsec⟩ := D.exists_sector_decomp_bounds k
  set L_coeff : ℝ := (Cbar 0 + Cbar 1) * M + 1
  have hL_coeff_pos : 0 < L_coeff := by
    have := hCbar_nn 0; have := hCbar_nn 1; positivity
  set ρ_lip : ℝ := min 1 (min 1 D.coneEps / L_coeff)
  have hρ_lip_pos : 0 < ρ_lip :=
    lt_min one_pos (div_pos (lt_min one_pos D.coneEps_pos) hL_coeff_pos)
  have hMg_indep : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
      ∀ᵐ t ∂volume, ∀ j, 1 ≤ j → j ≤ m + 1 → ∀ y : E,
        ‖iteratedFDeriv ℝ j (flatConjCutoff ρ f_hat t) y‖ ≤ Cbar j * M := by
    intro ρ hρ hρ1
    filter_upwards [(hsec hM_pos.le hcar hf0 hM_ae hf_flat hρ hρ1).2.2.2] with t ht j _ hjm1 y
    by_cases hy : ‖y‖ ≤ 1
    · have h1 := ht.2.2.2.1 j (by omega) y
      have hpow : ‖y‖ ^ (k + 1 - j) ≤ 1 := pow_le_one₀ (norm_nonneg y) hy
      exact h1.trans (mul_le_of_le_one_right (mul_nonneg (hCbar_nn j) hM_pos.le) hpow)
    · have hy_gt : 1 < ‖y‖ := not_le.mp hy
      have hgt : ρ < ‖y‖ := hρ1.trans_lt hy_gt
      have hev : flatConjCutoff ρ f_hat t =ᶠ[𝓝 y] fun _ ↦ (0 : E) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with x hx
        exact flatConjCutoff_eq_zero_of_le_norm hρ hx.le
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      simp only [iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, norm_zero]
      exact mul_nonneg (hCbar_nn j) hM_pos.le
  set C_g1 : ℝ := D.K ^ 2 * Csec 1 * M * max D.coneDecayConst 1 ^ (k - 1) + 1
  have hC_g1_pos : 0 < C_g1 := by
    have := D.hK; have := hCsec_nn 1; positivity
  set ρ₀ : ℝ := min ρ_lip (1 / (4 * C_g1))
  have hρ₀_pos : 0 < ρ₀ := lt_min hρ_lip_pos (by positivity)
  have hρ₀_le1 : ρ₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨ρ₀, hρ₀_pos, hρ₀_le1, ?_⟩
  intro ρ hρ hρ_le
  have hρ1 : ρ ≤ 1 := hρ_le.trans hρ₀_le1
  have hρ_le_lip : ρ ≤ ρ_lip := hρ_le.trans (min_le_left _ _)
  obtain ⟨hmeas_bar, hmeas_plus, hmeas_minus, hsec_ae⟩ :=
    hsec hM_pos.le hcar hf0 hM_ae hf_flat hρ hρ1
  set L : ℝ := L_coeff * ρ
  have hL_nn : 0 ≤ L := by positivity
  have hL_le_min : L ≤ min 1 D.coneEps := by
    have h1 : ρ ≤ min 1 D.coneEps / L_coeff := hρ_le_lip.trans (min_le_right _ _)
    calc L = L_coeff * ρ := rfl
      _ ≤ L_coeff * (min 1 D.coneEps / L_coeff) := mul_le_mul_of_nonneg_left h1 hL_coeff_pos.le
      _ = min 1 D.coneEps := mul_div_cancel₀ _ hL_coeff_pos.ne'
  have hL_le1 : L ≤ 1 := hL_le_min.trans (min_le_left _ _)
  have hL_le_cone : L ≤ D.coneEps := hL_le_min.trans (min_le_right _ _)
  have hbar_lip_ae : ∀ᵐ r ∂volume, ∀ x y : E,
      ‖flatConjCutoff ρ f_hat r x - flatConjCutoff ρ f_hat r y‖ ≤ L * ‖x - y‖ := by
    filter_upwards [hsec_ae] with r hr x y
    have hdiff1 : Differentiable ℝ (flatConjCutoff ρ f_hat r) :=
      hr.1.differentiable (by exact_mod_cast (by omega : k + 1 ≠ 0))
    have hfderiv_bd : ∀ z : E, ‖fderiv ℝ (flatConjCutoff ρ f_hat r) z‖ ≤ L := fun z ↦ by
      rw [← norm_iteratedFDeriv_one]
      by_cases hz : ‖z‖ ≤ 1
      · have hb := hr.2.2.2.2.2.2.2.1 1 hk1 z
        have hpow : ‖z‖ ^ (k - 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
        have hle : Cbar 1 * M * ρ * ‖z‖ ^ (k - 1) ≤ Cbar 1 * M * ρ :=
          mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hCbar_nn 1) hM_pos.le) hρ.le) hpow
        exact (hb.trans hle).trans (by
          dsimp only [L, L_coeff]
          have := mul_nonneg (hCbar_nn 0) hM_pos.le
          nlinarith)
      · have hz_gt : 1 < ‖z‖ := not_le.mp hz
        have hgt : ρ < ‖z‖ := hρ1.trans_lt hz_gt
        have hev : flatConjCutoff ρ f_hat r =ᶠ[𝓝 z] fun _ ↦ (0 : E) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
          exact flatConjCutoff_eq_zero_of_le_norm hρ hw.le
        rw [(hev.iteratedFDeriv ℝ 1).eq_of_nhds]
        simp [hL_nn]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff1 z)
      (fun z _ ↦ hfderiv_bd z) (mem_univ y) (mem_univ x)
  have hbar_zero : ∀ r : ℝ, flatConjCutoff ρ f_hat r 0 = 0 := fun r ↦ by
    rw [flatConjCutoff_eq_of_norm_le hρ (by rw [norm_zero]; positivity), hf0 r]
  have hbar_bd0_ae : ∀ᵐ r ∂volume, ∀ y : E,
      ‖flatConjCutoff ρ f_hat r y‖ ≤ 0 + L * ‖y‖ := by
    filter_upwards [hbar_lip_ae] with r hr y
    simpa [hbar_zero r] using hr y 0
  have hflow_exists : ∃ U_bar : ℝ → ℝ → E → E,
      IsMildCaratheodoryFlow D.T (flatConjCutoff ρ f_hat) U_bar :=
    ⟨_, flatConj_isMildCaratheodoryFlow D.hT D.hK.le D.ha.le D.hbound hmeas_bar
      (hsec_ae.mono fun _ hr ↦ hr.1.continuous) hL_nn hbar_bd0_ae hbar_lip_ae⟩
  refine ⟨⟨L, hL_nn, hL_le_min, hbar_lip_ae, hflow_exists⟩, ?_⟩
  intro U_bar hU_bar
  have hU_zero : ∀ τ t : ℝ, U_bar τ t 0 = 0 :=
    flatConjMildFlow_zero D.hbound hL_nn (Eventually.of_forall hbar_zero) hbar_lip_ae hU_bar
  set M_g : ℝ := ∑ j ∈ Finset.range (m + 2), Cbar j * M
  have hMg_nn : 0 ≤ M_g :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hCbar_nn j) hM_pos.le
  have hbar_bd_m : ∀ᵐ r ∂volume, ∀ j, 1 ≤ j → j ≤ m + 1 → ∀ y : E,
      ‖iteratedFDeriv ℝ j (flatConjCutoff ρ f_hat r) y‖ ≤ M_g := by
    filter_upwards [hMg_indep hρ hρ1] with r hr j hj1 hjm1 y
    exact (hr j hj1 hjm1 y).trans
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hCbar_nn i) hM_pos.le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm1)))
  have hbar_diff_m : ∀ᵐ r ∂volume, ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (flatConjCutoff ρ f_hat r) := by
    have hm1_le : ((m + 1 : ℕ) : ℕ∞ω) ≤ (k + 1 : ℕ) := by exact_mod_cast hmk1.trans (Nat.le_succ k)
    exact hsec_ae.mono fun _ hr ↦ hr.1.of_le hm1_le
  obtain ⟨hU_cd, -⟩ := flatConjMildFlow_contDiff D.hT D.hK.le D.ha.le D.hbound m
    hmeas_bar hbar_diff_m hMg_nn hL_nn hL_le1 hbar_bd0_ae hbar_lip_ae hbar_bd_m hU_bar
  have hU_bd_all := flatConjMildFlow_iteratedFDeriv_bound D.hT D.hK.le D.ha.le D.hbound m
    hmeas_bar hbar_diff_m hMg_nn hL_nn hL_le1 hbar_bd0_ae hbar_lip_ae hbar_bd_m hU_bar
  have hU_bd_fin : ∀ j : Fin (m + 1), ∃ C : ℝ, 0 ≤ C ∧
      (j.1 ≠ 0 → ∀ τ t : ℝ, ∀ z : E,
        ‖iteratedFDeriv ℝ j.1 (U_bar τ t) z‖ ≤
          C * Real.exp ((j.1 : ℝ) * (D.a + D.K + 1) * |τ - t|)) := fun j ↦ by
    by_cases hj0 : j.1 = 0
    · exact ⟨1, zero_le_one, fun hne ↦ absurd hj0 hne⟩
    · obtain ⟨C, hC_nn, hC⟩ := hU_bd_all j.1 (Nat.pos_of_ne_zero hj0) (Nat.lt_succ_iff.mp j.2)
      exact ⟨C, hC_nn, fun _ ↦ hC⟩
  choose C_flow hC_flow_nn hC_flow using hU_bd_fin
  let B_fl : ℝ := 1 + ∑ j : Fin (m + 1), C_flow j
  have hB_fl_ge1 : 1 ≤ B_fl := by
    have : 0 ≤ ∑ j : Fin (m + 1), C_flow j := Finset.sum_nonneg fun j _ ↦ hC_flow_nn j
    dsimp only [B_fl]; linarith
  have hU_fl_bd : ∀ j, 1 ≤ j → j ≤ m → ∀ τ t : ℝ, ∀ z : E,
      ‖iteratedFDeriv ℝ j (U_bar τ t) z‖ ≤
        B_fl * Real.exp ((j : ℝ) * (D.a + D.K + 1) * |τ - t|) := by
    intro j hj1 hjm τ t z
    let jf : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hjm⟩
    have hj_ne : jf.1 ≠ 0 := by dsimp only [jf]; omega
    have h1 := hC_flow jf hj_ne τ t z
    have h2 : C_flow jf ≤ B_fl := by
      have hs := Finset.single_le_sum (fun i _ ↦ hC_flow_nn i) (Finset.mem_univ jf)
      dsimp only [B_fl]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  have hU_deriv1_bd : ∀ τ t : ℝ, ∀ z : E,
      ‖iteratedFDeriv ℝ 1 (U_bar τ t) z‖ ≤ D.K * Real.exp ((D.a + D.K + 1) * |τ - t|) := by
    intro τ t z
    have hlip := flatConj_norm_iteratedFDeriv_one_le_of_lipschitz
      (by have := D.hK; positivity)
      (flatConjMildFlow_lipschitz D.hK.le D.hbound hL_nn hbar_lip_ae hU_bar τ t) z
    refine hlip.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) D.hK.le)
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := mul_le_of_le_one_right D.hK.le hL_le1
    linarith
  have hbar_cone_ae : ∀ᵐ σ ∂volume, ∀ w : E,
      ‖flatConjCutoff ρ f_hat σ w‖ ≤ D.coneEps * ‖w‖ := by
    filter_upwards [hbar_lip_ae] with σ hσ w
    have h0 := hσ w 0
    rw [hbar_zero σ, sub_zero, sub_zero] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right hL_le_cone (norm_nonneg w))
  have hbar_iv_int : ∀ a b t : ℝ, ∀ z : E,
      IntervalIntegrable (fun r ↦ flatConjCutoff ρ f_hat r (U_bar r t z)) volume a b := by
    intro a b t z
    have hu_meas : AEStronglyMeasurable (fun r ↦ U_bar r t z) volume :=
      (hU_bar.isNonlinearWholeLineEvol.continuous t z).aestronglyMeasurable
    have hmeas_comp : AEStronglyMeasurable
        (fun r ↦ flatConjCutoff ρ f_hat r (U_bar r t z)) volume :=
      hu_meas.apply_of_forall_of_continuousAt
        hmeas_bar (hsec_ae.mono fun _ hr ↦ hr.1.continuous.continuousAt)
    obtain ⟨M_u, hM_u⟩ := isCompact_uIcc (a := a) (b := b) |>.exists_bound_of_continuousOn
      (hU_bar.isNonlinearWholeLineEvol.continuous t z).continuousOn
    rw [intervalIntegrable_iff]
    refine (integrableOn_const (C := D.coneEps * max M_u 0) (s := Ι a b)
      (hs := measure_Ioc_lt_top.ne)).mono' hmeas_comp.restrict ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hbar_cone_ae] with r hr hmem
    exact (hr (U_bar r t z)).trans (mul_le_mul_of_nonneg_left
      ((hM_u r (uIoc_subset_uIcc hmem)).trans (le_max_left _ _)) D.coneEps_pos.le)
  have hU_cone_fwd : ∀ {t τ : ℝ} {z : E}, t ≤ τ →
      D.VMinus τ (U_bar τ t z) < 2 * D.VPlus τ (U_bar τ t z) →
      ‖U_bar τ t z‖ ≤ D.coneDecayConst * Real.exp (-(D.γ₀ / 4) * (τ - t)) * ‖z‖ := by
    intro t τ z htτ hcone
    have hu_eq : ∀ σ ∈ Icc t τ,
        U_bar σ t z = D.T σ t (U_bar t t z) +
          ∫ r in t..σ, D.T σ r (flatConjCutoff ρ f_hat r (U_bar r t z)) := fun σ _ ↦ by
      rw [hU_bar.isNonlinearWholeLineEvol.diag t z]
      exact hU_bar.eq_add_intervalIntegral σ t z
    have hdec := D.norm_le_coneDecay_forward htτ (hbar_iv_int t τ t z) hu_eq
      (hbar_cone_ae.mono fun σ hσ _ ↦ hσ (U_bar σ t z)) hcone
    have hγ4 : -(D.γ' / 2) = -(D.γ₀ / 4) := by have := D.two_mul_γ'; linarith
    rwa [hU_bar.isNonlinearWholeLineEvol.diag t z, hγ4] at hdec
  have hU_cone_bwd : ∀ {τ t : ℝ} {z : E}, τ ≤ t →
      D.VPlus τ (U_bar τ t z) < 2 * D.VMinus τ (U_bar τ t z) →
      ‖U_bar τ t z‖ ≤ D.coneDecayConst * Real.exp (-(D.γ₀ / 4) * (t - τ)) * ‖z‖ := by
    intro τ t z hτt hcone
    have hu_eq : ∀ σ ∈ Icc τ t,
        U_bar σ t z = D.T σ t (U_bar t t z) +
          ∫ r in t..σ, D.T σ r (flatConjCutoff ρ f_hat r (U_bar r t z)) := fun σ _ ↦ by
      rw [hU_bar.isNonlinearWholeLineEvol.diag t z]
      exact hU_bar.eq_add_intervalIntegral σ t z
    have hdec := D.norm_le_coneDecay_backward hτt (hbar_iv_int τ t t z) hu_eq
      (hbar_cone_ae.mono fun σ hσ _ ↦ hσ (U_bar σ t z)) hcone
    have hγ4 : -(D.γ' / 2) = -(D.γ₀ / 4) := by have := D.two_mul_γ'; linarith
    rwa [hU_bar.isNonlinearWholeLineEvol.diag t z, hγ4] at hdec
  -- Apply `flatConj_sector_integrand_estimates` to `fPlus` on `Ioi t` and `fMinus` on `Iic t`
  let C_sec_max : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), Csec i
  let C_part_card : ℝ := (Finset.univ (α := OrderedFinpartition m)).card + 1 +
    ∑ j ∈ Finset.range (m + 1), (Finset.univ (α := OrderedFinpartition j)).card
  let C_dom : ℝ :=
    D.K * C_part_card * C_sec_max * M * max D.coneDecayConst 1 ^ k * B_fl ^ m
  have hC_dom_nn : 0 ≤ C_dom := by
    have h1 : 0 ≤ C_sec_max :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ hCsec_nn i)
    have h2 : 0 ≤ C_part_card :=
      add_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (Nat.cast_nonneg _)
    have h3 : 0 ≤ B_fl ^ m := pow_nonneg (zero_le_one.trans hB_fl_ge1) m
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg D.hK.le h2) h1) hM_pos.le)
        (pow_nonneg (le_max_of_le_right zero_le_one) k)) h3
  have hfPlus_zero_ae : ∀ᵐ τ ∂volume, ∀ i ≤ k, iteratedFDeriv ℝ i (D.fPlus ρ f_hat τ) 0 = 0 := by
    filter_upwards [hsec_ae] with τ hτ i hi
    have hb := hτ.2.2.2.2.1 i hi 0
    rw [norm_zero, zero_pow (by omega : k + 1 - i ≠ 0), mul_zero] at hb
    exact norm_le_zero_iff.mp hb
  have hfMinus_zero_ae : ∀ᵐ τ ∂volume, ∀ i ≤ k, iteratedFDeriv ℝ i (D.fMinus ρ f_hat τ) 0 = 0 := by
    filter_upwards [hsec_ae] with τ hτ i hi
    have hb := hτ.2.2.2.2.2.1 i hi 0
    rw [norm_zero, zero_pow (by omega : k + 1 - i ≠ 0), mul_zero] at hb
    exact norm_le_zero_iff.mp hb
  have hplus_est := flatConj_sector_integrand_estimates D.hT D.hK hK1 ha1 D.hγ₀
    D.hbound hk hCsec_nn hM_pos.le hρ hmeas_plus
    (hsec_ae.mono fun _ hτ ↦ hτ.2.1)
    (hsec_ae.mono fun _ hτ ↦ hτ.2.2.2.2.2.2.2.2.1) hU_cd
    hU_bar.isNonlinearWholeLineEvol.continuous hU_deriv1_bd hB_fl_ge1 hU_fl_bd
    (S := fun t ↦ Ioi t) fun t ↦ by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hsec_ae, hfPlus_zero_ae] with τ hτ h0 hτ_gt z
      have habs : |τ - t| = τ - t := abs_of_nonneg (sub_nonneg.mpr hτ_gt.le)
      by_cases hcone : D.VMinus τ (U_bar τ t z) < 2 * D.VPlus τ (U_bar τ t z)
      · left; rw [habs]; exact hU_cone_fwd hτ_gt.le hcone
      · right; exact fun i hi ↦ iteratedFDeriv_fPlus_eq_zero_of_two_mul_VPlus_le_VMinus D
          hτ.2.1 h0 (not_lt.mp hcone) hi
  have hminus_est := flatConj_sector_integrand_estimates D.hT D.hK hK1 ha1 D.hγ₀
    D.hbound hk hCsec_nn hM_pos.le hρ hmeas_minus
    (hsec_ae.mono fun _ hτ ↦ hτ.2.2.1)
    (hsec_ae.mono fun _ hτ ↦ hτ.2.2.2.2.2.2.2.2.2) hU_cd
    hU_bar.isNonlinearWholeLineEvol.continuous hU_deriv1_bd hB_fl_ge1 hU_fl_bd
    (S := fun t ↦ Iic t) fun t ↦ by
      rw [ae_restrict_iff' measurableSet_Iic]
      filter_upwards [hsec_ae, hfMinus_zero_ae] with τ hτ h0 hτ_le z
      have habs : |τ - t| = t - τ := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ_le)]
      by_cases hcone : D.VPlus τ (U_bar τ t z) < 2 * D.VMinus τ (U_bar τ t z)
      · left; rw [habs]; exact hU_cone_bwd hτ_le hcone
      · right; exact fun i hi ↦ iteratedFDeriv_fMinus_eq_zero_of_two_mul_VMinus_le_VPlus D
          hτ.2.2.1 h0 (not_lt.mp hcone) hi
  let F_plus (t τ : ℝ) (z : E) : E := D.T t τ (D.fPlus ρ f_hat τ (U_bar τ t z))
  let F_minus (t τ : ℝ) (z : E) : E := D.T t τ (D.fMinus ρ f_hat τ (U_bar τ t z))
  have hexp_Ioi : ∀ t : ℝ, IntegrableOn (fun τ : ℝ ↦ Real.exp (-|τ - t|)) (Ioi t) ∧
      ∫ τ in Ioi t, Real.exp (-|τ - t|) = 1 := fun t ↦ by
    have heq : EqOn (fun τ : ℝ ↦ Real.exp (-|τ - t|))
        (fun τ ↦ Real.exp t * Real.exp ((-1 : ℝ) * τ)) (Ioi t) := fun τ hτ ↦ by
      dsimp only
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hτ)), ← Real.exp_add]
      congr 1; ring
    have hint1 : IntegrableOn (fun τ ↦ Real.exp t * Real.exp ((-1 : ℝ) * τ)) (Ioi t) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) t).const_mul _
    refine ⟨hint1.congr_fun heq.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul,
      integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) t]
    have h1 : Real.exp t * Real.exp ((-1 : ℝ) * t) = 1 := by
      rw [← Real.exp_add, show t + (-1 : ℝ) * t = 0 by ring, Real.exp_zero]
    linear_combination h1
  have hexp_Iic : ∀ t : ℝ, IntegrableOn (fun τ : ℝ ↦ Real.exp (-|τ - t|)) (Iic t) ∧
      ∫ τ in Iic t, Real.exp (-|τ - t|) = 1 := fun t ↦ by
    have heq : EqOn (fun τ : ℝ ↦ Real.exp (-|τ - t|))
        (fun τ ↦ Real.exp (-t) * Real.exp ((1 : ℝ) * τ)) (Iic t) := fun τ hτ ↦ by
      dsimp only
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ), ← Real.exp_add]
      congr 1; ring
    have hint1 : IntegrableOn (fun τ ↦ Real.exp (-t) * Real.exp ((1 : ℝ) * τ)) (Iic t) :=
      (integrableOn_exp_mul_Iic one_pos t).const_mul _
    refine ⟨hint1.congr_fun heq.symm measurableSet_Iic, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Iic heq, MeasureTheory.integral_const_mul,
      integral_exp_mul_Iic one_pos t]
    have h1 : Real.exp (-t) * Real.exp ((1 : ℝ) * t) = 1 := by
      rw [← Real.exp_add, show -t + (1 : ℝ) * t = 0 by ring, Real.exp_zero]
    linear_combination h1
  have hTaylor_plus : ∀ t R : ℝ, 1 ≤ R →
      HasFTaylorSeriesUpToOn (m : ℕ∞) (fun z ↦ ∫ τ in Ioi t, F_plus t τ z)
        (fun z i ↦ ∫ τ in Ioi t, ftaylorSeries ℝ (F_plus t τ) z i) (Metric.ball 0 R) := by
    intro t R hR1
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (𝕜 := ℝ) (n := (m : ℕ∞))
      (μ := volume.restrict (Ioi t))
      (F := fun z τ ↦ F_plus t τ z) (p := fun z τ ↦ ftaylorSeries ℝ (F_plus t τ) z)
      (bound := fun _ τ ↦ C_dom * ρ * R ^ k * Real.exp (-|τ - t|)) Metric.isOpen_ball ?_ ?_ ?_ ?_
    · intro z _ i hi
      exact (hplus_est t).1 i (by exact_mod_cast hi) z
    · filter_upwards [(hplus_est t).2] with τ hτ z hz i hi
      have hi_m : i ≤ m := by exact_mod_cast hi
      have hmax_le : max ‖z‖ 1 ≤ R := max_le ((mem_ball_zero_iff.mp hz).le) hR1
      exact ((hτ z).1 i hi_m).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax_le k)
          (mul_nonneg hC_dom_nn hρ.le)) (Real.exp_pos _).le)
    · intro _ _
      exact (hexp_Ioi t).1.const_mul (C_dom * ρ * R ^ k)
    · filter_upwards [ae_restrict_of_ae hsec_ae] with τ hτ
      have hmk_le : (m : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast (Nat.le_succ m).trans hmk1
      have hcd : ContDiff ℝ (m : ℕ∞) (F_plus t τ) :=
        (D.T t τ).contDiff.comp ((hτ.2.1.of_le (mod_cast hmk_le)).comp (hU_cd τ t))
      exact (hcd.contDiffOn (s := Metric.ball 0 R)).ftaylorSeriesWithin
        Metric.isOpen_ball.uniqueDiffOn |>.congr_series fun i _ z hz ↦
          iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hz
  have hTaylor_minus : ∀ t R : ℝ, 1 ≤ R →
      HasFTaylorSeriesUpToOn (m : ℕ∞) (fun z ↦ ∫ τ in Iic t, F_minus t τ z)
        (fun z i ↦ ∫ τ in Iic t, ftaylorSeries ℝ (F_minus t τ) z i) (Metric.ball 0 R) := by
    intro t R hR1
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (𝕜 := ℝ) (n := (m : ℕ∞))
      (μ := volume.restrict (Iic t))
      (F := fun z τ ↦ F_minus t τ z) (p := fun z τ ↦ ftaylorSeries ℝ (F_minus t τ) z)
      (bound := fun _ τ ↦ C_dom * ρ * R ^ k * Real.exp (-|τ - t|)) Metric.isOpen_ball ?_ ?_ ?_ ?_
    · intro z _ i hi
      exact (hminus_est t).1 i (by exact_mod_cast hi) z
    · filter_upwards [(hminus_est t).2] with τ hτ z hz i hi
      have hi_m : i ≤ m := by exact_mod_cast hi
      have hmax_le : max ‖z‖ 1 ≤ R := max_le ((mem_ball_zero_iff.mp hz).le) hR1
      exact ((hτ z).1 i hi_m).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax_le k)
          (mul_nonneg hC_dom_nn hρ.le)) (Real.exp_pos _).le)
    · intro _ _
      exact (hexp_Iic t).1.const_mul (C_dom * ρ * R ^ k)
    · filter_upwards [ae_restrict_of_ae hsec_ae] with τ hτ
      have hmk_le : (m : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast (Nat.le_succ m).trans hmk1
      have hcd : ContDiff ℝ (m : ℕ∞) (F_minus t τ) :=
        (D.T t τ).contDiff.comp ((hτ.2.2.1.of_le (mod_cast hmk_le)).comp (hU_cd τ t))
      exact (hcd.contDiffOn (s := Metric.ball 0 R)).ftaylorSeriesWithin
        Metric.isOpen_ball.uniqueDiffOn |>.congr_series fun i _ z hz ↦
          iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hz
  have hG2_zero : ∀ t : ℝ, flatConjG₂ D ρ f_hat U_bar t 0 = 0 := fun t ↦ by
    have hp0 : ∀ τ : ℝ, D.T t τ (D.fPlus ρ f_hat τ (U_bar τ t 0)) = 0 := fun τ ↦ by
      rw [hU_zero τ t]
      have h0 : D.fPlus ρ f_hat τ 0 = 0 := by
        change D.sectorOmega τ 0 • flatConjCutoff ρ f_hat τ 0 = 0
        rw [D.sectorOmega_zero, zero_smul]
      rw [h0, map_zero]
    have hm0 : ∀ τ : ℝ, D.T t τ (D.fMinus ρ f_hat τ (U_bar τ t 0)) = 0 := fun τ ↦ by
      rw [hU_zero τ t]
      have h0 : D.fMinus ρ f_hat τ 0 = 0 := by
        change (1 - D.sectorOmega τ 0) • flatConjCutoff ρ f_hat τ 0 = 0
        rw [hbar_zero τ, smul_zero]
      rw [h0, map_zero]
    simp [flatConjG₂_def, hp0, hm0]
  have hG2_cd : ∀ t : ℝ, ContDiff ℝ (m : ℕ∞) (flatConjG₂ D ρ f_hat U_bar t) := fun t ↦ by
    rw [contDiff_iff_contDiffAt]
    intro z₀
    set R := max ‖z₀‖ 1 + 1
    have hR1 : 1 ≤ R := by dsimp only [R]; linarith [le_max_right ‖z₀‖ 1]
    have hz₀_mem : z₀ ∈ Metric.ball (0 : E) R := by
      rw [mem_ball_zero_iff]; dsimp only [R]; linarith [le_max_left ‖z₀‖ 1]
    have hcd_on : ContDiffOn ℝ (m : ℕ∞) (flatConjG₂ D ρ f_hat U_bar t) (Metric.ball 0 R) :=
      (contDiffOn_id.add (hTaylor_plus t R hR1).contDiffOn).sub (hTaylor_minus t R hR1).contDiffOn
    exact hcd_on.contDiffAt (Metric.isOpen_ball.mem_nhds hz₀_mem)
  have hG2_fderiv_bd : ∀ t : ℝ, ∀ z ∈ Metric.ball (0 : E) 1,
      ‖fderiv ℝ (flatConjG₂ D ρ f_hat U_bar t) z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
    intro t z hz
    have htp := hTaylor_plus t 1 le_rfl
    have htm := hTaylor_minus t 1 le_rfl
    have hdp_eq := htp.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast hm1)
      Metric.isOpen_ball.uniqueDiffOn hz
    rw [iteratedFDerivWithin_of_isOpen 1 Metric.isOpen_ball hz] at hdp_eq
    have hdm_eq := htm.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast hm1)
      Metric.isOpen_ball.uniqueDiffOn hz
    rw [iteratedFDerivWithin_of_isOpen 1 Metric.isOpen_ball hz] at hdm_eq
    have hdp_norm : ‖fderiv ℝ (fun y ↦ ∫ τ in Ioi t, F_plus t τ y) z‖ ≤ C_g1 * ρ := by
      rw [← norm_iteratedFDeriv_one, ← hdp_eq]
      have hdom : ∀ᵐ τ ∂volume.restrict (Ioi t),
          ‖ftaylorSeries ℝ (F_plus t τ) z 1‖ ≤ C_g1 * ρ * Real.exp (-|τ - t|) :=
        (hplus_est t).2.mono fun τ hτ ↦ (hτ z).2 hz
      have hint_dom : IntegrableOn (fun τ ↦ C_g1 * ρ * Real.exp (-|τ - t|)) (Ioi t) :=
        (hexp_Ioi t).1.const_mul (C_g1 * ρ)
      refine (MeasureTheory.norm_integral_le_of_norm_le hint_dom hdom).trans ?_
      rw [MeasureTheory.integral_const_mul, (hexp_Ioi t).2, mul_one]
    have hdm_norm : ‖fderiv ℝ (fun y ↦ ∫ τ in Iic t, F_minus t τ y) z‖ ≤ C_g1 * ρ := by
      rw [← norm_iteratedFDeriv_one, ← hdm_eq]
      have hdom : ∀ᵐ τ ∂volume.restrict (Iic t),
          ‖ftaylorSeries ℝ (F_minus t τ) z 1‖ ≤ C_g1 * ρ * Real.exp (-|τ - t|) :=
        (hminus_est t).2.mono fun τ hτ ↦ (hτ z).2 hz
      have hint_dom : IntegrableOn (fun τ ↦ C_g1 * ρ * Real.exp (-|τ - t|)) (Iic t) :=
        (hexp_Iic t).1.const_mul (C_g1 * ρ)
      refine (MeasureTheory.norm_integral_le_of_norm_le hint_dom hdom).trans ?_
      rw [MeasureTheory.integral_const_mul, (hexp_Iic t).2, mul_one]
    have hm_ne0 : ((m : ℕ∞) : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hdiff_p : DifferentiableAt ℝ (fun y ↦ ∫ τ in Ioi t, F_plus t τ y) z :=
      (htp.contDiffOn.differentiableOn hm_ne0).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hdiff_m : DifferentiableAt ℝ (fun y ↦ ∫ τ in Iic t, F_minus t τ y) z :=
      (htm.contDiffOn.differentiableOn hm_ne0).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hfd_G2 : fderiv ℝ (flatConjG₂ D ρ f_hat U_bar t) z =
        ContinuousLinearMap.id ℝ E +
          fderiv ℝ (fun y ↦ ∫ τ in Ioi t, F_plus t τ y) z -
          fderiv ℝ (fun y ↦ ∫ τ in Iic t, F_minus t τ y) z := by
      have hd_all : HasFDerivAt (flatConjG₂ D ρ f_hat U_bar t)
          (ContinuousLinearMap.id ℝ E +
            fderiv ℝ (fun y ↦ ∫ τ in Ioi t, F_plus t τ y) z -
            fderiv ℝ (fun y ↦ ∫ τ in Iic t, F_minus t τ y) z) z :=
        ((hasFDerivAt_id z).add hdiff_p.hasFDerivAt).sub hdiff_m.hasFDerivAt
      exact hd_all.fderiv
    rw [hfd_G2]
    have hsub_eq : ContinuousLinearMap.id ℝ E +
          fderiv ℝ (fun y ↦ ∫ τ in Ioi t, F_plus t τ y) z -
          fderiv ℝ (fun y ↦ ∫ τ in Iic t, F_minus t τ y) z - ContinuousLinearMap.id ℝ E =
        fderiv ℝ (fun y ↦ ∫ τ in Ioi t, F_plus t τ y) z -
          fderiv ℝ (fun y ↦ ∫ τ in Iic t, F_minus t τ y) z := by abel
    rw [hsub_eq]
    have hρ_cg : ρ ≤ 1 / (4 * C_g1) := hρ_le.trans (min_le_right _ _)
    calc ‖fderiv ℝ (fun y ↦ ∫ τ in Ioi t, F_plus t τ y) z -
            fderiv ℝ (fun y ↦ ∫ τ in Iic t, F_minus t τ y) z‖
        ≤ ‖fderiv ℝ (fun y ↦ ∫ τ in Ioi t, F_plus t τ y) z‖ +
            ‖fderiv ℝ (fun y ↦ ∫ τ in Iic t, F_minus t τ y) z‖ := norm_sub_le _ _
      _ ≤ C_g1 * ρ + C_g1 * ρ := add_le_add hdp_norm hdm_norm
      _ = 2 * C_g1 * ρ := by ring
      _ ≤ 2 * C_g1 * (1 / (4 * C_g1)) := mul_le_mul_of_nonneg_left hρ_cg (by positivity)
      _ = 1 / 2 := by field_simp [hC_g1_pos.ne']; ring
  have hint_plus : ∀ r : ℝ, ∀ w : E, IntegrableOn (fun τ ↦ F_plus r τ w) (Ioi r) := fun r w ↦ by
    refine ((hexp_Ioi r).1.const_mul (C_dom * ρ * max ‖w‖ 1 ^ k)).mono' ?_ ?_
    · exact ((continuousMultilinearCurryFin0 ℝ E E).continuous.comp_aestronglyMeasurable
        ((hplus_est r).1 0 (Nat.zero_le m) w)).congr (Eventually.of_forall fun τ ↦ by
          simp [iteratedFDeriv_zero_eq_comp, F_plus])
    · filter_upwards [(hplus_est r).2] with τ hτ
      simpa only [norm_iteratedFDeriv_zero] using (hτ w).1 0 (Nat.zero_le m)
  have hint_minus : ∀ r : ℝ, ∀ w : E, IntegrableOn (fun τ ↦ F_minus r τ w) (Iic r) := fun r w ↦ by
    refine ((hexp_Iic r).1.const_mul (C_dom * ρ * max ‖w‖ 1 ^ k)).mono' ?_ ?_
    · exact ((continuousMultilinearCurryFin0 ℝ E E).continuous.comp_aestronglyMeasurable
        ((hminus_est r).1 0 (Nat.zero_le m) w)).congr (Eventually.of_forall fun τ ↦ by
          simp [iteratedFDeriv_zero_eq_comp, F_minus])
    · filter_upwards [(hminus_est r).2] with τ hτ
      simpa only [norm_iteratedFDeriv_zero] using (hτ w).1 0 (Nat.zero_le m)
  have hintertwine_le : ∀ {s t : ℝ}, s ≤ t → ∀ z : E,
      D.T t s (flatConjG₂ D ρ f_hat U_bar s z) =
        flatConjG₂ D ρ f_hat U_bar t (U_bar t s z) := by
    intro s t hst z
    set w := U_bar t s z
    have hcocycle_U : ∀ τ : ℝ, U_bar τ t w = U_bar τ s z :=
      fun τ ↦ hU_bar.isNonlinearWholeLineEvol.comp_apply τ t s z
    have hTs_plus : D.T t s (∫ τ in Ioi s, F_plus s τ z) = ∫ τ in Ioi s, F_plus t τ w := by
      rw [← (D.T t s).integral_comp_comm (hint_plus s z)]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      dsimp only [Function.comp_apply, F_plus]
      rw [D.hT.comp_apply t s τ, hcocycle_U τ]
    have hTs_minus : D.T t s (∫ τ in Iic s, F_minus s τ z) = ∫ τ in Iic s, F_minus t τ w := by
      rw [← (D.T t s).integral_comp_comm (hint_minus s z)]
      refine setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ ?_
      dsimp only [Function.comp_apply, F_minus]
      rw [D.hT.comp_apply t s τ, hcocycle_U τ]
    have hint_p_Ioi_s : IntegrableOn (fun τ ↦ F_plus t τ w) (Ioi s) := by
      have heq : (fun τ ↦ F_plus t τ w) = fun τ ↦ D.T t s (F_plus s τ z) := by
        ext τ; dsimp only [F_plus]; rw [D.hT.comp_apply t s τ, hcocycle_U τ]
      rw [heq]; exact (D.T t s).integrable_comp (hint_plus s z)
    have hint_m_Iic_s : IntegrableOn (fun τ ↦ F_minus t τ w) (Iic s) := by
      have heq : (fun τ ↦ F_minus t τ w) = fun τ ↦ D.T t s (F_minus s τ z) := by
        ext τ; dsimp only [F_minus]; rw [D.hT.comp_apply t s τ, hcocycle_U τ]
      rw [heq]; exact (D.T t s).integrable_comp (hint_minus s z)
    have hsplit_plus : (∫ τ in Ioi s, F_plus t τ w) =
        (∫ τ in s..t, F_plus t τ w) + ∫ τ in Ioi t, F_plus t τ w :=
      (intervalIntegral.integral_interval_add_Ioi hint_p_Ioi_s (hint_plus t w)).symm
    have hsplit_minus : (∫ τ in Iic t, F_minus t τ w) - (∫ τ in Iic s, F_minus t τ w) =
        ∫ τ in s..t, F_minus t τ w :=
      intervalIntegral.integral_Iic_sub_Iic hint_m_Iic_s (hint_minus t w)
    have hint_iv_p : IntervalIntegrable (fun τ ↦ F_plus t τ w) volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
      exact hint_p_Ioi_s.mono_set Ioc_subset_Ioi_self
    have hint_iv_m : IntervalIntegrable (fun τ ↦ F_minus t τ w) volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
      exact (hint_minus t w).mono_set Ioc_subset_Iic_self
    have hsum_iv : (∫ τ in s..t, F_plus t τ w) + (∫ τ in s..t, F_minus t τ w) =
        ∫ τ in s..t, D.T t τ (flatConjCutoff ρ f_hat τ (U_bar τ s z)) := by
      rw [← intervalIntegral.integral_add hint_iv_p hint_iv_m]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp only [F_plus, F_minus]
      rw [← map_add, hcocycle_U τ, D.fPlus_add_fMinus ρ f_hat τ (U_bar τ s z)]
    have hmild_w : D.T t s z =
        w - ∫ τ in s..t, D.T t τ (flatConjCutoff ρ f_hat τ (U_bar τ s z)) :=
      eq_sub_of_add_eq (hU_bar.eq_add_intervalIntegral t s z).symm
    have hminus_eq : ∫ τ in Iic s, F_minus t τ w =
        (∫ τ in Iic t, F_minus t τ w) - ∫ τ in s..t, F_minus t τ w :=
      eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hsplit_minus).symm
    change D.T t s (z + (∫ τ in Ioi s, F_plus s τ z) - (∫ τ in Iic s, F_minus s τ z)) =
      w + (∫ τ in Ioi t, F_plus t τ w) - (∫ τ in Iic t, F_minus t τ w)
    rw [map_sub, map_add, hTs_plus, hTs_minus, hsplit_plus, hminus_eq, hmild_w, ← hsum_iv]
    abel
  have hintertwine : ∀ t s : ℝ, ∀ z : E,
      D.T t s (flatConjG₂ D ρ f_hat U_bar s z) =
        flatConjG₂ D ρ f_hat U_bar t (U_bar t s z) := by
    intro t s z
    rcases le_total s t with hst | hts
    · exact hintertwine_le hst z
    · have hrev := hintertwine_le hts (U_bar t s z)
      rw [hU_bar.isNonlinearWholeLineEvol.comp_apply s t s z,
        hU_bar.isNonlinearWholeLineEvol.diag s z] at hrev
      have hact := congrArg (D.T t s) hrev
      rw [D.hT.comp_apply t s t, D.hT.diag t, ContinuousLinearMap.id_apply] at hact
      exact hact.symm
  have hG2_joint_cont : Continuous (fun p : ℝ × E ↦ flatConjG₂ D ρ f_hat U_bar p.1 p.2) := by
    have heq : (fun p : ℝ × E ↦ flatConjG₂ D ρ f_hat U_bar p.1 p.2) =
        fun p ↦ D.T p.1 0 (flatConjG₂ D ρ f_hat U_bar 0 (U_bar 0 p.1 p.2)) := by
      ext ⟨t, z⟩
      have h := hintertwine t 0 (U_bar 0 t z)
      rw [hU_bar.isNonlinearWholeLineEvol.comp_apply t 0 t z,
        hU_bar.isNonlinearWholeLineEvol.diag t z] at h
      exact h.symm
    rw [heq]
    have hcont_U0 : Continuous (fun p : ℝ × E ↦ U_bar 0 p.1 p.2) :=
      flatConjMildFlow_continuous_uncurry_snd D.hK.le D.hbound hL_nn hbar_lip_ae hU_bar 0
    have hcont_G0 : Continuous (flatConjG₂ D ρ f_hat U_bar 0) := (hG2_cd 0).continuous
    have hcont_T0 : Continuous (fun p : ℝ × E ↦ D.T p.1 0) :=
      (flatConj_continuous_evol_fst D.hT 0).comp continuous_fst
    exact (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).isBoundedBilinearMap.continuous.comp
      (hcont_T0.prodMk (hcont_G0.comp hcont_U0))
  exact ⟨hG2_zero, hG2_cd, hG2_fderiv_bd, hintertwine, hG2_joint_cont⟩

end SectorConjugacyMap

/-! ### 4. Identity and lower-bound witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For the zero perturbation `f_hat = 0`, the sector-integral conjugacy map `flatConjG₂`
equals the identity `z` for all `t` and `z`. -/
theorem flatConjG₂_zero_perturbation (D : FlatConjLyapEquiv E) (ρ : ℝ)
    (U_bar : ℝ → ℝ → E → E) (t : ℝ) (z : E) :
    flatConjG₂ D ρ (fun _ _ ↦ 0) U_bar t z = z := by
  have hp0 : ∀ τ : ℝ, D.T t τ (D.fPlus ρ (fun _ _ ↦ 0) τ (U_bar τ t z)) = 0 := fun τ ↦ by
    have h0 : D.fPlus ρ (fun _ _ ↦ 0) τ (U_bar τ t z) = 0 := by
      change D.sectorOmega τ (U_bar τ t z) • (flatConjRadBump ρ (U_bar τ t z) • (0 : E)) = 0
      rw [smul_zero, smul_zero]
    rw [h0, map_zero]
  have hm0 : ∀ τ : ℝ, D.T t τ (D.fMinus ρ (fun _ _ ↦ 0) τ (U_bar τ t z)) = 0 := fun τ ↦ by
    have h0 : D.fMinus ρ (fun _ _ ↦ 0) τ (U_bar τ t z) = 0 := by
      change (1 - D.sectorOmega τ (U_bar τ t z)) • (flatConjRadBump ρ (U_bar τ t z) • (0 : E)) = 0
      rw [smul_zero, smul_zero]
    rw [h0, map_zero]
  simp [flatConjG₂_def, hp0, hm0]

/-- When `ν > 0`, the explicit flatness order `flatConjFlatnessOrder ℓ 1 1 ν` is strictly greater
than `ℓ + 1` (low-order flatness does not suffice for the uniform exponent budget). -/
theorem lt_flatConjFlatnessOrder_of_pos (ℓ : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ℓ + 1 < flatConjFlatnessOrder ℓ 1 1 ν := by
  rw [flatConjFlatnessOrder_def]
  have hceil_pos : 0 < Nat.ceil
      ((max (1 : ℝ) 1 + ((max ℓ 1 : ℕ) : ℝ) * (max (1 : ℝ) 1 + max (1 : ℝ) 1 + 1) + 1) /
        (ν / 4)) :=
    Nat.ceil_pos.mpr (by positivity)
  have hle : ℓ ≤ max ℓ 1 := le_max_left ℓ 1
  omega

end Witnesses

end PaperLib.Dynamics.Nonautonomous

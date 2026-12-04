module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.BallCurvatures
public import PaperLib.Geometry.SpaceForm.Quermassintegral.BeltramiBoost
public import PaperLib.Geometry.SpaceForm.Quermassintegral.BeltramiBoostVol
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import PaperLib.Geometry.SpaceForm.Quermassintegral.DualBalls
public import PaperLib.Geometry.SpaceForm.Quermassintegral.HyperbolicProfiles
public import PaperLib.Geometry.SpaceForm.Quermassintegral.ModelBalls
public import PaperLib.Geometry.SpaceForm.Quermassintegral.SliceCurvatures
public import PaperLib.Geometry.SpaceForm.Quermassintegral.SphereProfiles

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Space-Form Quermassintegrals: Variational Algebra, Recurrence Expansions, and Duality Constants

Pure under standard Lean axioms algebraic and variational calculus infrastructure for space-form
quermassintegrals across $\mathbb{R}^{n+1}$, $\mathbb{S}^{n+1}$, $\mathbb{H}^{n+1}$, and
$\mathbb{S}_+^{n,1}$:
- Polar curvature duality $E_{n-k}(\kappa^{-1}) = E_k(\kappa) / E_n(\kappa)$;
- Inductive first-variation propagation (`SpaceForm.hasDerivWithinAt_quermassRec`) and dual
  conservation combinations (`SpaceForm.hasDerivWithinAt_quermass_dual_combo`);
- Double-factorial unit-sphere area ratios, closed-form hemisphere/$\Sigma_0$ limit formulas,
  and the Hu–Li spherical and hyperbolic/de Sitter duality constants `SpaceForm.sphereDualConst`
  and `SpaceForm.hypDualConst`.

## Main declarations

* `SpaceForm.euclideanCurvIntegral_zero`, `SpaceForm.sphereCurvIntegral_zero`,
  `SpaceForm.hypCurvIntegral_zero`, `SpaceForm.normElemSymm_sub_inv`.
* `SpaceForm.hasDerivWithinAt_quermassRec`, `SpaceForm.hasDerivWithinAt_quermass_dual_combo`,
  `SpaceForm.eq_of_hasDerivWithinAt_zero_Ico`, `SpaceForm.strictAntiOn_tendsto_lt`,
  `SpaceForm.tendsto_quermassRec`, `SpaceForm.deSitterCoordSlab_radialHeight_eq_self`.
* `SpaceForm.unitSphereArea_zero`, `SpaceForm.unitSphereArea_one`,
  `SpaceForm.unitSphereArea_add_two`, `SpaceForm.unitSphereArea_succ_div`,
  `SpaceForm.sphereHalfLimit_eq`, `SpaceForm.sphereDualConst`, `SpaceForm.sphereDualConst_eq`,
  `SpaceForm.deSitterZeroLimit_eq`, `SpaceForm.hypDualConst`, `SpaceForm.hypDualConst_eq`,
  `SpaceForm.dualConst_one_examples`.
-/

@[expose] public section
open PaperLib.Geometry.GeometricFlow
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped Nat RealInnerProductSpace Topology

namespace SpaceForm

/-! ### 1. Under standard Lean axioms Curvature Integrals, Dual Curvatures, and Variational
  Induction -/

section StandardAxiomsAlgebra

/-- Zeroth Euclidean curvature integral equals surface area. -/
@[simp, grind =] theorem euclideanCurvIntegral_zero {n : ℕ} (K : Set (EuclideanAmbient n)) :
    euclideanCurvIntegral 0 K = euclideanArea K := by
  simp [euclideanCurvIntegral_def, euclideanArea_def, normElemSymm_zero, Measure.real_def]

/-- Zeroth spherical curvature integral equals surface area. -/
@[simp, grind =] theorem sphereCurvIntegral_zero {n : ℕ} (K : Set (SphereAmbient n)) :
    sphereCurvIntegral 0 K = sphereArea K := by
  simp [sphereCurvIntegral_def, sphereArea_def, normElemSymm_zero, Measure.real_def]

/-- Zeroth hyperbolic curvature integral equals surface area. -/
@[simp, grind =] theorem hypCurvIntegral_zero {n : ℕ} (K : Set (HypAmbient n)) :
    hypCurvIntegral 0 K = hypArea K := by
  simp [hypCurvIntegral_def, hypArea_def, normElemSymm_zero, Measure.real_def]

private lemma elemSymmCurv_sub_inv {n k : ℕ} (hk : k ≤ n) {κ : Fin n → ℝ}
    (hκ : ∀ i, κ i ≠ 0) :
    elemSymmCurv (n - k) (fun i ↦ (κ i)⁻¹) =
      elemSymmCurv k κ / ∏ i : Fin n, κ i := by
  have hprod_ne : (∏ i : Fin n, κ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hκ i
  rw [elemSymmCurv_def, elemSymmCurv_def, Finset.sum_div]
  refine Finset.sum_nbij' (fun S ↦ Sᶜ) (fun T ↦ Tᶜ) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  · intro T hT
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT ⊢
    rw [Finset.card_compl, Fintype.card_fin, hT]
  · intro S _; exact compl_compl S
  · intro T _; exact compl_compl T
  · intro S _
    have hS_ne : (∏ i ∈ S, κ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hκ i
    have hsplit : (∏ i ∈ S, κ i) * (∏ i ∈ Sᶜ, κ i) = ∏ i : Fin n, κ i :=
      Finset.prod_mul_prod_compl S κ
    rw [Finset.prod_inv_distrib, eq_div_iff hprod_ne, ← hsplit]
    field_simp [hS_ne]

/-- Polar curvature duality identity for normalized elementary symmetric curvatures:
for $k \le n$ and nowhere-vanishing $\kappa : \mathrm{Fin}\, n \to \mathbb{R}$,
$E_{n-k}(\kappa^{-1}) = E_k(\kappa) / E_n(\kappa)$. -/
theorem normElemSymm_sub_inv {n k : ℕ} (hk : k ≤ n) {κ : Fin n → ℝ}
    (hκ : ∀ i, κ i ≠ 0) :
    normElemSymm (n - k) (fun i ↦ (κ i)⁻¹) =
      normElemSymm k κ / normElemSymm n κ := by
  rw [normElemSymm_def, normElemSymm_def, normElemSymm_self,
    elemSymmCurv_sub_inv hk hκ, Nat.choose_symm hk, div_right_comm]

/-- Under standard Lean axioms variational induction for space-form quermassintegrals: if $W_t(k)$
  satisfies
the curvature-$\varepsilon$ recurrence with $W_t(0) = V_t$, $W_t(1) = I_t(0) / (n + 1)$, and
$V_t$, $I_t(j)$ differentiate to $J(0)$ and $(n - j) J(j + 1) - \varepsilon j J(j - 1)$, then
$\frac{\mathrm{d}}{\mathrm{d}t} W_t(k) = \frac{n + 1 - k}{n + 1} J(k)$ for all $k \le n$. -/
theorem hasDerivWithinAt_quermassRec {n k : ℕ} (hk : k ≤ n) (ε : ℝ) (I : Set ℝ)
    (t₀ : ℝ) {V : ℝ → ℝ} {Ival W : ℝ → ℕ → ℝ} {J : ℕ → ℝ}
    (hW0 : ∀ t, W t 0 = V t) (hW1 : ∀ t, W t 1 = ((n : ℝ) + 1)⁻¹ * Ival t 0)
    (hWrec : ∀ t m, m + 2 ≤ n → W t (m + 2) = ((n : ℝ) + 1)⁻¹ * Ival t (m + 1) +
      ε * (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * W t m)
    (hV : HasDerivWithinAt V (J 0) I t₀)
    (hI : ∀ j, j < n → HasDerivWithinAt (fun t ↦ Ival t j)
      ((n - j : ℝ) * J (j + 1) - ε * (j : ℝ) * J (j - 1)) I t₀) :
    HasDerivWithinAt (fun t ↦ W t k)
      ((((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1)) * J k) I t₀ := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hcoeff : (((n + 1 - 0 : ℕ) : ℝ) / ((n : ℝ) + 1)) * J 0 = J 0 := by
        simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_one]; field_simp [hn1]
      rw [show (fun t ↦ W t 0) = V from funext hW0, hcoeff]; exact hV
    | 1 =>
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hval : ((n : ℝ) + 1)⁻¹ *
          ((n - (0 : ℕ) : ℝ) * J (0 + 1) - ε * ((0 : ℕ) : ℝ) * J (0 - 1)) =
          (((n + 1 - 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) * J 1 := by
        simp only [Nat.cast_zero, sub_zero, zero_add, mul_zero, zero_mul, Nat.add_sub_cancel]
        field_simp [hn1]
      have hfn : (fun t ↦ W t 1) = fun t ↦ ((n : ℝ) + 1)⁻¹ * Ival t 0 := funext hW1
      rw [hfn, ← hval]
      exact (hI 0 (by omega)).const_mul (((n : ℝ) + 1)⁻¹)
    | m + 2 =>
      have hih := (ih m (by omega) (by omega)).const_mul
        (ε * (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))))
      have hsum := ((hI (m + 1) (by omega)).const_mul (((n : ℝ) + 1)⁻¹)).add hih
      have hden : (n : ℝ) + 1 - (m : ℝ) ≠ 0 := by
        have hm1 : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hk
        linarith
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hc1 : ((n + 1 - m : ℕ) : ℝ) = (n : ℝ) + 1 - (m : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have hc2 : ((n + 1 - (m + 2) : ℕ) : ℝ) = (n : ℝ) + 1 - ((m : ℝ) + 2) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_one]; norm_num
      have hval : ((n : ℝ) + 1)⁻¹ * ((n - ((m + 1 : ℕ) : ℝ)) * J ((m + 1) + 1) -
            ε * ((m + 1 : ℕ) : ℝ) * J (m + 1 - 1)) +
          ε * (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) *
            ((((n + 1 - m : ℕ) : ℝ) / ((n : ℝ) + 1)) * J m) =
          (((n + 1 - (m + 2) : ℕ) : ℝ) / ((n : ℝ) + 1)) * J (m + 2) := by
        rw [hc1, hc2, show m + 1 - 1 = m by omega, show (m + 1) + 1 = m + 2 by omega]
        push_cast; field_simp [hn1, hden]; ring
      have hfn : (fun t ↦ W t (m + 2)) = fun t ↦ ((n : ℝ) + 1)⁻¹ * Ival t (m + 1) +
          ε * (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * W t m :=
        funext fun t ↦ hWrec t m hk
      rw [hfn, ← hval]
      exact hsum

/-- Flow conservation step (under standard Lean axioms): if $W'(t) = \frac{n + 1 - k}{n + 1} A$
and $(W^*)'(t) = \sigma \frac{k + 1}{n + 1} A$ with $\sigma^2 = 1$, then
$(k + 1) W - \sigma (n + 1 - k) W^*$ has derivative $0$. -/
theorem hasDerivWithinAt_quermass_dual_combo (n k : ℕ) {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    (I : Set ℝ) (t₀ : ℝ) {W WStar : ℝ → ℝ} {A : ℝ}
    (hW : HasDerivWithinAt W ((((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1)) * A) I t₀)
    (hWStar : HasDerivWithinAt WStar (sgn * (((k : ℝ) + 1) / ((n : ℝ) + 1)) * A) I t₀) :
    HasDerivWithinAt
      (fun t ↦ ((k : ℝ) + 1) * W t - sgn * ((n + 1 - k : ℕ) : ℝ) * WStar t) 0 I t₀ := by
  have hzero : ((k : ℝ) + 1) * ((((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1)) * A) -
      sgn * ((n + 1 - k : ℕ) : ℝ) * (sgn * (((k : ℝ) + 1) / ((n : ℝ) + 1)) * A) = 0 := by
    calc _ = (1 - sgn ^ 2) *
          (((k : ℝ) + 1) * (((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1)) * A) := by ring
      _ = 0 := by rw [hsgn, sub_self, zero_mul]
  have hfn : (fun t ↦ ((k : ℝ) + 1) * W t - sgn * ((n + 1 - k : ℕ) : ℝ) * WStar t) =
      fun t ↦ ((k : ℝ) + 1) * W t - (sgn * ((n + 1 - k : ℕ) : ℝ)) * WStar t := rfl
  rw [hfn, ← hzero]
  exact (hW.const_mul ((k : ℝ) + 1)).sub (hWStar.const_mul (sgn * ((n + 1 - k : ℕ) : ℝ)))

/-- A function with zero derivative along `Ico a b` is constant on `Ico a b`. -/
theorem eq_of_hasDerivWithinAt_zero_Ico {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ico a b, HasDerivWithinAt f 0 (Ico a b) t) {t : ℝ} (ht : t ∈ Ico a b) :
    f t = f a := by
  have hc : ContinuousOn f (Ico a b) := fun s hs ↦ (hf s hs).continuousWithinAt
  have hd : ∀ s ∈ interior (Ico a b), HasDerivWithinAt f 0 (interior (Ico a b)) s :=
    fun s hs ↦ (hf s (interior_subset hs)).mono interior_subset
  have ha : a ∈ Ico a b := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  exact le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico a b) hc hd (fun _ _ ↦ le_rfl) ha ht ht.1)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico a b) hc hd (fun _ _ ↦ le_rfl) ha ht ht.1)

/-- A strictly antitone function on `[0, T)` with limit `L` as `t ↑ T` satisfies `L < f 0`. -/
theorem strictAntiOn_tendsto_lt {T L : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hanti : StrictAntiOn f (Ico 0 T)) (htend : Tendsto f (𝓝[<] T) (𝓝 L)) : L < f 0 := by
  have hm : T / 2 ∈ Ico 0 T := ⟨by positivity, by linarith⟩
  have hle : L ≤ f (T / 2) := le_of_tendsto htend (by
    filter_upwards [Ioo_mem_nhdsLT (by linarith : T / 2 < T)] with s hs
    exact (hanti hm ⟨by linarith [hs.1], hs.2⟩ hs.1).le)
  linarith [hanti ⟨le_rfl, hT⟩ hm (by positivity)]

/-- Limit propagation through the space-form quermassintegral recurrence as `t ↑ T`. -/
theorem tendsto_quermassRec {n m : ℕ} (hm : m ≤ n) (ε T Vlim : ℝ)
    {V : ℝ → ℝ} {Ival W : ℝ → ℕ → ℝ} {Ilim Wlim : ℕ → ℝ}
    (hW0 : ∀ t, W t 0 = V t) (hW1 : ∀ t, W t 1 = ((n : ℝ) + 1)⁻¹ * Ival t 0)
    (hWrec : ∀ t k, k + 2 ≤ n → W t (k + 2) = ((n : ℝ) + 1)⁻¹ * Ival t (k + 1) +
      ε * (((k : ℝ) + 1) / ((n : ℝ) + 1 - (k : ℝ))) * W t k)
    (hWlim0 : Wlim 0 = Vlim) (hWlim1 : Wlim 1 = ((n : ℝ) + 1)⁻¹ * Ilim 0)
    (hWlimRec : ∀ k, k + 2 ≤ n → Wlim (k + 2) = ((n : ℝ) + 1)⁻¹ * Ilim (k + 1) +
      ε * (((k : ℝ) + 1) / ((n : ℝ) + 1 - (k : ℝ))) * Wlim k)
    (hV : Tendsto V (𝓝[<] T) (𝓝 Vlim))
    (hI : ∀ j, j < n → Tendsto (fun t ↦ Ival t j) (𝓝[<] T) (𝓝 (Ilim j))) :
    Tendsto (fun t ↦ W t m) (𝓝[<] T) (𝓝 (Wlim m)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simpa [hW0, hWlim0] using hV
    | 1 => simpa [hW1, hWlim1] using (hI 0 (by omega)).const_mul (((n : ℝ) + 1)⁻¹)
    | k + 2 =>
      rw [show (fun t ↦ W t (k + 2)) = fun t ↦ ((n : ℝ) + 1)⁻¹ * Ival t (k + 1) +
          ε * (((k : ℝ) + 1) / ((n : ℝ) + 1 - (k : ℝ))) * W t k from funext fun t ↦ hWrec t k hm,
        hWlimRec k hm]
      exact ((hI (k + 1) (by omega)).const_mul _).add ((ih k (by omega) (by omega)).const_mul _)

/-- A smooth de Sitter domain `K'` equals `deSitterCoordSlab (deSitterRadialHeight K')`. -/
theorem deSitterCoordSlab_radialHeight_eq_self {n : ℕ} {K' : Set (DeSitterAmbient n)}
    (hK' : IsSmoothDeSitterDomain K') :
    deSitterCoordSlab (deSitterRadialHeight K') = K' := by
  rcases isSmoothDeSitterDomain_iff.mp hK' with ⟨ρ, hρ, rfl⟩
  have hpos := (isSmoothDeSitterGraph_iff.mp hρ).2
  congr 1; ext θ
  exact deSitterRadialHeight_coordSlab (fun ψ ↦ (hpos ψ).1.le) θ

end StandardAxiomsAlgebra

/-! ### 2. Under standard Lean axioms Recurrence Expansions, Constants, and Limit Calculations -/

section RecurrenceAndConstants

private lemma doubleFactorial_cast_ne_zero (k : ℕ) : ((k‼ : ℕ) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos k).ne'

private lemma doubleFactorial_add_two_cast (k : ℕ) :
    (((k + 2)‼ : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k‼ : ℕ) : ℝ) := by
  exact_mod_cast Nat.doubleFactorial_add_two k

/-- Surface area of the unit $0$-sphere: $\omega_0 = 2$. -/
@[simp, grind =] theorem unitSphereArea_zero : unitSphereArea 0 = 2 := by
  rw [unitSphereArea_def]
  simp only [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Surface area of the unit $1$-sphere: $\omega_1 = 2 \pi$. -/
@[simp, grind =] theorem unitSphereArea_one :
    unitSphereArea 1 = 2 * Real.pi := by
  rw [unitSphereArea_def]; norm_num [Real.Gamma_one]

/-- Two-step recursion $\omega_{n+2} = \frac{2 \pi}{n + 1} \omega_n$. -/
theorem unitSphereArea_add_two (n : ℕ) :
    unitSphereArea (n + 2) =
      2 * Real.pi / (n + 1 : ℝ) * unitSphereArea n := by
  rw [unitSphereArea_def, unitSphereArea_def]
  have harg : (((n + 2 : ℕ) : ℝ) + 1) / 2 = ((n : ℝ) + 1) / 2 + 1 := by push_cast; ring
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have hrpow : Real.pi ^ (((n : ℝ) + 1) / 2 + 1) = Real.pi ^ (((n : ℝ) + 1) / 2) * Real.pi := by
    rw [Real.rpow_add Real.pi_pos, Real.rpow_one]
  rw [harg, Real.Gamma_add_one hpos.ne', hrpow]
  field_simp [(Real.Gamma_pos_of_pos hpos).ne', (by positivity : (n : ℝ) + 1 ≠ 0)]

/-- Adjacent unit-sphere area ratio in terms of double factorials. -/
theorem unitSphereArea_succ_div (n : ℕ) :
    unitSphereArea (n + 1) / unitSphereArea n =
      (if Even n then Real.pi else 2) * ((n - 1)‼ : ℝ) / (n‼ : ℝ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [unitSphereArea_zero, unitSphereArea_one]
    | 1 =>
      have h2 : unitSphereArea 2 = 4 * Real.pi := by
        rw [unitSphereArea_add_two 0, unitSphereArea_zero]; ring
      rw [h2, unitSphereArea_one, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
      field_simp [Real.pi_pos.ne']; norm_num
    | k + 2 =>
      have hωk : unitSphereArea k ≠ 0 :=
        (unitSphereArea_pos k).ne'
      have hωk1 : unitSphereArea (k + 1) ≠ 0 :=
        (unitSphereArea_pos (k + 1)).ne'
      have hstep : unitSphereArea (k + 3) /
          unitSphereArea (k + 2) = ((k + 1 : ℝ) / (k + 2 : ℝ)) *
            (unitSphereArea (k + 1) / unitSphereArea k) := by
        rw [unitSphereArea_add_two (k + 1), unitSphereArea_add_two k]; push_cast
        field_simp [hωk, hωk1, Real.pi_pos.ne',
          (by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k : ℝ) + 2 ≠ 0)]; ring
      have hnum :
          (((k + 2 - 1)‼ : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (((k - 1)‼ : ℕ) : ℝ) := by
        exact_mod_cast Nat.doubleFactorial_add_one k
      have heven : Even (k + 2) ↔ Even k := by rw [Nat.even_add]; simp
      rw [hstep, ih k (by omega), if_congr heven rfl rfl, hnum,
        doubleFactorial_add_two_cast k]
      push_cast; field_simp [(by positivity : (k : ℝ) + 2 ≠ 0), doubleFactorial_cast_ne_zero k]

/-- Closed-form spherical hemisphere limit of space-form quermassintegrals ($\varepsilon = 1$). -/
theorem sphereHalfLimit_eq {n m : ℕ} (hm : m ≤ n) {I W : ℕ → ℝ}
    (hI0 : I 0 = unitSphereArea n)
    (hIpos : ∀ j, 1 ≤ j → j < n → I j = 0)
    (hW0 : W 0 = unitSphereArea (n + 1) / 2)
    (hW1 : W 1 = I 0 / (n + 1 : ℝ))
    (hWrec : ∀ k, 1 ≤ k → k ≤ n → W (k + 1) =
      I k / (n + 1 : ℝ) + (1 : ℝ) * (k : ℝ) / ((n + 2 - k : ℕ) : ℝ) * W (k - 1)) :
    W m = (if Even n ∧ Even m then Real.pi / 2 else 1) *
      (unitSphereArea n / (n + 1 : ℝ)) *
      (((m - 1)‼ : ℝ) * ((n + 1 - m)‼ : ℝ) / (n‼ : ℝ)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      have hω := (unitSphereArea_pos n).ne'
      have hratio : unitSphereArea (n + 1) =
          ((if Even n then Real.pi else 2) * ((n - 1)‼ : ℝ) / (n‼ : ℝ)) *
            unitSphereArea n := by
        rw [← unitSphereArea_succ_div n, div_mul_cancel₀ _ hω]
      have hfac :
          (((n + 1)‼ : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (((n - 1)‼ : ℕ) : ℝ) := by
        exact_mod_cast Nat.doubleFactorial_add_one n
      rw [hW0, hratio]
      simp only [Even.zero, and_true, Nat.zero_sub, Nat.doubleFactorial, Nat.cast_one, one_mul,
        Nat.sub_zero, hfac]
      push_cast; split_ifs <;> field_simp [(by positivity : (n : ℝ) + 1 ≠ 0),
        doubleFactorial_cast_ne_zero (n - 1), doubleFactorial_cast_ne_zero n]
    | 1 =>
      have hnot : ¬ (Even n ∧ Even 1) := fun h ↦ absurd h.2 (by decide)
      rw [hW1, hI0, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      simp only [Nat.sub_self, Nat.doubleFactorial, Nat.cast_one, one_mul, Nat.add_sub_cancel]
      field_simp [doubleFactorial_cast_ne_zero n]
    | r + 2 =>
      have hstep := hWrec (r + 1) (by omega) (by omega)
      have hI := hIpos (r + 1) (by omega) (by omega)
      have hr := ih r (by omega) (by omega)
      have heven : (Even n ∧ Even (r + 2)) ↔ (Even n ∧ Even r) := by simp [Nat.even_add]
      have hnum :
          (((r + 1)‼ : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * (((r - 1)‼ : ℕ) : ℝ) := by
        exact_mod_cast Nat.doubleFactorial_add_one r
      have hden : (((n + 1 - r)‼ : ℕ) : ℝ) =
          ((n + 1 - r : ℕ) : ℝ) * (((n + 1 - (r + 2))‼ : ℕ) : ℝ) := by
        rw [show n + 1 - r = (n + 1 - (r + 2)) + 2 by omega, doubleFactorial_add_two_cast,
          show n + 1 - (r + 2) + 2 = n + 1 - r by omega]
      rw [show r + 2 = (r + 1) + 1 by omega, hstep, hI, show r + 1 - 1 = r by omega, hr,
        show n + 2 - (r + 1) = n + 1 - r by omega, if_congr heven rfl rfl,
        show r + 1 + 1 - 1 = r + 1 by omega, hnum, hden]
      push_cast
      have hdn : (n : ℝ) + 1 - (r : ℝ) ≠ 0 := by
        have hle : (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hm
        linarith
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      field_simp [hdn]; ring

/-- The Hu–Li spherical duality constant $C_{n,k}^{\mathbb{S}}$. -/
def sphereDualConst (n k : ℕ) : ℝ :=
  (if Even n ∧ Even k then Real.pi / 2 else 1) *
    (unitSphereArea n / ((n : ℝ) + 1)) *
    (((n - k + 1)‼ : ℝ) * ((k + 1)‼ : ℝ) / (n‼ : ℝ))

/-- Definitional unfolding lemma for `sphereDualConst`. -/
theorem sphereDualConst_def (n k : ℕ) :
    sphereDualConst n k = (if Even n ∧ Even k then Real.pi / 2 else 1) *
      (unitSphereArea n / ((n : ℝ) + 1)) *
      (((n - k + 1)‼ : ℝ) * ((k + 1)‼ : ℝ) / (n‼ : ℝ)) := rfl

/-- Spherical duality constant identity: $(n + 1 - k) W_{n - k} = C_{n,k}^{\mathbb{S}}$. -/
theorem sphereDualConst_eq {n k : ℕ} (hk : k ≤ n) {I W : ℕ → ℝ}
    (hI0 : I 0 = unitSphereArea n)
    (hIpos : ∀ j, 1 ≤ j → j < n → I j = 0)
    (hW0 : W 0 = unitSphereArea (n + 1) / 2)
    (hW1 : W 1 = I 0 / (n + 1 : ℝ))
    (hWrec : ∀ j, 1 ≤ j → j ≤ n → W (j + 1) =
      I j / (n + 1 : ℝ) + (1 : ℝ) * (j : ℝ) / ((n + 2 - j : ℕ) : ℝ) * W (j - 1)) :
    ((n + 1 - k : ℕ) : ℝ) * W (n - k) = sphereDualConst n k := by
  rw [sphereDualConst_def, sphereHalfLimit_eq (Nat.sub_le n k) hI0 hIpos hW0 hW1 hWrec]
  have heven : (Even n ∧ Even (n - k)) ↔ (Even n ∧ Even k) := by
    refine ⟨fun ⟨hn, hnk⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn, hk_e⟩ ↦ ⟨hn, ?_⟩⟩
    · have hadd : n - k + k = n := Nat.sub_add_cancel hk
      rw [← hadd, Nat.even_add] at hn; exact hn.mp hnk
    · exact (Nat.even_sub hk).mpr ⟨fun _ ↦ hk_e, fun _ ↦ hn⟩
  have hfac : (((n - k + 1)‼ : ℕ) : ℝ) =
      ((n + 1 - k : ℕ) : ℝ) * (((n - k - 1)‼ : ℕ) : ℝ) := by
    rw [show n + 1 - k = n - k + 1 by omega]
    exact_mod_cast Nat.doubleFactorial_add_one (n - k)
  rw [if_congr heven rfl rfl, show n + 1 - (n - k) = k + 1 by omega, hfac]; ring

/-- Closed-form de Sitter coordinate-slice limit of quermassintegrals ($\varepsilon = -1$). -/
theorem deSitterZeroLimit_eq {n m : ℕ} (hm : m ≤ n) {ω : ℝ} {I W : ℕ → ℝ}
    (hI0 : I 0 = ω) (hIpos : ∀ j, 1 ≤ j → j < n → I j = 0)
    (hW0 : W 0 = 0) (hW1 : W 1 = I 0 / (n + 1 : ℝ))
    (hWrec : ∀ k, 1 ≤ k → k ≤ n → W (k + 1) =
      I k / (n + 1 : ℝ) + (-1 : ℝ) * (k : ℝ) / ((n + 2 - k : ℕ) : ℝ) * W (k - 1)) :
    W m = if Odd m then (-1 : ℝ) ^ ((m - 1) / 2) * (ω / (n + 1 : ℝ)) *
      (((m - 1)‼ : ℝ) * ((n + 1 - m)‼ : ℝ) / (n‼ : ℝ)) else 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [hW0]
    | 1 =>
      rw [hW1, hI0, ite_eq_left_iff.mpr fun h ↦ absurd (by decide : Odd 1) h]
      simp only [Nat.sub_self, Nat.doubleFactorial, Nat.cast_one, one_mul, Nat.add_sub_cancel]
      field_simp [doubleFactorial_cast_ne_zero n]; ring
    | r + 2 =>
      have hstep := hWrec (r + 1) (by omega) (by omega)
      have hI := hIpos (r + 1) (by omega) (by omega)
      have hr := ih r (by omega) (by omega)
      have hodd : Odd (r + 2) ↔ Odd r := by simp [Nat.odd_add]
      rw [show r + 2 = (r + 1) + 1 by omega, hstep, hI, show r + 1 - 1 = r by omega, hr,
        show n + 2 - (r + 1) = n + 1 - r by omega, if_congr hodd rfl rfl]
      split_ifs with hod
      · obtain ⟨j, rfl⟩ := hod
        have hnum : (((2 * j + 1 + 1)‼ : ℕ) : ℝ) =
            ((2 * j + 1 + 1 : ℕ) : ℝ) * (((2 * j + 1 - 1)‼ : ℕ) : ℝ) := by
          exact_mod_cast Nat.doubleFactorial_add_one (2 * j + 1)
        have hden : (((n + 1 - (2 * j + 1))‼ : ℕ) : ℝ) =
            ((n + 1 - (2 * j + 1) : ℕ) : ℝ) * (((n + 1 - (2 * j + 1 + 2))‼ : ℕ) : ℝ) := by
          rw [show n + 1 - (2 * j + 1) = (n + 1 - (2 * j + 1 + 2)) + 2 by omega,
            doubleFactorial_add_two_cast, show n + 1 - (2 * j + 1 + 2) + 2 = n + 1 - (2 * j + 1)
              by omega]
        have hpow : (-1 : ℝ) ^ ((2 * j + 1 + 1) / 2) =
            -((-1 : ℝ) ^ ((2 * j + 1 - 1) / 2)) := by
          rw [show (2 * j + 1 + 1) / 2 = (2 * j + 1 - 1) / 2 + 1 by omega, pow_succ]
          ring
        have hdn : ((n - 2 * j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [show 2 * j + 1 + 1 + 1 - 1 = 2 * j + 1 + 1 by omega, hnum, hden, hpow,
          show n + 1 - (2 * j + 1) = n - 2 * j by omega]
        push_cast; field_simp [hdn]; ring
      · simp

/-- The Hu–Li hyperbolic/de Sitter duality constant $C_{n,k}^{\mathbb{H}}$. -/
def hypDualConst (n k : ℕ) : ℝ :=
  if Odd (n - k) then (-1 : ℝ) ^ ((n - k + 1) / 2) *
    (unitSphereArea n / ((n : ℝ) + 1)) *
    (((n - k + 1)‼ : ℝ) * ((k + 1)‼ : ℝ) / (n‼ : ℝ)) else 0

/-- Definitional unfolding lemma for `hypDualConst`. -/
theorem hypDualConst_def (n k : ℕ) :
    hypDualConst n k = if Odd (n - k) then (-1 : ℝ) ^ ((n - k + 1) / 2) *
      (unitSphereArea n / ((n : ℝ) + 1)) *
      (((n - k + 1)‼ : ℝ) * ((k + 1)‼ : ℝ) / (n‼ : ℝ)) else 0 := rfl

/-- Hyperbolic–de Sitter duality constant identity:
$-(n + 1 - k) W_{n - k} = C_{n,k}^{\mathbb{H}}$ in the $\Sigma_0$ limit. -/
theorem hypDualConst_eq {n k : ℕ} (hk : k ≤ n) {I W : ℕ → ℝ}
    (hI0 : I 0 = unitSphereArea n)
    (hIpos : ∀ j, 1 ≤ j → j < n → I j = 0)
    (hW0 : W 0 = 0) (hW1 : W 1 = I 0 / (n + 1 : ℝ))
    (hWrec : ∀ j, 1 ≤ j → j ≤ n → W (j + 1) =
      I j / (n + 1 : ℝ) + (-1 : ℝ) * (j : ℝ) / ((n + 2 - j : ℕ) : ℝ) * W (j - 1)) :
    -(((n + 1 - k : ℕ) : ℝ) * W (n - k)) = hypDualConst n k := by
  rw [hypDualConst_def, deSitterZeroLimit_eq (Nat.sub_le n k) hI0 hIpos hW0 hW1 hWrec]
  split_ifs with hodd
  · obtain ⟨r, hr⟩ := hodd
    have hfac : (((n - k + 1)‼ : ℕ) : ℝ) =
        ((n + 1 - k : ℕ) : ℝ) * (((n - k - 1)‼ : ℕ) : ℝ) := by
      rw [show n + 1 - k = n - k + 1 by omega]
      exact_mod_cast Nat.doubleFactorial_add_one (n - k)
    have hpow : (-1 : ℝ) ^ ((n - k + 1) / 2) = -((-1 : ℝ) ^ ((n - k - 1) / 2)) := by
      rw [show (n - k + 1) / 2 = (n - k - 1) / 2 + 1 by omega, pow_succ]; ring
    rw [show n + 1 - (n - k) = k + 1 by omega, hfac, hpow]; ring
  · ring

/-- Concrete base-case evaluations: $C_{1,0}^{\mathbb{S}} = 2\pi$, $C_{1,0}^{\mathbb{H}} = -2\pi$,
and $C_{1,1}^{\mathbb{H}} = 0$. -/
theorem dualConst_one_examples :
    sphereDualConst 1 0 = 2 * Real.pi ∧ hypDualConst 1 0 = -(2 * Real.pi) ∧
      hypDualConst 1 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sphereDualConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by decide),
      unitSphereArea_one]
    norm_num [Nat.doubleFactorial]; ring
  · rw [hypDualConst_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide : Odd (1 - 0)) h,
      unitSphereArea_one]
    norm_num [Nat.doubleFactorial]; ring
  · rw [hypDualConst_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)

end RecurrenceAndConstants

end SpaceForm

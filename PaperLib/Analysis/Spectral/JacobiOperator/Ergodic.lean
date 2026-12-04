module

public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import Mathlib.Dynamics.Ergodic.Function
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Dynamically Defined Ergodic Jacobi Operators and Pastur's Theorem

Dynamically generated whole-line Jacobi operators $J_\omega = J_{a(\omega), b(\omega)}$ driven by
an invertible bimeasurable transformation $T : \Omega \simeq^m \Omega$ and bounded measurable
observables $A, V : \Omega \to \mathbb{R}$: uniform operator-norm bounds, unitary shift covariance
$J_{T\omega} = S J_\omega S^*$, weak and operator-norm resolvent measurability via Neumann series
and separability of $\ell^2(\mathbb{Z}; \mathbb{C})$, and Pastur's theorem on almost-sure
non-randomness of the spectrum using standard Lean axioms.

## Main declarations

- `ergodicHopping`, `ergodicPotential`, `ergodicJacobi`: dynamically generated bounded hopping
  sequence, on-site potential, and whole-line Jacobi operator $J_\omega$.
- `norm_ergodicJacobi_le`, `ergodicJacobi_apply_map`: uniform operator-norm bound
  $\|J_\omega\| \le M_0 + 2C_0$ and shift covariance $J_{T\omega} = S J_\omega S^*$.
- `isUnit_ergodicJacobi_sub`, `measurable_inner_inverse_ergodicJacobi_sub`,
  `measurable_norm_inverse_ergodicJacobi_sub`: resolvent invertibility, weak resolvent
  measurability, and operator-norm resolvent measurability for $\|z\| > M_0 + 2C_0$.
- `pastur_ergodic_spectrum`: Pastur's ergodic spectrum theorem yielding a deterministic nonempty
  compact spectrum $S \subseteq [-(M_0 + 2C_0), M_0 + 2C_0]$ on a strictly $T$-invariant
  full-measure event $\Omega_0$.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace JacobiOperator

/-! ### Dynamically Defined Ergodic Jacobi Operators and Pastur's Theorem -/

private lemma nontrivial_l2_int : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) :=
  ⟨⟨lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ), 0, fun h ↦ by
    have h0 : lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ) 0 = 0 := congr($h 0); simp at h0⟩⟩

private lemma int_step_induction {P : ℤ → Prop} (h0 : P 0)
    (hsucc : ∀ n : ℤ, P n → P (n + 1)) (hpred : ∀ n : ℤ, P n → P (n - 1)) (n : ℤ) : P n := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · induction k with
    | zero => exact h0
    | succ k ih => simpa [Nat.cast_add, Nat.cast_one] using hsucc k ih
  · induction k with
    | zero => simpa using h0
    | succ k ih =>
      simpa [Nat.cast_add, Nat.cast_one, sub_eq_add_neg, add_comm, add_left_comm] using
        hpred (-(k : ℤ)) ih

section ErgodicDefinitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Dynamically generated hopping sequence $a_n(\omega) = A(T^n\omega) \in \ell^\infty(\mathbb{Z};
\mathbb{R})$ along $T : \Omega \simeq^m \Omega$. -/
def ergodicHopping (T : Ω ≃ᵐ Ω) (A : Ω → ℝ) {C₀ : ℝ} (hbA : ∀ ω, |A ω| ≤ C₀) (ω : Ω) :
    lp (fun _ : ℤ ↦ ℝ) ⊤ := ⟨fun n : ℤ ↦ A ((T.toEquiv ^ n) ω),
    memℓp_infty ⟨C₀, by rintro _ ⟨n, rfl⟩; simpa [Real.norm_eq_abs] using hbA _⟩⟩

/-- Definitional equality for the underlying sequence of `ergodicHopping`. -/
lemma ergodicHopping_def (T : Ω ≃ᵐ Ω) (A : Ω → ℝ) {C₀ : ℝ} (hbA : ∀ ω, |A ω| ≤ C₀) (ω : Ω) :
    (ergodicHopping T A hbA ω : ℤ → ℝ) = fun n : ℤ ↦ A ((T.toEquiv ^ n) ω) := by rfl

/-- Coordinate evaluation of `ergodicHopping T A hbA ω` at site `n`. -/
@[simp, grind =] lemma ergodicHopping_apply (T : Ω ≃ᵐ Ω) (A : Ω → ℝ) {C₀ : ℝ}
    (hbA : ∀ ω, |A ω| ≤ C₀) (ω : Ω) (n : ℤ) :
    ergodicHopping T A hbA ω n = A ((T.toEquiv ^ n) ω) := by rfl

/-- Dynamically generated on-site potential $b_n(\omega) = V(T^n\omega) \in \ell^\infty(\mathbb{Z};
\mathbb{R})$ along $T : \Omega \simeq^m \Omega$. -/
def ergodicPotential (T : Ω ≃ᵐ Ω) (V : Ω → ℝ) {M₀ : ℝ} (hbV : ∀ ω, |V ω| ≤ M₀) (ω : Ω) :
    lp (fun _ : ℤ ↦ ℝ) ⊤ := ⟨fun n : ℤ ↦ V ((T.toEquiv ^ n) ω),
    memℓp_infty ⟨M₀, by rintro _ ⟨n, rfl⟩; simpa [Real.norm_eq_abs] using hbV _⟩⟩

/-- Definitional equality for the underlying sequence of `ergodicPotential`. -/
lemma ergodicPotential_def (T : Ω ≃ᵐ Ω) (V : Ω → ℝ) {M₀ : ℝ} (hbV : ∀ ω, |V ω| ≤ M₀) (ω : Ω) :
    (ergodicPotential T V hbV ω : ℤ → ℝ) = fun n : ℤ ↦ V ((T.toEquiv ^ n) ω) := by rfl

/-- Coordinate evaluation of `ergodicPotential T V hbV ω` at site `n`. -/
@[simp, grind =] lemma ergodicPotential_apply (T : Ω ≃ᵐ Ω) (V : Ω → ℝ) {M₀ : ℝ}
    (hbV : ∀ ω, |V ω| ≤ M₀) (ω : Ω) (n : ℤ) :
    ergodicPotential T V hbV ω n = V ((T.toEquiv ^ n) ω) := by rfl

/-- Dynamically defined whole-line Jacobi operator $J_\omega := J_{a(\omega), b(\omega)}$. -/
def ergodicJacobi (T : Ω ≃ᵐ Ω) (A V : Ω → ℝ) {C₀ M₀ : ℝ}
    (hbA : ∀ ω, |A ω| ≤ C₀) (hbV : ∀ ω, |V ω| ≤ M₀) (ω : Ω) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  jacobiOperator (ergodicHopping T A hbA ω) (ergodicPotential T V hbV ω)

/-- Definitional equality for `ergodicJacobi`. -/
lemma ergodicJacobi_def (T : Ω ≃ᵐ Ω) (A V : Ω → ℝ) {C₀ M₀ : ℝ}
    (hbA : ∀ ω, |A ω| ≤ C₀) (hbV : ∀ ω, |V ω| ≤ M₀) (ω : Ω) : ergodicJacobi T A V hbA hbV ω =
      jacobiOperator (ergodicHopping T A hbA ω) (ergodicPotential T V hbV ω) := by rfl

/-- Coordinate evaluation of `ergodicJacobi T A V hbA hbV ω ψ` at site `n`. -/
@[simp, grind =] lemma ergodicJacobi_apply (T : Ω ≃ᵐ Ω) (A V : Ω → ℝ) {C₀ M₀ : ℝ}
    (hbA : ∀ ω, |A ω| ≤ C₀) (hbV : ∀ ω, |V ω| ≤ M₀) (ω : Ω)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) : ergodicJacobi T A V hbA hbV ω ψ n =
      (A ((T.toEquiv ^ n) ω) : ℂ) * ψ (n + 1) + (V ((T.toEquiv ^ n) ω) : ℂ) * ψ n +
        (A ((T.toEquiv ^ (n - 1)) ω) : ℂ) * ψ (n - 1) := by simp [ergodicJacobi_def]

/-- Uniform operator norm bound $\|J_\omega\| \le M_0 + 2C_0$ for all $\omega \in \Omega$. -/
theorem norm_ergodicJacobi_le (T : Ω ≃ᵐ Ω) {A V : Ω → ℝ} {C₀ M₀ : ℝ}
    (hbA : ∀ ω, |A ω| ≤ C₀) (hbV : ∀ ω, |V ω| ≤ M₀) (ω : Ω) :
    ‖ergodicJacobi T A V hbA hbV ω‖ ≤ M₀ + 2 * C₀ := by
  have ha_le : ‖ergodicHopping T A hbA ω‖ ≤ C₀ :=
    lp.norm_le_of_forall_le ((abs_nonneg (A ω)).trans (hbA ω)) fun n ↦ by
      simpa [Real.norm_eq_abs] using hbA _
  have hb_le : ‖ergodicPotential T V hbV ω‖ ≤ M₀ :=
    lp.norm_le_of_forall_le ((abs_nonneg (V ω)).trans (hbV ω)) fun n ↦ by
      simpa [Real.norm_eq_abs] using hbV _
  rw [ergodicJacobi_def]; exact (norm_jacobiOperator_le _ _).trans (by linarith)

/-- Shift covariance $J_{T\omega} = S J_\omega S^*$ of dynamically defined Jacobi operators. -/
theorem ergodicJacobi_apply_map (T : Ω ≃ᵐ Ω) (A V : Ω → ℝ) {C₀ M₀ : ℝ}
    (hbA : ∀ ω, |A ω| ≤ C₀) (hbV : ∀ ω, |V ω| ≤ M₀) (ω : Ω) : ergodicJacobi T A V hbA hbV (T ω) =
      bilateralShift.toLinearIsometry.toContinuousLinearMap ∘L ergodicJacobi T A V hbA hbV ω ∘L
        bilateralShift.symm.toLinearIsometry.toContinuousLinearMap := by
  have hzpow : ∀ m : ℤ, (T.toEquiv ^ m) (T ω) = (T.toEquiv ^ (m + 1)) ω := fun m ↦ by
    rw [zpow_add_one]; rfl
  ext ψ n; simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, bilateralShift_apply, ergodicJacobi_apply,
    bilateralShift_symm_apply, hzpow]
  simp [show n + 1 - 1 = n by omega, show n - 1 + 1 = n by omega]

private lemma measurable_zpow_apply (T : Ω ≃ᵐ Ω) (n : ℤ) :
    Measurable fun ω : Ω ↦ (T.toEquiv ^ n) ω :=
  int_step_induction (P := fun m ↦ Measurable fun ω : Ω ↦ (T.toEquiv ^ m) ω) measurable_id'
    (fun m hm ↦ by
      have heq : (fun ω : Ω ↦ (T.toEquiv ^ (m + 1)) ω) = fun ω ↦ T ((T.toEquiv ^ m) ω) := by
        ext ω; rw [add_comm m 1, zpow_one_add]; rfl
      rw [heq]; exact T.measurable.comp hm)
    (fun m hm ↦ by
      have heq : (fun ω : Ω ↦ (T.toEquiv ^ (m - 1)) ω) = fun ω ↦ T.symm ((T.toEquiv ^ m) ω) := by
        ext ω; rw [sub_eq_add_neg, add_comm m (-1), zpow_add, zpow_neg_one]; rfl
      rw [heq]; exact T.symm.measurable.comp hm) n

private lemma measurable_tsum_nat_complex {f : ℕ → Ω → ℂ}
    (hf : ∀ k, Measurable (f k)) (hs : ∀ ω, Summable fun k ↦ f k ω) :
    Measurable fun ω ↦ ∑' k, f k ω := by
  refine measurable_of_tendsto_metrizable
    (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦ hf k) ?_
  rw [tendsto_pi_nhds]; exact fun ω ↦ (hs ω).hasSum.tendsto_sum_nat

private lemma measurable_tsum_int_complex {f : ℤ → Ω → ℂ}
    (hf : ∀ n, Measurable (f n)) (hs : ∀ ω, Summable fun n ↦ f n ω) :
    Measurable fun ω ↦ ∑' n, f n ω := by
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  have heq : (fun ω ↦ ∑' n : ℤ, f n ω) = fun ω ↦ ∑' k : ℕ, f (e k) ω :=
    funext fun ω ↦ (e.tsum_eq (fun n ↦ f n ω)).symm
  rw [heq]; exact measurable_tsum_nat_complex (fun k ↦ hf (e k)) fun ω ↦ e.summable_iff.mpr (hs ω)

private lemma measurable_pow_ergodicJacobi_coord (T : Ω ≃ᵐ Ω) {A V : Ω → ℝ}
    (hA : Measurable A) (hV : Measurable V) {C₀ M₀ : ℝ}
    (hbA : ∀ ω, |A ω| ≤ C₀) (hbV : ∀ ω, |V ω| ≤ M₀)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ∀ (k : ℕ) (n : ℤ), Measurable fun ω : Ω ↦ ((ergodicJacobi T A V hbA hbV ω ^ k) ψ) n
  | 0, n => by change Measurable fun _ : Ω ↦ ψ n; exact measurable_const
  | k + 1, n => by
    have heq : (fun ω : Ω ↦ ((ergodicJacobi T A V hbA hbV ω ^ (k + 1)) ψ) n) = fun ω ↦
          (A ((T.toEquiv ^ n) ω) : ℂ) * ((ergodicJacobi T A V hbA hbV ω ^ k) ψ) (n + 1) +
            (V ((T.toEquiv ^ n) ω) : ℂ) * ((ergodicJacobi T A V hbA hbV ω ^ k) ψ) n +
            (A ((T.toEquiv ^ (n - 1)) ω) : ℂ) *
              ((ergodicJacobi T A V hbA hbV ω ^ k) ψ) (n - 1) := by
      ext ω; rw [pow_succ']; exact ergodicJacobi_apply T A V hbA hbV ω _ n
    rw [heq]
    have hmA : ∀ m : ℤ, Measurable fun ω : Ω ↦ (A ((T.toEquiv ^ m) ω) : ℂ) := fun m ↦
      Complex.continuous_ofReal.measurable.comp (hA.comp (measurable_zpow_apply T m))
    have hmV : Measurable fun ω : Ω ↦ (V ((T.toEquiv ^ n) ω) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (hV.comp (measurable_zpow_apply T n))
    exact (((hmA n).mul (measurable_pow_ergodicJacobi_coord T hA hV hbA hbV ψ k (n + 1))).add
      (hmV.mul (measurable_pow_ergodicJacobi_coord T hA hV hbA hbV ψ k n))).add
      ((hmA (n - 1)).mul (measurable_pow_ergodicJacobi_coord T hA hV hbA hbV ψ k (n - 1)))

/-- For every $z \in \mathbb{C}$ with $\|z\| > M_0 + 2C_0$ and every $\omega \in \Omega$, the
shifted operator $J_\omega - z I$ is invertible in $\mathcal{B}(\ell^2(\mathbb{Z}; \mathbb{C}))$. -/
theorem isUnit_ergodicJacobi_sub (T : Ω ≃ᵐ Ω) {A V : Ω → ℝ} {C₀ M₀ : ℝ}
    (hbA : ∀ ω, |A ω| ≤ C₀) (hbV : ∀ ω, |V ω| ≤ M₀) {z : ℂ} (hz : M₀ + 2 * C₀ < ‖z‖)
    (ω : Ω) : IsUnit
      (ergodicJacobi T A V hbA hbV ω - z • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2)) := by
  have : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) := nontrivial_l2_int
  have hnorm_lt : ‖ergodicJacobi T A V hbA hbV ω‖ < ‖z‖ :=
    (norm_ergodicJacobi_le T hbA hbV ω).trans_lt hz
  have hnotMem : z ∉ spectrum ℂ (ergodicJacobi T A V hbA hbV ω) := fun hmem ↦
    not_le_of_gt hnorm_lt (spectrum.norm_le_norm_of_mem hmem)
  rw [spectrum.mem_iff, not_not] at hnotMem
  have hneg : ergodicJacobi T A V hbA hbV ω - z • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2) =
      -(algebraMap ℂ _ z - ergodicJacobi T A V hbA hbV ω) := by
    rw [Algebra.algebraMap_eq_smul_one, neg_sub]; rfl
  exact hneg ▸ hnotMem.neg

private lemma inverse_sub_eq_neumann {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {J : E →L[ℂ] E} {z : ℂ} (hz : ‖J‖ < ‖z‖) :
    Ring.inverse (J - z • ContinuousLinearMap.id ℂ E) = (-z)⁻¹ • ∑' k : ℕ, (z⁻¹ • J) ^ k := by
  have hz0 : z ≠ 0 := fun h0 ↦ by linarith [norm_nonneg J, show ‖J‖ < 0 by simpa [h0] using hz]
  have hlt1 : ‖z⁻¹ • J‖ < 1 := by
    rw [norm_smul, norm_inv]; exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hz0)).mpr (by simpa using hz)
  have hinv1 : Ring.inverse ((1 : E →L[ℂ] E) - z⁻¹ • J) = ∑' k : ℕ, (z⁻¹ • J) ^ k :=
    NormedRing.inverse_one_sub (z⁻¹ • J) hlt1
  let u1 := (Units.oneSub (z⁻¹ • J) hlt1).isUnit.unit
  let uz : (E →L[ℂ] E)ˣ :=
    { val := (-z : ℂ) • (1 : E →L[ℂ] E)
      inv := (-z)⁻¹ • (1 : E →L[ℂ] E)
      val_inv := by
        rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (neg_ne_zero.mpr hz0), one_smul]
      inv_val := by
        rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ (neg_ne_zero.mpr hz0), one_smul] }
  have hprod : J - z • ContinuousLinearMap.id ℂ E = ↑(uz * u1) := by
    ext x; change J x - z • x = (-z) • (x - z⁻¹ • J x)
    rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hz0]; simp [sub_eq_add_neg, add_comm]
  rw [hprod, Ring.inverse_unit, mul_inv_rev, Units.val_mul, ← Ring.inverse_unit u1]
  change Ring.inverse ((1 : E →L[ℂ] E) - z⁻¹ • J) * ((-z)⁻¹ • (1 : E →L[ℂ] E)) = _
  rw [hinv1, mul_smul_comm, mul_one]

/-- Weak resolvent measurability: for measurable $A, V : \Omega \to \mathbb{R}$, every $\phi, \psi
\in \ell^2(\mathbb{Z}; \mathbb{C})$, and every $z \in \mathbb{C}$ with $\|z\| > M_0 + 2C_0$, $\omega
\mapsto \langle \phi, (J_\omega - z I)^{-1}\psi \rangle$ is measurable. -/
theorem measurable_inner_inverse_ergodicJacobi_sub (T : Ω ≃ᵐ Ω) {A V : Ω → ℝ}
    (hA : Measurable A) (hV : Measurable V) {C₀ M₀ : ℝ}
    (hbA : ∀ ω, |A ω| ≤ C₀) (hbV : ∀ ω, |V ω| ≤ M₀) {z : ℂ} (hz : M₀ + 2 * C₀ < ‖z‖)
    (ϕ ψ : lp (fun _ : ℤ ↦ ℂ) 2) : Measurable fun ω : Ω ↦ ⟪ϕ, Ring.inverse
        (ergodicJacobi T A V hbA hbV ω -
          z • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2)) ψ⟫_ℂ := by
  have hm_pow : ∀ k : ℕ,
      Measurable fun ω : Ω ↦ ⟪ϕ, ((ergodicJacobi T A V hbA hbV ω ^ k) ψ)⟫_ℂ := fun k ↦ by
    have heq : (fun ω : Ω ↦ ⟪ϕ, ((ergodicJacobi T A V hbA hbV ω ^ k) ψ)⟫_ℂ) =
        fun ω ↦ ∑' n : ℤ, starRingEnd ℂ (ϕ n) * ((ergodicJacobi T A V hbA hbV ω ^ k) ψ) n := by
      ext ω; simp [lp.inner_eq_tsum, mul_comm]
    rw [heq]; exact measurable_tsum_int_complex
      (fun n ↦ measurable_const.mul (measurable_pow_ergodicJacobi_coord T hA hV hbA hbV ψ k n))
      fun ω ↦ by simpa [mul_comm] using
        lp.summable_inner (𝕜 := ℂ) ϕ ((ergodicJacobi T A V hbA hbV ω ^ k) ψ)
  let evalΨ : (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) →L[ℂ] ℂ :=
    (innerSL ℂ ϕ).comp (ContinuousLinearMap.apply ℂ (lp (fun _ : ℤ ↦ ℂ) 2) ψ)
  have hsum_op : ∀ ω : Ω, Summable (fun k : ℕ ↦ (z⁻¹ • ergodicJacobi T A V hbA hbV ω) ^ k) := by
    intro ω
    have hnorm_lt : ‖ergodicJacobi T A V hbA hbV ω‖ < ‖z‖ :=
      (norm_ergodicJacobi_le T hbA hbV ω).trans_lt hz
    have hz0 : z ≠ 0 := fun h0 ↦ by
      linarith [norm_nonneg (ergodicJacobi T A V hbA hbV ω),
        show ‖ergodicJacobi T A V hbA hbV ω‖ < 0 by simpa [h0] using hnorm_lt]
    refine summable_geometric_of_norm_lt_one ?_
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hz0)).mpr (by simpa using hnorm_lt)
  have hformula : ∀ ω : Ω, ⟪ϕ, Ring.inverse
        (ergodicJacobi T A V hbA hbV ω - z • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2)) ψ⟫_ℂ =
        (-z)⁻¹ * ∑' k : ℕ, (z⁻¹) ^ k * ⟪ϕ, ((ergodicJacobi T A V hbA hbV ω ^ k) ψ)⟫_ℂ := by
    intro ω; rw [inverse_sub_eq_neumann ((norm_ergodicJacobi_le T hbA hbV ω).trans_lt hz),
      smul_apply, inner_smul_right]
    congr 1; simpa [evalΨ, smul_pow] using evalΨ.map_tsum (hsum_op ω)
  simp_rw [hformula]
  exact measurable_const.mul (measurable_tsum_nat_complex (fun k ↦ measurable_const.mul (hm_pow k))
    fun ω ↦ by simpa [evalΨ, smul_pow] using evalΨ.summable (hsum_op ω))

private lemma opNorm_eq_iSup_dense_closedBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u : ℕ → H} (hu_ball : ∀ i, ‖u i‖ ≤ 1)
    (hu_dense : Metric.closedBall (0 : H) 1 ⊆ closure (Set.range u)) (B : H →L[ℂ] H) :
    ‖B‖ₑ = ⨆ p : ℕ × ℕ, ‖⟪u p.1, B (u p.2)⟫_ℂ‖ₑ := by
  have hterm_le : ∀ p : ℕ × ℕ, ‖⟪u p.1, B (u p.2)⟫_ℂ‖ₑ ≤ ‖B‖ₑ := fun p ↦ by
    refine eNorm_le_iff_norm_le.mpr ?_
    calc ‖⟪u p.1, B (u p.2)⟫_ℂ‖ ≤ ‖u p.1‖ * ‖B (u p.2)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖B‖ * ‖u p.2‖) :=
          mul_le_mul (hu_ball p.1) (B.le_opNorm (u p.2)) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖B‖ * 1) := by gcongr; exact hu_ball p.2
      _ = ‖B‖ := by ring
  refine le_antisymm ?_ (iSup_le hterm_le)
  let M : ℝ≥0∞ := ⨆ p : ℕ × ℕ, ‖⟪u p.1, B (u p.2)⟫_ℂ‖ₑ
  have hM_lt_top : M < ⊤ := lt_of_le_of_lt (iSup_le hterm_le) eNorm_lt_top
  have hBu_le : ∀ j : ℕ, ‖B (u j)‖ ≤ M.toReal := fun j ↦ by
    have h_ball : Metric.closedBall (0 : H) 1 ⊆ {y : H | ‖⟪y, B (u j)⟫_ℂ‖ ≤ M.toReal} :=
      hu_dense.trans (closure_minimal (by
        rintro _ ⟨i, rfl⟩
        have hle_e := le_iSup (fun p : ℕ × ℕ ↦ ‖⟪u p.1, B (u p.2)⟫_ℂ‖ₑ) (i, j)
        exact (ENNReal.toReal_mono hM_lt_top.ne hle_e).trans_eq' (toReal_eNorm _).symm)
        (isClosed_le (by fun_prop) continuous_const))
    rcases eq_or_ne (B (u j)) 0 with h0 | hne
    · simp [h0]
    · have hpos : 0 < ‖B (u j)‖ := norm_pos_iff.mpr hne
      let c : ℂ := ((‖B (u j)‖⁻¹ : ℝ) : ℂ)
      have hc_norm : ‖c‖ = ‖B (u j)‖⁻¹ := by simp [c]
      have hy_mem : c • B (u j) ∈ Metric.closedBall (0 : H) 1 := by
        simp [norm_smul, hc_norm, inv_mul_cancel₀ hpos.ne']
      have hy_le : ‖⟪c • B (u j), B (u j)⟫_ℂ‖ ≤ M.toReal := h_ball hy_mem
      have hy_eval : ⟪c • B (u j), B (u j)⟫_ℂ = (‖B (u j)‖ : ℂ) := by
        rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
        simp only [c, Complex.conj_ofReal]; push_cast
        have hneC : (‖B (u j)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        field_simp [hneC]; rfl
      rwa [hy_eval, Complex.norm_real, norm_norm] at hy_le
  have hBx_ball : ∀ x ∈ Metric.closedBall (0 : H) 1, ‖B x‖ ≤ M.toReal := fun x hx ↦
    closure_minimal (by rintro _ ⟨j, rfl⟩; exact hBu_le j)
      (isClosed_le (continuous_norm.comp B.continuous) continuous_const) (hu_dense hx)
  have hop : ‖B‖ ≤ M.toReal := B.opNorm_le_bound ENNReal.toReal_nonneg fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let c : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
      have hc_norm : ‖c‖ = ‖x‖⁻¹ := by simp [c]
      have hy_mem : c • x ∈ Metric.closedBall (0 : H) 1 := by
        simp [norm_smul, hc_norm, inv_mul_cancel₀ hx_pos.ne']
      have hBy := hBx_ball (c • x) hy_mem; rw [map_smul, norm_smul, hc_norm] at hBy
      exact mul_comm ‖x‖ M.toReal ▸ (inv_mul_le_iff₀ hx_pos).mp hBy
  calc ‖B‖ₑ = ENNReal.ofReal (‖B‖ₑ).toReal :=
        (ENNReal.ofReal_toReal (eNorm_lt_top (x := B)).ne).symm
    _ = ENNReal.ofReal ‖B‖ := by rw [toReal_eNorm]
    _ ≤ ENNReal.ofReal M.toReal := ENNReal.ofReal_le_ofReal hop
    _ = M := ENNReal.ofReal_toReal hM_lt_top.ne

/-- Norm resolvent measurability: for measurable $A, V : \Omega \to \mathbb{R}$ and every $z \in
\mathbb{C}$ with $\|z\| > M_0 + 2C_0$, $\omega \mapsto \|(J_\omega - z
I)^{-1}\|_{\mathcal{B}(\ell^2(\mathbb{Z}))}$ is measurable. -/
theorem measurable_norm_inverse_ergodicJacobi_sub (T : Ω ≃ᵐ Ω) {A V : Ω → ℝ}
    (hA : Measurable A) (hV : Measurable V) {C₀ M₀ : ℝ}
    (hbA : ∀ ω, |A ω| ≤ C₀) (hbV : ∀ ω, |V ω| ≤ M₀) {z : ℂ} (hz : M₀ + 2 * C₀ < ‖z‖) :
    Measurable fun ω : Ω ↦ ‖Ring.inverse
        (ergodicJacobi T A V hbA hbV ω - z • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2))‖ := by
  let H := lp (fun _ : ℤ ↦ ℂ) 2
  have : TopologicalSpace.SeparableSpace H := lp.separableSpace ENNReal.ofNat_ne_top
  have : Nonempty ↥(Metric.closedBall (0 : H) 1) := ⟨⟨0, by simp⟩⟩
  obtain ⟨u_sub, hu_dense_sub⟩ := TopologicalSpace.exists_dense_seq ↥(Metric.closedBall (0 : H) 1)
  let u (i : ℕ) : H := (u_sub i).1
  have hu_ball : ∀ i : ℕ, ‖u i‖ ≤ 1 := fun i ↦ by
    have h := (u_sub i).2; rwa [Metric.mem_closedBall, dist_zero_right] at h
  have hu_cl : Metric.closedBall (0 : H) 1 ⊆ closure (Set.range u) := by
    intro x hx
    have hmem : (⟨x, hx⟩ : ↥(Metric.closedBall (0 : H) 1)) ∈ closure (Set.range u_sub) :=
      hu_dense_sub ⟨x, hx⟩
    have himg := image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hmem, rfl⟩
    rwa [← Set.range_comp] at himg
  let Rop (ω : Ω) : H →L[ℂ] H :=
    Ring.inverse (ergodicJacobi T A V hbA hbV ω - z • ContinuousLinearMap.id ℂ H)
  have hm_enorm : Measurable fun ω : Ω ↦ ‖Rop ω‖ₑ := by
    have heq : (fun ω : Ω ↦ ‖Rop ω‖ₑ) = fun ω ↦ ⨆ p : ℕ × ℕ, ‖⟪u p.1, Rop ω (u p.2)⟫_ℂ‖ₑ :=
      funext fun ω ↦ opNorm_eq_iSup_dense_closedBall hu_ball hu_cl (Rop ω)
    rw [heq]; exact Measurable.iSup fun p ↦
      (measurable_inner_inverse_ergodicJacobi_sub T hA hV hbA hbV hz (u p.1) (u p.2)).eNorm
  have hnorm_eq : (fun ω : Ω ↦ ‖Rop ω‖) = fun ω ↦ (‖Rop ω‖ₑ).toReal :=
    funext fun ω ↦ (toReal_eNorm (Rop ω)).symm
  rw [hnorm_eq]; exact ENNReal.measurable_toReal.comp hm_enorm

end ErgodicDefinitions

private lemma resolvent_norm_eq_inv_sqrt_infDist {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {B : H →L[ℂ] H}
    (hB : IsSelfAdjoint B) (x y : ℝ) (hy : 0 < y) :
    ‖Ring.inverse (B - ((x : ℂ) + (y : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ H)‖ =
      (Real.sqrt (Metric.infDist x (spectrum ℝ B) ^ 2 + y ^ 2))⁻¹ := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_im : z.im = y := by simp [z]
  have hBnorm : IsStarNormal B := hB.isStarNormal
  have hne : ∀ w ∈ spectrum ℂ B, w - z ≠ 0 := fun w hw hsub ↦ by
    have him0 : (w - z).im = 0 := by rw [hsub, Complex.zero_im]
    simp [hB.im_eq_zero_of_mem_spectrum hw, hz_im, hy.ne'] at him0
  have hcont_sub : ContinuousOn (fun w : ℂ ↦ w - z) (spectrum ℂ B) :=
    continuousOn_id.sub continuousOn_const
  have hcont_inv : ContinuousOn (fun w : ℂ ↦ (w - z)⁻¹) (spectrum ℂ B) := hcont_sub.inv₀ hne
  have hcfc_sub : cfc (fun w : ℂ ↦ w - z) B = B - z • ContinuousLinearMap.id ℂ H := by
    rw [cfc_sub (fun w : ℂ ↦ w) (fun _ ↦ z) B continuousOn_id continuousOn_const, cfc_id' ℂ B,
      cfc_const z B]; rfl
  have hcfc_inv : cfc (fun w : ℂ ↦ (w - z)⁻¹) B =
      Ring.inverse (B - z • ContinuousLinearMap.id ℂ H) := by
    rw [cfc_inv (fun w : ℂ ↦ w - z) B hne hcont_sub, hcfc_sub]
  have hspec_eq : ((↑) : ℝ → ℂ) '' spectrum ℝ B = spectrum ℂ B :=
    hB.spectrumRestricts.algebraMap_image
  have hspec_ne : (spectrum ℝ B).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty B hB
  have hspec_comp : IsCompact (spectrum ℝ B) := ContinuousFunctionalCalculus.isCompact_spectrum B
  have hnorm_formula : ∀ s : ℝ, ‖((s : ℂ) - z)⁻¹‖ = (Real.sqrt (dist x s ^ 2 + y ^ 2))⁻¹ := by
    intro s; rw [norm_inv]; congr 1
    have hdiff : (s : ℂ) - z = ((s - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by simp [z]; ring
    rw [hdiff, Complex.norm_add_mul_I, Real.dist_eq, sq_abs]; congr 1; ring
  change ‖Ring.inverse (B - z • ContinuousLinearMap.id ℂ H)‖ = _; rw [← hcfc_inv]
  refine le_antisymm (norm_cfc_le (by positivity) fun w hw ↦ ?_) ?_
  · obtain ⟨s, hs, rfl⟩ := hspec_eq ▸ hw
    rw [hnorm_formula s]
    have hd : Metric.infDist x (spectrum ℝ B) ≤ dist x s := Metric.infDist_le_dist_of_mem hs
    have hd0 : 0 ≤ Metric.infDist x (spectrum ℝ B) := Metric.infDist_nonneg
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by nlinarith))
  · obtain ⟨s₀, hs₀, hdist₀⟩ := hspec_comp.exists_infDist_eq_dist hspec_ne x
    have hw₀ : (s₀ : ℂ) ∈ spectrum ℂ B := hspec_eq ▸ ⟨s₀, hs₀, rfl⟩
    have hle := norm_apply_le_norm_cfc (fun w : ℂ ↦ (w - z)⁻¹) B hw₀ hcont_inv
    rwa [hnorm_formula s₀, ← hdist₀] at hle

private def conjCLM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) :
    (H →L[ℂ] H) ≃+* (H →L[ℂ] H) where
  toFun X := U.toLinearIsometry.toContinuousLinearMap ∘L X ∘L
    U.symm.toLinearIsometry.toContinuousLinearMap
  invFun X := U.symm.toLinearIsometry.toContinuousLinearMap ∘L X ∘L
    U.toLinearIsometry.toContinuousLinearMap
  left_inv X := by ext x; simp
  right_inv X := by ext x; simp
  map_mul' X Y := by ext x; simp
  map_add' X Y := by ext x; simp

private lemma norm_conjCLM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (B : H →L[ℂ] H) : ‖conjCLM U B‖ = ‖B‖ := by
  have hle : ∀ (V : H ≃ₗᵢ[ℂ] H) (C : H →L[ℂ] H), ‖conjCLM V C‖ ≤ ‖C‖ := fun V C ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul V.toLinearIsometry.norm_toContinuousLinearMap_le
        (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one).trans <| by
        simpa using mul_le_of_le_one_right (norm_nonneg C)
          V.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  refine le_antisymm (hle U B) ?_
  conv_lhs => rw [← (conjCLM U).left_inv B]
  exact hle U.symm (conjCLM U B)

private lemma ringInverse_conjCLM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (B : H →L[ℂ] H) : Ring.inverse (conjCLM U B) = conjCLM U (Ring.inverse B) := by
  by_cases hB : IsUnit B
  · obtain ⟨u, rfl⟩ := hB
    exact (Ring.inverse_unit (Units.map (conjCLM U).toMonoidHom u)).trans
      (by rw [Ring.inverse_unit]; rfl)
  · have hφB : ¬ IsUnit (conjCLM U B) := fun h ↦
      hB (by simpa using h.map (conjCLM U).symm.toMonoidHom)
    rw [Ring.inverse_non_unit _ hB, Ring.inverse_non_unit _ hφB, map_zero]

/-- **Pastur's ergodic spectrum theorem**: for an invertible bimeasurable probability-preserving
ergodic transformation $T : \Omega \simeq^m \Omega$ and measurable bounded observables $A, V :
\Omega \to \mathbb{R}$ ($|A| \le C_0$, $|V| \le M_0$), there exist a deterministic nonempty compact
set $S \subseteq [-(M_0 + 2C_0), M_0 + 2C_0]$ and a strictly $T$-invariant full-measure event
$\Omega_0$ ($T^{-1}(\Omega_0) = \Omega_0$, $\mu(\Omega_0) = 1$) such that
$\mathrm{Spec}_{\mathbb{R}}(J_\omega) = S$ and $\mathrm{Spec}_{\mathbb{C}}(J_\omega) = S$ for all
$\omega \in \Omega_0$. -/
theorem pastur_ergodic_spectrum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω)
    (herg : Ergodic T μ) {A V : Ω → ℝ} (hA : Measurable A) (hV : Measurable V)
    {C₀ M₀ : ℝ} (hbA : ∀ ω, |A ω| ≤ C₀) (hbV : ∀ ω, |V ω| ≤ M₀) : ∃ (S_spec : Set ℝ) (Ω₀ : Set Ω),
      S_spec.Nonempty ∧ IsCompact S_spec ∧ S_spec ⊆ Set.Icc (-(M₀ + 2 * C₀)) (M₀ + 2 * C₀) ∧
        MeasurableSet Ω₀ ∧ T ⁻¹' Ω₀ = Ω₀ ∧ μ Ω₀ = 1 ∧ ∀ ω ∈ Ω₀,
          spectrum ℝ (ergodicJacobi T A V hbA hbV ω) = S_spec ∧
            spectrum ℂ (ergodicJacobi T A V hbA hbV ω) = ((↑) : ℝ → ℂ) '' S_spec := by
  obtain ⟨ω_init, -⟩ := nonempty_of_measure_ne_zero (by simp : μ Set.univ ≠ 0)
  have hC₀ : 0 ≤ C₀ := (abs_nonneg (A ω_init)).trans (hbA ω_init)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg (V ω_init)).trans (hbV ω_init)
  let R : ℝ := M₀ + 2 * C₀
  have hy_pos : 0 < R + 1 := by positivity
  let zq (q : ℚ) : ℂ := ((q : ℝ) : ℂ) + ((R + 1 : ℝ) : ℂ) * Complex.I
  have hzq_norm : ∀ q : ℚ, R < ‖zq q‖ := fun q ↦ by
    have him : R + 1 ≤ ‖zq q‖ := by
      simpa [zq, abs_of_pos hy_pos] using Complex.abs_im_le_norm (zq q)
    linarith
  let H := lp (fun _ : ℤ ↦ ℂ) 2
  have : Nontrivial H := nontrivial_l2_int
  have hsa_erg : ∀ ω : Ω, IsSelfAdjoint (ergodicJacobi T A V hbA hbV ω) := fun ω ↦ by
    rw [ergodicJacobi_def]; exact isSelfAdjoint_jacobiOperator _ _
  let fq (q : ℚ) (ω : Ω) : ℝ :=
    ‖Ring.inverse (ergodicJacobi T A V hbA hbV ω - zq q • ContinuousLinearMap.id ℂ H)‖
  have hfq_meas : ∀ q : ℚ, Measurable (fq q) := fun q ↦
    measurable_norm_inverse_ergodicJacobi_sub T hA hV hbA hbV (hzq_norm q)
  have hfq_inv : ∀ (q : ℚ) (ω : Ω), fq q (T ω) = fq q ω := fun q ω ↦ by
    simp only [fq, ergodicJacobi_apply_map]
    have hconj : conjCLM bilateralShift (ergodicJacobi T A V hbA hbV ω) -
          zq q • ContinuousLinearMap.id ℂ H =
        conjCLM bilateralShift
          (ergodicJacobi T A V hbA hbV ω - zq q • ContinuousLinearMap.id ℂ H) := by
      ext ψ n; change (bilateralShift (ergodicJacobi T A V hbA hbV ω (bilateralShift.symm ψ))) n -
          zq q * ψ n = (bilateralShift (ergodicJacobi T A V hbA hbV ω (bilateralShift.symm ψ) -
          zq q • bilateralShift.symm ψ)) n
      rw [map_sub, map_smul, bilateralShift.apply_symm_apply]; rfl
    change ‖Ring.inverse (conjCLM bilateralShift (ergodicJacobi T A V hbA hbV ω) -
      zq q • ContinuousLinearMap.id ℂ H)‖ = _
    rw [hconj, ringInverse_conjCLM, norm_conjCLM]
  have hex_const : ∀ q : ℚ, ∃ cq : ℝ, fq q =ᵐ[μ] Function.const Ω cq := fun q ↦
    herg.ae_eq_const_of_ae_eq_comp_ae (hfq_meas q).aestronglyMeasurable
      (Filter.Eventually.of_forall (hfq_inv q))
  choose cq hcq using hex_const
  let Ωq (q : ℚ) : Set Ω := {ω : Ω | fq q ω = cq q}
  let Ω₀ : Set Ω := ⋂ q : ℚ, Ωq q
  have hΩ₀_meas : MeasurableSet Ω₀ :=
    MeasurableSet.iInter fun q ↦ (hfq_meas q) (measurableSet_singleton (cq q))
  have hΩ₀_inv : T ⁻¹' Ω₀ = Ω₀ := by ext ω; simp [Ω₀, Ωq, hfq_inv]
  have hΩ₀_prob : μ Ω₀ = 1 := (prob_compl_eq_zero_iff hΩ₀_meas).mp
    (by rw [Set.compl_iInter]; exact measure_iUnion_null fun q ↦ ae_iff.mp (hcq q))
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero (by rw [hΩ₀_prob]; exact one_ne_zero)
  let S_spec : Set ℝ := spectrum ℝ (ergodicJacobi T A V hbA hbV ω₀)
  have hS_ne : S_spec.Nonempty := spectrum_real_jacobiOperator_nonempty _ _
  have hS_comp : IsCompact S_spec := isCompact_spectrum_real_jacobiOperator _ _
  have ha_le : ‖ergodicHopping T A hbA ω₀‖ ≤ C₀ :=
    lp.norm_le_of_forall_le hC₀ fun n ↦ by simpa [Real.norm_eq_abs] using hbA _
  have hb_le : ‖ergodicPotential T V hbV ω₀‖ ≤ M₀ :=
    lp.norm_le_of_forall_le hM₀ fun n ↦ by simpa [Real.norm_eq_abs] using hbV _
  have hS_sub : S_spec ⊆ Set.Icc (-R) R :=
    (spectrum_real_jacobiOperator_subset_Icc (ergodicHopping T A hbA ω₀)
      (ergodicPotential T V hbV ω₀)).trans
      (Set.Icc_subset_Icc (by linarith) (by linarith))
  refine ⟨S_spec, Ω₀, hS_ne, hS_comp, hS_sub, hΩ₀_meas, hΩ₀_inv, hΩ₀_prob, fun ω hω ↦ ?_⟩
  have hspec_eq : spectrum ℝ (ergodicJacobi T A V hbA hbV ω) = S_spec := by
    have hdist_rat : ∀ q : ℚ, Metric.infDist (q : ℝ) (spectrum ℝ (ergodicJacobi T A V hbA hbV ω)) =
          Metric.infDist (q : ℝ) S_spec := fun q ↦ by
      have hfq_eq : fq q ω = fq q ω₀ :=
        (Set.mem_iInter.mp hω q).trans (Set.mem_iInter.mp hω₀ q).symm
      dsimp only [fq] at hfq_eq
      rw [resolvent_norm_eq_inv_sqrt_infDist (hsa_erg ω) (q : ℝ) (R + 1) hy_pos,
        resolvent_norm_eq_inv_sqrt_infDist (hsa_erg ω₀) (q : ℝ) (R + 1) hy_pos] at hfq_eq
      have hsq_eq :
          Metric.infDist (q : ℝ) (spectrum ℝ (ergodicJacobi T A V hbA hbV ω)) ^ 2 + (R + 1) ^ 2 =
            Metric.infDist (q : ℝ) S_spec ^ 2 + (R + 1) ^ 2 := by
        have hsq := congrArg (· ^ 2) (inv_inj.mp hfq_eq)
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq; exact hsq
      exact (sq_eq_sq₀ Metric.infDist_nonneg Metric.infDist_nonneg).mp (by linarith)
    have hdist_real := congrFun (Rat.denseRange_cast.equalizer
      (Metric.continuous_infDist_pt (spectrum ℝ (ergodicJacobi T A V hbA hbV ω)))
      (Metric.continuous_infDist_pt S_spec) (funext hdist_rat))
    ext x
    have hcl_ω : IsClosed (spectrum ℝ (ergodicJacobi T A V hbA hbV ω)) :=
      (isCompact_spectrum_real_jacobiOperator _ _).isClosed
    have hne_ω : (spectrum ℝ (ergodicJacobi T A V hbA hbV ω)).Nonempty :=
      spectrum_real_jacobiOperator_nonempty _ _
    rw [hcl_ω.mem_iff_infDist_zero hne_ω, hS_comp.isClosed.mem_iff_infDist_zero hS_ne,
      hdist_real x]
  have hC : spectrum ℂ (ergodicJacobi T A V hbA hbV ω) =
      ((↑) : ℝ → ℂ) '' spectrum ℝ (ergodicJacobi T A V hbA hbV ω) :=
    spectrum_complex_jacobiOperator_eq_image_real _ _
  exact ⟨hspec_eq, hC.trans (by rw [hspec_eq])⟩

end JacobiOperator

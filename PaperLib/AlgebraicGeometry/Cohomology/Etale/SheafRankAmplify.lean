/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.FrobeniusSatakeRamanujan
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveSheafTrace
public import PaperLib.AlgebraicGeometry.EtaleCohomology.EtalePoincareTrace
public import PaperLib.AlgebraicGeometry.EtaleCohomology.GysinPuritySequence

/-!
# Deligne Crude Bound, Tensor-Power Amplification, and Curve L-Series Examples

Following P. Deligne (*La conjecture de Weil. I*, *Publ. Math. IHÉS* 43 (1974), 273–307,
§2, §3 (3.2)–(3.6), and §7 (7.1)–(7.3)) and P. Deligne (*Cohomologie étale*, SGA 4½, LNM 569,
Springer, 1977), building on `CurveSheafTrace`, formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. Analytic nonvanishing via logarithmic-derivative bounds and Deligne's crude eigenvalue bound
   `‖γ‖ ≤ q^((d+1)/2)` on `H¹_c(U, F)` and its quotient `H¹(ℙ¹, j_* F)` for an infinite
   degree-stratified closed-point family `U_deg : ℕ → Finset ι_pt`.
2. Self-power tensor amplification `Y^m` (`‖γ‖^m ≤ q^((md+1)/2) ⇒ ‖γ‖ ≤ q^(d/2)`) paired with
   Poincaré duality `γ ↔ q^d γ⁻¹` yielding exact weight-`d` Weil purity `‖γ‖ = q^(d/2)`.
3. Concrete realizations (`ℙ¹ \ {0, ∞}` with `N_m = q^m - 1`, `L(U, ℚ_ℓ, t) = (1 - t)/(1 - qt)`,
   a non-degenerate infinite-Euler-product dyadic witness with `recipCharpoly F1c ≠ 1`, and `Y^{2k}`
   at `q = 5`) and drop-one sharpness results.
-/

public section
noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

open CategoryTheory Polynomial TensorProduct
open _root_.AlgebraicGeometry.EtaleCohomology
open scoped BigOperators TensorProduct

private lemma reverse_X_sub_C {L : Type*} [Field L] (α : L) :
    Polynomial.reverse (X - C α) = 1 - C α * X := by
  rw [sub_eq_add_neg, ← C_neg, Polynomial.reverse_add_C, Polynomial.natDegree_X, pow_one,
    ← one_mul (X : L[X]), Polynomial.reverse_mul_X, ← C_1, Polynomial.reverse_C, C_neg, C_1]; ring

private lemma surjective_baseChange {K H₁ H₂ : Type*} [Field K] [AddCommGroup H₁] [Module K H₁]
    [AddCommGroup H₂] [Module K H₂] [Algebra K ℂ] {π : H₁ →ₗ[K] H₂}
    (hπ : Function.Surjective π) : Function.Surjective (π.baseChange ℂ) := fun y ↦ by
  induction y using TensorProduct.inductionOn with
  | tmul c w => obtain ⟨v, rfl⟩ := hπ w; exact ⟨c ⊗ₜ[K] v, rfl⟩
  | add x y hx hy => obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ a b⟩

private lemma hasEigenvalue_of_surjective {K H₁ H₂ : Type*} [Field K]
    [AddCommGroup H₁] [Module K H₁] [FiniteDimensional K H₁]
    [AddCommGroup H₂] [Module K H₂] [FiniteDimensional K H₂]
    (π : H₁ →ₗ[K] H₂) (hπ : Function.Surjective π)
    {F₁ : H₁ →ₗ[K] H₁} {F₂ : H₂ →ₗ[K] H₂} (hinter : π.comp F₁ = F₂.comp π)
    (γ : K) (hγ : Module.End.HasEigenvalue F₂ γ) : Module.End.HasEigenvalue F₁ γ := by
  let kerπ := LinearMap.ker π
  have hstab : ∀ z ∈ kerπ, F₁ z ∈ kerπ := fun z hz ↦ by
    rw [LinearMap.mem_ker] at hz ⊢
    simpa only [LinearMap.comp_apply, hz, map_zero] using LinearMap.congr_fun hinter z
  exact (Module.End.hasEigenvalue_shortExact_iff kerπ.injective_subtype hπ
    (Submodule.range_subtype kerπ) (rfl : kerπ.subtype.comp (F₁.restrict hstab) = _)
    hinter γ).mpr (Or.inr hγ)

/-! ### Section 3: Deligne Crude Bound (`Weil I` Thm. 6.2) and `Y^m` Purity Amplification (§7.2) -/

section DelignePurityAmplification

open scoped Topology

private lemma monic_reverse_eq_prod_roots {L : Type*} [Field L] [IsAlgClosed L]
    {Q : L[X]} (hQ : Q.Monic) : Q.reverse = (Q.roots.map fun α ↦ 1 - C α * X).prod := by
  have h : ∀ s : Multiset L,
      ((s.map fun α ↦ X - C α).prod).reverse = (s.map fun α ↦ 1 - C α * X).prod := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, ← C_1, reverse_C, C_1, Multiset.map_zero,
        Multiset.prod_zero]
    | cons α t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, reverse_X_sub_C, ih,
        Multiset.map_cons, Multiset.prod_cons]
  rw [← h Q.roots, ← (IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ]


private lemma expTraceCoeff_congr {K : Type*} [Field K] {S₁ S₂ : ℕ → K} {N : ℕ}
    (hS : ∀ m, 1 ≤ m → m ≤ N → S₁ m = S₂ m) :
    ∀ k ≤ N, expTraceCoeff K S₁ k = expTraceCoeff K S₂ k := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkN
    cases k with
    | zero => simp
    | succ r =>
      rw [expTraceCoeff_succ, expTraceCoeff_succ]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hS (j.1 + 1) (Nat.succ_pos _) (by omega), ih (r - j.1) (by omega) (by omega)]


/-- Poincaré duality pairing yields complementary dual equivalences, bijective left transpose,
and matching finite cardinalities `|H^i_c| = |H^{2d - i}|`. -/
theorem poincareTracePairing_complementary_dual {ℓ n d : ℕ}
    {H : ℕ → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module (ZMod (ℓ ^ n)) (H i)]
    {Hc : ℕ → Type*} [∀ i, AddCommGroup (Hc i)] [∀ i, Module (ZMod (ℓ ^ n)) (Hc i)]
    (P : PoincareTracePairing ℓ n d H Hc) {i : ℕ} (hi : i ≤ 2 * d) :
    Nonempty (Hc i ≃ₗ[ZMod (ℓ ^ n)] Module.Dual (ZMod (ℓ ^ n)) (H (2 * d - i))) ∧
      Nat.card (Hc i) = Nat.card (H (2 * d - i)) ∧
      Function.Bijective (P.leftTranspose (Nat.add_sub_of_le hi)) :=
  ⟨⟨P.complementaryDualityEquiv hi⟩, P.card_eq_sub_two_mul_dim hi,
    P.bijective_leftTranspose (Nat.add_sub_of_le hi)⟩


end DelignePurityAmplification

/-! ### Section 4: Concrete Realizations and Drop-One Sharpness -/

section ConcreteRealizationsAndSharpness

open scoped FiniteEtaleCohomMod CurveCohomMod PureDegreeStalk DivisorLocalMod
  PuncturedCurveCohomMod

private lemma charpoly_smul_id_finrank_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hdim : Module.finrank K V = 1) (c : K) :
    (c • (LinearMap.id : V →ₗ[K] V)).charpoly = X - C c := by
  let b := Module.finBasisOfFinrankEq K V hdim; rw [← LinearMap.charpoly_toMatrix _ b]
  have hm : LinearMap.toMatrix b b (c • (LinearMap.id : V →ₗ[K] V)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ c) := by
    ext i j; fin_cases i; fin_cases j; simp [LinearMap.toMatrix_apply]
  rw [hm, Matrix.charpoly_diagonal, Fin.prod_univ_one]

/-- **Concrete `𝔾_m = ℙ¹ \ {0, ∞}` Trace Formula, Rational `L`-Function, and Gysin Witness**:
For `U = ℙ¹ \ {0, ∞}`, `N_m = q^m - 1`, `L(U, ℚ_ℓ, t) = (1 - t)/(1 - q t)`, paired with
`GysinPuritySequence` (`H²_c = 0`, `|H¹_c| = ℓ^n`, residue sum `= 0`). -/
theorem gmCurve_cohom_trace_and_lSeries (K : Type*) [Field K] [CharZero K] (q ℓ n : ℕ) [NeZero ℓ] :
    (∀ m : ℕ, ((q : K) ^ m - 1 : K) =
      -LinearMap.trace K K ((LinearMap.id : K →ₗ[K] K) ^ m) +
        LinearMap.trace K K (((q : K) • (LinearMap.id : K →ₗ[K] K)) ^ m)) ∧
    expTracePowerSeries K (fun m ↦ ((q : K) ^ m - 1 : K)) *
        (1 - PowerSeries.C (q : K) * PowerSeries.X) =
      1 - PowerSeries.X ∧
    Subsingleton (PuncturedCurveCohomMod (ZMod (ℓ ^ n)) 0 2 2) ∧
    Nat.card (PuncturedCurveCohomMod (ZMod (ℓ ^ n)) 0 2 1) = ℓ ^ n ∧
    ∀ ω : PuncturedCurveCohomMod (ZMod (ℓ ^ n)) 0 2 1,
      ∑ r : Fin 2, ((smoothCurvePuncturedDivisorGysin ℓ n 0 2 (by omega)).gysinResidue
        (by omega : 0 + 2 * 1 = 1 + 1) ω).vec r = 0 := by
  let ι₀ : K →ₗ[K] (Fin 2 → K) :=
    { toFun := fun c _ ↦ c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let δ : (Fin 2 → K) →ₗ[K] K :=
    { toFun := fun f ↦ f 1 - f 0
      map_add' := fun f g ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c f ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have htr : ∀ m : ℕ, ((q : K) ^ m - 1 : K) =
      -LinearMap.trace K K ((LinearMap.id : K →ₗ[K] K) ^ m) +
        LinearMap.trace K K (((q : K) • (LinearMap.id : K →ₗ[K] K)) ^ m) := fun m ↦ by
    have hf := puncturedProjLine_constant_traceFormula (K := K) (S := Fin 2) q (Equiv.refl _)
      ι₀ δ (fun _ _ h ↦ by simpa [ι₀] using congrFun h 0)
      (fun y ↦ ⟨fun i ↦ if i = 0 then 0 else y, by simp [δ]⟩) (by
        ext f; constructor
        · rintro ⟨c, rfl⟩; change c - c = 0; ring
        · intro h; change f 1 - f 0 = 0 at h
          exact ⟨f 0, funext fun i ↦ by fin_cases i <;> [rfl; exact (sub_eq_zero.mp h).symm]⟩)
      (LinearEquiv.refl K K) (LinearEquiv.refl K K) LinearMap.id
      ((q : K) • LinearMap.id) rfl (by ext; simp [δ, LinearMap.funLeft]) rfl m
    simpa [show ((q : K) ^ m + 1 - 2 : K) = (q : K) ^ m - 1 by ring] using hf
  have hL : expTracePowerSeries K (fun m ↦ ((q : K) ^ m - 1 : K)) *
      (1 - PowerSeries.C (q : K) * PowerSeries.X) = 1 - PowerSeries.X := by
    have hrat := (curveLSeries_eulerApprox_and_rational (K := K) (H1c := K) (H2c := K)
      (∅ : Finset (Fin 0)) (fun i ↦ i.elim0) (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (fun _ ↦ K) (fun _ ↦ (0 : K →ₗ[K] K)) 0).2
      LinearMap.id ((q : K) • LinearMap.id) (fun m ↦ ((q : K) ^ m - 1 : K)) fun m _ ↦ htr m
    have h1 : recipCharpoly (LinearMap.id : K →ₗ[K] K) = 1 - X := by
      change (LinearMap.charpoly (LinearMap.id : K →ₗ[K] K)).reverse = 1 - X
      rw [← one_smul K (LinearMap.id : K →ₗ[K] K),
        charpoly_smul_id_finrank_one (Module.finrank_self K) 1, reverse_X_sub_C, C_1, one_mul]
    have h2 : recipCharpoly ((q : K) • (LinearMap.id : K →ₗ[K] K)) = 1 - C (q : K) * X := by
      change (LinearMap.charpoly ((q : K) • (LinearMap.id : K →ₗ[K] K))).reverse = 1 - C (q : K) * X
      rw [charpoly_smul_id_finrank_one (Module.finrank_self K) (q : K), reverse_X_sub_C]
    rw [h1, h2] at hrat
    simpa only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X] using hrat
  exact ⟨htr, hL, curve_punctured_H2_subsingleton ℓ n 0 (m := 2) (by omega),
    by simpa using curve_punctured_H1_card ℓ n 0 (m := 2) (by omega),
    fun ω ↦ curve_sum_of_residues_eq_zero (ℓ := ℓ) (n := n) (g := 0) (m := 2) (by omega) ω⟩


/-- **Sharpness (a) — Dropping `Y^{2k}` Amplification**: `F = 2 • id` satisfies the `m = 1`
crude bound `‖γ‖ ≤ 2^((1+1)/2) = 2` yet fails exact weight-`1` purity `‖γ‖ = √2`. -/
theorem sharpness_drop_power_amplification :
    (∀ γ : ℂ, Module.End.HasEigenvalue ((2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) γ →
      ‖γ‖ ≤ (2 : ℝ) ^ (((1 : ℝ) + 1) / 2)) ∧
      ¬Module.End.IsIotaPunctuallyPure (RingHom.id ℂ) 2 1 1
        ((2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) := by
  have heig : Module.End.HasEigenvalue ((2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) 2 := by
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    exact ⟨1, Module.End.mem_eigenspace_iff.mpr (by simp), one_ne_zero⟩
  refine ⟨fun γ hγ ↦ ?_, fun hpure ↦ ?_⟩
  · rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hγ
    obtain ⟨v, hv_eig, hv_ne⟩ := hγ
    have hv := Module.End.mem_eigenspace_iff.mp hv_eig
    have h2 : γ = 2 := mul_right_cancel₀ hv_ne (by simpa [smul_eq_mul, mul_comm] using hv.symm)
    subst h2; norm_num
  · have hnorm := hpure 2 heig; norm_num at hnorm
    have hlt : (2 : ℝ) ^ ((1 : ℝ) / 2) < 2 ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    rw [Real.rpow_one, ← hnorm] at hlt; linarith

/-- **Sharpness (b) — Dropping `(E_red)_G = 0`**: for `U = ℙ¹ \ {0, ∞}` (`2 ≤ q`),
`L(U, ℚ_ℓ, t) = (1 - t)/(1 - q t)` has a simple pole at `t = q⁻¹` and is not a polynomial. -/
theorem sharpness_drop_trivialCoinvariants_pole {q : ℕ} (hq : 2 ≤ q) :
    let L := expTracePowerSeries ℂ (fun m ↦ (q : ℂ) ^ m - 1)
    L * (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) = 1 - PowerSeries.X ∧
      ¬∃ P : ℂ[X], (P : PowerSeries ℂ) = L := by
  intro L
  refine ⟨(gmCurve_cohom_trace_and_lSeries ℂ q 2 1).2.1, fun ⟨P, hP⟩ ↦ ?_⟩
  have hpoly : ((P * (1 - C (q : ℂ) * X) : ℂ[X]) : PowerSeries ℂ) =
      ((1 - X : ℂ[X]) : PowerSeries ℂ) := by
    simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C,
      Polynomial.coe_X] using hP ▸ (gmCurve_cohom_trace_and_lSeries ℂ q 2 1).2.1
  have hpeq : P * (1 - C (q : ℂ) * X) = 1 - X := by
    ext n; simpa only [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff n) hpoly
  have heval := congrArg (Polynomial.eval (q : ℂ)⁻¹) hpeq
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (q : ℂ) ≠ 1 := by exact_mod_cast (by omega : q ≠ 1)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, mul_inv_cancel₀ hq0, sub_self, mul_zero] at heval
  exact hq1 (inv_eq_one.mp (sub_eq_zero.mp heval.symm).symm)

end ConcreteRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale

end

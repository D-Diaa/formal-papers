module

public import PaperLib.RingTheory.NovikovModule.Perturbation.StepFiltration

/-!
# Two-Sided Neumann Invertibility and Geometric Series on Novikov Modules

On a completed Novikov module $\widehat{M}_R(F)$ (`TauCeti.NovikovModule R F`), any endomorphism
$T \in \mathrm{End}_R(\widehat{M}_R(F))$ with strictly negative potential shift $-\eta < 0$
(`HasPotentialShift T (-η)` or `IsStrictlyContracting T`) is topologically nilpotent: its powers
$T^k(a)$ drop into $U_{D - k\eta}(F)$ and tend to $0$ in the potential-cutoff topology. Because
the potential-cutoff topology is complete and nonarchimedean, the alternating geometric series
$\sum_{k=0}^\infty (-T)^k(a)$ converges unconditionally for every $a \in \widehat{M}_R(F)$ and
provides a two-sided inverse to $1 + T$ in $\mathrm{End}_R(\widehat{M}_R(F))$.

This module establishes two-sided Neumann invertibility of $1 + T$ and $1 - T$, pointwise `HasSum`
and `tsum` formulas for `Ring.inverse (1 + T)`, quantitative truncation error bounds in
$U_{D - n\eta}(F)$, shift-$0$ kernel representability and topological homeomorphism structure
(`oneAddLinearEquiv`, `oneAddContinuousLinearEquiv`), and preservation of
$\mathrm{Nov}(R, H, N)$-scalar linearity on torsor Novikov modules (`oneAddNovikovLinearEquiv`).

## Main declarations

- `TauCeti.NovikovModule.pow_mem_potentialFiltration_of_hasPotentialShift`,
  `TauCeti.NovikovModule.neg_pow_mem_potentialFiltration_of_hasPotentialShift`,
  `TauCeti.NovikovModule.tendsto_neg_pow_apply_zero`,
  `TauCeti.NovikovModule.tendsto_pow_apply_zero`,
  `TauCeti.NovikovModule.summable_neg_pow_apply`: filtration drop, convergence to $0$, and
  summability of iterated negative-shift endomorphisms.
- `TauCeti.NovikovModule.isUnit_one_add_of_hasPotentialShift_neg`,
  `TauCeti.NovikovModule.IsStrictlyContracting.isUnit_one_add`,
  `TauCeti.NovikovModule.IsStrictlyContracting.isUnit_one_sub`,
  `TauCeti.NovikovModule.ringInverse_one_add_apply_eq_tsum`,
  `TauCeti.NovikovModule.hasSum_ringInverse_one_add_apply`,
  `TauCeti.NovikovModule.ringInverse_one_add_apply_sub_sum_mem`,
  `TauCeti.NovikovModule.hasPotentialShift_ringInverse_one_add`,
  `TauCeti.NovikovModule.IsStrictlyContracting.hasPotentialShift_ringInverse_one_add`,
  `TauCeti.NovikovModule.exists_kernelMap_ringInverse_one_add`,
  `TauCeti.NovikovModule.oneAddLinearEquiv`,
  `TauCeti.NovikovModule.oneAddContinuousLinearEquiv`: two-sided Neumann invertibility of $1 + T$
  in $\mathrm{End}_R(\widehat{M}_R(F))$, potential-shift-$0$ homeomorphism structure, convergent
  geometric series $\sum_{k=0}^\infty (-T)^k(a)$, and partial-sum error bounds in
  $U_{D - n\eta}(F)$.
- `TauCeti.NovikovModule.ringInverse_one_add_smul_of_hasPotentialShift`,
  `TauCeti.NovikovModule.IsStrictlyContracting.ringInverse_one_add_smul`,
  `TauCeti.NovikovModule.oneAddNovikovLinearEquiv`: preservation of $\mathrm{Nov}(R, H, N)$-scalar
  linearity by $(1 + T)^{-1}$ on torsor Novikov modules.
-/

@[expose] public section

open Filter Topology

namespace TauCeti

namespace NovikovModule

/-! ### 1. Two-sided Neumann invertibility and geometric series -/

section NeumannSeries

variable {R S : Type*} [Ring R] {F : S → ℝ}

private lemma one_add_sum_neg_pow_apply (T : Module.End R (NovikovModule R F))
    (n : ℕ) (a : NovikovModule R F) :
    (1 + T) (∑ k ∈ Finset.range n, ((-T) ^ k) a) = a - ((-T) ^ n) a := by
  have h1 : (1 : Module.End R (NovikovModule R F)) - -T = 1 + T := sub_neg_eq_add 1 T
  have hg := LinearMap.congr_fun (mul_neg_geom_sum (-T) n) a
  rw [h1, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.sum_apply] at hg
  exact hg

private lemma sum_neg_pow_one_add_apply (T : Module.End R (NovikovModule R F))
    (n : ℕ) (a : NovikovModule R F) :
    ∑ k ∈ Finset.range n, ((-T) ^ k) ((1 + T) a) = a - ((-T) ^ n) a := by
  have h1 : (1 : Module.End R (NovikovModule R F)) - -T = 1 + T := sub_neg_eq_add 1 T
  have hg := LinearMap.congr_fun (geom_sum_mul_neg (-T) n) a
  rw [h1, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.sum_apply] at hg
  exact hg

/-- If `T : Module.End R (NovikovModule R F)` has potential shift at most `-η`, then for every
`k : ℕ` and `a ∈ potentialFiltration R F D`, `(T ^ k) a ∈ potentialFiltration R F (D - k * η)`. -/
theorem pow_mem_potentialFiltration_of_hasPotentialShift
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hT : HasPotentialShift T (-η))
    {D : ℝ} {a : NovikovModule R F} (ha : a ∈ potentialFiltration R F D) (k : ℕ) :
    (T ^ k) a ∈ potentialFiltration R F (D - k * η) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine monotone_potentialFiltration ?_ (hT _ _ ih)
    push_cast
    linarith

/-- If `T` has potential shift at most `-η`, then `((-T) ^ k) a ∈ potentialFiltration R F
(D - k * η)` for every `a ∈ potentialFiltration R F D` and `k : ℕ`. -/
theorem neg_pow_mem_potentialFiltration_of_hasPotentialShift
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hT : HasPotentialShift T (-η))
    {D : ℝ} {a : NovikovModule R F} (ha : a ∈ potentialFiltration R F D) (k : ℕ) :
    ((-T) ^ k) a ∈ potentialFiltration R F (D - k * η) :=
  pow_mem_potentialFiltration_of_hasPotentialShift hT.neg ha k

/-- If `T` has potential shift at most `-η` with `η > 0`, then for every `a : NovikovModule R F`
the alternating power sequence `k ↦ ((-T) ^ k) a` converges to `0` in the potential-cutoff
topology as `k → ∞`. -/
theorem tendsto_neg_pow_apply_zero
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    (a : NovikovModule R F) :
    Tendsto (fun k : ℕ ↦ ((-T) ^ k) a) atTop (𝓝 0) := by
  obtain ⟨D, ha⟩ := exists_mem_potentialFiltration a
  refine hasBasis_nhds_zero.tendsto_right_iff.2 fun C _ ↦ ?_
  obtain ⟨N₀, hN₀⟩ := Archimedean.arch (D - C) hη
  filter_upwards [eventually_ge_atTop N₀] with k hk
  refine monotone_potentialFiltration ?_
    (neg_pow_mem_potentialFiltration_of_hasPotentialShift hT ha k)
  have hmul : (N₀ : ℝ) * η ≤ (k : ℝ) * η :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hη.le
  rw [nsmul_eq_mul] at hN₀
  linarith

/-- If `T` has potential shift at most `-η` with `η > 0`, then `k ↦ (T ^ k) a` converges to `0` as
`k → ∞` for every `a : NovikovModule R F`. -/
theorem tendsto_pow_apply_zero
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    (a : NovikovModule R F) :
    Tendsto (fun k : ℕ ↦ (T ^ k) a) atTop (𝓝 0) := by
  have ht := tendsto_neg_pow_apply_zero hη hT.neg a
  rwa [neg_neg T] at ht

/-- If `T` has potential shift at most `-η` with `η > 0`, then the Neumann geometric series
`∑ k : ℕ, ((-T) ^ k) a` is summable in the potential-cutoff topology for every
`a : NovikovModule R F`. -/
theorem summable_neg_pow_apply
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    (a : NovikovModule R F) :
    Summable (fun k : ℕ ↦ ((-T) ^ k) a) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  exact tendsto_neg_pow_apply_zero hη hT a

private theorem one_add_tsum_neg_pow_apply
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    (a : NovikovModule R F) :
    (1 + T) (∑' k : ℕ, ((-T) ^ k) a) = a := by
  have hcont1 : Continuous ((1 : Module.End R (NovikovModule R F)) + T) :=
    (continuous_id.add hT.continuous).congr fun x ↦ by simp
  have hmap : Tendsto (fun n : ℕ ↦ (1 + T) (∑ k ∈ Finset.range n, ((-T) ^ k) a))
      atTop (𝓝 ((1 + T) (∑' k : ℕ, ((-T) ^ k) a))) :=
    (hcont1.tendsto _).comp (summable_neg_pow_apply hη hT a).hasSum.tendsto_sum_nat
  have hlim2 : Tendsto (fun n : ℕ ↦ a - ((-T) ^ n) a) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub (tendsto_neg_pow_apply_zero hη hT a)
  exact tendsto_nhds_unique hmap (hlim2.congr fun n ↦ (one_add_sum_neg_pow_apply T n a).symm)

/-- **Two-sided Neumann invertibility of `1 + T`.** If `T : Module.End R (NovikovModule R F)` has
potential shift at most `-η` for some `η > 0`, then `1 + T` is a two-sided unit in
`Module.End R (NovikovModule R F)`. -/
theorem isUnit_one_add_of_hasPotentialShift_neg
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η)) :
    IsUnit (1 + T) := by
  let g : NovikovModule R F → NovikovModule R F := fun a ↦ ∑' k : ℕ, ((-T) ^ k) a
  have hright : ∀ a, g ((1 + T) a) = a := fun a ↦ by
    have hsum := (summable_neg_pow_apply hη hT ((1 + T) a)).hasSum.tendsto_sum_nat
    have hlim : Tendsto (fun n : ℕ ↦ a - ((-T) ^ n) a) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.sub (tendsto_neg_pow_apply_zero hη hT a)
    exact tendsto_nhds_unique hsum (hlim.congr fun n ↦ (sum_neg_pow_one_add_apply T n a).symm)
  rw [Module.End.isUnit_iff]
  exact Function.bijective_iff_has_inverse.mpr ⟨g, hright, one_add_tsum_neg_pow_apply hη hT⟩

/-- For every strictly potential-contracting endomorphism `T`, `1 + T` is a two-sided unit in
`Module.End R (NovikovModule R F)`. -/
theorem IsStrictlyContracting.isUnit_one_add
    {T : Module.End R (NovikovModule R F)} (hT : IsStrictlyContracting T) :
    IsUnit (1 + T) := by
  obtain ⟨η, hη, h⟩ := hT
  exact isUnit_one_add_of_hasPotentialShift_neg hη h

/-- For every strictly potential-contracting endomorphism `T`, `1 - T` is a two-sided unit in
`Module.End R (NovikovModule R F)`. -/
theorem IsStrictlyContracting.isUnit_one_sub
    {T : Module.End R (NovikovModule R F)} (hT : IsStrictlyContracting T) :
    IsUnit (1 - T) := by
  have heq : (1 : Module.End R (NovikovModule R F)) - T = 1 + -T := sub_eq_add_neg 1 T
  rw [heq]
  exact hT.neg.isUnit_one_add

/-- **Neumann geometric series formula for `(1 + T)⁻¹`.** When `T` has potential shift at most
`-η` (`η > 0`), `Ring.inverse (1 + T)` evaluates pointwise to the convergent geometric series
`∑' k : ℕ, ((-T) ^ k) a`. -/
theorem ringInverse_one_add_apply_eq_tsum
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    (a : NovikovModule R F) :
    Ring.inverse (1 + T) a = ∑' k : ℕ, ((-T) ^ k) a := by
  have hu := isUnit_one_add_of_hasPotentialShift_neg hη hT
  calc Ring.inverse (1 + T) a
      = Ring.inverse (1 + T) ((1 + T) (∑' k : ℕ, ((-T) ^ k) a)) := by
        rw [one_add_tsum_neg_pow_apply hη hT a]
    _ = ∑' k : ℕ, ((-T) ^ k) a := by
      rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu, one_apply_eq_self]

/-- `HasSum` form of the Neumann geometric series for `Ring.inverse (1 + T) a`. -/
theorem hasSum_ringInverse_one_add_apply
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    (a : NovikovModule R F) :
    HasSum (fun k : ℕ ↦ ((-T) ^ k) a) (Ring.inverse (1 + T) a) := by
  rw [ringInverse_one_add_apply_eq_tsum hη hT a]
  exact (summable_neg_pow_apply hη hT a).hasSum

/-- **Quantitative truncation bound for the Neumann series.** If `T` has potential shift at most
`-η` (`η > 0`) and `a ∈ potentialFiltration R F D`, then for every `n : ℕ`, the remainder after `n`
terms satisfies
`Ring.inverse (1 + T) a - ∑ k ∈ Finset.range n, ((-T) ^ k) a ∈ potentialFiltration R F (D - n * η)`.
-/
theorem ringInverse_one_add_apply_sub_sum_mem
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    {D : ℝ} {a : NovikovModule R F} (ha : a ∈ potentialFiltration R F D) (n : ℕ) :
    Ring.inverse (1 + T) a - ∑ k ∈ Finset.range n, ((-T) ^ k) a ∈
      potentialFiltration R F (D - n * η) := by
  have hlim : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, ((-T) ^ k) a) -
      ∑ k ∈ Finset.range n, ((-T) ^ k) a)
      atTop (𝓝 (Ring.inverse (1 + T) a - ∑ k ∈ Finset.range n, ((-T) ^ k) a)) :=
    (hasSum_ringInverse_one_add_apply hη hT a).tendsto_sum_nat.sub tendsto_const_nhds
  refine (isClosed_potentialFiltration (D - n * η)).mem_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← Finset.sum_Ico_eq_sub _ hm]
  refine sum_mem fun k hk ↦ ?_
  have hnk : n ≤ k := (Finset.mem_Ico.mp hk).1
  refine monotone_potentialFiltration ?_
    (neg_pow_mem_potentialFiltration_of_hasPotentialShift hT ha k)
  have hmul : (n : ℝ) * η ≤ (k : ℝ) * η :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnk) hη.le
  linarith

/-- If `T` has potential shift at most `-η` (`η > 0`), then `Ring.inverse (1 + T)` preserves every
`potentialFiltration R F D`, i.e., has potential shift at most `0`. -/
theorem hasPotentialShift_ringInverse_one_add
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η)) :
    HasPotentialShift (Ring.inverse (1 + T)) 0 := by
  intro D a ha
  simpa using ringInverse_one_add_apply_sub_sum_mem hη hT ha 0

/-- When `T` is strictly potential-contracting, `Ring.inverse (1 + T)` has potential shift at most
`0`. -/
theorem IsStrictlyContracting.hasPotentialShift_ringInverse_one_add
    {T : Module.End R (NovikovModule R F)} (hT : IsStrictlyContracting T) :
    HasPotentialShift (Ring.inverse (1 + T)) 0 := by
  obtain ⟨η, hη, h⟩ := hT
  exact NovikovModule.hasPotentialShift_ringInverse_one_add hη h

/-- When `T` has potential shift at most `-η` (`η > 0`), `Ring.inverse (1 + T)` is represented by a
supported kernel of shift `0` (`toKernel (Ring.inverse (1 + T))`). -/
theorem exists_kernelMap_ringInverse_one_add
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η)) :
    ∃ (m : S → S → R) (hm : ∀ p q, m p q ≠ 0 → F q ≤ F p + 0)
      (hmfin : ∀ p, m p ∈ NovikovModule R F),
      kernelMap hm hmfin = Ring.inverse (1 + T) :=
  hasPotentialShift_iff_exists_kernelMap.mp (hasPotentialShift_ringInverse_one_add hη hT)

/-- The `R`-linear equivalence `NovikovModule R F ≃ₗ[R] NovikovModule R F` given by `1 + T` with
inverse `Ring.inverse (1 + T)` when `T` has potential shift at most `-η` (`η > 0`). -/
noncomputable def oneAddLinearEquiv
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η)) :
    NovikovModule R F ≃ₗ[R] NovikovModule R F :=
  LinearEquiv.ofLinearMap (1 + T) (Ring.inverse (1 + T))
    (by
      rw [← Module.End.mul_eq_comp, Ring.mul_inverse_cancel _
        (isUnit_one_add_of_hasPotentialShift_neg hη hT), Module.End.one_eq_id])
    (by
      rw [← Module.End.mul_eq_comp, Ring.inverse_mul_cancel _
        (isUnit_one_add_of_hasPotentialShift_neg hη hT), Module.End.one_eq_id])

/-- `oneAddLinearEquiv hη hT` evaluates to `(1 + T) a`. -/
@[simp, grind =]
theorem oneAddLinearEquiv_apply
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    (a : NovikovModule R F) :
    oneAddLinearEquiv hη hT a = (1 + T) a :=
  rfl

/-- The inverse of `oneAddLinearEquiv hη hT` evaluates to `Ring.inverse (1 + T) a`. -/
@[simp, grind =]
theorem oneAddLinearEquiv_symm_apply
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    (a : NovikovModule R F) :
    (oneAddLinearEquiv hη hT).symm a = Ring.inverse (1 + T) a :=
  rfl

/-- The topological `R`-linear homeomorphism `NovikovModule R F ≃L[R] NovikovModule R F` induced by
`1 + T` when `T` has potential shift at most `-η` (`η > 0`). -/
noncomputable def oneAddContinuousLinearEquiv
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η)) :
    NovikovModule R F ≃L[R] NovikovModule R F where
  toLinearEquiv := oneAddLinearEquiv hη hT
  continuous_toFun := by
    rw [LinearEquiv.toFun_eq_coe]
    exact (continuous_id.add hT.continuous).congr fun x ↦ by simp [oneAddLinearEquiv]
  continuous_invFun := by
    rw [LinearEquiv.invFun_eq_symm]
    exact (hasPotentialShift_ringInverse_one_add hη hT).continuous.congr fun x ↦ by
      simp [oneAddLinearEquiv]

/-- `oneAddContinuousLinearEquiv hη hT` evaluates to `(1 + T) a`. -/
@[simp, grind =]
theorem oneAddContinuousLinearEquiv_apply
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    (a : NovikovModule R F) :
    oneAddContinuousLinearEquiv hη hT a = (1 + T) a :=
  rfl

/-- The inverse of `oneAddContinuousLinearEquiv hη hT` evaluates to `Ring.inverse (1 + T) a`. -/
@[simp, grind =]
theorem oneAddContinuousLinearEquiv_symm_apply
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    (a : NovikovModule R F) :
    (oneAddContinuousLinearEquiv hη hT).symm a = Ring.inverse (1 + T) a :=
  rfl

end NeumannSeries

/-! ### 2. Torsor `NovikovSeries`-linearity of Neumann inverses -/

section TorsorNeumann

variable {R H ι : Type*} [CommRing R] [AddCommGroup H] [Finite ι]
  {P : ι → Type*} [∀ i, AddTorsor H (P i)] {N : H →+ ℝ} {F : (Σ i, P i) → ℝ}
  (hF : ∀ i h (p : P i), F ⟨i, h +ᵥ p⟩ = F ⟨i, p⟩ - N h)

/-- In the torsor setting over commutative `R` and `H`, if `T : Module.End R (NovikovModule R F)`
has potential shift at most `-η` (`η > 0`) and commutes with the canonical lift-independent
`NovikovSeries R H N`-scalar action (`NovikovModule.module hF`), then `Ring.inverse (1 + T)` is also
`NovikovSeries R H N`-linear. -/
theorem ringInverse_one_add_smul_of_hasPotentialShift
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    (hTlin : let _ := module (R := R) hF
      ∀ (β : NovikovSeries R H N) (a : NovikovModule R F), T (β • a) = β • T a) :
    let _ := module (R := R) hF
    ∀ (β : NovikovSeries R H N) (a : NovikovModule R F),
      Ring.inverse (1 + T) (β • a) = β • Ring.inverse (1 + T) a := by
  let _ := module (R := R) hF
  change ∀ (β : NovikovSeries R H N) (a : NovikovModule R F),
    Ring.inverse (1 + T) (β • a) = β • Ring.inverse (1 + T) a
  intro β a
  have hu := isUnit_one_add_of_hasPotentialShift_neg hη hT
  have hinj : Function.Injective ⇑(1 + T) := ((Module.End.isUnit_iff (1 + T)).mp hu).1
  apply hinj
  have h1 : (1 + T) (Ring.inverse (1 + T) (β • a)) = β • a := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  have h2 : (1 + T) (Ring.inverse (1 + T) a) = a := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  calc (1 + T) (Ring.inverse (1 + T) (β • a))
      = β • a := h1
    _ = β • (1 + T) (Ring.inverse (1 + T) a) := by rw [h2]
    _ = β • Ring.inverse (1 + T) a + β • T (Ring.inverse (1 + T) a) := by
      rw [LinearMap.add_apply, one_apply_eq_self, smul_add]
    _ = (1 + T) (β • Ring.inverse (1 + T) a) := by
      rw [LinearMap.add_apply, one_apply_eq_self, hTlin]

/-- `IsStrictlyContracting` version of `ringInverse_one_add_smul_of_hasPotentialShift`. -/
theorem IsStrictlyContracting.ringInverse_one_add_smul
    {T : Module.End R (NovikovModule R F)} (hT : IsStrictlyContracting T)
    (hTlin : let _ := module (R := R) hF
      ∀ (β : NovikovSeries R H N) (a : NovikovModule R F), T (β • a) = β • T a) :
    let _ := module (R := R) hF
    ∀ (β : NovikovSeries R H N) (a : NovikovModule R F),
      Ring.inverse (1 + T) (β • a) = β • Ring.inverse (1 + T) a := by
  obtain ⟨η, hη, h⟩ := hT
  exact ringInverse_one_add_smul_of_hasPotentialShift hF hη h hTlin

/-- Bundled `NovikovSeries R H N`-linear equivalence `NovikovModule R F ≃ₗ[NovikovSeries R H N]
NovikovModule R F` induced by `1 + T` when `T` has potential shift at most `-η` (`η > 0`) and is
`NovikovSeries R H N`-linear. -/
noncomputable def oneAddNovikovLinearEquiv
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    (hTlin : let _ := module (R := R) hF
      ∀ (β : NovikovSeries R H N) (a : NovikovModule R F), T (β • a) = β • T a) :
    let _ := module (R := R) hF
    NovikovModule R F ≃ₗ[NovikovSeries R H N] NovikovModule R F := by
  let _ := module (R := R) hF
  exact
    { (oneAddLinearEquiv hη hT).toAddEquiv with
      map_smul' := fun β a ↦ by
        change (1 + T) (β • a) = β • (1 + T) a
        rw [LinearMap.add_apply, LinearMap.add_apply, one_apply_eq_self, one_apply_eq_self,
          hTlin, smul_add] }

/-- `oneAddNovikovLinearEquiv` evaluates to `(1 + T) a`. -/
@[simp]
theorem oneAddNovikovLinearEquiv_apply
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    (hTlin : let _ := module (R := R) hF
      ∀ (β : NovikovSeries R H N) (a : NovikovModule R F), T (β • a) = β • T a)
    (a : NovikovModule R F) :
    oneAddNovikovLinearEquiv hF hη hT hTlin a = (1 + T) a :=
  rfl

/-- The inverse of `oneAddNovikovLinearEquiv` evaluates to `Ring.inverse (1 + T) a`. -/
theorem oneAddNovikovLinearEquiv_symm_apply
    {T : Module.End R (NovikovModule R F)} {η : ℝ} (hη : 0 < η) (hT : HasPotentialShift T (-η))
    (hTlin : let _ := module (R := R) hF
      ∀ (β : NovikovSeries R H N) (a : NovikovModule R F), T (β • a) = β • T a)
    (a : NovikovModule R F) :
    let _ := module (R := R) hF
    (oneAddNovikovLinearEquiv hF hη hT hTlin).symm a = Ring.inverse (1 + T) a :=
  rfl

end TorsorNeumann

end NovikovModule

end TauCeti

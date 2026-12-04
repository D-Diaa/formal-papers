module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Irrational
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Uniform Distribution, Kronecker–Weyl Sets, and the Relative Baire Property

Foundational harmonic-analytic and Baire-categorical infrastructure for equidistribution of
sequences in compact abelian groups: Cesàro character averages, uniform and weak uniform
distribution along Pontryagin dual characters, Kronecker–Weyl homomorphism sets in `Γ →ₜ* K`,
and the relative Baire property of dense subspaces. All results are proved under standard Lean
axioms.

## Main definitions

* `PaperLib.PontryaginDual.cesaroCharMean`: Cesàro averages of continuous characters along a
  sequence (totalized to `0` at `N = 0`).
* `PaperLib.PontryaginDual.IsUniformlyDistributed`: uniform distribution in a topological
  commutative group via Weyl's character criterion.
* `PaperLib.PontryaginDual.IsWeaklyUniformlyDistributed`: weak uniform distribution along
  nontrivial continuous characters.
* `PaperLib.PontryaginDual.kroneckerWeylStrongSet`,
  `PaperLib.PontryaginDual.kroneckerWeylWeakSet`: Kronecker–Weyl sets of continuous
  homomorphisms inducing uniformly or weakly uniformly distributed sequences.
* `PaperLib.TopologicalSpace.HasBairePropertyIn`: the relative Baire property of a dense
  subspace of a topological space.

## Main results

* `PaperLib.PontryaginDual.norm_cesaroCharMean_le_one`: uniform modulus bound `≤ 1` for Cesàro
  character averages.
* `PaperLib.PontryaginDual.isWeaklyUniformlyDistributed_iff_forall_pos`,
  `PaperLib.PontryaginDual.IsUniformlyDistributed.isWeaklyUniformlyDistributed`,
  `PaperLib.PontryaginDual.kroneckerWeylStrongSet_subset_kroneckerWeylWeakSet`: equivalences and
  inclusion between strong and weak equidistribution.
* `PaperLib.PontryaginDual.not_isWeaklyUniformlyDistributed_const`,
  `PaperLib.PontryaginDual.isUniformlyDistributed_circleExp_nat`,
  `PaperLib.PontryaginDual.isWeaklyUniformlyDistributed_circleExp_nat`: negative constant-sequence
  witness and positive equidistribution witness `(n ↦ Circle.exp (n : ℝ))` on `Circle`.
* `PaperLib.TopologicalSpace.hasBairePropertyIn_iff_dense_baireSpace`,
  `PaperLib.TopologicalSpace.hasBairePropertyIn_of_isGδ_of_dense`: equivalence of the relative
  Baire property with `Dense X ∧ BaireSpace X`, and preservation for dense `Gδ` subsets.
* `PaperLib.TopologicalSpace.hasBairePropertyIn_irrational_real`,
  `PaperLib.TopologicalSpace.not_hasBairePropertyIn_rat_real`: positive and negative witnesses on
  `ℝ`.

## References

* H. Weyl, *Über die Gleichverteilung von Zahlen mod. Eins*, Math. Ann. **77** (1916), 313–352.
* L. Kuipers and H. Niederreiter, *Uniform Distribution of Sequences*, Wiley-Interscience,
  New York, 1974.
* W. Rudin, *Fourier Analysis on Groups*, Wiley, New York, 1990.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, Chapman and Hall/CRC, Boca Raton, FL,
  2015.
* C. C. Graham and K. E. Hare, *ε-Kronecker and I₀ sets in abelian groups, I: arithmetic
  properties of ε-Kronecker sets*, Math. Proc. Cambridge Philos. Soc. **140** (2006), 475–489.
* C. C. Graham and K. E. Hare, *Interpolation and Sidon Sets for Compact Groups*, Springer,
  New York, 2013.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib

namespace PontryaginDual

/-! ### Cesàro character averages and uniform distribution -/

/-- The `N`-th Cesàro average `((N : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (χ (x n) : ℂ)` of a
continuous character `χ` along a sequence `x : ℕ → K` (totalized to `0` at `N = 0`). -/
@[expose] noncomputable def cesaroCharMean {K : Type*} [CommGroup K] [TopologicalSpace K]
    (x : ℕ → K) (χ : _root_.PontryaginDual K) (N : ℕ) : ℂ :=
  ((N : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (χ (x n) : ℂ)

/-- Definitional formula for `PaperLib.PontryaginDual.cesaroCharMean`. -/
theorem cesaroCharMean_def {K : Type*} [CommGroup K] [TopologicalSpace K]
    (x : ℕ → K) (χ : _root_.PontryaginDual K) (N : ℕ) :
    cesaroCharMean x χ N = ((N : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (χ (x n) : ℂ) :=
  rfl

/-- Applied formula for `PaperLib.PontryaginDual.cesaroCharMean`. -/
@[grind =]
theorem cesaroCharMean_apply {K : Type*} [CommGroup K] [TopologicalSpace K]
    (x : ℕ → K) (χ : _root_.PontryaginDual K) (N : ℕ) :
    cesaroCharMean x χ N = ((N : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (χ (x n) : ℂ) :=
  rfl

/-- Every Cesàro character average has complex modulus at most `1`. -/
theorem norm_cesaroCharMean_le_one {K : Type*} [CommGroup K] [TopologicalSpace K]
    (x : ℕ → K) (χ : _root_.PontryaginDual K) (N : ℕ) :
    ‖cesaroCharMean x χ N‖ ≤ 1 := by
  rw [cesaroCharMean_apply]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, (χ (x n) : ℂ)‖
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖(χ (x n) : ℂ)‖ := by
          gcongr
          exact norm_sum_le _ _
      _ = (N : ℝ)⁻¹ * N := by simp [Circle.norm_coe]
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN)

/-- A sequence `x : ℕ → K` in a commutative group equipped with a topology is *uniformly
distributed* (in the sense of Weyl's criterion) if the Cesàro averages of `χ ∘ x` converge to `0`
for every nontrivial continuous character `χ : _root_.PontryaginDual K`. -/
@[expose] def IsUniformlyDistributed {K : Type*} [CommGroup K] [TopologicalSpace K]
    (x : ℕ → K) : Prop :=
  ∀ χ : _root_.PontryaginDual K, χ ≠ 1 →
    Tendsto (fun N : ℕ ↦ cesaroCharMean x χ (N + 1)) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.PontryaginDual.IsUniformlyDistributed`. -/
theorem isUniformlyDistributed_def {K : Type*} [CommGroup K] [TopologicalSpace K] (x : ℕ → K) :
    IsUniformlyDistributed x =
      (∀ χ : _root_.PontryaginDual K, χ ≠ 1 →
        Tendsto (fun N : ℕ ↦ cesaroCharMean x χ (N + 1)) atTop (𝓝 0)) :=
  rfl

/-- Characterization of `PaperLib.PontryaginDual.IsUniformlyDistributed`. -/
theorem isUniformlyDistributed_iff {K : Type*} [CommGroup K] [TopologicalSpace K] {x : ℕ → K} :
    IsUniformlyDistributed x ↔
      ∀ χ : _root_.PontryaginDual K, χ ≠ 1 →
        Tendsto (fun N : ℕ ↦ cesaroCharMean x χ (N + 1)) atTop (𝓝 0) :=
  Iff.rfl

/-- A sequence `x : ℕ → K` in a commutative group equipped with a topology is *weakly uniformly
distributed* if for every nontrivial continuous character `χ : _root_.PontryaginDual K` and every
positive integer `k`, some positive-length Cesàro average of `χ ∘ x` has modulus strictly below
`k⁻¹`. -/
@[expose] def IsWeaklyUniformlyDistributed {K : Type*} [CommGroup K] [TopologicalSpace K]
    (x : ℕ → K) : Prop :=
  ∀ χ : _root_.PontryaginDual K, χ ≠ 1 → ∀ k : ℕ, 0 < k →
    ∃ N : ℕ, 0 < N ∧ ‖cesaroCharMean x χ N‖ < (k : ℝ)⁻¹

/-- Definitional unfolding of `PaperLib.PontryaginDual.IsWeaklyUniformlyDistributed`. -/
theorem isWeaklyUniformlyDistributed_def {K : Type*} [CommGroup K] [TopologicalSpace K]
    (x : ℕ → K) :
    IsWeaklyUniformlyDistributed x =
      (∀ χ : _root_.PontryaginDual K, χ ≠ 1 → ∀ k : ℕ, 0 < k →
        ∃ N : ℕ, 0 < N ∧ ‖cesaroCharMean x χ N‖ < (k : ℝ)⁻¹) :=
  rfl

/-- Characterization of `PaperLib.PontryaginDual.IsWeaklyUniformlyDistributed`. -/
theorem isWeaklyUniformlyDistributed_iff {K : Type*} [CommGroup K] [TopologicalSpace K]
    {x : ℕ → K} :
    IsWeaklyUniformlyDistributed x ↔
      ∀ χ : _root_.PontryaginDual K, χ ≠ 1 → ∀ k : ℕ, 0 < k →
        ∃ N : ℕ, 0 < N ∧ ‖cesaroCharMean x χ N‖ < (k : ℝ)⁻¹ :=
  Iff.rfl

/-- Weak uniform distribution is equivalent to finding positive-length Cesàro character averages
of modulus `< ε` for every real `ε > 0`. -/
theorem isWeaklyUniformlyDistributed_iff_forall_pos {K : Type*} [CommGroup K] [TopologicalSpace K]
    {x : ℕ → K} :
    IsWeaklyUniformlyDistributed x ↔
      ∀ χ : _root_.PontryaginDual K, χ ≠ 1 → ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, 0 < N ∧ ‖cesaroCharMean x χ N‖ < ε := by
  refine ⟨fun hx χ hχ ε hε ↦ ?_, fun hx χ hχ k hk ↦ hx χ hχ (k : ℝ)⁻¹ (by positivity)⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN, hN_lt⟩ := hx χ hχ (k + 1) (Nat.succ_pos k)
  refine ⟨N, hN, hN_lt.trans ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one, one_div] using hk

/-- Every uniformly distributed sequence is weakly uniformly distributed. -/
theorem IsUniformlyDistributed.isWeaklyUniformlyDistributed {K : Type*} [CommGroup K]
    [TopologicalSpace K] {x : ℕ → K} (hx : IsUniformlyDistributed x) :
    IsWeaklyUniformlyDistributed x := by
  intro χ hχ k hk
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (isUniformlyDistributed_iff.mp hx χ hχ) (k : ℝ)⁻¹
    (by positivity)
  refine ⟨N₀ + 1, Nat.succ_pos N₀, ?_⟩
  simpa only [dist_zero_right] using hN₀ N₀ le_rfl

/-! ### Kronecker–Weyl homomorphism sets -/

/-- The strong Kronecker–Weyl set of continuous homomorphisms `h : Γ →ₜ* K` along which the
sequence `n ↦ h (e n)` is uniformly distributed in `K`. -/
@[expose] def kroneckerWeylStrongSet {Γ K : Type*} [CommGroup Γ] [TopologicalSpace Γ]
    [CommGroup K] [TopologicalSpace K] (e : ℕ → Γ) : Set (Γ →ₜ* K) :=
  {h | IsUniformlyDistributed (fun n ↦ h (e n))}

/-- Definitional formula for `PaperLib.PontryaginDual.kroneckerWeylStrongSet`. -/
theorem kroneckerWeylStrongSet_def {Γ K : Type*} [CommGroup Γ] [TopologicalSpace Γ]
    [CommGroup K] [TopologicalSpace K] (e : ℕ → Γ) :
    kroneckerWeylStrongSet (K := K) e = {h | IsUniformlyDistributed (fun n ↦ h (e n))} :=
  rfl

@[simp, grind =]
theorem mem_kroneckerWeylStrongSet_iff {Γ K : Type*} [CommGroup Γ] [TopologicalSpace Γ]
    [CommGroup K] [TopologicalSpace K] {e : ℕ → Γ} {h : Γ →ₜ* K} :
    h ∈ kroneckerWeylStrongSet e ↔ IsUniformlyDistributed (fun n ↦ h (e n)) :=
  Iff.rfl

/-- The weak Kronecker–Weyl set of continuous homomorphisms `h : Γ →ₜ* K` along which the
sequence `n ↦ h (e n)` is weakly uniformly distributed in `K`. -/
@[expose] def kroneckerWeylWeakSet {Γ K : Type*} [CommGroup Γ] [TopologicalSpace Γ]
    [CommGroup K] [TopologicalSpace K] (e : ℕ → Γ) : Set (Γ →ₜ* K) :=
  {h | IsWeaklyUniformlyDistributed (fun n ↦ h (e n))}

/-- Definitional formula for `PaperLib.PontryaginDual.kroneckerWeylWeakSet`. -/
theorem kroneckerWeylWeakSet_def {Γ K : Type*} [CommGroup Γ] [TopologicalSpace Γ]
    [CommGroup K] [TopologicalSpace K] (e : ℕ → Γ) :
    kroneckerWeylWeakSet (K := K) e = {h | IsWeaklyUniformlyDistributed (fun n ↦ h (e n))} :=
  rfl

@[simp, grind =]
theorem mem_kroneckerWeylWeakSet_iff {Γ K : Type*} [CommGroup Γ] [TopologicalSpace Γ]
    [CommGroup K] [TopologicalSpace K] {e : ℕ → Γ} {h : Γ →ₜ* K} :
    h ∈ kroneckerWeylWeakSet e ↔ IsWeaklyUniformlyDistributed (fun n ↦ h (e n)) :=
  Iff.rfl

/-- The strong Kronecker–Weyl set is contained in the weak Kronecker–Weyl set. -/
theorem kroneckerWeylStrongSet_subset_kroneckerWeylWeakSet {Γ K : Type*}
    [CommGroup Γ] [TopologicalSpace Γ] [CommGroup K] [TopologicalSpace K] (e : ℕ → Γ) :
    kroneckerWeylStrongSet (K := K) e ⊆ kroneckerWeylWeakSet e :=
  fun _ h ↦ h.isWeaklyUniformlyDistributed

/-! ### Concrete positive and negative witnesses -/

/-- When `_root_.PontryaginDual K` is nontrivial, no constant sequence in `K` is weakly uniformly
distributed. -/
theorem not_isWeaklyUniformlyDistributed_const {K : Type*} [CommGroup K] [TopologicalSpace K]
    [Nontrivial (_root_.PontryaginDual K)] (x₀ : K) :
    ¬ IsWeaklyUniformlyDistributed (fun _ ↦ x₀) := by
  intro hx
  obtain ⟨χ, hχ⟩ := exists_ne (1 : _root_.PontryaginDual K)
  obtain ⟨N, hN, hlt⟩ := hx χ hχ 1 Nat.one_pos
  have hmean : cesaroCharMean (fun _ ↦ x₀) χ N = (χ x₀ : ℂ) := by
    rw [cesaroCharMean_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
  rw [hmean, Circle.norm_coe] at hlt
  norm_num at hlt

/-- Positive witness: the unit-angle rotation sequence `n ↦ Circle.exp (n : ℝ)` is uniformly
distributed on `Circle`. -/
theorem isUniformlyDistributed_circleExp_nat :
    IsUniformlyDistributed (fun n : ℕ ↦ Circle.exp (n : ℝ)) := by
  intro χ hχ
  obtain ⟨k, hk, -⟩ := ContinuousMonoidHom.existsUnique_circle_eq_zpow χ
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hχ (_root_.PontryaginDual.ext fun z ↦
      (hk z).trans ((zpow_zero z).trans (_root_.PontryaginDual.one_apply z).symm))
  let r : ℂ := ((Circle.exp 1 ^ k : Circle) : ℂ)
  have hr_ne : r ≠ 1 := by
    intro hr1
    have hpow : Circle.exp 1 ^ k = 1 := Circle.ext hr1
    rw [← Circle.exp_intCast_mul, mul_one] at hpow
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp hpow
    rcases eq_or_ne m 0 with rfl | hm0
    · exact hk0 (Int.cast_eq_zero.mp (by simpa only [Int.cast_zero, zero_mul] using hm))
    · apply irrational_pi.ne_rational k (2 * m)
      have hm_real : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
      push_cast
      field_simp [hm_real]
      rw [hm]
      ring
  have hnorm_r : ‖r‖ = 1 := Circle.norm_coe _
  have hmean (N : ℕ) :
      cesaroCharMean (fun n : ℕ ↦ Circle.exp (n : ℝ)) χ (N + 1) =
        ((N + 1 : ℕ) : ℂ)⁻¹ * ((r ^ (N + 1) - 1) / (r - 1)) := by
    rw [cesaroCharMean_apply]
    congr 1
    have hterm (n : ℕ) : (χ (Circle.exp (n : ℝ)) : ℂ) = r ^ n := by
      have hχn : χ (Circle.exp (n : ℝ)) = Circle.exp (n : ℝ) ^ k := hk _
      rw [hχn, show (n : ℝ) = (n : ℕ) * (1 : ℝ) from (mul_one _).symm, Circle.exp_natCast_mul]
      simp only [r, Circle.coe_pow, Circle.coe_zpow]
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    simp_rw [hterm]
    exact geom_sum_eq hr_ne (N + 1)
  have hbound (N : ℕ) :
      ‖cesaroCharMean (fun n : ℕ ↦ Circle.exp (n : ℝ)) χ (N + 1)‖ ≤
        (1 / ((N : ℝ) + 1)) * (2 / ‖r - 1‖) := by
    rw [hmean N, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
    simp only [Nat.cast_add, Nat.cast_one, one_div]
    gcongr
    calc ‖r ^ (N + 1) - 1‖ ≤ ‖r ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖r‖ ^ (N + 1) + 1 := by simp
      _ = 2 := by rw [hnorm_r, one_pow]; norm_num
  have htend : Tendsto (fun N : ℕ ↦ (1 / ((N : ℝ) + 1)) * (2 / ‖r - 1‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (2 / ‖r - 1‖)
  exact squeeze_zero_norm hbound htend

/-- Positive witness: `n ↦ Circle.exp (n : ℝ)` is weakly uniformly distributed on `Circle`. -/
theorem isWeaklyUniformlyDistributed_circleExp_nat :
    IsWeaklyUniformlyDistributed (fun n : ℕ ↦ Circle.exp (n : ℝ)) :=
  isUniformlyDistributed_circleExp_nat.isWeaklyUniformlyDistributed

end PontryaginDual

namespace TopologicalSpace

/-! ### Relative Baire property of dense subspaces -/

/-- A subset `X : Set Y` of a topological space `Y` *has the Baire property in `Y`* if `X` is dense
in `Y` and intersects `W ∩ ⋂ n, Q n` for every nonempty open set `W` and every sequence `Q` of open
dense subsets of `Y`. -/
@[expose] def HasBairePropertyIn {Y : Type*} [_root_.TopologicalSpace Y] (X : Set Y) : Prop :=
  Dense X ∧ ∀ (W : Set Y) (Q : ℕ → Set Y), IsOpen W → W.Nonempty →
    (∀ n, IsOpen (Q n) ∧ Dense (Q n)) → (X ∩ W ∩ ⋂ n, Q n).Nonempty

/-- Definitional unfolding of `PaperLib.TopologicalSpace.HasBairePropertyIn`. -/
theorem hasBairePropertyIn_def {Y : Type*} [_root_.TopologicalSpace Y] (X : Set Y) :
    HasBairePropertyIn X =
      (Dense X ∧ ∀ (W : Set Y) (Q : ℕ → Set Y), IsOpen W → W.Nonempty →
        (∀ n, IsOpen (Q n) ∧ Dense (Q n)) → (X ∩ W ∩ ⋂ n, Q n).Nonempty) :=
  rfl

/-- Characterization of `PaperLib.TopologicalSpace.HasBairePropertyIn`. -/
theorem hasBairePropertyIn_iff {Y : Type*} [_root_.TopologicalSpace Y] {X : Set Y} :
    HasBairePropertyIn X ↔
      Dense X ∧ ∀ (W : Set Y) (Q : ℕ → Set Y), IsOpen W → W.Nonempty →
        (∀ n, IsOpen (Q n) ∧ Dense (Q n)) → (X ∩ W ∩ ⋂ n, Q n).Nonempty :=
  Iff.rfl

private theorem dense_preimage_val_of_dense {Y : Type*} [_root_.TopologicalSpace Y]
    {X Q : Set Y} (hX : Dense X) (hQo : IsOpen Q) (hQd : Dense Q) :
    Dense ((Subtype.val : X → Y) ⁻¹' Q) := by
  rw [dense_iff_inter_open]
  intro u huo hune
  obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp huo
  obtain ⟨⟨a, haX⟩, haU⟩ := hune
  obtain ⟨b, hbU, hbQ⟩ := hQd.inter_open_nonempty U hUo ⟨a, haU⟩
  obtain ⟨z, ⟨hzU, hzQ⟩, hzX⟩ :=
    hX.inter_open_nonempty (U ∩ Q) (hUo.inter hQo) ⟨b, hbU, hbQ⟩
  exact ⟨⟨z, hzX⟩, hzU, hzQ⟩

/-- A subset `X` of a topological space `Y` has the Baire property in `Y` if and only if `X` is
dense in `Y` and the subspace `X` is a Baire space. -/
theorem hasBairePropertyIn_iff_dense_baireSpace {Y : Type*} [_root_.TopologicalSpace Y]
    (X : Set Y) :
    HasBairePropertyIn X ↔ Dense X ∧ BaireSpace X := by
  constructor
  · rintro ⟨hXd, hInt⟩
    refine ⟨hXd, ⟨fun f hof hdf ↦ ?_⟩⟩
    choose Q hQo hQd hQpre using
      fun n ↦ exists_open_dense_of_open_dense_subtype hXd (hof n) (hdf n)
    rw [dense_iff_inter_open]
    intro u huo hune
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp huo
    obtain ⟨a, haW⟩ := hune
    obtain ⟨x, ⟨hxX, hxW⟩, hxQ⟩ :=
      hInt W Q hWo ⟨a.1, haW⟩ fun n ↦ ⟨hQo n, hQd n⟩
    refine ⟨⟨x, hxX⟩, hxW, ?_⟩
    rw [mem_iInter] at hxQ ⊢
    intro n
    rw [← hQpre n]
    exact hxQ n
  · rintro ⟨hXd, hXb⟩
    refine ⟨hXd, fun W Q hWo hWne hQ ↦ ?_⟩
    have huo : IsOpen ((Subtype.val : X → Y) ⁻¹' W) := hWo.preimage continuous_subtype_val
    have hune : ((Subtype.val : X → Y) ⁻¹' W).Nonempty := by
      obtain ⟨y, hyW, hyX⟩ := hXd.inter_open_nonempty W hWo hWne
      exact ⟨⟨y, hyX⟩, hyW⟩
    have hfd : Dense (⋂ n, (Subtype.val : X → Y) ⁻¹' (Q n)) :=
      dense_iInter_of_isOpen_nat (fun n ↦ (hQ n).1.preimage continuous_subtype_val)
        (fun n ↦ dense_preimage_val_of_dense hXd (hQ n).1 (hQ n).2)
    obtain ⟨⟨x, hxX⟩, hxW, hxQ⟩ := hfd.inter_open_nonempty _ huo hune
    refine ⟨x, ⟨hxX, hxW⟩, ?_⟩
    simpa only [mem_iInter, mem_preimage] using hxQ

/-- Every dense `Gδ` subset of a Baire space has the relative Baire property. -/
theorem hasBairePropertyIn_of_isGδ_of_dense {Y : Type*} [_root_.TopologicalSpace Y] [BaireSpace Y]
    {X : Set Y} (hG : IsGδ X) (hd : Dense X) : HasBairePropertyIn X :=
  (hasBairePropertyIn_iff_dense_baireSpace X).mpr ⟨hd, hG.baireSpace_of_dense hd⟩

/-- Positive witness: the irrationals `{x : ℝ | Irrational x}` have the relative Baire property in
`ℝ`. -/
theorem hasBairePropertyIn_irrational_real : HasBairePropertyIn {x : ℝ | Irrational x} :=
  hasBairePropertyIn_of_isGδ_of_dense .setOfPred_irrational dense_irrational

/-- Negative witness: the rationals `Set.range ((↑) : ℚ → ℝ)` do not have the relative Baire
property in `ℝ`. -/
theorem not_hasBairePropertyIn_rat_real : ¬ HasBairePropertyIn (Set.range ((↑) : ℚ → ℝ)) := by
  intro h
  obtain ⟨f, hf⟩ := (Set.countable_range ((↑) : ℚ → ℝ)).exists_eq_range (Set.range_nonempty _)
  have hQ (n : ℕ) : IsOpen ({f n}ᶜ : Set ℝ) ∧ Dense ({f n}ᶜ : Set ℝ) :=
    ⟨isOpen_compl_singleton, dense_compl_singleton (f n)⟩
  obtain ⟨x, ⟨hx_rat, -⟩, hx_inter⟩ := h.2 Set.univ (fun n ↦ {f n}ᶜ) isOpen_univ
    ⟨0, Set.mem_univ 0⟩ hQ
  rw [hf, Set.mem_range] at hx_rat
  obtain ⟨n, rfl⟩ := hx_rat
  exact Set.mem_iInter.mp hx_inter n rfl

end TopologicalSpace

end PaperLib

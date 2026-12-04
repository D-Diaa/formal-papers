module

public import PaperLib.AlgebraicGeometry.Toric.HeightZeta.UniversalTorsor
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.Order.Basic

import PaperLib.AlgebraicGeometry.Toric.HeightZeta.ArchimedeanDecay
import PaperLib.AlgebraicGeometry.Toric.HeightZeta.ContourShift
import PaperLib.AlgebraicGeometry.Toric.HeightZeta.EulerProduct
import PaperLib.AlgebraicGeometry.Toric.HeightZeta.FanGeometry
import PaperLib.AlgebraicGeometry.Toric.HeightZeta.GlobalIntegral
import PaperLib.AlgebraicGeometry.Toric.HeightZeta.LowerBound
import PaperLib.AlgebraicGeometry.Toric.HeightZeta.PartialFraction
import PaperLib.Analysis.LaplaceTransform.WienerIkehara.IkeharaDelange
import PaperLib.NumberTheory.CriticalLineMoments.MellinContour
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Meromorphic Continuation of the Toric Height Zeta Function and Manin's Asymptotic

For every regular complete finite fan `Φ` in an integral lattice `i : N →+ V` of positive rank
`m ≥ 1`, we prove the meromorphic continuation of the toric height zeta function
`toricHeightZeta Φ hreg hcomp s` across the line `Re(s) = 1` with a pole of order at most the
rational Picard rank `r = Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup)` at `s = 1`, and deduce
the Batyrev–Tschinkel Manin asymptotic for the universal torsor counting function
`toricTorsorCount Φ hreg hcomp B` with a strictly positive leading constant.

The meromorphic continuation proceeds from the Fourier–Mellin integral representation
`toricHeightZeta_eq_integral` by:
1. splitting each Riemann zeta factor `ζ(z_ρ) = (z_ρ - 1)⁻¹ + RiemannZeta.zetaReg(z_ρ)`,
2. decomposing each polar product over a subset `A` of rays via `exists_pointed_partial_fraction`
   into pointed subproducts `S ⊆ A` with pole order `A.card - S.card ≤ r`,
3. shifting each pointed integral contour along `-i η_S` using `integral_shift_imag_pi_of_decay`,
4. establishing analyticity of every shifted integral on a strip `1 - δ < Re(s) < 1 + δ` via
   `analyticOnNhd_integral_of_dominated` and the weighted `L¹` dominator
   `exists_integrable_toricArchimedeanFourier_dom`.

Applying the Ikehara–Delange Tauberian theorem `LaplaceTransform.ikehara_delange_monotoneOn` to
the Laplace identity `laplace_toricTorsorCount_eq` and comparing with the elementary dyadic-box
lower bound `exists_lower_bound_toricTorsorCount` yields strict positivity of the leading constant.

## Main declarations

- `PaperLib.AlgebraicGeometry.Toric.toricHeightZeta_meromorphic_continuation`: meromorphic
  continuation of
  `toricHeightZeta` to `{s : ℂ | 1 - δ < s.re ∧ s.re < 1 + δ}` with pole order at most `r` at
  `s = 1`.
- `PaperLib.AlgebraicGeometry.Toric.exists_tendsto_toricTorsorCount`: Batyrev–Tschinkel Manin
  asymptotic
  `toricTorsorCount Φ hreg hcomp B / (B * (Real.log B) ^ (r - 1)) → Θ₀ / (r - 1)!` with
  `Θ₀ > 0`.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.AlgebraicGeometry.Toric

open Complex Filter MeasureTheory Metric Set Topology TauCeti.Toric
open scoped TensorProduct

universe u v

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-! ### Section 1: Elementary Helper Lemmas -/

private lemma differentiableOn_finset_prod' {ι : Type*} {s : Finset ι} {Ω : Set ℂ}
    {g : ι → ℂ → ℂ} (hg : ∀ a ∈ s, DifferentiableOn ℂ (g a) Ω) :
    DifferentiableOn ℂ (fun w ↦ ∏ a ∈ s, g a w) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiableOn_const (1 : ℂ)
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {g : ι → α → ℂ} (hg : ∀ a ∈ s, Continuous (g a)) :
    Continuous (fun x ↦ ∑ a ∈ s, g a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_prod' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {g : ι → α → ℂ} (hg : ∀ a ∈ s, Continuous (g a)) :
    Continuous (fun x ↦ ∏ a ∈ s, g a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma analyticOnNhd_finset_sum' {ι : Type*} {s : Finset ι} {Ω : Set ℂ}
    {g : ι → ℂ → ℂ} (hg : ∀ a ∈ s, AnalyticOnNhd ℂ (g a) Ω) :
    AnalyticOnNhd ℂ (fun w ↦ ∑ a ∈ s, g a w) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using analyticOnNhd_const (v := (0 : ℂ))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun x ↦ ∑ a ∈ s, f a x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    (∫ x, ∑ a ∈ s, f a x ∂μ) = ∑ a ∈ s, ∫ x, f a x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma summable_primes_rpow_neg_three_halves' :
    Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hnat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    simpa [Real.rpow_neg] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  exact hnat.comp_injective Subtype.val_injective

private lemma continuous_toricRegEulerFactor_comp {α : Type*} [TopologicalSpace α]
    (Φ : Fan i) {p : ℕ} (hp : p.Prime) {f : α → Φ.Ray → ℂ}
    (hf : ∀ ρ, Continuous (fun a ↦ f a ρ)) :
    Continuous (fun a ↦ toricRegEulerFactor Φ p (f a)) := by
  classical
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hcpow : ∀ ρ : Φ.Ray, Continuous (fun a ↦ (p : ℂ) ^ (-(f a ρ))) := fun ρ ↦
    continuous_const.cpow (hf ρ).neg (fun _ ↦ Or.inl (by simpa using hp_pos))
  have heq : (fun a ↦ toricRegEulerFactor Φ p (f a)) =
      fun a ↦ ∑ S ∈ Finset.univ.filter (IsFanConeSubset Φ),
        (∏ ρ ∈ S, (p : ℂ) ^ (-(f a ρ))) *
          ∏ ρ ∈ Finset.univ \ S, (1 - (p : ℂ) ^ (-(f a ρ))) :=
    funext fun a ↦ toricRegEulerFactor_eq_sum Φ p (f a)
  rw [heq]
  refine continuous_finset_sum' fun S _ ↦ Continuous.mul ?_ ?_
  · exact continuous_finset_prod' fun ρ _ ↦ hcpow ρ
  · exact continuous_finset_prod' fun ρ _ ↦ continuous_const.sub (hcpow ρ)

private lemma continuous_toricRegEulerProduct_comp {α : Type*} [TopologicalSpace α]
    [LocallyCompactSpace α]
    (Φ : Fan i) (hne : Nonempty Φ.cones) {f : α → Φ.Ray → ℂ}
    (hf : ∀ ρ, Continuous (fun a ↦ f a ρ))
    (hf_re : ∀ a : α, ∀ ρ : Φ.Ray, (3 / 4 : ℝ) ≤ (f a ρ).re) :
    Continuous (fun a ↦ toricRegEulerProduct Φ (f a)) := by
  obtain ⟨C, _, hbound⟩ := exists_norm_toricRegEulerFactor_sub_one_le Φ hne
  let g : Nat.Primes → α → ℂ := fun p a ↦ toricRegEulerFactor Φ p (f a) - 1
  have hu : Summable (fun p : Nat.Primes ↦ C * ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    summable_primes_rpow_neg_three_halves'.mul_left C
  have hdom : ∀ᶠ p : Nat.Primes in cofinite, ∀ a ∈ (Set.univ : Set α),
      ‖g p a‖ ≤ C * ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Filter.Eventually.of_forall fun p a _ ↦ hbound p p.2 (f a) (hf_re a)
  have hcts : ∀ p : Nat.Primes, ContinuousOn (g p) Set.univ := fun p ↦
    ((continuous_toricRegEulerFactor_comp Φ p.2 hf).sub continuous_const).continuousOn
  have hprod := hu.hasProdLocallyUniformlyOn_one_add isOpen_univ hdom hcts
  have hprod' : TendstoLocallyUniformlyOn
      (fun t : Finset Nat.Primes ↦ fun a ↦ ∏ p ∈ t, toricRegEulerFactor Φ p (f a))
      (fun a ↦ toricRegEulerProduct Φ (f a)) atTop Set.univ := by
    simpa only [HasProdLocallyUniformlyOn, g, add_sub_cancel, toricRegEulerProduct_def] using hprod
  rw [← continuousOn_univ]
  refine hprod'.continuousOn (Filter.Eventually.of_forall fun t ↦ ?_).frequently
  exact (continuous_finset_prod' fun p _ ↦
    continuous_toricRegEulerFactor_comp Φ p.2 hf).continuousOn

private lemma sum_sq_le_sq_sum_abs {m : ℕ} (x : Fin m → ℝ) :
    ∑ j : Fin m, (x j) ^ 2 ≤ (∑ j : Fin m, |x j|) ^ 2 := by
  have hsq : ∀ j : Fin m, (x j) ^ 2 = |x j| ^ 2 := fun j ↦ (sq_abs (x j)).symm
  simp_rw [hsq]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have hsum_nn : 0 ≤ ∑ j ∈ s, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [abs_nonneg (x a), ih]

private lemma one_add_sum_sq_le_sq_one_add_sum_abs {m : ℕ} (x : Fin m → ℝ) :
    1 + ∑ j : Fin m, (x j) ^ 2 ≤ (1 + ∑ j : Fin m, |x j|) ^ 2 := by
  have h1 := sum_sq_le_sq_sum_abs x
  have hsum_nn : 0 ≤ ∑ j : Fin m, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith

private lemma raySpanFinrank_le_card {ι : Type*} {m : ℕ} (v : ι → (Fin m → ℝ)) (S : Finset ι) :
    raySpanFinrank v S ≤ S.card := by
  classical
  rw [raySpanFinrank_def, ← Finset.coe_image]
  exact (finrank_span_le_card (S.image v : Set (Fin m → ℝ))).trans
    (by simpa [Nat.card_coe_set_eq] using Finset.card_image_le (f := v) (s := S))

private lemma card_sub_card_le_picardRank (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) {A S : Finset Φ.Ray}
    (hspan : raySpanFinrank (rayCoordVec Φ b) S = raySpanFinrank (rayCoordVec Φ b) A) :
    A.card - S.card ≤ Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) := by
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  have h1 : A.card - S.card ≤ A.card - raySpanFinrank (rayCoordVec Φ b) S :=
    Nat.sub_le_sub_left (raySpanFinrank_le_card (rayCoordVec Φ b) S) A.card
  rw [hspan] at h1
  have h2 := card_sub_raySpanFinrank_le (span_range_rayCoordVec_eq_top hcomp b) A
  have h3 := card_ray_sub_eq_picardRank hreg hcomp b
  rw [Nat.card_eq_fintype_card] at h3
  omega

private lemma finsupp_sum_apply' {α ι M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx]

private lemma one_le_picardRank_of_isRegular_isComplete
    (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N) :
    1 ≤ Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) := by
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  have hcard_eq : Fintype.card Φ.Ray - m = Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) := by
    rw [← Nat.card_eq_fintype_card]
    exact card_ray_sub_eq_picardRank hreg hcomp b
  have hspan_top := span_range_rayCoordVec_eq_top hcomp b
  have hle : m ≤ Fintype.card Φ.Ray := by
    classical
    have h1 := finrank_span_le_card (R := ℝ) (Set.range (rayCoordVec Φ b))
    rw [hspan_top, finrank_top, Module.finrank_fin_fun] at h1
    have h2 : (Set.range (rayCoordVec Φ b)).toFinset.card ≤ Fintype.card Φ.Ray := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le
    omega
  have hlt : m < Fintype.card Φ.Ray := by
    by_contra hge
    have heq : Fintype.card Φ.Ray = m := by omega
    have hli : LinearIndependent ℝ (rayCoordVec Φ b) := by
      have hcard_fin : Fintype.card Φ.Ray = Module.finrank ℝ (Fin m → ℝ) := by
        rw [heq, Module.finrank_fin_fun]
      exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan_top.ge hcard_fin
    obtain ⟨a, ha_pos, ha_sum⟩ := exists_strictly_pos_ray_relation hcomp
    rw [finsum_eq_sum_of_fintype] at ha_sum
    let B : Module.Basis (Fin m) ℝ V := Φ.lattice.isBaseChange.basis b
    have hB_apply : ∀ j : Fin m, B j = i (b j) := fun j ↦
      Φ.lattice.isBaseChange.basis_apply b j
    have hlin_zero : ∑ ρ : Φ.Ray, a ρ • rayCoordVec Φ b ρ = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hrepr := congrArg (fun v : V ↦ B.repr v j) ha_sum
      rw [map_sum, finsupp_sum_apply', map_zero, Finsupp.zero_apply] at hrepr
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at hrepr
      have hcoord : ∀ ρ : Φ.Ray, B.repr (i (Φ.rayGenerator ρ)) j = rayCoordVec Φ b ρ j := by
        intro ρ
        rw [← sum_rayCoordVec_smul Φ b ρ]
        simp_rw [← hB_apply]
        rw [map_sum, finsupp_sum_apply']
        simp [map_smul, B.repr_self, Finsupp.single_apply]
      simp_rw [hcoord] at hrepr
      exact hrepr
    have hray_ne : Nonempty Φ.Ray := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨ρ₀⟩ := hray_ne
    have ha0 : a ρ₀ = 0 :=
      (Fintype.linearIndependent_iff.mp hli) a hlin_zero ρ₀
    exact (ha_pos ρ₀).ne' ha0
  omega

/-! ### Section 2: Pointed Shift Directions and Weighted Strip Estimates -/

private lemma exists_pointed_shift_dir (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ (η : Finset Φ.Ray → (Fin m → ℝ)) (ε : Finset Φ.Ray → ℝ),
      (∀ S, 0 < ε S) ∧
      (∀ S ρ, |2 * Real.pi * ∑ j : Fin m, η S j * rayCoordVec Φ b ρ j| ≤ δ' / 2) ∧
      (∀ S, IsPointedRaySet (rayCoordVec Φ b) S →
        ∀ ρ ∈ S, ε S ≤ 2 * Real.pi * ∑ j : Fin m, η S j * rayCoordVec Φ b ρ j) := by
  classical
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  have hsingle : ∀ S : Finset Φ.Ray, ∃ (ηS : Fin m → ℝ) (εS : ℝ),
      0 < εS ∧
      (∀ ρ : Φ.Ray, |2 * Real.pi * ∑ j : Fin m, ηS j * rayCoordVec Φ b ρ j| ≤ δ' / 2) ∧
      (IsPointedRaySet (rayCoordVec Φ b) S →
        ∀ ρ ∈ S, εS ≤ 2 * Real.pi * ∑ j : Fin m, ηS j * rayCoordVec Φ b ρ j) := by
    intro S
    by_cases hS : IsPointedRaySet (rayCoordVec Φ b) S ∧ S.Nonempty
    · rcases hS with ⟨hpt, hne⟩
      obtain ⟨η₀, hη₀⟩ := (isPointedRaySet_def (rayCoordVec Φ b) S).mp hpt
      let M : ℝ := 1 + ∑ ρ : Φ.Ray, |2 * Real.pi * ∑ j : Fin m, η₀ j * rayCoordVec Φ b ρ j|
      have hM_ge : 1 ≤ M := by
        have : 0 ≤ ∑ ρ : Φ.Ray, |2 * Real.pi * ∑ j : Fin m, η₀ j * rayCoordVec Φ b ρ j| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        dsimp only [M]; linarith
      have hM_pos : 0 < M := by linarith
      let c : ℝ := δ' / (2 * M)
      have hc_pos : 0 < c := by dsimp only [c]; positivity
      let ηS : Fin m → ℝ := fun j ↦ c * η₀ j
      have hscale : ∀ ρ : Φ.Ray,
          2 * Real.pi * ∑ j : Fin m, ηS j * rayCoordVec Φ b ρ j =
            c * (2 * Real.pi * ∑ j : Fin m, η₀ j * rayCoordVec Φ b ρ j) := fun ρ ↦ by
        dsimp only [ηS]
        have hsum : ∑ j : Fin m, c * η₀ j * rayCoordVec Φ b ρ j =
            c * ∑ j : Fin m, η₀ j * rayCoordVec Φ b ρ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]; ring
      let εS : ℝ := S.inf' hne fun ρ ↦ 2 * Real.pi * ∑ j : Fin m, ηS j * rayCoordVec Φ b ρ j
      refine ⟨ηS, εS, ?_, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro ρ hρ
        rw [hscale ρ]
        have hpos : 0 < 2 * Real.pi * ∑ j : Fin m, η₀ j * rayCoordVec Φ b ρ j :=
          mul_pos (by positivity) (hη₀ ρ hρ)
        exact mul_pos hc_pos hpos
      · intro ρ
        rw [hscale ρ, abs_mul, abs_of_pos hc_pos]
        have hterm : |2 * Real.pi * ∑ j : Fin m, η₀ j * rayCoordVec Φ b ρ j| ≤ M := by
          have h1 := Finset.single_le_sum
            (f := fun ρ' : Φ.Ray ↦ |2 * Real.pi * ∑ j : Fin m, η₀ j * rayCoordVec Φ b ρ' j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ρ)
          dsimp only [M]; linarith
        have hmul := mul_le_mul_of_nonneg_left hterm hc_pos.le
        have hcM : c * M = δ' / 2 := by dsimp only [c]; field_simp [hM_pos.ne']
        linarith
      · intro _ ρ hρ
        exact Finset.inf'_le (fun ρ' ↦ 2 * Real.pi * ∑ j : Fin m, ηS j * rayCoordVec Φ b ρ' j) hρ
    · refine ⟨0, δ' / 2, half_pos hδ', ?_, ?_⟩
      · intro ρ; simp; linarith
      · intro hpt ρ hρ
        exact (hS ⟨hpt, ⟨ρ, hρ⟩⟩).elim
  choose η ε hε_pos hη_bd hη_pos using hsingle
  exact ⟨η, ε, hε_pos, hη_bd, hη_pos⟩

private lemma norm_prod_zetaReg_le (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    {δ' R_s : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' < 1 / 4) (hR : 0 ≤ R_s)
    [Fintype Φ.Ray] [DecidableEq Φ.Ray] (A : Finset Φ.Ray) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℂ) (x y : Fin m → ℝ), ‖s‖ ≤ R_s →
      (∀ ρ : Φ.Ray,
        1 - δ' ≤ (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ).re ∧
        (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ).re ≤ 2) →
      ‖∏ ρ ∈ Finset.univ \ A,
          RiemannZeta.zetaReg (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ)‖ ≤
        C * (1 + ∑ j : Fin m, |x j|) ^ (2 * δ' * ((Finset.univ \ A).card : ℝ)) := by
  obtain ⟨Cζ, hCζ_pos, hζ⟩ := exists_norm_zetaReg_le_on_strip hδ'0 hδ'1
  let Vmax : ℝ := 1 + ∑ ρ : Φ.Ray, ∑ j : Fin m, |rayCoordVec Φ b ρ j|
  have hVmax_ge : 1 ≤ Vmax := by
    have : 0 ≤ ∑ ρ : Φ.Ray, ∑ j : Fin m, |rayCoordVec Φ b ρ j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [Vmax]; linarith
  let Kim : ℝ := 1 + R_s + 2 * Real.pi * Vmax
  have hKim_pos : 0 < Kim := by dsimp only [Kim]; positivity
  let k : ℕ := (Finset.univ \ A).card
  refine ⟨(Cζ * Kim ^ (2 * δ')) ^ k, by positivity, fun s x y hsR hre ↦ ?_⟩
  have hX_pos : 0 < 1 + ∑ j : Fin m, |x j| := by
    have : 0 ≤ ∑ j : Fin m, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hfactor : ∀ ρ : Φ.Ray,
      ‖RiemannZeta.zetaReg (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ)‖ ≤
        (Cζ * Kim ^ (2 * δ')) * (1 + ∑ j : Fin m, |x j|) ^ (2 * δ') := fun ρ ↦ by
    have h1 := hζ _ (hre ρ).1 (hre ρ).2
    rw [toricRayShift_im_add_im_smul] at h1
    have him_le : 1 + |s.im + 2 * Real.pi * ∑ j : Fin m, x j * rayCoordVec Φ b ρ j| ≤
        Kim * (1 + ∑ j : Fin m, |x j|) := by
      have hsim : |s.im| ≤ R_s := (Complex.abs_im_le_norm s).trans hsR
      have hsum_le : |∑ j : Fin m, x j * rayCoordVec Φ b ρ j| ≤ Vmax * ∑ j : Fin m, |x j| := by
        calc
          _ ≤ ∑ j : Fin m, |x j| * |rayCoordVec Φ b ρ j| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _))
          _ ≤ ∑ j : Fin m, |x j| * Vmax := by
                refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have h1' := Finset.single_le_sum (f := fun j' ↦ |rayCoordVec Φ b ρ j'|)
                  (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
                have h2' := Finset.single_le_sum
                  (f := fun ρ' : Φ.Ray ↦ ∑ j' : Fin m, |rayCoordVec Φ b ρ' j'|)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ρ)
                dsimp only [Vmax]; linarith
          _ = Vmax * ∑ j : Fin m, |x j| := by rw [← Finset.sum_mul, mul_comm]
      have htri : |s.im + 2 * Real.pi * ∑ j : Fin m, x j * rayCoordVec Φ b ρ j| ≤
          |s.im| + 2 * Real.pi * |∑ j : Fin m, x j * rayCoordVec Φ b ρ j| := by
        calc
          _ ≤ |s.im| + |2 * Real.pi * ∑ j : Fin m, x j * rayCoordVec Φ b ρ j| := abs_add_le _ _
          _ = |s.im| + 2 * Real.pi * |∑ j : Fin m, x j * rayCoordVec Φ b ρ j| := by
                rw [abs_mul, abs_of_pos (a := 2 * Real.pi) (by positivity)]
      have h2pi_pos : 0 ≤ 2 * Real.pi := by positivity
      have hXsum_nn : 0 ≤ ∑ j : Fin m, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp only [Kim]
      nlinarith
    have hrpow_le : (1 + |s.im + 2 * Real.pi * ∑ j : Fin m, x j * rayCoordVec Φ b ρ j|) ^ (2 * δ') ≤
        Kim ^ (2 * δ') * (1 + ∑ j : Fin m, |x j|) ^ (2 * δ') := by
      calc
        _ ≤ (Kim * (1 + ∑ j : Fin m, |x j|)) ^ (2 * δ') :=
              Real.rpow_le_rpow (by positivity) him_le (by positivity)
        _ = Kim ^ (2 * δ') * (1 + ∑ j : Fin m, |x j|) ^ (2 * δ') :=
              Real.mul_rpow hKim_pos.le hX_pos.le
    calc
      _ ≤ Cζ * (1 + |s.im + 2 * Real.pi * ∑ j : Fin m, x j * rayCoordVec Φ b ρ j|) ^ (2 * δ') := h1
      _ ≤ Cζ * (Kim ^ (2 * δ') * (1 + ∑ j : Fin m, |x j|) ^ (2 * δ')) :=
            mul_le_mul_of_nonneg_left hrpow_le hCζ_pos.le
      _ = (Cζ * Kim ^ (2 * δ')) * (1 + ∑ j : Fin m, |x j|) ^ (2 * δ') := by ring
  rw [norm_prod]
  calc
    ∏ ρ ∈ Finset.univ \ A,
        ‖RiemannZeta.zetaReg (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ)‖
      ≤ ∏ _ρ ∈ Finset.univ \ A, ((Cζ * Kim ^ (2 * δ')) * (1 + ∑ j : Fin m, |x j|) ^ (2 * δ')) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ρ _ ↦ hfactor ρ
    _ = (Cζ * Kim ^ (2 * δ')) ^ k * (1 + ∑ j : Fin m, |x j|) ^ (2 * δ' * (k : ℝ)) := by
          rw [Finset.prod_const, mul_pow, ← Real.rpow_natCast ((1 + ∑ j : Fin m, |x j|) ^ (2 * δ')),
            ← Real.rpow_mul hX_pos.le]

/-- The partial-fraction summand integrand `K A S s t` for subsets `A, S : Finset Φ.Ray`. -/
private noncomputable def toricPartIntegrand (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    [Fintype Φ.Ray] [DecidableEq Φ.Ray] (A S : Finset Φ.Ray) (s : ℂ) (t : Fin m → ℂ) : ℂ :=
  toricArchimedeanFourier Φ b s t *
    toricRegEulerProduct Φ (toricRayShift Φ b s t) *
    (∏ ρ ∈ S, (toricRayShift Φ b s t ρ - 1)⁻¹) *
    (∏ ρ ∈ Finset.univ \ A, RiemannZeta.zetaReg (toricRayShift Φ b s t ρ))

private lemma continuous_toricPartIntegrand_shift (Φ : Fan i) (hcomp : Φ.IsComplete)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) [Fintype Φ.Ray] [DecidableEq Φ.Ray]
    (A S : Finset Φ.Ray) (s : ℂ) (y : Fin m → ℝ)
    (hre : ∀ ρ : Φ.Ray,
      (3 / 4 : ℝ) ≤ (toricRayShift Φ b s (fun j ↦ (0 : ℂ) + (y j : ℂ) * Complex.I) ρ).re)
    (hS : ∀ ρ ∈ S,
      (0 : ℝ) < (toricRayShift Φ b s (fun j ↦ (0 : ℂ) + (y j : ℂ) * Complex.I) ρ - 1).re) :
    Continuous (fun x : Fin m → ℝ ↦
      toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)) := by
  have ht_cont : ∀ j : Fin m,
      Continuous (fun x : Fin m → ℝ ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) := fun j ↦
    (Complex.continuous_ofReal.comp (continuous_apply j)).add continuous_const
  have hshift_cont : ∀ ρ : Φ.Ray,
      Continuous (fun x : Fin m → ℝ ↦
        toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ) := fun ρ ↦ by
    have heq : (fun x : Fin m → ℝ ↦
          toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ) =
        fun x ↦ s + 2 * (Real.pi : ℂ) * Complex.I *
          ∑ j : Fin m, ((x j : ℂ) + (y j : ℂ) * Complex.I) * (rayCoordVec Φ b ρ j : ℂ) :=
      funext fun _ ↦ toricRayShift_def Φ b s _ ρ
    rw [heq]
    exact continuous_const.add (continuous_const.mul (continuous_finset_sum' fun j _ ↦
      (ht_cont j).mul continuous_const))
  have hre_x : ∀ (x : Fin m → ℝ) (ρ : Φ.Ray),
      (3 / 4 : ℝ) ≤ (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ).re := by
    intro x ρ
    have h0 := hre ρ
    rw [show (fun j : Fin m ↦ (0 : ℂ) + (y j : ℂ) * Complex.I) =
      fun j : Fin m ↦ ((0 : ℝ) : ℂ) + (y j : ℂ) * Complex.I from by simp] at h0
    rw [toricRayShift_re_add_im_smul] at h0 ⊢
    exact h0
  have hS_x : ∀ (x : Fin m → ℝ) (ρ : Φ.Ray), ρ ∈ S →
      toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ - 1 ≠ 0 := by
    intro x ρ hρ h0
    have h1 := hS ρ hρ
    rw [show (fun j : Fin m ↦ (0 : ℂ) + (y j : ℂ) * Complex.I) =
      fun j : Fin m ↦ ((0 : ℝ) : ℂ) + (y j : ℂ) * Complex.I from by simp] at h1
    rw [Complex.sub_re, Complex.one_re, toricRayShift_re_add_im_smul] at h1
    have h2 : (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ - 1).re = 0 := by
      rw [h0, Complex.zero_re]
    rw [Complex.sub_re, Complex.one_re, toricRayShift_re_add_im_smul] at h2
    linarith
  have hF : Continuous (fun x : Fin m → ℝ ↦
      toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)) :=
    continuous_toricArchimedeanFourier_of_ne_zero Φ b continuous_const ht_cont fun x ρ h0 ↦ by
      have := hre_x x ρ; rw [h0, Complex.zero_re] at this; linarith
  have hE : Continuous (fun x : Fin m → ℝ ↦
      toricRegEulerProduct Φ (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I))) :=
    continuous_toricRegEulerProduct_comp Φ hcomp.nonempty_cones hshift_cont hre_x
  have hP : Continuous (fun x : Fin m → ℝ ↦
      ∏ ρ ∈ S, (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ - 1)⁻¹) :=
    continuous_finset_prod' fun ρ hρ ↦
      Continuous.inv₀ ((hshift_cont ρ).sub continuous_const) fun x ↦ hS_x x ρ hρ
  have hZ : Continuous (fun x : Fin m → ℝ ↦
      ∏ ρ ∈ Finset.univ \ A,
        RiemannZeta.zetaReg (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ)) :=
    continuous_finset_prod' fun ρ _ ↦
      RiemannZeta.differentiable_zetaReg.continuous.comp (hshift_cont ρ)
  exact ((hF.mul hE).mul hP).mul hZ

private lemma exists_integrable_dom_toricPartIntegrand
    (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N)
    [Fintype Φ.Ray] [DecidableEq Φ.Ray] (A S : Finset Φ.Ray)
    {δ' R_s c_S : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' < 1 / 4)
    (hα1 : 2 * δ' * ((Finset.univ \ A).card : ℝ) < 1)
    (hR : 0 ≤ R_s) (hcS : 0 < c_S) :
    ∃ M : (Fin m → ℝ) → ℝ, Integrable M volume ∧
      ∀ (s : ℂ) (x y : Fin m → ℝ), ‖s‖ ≤ R_s →
        (∀ ρ : Φ.Ray,
          1 - δ' ≤ (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ).re ∧
          (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ).re ≤ 2) →
        (∀ ρ ∈ S,
          c_S ≤ (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ - 1).re) →
        ‖toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖ ≤ M x := by
  obtain ⟨M_E, hME_pos, hE_bd⟩ := exists_bound_toricRegEulerProduct Φ hcomp.nonempty_cones
  obtain ⟨C_Z, hCZ_pos, hZ_bd⟩ := norm_prod_zetaReg_le Φ b hδ'0 hδ'1 hR A
  let α : ℝ := 2 * δ' * ((Finset.univ \ A).card : ℝ)
  obtain ⟨M_F, hMF_int, _, hMF_bd⟩ := exists_integrable_toricArchimedeanFourier_dom
    Φ hreg hcomp hm b (c₀ := 3 / 4) (by norm_num) hR hα1
  let Kconst : ℝ := M_E * (c_S⁻¹) ^ S.card * C_Z
  refine ⟨fun x ↦ Kconst * M_F x, hMF_int.const_mul Kconst, fun s x y hsR hre hS ↦ ?_⟩
  let t : Fin m → ℂ := fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I
  have hre34 : ∀ ρ : Φ.Ray, (3 / 4 : ℝ) ≤ (toricRayShift Φ b s t ρ).re := fun ρ ↦ by
    linarith [(hre ρ).1]
  have hE1 : ‖toricRegEulerProduct Φ (toricRayShift Φ b s t)‖ ≤ M_E :=
    hE_bd (toricRayShift Φ b s t) hre34
  have hP1 : ‖∏ ρ ∈ S, (toricRayShift Φ b s t ρ - 1)⁻¹‖ ≤ (c_S⁻¹) ^ S.card := by
    rw [norm_prod]
    calc
      ∏ ρ ∈ S, ‖(toricRayShift Φ b s t ρ - 1)⁻¹‖
        ≤ ∏ _ρ ∈ S, c_S⁻¹ := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ρ hρ ↦ ?_
            rw [norm_inv]
            exact inv_anti₀ hcS ((hS ρ hρ).trans (Complex.re_le_norm _))
      _ = (c_S⁻¹) ^ S.card := Finset.prod_const _
  have hZ1 : ‖∏ ρ ∈ Finset.univ \ A, RiemannZeta.zetaReg (toricRayShift Φ b s t ρ)‖ ≤
      C_Z * (1 + ∑ j : Fin m, |x j|) ^ α := hZ_bd s x y hsR hre
  have hF1 : (1 + ∑ j : Fin m, |x j|) ^ α * ‖toricArchimedeanFourier Φ b s t‖ ≤ M_F x :=
    hMF_bd s x y hsR hre34
  dsimp only [toricPartIntegrand]
  rw [norm_mul, norm_mul, norm_mul]
  have h1 : ‖toricArchimedeanFourier Φ b s t‖ *
      ‖toricRegEulerProduct Φ (toricRayShift Φ b s t)‖ *
      ‖∏ ρ ∈ S, (toricRayShift Φ b s t ρ - 1)⁻¹‖ *
      ‖∏ ρ ∈ Finset.univ \ A, RiemannZeta.zetaReg (toricRayShift Φ b s t ρ)‖ ≤
      ‖toricArchimedeanFourier Φ b s t‖ * M_E * (c_S⁻¹) ^ S.card *
        (C_Z * (1 + ∑ j : Fin m, |x j|) ^ α) := by
    gcongr
  have h2 : ‖toricArchimedeanFourier Φ b s t‖ * M_E * (c_S⁻¹) ^ S.card *
      (C_Z * (1 + ∑ j : Fin m, |x j|) ^ α) =
      Kconst * ((1 + ∑ j : Fin m, |x j|) ^ α * ‖toricArchimedeanFourier Φ b s t‖) := by
    dsimp only [Kconst]; ring
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hF1 (by dsimp only [Kconst]; positivity))

private lemma integral_toricPartIntegrand_eq_shifted
    (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N)
    [Fintype Φ.Ray] [DecidableEq Φ.Ray] (A S : Finset Φ.Ray)
    {δ' : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' < 1 / 4)
    (hα_le : 2 * δ' * ((Finset.univ \ A).card : ℝ) ≤ 1 / 4)
    {η : Fin m → ℝ}
    (hη_bd : ∀ ρ : Φ.Ray, |2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j| ≤ δ' / 2)
    (hη_pos : ∀ ρ ∈ S, 0 < 2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j)
    {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re < 1 + δ' / 4) :
    (∫ x : Fin m → ℝ, toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ))) =
      ∫ x : Fin m → ℝ,
        toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ)) := by
  have hs1_pos : 0 < s.re - 1 := by linarith
  have hα1 : 2 * δ' * ((Finset.univ \ A).card : ℝ) < 1 := by linarith
  have hdiff : ∀ x : Fin m → ℝ, DifferentiableOn ℂ
      (fun z : ℂ ↦ toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ) + z * (η j : ℂ)))
      {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0} := by
    intro x
    let γ : ℝ := min (1 / 2) ((s.re - 1) / (δ' + 1))
    have hγ_pos : 0 < γ := lt_min (by norm_num) (div_pos hs1_pos (by linarith))
    let U : Set ℂ := {z : ℂ | -1 - γ < z.im ∧ z.im < γ}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    have hsub : {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0} ⊆ U := fun z hz ↦
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    refine DifferentiableOn.mono ?_ hsub
    have hre_z : ∀ z : ℂ, ∀ ρ : Φ.Ray,
        (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + z * (η j : ℂ)) ρ).re =
          s.re - z.im * (2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j) := by
      intro z ρ
      have hrew : (fun j : Fin m ↦ (x j : ℂ) + z * (η j : ℂ)) =
          fun j : Fin m ↦ ((x j + z.re * η j : ℝ) : ℂ) +
            ((z.im * η j : ℝ) : ℂ) * Complex.I := by
        funext j
        have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
        conv_lhs => rw [hz]
        push_cast; ring
      rw [hrew, toricRayShift_re_add_im_smul]
      have hsum : ∑ j : Fin m, z.im * η j * rayCoordVec Φ b ρ j =
          z.im * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]; ring
    have hre_U : ∀ z ∈ U, ∀ ρ : Φ.Ray,
        (3 / 4 : ℝ) ≤ (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + z * (η j : ℂ)) ρ).re := by
      intro z hz ρ
      rw [hre_z z ρ]
      have hzim_abs : |z.im| ≤ 3 / 2 := by
        rw [abs_le]
        have hγ_le : γ ≤ 1 / 2 := min_le_left _ _
        constructor <;> linarith [hz.1, hz.2]
      have hprod_le : |z.im * (2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j)| ≤
          3 / 2 * (δ' / 2) := by
        rw [abs_mul]
        exact mul_le_mul hzim_abs (hη_bd ρ) (abs_nonneg _) (by norm_num)
      have hle := (abs_le.mp hprod_le).2
      linarith
    have hS_U : ∀ z ∈ U, ∀ ρ ∈ S,
        toricRayShift Φ b s (fun j ↦ (x j : ℂ) + z * (η j : ℂ)) ρ - 1 ≠ 0 := by
      intro z hz ρ hρ h0
      have hre0 : (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + z * (η j : ℂ)) ρ - 1).re = 0 := by
        rw [h0, Complex.zero_re]
      rw [Complex.sub_re, Complex.one_re, hre_z z ρ] at hre0
      have hval_pos := hη_pos ρ hρ
      have hval_le : 2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j ≤ δ' / 2 :=
        (abs_le.mp (hη_bd ρ)).2
      have hγ_le : γ ≤ (s.re - 1) / (δ' + 1) := min_le_right _ _
      have hpos : 0 < s.re - 1 - z.im * (2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j) := by
        by_cases hzim : z.im ≤ 0
        · nlinarith
        · push Not at hzim
          have h1 : z.im * (2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j) <
              γ * (δ' / 2) := by
            have hlt1 : z.im * (2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j) <
                γ * (2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j) :=
              mul_lt_mul_of_pos_right hz.2 hval_pos
            have hle2 : γ * (2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j) ≤
                γ * (δ' / 2) := mul_le_mul_of_nonneg_left hval_le hγ_pos.le
            linarith
          have h2 : γ * (δ' / 2) ≤ ((s.re - 1) / (δ' + 1)) * (δ' / 2) :=
            mul_le_mul_of_nonneg_right hγ_le (by linarith)
          have h3 : ((s.re - 1) / (δ' + 1)) * (δ' / 2) < s.re - 1 := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < δ' + 1)]
            nlinarith
          linarith
      linarith
    have hg_diff : ∀ j : Fin m,
        DifferentiableOn ℂ (fun z : ℂ ↦ (x j : ℂ) + z * (η j : ℂ)) U := fun j ↦
      (differentiableOn_const _).add (differentiableOn_id.mul (differentiableOn_const _))
    have hshift_diff : ∀ ρ : Φ.Ray,
        DifferentiableOn ℂ
          (fun z : ℂ ↦ toricRayShift Φ b s (fun j ↦ (x j : ℂ) + z * (η j : ℂ)) ρ) U := fun ρ ↦ by
      have heq : (fun z : ℂ ↦ toricRayShift Φ b s (fun j ↦ (x j : ℂ) + z * (η j : ℂ)) ρ) =
          fun z ↦ s + 2 * (Real.pi : ℂ) * Complex.I *
            ∑ j : Fin m, ((x j : ℂ) + z * (η j : ℂ)) * (rayCoordVec Φ b ρ j : ℂ) :=
        funext fun _ ↦ toricRayShift_def Φ b s _ ρ
      rw [heq]
      exact (differentiableOn_const _).add ((differentiableOn_const _).mul
        (DifferentiableOn.fun_sum fun j _ ↦ (hg_diff j).mul (differentiableOn_const _)))
    have hF_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦ toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ) + z * (η j : ℂ))) U :=
      differentiableOn_toricArchimedeanFourier_comp Φ b (differentiableOn_const s) hg_diff
        fun z hz ρ h0 ↦ by have := hre_U z hz ρ; rw [h0, Complex.zero_re] at this; linarith
    have hE_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦
          toricRegEulerProduct Φ (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + z * (η j : ℂ)))) U :=
      differentiableOn_toricRegEulerProduct_comp Φ hcomp.nonempty_cones hU_open hshift_diff hre_U
    have hP_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦ ∏ ρ ∈ S,
          (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + z * (η j : ℂ)) ρ - 1)⁻¹) U :=
      differentiableOn_finset_prod' fun ρ hρ ↦
        DifferentiableOn.inv ((hshift_diff ρ).sub (differentiableOn_const 1))
          fun z hz ↦ hS_U z hz ρ hρ
    have hZ_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦ ∏ ρ ∈ Finset.univ \ A,
          RiemannZeta.zetaReg (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + z * (η j : ℂ)) ρ)) U :=
      differentiableOn_finset_prod' fun ρ _ ↦
        RiemannZeta.differentiable_zetaReg.differentiableOn.comp (hshift_diff ρ) (mapsTo_univ _ _)
    exact ((hF_diff.mul hE_diff).mul hP_diff).mul hZ_diff
  obtain ⟨M, hM_int, hM_bd⟩ := exists_integrable_dom_toricPartIntegrand
    Φ hreg hcomp hm b A S hδ'0 hδ'1 hα1 (norm_nonneg s) hs1_pos
  have hint₀ : Integrable (fun x : Fin m → ℝ ↦
      toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ))) := by
    have hrew : (fun x : Fin m → ℝ ↦ toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ))) =
        fun x ↦ toricPartIntegrand Φ b A S s
          (fun j ↦ (x j : ℂ) + ((0 : Fin m → ℝ) j : ℂ) * Complex.I) := by
      funext x; simp
    rw [hrew]
    refine hM_int.mono' ?_ (Filter.Eventually.of_forall fun x ↦ hM_bd s x 0 le_rfl ?_ ?_)
    · exact (continuous_toricPartIntegrand_shift Φ hcomp b A S s 0
        (fun ρ ↦ by simp [toricRayShift_def]; linarith)
        (fun ρ _ ↦ by simp [toricRayShift_def]; linarith)).aestronglyMeasurable
    · intro ρ
      simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, toricRayShift_re_ofReal]
      constructor <;> linarith
    · intro ρ _
      simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, Complex.sub_re,
        Complex.one_re, toricRayShift_re_ofReal]
      exact le_rfl
  have hint₁ : Integrable (fun x : Fin m → ℝ ↦
      toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ))) := by
    have hrew : (fun x : Fin m → ℝ ↦
          toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ))) =
        fun x ↦ toricPartIntegrand Φ b A S s
          (fun j ↦ (x j : ℂ) + (((-η) j : ℝ) : ℂ) * Complex.I) := by
      funext x; congr 1; funext j; simp only [Pi.neg_apply, Complex.ofReal_neg]; ring
    rw [hrew]
    have hre_neg : ∀ (x : Fin m → ℝ) (ρ : Φ.Ray),
        (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (((-η) j : ℝ) : ℂ) * Complex.I) ρ).re =
          s.re + 2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j := by
      intro x ρ
      rw [toricRayShift_re_add_im_smul]
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add]
    refine hM_int.mono' ?_ (Filter.Eventually.of_forall fun x ↦ hM_bd s x (-η) le_rfl ?_ ?_)
    · refine (continuous_toricPartIntegrand_shift Φ hcomp b A S s (-η) ?_ ?_).aestronglyMeasurable
      · intro ρ
        have h0 := hre_neg 0 ρ
        simp only [Pi.zero_apply, Complex.ofReal_zero] at h0
        rw [h0]; have := abs_le.mp (hη_bd ρ); linarith
      · intro ρ hρ
        have h0 := hre_neg 0 ρ
        simp only [Pi.zero_apply, Complex.ofReal_zero] at h0
        rw [Complex.sub_re, Complex.one_re, h0]
        linarith [hη_pos ρ hρ]
    · intro ρ
      rw [hre_neg x ρ]
      have := abs_le.mp (hη_bd ρ)
      constructor <;> linarith
    · intro ρ hρ
      rw [Complex.sub_re, Complex.one_re, hre_neg x ρ]
      linarith [hη_pos ρ hρ]
  -- Pointwise polynomial decay bound on the strip v ∈ [-1, 0]
  obtain ⟨C_F, hCF_pos, hF_sq⟩ := exists_norm_toricArchimedeanFourier_le_inv_one_add_sum_sq
    Φ hreg hcomp b (c₀ := 3 / 4) (by norm_num) (norm_nonneg s)
  obtain ⟨M_E, hME_pos, hE_bd⟩ := exists_bound_toricRegEulerProduct Φ hcomp.nonempty_cones
  obtain ⟨C_Z, hCZ_pos, hZ_bd⟩ := norm_prod_zetaReg_le Φ b hδ'0 hδ'1 (norm_nonneg s) A
  let C_strip : ℝ := C_F * M_E * ((s.re - 1)⁻¹) ^ S.card * C_Z
  refine integral_shift_imag_pi_of_decay η (C := C_strip) (α := 7 / 8) (by norm_num)
    hdiff hint₀ hint₁ fun x v hv ↦ ?_
  let y : Fin m → ℝ := fun j ↦ v * η j
  have hrew_t : (fun j : Fin m ↦ (x j : ℂ) + (v : ℂ) * Complex.I * (η j : ℂ)) =
      fun j : Fin m ↦ (x j : ℂ) + (y j : ℂ) * Complex.I := by
    funext j; dsimp only [y]; push_cast; ring
  rw [hrew_t]
  have hre_v : ∀ ρ : Φ.Ray,
      (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ).re =
        s.re + (-v) * (2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j) := by
    intro ρ
    rw [toricRayShift_re_add_im_smul]
    have hsum : ∑ j : Fin m, y j * rayCoordVec Φ b ρ j =
        v * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j := by
      dsimp only [y]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring
  have hre_strip : ∀ ρ : Φ.Ray,
      1 - δ' ≤ (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ).re ∧
      (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ).re ≤ 2 := by
    intro ρ
    rw [hre_v ρ]
    have hv1 : 0 ≤ -v := by linarith [hv.2]
    have hv2 : -v ≤ 1 := by linarith [hv.1]
    have hterm : |(-v) * (2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j)| ≤ δ' / 2 := by
      rw [abs_mul, abs_of_nonneg hv1]
      have h1 := mul_le_mul hv2 (hη_bd ρ) (abs_nonneg _) (by norm_num)
      linarith
    have hterm' := abs_le.mp hterm
    constructor <;> linarith
  have hre34 : ∀ ρ : Φ.Ray,
      (3 / 4 : ℝ) ≤ (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ).re :=
    fun ρ ↦ by linarith [(hre_strip ρ).1]
  have hP1 : ‖∏ ρ ∈ S, (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ - 1)⁻¹‖ ≤
      ((s.re - 1)⁻¹) ^ S.card := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _ρ ∈ S, (s.re - 1)⁻¹ := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ρ hρ ↦ ?_
            rw [norm_inv]
            refine inv_anti₀ hs1_pos ?_
            refine le_trans ?_ (Complex.re_le_norm _)
            rw [Complex.sub_re, Complex.one_re, hre_v ρ]
            have : 0 ≤ (-v) * (2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j) :=
              mul_nonneg (by linarith [hv.2]) (hη_pos ρ hρ).le
            linarith
      _ = ((s.re - 1)⁻¹) ^ S.card := Finset.prod_const _
  have hF1 := hF_sq s x y le_rfl hre34
  have hE1 := hE_bd _ hre34
  have hZ1 := hZ_bd s x y le_rfl hre_strip
  dsimp only [toricPartIntegrand]
  rw [norm_mul, norm_mul, norm_mul]
  have hX_ge1 : 1 ≤ 1 + ∑ j : Fin m, |x j| := by
    have : 0 ≤ ∑ j : Fin m, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hX_pos : 0 < 1 + ∑ j : Fin m, |x j| := by linarith
  have hSq_pos : 0 < 1 + ∑ j : Fin m, (x j) ^ 2 := by
    have : 0 ≤ ∑ j : Fin m, (x j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hrpow_cmp : (1 + ∑ j : Fin m, |x j|) ^ (2 * δ' * ((Finset.univ \ A).card : ℝ)) /
      (1 + ∑ j : Fin m, |x j|) ^ 2 ≤ 1 / (1 + ∑ j : Fin m, (x j) ^ 2) ^ (7 / 8 : ℝ) := by
    have hnum : (1 + ∑ j : Fin m, |x j|) ^ (2 * δ' * ((Finset.univ \ A).card : ℝ)) ≤
        (1 + ∑ j : Fin m, |x j|) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 hα_le
    have hdiv1 : (1 + ∑ j : Fin m, |x j|) ^ (1 / 4 : ℝ) / (1 + ∑ j : Fin m, |x j|) ^ 2 =
        1 / (1 + ∑ j : Fin m, |x j|) ^ (7 / 4 : ℝ) := by
      have hsq : (1 + ∑ j : Fin m, |x j|) ^ (2 : ℕ) = (1 + ∑ j : Fin m, |x j|) ^ (2 : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      rw [hsq, ← Real.rpow_sub hX_pos]
      rw [show (1 : ℝ) / (1 + ∑ j : Fin m, |x j|) ^ (7 / 4 : ℝ) =
        (1 + ∑ j : Fin m, |x j|) ^ (-(7 / 4 : ℝ)) by
          rw [Real.rpow_neg hX_pos.le, one_div]]
      congr 1; norm_num
    have hden : (1 + ∑ j : Fin m, (x j) ^ 2) ^ (7 / 8 : ℝ) ≤
        (1 + ∑ j : Fin m, |x j|) ^ (7 / 4 : ℝ) := by
      calc
        _ ≤ ((1 + ∑ j : Fin m, |x j|) ^ 2) ^ (7 / 8 : ℝ) :=
              Real.rpow_le_rpow hSq_pos.le (one_add_sum_sq_le_sq_one_add_sum_abs x) (by norm_num)
        _ = (1 + ∑ j : Fin m, |x j|) ^ ((2 : ℝ) * (7 / 8 : ℝ)) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hX_pos.le]; norm_num
        _ = (1 + ∑ j : Fin m, |x j|) ^ (7 / 4 : ℝ) := by norm_num
    calc
      (1 + ∑ j : Fin m, |x j|) ^ (2 * δ' * ((Finset.univ \ A).card : ℝ)) /
          (1 + ∑ j : Fin m, |x j|) ^ 2
        ≤ (1 + ∑ j : Fin m, |x j|) ^ (1 / 4 : ℝ) / (1 + ∑ j : Fin m, |x j|) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (1 + ∑ j : Fin m, |x j|) ^ (7 / 4 : ℝ) := hdiv1
      _ ≤ 1 / (1 + ∑ j : Fin m, (x j) ^ 2) ^ (7 / 8 : ℝ) :=
            one_div_le_one_div_of_le (Real.rpow_pos_of_pos hSq_pos _) hden
  calc
    ‖toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖ *
        ‖toricRegEulerProduct Φ
          (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I))‖ *
        ‖∏ ρ ∈ S,
          (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ - 1)⁻¹‖ *
        ‖∏ ρ ∈ Finset.univ \ A,
          RiemannZeta.zetaReg (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ)‖
      ≤ (C_F / (1 + ∑ j : Fin m, |x j|) ^ 2) * M_E * ((s.re - 1)⁻¹) ^ S.card *
          (C_Z * (1 + ∑ j : Fin m, |x j|) ^ (2 * δ' * ((Finset.univ \ A).card : ℝ))) := by
            gcongr
    _ = C_strip * ((1 + ∑ j : Fin m, |x j|) ^ (2 * δ' * ((Finset.univ \ A).card : ℝ)) /
          (1 + ∑ j : Fin m, |x j|) ^ 2) := by
            dsimp only [C_strip]; ring
    _ ≤ C_strip * (1 / (1 + ∑ j : Fin m, (x j) ^ 2) ^ (7 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_cmp (by dsimp only [C_strip]; positivity)
    _ = C_strip / (1 + ∑ j : Fin m, (x j) ^ 2) ^ (7 / 8 : ℝ) := by ring

private lemma analyticOnNhd_shifted_toricPartIntegrand
    (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N)
    [Fintype Φ.Ray] [DecidableEq Φ.Ray] (A S : Finset Φ.Ray)
    {δ' δ ε_S : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' < 1 / 4)
    (hα1 : 2 * δ' * ((Finset.univ \ A).card : ℝ) < 1)
    (hδ_le : δ ≤ δ' / 4) (hεS_pos : 0 < ε_S) (hδ_ε : δ ≤ ε_S / 2)
    {η : Fin m → ℝ}
    (hη_bd : ∀ ρ : Φ.Ray, |2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j| ≤ δ' / 2)
    (hη_pos : ∀ ρ ∈ S, ε_S ≤ 2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∫ x : Fin m → ℝ,
        toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ)))
      {s : ℂ | 1 - δ < s.re ∧ s.re < 1 + δ} := by
  let Ω : Set ℂ := {s : ℂ | 1 - δ < s.re ∧ s.re < 1 + δ}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hrew : ∀ (s : ℂ) (x : Fin m → ℝ),
      (fun j : Fin m ↦ (x j : ℂ) - Complex.I * (η j : ℂ)) =
        fun j : Fin m ↦ (x j : ℂ) + (((-η) j : ℝ) : ℂ) * Complex.I := fun _ _ ↦ by
    funext j; simp only [Pi.neg_apply, Complex.ofReal_neg]; ring
  have hre_eval : ∀ (s : ℂ) (x : Fin m → ℝ) (ρ : Φ.Ray),
      (toricRayShift Φ b s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ)) ρ).re =
        s.re + 2 * Real.pi * ∑ j : Fin m, η j * rayCoordVec Φ b ρ j := by
    intro s x ρ
    rw [hrew s x, toricRayShift_re_add_im_smul]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add]
  have hre_Ω : ∀ s ∈ Ω, ∀ (x : Fin m → ℝ) (ρ : Φ.Ray),
      1 - δ' ≤ (toricRayShift Φ b s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ)) ρ).re ∧
      (toricRayShift Φ b s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ)) ρ).re ≤ 2 := by
    intro s hs x ρ
    rw [hre_eval s x ρ]
    have := abs_le.mp (hη_bd ρ)
    constructor <;> linarith [hs.1, hs.2]
  have hS_Ω : ∀ s ∈ Ω, ∀ (x : Fin m → ℝ) (ρ : Φ.Ray), ρ ∈ S →
      ε_S / 2 ≤ (toricRayShift Φ b s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ)) ρ - 1).re := by
    intro s hs x ρ hρ
    rw [Complex.sub_re, Complex.one_re, hre_eval s x ρ]
    linarith [hs.1, hη_pos ρ hρ]
  refine analyticOnNhd_integral_of_dominated hΩ_open ?_ ?_ ?_
  · intro s hs
    have hfun : (fun x : Fin m → ℝ ↦
          toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ))) =
        fun x ↦ toricPartIntegrand Φ b A S s
          (fun j ↦ (x j : ℂ) + (((-η) j : ℝ) : ℂ) * Complex.I) :=
      funext fun x ↦ by rw [hrew s x]
    rw [hfun]
    refine (continuous_toricPartIntegrand_shift Φ hcomp b A S s (-η) ?_ ?_).aestronglyMeasurable
    · intro ρ
      have h1 := (hre_Ω s hs 0 ρ).1
      rw [hrew s 0] at h1
      simp only [Pi.zero_apply, Complex.ofReal_zero] at h1
      linarith
    · intro ρ hρ
      have h1 := hS_Ω s hs 0 ρ hρ
      rw [hrew s 0] at h1
      simp only [Pi.zero_apply, Complex.ofReal_zero] at h1
      linarith
  · intro x
    have hshift_diff : ∀ ρ : Φ.Ray, DifferentiableOn ℂ
        (fun s : ℂ ↦ toricRayShift Φ b s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ)) ρ) Ω := by
      intro ρ
      have heq : (fun s : ℂ ↦
            toricRayShift Φ b s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ)) ρ) =
          fun s ↦ s + 2 * (Real.pi : ℂ) * Complex.I *
            ∑ j : Fin m, ((x j : ℂ) - Complex.I * (η j : ℂ)) * (rayCoordVec Φ b ρ j : ℂ) :=
        funext fun _ ↦ toricRayShift_def Φ b _ _ ρ
      rw [heq]
      exact differentiableOn_id.add (differentiableOn_const _)
    have hF_diff : DifferentiableOn ℂ
        (fun s : ℂ ↦ toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ)))
        Ω :=
      differentiableOn_toricArchimedeanFourier_comp Φ b differentiableOn_id
        (fun _ ↦ differentiableOn_const _) fun s hs ρ h0 ↦ by
          have := (hre_Ω s hs x ρ).1; rw [h0, Complex.zero_re] at this; linarith
    have hE_diff : DifferentiableOn ℂ
        (fun s : ℂ ↦ toricRegEulerProduct Φ
          (toricRayShift Φ b s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ)))) Ω :=
      differentiableOn_toricRegEulerProduct_comp Φ hcomp.nonempty_cones hΩ_open hshift_diff
        fun s hs ρ ↦ by linarith [(hre_Ω s hs x ρ).1]
    have hP_diff : DifferentiableOn ℂ
        (fun s : ℂ ↦ ∏ ρ ∈ S,
          (toricRayShift Φ b s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ)) ρ - 1)⁻¹) Ω :=
      differentiableOn_finset_prod' fun ρ hρ ↦
        DifferentiableOn.inv ((hshift_diff ρ).sub (differentiableOn_const 1)) fun s hs h0 ↦ by
          have := hS_Ω s hs x ρ hρ; rw [h0, Complex.zero_re] at this; linarith
    have hZ_diff : DifferentiableOn ℂ
        (fun s : ℂ ↦ ∏ ρ ∈ Finset.univ \ A,
          RiemannZeta.zetaReg (toricRayShift Φ b s (fun j ↦ (x j : ℂ) - Complex.I * (η j : ℂ)) ρ))
        Ω :=
      differentiableOn_finset_prod' fun ρ _ ↦
        RiemannZeta.differentiable_zetaReg.differentiableOn.comp (hshift_diff ρ) (mapsTo_univ _ _)
    exact ((hF_diff.mul hE_diff).mul hP_diff).mul hZ_diff
  · intro s₀ hs₀
    obtain ⟨r₀, hr₀_pos, hball⟩ := Metric.isOpen_iff.mp hΩ_open s₀ hs₀
    let r₁ : ℝ := r₀ / 2
    have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
    have hsub : closedBall s₀ r₁ ⊆ Ω :=
      (closedBall_subset_ball (by dsimp only [r₁]; linarith)).trans hball
    let R_s : ℝ := ‖s₀‖ + r₁
    have hR_nn : 0 ≤ R_s := by dsimp only [R_s]; positivity
    obtain ⟨M, hM_int, hM_bd⟩ := exists_integrable_dom_toricPartIntegrand
      Φ hreg hcomp hm b A S hδ'0 hδ'1 hα1 hR_nn (half_pos hεS_pos)
    refine ⟨r₁, hr₁_pos, M, hsub, hM_int, fun s hs x ↦ ?_⟩
    have hsΩ : s ∈ Ω := hsub hs
    have hs_norm : ‖s‖ ≤ R_s := by
      have hdist : ‖s - s₀‖ ≤ r₁ := by simpa [mem_closedBall, dist_eq_norm] using hs
      have htri : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by simpa using norm_add_le (s - s₀) s₀
      dsimp only [R_s]; linarith
    rw [hrew s x]
    refine hM_bd s x (-η) hs_norm ?_ ?_
    · intro ρ; rw [← hrew s x]; exact hre_Ω s hsΩ x ρ
    · intro ρ hρ; rw [← hrew s x]; exact hS_Ω s hsΩ x ρ hρ

/-! ### Section 3: Meromorphic Continuation of the Toric Height Zeta Function -/

/-- **Meromorphic continuation of the toric height zeta function**: for every regular complete
finite fan `Φ` in an integral lattice of positive rank `m ≥ 1`, there exist `δ > 0` and a function
`G₀ : ℂ → ℂ` analytic on `{s : ℂ | 1 - δ < s.re ∧ s.re < 1 + δ}` such that
`toricHeightZeta Φ hreg hcomp s = G₀ s / (s - 1) ^ r` for all `1 < s.re < 1 + δ`, where
`r = Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup)` is the rational Picard rank of `Φ`. -/
theorem toricHeightZeta_meromorphic_continuation
    (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N) :
    ∃ (δ : ℝ) (G₀ : ℂ → ℂ),
      0 < δ ∧
      AnalyticOnNhd ℂ G₀ {s : ℂ | 1 - δ < s.re ∧ s.re < 1 + δ} ∧
      ∀ s : ℂ, 1 < s.re → s.re < 1 + δ →
        toricHeightZeta Φ hreg hcomp s =
          G₀ s / (s - 1) ^ (Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup)) := by
  classical
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  set r : ℕ := Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup)
  let δ' : ℝ := 1 / (8 * ((Fintype.card Φ.Ray : ℝ) + 1))
  have hδ'0 : 0 < δ' := by dsimp only [δ']; positivity
  have hδ'1 : δ' < 1 / 4 := by
    dsimp only [δ']
    have hc : (0 : ℝ) ≤ (Fintype.card Φ.Ray : ℝ) := Nat.cast_nonneg _
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hα_le : ∀ A : Finset Φ.Ray,
      2 * δ' * ((Finset.univ \ A).card : ℝ) ≤ 1 / 4 := fun A ↦ by
    have hcard_le : ((Finset.univ \ A).card : ℝ) ≤ (Fintype.card Φ.Ray : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (Finset.univ \ A))
    dsimp only [δ']
    have hden_pos : (0 : ℝ) < 8 * ((Fintype.card Φ.Ray : ℝ) + 1) := by positivity
    calc
      2 * (1 / (8 * ((Fintype.card Φ.Ray : ℝ) + 1))) * ((Finset.univ \ A).card : ℝ)
        ≤ 2 * (1 / (8 * ((Fintype.card Φ.Ray : ℝ) + 1))) * (Fintype.card Φ.Ray : ℝ) := by
            gcongr
      _ ≤ 1 / 4 := by
            rw [show 2 * (1 / (8 * ((Fintype.card Φ.Ray : ℝ) + 1))) * (Fintype.card Φ.Ray : ℝ) =
              (2 * (Fintype.card Φ.Ray : ℝ)) / (8 * ((Fintype.card Φ.Ray : ℝ) + 1)) by ring]
            rw [div_le_div_iff₀ hden_pos (by norm_num)]
            linarith
  obtain ⟨η, ε, hε_pos, hη_bd, hη_pos⟩ := exists_pointed_shift_dir Φ b hδ'0
  let ε_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ε
  have hεmin_pos : 0 < ε_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun S _ ↦ hε_pos S
  have hεmin_le : ∀ S : Finset Φ.Ray, ε_min ≤ ε S := fun S ↦
    Finset.inf'_le ε (Finset.mem_univ S)
  let δ : ℝ := min (δ' / 4) (ε_min / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (half_pos hεmin_pos)
  have hδ_le_δ' : δ ≤ δ' / 4 := min_le_left _ _
  have hδ_le_ε : ∀ S : Finset Φ.Ray, δ ≤ ε S / 2 := fun S ↦
    (min_le_right _ _).trans (by linarith [hεmin_le S])
  choose α hα_supp _ hα_eq using fun A : Finset Φ.Ray ↦
    exists_pointed_partial_fraction (rayCoordVec Φ b) A
  let I : Finset Φ.Ray → Finset Φ.Ray → ℂ → ℂ := fun A S s ↦
    ∫ x : Fin m → ℝ,
      toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ) - Complex.I * (η S j : ℂ))
  let G₀ : ℂ → ℂ := fun s ↦
    ∑ A : Finset Φ.Ray, ∑ S ∈ A.powerset,
      if α A S ≠ 0 then
        (α A S : ℂ) * (s - 1) ^ (r - (A.card - S.card)) * I A S s
      else 0
  let Ω : Set ℂ := {s : ℂ | 1 - δ < s.re ∧ s.re < 1 + δ}
  refine ⟨δ, G₀, hδ_pos, ?_, ?_⟩
  · -- Analyticity of `G₀` on `Ω`
    refine analyticOnNhd_finset_sum' fun A _ ↦ analyticOnNhd_finset_sum' fun S _ ↦ ?_
    by_cases hα0 : α A S ≠ 0
    · simp only [ite_eq_left hα0]
      have hI_anal : AnalyticOnNhd ℂ (I A S) Ω :=
        analyticOnNhd_shifted_toricPartIntegrand Φ hreg hcomp hm b A S hδ'0 hδ'1
          (by linarith [hα_le A]) hδ_le_δ' (hε_pos S) (hδ_le_ε S) (hη_bd S)
          (hη_pos S (hα_supp A S hα0).2.1)
      have hpoly : AnalyticOnNhd ℂ
          (fun s : ℂ ↦ (α A S : ℂ) * (s - 1) ^ (r - (A.card - S.card))) Ω :=
        analyticOnNhd_const.mul ((analyticOnNhd_id.sub analyticOnNhd_const).pow _)
      exact hpoly.mul hI_anal
    · simp only [ite_eq_right hα0]
      exact analyticOnNhd_const
  · -- Identity `toricHeightZeta Φ hreg hcomp s = G₀ s / (s - 1) ^ r` for `1 < s.re < 1 + δ`
    intro s hs1 hs2
    have hs1_pos : 0 < s.re - 1 := by linarith
    have hs1_ne : s - 1 ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    have hs_ne_one : s ≠ 1 := sub_ne_zero.mp hs1_ne
    rw [eq_div_iff (pow_ne_zero r hs1_ne), toricHeightZeta_eq_integral Φ hreg hcomp hm b hs1]
    -- Expand the integrand pointwise via `riemannZeta_eq_inv_add_reg` and partial fractions
    have hintegrand : ∀ x : Fin m → ℝ,
        toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ)) *
          toricRegEulerProduct Φ (toricRayShift Φ b s (fun j ↦ (x j : ℂ))) *
          (∏ᶠ ρ : Φ.Ray, riemannZeta (toricRayShift Φ b s (fun j ↦ (x j : ℂ)) ρ)) =
        ∑ A : Finset Φ.Ray, ∑ S ∈ A.powerset,
          if α A S ≠ 0 then
            ((α A S : ℂ) * (s - 1) ^ (-(A.card - S.card : ℤ))) *
              toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ))
          else 0 := by
      intro x
      let t : Fin m → ℂ := fun j ↦ (x j : ℂ)
      have hz_ne1 : ∀ ρ : Φ.Ray, toricRayShift Φ b s t ρ ≠ 1 := fun ρ h1 ↦ by
        have := congrArg Complex.re h1
        rw [toricRayShift_re_ofReal, Complex.one_re] at this; linarith
      have hz_sub_ne : ∀ ρ : Φ.Ray,
          (s - 1) + 2 * (Real.pi : ℂ) * Complex.I *
            ∑ j : Fin m, t j * (rayCoordVec Φ b ρ j : ℂ) ≠ 0 := fun ρ ↦ by
        rw [← toricRayShift_sub_one]; exact sub_ne_zero.mpr (hz_ne1 ρ)
      have hzeta_prod : (∏ᶠ ρ : Φ.Ray, riemannZeta (toricRayShift Φ b s t ρ)) =
          ∑ A : Finset Φ.Ray,
            (∏ ρ ∈ A, (toricRayShift Φ b s t ρ - 1)⁻¹) *
              (∏ ρ ∈ Finset.univ \ A, RiemannZeta.zetaReg (toricRayShift Φ b s t ρ)) := by
        rw [finprod_eq_prod_of_fintype]
        have hsplit : (∏ ρ : Φ.Ray, riemannZeta (toricRayShift Φ b s t ρ)) =
            ∏ ρ : Φ.Ray, ((toricRayShift Φ b s t ρ - 1)⁻¹ +
              RiemannZeta.zetaReg (toricRayShift Φ b s t ρ)) :=
          Finset.prod_congr rfl fun ρ _ ↦ riemannZeta_eq_inv_add_reg (hz_ne1 ρ)
        rw [hsplit, Finset.prod_add]
        rfl
      rw [hzeta_prod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      have hpf : (∏ ρ ∈ A, (toricRayShift Φ b s t ρ - 1)⁻¹) =
          ∑ S ∈ A.powerset, (α A S : ℂ) * (s - 1) ^ (-(A.card - S.card : ℤ)) *
            ∏ ρ ∈ S, (toricRayShift Φ b s t ρ - 1)⁻¹ := by
        simp_rw [toricRayShift_sub_one]
        exact hα_eq A s hs_ne_one t fun ρ _ ↦ hz_sub_ne ρ
      rw [hpf, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hα0 : α A S ≠ 0
      · rw [ite_eq_left hα0]; dsimp only [toricPartIntegrand, t]; ring
      · rw [ite_eq_right hα0]; push Not at hα0; simp [hα0]
    simp_rw [hintegrand]
    -- Integrability of each nonzero `(A, S)` summand on `ℝ^m`
    have hterm_int : ∀ (A S : Finset Φ.Ray),
        Integrable (fun x : Fin m → ℝ ↦
          if α A S ≠ 0 then
            ((α A S : ℂ) * (s - 1) ^ (-(A.card - S.card : ℤ))) *
              toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ))
          else 0) := by
      intro A S
      by_cases hα0 : α A S ≠ 0
      · simp only [ite_eq_left hα0]
        obtain ⟨M, hM_int, hM_bd⟩ := exists_integrable_dom_toricPartIntegrand
          Φ hreg hcomp hm b A S hδ'0 hδ'1 (by linarith [hα_le A]) (norm_nonneg s) hs1_pos
        have hK_int : Integrable (fun x : Fin m → ℝ ↦
            toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ))) := by
          have hrew : (fun x : Fin m → ℝ ↦ toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ))) =
              fun x ↦ toricPartIntegrand Φ b A S s
                (fun j ↦ (x j : ℂ) + ((0 : Fin m → ℝ) j : ℂ) * Complex.I) := by
            funext x; simp
          rw [hrew]
          refine hM_int.mono' ?_ (Filter.Eventually.of_forall fun x ↦ hM_bd s x 0 le_rfl ?_ ?_)
          · exact (continuous_toricPartIntegrand_shift Φ hcomp b A S s 0
              (fun ρ ↦ by simp [toricRayShift_def]; linarith)
              (fun ρ _ ↦ by simp [toricRayShift_def]; linarith)).aestronglyMeasurable
          · intro ρ
            simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero,
              toricRayShift_re_ofReal]
            constructor <;> linarith
          · intro ρ _
            simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, Complex.sub_re,
              Complex.one_re, toricRayShift_re_ofReal]
            exact le_rfl
        exact hK_int.const_mul _
      · simp only [ite_eq_right hα0]; exact integrable_zero _ _ _
    rw [integral_finset_sum' _ fun A _ ↦
        integrable_finset_sum' _ fun S _ ↦ hterm_int A S]
    simp_rw [integral_finset_sum' _ fun S _ ↦ hterm_int _ S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hα0 : α A S ≠ 0
    · simp only [ite_eq_left hα0, MeasureTheory.integral_const_mul]
      have hsupp := hα_supp A S hα0
      have hshift := integral_toricPartIntegrand_eq_shifted Φ hreg hcomp hm b A S hδ'0 hδ'1
        (hα_le A) (hη_bd S) (fun ρ hρ ↦ lt_of_lt_of_le (hε_pos S) (hη_pos S hsupp.2.1 ρ hρ))
        hs1 (by linarith)
      rw [hshift]
      have hcard_le_A : S.card ≤ A.card := Finset.card_le_card hsupp.1
      have hk_le_r : A.card - S.card ≤ r := card_sub_card_le_picardRank Φ hreg hcomp b hsupp.2.2
      have hpow : (s - 1) ^ (-(A.card - S.card : ℤ)) * (s - 1) ^ r =
          (s - 1) ^ (r - (A.card - S.card)) := by
        rw [← zpow_natCast (s - 1) r, ← zpow_add₀ hs1_ne, ← zpow_natCast (s - 1)]
        congr 1
        omega
      dsimp only [I]
      calc
        ((α A S : ℂ) * (s - 1) ^ (-(A.card - S.card : ℤ))) *
            (∫ x : Fin m → ℝ,
              toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ) - Complex.I * (η S j : ℂ))) *
            (s - 1) ^ r
          = (α A S : ℂ) * ((s - 1) ^ (-(A.card - S.card : ℤ)) * (s - 1) ^ r) *
              (∫ x : Fin m → ℝ,
                toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ) - Complex.I * (η S j : ℂ))) := by
              ring
        _ = (α A S : ℂ) * (s - 1) ^ (r - (A.card - S.card)) *
              (∫ x : Fin m → ℝ,
                toricPartIntegrand Φ b A S s (fun j ↦ (x j : ℂ) - Complex.I * (η S j : ℂ))) := by
              rw [hpow]
    · simp [hα0]

/-! ### Section 4: Batyrev–Tschinkel Manin Asymptotic for the Universal Torsor Count -/

/-- **Batyrev–Tschinkel Manin asymptotic for the universal torsor counting function**: for every
regular complete finite fan `Φ` in an integral lattice of positive rank `m ≥ 1`, there exists a
strictly positive real constant `Θ₀ > 0` such that
`(toricTorsorCount Φ hreg hcomp B : ℝ) / (B * (Real.log B) ^ (r - 1)) → Θ₀ / (r - 1)!`
as `B → +∞`, where `r = Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup)`. -/
theorem exists_tendsto_toricTorsorCount
    (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N) :
    ∃ Θ₀ : ℝ, 0 < Θ₀ ∧
      Filter.Tendsto (fun B : ℝ ↦
        (toricTorsorCount Φ hreg hcomp B : ℝ) /
          (B * (Real.log B) ^ (Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) - 1)))
        Filter.atTop
        (nhds (Θ₀ / (((Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup) - 1).factorial : ℕ) : ℝ))) := by
  set r : ℕ := Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricPicardGroup)
  have hr_pos : 1 ≤ r := one_le_picardRank_of_isRegular_isComplete Φ hreg hcomp hm b
  obtain ⟨δ, G₀, hδ_pos, hG₀_anal, hG₀_eq⟩ :=
    toricHeightZeta_meromorphic_continuation Φ hreg hcomp hm b
  let δ₁ : ℝ := min δ (1 / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos (by norm_num)
  have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
  let G : ℂ → ℂ := fun s ↦ G₀ s / s
  have hG_anal : AnalyticOnNhd ℂ G {s : ℂ | 1 ≤ s.re ∧ s.re < 1 + δ₁} := fun s hs ↦ by
    have hs_mem : s ∈ {w : ℂ | 1 - δ < w.re ∧ w.re < 1 + δ} :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs_ne : s ≠ 0 := fun h0 ↦ by
      have h1 : (1 : ℝ) ≤ s.re := hs.1
      rw [h0, Complex.zero_re] at h1; linarith
    exact (hG₀_anal s hs_mem).div analyticAt_id hs_ne
  let S : ℝ → ℝ := fun T ↦ (toricTorsorCount Φ hreg hcomp (Real.exp T) : ℝ)
  have hS_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ S x := fun _ _ ↦ Nat.cast_nonneg _
  have hS_mono : MonotoneOn S (Set.Ici 0) := fun x _ y _ hxy ↦
    Nat.cast_le.mpr (monotone_toricTorsorCount Φ hreg hcomp (Real.exp_le_exp.mpr hxy))
  have hS_int : ∀ σ ∈ Set.Ioo (1 : ℝ) (1 + δ₁),
      IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Set.Ioi 0) := fun σ hσ ↦
    integrableOn_exp_neg_mul_toricTorsorCount Φ hreg hcomp hσ.1
  have hl_gt : (-1 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hl1_eq : (((r - 1 : ℕ) : ℝ) + 1 : ℝ) = (r : ℝ) := by
    rw [Nat.cast_sub hr_pos, Nat.cast_one]; ring
  have hG_eq : ∀ s : ℂ, 1 < s.re → s.re < 1 + δ₁ →
      (∫ x : ℝ in Set.Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) =
        G s / (s - (1 : ℝ)) ^ (((((r - 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ)) := by
    intro s hs1 hs2
    rw [laplace_toricTorsorCount_eq Φ hreg hcomp hs1,
      hG₀_eq s hs1 (by linarith [hδ₁_le_δ]), hl1_eq, Complex.ofReal_natCast,
      Complex.cpow_natCast, Complex.ofReal_one]
    dsimp only [G]
    exact div_right_comm (G₀ s) ((s - 1) ^ r) s
  have htend_T := LaplaceTransform.ikehara_delange_monotoneOn
    (S := S) (a := 1) (l := ((r - 1 : ℕ) : ℝ)) (δ := δ₁) (G := G)
    zero_lt_one hl_gt hδ₁_pos hS_nn hS_mono hS_int hG_anal hG_eq
  rw [Real.Gamma_nat_eq_factorial (r - 1), Complex.ofReal_one] at htend_T
  have htend_B : Filter.Tendsto (fun B : ℝ ↦
      (toricTorsorCount Φ hreg hcomp B : ℝ) / (B * (Real.log B) ^ (r - 1)))
      Filter.atTop
      (nhds ((G 1).re / (((r - 1).factorial : ℕ) : ℝ))) := by
    refine (htend_T.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with B hB
    have hB_pos : 0 < B := by linarith
    dsimp only [Function.comp_def, S]
    rw [one_mul, Real.exp_log hB_pos, Real.rpow_natCast, mul_comm ((Real.log B) ^ (r - 1)) B]
  -- Deduce strict positivity `(G 1).re > 0` from the elementary lower bound
  obtain ⟨c, hc_pos, hlb⟩ := exists_lower_bound_toricTorsorCount Φ hreg hcomp hm b
  have hge_c : c ≤ (G 1).re / (((r - 1).factorial : ℕ) : ℝ) := by
    refine ge_of_tendsto htend_B ?_
    filter_upwards [hlb, Filter.eventually_gt_atTop (Real.exp 1)] with B hB_lb hB_exp
    have hB_pos : 0 < B := lt_trans (Real.exp_pos 1) hB_exp
    have hlog_pos : 0 < Real.log B := by
      have := Real.log_lt_log (Real.exp_pos 1) hB_exp
      rw [Real.log_exp] at this; linarith
    have hden_pos : 0 < B * (Real.log B) ^ (r - 1) := by positivity
    rw [le_div_iff₀ hden_pos]
    simpa [mul_assoc] using hB_lb
  have hG1_pos : 0 < (G 1).re := by
    have hfac_pos : (0 : ℝ) < (((r - 1).factorial : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmul := mul_le_mul_of_nonneg_right hge_c hfac_pos.le
    rw [div_mul_cancel₀ _ hfac_pos.ne'] at hmul
    exact lt_of_lt_of_le (mul_pos hc_pos hfac_pos) hmul
  exact ⟨(G 1).re, hG1_pos, htend_B⟩

end PaperLib.AlgebraicGeometry.Toric

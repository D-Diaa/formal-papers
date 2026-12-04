module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.AddContent

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Topology.UniformSpace.Dini

/-!
# Daniell–Stone Integral Representation for Integration Lattices

Daniell–Stone integral representation for probability measures via Kindler's subgraph-strip
construction on integration lattices and weak integration lattices, order preservation from
binary additivity, and Dini's theorem on compact spaces.

## Main declarations

* `MeasureTheory.sigmaAlgebra`, `MeasureTheory.natMultiple`: generated `σ`-algebra and `ℕ L`.
* `MeasureTheory.IsIntegrationLattice`, `MeasureTheory.IsIntegrationOperator`,
  `MeasureTheory.IsIntegrationOperator.map_smul`: integration lattices, operators, homogeneity.
* `MeasureTheory.existsUnique_sigmaFinite_measure_of_isSetSemiring`: Carathéodory extension and
  uniqueness for finite `σ`-additive contents on spanning semirings.
* `MeasureTheory.existsUnique_probabilityMeasure_of_isIntegrationLattice`,
  `MeasureTheory.integral_eq_of_isIntegrationLattice`: Daniell–Stone representation (`lintegral`
  and Bochner `integral` forms).
* `MeasureTheory.IsWeakIntegrationLattice`,
  `MeasureTheory.IsWeakIntegrationLattice.isIntegrationLattice_natMultiple`,
  `MeasureTheory.IsIntegrationOperator.map_smul_of_weak`,
  `MeasureTheory.existsUnique_probabilityMeasure_of_isWeakIntegrationLattice`,
  `MeasureTheory.integral_eq_of_isWeakIntegrationLattice`: weak integration lattices and weak
  Daniell–Stone representation.
* `MeasureTheory.map_inv_nat_smul_of_add`, `MeasureTheory.map_le_of_le_of_add`,
  `MeasureTheory.map_sub_of_le_of_add`, `MeasureTheory.IsIntegrationOperator.map_le_of_weak`,
  `MeasureTheory.IsIntegrationOperator.map_sub_of_weak`: monotonicity and subtraction from binary
  additivity.
* `MeasureTheory.isIntegrationOperator_of_compact_add`,
  `MeasureTheory.existsUnique_probabilityMeasure_of_compact_add`: Dini's theorem criterion on
  compact spaces.
* `MeasureTheory.isIntegrationLattice_continuous`,
  `MeasureTheory.isWeakIntegrationLattice_continuous_le_one`,
  `MeasureTheory.existsUnique_probabilityMeasure_dirac_compact`: continuous and Dirac witnesses.
-/
public section
open Filter Set
open scoped ENNReal Function NNReal Topology
namespace MeasureTheory
/-! ### 1. Generated σ-algebra and natural multiples -/
section SigmaAlgebra
variable {X : Type*}

/-- The smallest `σ`-algebra on `X` making every function in `L : Set (X → ℝ≥0)` measurable. -/
@[expose, instance_reducible]
def sigmaAlgebra (L : Set (X → ℝ≥0)) : MeasurableSpace X :=
  ⨆ f ∈ L, MeasurableSpace.comap f inferInstance

theorem sigmaAlgebra_def (L : Set (X → ℝ≥0)) :
    sigmaAlgebra L = ⨆ f ∈ L, MeasurableSpace.comap f inferInstance := rfl

@[grind =]
theorem sigmaAlgebra_le_iff {L : Set (X → ℝ≥0)} {m : MeasurableSpace X} :
    sigmaAlgebra L ≤ m ↔ ∀ f ∈ L, Measurable[m] f := by
  simp only [sigmaAlgebra, iSup₂_le_iff, measurable_iff_comap_le]

@[simp]
theorem measurable_of_mem_sigmaAlgebra {L : Set (X → ℝ≥0)} {f : X → ℝ≥0} (hf : f ∈ L) :
    Measurable[sigmaAlgebra L] f := sigmaAlgebra_le_iff.mp le_rfl f hf

theorem sigmaAlgebra_mono {L₁ L₂ : Set (X → ℝ≥0)} (h : L₁ ⊆ L₂) :
    sigmaAlgebra L₁ ≤ sigmaAlgebra L₂ :=
  sigmaAlgebra_le_iff.mpr fun _ hf ↦ measurable_of_mem_sigmaAlgebra (h hf)

/-- The set `ℕ L` of natural-number multiples `(n : ℝ≥0) • f` for `n : ℕ` and `f ∈ L`. -/
@[expose]
def natMultiple (L : Set (X → ℝ≥0)) : Set (X → ℝ≥0) :=
  {g | ∃ n : ℕ, ∃ f ∈ L, g = (n : ℝ≥0) • f}

@[grind =]
theorem mem_natMultiple_iff {L : Set (X → ℝ≥0)} {g : X → ℝ≥0} :
    g ∈ natMultiple L ↔ ∃ n : ℕ, ∃ f ∈ L, g = (n : ℝ≥0) • f := Iff.rfl

theorem subset_natMultiple (L : Set (X → ℝ≥0)) : L ⊆ natMultiple L :=
  fun f hf ↦ ⟨1, f, hf, by simp⟩

@[simp]
theorem sigmaAlgebra_natMultiple (L : Set (X → ℝ≥0)) :
    sigmaAlgebra (natMultiple L) = sigmaAlgebra L := by
  refine le_antisymm ?_ (sigmaAlgebra_mono (subset_natMultiple L))
  rw [sigmaAlgebra_le_iff]; rintro _ ⟨n, f, hf, rfl⟩
  exact (continuous_const_smul (n : ℝ≥0)).measurable.comp (measurable_of_mem_sigmaAlgebra hf)

end SigmaAlgebra

/-! ### 2. Integration lattices, dyadic floor approximation, and integration operators -/

section IntegrationLattice
variable {X : Type*} {L : Set (X → ℝ≥0)} {I : (X → ℝ≥0) → ℝ≥0}

private lemma natCast_inv_le_one {n : ℕ} (hn : n ≠ 0) : (n : ℝ≥0)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn))

private lemma mul_natCast_inv_smul {a b : ℕ} (p : X → ℝ≥0) :
    ((a * b : ℕ) : ℝ≥0)⁻¹ • p = (a : ℝ≥0)⁻¹ • ((b : ℝ≥0)⁻¹ • p) := by
  funext x; simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]; ring

private noncomputable def dyadicFloor (r : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (Nat.floor ((r : ℝ) * 2 ^ n) : ℝ≥0) / 2 ^ n

private lemma dyadicFloor_le (r : ℝ≥0) (n : ℕ) : dyadicFloor r n ≤ r := by
  dsimp [dyadicFloor]
  have h : ((Nat.floor ((r : ℝ) * 2 ^ n) : ℝ) / 2 ^ n) ≤ r :=
    (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
  exact_mod_cast h

private lemma dyadicFloor_lt_succ (r : ℝ≥0) (n : ℕ) :
    r < ((Nat.floor ((r : ℝ) * 2 ^ n) + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
  have h : (r : ℝ) < ((Nat.floor ((r : ℝ) * 2 ^ n) + 1 : ℕ) : ℝ) / 2 ^ n :=
    (lt_div_iff₀ (by positivity)).mpr (by push_cast; exact Nat.lt_floor_add_one _)
  exact_mod_cast h

private lemma two_mul_floor_le_succ (r : ℝ≥0) (n : ℕ) :
    2 * Nat.floor ((r : ℝ) * 2 ^ n) ≤ Nat.floor ((r : ℝ) * 2 ^ (n + 1)) :=
  Nat.le_floor <| by
    push_cast; have hfl := Nat.floor_le (by positivity : 0 ≤ (r : ℝ) * 2 ^ n)
    calc (2 : ℝ) * Nat.floor ((r : ℝ) * 2 ^ n) ≤ 2 * ((r : ℝ) * 2 ^ n) := by gcongr
      _ = (r : ℝ) * 2 ^ (n + 1) := by ring

private lemma dyadicFloor_mono (r : ℝ≥0) : Monotone (dyadicFloor r) :=
  monotone_nat_of_le_succ fun n ↦ by
    dsimp [dyadicFloor]
    have ha : (2 : ℝ) * Nat.floor ((r : ℝ) * 2 ^ n) ≤ Nat.floor ((r : ℝ) * 2 ^ (n + 1)) := by
      exact_mod_cast two_mul_floor_le_succ r n
    have h : ((Nat.floor ((r : ℝ) * 2 ^ n) : ℝ) / 2 ^ n) ≤
        ((Nat.floor ((r : ℝ) * 2 ^ (n + 1)) : ℝ) / 2 ^ (n + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (Nat.floor ((r : ℝ) * 2 ^ n) : ℝ) * 2 ^ (n + 1)
          = (2 * Nat.floor ((r : ℝ) * 2 ^ n)) * 2 ^ n := by ring
        _ ≤ (Nat.floor ((r : ℝ) * 2 ^ (n + 1)) : ℝ) * 2 ^ n := by gcongr
    exact_mod_cast h

private lemma tendsto_dyadicFloor (r : ℝ≥0) : Tendsto (dyadicFloor r) atTop (𝓝 r) := by
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n ↦ (r : ℝ) - (1 / 2 : ℝ) ^ n)
    (h := fun _ ↦ (r : ℝ)) ?_ tendsto_const_nhds (fun n ↦ ?_)
    (fun n ↦ NNReal.coe_le_coe.mpr (dyadicFloor_le r n))
  · simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  · have hpos : (0 : ℝ) < 2 ^ n := by positivity
    have hlt := Nat.lt_floor_add_one ((r : ℝ) * 2 ^ n)
    push_cast [dyadicFloor]; rw [one_div, inv_pow, sub_le_iff_le_add, ← mul_le_mul_iff_left₀ hpos]
    linarith [mul_inv_cancel₀ hpos.ne', div_mul_cancel₀ (Nat.floor ((r : ℝ) * 2 ^ n) : ℝ) hpos.ne']

/-- A family `L` of functions `X → ℝ≥0` is an integration lattice if it contains `1` and is
closed under pointwise joins, meets, nonnegative scalar multiples, and `(f ⊔ g) - (f ⊓ g)`. -/
structure IsIntegrationLattice (L : Set (X → ℝ≥0)) : Prop where
  /-- The constant function `1` belongs to `L`. -/
  one_mem : (fun _ : X ↦ (1 : ℝ≥0)) ∈ L
  /-- `L` is closed under pointwise supremum. -/
  sup_mem : ∀ ⦃f g⦄, f ∈ L → g ∈ L → f ⊔ g ∈ L
  /-- `L` is closed under pointwise infimum. -/
  inf_mem : ∀ ⦃f g⦄, f ∈ L → g ∈ L → f ⊓ g ∈ L
  /-- `L` is closed under nonnegative scalar multiplication. -/
  smul_mem : ∀ (r : ℝ≥0) ⦃f⦄, f ∈ L → r • f ∈ L
  /-- `L` is closed under symmetric difference `(f ⊔ g) - (f ⊓ g)`. -/
  sup_sub_inf_mem : ∀ ⦃f g⦄, f ∈ L → g ∈ L → (f ⊔ g) - (f ⊓ g) ∈ L

namespace IsIntegrationLattice

/-- Every integration lattice contains `0`. -/
theorem zero_mem (hL : IsIntegrationLattice L) : (0 : X → ℝ≥0) ∈ L := by
  simpa using hL.smul_mem 0 hL.one_mem

/-- Every integration lattice contains all constant functions `X → ℝ≥0`. -/
theorem const_mem (hL : IsIntegrationLattice L) (r : ℝ≥0) : (fun _ : X ↦ r) ∈ L := by
  convert hL.smul_mem r hL.one_mem using 1; funext x; simp

/-- If `f ≤ g` are in an integration lattice `L`, then `g - f ∈ L`. -/
theorem sub_mem_of_le (hL : IsIntegrationLattice L) {f g : X → ℝ≥0} (hf : f ∈ L) (hg : g ∈ L)
    (hfg : f ≤ g) : g - f ∈ L := by
  simpa only [sup_eq_left.mpr hfg, inf_eq_right.mpr hfg] using hL.sup_sub_inf_mem hg hf

end IsIntegrationLattice

/-- A functional `I : (X → ℝ≥0) → ℝ≥0` is an integration operator on `L` if `I 1 = 1` and
`I` preserves pointwise `HasSum` limits of sequences in `L` whose sum lies in `L`. -/
structure IsIntegrationOperator (L : Set (X → ℝ≥0)) (I : (X → ℝ≥0) → ℝ≥0) : Prop where
  /-- Normalization on the constant function `1`. -/
  map_one : I (fun _ ↦ 1) = 1
  /-- Countable additivity on pointwise convergent series in `L` summing to an element of `L`. -/
  map_hasSum : ∀ (f : ℕ → X → ℝ≥0) (g : X → ℝ≥0), (∀ n, f n ∈ L) → g ∈ L →
    (∀ x, HasSum (fun n ↦ f n x) (g x)) → HasSum (fun n ↦ I (f n)) (I g)

namespace IsIntegrationOperator

/-- If `0 ∈ L`, then an integration operator vanishes at `0`. -/
theorem map_zero (hI : IsIntegrationOperator L I) (h0 : (0 : X → ℝ≥0) ∈ L) : I 0 = 0 := by
  have hsum := hI.map_hasSum (fun _ ↦ 0) 0 (fun _ ↦ h0) h0 (fun _ ↦ hasSum_zero)
  have hle : 2 * I 0 ≤ I 0 := by
    simpa [Finset.sum_range_succ, two_mul] using
      sum_le_hasSum (Finset.range 2) (fun _ _ ↦ bot_le) hsum
  have hleR : (2 : ℝ) * I 0 ≤ I 0 := by exact_mod_cast hle
  exact le_antisymm (by exact_mod_cast (by linarith : (I 0 : ℝ) ≤ 0)) bot_le

/-- An integration operator preserves finite sums whose total lies in `L`. -/
theorem map_finset_sum {ι : Type*} (hI : IsIntegrationOperator L I) (h0 : (0 : X → ℝ≥0) ∈ L)
    (s : Finset ι) (u : ι → X → ℝ≥0) (hu : ∀ i ∈ s, u i ∈ L) (hsum : (∑ i ∈ s, u i) ∈ L) :
    I (∑ i ∈ s, u i) = ∑ i ∈ s, I (u i) := by
  classical
  let e := s.equivFin
  let v : ℕ → X → ℝ≥0 := fun k ↦ if hk : k < s.card then u (e.symm ⟨k, hk⟩).1 else 0
  have hv : ∀ k, v k ∈ L := fun k ↦ by
    by_cases hk : k < s.card
    · simp only [v, hk, ↓reduceDIte]; exact hu _ (e.symm ⟨k, hk⟩).2
    · simp [v, hk, h0]
  have hsum_range : ∀ {Y : Type} [AddCommMonoid Y] (φ : ι → Y) (n : ℕ), s.card ≤ n →
      (∑ k ∈ Finset.range n,
        if hk : k < s.card then φ (e.symm ⟨k, hk⟩).1 else 0) = ∑ i ∈ s, φ i := fun φ n hn ↦ by
    rw [← Finset.sum_subset (Finset.range_mono hn) (fun k _ hkn ↦ by
      simp [Finset.mem_range.not.mp hkn]), ← Fin.sum_univ_eq_sum_range, ← Finset.sum_coe_sort s]
    exact Fintype.sum_equiv e.symm _ _ fun k ↦ by simp [k.isLt]
  have hvx : ∀ x, HasSum (fun k ↦ v k x) ((∑ i ∈ s, u i) x) := fun x ↦ by
    rw [NNReal.hasSum_iff_tendsto_nat]
    refine tendsto_atTop_of_eventually_const (i₀ := s.card) fun n hn ↦ ?_
    simp only [Finset.sum_apply, ← hsum_range (fun i ↦ u i x) n hn]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [v]; split_ifs <;> rfl
  refine (hI.map_hasSum v (∑ i ∈ s, u i) hv hsum hvx).unique ?_
  rw [NNReal.hasSum_iff_tendsto_nat]
  refine tendsto_atTop_of_eventually_const (i₀ := s.card) fun n hn ↦ ?_
  rw [← hsum_range (fun i ↦ I (u i)) n hn]
  exact Finset.sum_congr rfl fun k _ ↦ by dsimp [v]; split_ifs <;> simp [hI.map_zero h0]

/-- An integration operator is binary additive on pairs whose sum stays in `L`. -/
theorem map_add (hI : IsIntegrationOperator L I) (h0 : (0 : X → ℝ≥0) ∈ L) {f g : X → ℝ≥0}
    (hf : f ∈ L) (hg : g ∈ L) (hfg : f + g ∈ L) : I (f + g) = I f + I g := by
  let u : Fin 2 → X → ℝ≥0 := ![f, g]
  simpa [u, Fin.sum_univ_two] using hI.map_finset_sum h0 Finset.univ u
    (by simp [u, Fin.forall_fin_two, hf, hg]) (by simpa [u, Fin.sum_univ_two] using hfg)

private lemma map_smul_of_forall_le_smul_mem (hI : IsIntegrationOperator L I)
    (h0 : (0 : X → ℝ≥0) ∈ L) {r : ℝ≥0} {f : X → ℝ≥0} (hf : f ∈ L)
    (hsmul : ∀ s : ℝ≥0, s ≤ max r 1 → s • f ∈ L) : I (r • f) = r * I f := by
  have h_inv_nat : ∀ n : ℕ, n ≠ 0 → I ((n : ℝ≥0)⁻¹ • f) = (n : ℝ≥0)⁻¹ * I f := fun n hn ↦ by
    have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsm : (∑ _ ∈ Finset.range n, (n : ℝ≥0)⁻¹ • f) = f := by
      funext x; simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel_left₀ hn']
    have hsum := hI.map_finset_sum h0 (Finset.range n) (fun _ ↦ (n : ℝ≥0)⁻¹ • f)
      (fun _ _ ↦ hsmul _ ((natCast_inv_le_one hn).trans (le_max_right r 1))) (hsm.symm ▸ hf)
    rw [hsm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    calc I ((n : ℝ≥0)⁻¹ • f) = (n : ℝ≥0)⁻¹ * ((n : ℝ≥0) * I ((n : ℝ≥0)⁻¹ • f)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]
      _ = (n : ℝ≥0)⁻¹ * I f := by rw [← hsum]
  have h_rat : ∀ m n : ℕ, n ≠ 0 → ((m : ℝ≥0) / n) ≤ max r 1 →
      I (((m : ℝ≥0) / n) • f) = ((m : ℝ≥0) / n) * I f := fun m n hn hle ↦ by
    have hsm : (∑ _ ∈ Finset.range m, (n : ℝ≥0)⁻¹ • f) = ((m : ℝ≥0) / n) • f := by
      funext x; simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]
    have hsum := hI.map_finset_sum h0 (Finset.range m) (fun _ ↦ (n : ℝ≥0)⁻¹ • f)
      (fun _ _ ↦ hsmul _ ((natCast_inv_le_one hn).trans (le_max_right r 1)))
      (hsm.symm ▸ hsmul _ hle)
    rw [hsm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h_inv_nat n hn] at hsum
    simpa [div_eq_mul_inv, mul_assoc] using hsum
  let d : ℕ → ℝ≥0 := fun n ↦ match n with
    | 0 => dyadicFloor r 0 | k + 1 => dyadicFloor r (k + 1) - dyadicFloor r k
  have hd_le : ∀ n, d n ≤ max r 1 := by
    rintro (_ | k)
    · exact (dyadicFloor_le r 0).trans (le_max_left r 1)
    · exact le_trans tsub_le_self ((dyadicFloor_le r (k + 1)).trans (le_max_left r 1))
  have hd_val : ∀ n, I (d n • f) = d n * I f := by
    rintro (_ | k)
    · have h0' : d 0 = (Nat.floor ((r : ℝ) * 2 ^ 0) : ℝ≥0) / (2 ^ 0 : ℕ) := by simp [d, dyadicFloor]
      rw [h0']; exact h_rat _ (2 ^ 0) (pow_ne_zero 0 two_ne_zero) (h0' ▸ hd_le 0)
    · have hle := two_mul_floor_le_succ r k
      have hrepr : d (k + 1) =
          ((Nat.floor ((r : ℝ) * 2 ^ (k + 1)) - 2 * Nat.floor ((r : ℝ) * 2 ^ k) : ℕ) : ℝ≥0) /
            (2 ^ (k + 1) : ℕ) := NNReal.coe_injective <| by
        rw [show (d (k + 1) : ℝ) = dyadicFloor r (k + 1) - dyadicFloor r k from
          NNReal.coe_sub (dyadicFloor_mono r k.le_succ)]
        simp only [dyadicFloor, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
          NNReal.coe_ofNat]
        rw [Nat.cast_sub hle]; push_cast; field_simp; ring
      rw [hrepr]; exact h_rat _ (2 ^ (k + 1)) (pow_ne_zero (k + 1) two_ne_zero)
        (hrepr ▸ hd_le (k + 1))
  have hsum_d : ∀ N, ∑ k ∈ Finset.range (N + 1), d k = dyadicFloor r N := fun N ↦ by
    induction N with
    | zero => simp [d]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; exact add_tsub_cancel_of_le (dyadicFloor_mono r N.le_succ)
  refine (hI.map_hasSum (fun n ↦ d n • f) (r • f) (fun n ↦ hsmul _ (hd_le n))
    (hsmul r (le_max_left r 1)) fun x ↦ ?_).unique ?_
  · rw [NNReal.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
    exact ((tendsto_dyadicFloor r).mul tendsto_const_nhds).congr fun N ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul, hsum_d N]
  · rw [NNReal.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
    exact ((tendsto_dyadicFloor r).mul tendsto_const_nhds).congr fun N ↦ by
      simp only [hd_val, ← Finset.sum_mul, hsum_d N]

/-- An integration operator on an integration lattice is positively homogeneous. -/
theorem map_smul (hL : IsIntegrationLattice L) (hI : IsIntegrationOperator L I)
    (r : ℝ≥0) {f : X → ℝ≥0} (hf : f ∈ L) : I (r • f) = r * I f :=
  map_smul_of_forall_le_smul_mem hI hL.zero_mem hf fun s _ ↦ hL.smul_mem s hf

end IsIntegrationOperator
end IntegrationLattice

/-! ### 3. Carathéodory extension and uniqueness on spanning semirings -/

section Caratheodory

private lemma isSigmaSubadditive_of_semiring_sigmaAdditive {α : Type*} {S : Set (Set α)}
    (hS : IsSetSemiring S) (m : AddContent ℝ≥0∞ S)
    (hm_sigma : ∀ f : ℕ → Set α, (∀ n, f n ∈ S) → Pairwise (Disjoint on f) →
      (⋃ n, f n) ∈ S → m (⋃ n, f n) = ∑' n, m (f n)) :
    m.IsSigmaSubadditive := by
  classical
  intro f hf hfU
  let I : ℕ → Finset (Set α) := fun n ↦ (Finset.range n).image f
  have hI : ∀ n, ↑(I n) ⊆ S := fun n ↦ by
    simp only [I, Finset.coe_image, Finset.coe_range, Set.image_subset_iff]; exact fun k _ ↦ hf k
  let J : ℕ → Finset (Set α) := fun n ↦ hS.disjointOfDiffUnion (hf n) (hI n)
  let T := Σ n : ℕ, {A : Set α // A ∈ J n}
  obtain ⟨e, he⟩ := Countable.exists_injective_nat T
  let g : ℕ → Set α := fun k ↦ if h : ∃ x : T, e x = k then h.choose.2.1 else ∅
  have hg_mem : ∀ k, g k ∈ S := fun k ↦ by
    dsimp [g]; split_ifs with h
    · exact hS.disjointOfDiffUnion_subset (hf _) (hI _) h.choose.2.2
    · exact hS.empty_mem
  have hg_at : ∀ x : T, g (e x) = x.2.1 := fun x ↦ by
    have hx : ∃ y : T, e y = e x := ⟨x, rfl⟩
    simp only [g, hx, ↓reduceDIte]; exact congrArg (fun z : T ↦ z.2.1) (he hx.choose_spec)
  have hg_disj : Pairwise (Disjoint on g) := fun i j hij ↦ by
    by_cases hi : ∃ x : T, e x = i
    · by_cases hj : ∃ y : T, e y = j
      · obtain ⟨x, rfl⟩ := hi; obtain ⟨y, rfl⟩ := hj
        have hxy : x ≠ y := fun h ↦ hij (congrArg e h)
        rw [Function.onFun, hg_at x, hg_at y]
        rcases eq_or_ne x.1 y.1 with h1 | h1
        · rcases x with ⟨n, A, hA⟩; rcases y with ⟨n', B, hB⟩; simp only at h1; subst h1
          exact hS.pairwiseDisjoint_disjointOfDiffUnion (hf n) (hI n) hA hB
            (fun heq ↦ hxy (by subst heq; rfl))
        · wlog hlt : x.1 < y.1 generalizing x y
          · exact (this y x hij.symm hxy.symm h1.symm (h1.lt_or_gt.resolve_left hlt)).symm
          refine Disjoint.mono (hS.subset_of_mem_disjointOfDiffUnion (hf x.1) (hI x.1) _ x.2.2)
            (hS.subset_of_diffUnion_disjointOfDiffUnion (hf y.1) (hI y.1) _ y.2.2) ?_
          rw [Set.disjoint_iff]; rintro a ⟨ha1, _, ha2⟩
          exact ha2 (Set.subset_sUnion_of_mem (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem f (Finset.mem_range.mpr hlt))) ha1)
      · simp only [Function.onFun, g, hj, ↓reduceDIte]; exact disjoint_bot_right
    · simp only [Function.onFun, g, hi, ↓reduceDIte]; exact disjoint_bot_left
  have hg_union : (⋃ k, g k) = ⋃ n, f n := by
    refine subset_antisymm (Set.iUnion_subset fun k ↦ ?_) fun a ha ↦ ?_
    · dsimp [g]; split_ifs with h
      · exact (hS.subset_of_mem_disjointOfDiffUnion (hf _) (hI _) _ h.choose.2.2).trans
          (Set.subset_iUnion f h.choose.1)
      · exact Set.empty_subset _
    · let n := Nat.find (Set.mem_iUnion.mp ha)
      have ha_diff : a ∈ f n \ ⋃₀ (I n : Set (Set α)) := ⟨Nat.find_spec (Set.mem_iUnion.mp ha), by
        rintro ⟨s, hs, has⟩; rw [Finset.mem_coe, Finset.mem_image] at hs
        rcases hs with ⟨k, hk, rfl⟩
        exact Nat.find_min (Set.mem_iUnion.mp ha) (Finset.mem_range.mp hk) has⟩
      rw [hS.sdiff_sUnion_eq_sUnion_disjointOfDiffUnion (hf n) (hI n)] at ha_diff
      obtain ⟨A, hAJ, haA⟩ := ha_diff
      exact Set.mem_iUnion.mpr ⟨e ⟨n, A, hAJ⟩, by rwa [hg_at]⟩
  calc m (⋃ n, f n) = ∑' k, m (g k) := by
        rw [← hg_union]; exact hm_sigma g hg_mem hg_disj (by rw [hg_union]; exact hfU)
    _ = ∑' x : T, m (g (e x)) := by
        rw [← tsum_subtype_eq_of_support_subset (s := Set.range e) fun k hk ↦ by_contra fun hne ↦
          hk (by simp [g, show ¬ ∃ x : T, e x = k from fun ⟨x, hx⟩ ↦ hne ⟨x, hx⟩])]
        exact (Equiv.tsum_eq (Equiv.ofInjective e he) fun k ↦ m (g k.1)).symm
    _ = ∑' n, ∑ A ∈ J n, m A := by
        simp_rw [hg_at]; rw [tsum_sigma']
        exact tsum_congr fun n ↦ by rw [tsum_fintype, ← Finset.sum_coe_sort (J n)]
    _ ≤ ∑' n, m (f n) := tsum_le_tsum fun n ↦
        sum_addContent_le_of_subset hS (hS.disjointOfDiffUnion_subset (hf n) (hI n))
          (hS.pairwiseDisjoint_disjointOfDiffUnion (hf n) (hI n)) (hf n)
          (fun A hA ↦ hS.subset_of_mem_disjointOfDiffUnion (hf n) (hI n) A hA)

private lemma existsUnique_sigmaFinite_measure_aux {α : Type*} [mα : MeasurableSpace α]
    {S : Set (Set α)} (hmα : mα = MeasurableSpace.generateFrom S) (hS : IsSetSemiring S)
    (E : ℕ → Set α) (hE_mem : ∀ n, E n ∈ S) (hE_univ : ⋃ n, E n = univ) (m : AddContent ℝ≥0∞ S)
    (hm_sigma : ∀ f : ℕ → Set α, (∀ n, f n ∈ S) → Pairwise (Disjoint on f) →
      (⋃ n, f n) ∈ S → m (⋃ n, f n) = ∑' n, m (f n)) (hm_ne_top : ∀ s ∈ S, m s ≠ ⊤) :
    ∃! ρ : Measure α, SigmaFinite ρ ∧ ∀ s ∈ S, ρ s = m s := by
  have hm_sub := isSigmaSubadditive_of_semiring_sigmaAdditive hS m hm_sigma
  let ρ : Measure α := m.measure hS hmα.le hm_sub
  have hρ_eq : ∀ s ∈ S, ρ s = m s := fun s hs ↦ m.measure_eq hS hmα hm_sub hs
  refine ⟨ρ, ⟨Measure.FiniteSpanningSetsIn.sigmaFinite (C := S) ⟨E, hE_mem, fun n ↦ by
      rw [hρ_eq (E n) (hE_mem n)]; exact lt_top_iff_ne_top.mpr (hm_ne_top _ (hE_mem n)), hE_univ⟩,
    hρ_eq⟩, fun ρ' ⟨_, hρ'⟩ ↦ (Measure.ext_of_generateFrom_of_iUnion S E hmα hS.isPiSystem
      hE_univ hE_mem (fun n ↦ by rw [hρ_eq (E n) (hE_mem n)]; exact hm_ne_top _ (hE_mem n))
      fun s hs ↦ by rw [hρ_eq s hs, hρ' s hs]).symm⟩

/-- **Carathéodory extension and uniqueness theorem on a spanning semiring**: a finite
`σ`-additive content on a semiring `S` admitting a countable spanning sequence in `S` extends
uniquely to a `σ`-finite measure on `(α, MeasurableSpace.generateFrom S)`. -/
theorem existsUnique_sigmaFinite_measure_of_isSetSemiring {α : Type*} {S : Set (Set α)}
    (hS : IsSetSemiring S) (E : ℕ → Set α) (hE_mem : ∀ n, E n ∈ S) (hE_univ : ⋃ n, E n = univ)
    (m : AddContent ℝ≥0∞ S)
    (hm_sigma : ∀ f : ℕ → Set α, (∀ n, f n ∈ S) → Pairwise (Disjoint on f) →
      (⋃ n, f n) ∈ S → m (⋃ n, f n) = ∑' n, m (f n))
    (hm_ne_top : ∀ s ∈ S, m s ≠ ⊤) :
    ∃! ρ : @Measure α (MeasurableSpace.generateFrom S),
      @SigmaFinite α (MeasurableSpace.generateFrom S) ρ ∧ ∀ s ∈ S, ρ s = m s :=
  @existsUnique_sigmaFinite_measure_aux α (MeasurableSpace.generateFrom S) S rfl hS E hE_mem
    hE_univ m hm_sigma hm_ne_top

end Caratheodory

/-! ### 4. Daniell–Stone representation theorem on integration lattices -/

section DaniellStoneLattice

private def subgraphStrip {X : Type*} (f g : X → ℝ≥0) : Set (X × ℝ≥0) :=
  {p | f p.1 ≤ p.2 ∧ p.2 < g p.1}

private lemma isSetSemiring_subgraphStrip {X : Type*} {L : Set (X → ℝ≥0)}
    (hL : IsIntegrationLattice L) :
    IsSetSemiring {s : Set (X × ℝ≥0) | ∃ f ∈ L, ∃ g ∈ L, f ≤ g ∧ s = subgraphStrip f g} where
  empty_mem := ⟨0, hL.zero_mem, 0, hL.zero_mem, le_rfl, by ext p; simp [subgraphStrip]⟩
  inter_mem := by
    rintro _ ⟨f₁, hf₁, g₁, hg₁, _, rfl⟩ _ ⟨f₂, hf₂, g₂, hg₂, _, rfl⟩
    refine ⟨f₁ ⊔ f₂, hL.sup_mem hf₁ hf₂, (f₁ ⊔ f₂) ⊔ (g₁ ⊓ g₂),
      hL.sup_mem (hL.sup_mem hf₁ hf₂) (hL.inf_mem hg₁ hg₂), le_sup_left, ?_⟩
    ext ⟨x, t⟩; simp only [mem_inter_iff, subgraphStrip, mem_ofPred_eq, Pi.sup_apply, Pi.inf_apply,
      sup_le_iff, lt_sup_iff, lt_inf_iff]
    refine ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1, h3⟩, Or.inr ⟨h2, h4⟩⟩, fun ⟨⟨h1, h3⟩, h⟩ ↦ ?_⟩
    rcases h with (h | h) | ⟨h2, h4⟩ <;> [exact absurd h (not_lt.mpr h1);
      exact absurd h (not_lt.mpr h3); exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩]
  sdiff_eq_sUnion' := by
    classical
    rintro _ ⟨f₁, hf₁, g₁, hg₁, _, rfl⟩ _ ⟨f₂, hf₂, g₂, hg₂, hfg₂, rfl⟩
    let A := subgraphStrip f₁ (f₁ ⊔ (g₁ ⊓ f₂)); let B := subgraphStrip (f₁ ⊔ g₂) (g₁ ⊔ (f₁ ⊔ g₂))
    have hAB : Disjoint A B := Set.disjoint_iff.mpr fun ⟨x, t⟩ ⟨⟨hf1, ht1⟩, ⟨ht2, _⟩⟩ ↦ by
      simp only [Pi.sup_apply, Pi.inf_apply, lt_sup_iff, lt_inf_iff, sup_le_iff] at ht1 ht2
      rcases ht1 with h | ⟨_, ht1⟩ <;> [exact not_lt.mpr hf1 h;
        exact not_lt.mpr ht2.2 (ht1.trans_le (hfg₂ x))]
    refine ⟨{A, B}, ?_, ?_, ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨⟨f₁, hf₁, _, hL.sup_mem hf₁ (hL.inf_mem hg₁ hf₂), le_sup_left, rfl⟩,
        ⟨f₁ ⊔ g₂, hL.sup_mem hf₁ hg₂, _, hL.sup_mem hg₁ (hL.sup_mem hf₁ hg₂), le_sup_right, rfl⟩⟩
    · intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact absurd rfl huv | exact hAB | exact hAB.symm
    · ext ⟨x, t⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert, Set.sUnion_singleton,
        Set.mem_sdiff, Set.mem_union, A, B, subgraphStrip, mem_ofPred_eq, Pi.sup_apply,
        Pi.inf_apply, sup_le_iff, lt_sup_iff, lt_inf_iff, not_and, not_lt]
      refine ⟨fun ⟨⟨hx1, hx2⟩, hx3⟩ ↦ (lt_or_ge t (f₂ x)).elim
        (fun hlt ↦ Or.inl ⟨hx1, Or.inr ⟨hx2, hlt⟩⟩)
        (fun hge ↦ Or.inr ⟨⟨hx1, hx3 hge⟩, Or.inl hx2⟩), ?_⟩
      rintro (⟨hx1, (h | ⟨hx2, hx3⟩)⟩ | ⟨⟨hx1, hx2⟩, (hx3 | (h | h))⟩)
      · exact absurd h (not_lt.mpr hx1)
      · exact ⟨⟨hx1, hx2⟩, fun hle ↦ absurd hx3 (not_lt.mpr hle)⟩
      · exact ⟨⟨hx1, hx3⟩, fun _ ↦ hx2⟩
      · exact absurd h (not_lt.mpr hx1)
      · exact absurd h (not_lt.mpr hx2)

private lemma sub_eq_sub_of_subgraphStrip_eq {X : Type*} {f₁ g₁ f₂ g₂ : X → ℝ≥0}
    (h₁ : f₁ ≤ g₁) (h₂ : f₂ ≤ g₂) (heq : subgraphStrip f₁ g₁ = subgraphStrip f₂ g₂) :
    g₁ - f₁ = g₂ - f₂ := by
  funext x
  have hIco : Set.Ico (f₁ x) (g₁ x) = Set.Ico (f₂ x) (g₂ x) := by
    ext t; simpa [subgraphStrip] using Set.ext_iff.mp heq (x, t)
  rcases (h₁ x).eq_or_lt with h1 | h1
  · have h_empty : Set.Ico (f₂ x) (g₂ x) = ∅ := by rw [← hIco, h1, Set.Ico_self]
    simp [h1, le_antisymm (h₂ x) (not_lt.mp (Set.Ico_eq_empty_iff.mp h_empty))]
  · rw [Set.Ico_eq_Ico_iff (Or.inl h1)] at hIco; simp [hIco.1, hIco.2]

private lemma hasSum_sub_of_iUnion_subgraphStrip {X : Type*} {f g : X → ℝ≥0}
    {fn gn : ℕ → X → ℝ≥0} (hfg : f ≤ g) (hfgn : ∀ n, fn n ≤ gn n)
    (hdisj : Pairwise (Disjoint on fun n ↦ subgraphStrip (fn n) (gn n)))
    (hunion : (⋃ n, subgraphStrip (fn n) (gn n)) = subgraphStrip f g) :
    ∀ x, HasSum (fun n ↦ gn n x - fn n x) (g x - f x) := fun x ↦ by
  let J : ℕ → Set ℝ := fun n ↦ Set.Ico ((fn n x : ℝ)) ((gn n x : ℝ))
  let J₀ : Set ℝ := Set.Ico ((f x : ℝ)) ((g x : ℝ))
  have hmem : ∀ {a b : ℝ≥0} {y : ℝ}, 0 ≤ y →
      ((a : ℝ) ≤ y ∧ y < b ↔ a ≤ y.toNNReal ∧ y.toNNReal < b) := fun {a b y} hy ↦ by
    have hy_eq : (y.toNNReal : ℝ) = y := Real.coe_toNNReal y hy
    constructor <;> [rintro ⟨h1, h2⟩; rintro ⟨h1, h2⟩] <;>
      [rw [← hy_eq] at h1 h2; rw [← hy_eq]] <;>
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hJ_disj : Pairwise (Disjoint on J) := fun m n hmn ↦
    Set.disjoint_iff.mpr fun y ⟨hy1, hy2⟩ ↦ by
      have hy : 0 ≤ y := le_trans (NNReal.coe_nonneg _) hy1.1
      have h1 : (x, y.toNNReal) ∈ subgraphStrip (fn m) (gn m) := (hmem hy).mp hy1
      have h2 : (x, y.toNNReal) ∈ subgraphStrip (fn n) (gn n) := (hmem hy).mp hy2
      exact Set.disjoint_iff.mp (hdisj hmn) ⟨h1, h2⟩
  have hJ_union : (⋃ n, J n) = J₀ := by
    ext y; simp only [Set.mem_iUnion, J, J₀, Set.mem_Ico]
    refine ⟨fun ⟨n, hy1, hy2⟩ ↦ ?_, fun ⟨hy1, hy2⟩ ↦ ?_⟩
    · have hy : 0 ≤ y := le_trans (NNReal.coe_nonneg _) hy1
      have h0 : (x, y.toNNReal) ∈ subgraphStrip f g := by
        rw [← hunion]; exact Set.mem_iUnion.mpr ⟨n, (hmem hy).mp ⟨hy1, hy2⟩⟩
      exact (hmem hy).mpr h0
    · have hy : 0 ≤ y := le_trans (NNReal.coe_nonneg _) hy1
      have h0 : (x, y.toNNReal) ∈ ⋃ n, subgraphStrip (fn n) (gn n) := by
        rw [hunion]; exact (hmem hy).mp ⟨hy1, hy2⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h0; exact ⟨n, (hmem hy).mpr hn⟩
  have hvol : volume J₀ = ∑' n, volume (J n) := by
    rw [← hJ_union, measure_iUnion hJ_disj (fun _ ↦ measurableSet_Ico)]
  simp only [J₀, J, Real.volume_Ico] at hvol
  have hcoe : (↑(g x - f x) : ℝ≥0∞) = ∑' n, (↑(gn n x - fn n x) : ℝ≥0∞) := by
    convert hvol using 1
    · rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub (hfg x)]
    · exact tsum_congr fun n ↦ by rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub (hfgn n x)]
  have hsum_nn := ENNReal.tsum_coe_ne_top_iff_summable.mp (hcoe ▸ ENNReal.coe_ne_top)
  rw [← ENNReal.coe_tsum hsum_nn, ENNReal.coe_inj] at hcoe; exact hcoe ▸ hsum_nn.hasSum

private noncomputable def stripContentFun {X : Type*} (L : Set (X → ℝ≥0))
    (I : (X → ℝ≥0) → ℝ≥0) (s : Set (X × ℝ≥0)) : ℝ≥0∞ :=
  ⨅ (f : X → ℝ≥0) (_ : f ∈ L) (g : X → ℝ≥0) (_ : g ∈ L) (_ : f ≤ g)
    (_ : s = subgraphStrip f g), (I (g - f) : ℝ≥0∞)

private lemma stripContentFun_apply {X : Type*} {L : Set (X → ℝ≥0)}
    {I : (X → ℝ≥0) → ℝ≥0} {f g : X → ℝ≥0} (hf : f ∈ L) (hg : g ∈ L) (hfg : f ≤ g) :
    stripContentFun L I (subgraphStrip f g) = (I (g - f) : ℝ≥0∞) :=
  le_antisymm (iInf₂_le_of_le f hf <| iInf₂_le_of_le g hg <| iInf₂_le_of_le hfg rfl le_rfl)
    (le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
      le_iInf fun hf₁g₁ ↦ le_iInf fun heq ↦ by rw [sub_eq_sub_of_subgraphStrip_eq hfg hf₁g₁ heq])

private lemma stripContentFun_sigmaAdditive {X : Type*} {L : Set (X → ℝ≥0)}
    (hL : IsIntegrationLattice L) {I : (X → ℝ≥0) → ℝ≥0} (hI : IsIntegrationOperator L I)
    (u : ℕ → Set (X × ℝ≥0))
    (hu : ∀ n, u n ∈ {s : Set (X × ℝ≥0) | ∃ f ∈ L, ∃ g ∈ L, f ≤ g ∧ s = subgraphStrip f g})
    (hdisj : Pairwise (Disjoint on u))
    (hU : (⋃ n, u n) ∈
      {s : Set (X × ℝ≥0) | ∃ f ∈ L, ∃ g ∈ L, f ≤ g ∧ s = subgraphStrip f g}) :
    stripContentFun L I (⋃ n, u n) = ∑' n, stripContentFun L I (u n) := by
  classical
  rcases hU with ⟨f, hf, g, hg, hfg, hU_eq⟩; choose fn hfn gn hgn hfgn hu_eq using hu
  have hsum_I := hI.map_hasSum (fun n ↦ gn n - fn n) (g - f)
    (fun n ↦ hL.sub_mem_of_le (hfn n) (hgn n) (hfgn n)) (hL.sub_mem_of_le hf hg hfg)
    (hasSum_sub_of_iUnion_subgraphStrip hfg hfgn
      (fun m n hmn ↦ by simpa [Function.onFun, ← hu_eq m, ← hu_eq n] using hdisj hmn)
      (by rw [← hU_eq]; exact iUnion_congr fun n ↦ (hu_eq n).symm))
  rw [hU_eq, stripContentFun_apply hf hg hfg, ← (ENNReal.hasSum_coe.mpr hsum_I).tsum_eq]
  exact tsum_congr fun n ↦ by rw [hu_eq n, stripContentFun_apply (hfn n) (hgn n) (hfgn n)]

private lemma stripContentFun_empty {X : Type*} {L : Set (X → ℝ≥0)} (hL : IsIntegrationLattice L)
    {I : (X → ℝ≥0) → ℝ≥0} (hI : IsIntegrationOperator L I) : stripContentFun L I ∅ = 0 := by
  rw [show (∅ : Set (X × ℝ≥0)) = subgraphStrip 0 0 by ext p; simp [subgraphStrip],
    stripContentFun_apply hL.zero_mem hL.zero_mem le_rfl,
    show (0 : X → ℝ≥0) - 0 = 0 from by funext x; simp, hI.map_zero hL.zero_mem, ENNReal.coe_zero]

private noncomputable def stripContent {X : Type*} {L : Set (X → ℝ≥0)}
    (hL : IsIntegrationLattice L) {I : (X → ℝ≥0) → ℝ≥0} (hI : IsIntegrationOperator L I) :
    AddContent ℝ≥0∞ {s : Set (X × ℝ≥0) | ∃ f ∈ L, ∃ g ∈ L, f ≤ g ∧ s = subgraphStrip f g} where
  toFun := stripContentFun L I
  empty' := stripContentFun_empty hL hI
  sUnion' J hJ hJ_disj hJU := by
    classical
    let e := J.equivFin
    let u : ℕ → Set (X × ℝ≥0) := fun k ↦ if hk : k < J.card then (e.symm ⟨k, hk⟩).1 else ∅
    have hu_mem : ∀ k, u k ∈
        {s : Set (X × ℝ≥0) | ∃ f ∈ L, ∃ g ∈ L, f ≤ g ∧ s = subgraphStrip f g} := fun k ↦ by
      by_cases hk : k < J.card
      · simp only [u, hk, ↓reduceDIte]; exact hJ (e.symm ⟨k, hk⟩).2
      · simp only [u, hk, ↓reduceDIte]; exact (isSetSemiring_subgraphStrip hL).empty_mem
    have hu_disj : Pairwise (Disjoint on u) := fun i j hij ↦ by
      dsimp [Function.onFun, u]; split_ifs with hi hj
      · exact hJ_disj (e.symm ⟨i, hi⟩).2 (e.symm ⟨j, hj⟩).2 fun heq ↦
          hij (by simpa using congrArg Fin.val (e.symm.injective (Subtype.ext heq)))
      all_goals simp
    have hu_union : (⋃ k, u k) = ⋃₀ ↑J := by
      ext p; simp only [Set.mem_iUnion, Set.mem_sUnion, Finset.mem_coe, u]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨s, hs, hps⟩ ↦ ⟨(e ⟨s, hs⟩).1, ?_⟩⟩
      · by_cases hkc : k < J.card
        · simp only [hkc, ↓reduceDIte] at hk; exact ⟨_, (e.symm ⟨k, hkc⟩).2, hk⟩
        · simp only [hkc, ↓reduceDIte] at hk; exact False.elim hk
      · simp only [(e ⟨s, hs⟩).2, ↓reduceDIte]; simpa using hps
    rw [← hu_union, stripContentFun_sigmaAdditive hL hI u hu_mem hu_disj (hu_union ▸ hJU),
      tsum_eq_sum (s := Finset.range J.card)]
    · rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_coe_sort J]
      exact Fintype.sum_equiv e.symm _ _ fun k ↦ by simp [u, k.isLt]
    · intro k hk; simp [u, Finset.mem_range.not.mp hk, stripContentFun_empty hL hI]

private noncomputable def indicatorApprox {X : Type*} (f : X → ℝ≥0) (r : ℝ≥0) (n : ℕ) :
    X → ℝ≥0 := ((n : ℝ≥0) • ((f ⊔ fun _ ↦ r) - f)) ⊓ 1

private lemma indicatorApprox_mem {X : Type*} {L : Set (X → ℝ≥0)} (hL : IsIntegrationLattice L)
    {f : X → ℝ≥0} (hf : f ∈ L) (r : ℝ≥0) (n : ℕ) : indicatorApprox f r n ∈ L :=
  hL.inf_mem (hL.smul_mem n (hL.sub_mem_of_le hf (hL.sup_mem hf (hL.const_mem r)) le_sup_left))
    hL.one_mem

private lemma indicatorApprox_spec {X : Type*} (f : X → ℝ≥0) (r : ℝ≥0) :
    Monotone (indicatorApprox f r) ∧
    (∀ s : ℝ≥0,
      (⋃ n, subgraphStrip 0 (s • indicatorApprox f r n)) = {x | f x < r} ×ˢ Set.Iio s) ∧
    (∀ x, ⨆ n, (indicatorApprox f r n x : ℝ≥0∞) = ({x | f x < r}).indicator 1 x) := by
  have h_ex : ∀ {x}, f x < r → ∃ n : ℕ, indicatorApprox f r n x = 1 := fun {x} hfr ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 : ℝ) / ((r : ℝ) - f x))
    have hn' : 1 ≤ (n : ℝ≥0) * (r - f x) := by
      exact_mod_cast (div_lt_iff₀ (sub_pos.mpr (NNReal.coe_lt_coe.mpr hfr))).mp hn |>.le
    exact ⟨n, by simp [indicatorApprox, sup_eq_right.mpr hfr.le, hn']⟩
  refine ⟨fun m n hmn x ↦ inf_le_inf_right 1
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) bot_le), fun s ↦ ?_, fun x ↦ ?_⟩
  · ext ⟨x, t⟩; simp only [Set.mem_iUnion, subgraphStrip, Pi.zero_apply, mem_ofPred_eq,
      Pi.smul_apply, smul_eq_mul, Set.mem_prod, Set.mem_Iio]
    refine ⟨fun ⟨n, _, htn⟩ ↦ ?_, fun ⟨hfr, hts⟩ ↦
      let ⟨n, hn⟩ := h_ex hfr; ⟨n, bot_le, by simpa [hn] using hts⟩⟩
    have hpos : 0 < indicatorApprox f r n x := by
      by_contra! h0; rw [le_zero_iff.mp h0, mul_zero] at htn; exact not_lt_zero htn
    refine ⟨?_, lt_of_lt_of_le htn (mul_le_of_le_one_right bot_le inf_le_right)⟩
    by_contra! hle; simp [indicatorApprox, tsub_eq_zero_of_le (sup_le le_rfl hle)] at hpos
  · by_cases hfr : f x < r
    · rw [Set.indicator_of_mem hfr, Pi.one_apply]; obtain ⟨n, hn⟩ := h_ex hfr
      exact le_antisymm (iSup_le fun _ ↦ ENNReal.coe_le_one_iff.mpr inf_le_right)
        (le_iSup_of_le n (by simp [hn]))
    · rw [Set.indicator_of_notMem hfr]
      simp [indicatorApprox, tsub_eq_zero_of_le (sup_le le_rfl (not_lt.mp hfr))]

private lemma measurable_of_forall_lt {α : Type*} (m : MeasurableSpace α) (f : α → ℝ≥0)
    (hf : ∀ r : ℝ≥0, MeasurableSet[m] {x | f x < r}) : Measurable[m] f := by
  have hb : @Measurable α ℝ≥0 m (borel ℝ≥0) f := by
    rw [borel_eq_generateFrom_Iio ℝ≥0]
    exact @measurable_generateFrom α ℝ≥0 m _ f fun _ ⟨r, hr⟩ ↦ hr ▸ hf r
  rwa [← BorelSpace.measurable_eq (α := ℝ≥0)] at hb

private lemma prod_le_generateFrom_subgraphStrip {X : Type*} {L : Set (X → ℝ≥0)}
    (hL : IsIntegrationLattice L) :
    @Prod.instMeasurableSpace X ℝ≥0 (sigmaAlgebra L) inferInstance ≤
      MeasurableSpace.generateFrom
        {s : Set (X × ℝ≥0) | ∃ f ∈ L, ∃ g ∈ L, f ≤ g ∧ s = subgraphStrip f g} := by
  let mS := MeasurableSpace.generateFrom
    {s : Set (X × ℝ≥0) | ∃ f ∈ L, ∃ g ∈ L, f ≤ g ∧ s = subgraphStrip f g}
  have hstrip : ∀ f ∈ L, ∀ r s : ℝ≥0, MeasurableSet[mS] ({x | f x < r} ×ˢ Set.Iio s) :=
    fun f hf r s ↦ by
      rw [← (indicatorApprox_spec f r).2.1 s]
      exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨0, hL.zero_mem, _, hL.smul_mem s (indicatorApprox_mem hL hf r n), bot_le, rfl⟩
  have hfst : @Measurable (X × ℝ≥0) X mS (sigmaAlgebra L) Prod.fst := by
    rw [measurable_iff_le_map, sigmaAlgebra_le_iff]; intro f hf
    refine measurable_of_forall_lt _ (fun p : X × ℝ≥0 ↦ f p.1) fun r ↦ ?_
    have heq : {p : X × ℝ≥0 | f p.1 < r} = ⋃ k : ℕ, ({x | f x < r} ×ˢ Set.Iio (k : ℝ≥0)) := by
      ext ⟨x, t⟩; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Iio]
      exact ⟨fun hfx ↦ let ⟨k, hk⟩ := exists_nat_gt (t : ℝ); ⟨k, hfx, by exact_mod_cast hk⟩,
        fun ⟨_, hfx, _⟩ ↦ hfx⟩
    rw [heq]; exact MeasurableSet.iUnion fun k ↦ hstrip f hf r k
  have hsnd : @Measurable (X × ℝ≥0) ℝ≥0 mS inferInstance Prod.snd :=
    measurable_of_forall_lt mS Prod.snd fun s ↦ by
      rw [show {p : X × ℝ≥0 | p.2 < s} = {x | (0 : X → ℝ≥0) x < 1} ×ˢ Set.Iio s by
        ext ⟨x, t⟩; simp]
      exact hstrip 0 hL.zero_mem 1 s
  exact sup_le hfst.comap_le hsnd.comap_le

private lemma isPiSystem_lt_of_isIntegrationLattice {X : Type*} {L : Set (X → ℝ≥0)}
    (hL : IsIntegrationLattice L) :
    IsPiSystem {s : Set X | ∃ f ∈ L, ∃ r : ℝ≥0, s = {x | f x < r}} := by
  rintro _ ⟨f, hf, r, rfl⟩ _ ⟨g, hg, s, rfl⟩ _
  rcases eq_or_ne r 0 with rfl | hr; · exact ⟨_, hL.one_mem, 0, by ext x; simp⟩
  rcases eq_or_ne s 0 with rfl | hs; · exact ⟨_, hL.one_mem, 0, by ext x; simp⟩
  refine ⟨(r⁻¹ • f) ⊔ (s⁻¹ • g), hL.sup_mem (hL.smul_mem r⁻¹ hf) (hL.smul_mem s⁻¹ hg), 1, ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.sup_apply, Pi.smul_apply,
    smul_eq_mul, sup_lt_iff]
  rw [inv_mul_lt_iff₀ (pos_iff_ne_zero.mpr hr), mul_one,
    inv_mul_lt_iff₀ (pos_iff_ne_zero.mpr hs), mul_one]

private lemma sigmaAlgebra_eq_generateFrom_lt {X : Type*} (L : Set (X → ℝ≥0)) :
    sigmaAlgebra L =
      MeasurableSpace.generateFrom {s : Set X | ∃ f ∈ L, ∃ r : ℝ≥0, s = {x | f x < r}} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [sigmaAlgebra_le_iff]; intro f hf
    exact measurable_of_forall_lt _ f fun r ↦
      MeasurableSpace.measurableSet_generateFrom ⟨f, hf, r, rfl⟩
  · rintro _ ⟨f, hf, r, rfl⟩
    exact (measurable_of_mem_sigmaAlgebra hf)
      (by exact measurableSet_Iio : MeasurableSet (Set.Iio r))

private noncomputable def dyadicApprox (y : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  if y < (2 : ℝ≥0) ^ n then dyadicFloor y n else 0

private lemma dyadicApprox_mono (y : ℝ≥0) : Monotone (dyadicApprox y) :=
  monotone_nat_of_le_succ fun n ↦ by
    by_cases h1 : y < (2 : ℝ≥0) ^ n <;> by_cases h2 : y < (2 : ℝ≥0) ^ (n + 1) <;>
      simp only [dyadicApprox, h1, h2, ↓reduceIte]
    · exact dyadicFloor_mono y n.le_succ
    · exact absurd (h1.trans_le (pow_le_pow_right₀ one_le_two n.le_succ)) h2
    · exact bot_le
    · exact le_rfl

private lemma iSup_dyadicApprox (y : ℝ≥0) : ⨆ n, (dyadicApprox y n : ℝ≥0∞) = y := by
  have ht : Tendsto (dyadicApprox y) atTop (𝓝 y) := by
    refine (tendsto_dyadicFloor y).congr' ?_
    have hgt := (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two).eventually_gt_atTop
      (y : ℝ)
    filter_upwards [hgt] with n hn
    have hlt : y < (2 : ℝ≥0) ^ n := by exact_mod_cast hn
    simp [dyadicApprox, hlt]
  have hle : ∀ n, (dyadicApprox y n : ℝ≥0∞) ≤ y := fun n ↦ ENNReal.coe_le_coe.mpr <| by
    dsimp [dyadicApprox]; split_ifs
    · exact dyadicFloor_le y n
    · exact bot_le
  exact le_antisymm (iSup_le hle)
    (le_of_tendsto (ENNReal.continuous_coe.continuousAt.tendsto.comp ht)
      (Eventually.of_forall fun n ↦ le_iSup (fun k ↦ (dyadicApprox y k : ℝ≥0∞)) n))

private lemma lintegral_dyadic_eq {X : Type*} {L : Set (X → ℝ≥0)} (hL : IsIntegrationLattice L)
    {I : (X → ℝ≥0) → ℝ≥0} (hI : IsIntegrationOperator L I) (f : X → ℝ≥0) (hf : f ∈ L)
    [mS : MeasurableSpace (X × ℝ≥0)]
    (hmS : mS = MeasurableSpace.generateFrom
      {s : Set (X × ℝ≥0) | ∃ f ∈ L, ∃ g ∈ L, f ≤ g ∧ s = subgraphStrip f g})
    (ρ : Measure (X × ℝ≥0))
    (hρ_eq : ∀ s ∈ {s : Set (X × ℝ≥0) | ∃ f ∈ L, ∃ g ∈ L, f ≤ g ∧ s = subgraphStrip f g},
      ρ s = stripContent hL hI s)
    (μ : @Measure X (sigmaAlgebra L)) [IsProbabilityMeasure μ]
    (hμ_prod_lt : ∀ g ∈ L, ∀ r s : ℝ≥0,
      ρ ({x | g x < r} ×ˢ Set.Iio s) = (s : ℝ≥0∞) * μ {x | g x < r}) :
    ∫⁻ x, (f x : ℝ≥0∞) ∂μ = (I f : ℝ≥0∞) := by
  have hp : @Prod.instMeasurableSpace X ℝ≥0 (sigmaAlgebra L) inferInstance ≤ mS :=
    hmS ▸ prod_le_generateFrom_subgraphStrip hL
  have hρ_prod_Ico : ∀ r₁ r₂ s : ℝ≥0, r₁ ≤ r₂ →
      ρ ({x | r₁ ≤ f x ∧ f x < r₂} ×ˢ Set.Iio s) =
        (s : ℝ≥0∞) * μ {x | r₁ ≤ f x ∧ f x < r₂} := fun r₁ r₂ s hr ↦ by
    let E := {x | r₁ ≤ f x ∧ f x < r₂}; let A₁ := {x | f x < r₁}; let A₂ := {x | f x < r₂}
    have hA₁ : MeasurableSet[sigmaAlgebra L] A₁ :=
      (measurable_of_mem_sigmaAlgebra hf) measurableSet_Iio
    have hdisj : Disjoint E A₁ := Set.disjoint_iff.mpr fun _ ⟨⟨h1, _⟩, h2⟩ ↦ not_lt_of_ge h1 h2
    have hunion : E ∪ A₁ = A₂ := by
      ext x; simp only [E, A₁, A₂, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.right (fun hlt ↦ hlt.trans_le hr),
        fun h2 ↦ (le_or_gt r₁ (f x)).imp (fun h1 ↦ ⟨h1, h2⟩) id⟩
    have hρ_add : ρ (A₂ ×ˢ Set.Iio s) = ρ (E ×ˢ Set.Iio s) + ρ (A₁ ×ˢ Set.Iio s) := by
      rw [show A₂ ×ˢ Set.Iio s = (E ×ˢ Set.Iio s) ∪ (A₁ ×ˢ Set.Iio s) by
        rw [← Set.union_prod, hunion]]
      exact measure_union
        (Set.disjoint_iff.mpr fun ⟨x, _⟩ ⟨hx1, hx2⟩ ↦ Set.disjoint_iff.mp hdisj ⟨hx1.1, hx2.1⟩)
        (hp _ (@MeasurableSet.prod X ℝ≥0 (sigmaAlgebra L) inferInstance A₁ (Set.Iio s)
          hA₁ measurableSet_Iio))
    rw [hμ_prod_lt f hf r₂ s, hμ_prod_lt f hf r₁ s,
      show μ A₂ = μ E + μ A₁ from hunion ▸ @measure_union X (sigmaAlgebra L) μ E A₁ hdisj hA₁,
      mul_add, add_comm ((s : ℝ≥0∞) * μ E), add_comm (ρ (E ×ˢ Set.Iio s))] at hρ_add
    exact ((ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (@measure_ne_top X (sigmaAlgebra L) μ _ A₁))).mp hρ_add).symm
  let a : ℕ → ℕ → ℝ≥0 := fun n k ↦ (k : ℝ≥0) / 2 ^ n
  let A : ℕ → ℕ → Set X := fun n k ↦ {x | a n k ≤ f x ∧ f x < a n (k + 1)}
  let s : ℕ → X → ℝ≥0∞ := fun n x ↦
    ∑ k ∈ Finset.range (4 ^ n), (A n k).indicator (fun _ ↦ (a n k : ℝ≥0∞)) x
  let B : ℕ → Set (X × ℝ≥0) := fun n ↦ ⋃ k ∈ Finset.range (4 ^ n), A n k ×ˢ Set.Iio (a n k)
  have hA_meas : ∀ n k, MeasurableSet[sigmaAlgebra L] (A n k) := fun _ _ ↦
    (measurable_of_mem_sigmaAlgebra hf) measurableSet_Ico
  have hA_disj : ∀ n, Pairwise (Disjoint on A n) := fun n i j hij ↦ by
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (hij.lt_or_gt.resolve_left hlt)).symm
    dsimp [Function.onFun]; rw [Set.disjoint_iff]; rintro x ⟨⟨_, hxi⟩, ⟨hxj, _⟩⟩
    exact not_lt_of_ge (hxj.trans' (by dsimp [a]; gcongr; exact_mod_cast Nat.succ_le_of_lt hlt)) hxi
  have hfloor_mem : ∀ {n x}, f x < (2 : ℝ≥0) ^ n →
      let k := Nat.floor ((f x : ℝ) * 2 ^ n); k < 4 ^ n ∧ x ∈ A n k := fun {n x} hlt ↦ by
    refine ⟨?_, dyadicFloor_le (f x) n, dyadicFloor_lt_succ (f x) n⟩
    rw [← Nat.cast_lt (α := ℝ), show ((4 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by
      push_cast; rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]]
    exact (Nat.floor_le (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right (by exact_mod_cast hlt) (by positivity))
  have hs_ind (n : ℕ) (x : X) (k : ℕ) (hk : k < 4 ^ n) (hxA : x ∈ A n k) :
      s n x = (a n k : ℝ≥0∞) := by
    dsimp [s]; rw [Finset.sum_eq_single k (fun j _ hj ↦ by
      simp [Set.indicator_of_notMem (fun hxj ↦ Set.disjoint_iff.mp (hA_disj n hj) ⟨hxj, hxA⟩)])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot), Set.indicator_of_mem hxA]
  have hs_eq_dyadic : ∀ n x, s n x = (dyadicApprox (f x) n : ℝ≥0∞) := fun n x ↦ by
    dsimp [dyadicApprox]; split_ifs with hlt
    · obtain ⟨hk_lt, hxA⟩ := hfloor_mem hlt; exact hs_ind n x _ hk_lt hxA
    · have hnot : ∀ k < 4 ^ n, x ∉ A n k := fun k hk ⟨_, hlt'⟩ ↦ by
        have hle : a n (k + 1) ≤ (2 : ℝ≥0) ^ n := by
          dsimp [a]; rw [div_le_iff₀ (by positivity)]
          calc ((k + 1 : ℕ) : ℝ≥0) ≤ 4 ^ n := by exact_mod_cast Nat.succ_le_of_lt hk
            _ = (2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ n := by rw [show (4 : ℝ≥0) = 2 * 2 by norm_num, mul_pow]
        exact not_lt_of_ge ((not_lt.mp hlt).trans' hle) hlt'
      simp only [s, ENNReal.coe_zero]
      exact Finset.sum_eq_zero fun k hk ↦
        by simp [Set.indicator_of_notMem (hnot k (Finset.mem_range.mp hk))]
  have hB_iff : ∀ n x t, (x, t) ∈ B n ↔ (t : ℝ≥0∞) < s n x := fun n x t ↦ by
    simp only [B, Set.mem_iUnion, Finset.mem_range, Set.mem_prod, Set.mem_Iio, exists_prop]
    refine ⟨fun ⟨k, hk, hxA, htk⟩ ↦ by rwa [hs_ind n x k hk hxA, ENNReal.coe_lt_coe], fun hts ↦ ?_⟩
    rw [hs_eq_dyadic, ENNReal.coe_lt_coe] at hts
    have hlt : f x < (2 : ℝ≥0) ^ n := by
      by_contra! hge; simp [dyadicApprox, not_lt.mpr hge] at hts
    obtain ⟨hk_lt, hxA⟩ := hfloor_mem hlt
    exact ⟨Nat.floor ((f x : ℝ) * 2 ^ n), hk_lt, hxA,
      by simpa [dyadicApprox, dyadicFloor, hlt, a] using hts⟩
  have hs_mono : Monotone s := fun m n hmn x ↦ by
    simp only [hs_eq_dyadic]; exact ENNReal.coe_le_coe.mpr (dyadicApprox_mono (f x) hmn)
  have hB_mono : Monotone B := fun m n hmn ⟨x, t⟩ hxt ↦
    (hB_iff n x t).mpr (lt_of_lt_of_le ((hB_iff m x t).mp hxt) (hs_mono hmn x))
  have hs_sup : ∀ x, ⨆ n, s n x = (f x : ℝ≥0∞) := fun x ↦ by
    simp_rw [hs_eq_dyadic]; exact iSup_dyadicApprox (f x)
  have hB_eq : ∀ n, ρ (B n) = ∫⁻ x, s n x ∂μ := fun n ↦ by
    have hdp : (Finset.range (4 ^ n) : Set ℕ).PairwiseDisjoint
        (fun k ↦ A n k ×ˢ Set.Iio (a n k)) := fun i _ j _ hij ↦ Set.disjoint_iff.mpr
      fun ⟨x, _⟩ ⟨⟨hi, _⟩, ⟨hj, _⟩⟩ ↦ Set.disjoint_iff.mp (hA_disj n hij) ⟨hi, hj⟩
    rw [measure_biUnion_finset hdp fun k _ ↦ hp _ (@MeasurableSet.prod X ℝ≥0 (sigmaAlgebra L)
      inferInstance _ _ (hA_meas n k) measurableSet_Iio)]
    calc ∑ k ∈ Finset.range (4 ^ n), ρ (A n k ×ˢ Set.Iio (a n k))
        = ∑ k ∈ Finset.range (4 ^ n), (a n k : ℝ≥0∞) * μ (A n k) :=
          Finset.sum_congr rfl fun k _ ↦ hρ_prod_Ico (a n k) (a n (k + 1)) (a n k)
            (by dsimp [a]; gcongr; exact Nat.le_succ k)
      _ = ∑ k ∈ Finset.range (4 ^ n), ∫⁻ x, (A n k).indicator (fun _ ↦ (a n k : ℝ≥0∞)) x ∂μ :=
          Finset.sum_congr rfl fun k _ ↦ (@lintegral_indicator_const X (sigmaAlgebra L) μ (A n k)
            (hA_meas n k) (a n k : ℝ≥0∞)).symm
      _ = ∫⁻ x, s n x ∂μ := (@lintegral_finsetSum X ℕ (sigmaAlgebra L) μ (Finset.range (4 ^ n))
          (fun k x ↦ (A n k).indicator (fun _ ↦ (a n k : ℝ≥0∞)) x) (fun k _ ↦
            (measurable_const : Measurable[sigmaAlgebra L] _).indicator (hA_meas n k))).symm
  calc ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ∫⁻ x, ⨆ n, s n x ∂μ := by simp_rw [hs_sup]
    _ = ⨆ n, ∫⁻ x, s n x ∂μ := @lintegral_iSup X (sigmaAlgebra L) μ s
        (fun n ↦ Finset.measurable_fun_sum _ fun k _ ↦
          (measurable_const : Measurable[sigmaAlgebra L] _).indicator (hA_meas n k)) hs_mono
    _ = ρ (⋃ n, B n) := by simp_rw [← hB_eq]; exact hB_mono.measure_iUnion.symm
    _ = stripContentFun L I (subgraphStrip 0 f) := by
        have hBu : ⋃ n, B n = subgraphStrip 0 f := by
          ext ⟨x, t⟩
          simp only [Set.mem_iUnion, hB_iff, subgraphStrip, Pi.zero_apply, mem_ofPred_eq]
          rw [← ENNReal.coe_lt_coe, ← hs_sup x, lt_iSup_iff]
          exact ⟨fun ⟨n, hn⟩ ↦ ⟨bot_le, ⟨n, hn⟩⟩, fun ⟨_, hn⟩ ↦ hn⟩
        rw [hBu]; exact hρ_eq _ ⟨0, hL.zero_mem, f, hf, bot_le, rfl⟩
    _ = (I f : ℝ≥0∞) := by
        rw [stripContentFun_apply hL.zero_mem hf bot_le, show f - 0 = f from by funext x; simp]

private lemma existsUnique_probabilityMeasure_aux {X : Type*} {L : Set (X → ℝ≥0)}
    (hL : IsIntegrationLattice L) {I : (X → ℝ≥0) → ℝ≥0} (hI : IsIntegrationOperator L I)
    [mS : MeasurableSpace (X × ℝ≥0)]
    (hmS : mS = MeasurableSpace.generateFrom
      {s : Set (X × ℝ≥0) | ∃ f ∈ L, ∃ g ∈ L, f ≤ g ∧ s = subgraphStrip f g}) :
    ∃! μ : @Measure X (sigmaAlgebra L),
      @IsProbabilityMeasure X (sigmaAlgebra L) μ ∧
        ∀ f ∈ L, ∫⁻ x, (f x : ℝ≥0∞) ∂μ = (I f : ℝ≥0∞) := by
  let E : ℕ → Set (X × ℝ≥0) := fun n ↦ subgraphStrip 0 (fun _ ↦ (n + 1 : ℝ≥0))
  obtain ⟨ρ, ⟨_, hρ_eq⟩, _⟩ := existsUnique_sigmaFinite_measure_aux hmS
    (isSetSemiring_subgraphStrip hL) E
    (fun n ↦ ⟨0, hL.zero_mem, fun _ ↦ (n + 1 : ℝ≥0), hL.const_mem (n + 1), bot_le, rfl⟩)
    (Set.eq_univ_iff_forall.mpr fun ⟨_, t⟩ ↦ let ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
      Set.mem_iUnion.mpr ⟨n, bot_le, by
        change t < (n : ℝ≥0) + 1; exact_mod_cast hn.trans (lt_add_one (n : ℝ))⟩)
    (stripContent hL hI) (stripContentFun_sigmaAdditive hL hI)
    (by rintro _ ⟨f, hf, g, hg, hfg, rfl⟩; change stripContentFun L I (subgraphStrip f g) ≠ ⊤
        rw [stripContentFun_apply hf hg hfg]; exact ENNReal.coe_ne_top)
  have hfst : @Measurable (X × ℝ≥0) X mS (sigmaAlgebra L) Prod.fst :=
    (@measurable_fst X ℝ≥0 (sigmaAlgebra L) inferInstance).mono
      (hmS ▸ prod_le_generateFrom_subgraphStrip hL) le_rfl
  let μ : @Measure X (sigmaAlgebra L) := @Measure.map (X × ℝ≥0) X mS (sigmaAlgebra L) Prod.fst
    (ρ.restrict (Set.univ ×ˢ Set.Iio (1 : ℝ≥0)))
  have hμ_apply : ∀ {A : Set X}, MeasurableSet[sigmaAlgebra L] A →
      μ A = ρ (A ×ˢ Set.Iio (1 : ℝ≥0)) := fun {A} hA ↦ by
    rw [@Measure.map_apply (X × ℝ≥0) X mS (sigmaAlgebra L) _ Prod.fst hfst A hA,
      Measure.restrict_apply (hfst hA)]; congr 1; ext ⟨x, t⟩; simp
  have hμ_prob : @IsProbabilityMeasure X (sigmaAlgebra L) μ := ⟨by
    rw [hμ_apply (@MeasurableSet.univ X (sigmaAlgebra L)),
      show (Set.univ : Set X) ×ˢ Set.Iio (1 : ℝ≥0) = subgraphStrip 0 (fun _ : X ↦ 1) by
        ext ⟨x, t⟩; simp [subgraphStrip],
      hρ_eq _ ⟨0, hL.zero_mem, fun _ ↦ 1, hL.one_mem, bot_le, rfl⟩]
    change stripContentFun L I (subgraphStrip 0 (fun _ ↦ 1)) = 1
    rw [stripContentFun_apply hL.zero_mem hL.one_mem bot_le,
      show (fun _ : X ↦ (1 : ℝ≥0)) - 0 = fun _ ↦ 1 from by funext x; simp,
      hI.map_one, ENNReal.coe_one]⟩
  have hμ_prod_lt : ∀ f ∈ L, ∀ r s : ℝ≥0,
      ρ ({x | f x < r} ×ˢ Set.Iio s) = (s : ℝ≥0∞) * μ {x | f x < r} := fun f hf r s ↦ by
    obtain ⟨hmono, hunion, _⟩ := indicatorApprox_spec f r
    have h_calc : ∀ c : ℝ≥0, ρ ({x | f x < r} ×ˢ Set.Iio c) =
        (c : ℝ≥0∞) * ⨆ n, (I (indicatorApprox f r n) : ℝ≥0∞) := fun c ↦ by
      rw [← hunion c, (show Monotone (fun n ↦ subgraphStrip 0 (c • indicatorApprox f r n)) from
        fun _ _ hmn ⟨x, _⟩ ht ↦ ⟨bot_le, lt_of_lt_of_le ht.2
          (mul_le_mul_of_nonneg_left (hmono hmn x) bot_le)⟩).measure_iUnion]
      have hterm : ∀ n, ρ (subgraphStrip 0 (c • indicatorApprox f r n)) =
          (c : ℝ≥0∞) * (I (indicatorApprox f r n) : ℝ≥0∞) := fun n ↦ by
        have hmem := hL.smul_mem c (indicatorApprox_mem hL hf r n)
        rw [hρ_eq _ ⟨0, hL.zero_mem, _, hmem, bot_le, rfl⟩]
        change stripContentFun L I (subgraphStrip 0 (c • indicatorApprox f r n)) = _
        rw [stripContentFun_apply hL.zero_mem hmem bot_le,
          show c • indicatorApprox f r n - 0 = c • indicatorApprox f r n from by funext x; simp,
          hI.map_smul hL c (indicatorApprox_mem hL hf r n), ENNReal.coe_mul]
      simp_rw [hterm, ENNReal.mul_iSup]
    have h_meas_lt : MeasurableSet[sigmaAlgebra L] {x | f x < r} :=
      (measurable_of_mem_sigmaAlgebra hf) measurableSet_Iio
    rw [h_calc s, hμ_apply h_meas_lt, h_calc 1, ENNReal.coe_one, one_mul]
  have hμ_int : ∀ f ∈ L, ∫⁻ x, (f x : ℝ≥0∞) ∂μ = (I f : ℝ≥0∞) := fun f hf ↦
    lintegral_dyadic_eq hL hI f hf hmS ρ hρ_eq μ hμ_prod_lt
  refine ⟨μ, ⟨hμ_prob, hμ_int⟩, fun μ' ⟨hμ'_prob, hμ'_int⟩ ↦ ?_⟩
  refine @ext_of_generate_finite X (sigmaAlgebra L) μ' μ
    {s : Set X | ∃ f ∈ L, ∃ r : ℝ≥0, s = {x | f x < r}} (sigmaAlgebra_eq_generateFrom_lt L)
    (isPiSystem_lt_of_isIntegrationLattice hL) _ ?_
    (by simp [@measure_univ X (sigmaAlgebra L) μ' hμ'_prob,
      @measure_univ X (sigmaAlgebra L) μ hμ_prob])
  rintro _ ⟨f, hf, r, rfl⟩; obtain ⟨hmono, _, hsup⟩ := indicatorApprox_spec f r
  have h_eq : ∀ (ν : @Measure X (sigmaAlgebra L)),
      (∀ g ∈ L, ∫⁻ x, (g x : ℝ≥0∞) ∂ν = (I g : ℝ≥0∞)) →
      ν {x | f x < r} = ⨆ n, (I (indicatorApprox f r n) : ℝ≥0∞) := fun ν hν ↦ by
    rw [← @lintegral_indicator_one X (sigmaAlgebra L) ν {x | f x < r}
      ((measurable_of_mem_sigmaAlgebra hf) measurableSet_Iio)]
    simp_rw [← hsup]
    rw [@lintegral_iSup X (sigmaAlgebra L) ν (fun n x ↦ (indicatorApprox f r n x : ℝ≥0∞))
      (fun n ↦ measurable_coe_nnreal_ennreal.comp
        (measurable_of_mem_sigmaAlgebra (indicatorApprox_mem hL hf r n)))
      (fun _ _ hmn x ↦ ENNReal.coe_le_coe.mpr (hmono hmn x))]
    exact iSup_congr fun n ↦ hν _ (indicatorApprox_mem hL hf r n)
  rw [h_eq μ' hμ'_int, h_eq μ hμ_int]

/-- **Daniell–Stone representation theorem on integration lattices**: every integration operator
`I` on an integration lattice `L` is represented by a unique probability measure `μ` on
`(X, sigmaAlgebra L)` satisfying `∫⁻ x, (f x : ℝ≥0∞) ∂μ = (I f : ℝ≥0∞)` for all `f ∈ L`. -/
theorem existsUnique_probabilityMeasure_of_isIntegrationLattice {X : Type*} {L : Set (X → ℝ≥0)}
    (hL : IsIntegrationLattice L) {I : (X → ℝ≥0) → ℝ≥0} (hI : IsIntegrationOperator L I) :
    ∃! μ : @Measure X (sigmaAlgebra L),
      @IsProbabilityMeasure X (sigmaAlgebra L) μ ∧
        ∀ f ∈ L, ∫⁻ x, (f x : ℝ≥0∞) ∂μ = (I f : ℝ≥0∞) :=
  @existsUnique_probabilityMeasure_aux X L hL I hI (MeasurableSpace.generateFrom _) rfl

/-- Auxiliary bridge connecting `lintegral` representation of `f ∈ L` to Bochner `Integrable`
and `integral` values. -/
theorem integral_eq_of_lintegral_eq {X : Type*} {L : Set (X → ℝ≥0)} {I : (X → ℝ≥0) → ℝ≥0}
    {μ : @Measure X (sigmaAlgebra L)} {f : X → ℝ≥0} (hf : f ∈ L)
    (hμ : ∫⁻ x, (f x : ℝ≥0∞) ∂μ = (I f : ℝ≥0∞)) :
    Integrable (fun x ↦ (f x : ℝ)) μ ∧ ∫ x, (f x : ℝ) ∂μ = (I f : ℝ) := by
  have hint : Integrable (fun x ↦ (f x : ℝ)) μ :=
    ⟨(NNReal.continuous_coe.measurable.comp
        (measurable_of_mem_sigmaAlgebra hf)).aestronglyMeasurable,
      by change ∫⁻ x, ‖(f x : ℝ)‖ₑ ∂μ < ⊤
         simp_rw [NNReal.eNorm_eq]; rw [hμ]; exact ENNReal.coe_lt_top⟩
  refine ⟨hint, ?_⟩
  have hcoe := @lintegral_coe_eq_integral X (sigmaAlgebra L) μ f hint
  rw [hμ, ← ENNReal.ofReal_coe_nnreal] at hcoe
  exact ((ENNReal.ofReal_eq_ofReal_iff (I f).coe_nonneg
    (integral_nonneg fun x ↦ (f x).coe_nonneg)).mp hcoe).symm

private lemma existsUnique_integral_of_lintegral {X : Type*} {L : Set (X → ℝ≥0)}
    {I : (X → ℝ≥0) → ℝ≥0}
    (h : ∃! μ : @Measure X (sigmaAlgebra L),
      @IsProbabilityMeasure X (sigmaAlgebra L) μ ∧
        ∀ f ∈ L, ∫⁻ x, (f x : ℝ≥0∞) ∂μ = (I f : ℝ≥0∞)) :
    ∃! μ : @Measure X (sigmaAlgebra L),
      @IsProbabilityMeasure X (sigmaAlgebra L) μ ∧
        ∀ f ∈ L, Integrable (fun x ↦ (f x : ℝ)) μ ∧ ∫ x, (f x : ℝ) ∂μ = (I f : ℝ) := by
  obtain ⟨μ, ⟨hμ_prob, hμ_int⟩, hμ_uniq⟩ := h
  refine ⟨μ, ⟨hμ_prob, fun f hf ↦ integral_eq_of_lintegral_eq hf (hμ_int f hf)⟩,
    fun μ' ⟨hμ'_prob, hμ'_int⟩ ↦ hμ_uniq μ' ⟨hμ'_prob, fun f hf ↦ ?_⟩⟩
  rw [@lintegral_coe_eq_integral X (sigmaAlgebra L) μ' f (hμ'_int f hf).1,
    (hμ'_int f hf).2, ENNReal.ofReal_coe_nnreal]

/-- Bochner integral formulation of the Daniell–Stone representation theorem on integration
lattices. -/
theorem integral_eq_of_isIntegrationLattice {X : Type*} {L : Set (X → ℝ≥0)}
    (hL : IsIntegrationLattice L) {I : (X → ℝ≥0) → ℝ≥0} (hI : IsIntegrationOperator L I) :
    ∃! μ : @Measure X (sigmaAlgebra L),
      @IsProbabilityMeasure X (sigmaAlgebra L) μ ∧
        ∀ f ∈ L, Integrable (fun x ↦ (f x : ℝ)) μ ∧ ∫ x, (f x : ℝ) ∂μ = (I f : ℝ) :=
  existsUnique_integral_of_lintegral (existsUnique_probabilityMeasure_of_isIntegrationLattice hL hI)

end DaniellStoneLattice

/-! ### 5. Weak integration lattices, order preservation, and Dini's theorem -/

section WeakIntegrationLattice
variable {X : Type*} {L : Set (X → ℝ≥0)} {I : (X → ℝ≥0) → ℝ≥0}

/-- A family `L` of functions `X → ℝ≥0` is a weak integration lattice if `1 ∈ L`, joins, meets,
symmetric differences, and `(n • f) ⊓ 1` belong to `natMultiple L`, and `L` is closed under
scaling by scalars `r ≤ 1`. -/
structure IsWeakIntegrationLattice (L : Set (X → ℝ≥0)) : Prop where
  /-- The constant function `1` belongs to `L`. -/
  one_mem : (fun _ : X ↦ (1 : ℝ≥0)) ∈ L
  /-- Pointwise joins of elements of `L` lie in `natMultiple L`. -/
  sup_mem : ∀ ⦃f g⦄, f ∈ L → g ∈ L → f ⊔ g ∈ natMultiple L
  /-- Pointwise meets of elements of `L` lie in `natMultiple L`. -/
  inf_mem : ∀ ⦃f g⦄, f ∈ L → g ∈ L → f ⊓ g ∈ natMultiple L
  /-- Symmetric differences `(f ⊔ g) - (f ⊓ g)` lie in `natMultiple L`. -/
  sup_sub_inf_mem : ∀ ⦃f g⦄, f ∈ L → g ∈ L → (f ⊔ g) - (f ⊓ g) ∈ natMultiple L
  /-- Truncated natural multiples `((n : ℝ≥0) • f) ⊓ 1` lie in `natMultiple L`. -/
  nat_smul_inf_one_mem : ∀ (n : ℕ) ⦃f⦄, f ∈ L → ((n : ℝ≥0) • f) ⊓ (fun _ ↦ 1) ∈ natMultiple L
  /-- `L` is closed under scaling by scalars `r ≤ 1`. -/
  unit_smul_mem : ∀ ⦃r : ℝ≥0⦄, r ≤ 1 → ∀ ⦃f⦄, f ∈ L → r • f ∈ L

namespace IsWeakIntegrationLattice

/-- Every weak integration lattice contains `0`. -/
theorem zero_mem (hL : IsWeakIntegrationLattice L) : (0 : X → ℝ≥0) ∈ L := by
  simpa using hL.unit_smul_mem zero_le_one hL.one_mem

/-- Every weak integration lattice contains constants `r ≤ 1`. -/
theorem const_mem_of_le_one (hL : IsWeakIntegrationLattice L) {r : ℝ≥0} (hr : r ≤ 1) :
    (fun _ : X ↦ r) ∈ L := by
  convert hL.unit_smul_mem hr hL.one_mem using 1; funext x; simp

private lemma natMultiple_rescale_op (hL : IsWeakIntegrationLattice L)
    (op : (X → ℝ≥0) → (X → ℝ≥0) → X → ℝ≥0)
    (hop_mem : ∀ ⦃f g⦄, f ∈ L → g ∈ L → op f g ∈ natMultiple L)
    (hop_scale : ∀ (c : ℝ≥0) (f g : X → ℝ≥0), op (c • f) (c • g) = c • op f g)
    {g₁ g₂ : X → ℝ≥0} (hg₁ : g₁ ∈ natMultiple L) (hg₂ : g₂ ∈ natMultiple L) :
    op g₁ g₂ ∈ natMultiple L := by
  rcases hg₁ with ⟨n₁, f₁, hf₁, rfl⟩; rcases hg₂ with ⟨n₂, f₂, hf₂, rfl⟩
  let M : ℕ := max (max n₁ n₂) 1; have hM : (M : ℝ≥0) ≠ 0 := by positivity
  have hn₁ : ((n₁ : ℝ≥0) / M) ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast (le_max_left n₁ n₂).trans (le_max_left _ 1)) bot_le
  have hn₂ : ((n₂ : ℝ≥0) / M) ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast (le_max_right n₁ n₂).trans (le_max_left _ 1)) bot_le
  obtain ⟨k, h, hh, hkh⟩ := hop_mem (hL.unit_smul_mem hn₁ hf₁) (hL.unit_smul_mem hn₂ hf₂)
  refine ⟨M * k, h, hh, ?_⟩
  rw [show (n₁ : ℝ≥0) • f₁ = (M : ℝ≥0) • (((n₁ : ℝ≥0) / M) • f₁) by
        funext x; simp [← mul_assoc, mul_div_cancel₀ _ hM],
    show (n₂ : ℝ≥0) • f₂ = (M : ℝ≥0) • (((n₂ : ℝ≥0) / M) • f₂) by
        funext x; simp [← mul_assoc, mul_div_cancel₀ _ hM],
    hop_scale, hkh]; funext x; simp [Nat.cast_mul, mul_assoc]

/-- The natural-multiple closure `natMultiple L` of a weak integration lattice is an integration
lattice. -/
theorem isIntegrationLattice_natMultiple (hL : IsWeakIntegrationLattice L) :
    IsIntegrationLattice (natMultiple L) where
  one_mem := subset_natMultiple L hL.one_mem
  sup_mem _ _ := natMultiple_rescale_op hL (· ⊔ ·) hL.sup_mem fun c f g ↦ by
    funext x; exact (mul_max_of_nonneg (f x) (g x) (by positivity)).symm
  inf_mem _ _ := natMultiple_rescale_op hL (· ⊓ ·) hL.inf_mem fun c f g ↦ by
    funext x; exact (mul_min_of_nonneg (f x) (g x) (by positivity)).symm
  smul_mem := by
    rintro r _ ⟨n, f, hf, rfl⟩
    let M : ℕ := Nat.ceil ((r : ℝ) * n) + 1; have hM : (M : ℝ≥0) ≠ 0 := by positivity
    refine ⟨M, (r * n / M) • f, hL.unit_smul_mem (div_le_one_of_le₀ (by
      exact_mod_cast (Nat.le_ceil ((r : ℝ) * n)).trans (Nat.cast_le.mpr (Nat.le_succ _)))
      bot_le) hf, by funext x; simp [← mul_assoc, mul_div_cancel₀ _ hM]⟩
  sup_sub_inf_mem _ _ := natMultiple_rescale_op hL (fun f g ↦ (f ⊔ g) - (f ⊓ g))
    hL.sup_sub_inf_mem fun c f g ↦ by
      funext x; dsimp; rw [← mul_max_of_nonneg (f x) (g x) (by positivity),
        ← mul_min_of_nonneg (f x) (g x) (by positivity), ← mul_tsub]

end IsWeakIntegrationLattice

/-- Every integration lattice is a weak integration lattice. -/
theorem IsIntegrationLattice.isWeakIntegrationLattice (hL : IsIntegrationLattice L) :
    IsWeakIntegrationLattice L where
  one_mem := hL.one_mem
  sup_mem _ _ hf hg := subset_natMultiple L (hL.sup_mem hf hg)
  inf_mem _ _ hf hg := subset_natMultiple L (hL.inf_mem hf hg)
  sup_sub_inf_mem _ _ hf hg := subset_natMultiple L (hL.sup_sub_inf_mem hf hg)
  nat_smul_inf_one_mem n _ hf := subset_natMultiple L (hL.inf_mem (hL.smul_mem n hf) hL.one_mem)
  unit_smul_mem r _ _ hf := hL.smul_mem r hf

/-- A weak integration operator on a weak integration lattice is homogeneous for scalars
`r ≤ 1`. -/
theorem IsIntegrationOperator.map_smul_of_weak (hL : IsWeakIntegrationLattice L)
    (hI : IsIntegrationOperator L I) {r : ℝ≥0} (hr : r ≤ 1) {f : X → ℝ≥0} (hf : f ∈ L) :
    I (r • f) = r * I f :=
  IsIntegrationOperator.map_smul_of_forall_le_smul_mem hI hL.zero_mem hf
    fun _ hs ↦ hL.unit_smul_mem (hs.trans (max_le hr le_rfl)) hf

private noncomputable def natMultipleOp (I : (X → ℝ≥0) → ℝ≥0) (L : Set (X → ℝ≥0))
    (g : X → ℝ≥0) : ℝ≥0 := by
  classical
  exact if h : ∃ n : ℕ, ∃ f ∈ L, g = (n : ℝ≥0) • f
    then (h.choose : ℝ≥0) * I h.choose_spec.choose else 0

private lemma natMultipleOp_eq (hL : IsWeakIntegrationLattice L) (hI : IsIntegrationOperator L I)
    {n₁ n₂ : ℕ} {f₁ f₂ : X → ℝ≥0} (hf₁ : f₁ ∈ L) (hf₂ : f₂ ∈ L)
    (heq : (n₁ : ℝ≥0) • f₁ = (n₂ : ℝ≥0) • f₂) : (n₁ : ℝ≥0) * I f₁ = (n₂ : ℝ≥0) * I f₂ := by
  rcases eq_or_ne (max n₁ n₂) 0 with h0 | hne
  · rcases Nat.max_eq_zero_iff.mp h0 with ⟨rfl, rfl⟩; simp
  let M : ℕ := max n₁ n₂; have hM : (M : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hne
  have hsm : ((n₁ : ℝ≥0) / M) • f₁ = ((n₂ : ℝ≥0) / M) • f₂ := by
    funext x; have hx := congrFun heq x; simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hx]
  have hIsm := congrArg I hsm
  rw [hI.map_smul_of_weak hL (div_le_one_of_le₀ (by exact_mod_cast le_max_left n₁ n₂) bot_le) hf₁,
    hI.map_smul_of_weak hL (div_le_one_of_le₀ (by exact_mod_cast le_max_right n₁ n₂) bot_le) hf₂]
    at hIsm
  simpa [← mul_assoc, mul_div_cancel₀ _ hM] using congrArg ((M : ℝ≥0) * ·) hIsm

private lemma natMultipleOp_apply (hL : IsWeakIntegrationLattice L) (hI : IsIntegrationOperator L I)
    (n : ℕ) {f : X → ℝ≥0} (hf : f ∈ L) :
    natMultipleOp I L ((n : ℝ≥0) • f) = (n : ℝ≥0) * I f := by
  classical
  have hex : ∃ m : ℕ, ∃ g ∈ L, (n : ℝ≥0) • f = (m : ℝ≥0) • g := ⟨n, f, hf, rfl⟩
  refine Eq.trans ?_ (natMultipleOp_eq hL hI hex.choose_spec.choose_spec.1 hf
    hex.choose_spec.choose_spec.2.symm)
  simp only [natMultipleOp, hex, ↓reduceDIte]

private lemma hasSum_prod_iff_rows (a : ℕ × ℕ → ℝ≥0) (b : ℕ → ℝ≥0) (s : ℝ≥0)
    (hrow : ∀ n, HasSum (fun k ↦ a (n, k)) (b n)) : HasSum a s ↔ HasSum b s := by
  have heq : (∑' p : ℕ × ℕ, (a p : ℝ≥0∞)) = ∑' n : ℕ, (b n : ℝ≥0∞) := by
    rw [tsum_prod']; exact tsum_congr fun n ↦ (ENNReal.hasSum_coe.mpr (hrow n)).tsum_eq
  constructor <;> intro hs <;> rw [← ENNReal.hasSum_coe]
  · exact (heq.symm.trans (ENNReal.hasSum_coe.mpr hs).tsum_eq) ▸ CompleteLattice.summable.hasSum
  · exact (heq.trans (ENNReal.hasSum_coe.mpr hs).tsum_eq) ▸ CompleteLattice.summable.hasSum

private lemma isIntegrationOperator_natMultipleOp_aux (hL : IsWeakIntegrationLattice L)
    (hI : IsIntegrationOperator L I) (e : ℕ ≃ ℕ × ℕ) {m : ℕ} (hm0 : m ≠ 0) {f₀ : X → ℝ≥0}
    (hf₀ : f₀ ∈ L) (g : ℕ → X → ℝ≥0) (mn : ℕ → ℕ) (fn : ℕ → X → ℝ≥0)
    (hfn : ∀ n, fn n ∈ L) (hgn : ∀ n, g n = (mn n : ℝ≥0) • fn n)
    (hsum : ∀ x, HasSum (fun n ↦ g n x) (((m : ℝ≥0) • f₀) x)) :
    HasSum (fun n ↦ natMultipleOp I L (g n)) (natMultipleOp I L ((m : ℝ≥0) • f₀)) := by
  let h : ℕ × ℕ → X → ℝ≥0 := fun p ↦ if p.2 < mn p.1 then (m : ℝ≥0)⁻¹ • fn p.1 else 0
  have hm_inv := natCast_inv_le_one hm0; have hm' : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hh_mem : ∀ p, h p ∈ L := fun p ↦ by
    dsimp [h]; split_ifs
    · exact hL.unit_smul_mem hm_inv (hfn p.1)
    · exact hL.zero_mem
  have hh_row : ∀ x n, HasSum (fun k ↦ h (n, k) x) ((m : ℝ≥0)⁻¹ * g n x) := fun x n ↦ by
    have hfin : ∑ k ∈ Finset.range (mn n), h (n, k) x = (m : ℝ≥0)⁻¹ * g n x := by
      have hc : ∑ k ∈ Finset.range (mn n), h (n, k) x =
          ∑ _ ∈ Finset.range (mn n), (m : ℝ≥0)⁻¹ * fn n x :=
        Finset.sum_congr rfl fun k hk ↦ by simp [h, Finset.mem_range.mp hk]
      rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hgn n]; simp [mul_left_comm]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by simp [h, Finset.mem_range.not.mp hk]
  have hhx : ∀ x, HasSum (fun i ↦ h (e i) x) (f₀ x) := fun x ↦
    e.hasSum_iff.mpr ((hasSum_prod_iff_rows (fun p ↦ h p x) (fun n ↦ (m : ℝ≥0)⁻¹ * g n x) (f₀ x)
      (hh_row x)).mpr
      (by simpa [← mul_assoc, inv_mul_cancel₀ hm'] using (hsum x).mul_left (m : ℝ≥0)⁻¹))
  have hIh_prod : HasSum (fun p : ℕ × ℕ ↦ I (h p)) (I f₀) :=
    e.hasSum_iff.mp (hI.map_hasSum (fun i ↦ h (e i)) f₀ (fun i ↦ hh_mem (e i)) hf₀ hhx)
  have hI_row : ∀ n, HasSum (fun k ↦ I (h (n, k))) ((m : ℝ≥0)⁻¹ * natMultipleOp I L (g n)) :=
    fun n ↦ by
      have hfin : ∑ k ∈ Finset.range (mn n), I (h (n, k)) =
          (m : ℝ≥0)⁻¹ * natMultipleOp I L (g n) := by
        have hc : ∑ k ∈ Finset.range (mn n), I (h (n, k)) =
            ∑ _ ∈ Finset.range (mn n), (m : ℝ≥0)⁻¹ * I (fn n) :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp [h, Finset.mem_range.mp hk, hI.map_smul_of_weak hL hm_inv (hfn n)]
        rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hgn n,
          natMultipleOp_apply hL hI (mn n) (hfn n)]; simp [mul_left_comm]
      rw [← hfin]
      exact hasSum_sum_of_ne_finset_zero fun k hk ↦
        by simp [h, Finset.mem_range.not.mp hk, hI.map_zero hL.zero_mem]
  have hI_final := ((hasSum_prod_iff_rows (fun p ↦ I (h p))
    (fun n ↦ (m : ℝ≥0)⁻¹ * natMultipleOp I L (g n)) (I f₀) hI_row).mp hIh_prod).mul_left (m : ℝ≥0)
  rw [natMultipleOp_apply hL hI m hf₀]; simpa [← mul_assoc, mul_inv_cancel₀ hm'] using hI_final

private lemma isIntegrationOperator_natMultipleOp (hL : IsWeakIntegrationLattice L)
    (hI : IsIntegrationOperator L I) :
    IsIntegrationOperator (natMultiple L) (natMultipleOp I L) where
  map_one := by simpa [hI.map_one] using natMultipleOp_apply hL hI 1 hL.one_mem
  map_hasSum := by
    intro g f hg_mem h_mem hsum; rcases h_mem with ⟨m, f₀, hf₀, rfl⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Nat.cast_zero, zero_smul] at hsum ⊢
      have hg0 : ∀ n, g n = 0 := fun n ↦ by
        funext x; exact le_zero_iff.mp (le_hasSum (hsum x) n fun _ _ ↦ bot_le)
      have h0 : natMultipleOp I L 0 = 0 := by simpa using natMultipleOp_apply hL hI 0 hL.one_mem
      simp [hg0, h0]
    · classical
      choose mn fn hfn hgn using hg_mem
      exact isIntegrationOperator_natMultipleOp_aux hL hI Nat.pairEquiv.symm hm0 hf₀ g mn fn
        hfn hgn hsum

/-- **Weak Daniell–Stone representation theorem**: every weak integration operator `I` on a
weak integration lattice `L` is represented by a unique probability measure `μ` on
`(X, sigmaAlgebra L)` satisfying `∫⁻ x, (f x : ℝ≥0∞) ∂μ = (I f : ℝ≥0∞)` for all `f ∈ L`. -/
theorem existsUnique_probabilityMeasure_of_isWeakIntegrationLattice {X : Type*}
    {L : Set (X → ℝ≥0)} (hL : IsWeakIntegrationLattice L) {I : (X → ℝ≥0) → ℝ≥0}
    (hI : IsIntegrationOperator L I) :
    ∃! μ : @Measure X (sigmaAlgebra L),
      @IsProbabilityMeasure X (sigmaAlgebra L) μ ∧
        ∀ f ∈ L, ∫⁻ x, (f x : ℝ≥0∞) ∂μ = (I f : ℝ≥0∞) := by
  have hm_eq := sigmaAlgebra_natMultiple L
  obtain ⟨μ₀, ⟨hμ₀_prob, hμ₀_int⟩, hμ₀_uniq⟩ :=
    existsUnique_probabilityMeasure_of_isIntegrationLattice
      hL.isIntegrationLattice_natMultiple (isIntegrationOperator_natMultipleOp hL hI)
  let μ : @Measure X (sigmaAlgebra L) := @Measure.trim X (sigmaAlgebra L) _ μ₀ hm_eq.ge
  refine ⟨μ, ⟨⟨by
    rw [@trim_measurableSet_eq X (sigmaAlgebra L) _ μ₀ Set.univ hm_eq.ge
      (@MeasurableSet.univ X (sigmaAlgebra L))]; exact @measure_univ X _ μ₀ hμ₀_prob⟩,
    fun f hf ↦ by
      rw [@lintegral_trim X (sigmaAlgebra L) _ μ₀ hm_eq.ge (fun x ↦ (f x : ℝ≥0∞))
        (measurable_coe_nnreal_ennreal.comp (measurable_of_mem_sigmaAlgebra hf)),
        hμ₀_int f (subset_natMultiple L hf)]
      simpa using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (natMultipleOp_apply hL hI 1 hf)⟩,
    fun μ' ⟨hμ'_prob, hμ'_int⟩ ↦ ?_⟩
  let μ'₀ : @Measure X (sigmaAlgebra (natMultiple L)) :=
    @Measure.trim X (sigmaAlgebra (natMultiple L)) _ μ' hm_eq.le
  have htrim := congrArg (fun ν : @Measure X (sigmaAlgebra (natMultiple L)) ↦
    @Measure.trim X (sigmaAlgebra L) _ ν hm_eq.ge) (hμ₀_uniq μ'₀ ⟨⟨by
      rw [@trim_measurableSet_eq X (sigmaAlgebra (natMultiple L)) _ μ' Set.univ hm_eq.le
        (@MeasurableSet.univ X (sigmaAlgebra (natMultiple L)))]
      exact @measure_univ X _ μ' hμ'_prob⟩,
    by
      rintro _ ⟨n, f, hf, rfl⟩
      rw [@lintegral_trim X (sigmaAlgebra (natMultiple L)) _ μ' hm_eq.le
        (fun x ↦ (((n : ℝ≥0) • f) x : ℝ≥0∞))
        (measurable_coe_nnreal_ennreal.comp (measurable_of_mem_sigmaAlgebra ⟨n, f, hf, rfl⟩)),
        show (fun x ↦ (((n : ℝ≥0) • f) x : ℝ≥0∞)) = fun x ↦ (n : ℝ≥0∞) * (f x : ℝ≥0∞) by
          funext x; simp,
        @lintegral_const_mul X (sigmaAlgebra L) μ' (n : ℝ≥0∞) (fun x ↦ (f x : ℝ≥0∞))
          (measurable_coe_nnreal_ennreal.comp (measurable_of_mem_sigmaAlgebra hf)),
        hμ'_int f hf, natMultipleOp_apply hL hI n hf, ENNReal.coe_mul, ENNReal.coe_natCast]⟩)
  simpa only [μ'₀, μ, trim_trim, trim_eq_self] using htrim

/-- Bochner integral formulation of the weak Daniell–Stone representation theorem. -/
theorem integral_eq_of_isWeakIntegrationLattice {X : Type*} {L : Set (X → ℝ≥0)}
    (hL : IsWeakIntegrationLattice L) {I : (X → ℝ≥0) → ℝ≥0} (hI : IsIntegrationOperator L I) :
    ∃! μ : @Measure X (sigmaAlgebra L),
      @IsProbabilityMeasure X (sigmaAlgebra L) μ ∧
        ∀ f ∈ L, Integrable (fun x ↦ (f x : ℝ)) μ ∧ ∫ x, (f x : ℝ) ∂μ = (I f : ℝ) :=
  existsUnique_integral_of_lintegral
    (existsUnique_probabilityMeasure_of_isWeakIntegrationLattice hL hI)

/-- Binary-additive functionals on a weak integration lattice scale by `(n : ℝ≥0)⁻¹`. -/
theorem map_inv_nat_smul_of_add (hL : IsWeakIntegrationLattice L)
    (hadd : ∀ ⦃f g⦄, f ∈ L → g ∈ L → f + g ∈ L → I (f + g) = I f + I g)
    {n : ℕ} (hn : n ≠ 0) {f : X → ℝ≥0} (hf : f ∈ L) :
    I ((n : ℝ≥0)⁻¹ • f) = (n : ℝ≥0)⁻¹ * I f := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h0 : I 0 = 0 := by simpa using hadd hL.zero_mem hL.zero_mem (by simpa using hL.zero_mem)
  have hstep : ∀ k ≤ n, I (((k : ℝ≥0) / n) • f) = k * I ((n : ℝ≥0)⁻¹ • f) := fun k hk ↦ by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      have hsplit : (((k + 1 : ℕ) : ℝ≥0) / n) • f = ((k : ℝ≥0) / n) • f + (n : ℝ≥0)⁻¹ • f := by
        funext x; push_cast; simp [add_mul, div_eq_mul_inv]
      rw [hsplit, hadd (hL.unit_smul_mem (div_le_one_of_le₀ (by exact_mod_cast hk') bot_le) hf)
        (hL.unit_smul_mem (natCast_inv_le_one hn) hf)
        (hsplit ▸ hL.unit_smul_mem (div_le_one_of_le₀ (by exact_mod_cast hk) bot_le) hf), ih hk']
      push_cast; ring
  have hfull := hstep n le_rfl
  rw [show ((n : ℝ≥0) / n) • f = f from by funext x; simp [div_self hn']] at hfull
  rw [hfull, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]

/-- Binary-additive functionals on a weak integration lattice are monotone. -/
theorem map_le_of_le_of_add (hL : IsWeakIntegrationLattice L)
    (hadd : ∀ ⦃f g⦄, f ∈ L → g ∈ L → f + g ∈ L → I (f + g) = I f + I g)
    {f g : X → ℝ≥0} (hf : f ∈ L) (hg : g ∈ L) (hfg : f ≤ g) : I f ≤ I g := by
  obtain ⟨m, h, hh, hmh⟩ : g - f ∈ natMultiple L := by
    simpa [sup_eq_left.mpr hfg, inf_eq_right.mpr hfg] using hL.sup_sub_inf_mem hg hf
  rcases eq_or_ne m 0 with rfl | hm0
  · have hsub0 : g - f = 0 := by simpa using hmh
    rw [le_antisymm hfg fun x ↦ tsub_eq_zero_iff_le.mp (congrFun hsub0 x)]
  · have hsplit : (m : ℝ≥0)⁻¹ • g = h + (m : ℝ≥0)⁻¹ • f := by
      funext x; have hgx : g x - f x = (m : ℝ≥0) * h x := congrFun hmh x
      have hm' : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      calc (m : ℝ≥0)⁻¹ * g x = (m : ℝ≥0)⁻¹ * ((g x - f x) + f x) := by
            rw [tsub_add_cancel_of_le (hfg x)]
        _ = (m : ℝ≥0)⁻¹ * ((m : ℝ≥0) * h x) + (m : ℝ≥0)⁻¹ * f x := by rw [hgx, mul_add]
        _ = h x + (m : ℝ≥0)⁻¹ * f x := by rw [← mul_assoc, inv_mul_cancel₀ hm', one_mul]
    have hIg := hadd hh (hL.unit_smul_mem (natCast_inv_le_one hm0) hf)
      (hsplit ▸ hL.unit_smul_mem (natCast_inv_le_one hm0) hg)
    rw [← hsplit, map_inv_nat_smul_of_add hL hadd hm0 hg,
      map_inv_nat_smul_of_add hL hadd hm0 hf] at hIg
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)))).mp
      (hIg ▸ le_add_self)

/-- Binary-additive functionals preserve differences staying in `L`. -/
theorem map_sub_of_le_of_add (hadd : ∀ ⦃f g⦄, f ∈ L → g ∈ L → f + g ∈ L → I (f + g) = I f + I g)
    {f g : X → ℝ≥0} (hf : f ∈ L) (hg : g ∈ L) (hfg : f ≤ g) (hgf : g - f ∈ L) :
    I (g - f) = I g - I f := by
  have hsum : (g - f) + f = g := by funext x; exact tsub_add_cancel_of_le (hfg x)
  have hIg := hadd hgf hf (by rw [hsum]; exact hg)
  rw [hsum] at hIg; exact eq_tsub_of_add_eq hIg.symm

/-- A weak integration operator on a weak integration lattice is monotone. -/
theorem IsIntegrationOperator.map_le_of_weak (hL : IsWeakIntegrationLattice L)
    (hI : IsIntegrationOperator L I) {f g : X → ℝ≥0} (hf : f ∈ L) (hg : g ∈ L) (hfg : f ≤ g) :
    I f ≤ I g :=
  map_le_of_le_of_add hL (fun _ _ ha hb hc ↦ hI.map_add hL.zero_mem ha hb hc) hf hg hfg

/-- A weak integration operator on a weak integration lattice preserves differences staying in
`L`. -/
theorem IsIntegrationOperator.map_sub_of_weak (hL : IsWeakIntegrationLattice L)
    (hI : IsIntegrationOperator L I) {f g : X → ℝ≥0} (hf : f ∈ L) (hg : g ∈ L)
    (hfg : f ≤ g) (hgf : g - f ∈ L) : I (g - f) = I g - I f :=
  map_sub_of_le_of_add (fun _ _ ha hb hc ↦ hI.map_add hL.zero_mem ha hb hc) hf hg hfg hgf

private lemma sub_le_inv_of_forall_sub_le_inv (hL : IsWeakIntegrationLattice L)
    (h1 : I (fun _ ↦ 1) = 1)
    (hadd : ∀ ⦃f g⦄, f ∈ L → g ∈ L → f + g ∈ L → I (f + g) = I f + I g)
    {u v : X → ℝ≥0} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≤ v) {N : ℕ} (hN : N ≠ 0)
    (hbound : ∀ x, v x - u x ≤ (N : ℝ≥0)⁻¹) : I v - I u ≤ (N : ℝ≥0)⁻¹ := by
  obtain ⟨m, h, hh, hmh⟩ : v - u ∈ natMultiple L := by
    simpa [sup_eq_left.mpr huv, inf_eq_right.mpr huv] using hL.sup_sub_inf_mem hv hu
  let M := max m 1
  have hM0 : M ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1))
  have hMN0 : M * N ≠ 0 := Nat.mul_ne_zero hM0 hN
  have hdiff_mem : (M : ℝ≥0)⁻¹ • v - (M : ℝ≥0)⁻¹ • u ∈ L := by
    have heq : (M : ℝ≥0)⁻¹ • v - (M : ℝ≥0)⁻¹ • u = ((m : ℝ≥0) / M) • h := by
      funext x; have hx : v x - u x = (m : ℝ≥0) * h x := congrFun hmh x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_tsub, hx, div_eq_mul_inv]; ring
    rw [heq]; exact hL.unit_smul_mem (div_le_one_of_le₀ (by exact_mod_cast le_max_left m 1) bot_le)
      hh
  have hle_c : (M : ℝ≥0)⁻¹ • v - (M : ℝ≥0)⁻¹ • u ≤ fun _ ↦ ((M * N : ℕ) : ℝ≥0)⁻¹ := fun x ↦ by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_tsub]
    calc (M : ℝ≥0)⁻¹ * (v x - u x) ≤ (M : ℝ≥0)⁻¹ * (N : ℝ≥0)⁻¹ :=
          mul_le_mul_of_nonneg_left (hbound x) bot_le
      _ = ((M * N : ℕ) : ℝ≥0)⁻¹ := by rw [Nat.cast_mul, mul_inv_rev, mul_comm]
  have hI_le := map_le_of_le_of_add hL hadd hdiff_mem
    (hL.const_mem_of_le_one (natCast_inv_le_one hMN0)) hle_c
  rw [map_sub_of_le_of_add (I := I) hadd (hL.unit_smul_mem (natCast_inv_le_one hM0) hu)
      (hL.unit_smul_mem (natCast_inv_le_one hM0) hv)
      (fun x ↦ mul_le_mul_of_nonneg_left (huv x) bot_le) hdiff_mem,
    map_inv_nat_smul_of_add hL hadd hM0 hv, map_inv_nat_smul_of_add hL hadd hM0 hu, ← mul_tsub,
    show (fun _ : X ↦ ((M * N : ℕ) : ℝ≥0)⁻¹) = ((M * N : ℕ) : ℝ≥0)⁻¹ • fun _ ↦ 1 by funext x; simp,
    map_inv_nat_smul_of_add hL hadd hMN0 hL.one_mem, h1, mul_one,
    Nat.cast_mul, mul_inv_rev, mul_comm (N : ℝ≥0)⁻¹] at hI_le
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)))).mp hI_le

/-- **Dini criterion for weak integration operators**: on a compact space, a normalized
binary-additive functional on a weak integration lattice of continuous functions whose pairwise
sums lie in `natMultiple L` is automatically a weak integration operator. -/
theorem isIntegrationOperator_of_compact_add [TopologicalSpace X] [CompactSpace X]
    (hL : IsWeakIntegrationLattice L) (hcont : ∀ f ∈ L, Continuous f)
    (hadd_mem : ∀ ⦃f g⦄, f ∈ L → g ∈ L → f + g ∈ natMultiple L)
    (h1 : I (fun _ ↦ 1) = 1)
    (hIadd : ∀ ⦃f g⦄, f ∈ L → g ∈ L → f + g ∈ L → I (f + g) = I f + I g) :
    IsIntegrationOperator L I where
  map_one := h1
  map_hasSum := by
    intro f g hf hg hsum
    let p : ℕ → X → ℝ≥0 := fun n x ↦ ∑ k ∈ Finset.range n, f k x
    have hp_nat : ∀ n, ∃ m : ℕ, m ≠ 0 ∧ ∀ k ≤ n, (m : ℝ≥0)⁻¹ • p k ∈ L := fun n ↦ by
      induction n with
      | zero => exact ⟨1, one_ne_zero, fun k hk ↦ by
          obtain rfl := Nat.le_zero.mp hk
          simpa [p, show (fun _ : X ↦ (0 : ℝ≥0)) = 0 from rfl] using hL.zero_mem⟩
      | succ n ih =>
        obtain ⟨m, hm0, hm_mem⟩ := ih
        obtain ⟨m', h, hh, hmh⟩ :=
          hadd_mem (hm_mem n le_rfl) (hL.unit_smul_mem (natCast_inv_le_one hm0) (hf n))
        let M := max m' 1
        have hM0 : M ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right m' 1))
        refine ⟨M * m, Nat.mul_ne_zero hM0 hm0, fun k hk ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le hk with hkn | rfl
        · rw [mul_natCast_inv_smul]
          exact hL.unit_smul_mem (natCast_inv_le_one hM0) (hm_mem k (Nat.lt_succ_iff.mp hkn))
        · have hm' : (m : ℝ≥0)⁻¹ • p (n + 1) = (m : ℝ≥0)⁻¹ • p n + (m : ℝ≥0)⁻¹ • f n := by
            funext x; simp [p, Finset.sum_range_succ, mul_add]
          rw [show ((M * m : ℕ) : ℝ≥0)⁻¹ • p (n + 1) = ((m' : ℝ≥0) / M) • h by
            rw [mul_natCast_inv_smul, hm', hmh]; funext x
            simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring]
          exact hL.unit_smul_mem (div_le_one_of_le₀ (by exact_mod_cast le_max_left m' 1) bot_le) hh
    have h0 : I 0 = 0 := by simpa using hIadd hL.zero_mem hL.zero_mem (by simpa using hL.zero_mem)
    have hp_sum_I : ∀ n m : ℕ, m ≠ 0 → (∀ k ≤ n, (m : ℝ≥0)⁻¹ • p k ∈ L) →
        I ((m : ℝ≥0)⁻¹ • p n) = (m : ℝ≥0)⁻¹ * ∑ k ∈ Finset.range n, I (f k) :=
      fun n m hm0 hm_mem ↦ by
        suffices ∀ k ≤ n, I ((m : ℝ≥0)⁻¹ • p k) = (m : ℝ≥0)⁻¹ * ∑ i ∈ Finset.range k, I (f i) from
          this n le_rfl
        intro k hk; induction k with
        | zero => simpa [show (m : ℝ≥0)⁻¹ • p 0 = 0 from by funext x; simp [p]] using h0
        | succ k ih =>
          have hsplit : (m : ℝ≥0)⁻¹ • p (k + 1) = (m : ℝ≥0)⁻¹ • p k + (m : ℝ≥0)⁻¹ • f k := by
            funext x; simp [p, Finset.sum_range_succ, mul_add]
          rw [hsplit, hIadd (hm_mem k (Nat.le_of_succ_le hk))
            (hL.unit_smul_mem (natCast_inv_le_one hm0) (hf k)) (hsplit ▸ hm_mem (k + 1) hk),
            ih (Nat.le_of_succ_le hk), map_inv_nat_smul_of_add hL hIadd hm0 (hf k),
            Finset.sum_range_succ, mul_add]
    have hp_le_g : ∀ n, p n ≤ g := fun n x ↦
      sum_le_hasSum (Finset.range n) (fun _ _ ↦ bot_le) (hsum x)
    have hI_le : ∀ n, ∑ k ∈ Finset.range n, I (f k) ≤ I g := fun n ↦ by
      obtain ⟨m, hm0, hm_mem⟩ := hp_nat n
      have hle := map_le_of_le_of_add hL hIadd (hm_mem n le_rfl)
        (hL.unit_smul_mem (natCast_inv_le_one hm0) hg)
        (fun x ↦ mul_le_mul_of_nonneg_left (hp_le_g n x) bot_le)
      rw [hp_sum_I n m hm0 hm_mem, map_inv_nat_smul_of_add hL hIadd hm0 hg] at hle
      exact (mul_le_mul_iff_right₀ (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)))).mp hle
    have h_unif := (show Monotone fun n x ↦ (p n x : ℝ) from fun _ _ hij _ ↦
      NNReal.coe_le_coe.mpr (Finset.sum_le_sum_of_subset (Finset.range_mono hij)))
      |>.tendstoUniformly_of_forall_tendsto (fun n ↦ by
        induction n with
        | zero => simpa [p] using (continuous_const : Continuous (fun _ : X ↦ (0 : ℝ)))
        | succ n ih =>
          rw [show (fun x ↦ (p (n + 1) x : ℝ)) = fun x ↦ (p n x : ℝ) + (f n x : ℝ) by
            funext x; simp [p, Finset.sum_range_succ]]
          exact ih.add (NNReal.continuous_coe.comp (hcont _ (hf n))))
      (NNReal.continuous_coe.comp (hcont g hg))
      (fun x ↦ by simpa [p] using (NNReal.hasSum_coe.mpr (hsum x)).tendsto_sum_nat)
    rw [NNReal.hasSum_iff_tendsto_nat, ← NNReal.tendsto_coe, Metric.tendsto_atTop]
    intro ε hε; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp h_unif (1 / ((k + 1 : ℕ) : ℝ))
      (by positivity)).exists
    refine ⟨n, fun n' hn' ↦ ?_⟩
    obtain ⟨mn, hmn0, hmn_mem⟩ := hp_nat n
    have h_gap_scaled := sub_le_inv_of_forall_sub_le_inv hL h1 hIadd (hmn_mem n le_rfl)
      (hL.unit_smul_mem (natCast_inv_le_one hmn0) hg)
      (fun x ↦ mul_le_mul_of_nonneg_left (hp_le_g n x) bot_le)
      (Nat.mul_ne_zero hmn0 (Nat.succ_ne_zero k)) fun x ↦ by
        have hdist := hn x
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hp_le_g n x))] at hdist
        have hleR : (g x : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ + p n x := by
          have h' : (g x : ℝ) - p n x < 1 / ((k + 1 : ℕ) : ℝ) := hdist
          linarith [one_div ((k + 1 : ℕ) : ℝ)]
        have hgp : g x - p n x ≤ ((k + 1 : ℕ) : ℝ≥0)⁻¹ :=
          tsub_le_iff_right.mpr (by exact_mod_cast hleR)
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_tsub]
        calc (mn : ℝ≥0)⁻¹ * (g x - p n x) ≤ (mn : ℝ≥0)⁻¹ * ((k + 1 : ℕ) : ℝ≥0)⁻¹ :=
              mul_le_mul_of_nonneg_left hgp bot_le
          _ = ((mn * (k + 1) : ℕ) : ℝ≥0)⁻¹ := by rw [Nat.cast_mul, mul_inv_rev, mul_comm]
    rw [map_inv_nat_smul_of_add hL hIadd hmn0 hg, hp_sum_I n mn hmn0 hmn_mem, ← mul_tsub,
      Nat.cast_mul, mul_inv_rev, mul_comm ((k + 1 : ℕ) : ℝ≥0)⁻¹] at h_gap_scaled
    have h_gap : I g - ∑ i ∈ Finset.range n, I (f i) ≤ ((k + 1 : ℕ) : ℝ≥0)⁻¹ :=
      (mul_le_mul_iff_right₀ (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmn0)))).mp
        h_gap_scaled
    have h1' : ((∑ i ∈ Finset.range n, I (f i) : ℝ≥0) : ℝ) ≤
        (∑ i ∈ Finset.range n', I (f i) : ℝ≥0) := by
      exact_mod_cast Finset.sum_le_sum_of_subset (Finset.range_mono hn')
    have h2' : (I g : ℝ) - ((∑ i ∈ Finset.range n, I (f i) : ℝ≥0) : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
      have hcoe : ((I g - ∑ i ∈ Finset.range n, I (f i) : ℝ≥0) : ℝ) ≤
          (((k + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ) := by exact_mod_cast h_gap
      rwa [NNReal.coe_sub (hI_le n)] at hcoe
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hI_le n'))]
    exact (by linarith : (I g : ℝ) - ((∑ i ∈ Finset.range n', I (f i) : ℝ≥0) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ)⁻¹).trans_lt (by simpa [one_div] using hk)

/-- **Daniell–Stone representation theorem via Dini's theorem**: on a compact space,
every normalized binary-additive functional on a weak integration lattice of continuous functions
whose pairwise sums lie in `natMultiple L` is represented by a unique probability measure. -/
theorem existsUnique_probabilityMeasure_of_compact_add [TopologicalSpace X] [CompactSpace X]
    (hL : IsWeakIntegrationLattice L) (hcont : ∀ f ∈ L, Continuous f)
    (hadd_mem : ∀ ⦃f g⦄, f ∈ L → g ∈ L → f + g ∈ natMultiple L)
    (h1 : I (fun _ ↦ 1) = 1)
    (hIadd : ∀ ⦃f g⦄, f ∈ L → g ∈ L → f + g ∈ L → I (f + g) = I f + I g) :
    ∃! μ : @Measure X (sigmaAlgebra L),
      @IsProbabilityMeasure X (sigmaAlgebra L) μ ∧
        ∀ f ∈ L, ∫⁻ x, (f x : ℝ≥0∞) ∂μ = (I f : ℝ≥0∞) :=
  existsUnique_probabilityMeasure_of_isWeakIntegrationLattice hL
    (isIntegrationOperator_of_compact_add hL hcont hadd_mem h1 hIadd)

end WeakIntegrationLattice

/-! ### 6. Sanity witnesses -/

section Witnesses

/-- Continuous nonnegative functions on any topological space form an integration lattice. -/
theorem isIntegrationLattice_continuous (X : Type*) [TopologicalSpace X] :
    IsIntegrationLattice {f : X → ℝ≥0 | Continuous f} where
  one_mem := continuous_const
  sup_mem _ _ hf hg := hf.sup hg
  inf_mem _ _ hf hg := hf.inf hg
  smul_mem r _ hf := hf.const_smul r
  sup_sub_inf_mem _ _ hf hg := (hf.sup hg).sub (hf.inf hg)

/-- Continuous functions `X → ℝ≥0` bounded above by `1` form a weak integration lattice closed
under pairwise sums in `natMultiple`, and when `X` is nonempty it is not an integration
lattice. -/
theorem isWeakIntegrationLattice_continuous_le_one (X : Type*) [TopologicalSpace X] :
    let L := {f : X → ℝ≥0 | Continuous f ∧ ∀ x, f x ≤ 1}
    IsWeakIntegrationLattice L ∧ (∀ ⦃f g⦄, f ∈ L → g ∈ L → f + g ∈ natMultiple L) ∧
    (Nonempty X → ¬ IsIntegrationLattice L) := by
  intro L
  refine ⟨⟨⟨continuous_const, fun _ ↦ le_rfl⟩,
    fun f g ⟨hf, hf1⟩ ⟨hg, hg1⟩ ↦ subset_natMultiple L ⟨hf.sup hg, fun x ↦ sup_le (hf1 x) (hg1 x)⟩,
    fun f g ⟨hf, hf1⟩ ⟨hg, _⟩ ↦ subset_natMultiple L ⟨hf.inf hg, fun x ↦ inf_le_of_left_le (hf1 x)⟩,
    fun f g ⟨hf, hf1⟩ ⟨hg, hg1⟩ ↦ subset_natMultiple L ⟨(hf.sup hg).sub (hf.inf hg),
      fun x ↦ tsub_le_self.trans (sup_le (hf1 x) (hg1 x))⟩,
    fun n f ⟨hf, _⟩ ↦ subset_natMultiple L ⟨(hf.const_smul (n : ℝ≥0)).inf continuous_const,
      fun _ ↦ inf_le_right⟩,
    fun r hr f ⟨hf, hf1⟩ ↦
      ⟨hf.const_smul r, fun x ↦ (mul_le_mul' hr (hf1 x)).trans_eq (one_mul 1)⟩⟩,
    ?_, fun ⟨x₀⟩ hL ↦ by
      have hle : (2 : ℝ≥0) ≤ 1 := by simpa using (hL.smul_mem 2 hL.one_mem).2 x₀
      norm_num at hle⟩
  rintro f g ⟨hf, hf1⟩ ⟨hg, hg1⟩
  refine ⟨2, ((2 : ℝ≥0)⁻¹ • (f + g)), ⟨(hf.add hg).const_smul _, fun x ↦ ?_⟩, ?_⟩
  · calc (2 : ℝ≥0)⁻¹ * (f x + g x) ≤ (2 : ℝ≥0)⁻¹ * 2 := by
          gcongr; exact (add_le_add (hf1 x) (hg1 x)).trans_eq (by norm_num)
      _ = 1 := inv_mul_cancel₀ two_ne_zero
  · funext x; simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Nat.cast_ofNat]
    rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

/-- Point evaluation at `x₀ : X` on a compact space represents the Dirac measure
`Measure.dirac x₀` on the `σ`-algebra generated by continuous `[0, 1]`-valued functions. -/
theorem existsUnique_probabilityMeasure_dirac_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (x₀ : X) :
    let L := {f : X → ℝ≥0 | Continuous f ∧ ∀ x, f x ≤ 1}
    ∃! μ : @Measure X (sigmaAlgebra L),
      @IsProbabilityMeasure X (sigmaAlgebra L) μ ∧
        (∀ f ∈ L, ∫⁻ x, (f x : ℝ≥0∞) ∂μ = (f x₀ : ℝ≥0∞)) ∧
        μ = @Measure.dirac X (sigmaAlgebra L) x₀ := by
  intro L
  obtain ⟨hL, hadd_mem, _⟩ := isWeakIntegrationLattice_continuous_le_one X
  obtain ⟨μ, ⟨hμ_prob, hμ_int⟩, hμ_uniq⟩ := existsUnique_probabilityMeasure_of_compact_add
    (I := fun f ↦ f x₀) hL (fun _ hf ↦ hf.1) hadd_mem rfl (fun _ _ _ _ _ ↦ rfl)
  exact ⟨μ, ⟨hμ_prob, hμ_int, (hμ_uniq (@Measure.dirac X (sigmaAlgebra L) x₀)
      ⟨@Measure.dirac.isProbabilityMeasure X (sigmaAlgebra L) x₀, fun f hf ↦
        @lintegral_dirac' X (sigmaAlgebra L) x₀ _
          (measurable_coe_nnreal_ennreal.comp (measurable_of_mem_sigmaAlgebra hf))⟩).symm⟩,
    fun μ' ⟨hμ'_prob, hμ'_int, _⟩ ↦ hμ_uniq μ' ⟨hμ'_prob, hμ'_int⟩⟩

end Witnesses

end MeasureTheory

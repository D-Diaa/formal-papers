module

public import PaperLib.GroupTheory.Order.OrderType
public import PaperLib.Topology.Algebra.SemidirectProduct
public import Mathlib.Probability.ProductMeasure
public import TauCeti.RepresentationTheory.Compact.Haar

import PaperLib.Algebra.BigOperators.Weierstrass
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Normalized Haar Measure on Countable Products and Semidirect Products

This module develops normalized Haar probability measure infrastructure (built on `TauCeti.haarProb`
in Lean with standard axioms) for countable products of finite discrete groups and for topological
semidirect products with a finite discrete quotient:

1. **Countable product Haar measure (`MeasureTheory`)**: identification of
   `TauCeti.haarProb (∀ k : ℕ, F k)` with `MeasureTheory.Measure.infinitePi`, Borel-structure
   invariance, infinite box formulas `Set.univ.pi S`, finite-prefix convergence, and Weierstrass
   lower bounds and positivity criteria.
2. **Semidirect product Haar measure (`SemidirectProduct`)**: decomposition of
   `TauCeti.haarProb (N ⋊[act] Q)` over a finite discrete quotient `Q` as an averaged sum of slice
   pushforwards, exact slice masses, and slice positivity.
3. **Concrete `[Nontrivial]` Haar witnesses**: finite-prefix cylinder and infinite-support product
   positivity witnesses on countable products of finite cyclic groups, together with an order-`6`
   non-abelian dihedral semidirect slice witness using canonical `SemidirectProduct.signInvAction`.

## Main declarations

* `MeasureTheory.haarProb_pi_eq_infinitePi`, `MeasureTheory.haarProb_pi_apply_eq_infinitePi`,
  `MeasureTheory.haarProb_pi_univ_eq_tprod`, `MeasureTheory.haarProb_pi_univ_real_tendsto`,
  `MeasureTheory.one_sub_tsum_le_haarProb_pi_univ_real`,
  `MeasureTheory.haarProb_pi_univ_pos_of_tsum_lt_one`
* `SemidirectProduct.haarProb_eq_smul_sum_map`, `SemidirectProduct.haarProb_image_mk_eq`,
  `SemidirectProduct.haarProb_pos_of_slice_pos`
* `MeasureTheory.haarProb_pi_multiplicative_zmod_two_prefix`,
  `MeasureTheory.haarProb_pi_multiplicative_zmod_pow_compl_pos`,
  `SemidirectProduct.haarProb_dihedralThree_slice_witness`
-/

public section

open Filter Set
open scoped ENNReal Topology

/-! ### 1. Countable product Haar measure -/

namespace MeasureTheory

open TauCeti

section ProductHaar

variable {F : ℕ → Type*} [∀ k, Group (F k)] [∀ k, Finite (F k)]
  [∀ k, TopologicalSpace (F k)] [∀ k, DiscreteTopology (F k)]
  [∀ k, MeasurableSpace (F k)] [∀ k, BorelSpace (F k)]

/-- The normalized Haar probability measure on a countable product `∀ k : ℕ, F k` of finite
discrete groups equals the infinite product measure `MeasureTheory.Measure.infinitePi` of the
factor Haar probability measures (with respect to the product σ-algebra). -/
theorem haarProb_pi_eq_infinitePi :
    haarProb (∀ k : ℕ, F k) =
      Measure.infinitePi (fun k ↦ haarProb (F k)) := by
  let ν : Measure (∀ k : ℕ, F k) :=
    Measure.infinitePi (fun k ↦ haarProb (F k))
  have hleft : ν.IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    refine Measure.eq_infinitePi (fun k ↦ haarProb (F k)) fun s t ht ↦ ?_
    have hmeas : Measurable (fun x : ∀ k : ℕ, F k ↦ g * x) :=
      (continuous_const_mul g).measurable
    have hpre : (fun x : ∀ k : ℕ, F k ↦ g * x) ⁻¹' (Set.pi s t) =
        Set.pi s (fun k ↦ (fun y ↦ g k * y) ⁻¹' t k) := by
      ext x
      simp [Set.mem_pi]
    rw [Measure.map_apply hmeas (.pi s.countable_toSet fun k _ ↦ ht k), hpre,
      Measure.infinitePi_pi _ fun k _ ↦
        (ht k).preimage (continuous_const_mul (g k)).measurable]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact measure_preimage_mul (haarProb (F k)) (g k) (t k)
  exact (Measure.isMulLeftInvariant_eq_of_measure_univ_eq ν (haarProb (∀ k : ℕ, F k))
    (by simp)).symm

/-- For any Borel measurable structure on `∀ k : ℕ, F k`, `TauCeti.haarProb` agrees on every set
with `MeasureTheory.Measure.infinitePi`. -/
theorem haarProb_pi_apply_eq_infinitePi [mPi : MeasurableSpace (∀ k : ℕ, F k)]
    [hB : BorelSpace (∀ k : ℕ, F k)] (s : Set (∀ k : ℕ, F k)) :
    haarProb (∀ k : ℕ, F k) s =
      Measure.infinitePi (fun k ↦ haarProb (F k)) s := by
  have hm : mPi = MeasurableSpace.pi :=
    (@BorelSpace.measurable_eq (∀ k : ℕ, F k) _ mPi hB).trans
      (@BorelSpace.measurable_eq (∀ k : ℕ, F k) _ MeasurableSpace.pi Pi.borelSpace).symm
  revert hB
  rw [hm]
  intro hB
  rw [haarProb_pi_eq_infinitePi]

/-- On `∀ k : ℕ, F k`, the normalized Haar measure of an infinite box `Set.univ.pi S` equals the
infinite product `∏' k : ℕ, haarProb (F k) (S k)`. -/
theorem haarProb_pi_univ_eq_tprod [MeasurableSpace (∀ k : ℕ, F k)]
    [BorelSpace (∀ k : ℕ, F k)] (S : ∀ k : ℕ, Set (F k)) :
    haarProb (∀ k : ℕ, F k) (Set.univ.pi S) = ∏' k : ℕ, haarProb (F k) (S k) := by
  rw [haarProb_pi_apply_eq_infinitePi,
    Measure.infinitePi_pi_univ _ fun k ↦ (isOpen_discrete (S k)).measurableSet]

/-- The finite-prefix products `∏ k ∈ Finset.range n, (haarProb (F k)).real (S k)` converge to
`(haarProb (∀ k : ℕ, F k)).real (Set.univ.pi S)`. -/
theorem haarProb_pi_univ_real_tendsto [MeasurableSpace (∀ k : ℕ, F k)]
    [BorelSpace (∀ k : ℕ, F k)] (S : ∀ k : ℕ, Set (F k)) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (haarProb (F k)).real (S k)) atTop
      (𝓝 ((haarProb (∀ k : ℕ, F k)).real (Set.univ.pi S))) := by
  have hmult : Multipliable (fun k ↦ haarProb (F k) (S k)) :=
    ENNReal.multipliable_of_le_one fun k ↦ prob_le_one
  have htend := hmult.tendsto_prod_tprod_nat
  rw [← haarProb_pi_univ_eq_tprod S] at htend
  have htend_real := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend
  simpa only [Function.comp_def, ENNReal.toReal_prod, measureReal_def] using htend_real

/-- Weierstrass lower bound for the normalized Haar measure of an infinite box `Set.univ.pi S` on
`∀ k : ℕ, F k`: if `∑' k, ε k` converges and `(haarProb (F k)).real (S k) ≥ 1 - ε k` for all `k`,
then `(haarProb (∀ k : ℕ, F k)).real (Set.univ.pi S) ≥ 1 - ∑' k, ε k`. -/
theorem one_sub_tsum_le_haarProb_pi_univ_real [MeasurableSpace (∀ k : ℕ, F k)]
    [BorelSpace (∀ k : ℕ, F k)] {S : ∀ k : ℕ, Set (F k)} {ε : ℕ → ℝ}
    (hε : Summable ε) (hS : ∀ k, 1 - ε k ≤ (haarProb (F k)).real (S k)) :
    1 - ∑' k : ℕ, ε k ≤ (haarProb (∀ k : ℕ, F k)).real (Set.univ.pi S) := by
  have hε0 : ∀ k, 0 ≤ ε k := fun k ↦ by
    have hle1 : (haarProb (F k)).real (S k) ≤ 1 := measureReal_le_one
    linarith [hS k]
  by_cases hε1 : ∀ k, ε k ≤ 1
  · have hbound : ∀ n : ℕ,
        1 - ∑ k ∈ Finset.range n, ε k ≤
          ∏ k ∈ Finset.range n, (haarProb (F k)).real (S k) := fun n ↦ by
      calc
        1 - ∑ k ∈ Finset.range n, ε k
            ≤ ∏ k ∈ Finset.range n, (1 - ε k) :=
              Finset.one_sub_sum_le_prod_one_sub (fun k _ ↦ hε0 k) (fun k _ ↦ hε1 k)
        _ ≤ ∏ k ∈ Finset.range n, (haarProb (F k)).real (S k) :=
              Finset.prod_le_prod₀ (fun k _ ↦ sub_nonneg.mpr (hε1 k)) fun k _ ↦ hS k
    have hlhs : Tendsto (fun n : ℕ ↦ 1 - ∑ k ∈ Finset.range n, ε k) atTop
        (𝓝 (1 - ∑' k : ℕ, ε k)) :=
      tendsto_const_nhds.sub hε.hasSum.tendsto_sum_nat
    exact le_of_tendsto_of_tendsto' hlhs (haarProb_pi_univ_real_tendsto S) hbound
  · push Not at hε1
    obtain ⟨k₀, hk₀⟩ := hε1
    have hlt : 1 < ∑' k : ℕ, ε k := hk₀.trans_le (hε.le_tsum k₀ fun k _ ↦ hε0 k)
    have hneg : 1 - ∑' k : ℕ, ε k < 0 := sub_neg.mpr hlt
    exact hneg.le.trans measureReal_nonneg

/-- If `∑' k, ε k < 1` and `(haarProb (F k)).real (S k) ≥ 1 - ε k` for all `k`, then the infinite
box `Set.univ.pi S` has positive normalized Haar measure. -/
theorem haarProb_pi_univ_pos_of_tsum_lt_one [MeasurableSpace (∀ k : ℕ, F k)]
    [BorelSpace (∀ k : ℕ, F k)] {S : ∀ k : ℕ, Set (F k)} {ε : ℕ → ℝ}
    (hε : Summable ε) (hS : ∀ k, 1 - ε k ≤ (haarProb (F k)).real (S k))
    (hlt : ∑' k : ℕ, ε k < 1) :
    0 < haarProb (∀ k : ℕ, F k) (Set.univ.pi S) := by
  have hreal : 0 < (haarProb (∀ k : ℕ, F k)).real (Set.univ.pi S) :=
    lt_of_lt_of_le (sub_pos.mpr hlt) (one_sub_tsum_le_haarProb_pi_univ_real hε hS)
  simpa [measureReal_def] using ENNReal.ofReal_pos.mpr hreal

end ProductHaar

section ProductWitnesses

/-- Concrete product Haar witness on `ℕ → Multiplicative (ZMod 2)`: the cylinder fixing the first
`m` coordinates to `1` has normalized Haar measure `((2 : ℝ≥0∞) ^ m)⁻¹`. -/
theorem haarProb_pi_multiplicative_zmod_two_prefix (m : ℕ) :
    let _ : MeasurableSpace (Multiplicative (ZMod 2)) := borel _
    let _ : BorelSpace (Multiplicative (ZMod 2)) := ⟨rfl⟩
    haarProb (ℕ → Multiplicative (ZMod 2))
        (Set.univ.pi fun k ↦ if k < m then {(1 : Multiplicative (ZMod 2))} else Set.univ) =
      ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  intro _ _
  rw [haarProb_pi_univ_eq_tprod]
  have hterm : ∀ k : ℕ, haarProb (Multiplicative (ZMod 2))
      (if k < m then {(1 : Multiplicative (ZMod 2))} else Set.univ) =
      if k < m then (2 : ℝ≥0∞)⁻¹ else 1 := fun k ↦ by
    split_ifs with hk
    · rw [haarProb_singleton, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
      norm_num
    · exact measure_univ
  simp_rw [hterm]
  rw [tprod_eq_prod (s := Finset.range m) fun k hk ↦ by simp [Finset.mem_range.not.mp hk]]
  have hprod : ∏ k ∈ Finset.range m, (if k < m then (2 : ℝ≥0∞)⁻¹ else 1) =
      ∏ _k ∈ Finset.range m, (2 : ℝ≥0∞)⁻¹ :=
    Finset.prod_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
  rw [hprod, Finset.prod_const, Finset.card_range, ENNReal.inv_pow]

/-- Concrete infinite-support product Haar witness on `∀ k, Multiplicative (ZMod (2 ^ (k + 2)))`:
avoiding `1` in every coordinate still gives a subset of Haar probability at least `1 / 2` (and in
particular strictly positive). -/
theorem haarProb_pi_multiplicative_zmod_pow_compl_pos :
    let _ : ∀ k : ℕ, MeasurableSpace (Multiplicative (ZMod (2 ^ (k + 2)))) := fun _ ↦ borel _
    let _ : ∀ k : ℕ, BorelSpace (Multiplicative (ZMod (2 ^ (k + 2)))) := fun _ ↦ ⟨rfl⟩
    (1 / 2 : ℝ) ≤ (haarProb (∀ k : ℕ, Multiplicative (ZMod (2 ^ (k + 2))))).real
        (Set.univ.pi fun k ↦ ({1} : Set (Multiplicative (ZMod (2 ^ (k + 2)))))ᶜ) ∧
      0 < haarProb (∀ k : ℕ, Multiplicative (ZMod (2 ^ (k + 2))))
        (Set.univ.pi fun k ↦ ({1} : Set (Multiplicative (ZMod (2 ^ (k + 2)))))ᶜ) := by
  intro _ _
  let ε : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k
  have hε_sum : Summable ε :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)
  have htsum : ∑' k : ℕ, ε k = 1 / 2 := by
    simp only [ε, tsum_mul_left, tsum_geometric_two]
    norm_num
  have hS : ∀ k : ℕ, 1 - ε k ≤
      (haarProb (Multiplicative (ZMod (2 ^ (k + 2))))).real
        (({1} : Set (Multiplicative (ZMod (2 ^ (k + 2)))))ᶜ) := fun k ↦ by
    have huniv : (haarProb (Multiplicative (ZMod (2 ^ (k + 2))))).real Set.univ = 1 := by simp
    rw [measureReal_compl (MeasurableSet.singleton _), huniv,
      haarProb_real_singleton, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    have hpow : ((2 ^ (k + 2) : ℕ) : ℝ)⁻¹ = ε k := by
      rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv, ← inv_pow]
      simp only [ε]
      norm_num
      ring
    rw [hpow]
  have hlower : 1 / 2 ≤ (haarProb (∀ k : ℕ, Multiplicative (ZMod (2 ^ (k + 2))))).real
      (Set.univ.pi fun k ↦ ({1} : Set (Multiplicative (ZMod (2 ^ (k + 2)))))ᶜ) := by
    have hb := one_sub_tsum_le_haarProb_pi_univ_real hε_sum hS
    linarith
  have hpos : 0 < haarProb (∀ k : ℕ, Multiplicative (ZMod (2 ^ (k + 2))))
      (Set.univ.pi fun k ↦ ({1} : Set (Multiplicative (ZMod (2 ^ (k + 2)))))ᶜ) :=
    haarProb_pi_univ_pos_of_tsum_lt_one hε_sum hS (by linarith)
  exact ⟨hlower, hpos⟩

end ProductWitnesses

end MeasureTheory

/-! ### 2. Semidirect product Haar measure -/

namespace SemidirectProduct

open MeasureTheory

section HaarMeasure

variable {N Q : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]

omit [IsTopologicalGroup N] [CompactSpace N] [Finite Q] in
private lemma measurableEmbedding_mk_left {act : Q →* MulAut N}
    [MeasurableSpace (N ⋊[act] Q)] [BorelSpace (N ⋊[act] Q)] (q : Q) :
    MeasurableEmbedding (fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) := by
  have hcont : Continuous (fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) :=
    continuous_mk continuous_id continuous_const
  have hemb : Topology.IsEmbedding (fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) :=
    Function.LeftInverse.isEmbedding (fun _ ↦ rfl) continuous_left hcont
  have hrange : Set.range (fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) =
      SemidirectProduct.right ⁻¹' {q} := by
    ext p
    simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro hp
      exact ⟨p.left, by ext <;> simp [hp]⟩
  have hopen : IsOpen (Set.range (fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q))) := by
    rw [hrange]
    exact (isOpen_discrete {q}).preimage continuous_right
  exact hemb.measurableEmbedding hopen.measurableSet

private lemma map_sum_eq {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (ν : ι → Measure α) :
    (Measure.sum ν).map f = Measure.sum (fun i ↦ (ν i).map f) := by
  ext s hs
  simp only [Measure.map_apply hf hs, Measure.sum_apply _ hs, Measure.sum_apply _ (hf hs)]

/-- The normalized Haar probability measure on a semidirect product `N ⋊[act] Q` with finite
discrete quotient `Q` is the averaged sum over `q : Q` of the pushforwards of `TauCeti.haarProb N`
along the slices `x ↦ ⟨x, q⟩`. -/
theorem haarProb_eq_smul_sum_map (act : Q →* MulAut N) [ContinuousAction act]
    [MeasurableSpace (N ⋊[act] Q)] [BorelSpace (N ⋊[act] Q)] :
    TauCeti.haarProb (N ⋊[act] Q) =
      (Nat.card Q : ℝ≥0∞)⁻¹ •
        Measure.sum (fun q : Q ↦
          Measure.map (fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) (TauCeti.haarProb N)) := by
  let ι : Q → N → N ⋊[act] Q := fun q x ↦ ⟨x, q⟩
  let S : Measure (N ⋊[act] Q) :=
    Measure.sum (fun q : Q ↦ Measure.map (ι q) (TauCeti.haarProb N))
  let μ : Measure (N ⋊[act] Q) := (Nat.card Q : ℝ≥0∞)⁻¹ • S
  have hcont : ∀ q : Q, Continuous (ι q) :=
    fun q ↦ continuous_mk continuous_id continuous_const
  have huniv : μ Set.univ = TauCeti.haarProb (N ⋊[act] Q) Set.univ := by
    have hsum_univ : S Set.univ = (Nat.card Q : ℝ≥0∞) := by
      rw [Measure.sum_apply _ MeasurableSet.univ]
      have heach : ∀ q : Q, Measure.map (ι q) (TauCeti.haarProb N) Set.univ = 1 := fun q ↦ by
        rw [Measure.map_apply (hcont q).measurable MeasurableSet.univ, Set.preimage_univ,
          measure_univ]
      simp [heach, ENat.card_eq_coe_natCard]
    rw [smul_apply, hsum_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _),
      measure_univ]
  have hleft : μ.IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    have hg_meas : Measurable (fun y : N ⋊[act] Q ↦ g * y) := (continuous_const_mul g).measurable
    rw [Measure.map_smul _ hg_meas.aemeasurable]
    congr 1
    rw [map_sum_eq hg_meas]
    have hcomp : (fun q : Q ↦ (Measure.map (ι q) (TauCeti.haarProb N)).map (g * ·)) =
        fun q : Q ↦ Measure.map (ι (g.right * q)) (TauCeti.haarProb N) := by
      funext q
      rw [Measure.map_map hg_meas (hcont q).measurable]
      let T : N → N := fun x ↦ g.left * act g.right x
      have hT_eq : (fun y : N ⋊[act] Q ↦ g * y) ∘ ι q = ι (g.right * q) ∘ T := by
        ext x <;> simp [ι, T]
      have hact_mp : MeasurePreserving (act g.right).toMonoidHom
          (TauCeti.haarProb N) (TauCeti.haarProb N) :=
        MonoidHom.measurePreserving (ContinuousAction.continuous_mulAut g.right)
          (act g.right).surjective rfl
      have hT_map : (TauCeti.haarProb N).map T = TauCeti.haarProb N := by
        calc
          (TauCeti.haarProb N).map T
              = ((TauCeti.haarProb N).map (act g.right).toMonoidHom).map (fun y : N ↦ g.left * y) :=
                (Measure.map_map (continuous_const_mul g.left).measurable
                  (ContinuousAction.continuous_mulAut g.right).measurable).symm
          _ = (TauCeti.haarProb N).map (fun y : N ↦ g.left * y) := by rw [hact_mp.map_eq]
          _ = TauCeti.haarProb N := MeasureTheory.map_mul_left_eq_self _ _
      have hT_meas : Measurable T :=
        ((continuous_const_mul g.left).comp
          (ContinuousAction.continuous_mulAut g.right)).measurable
      rw [hT_eq, ← Measure.map_map (hcont (g.right * q)).measurable hT_meas, hT_map]
    rw [hcomp]
    exact Measure.sum_comp_equiv (Equiv.mulLeft g.right)
      (fun q ↦ Measure.map (ι q) (TauCeti.haarProb N))
  exact (Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ (TauCeti.haarProb (N ⋊[act] Q))
    huniv).symm

/-- Exact Haar probability of any slice image `(fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) '' S` for an
arbitrary subset `S : Set N`. -/
theorem haarProb_image_mk_eq (q : Q) (S : Set N) {act : Q →* MulAut N} [ContinuousAction act]
    [MeasurableSpace (N ⋊[act] Q)] [BorelSpace (N ⋊[act] Q)] :
    TauCeti.haarProb (N ⋊[act] Q) ((fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) '' S) =
      (Nat.card Q : ℝ≥0∞)⁻¹ * TauCeti.haarProb N S := by
  classical
  rw [haarProb_eq_smul_sum_map act, smul_apply, Measure.sum_apply_of_countable, smul_eq_mul]
  congr 1
  have hterm : ∀ q' : Q,
      Measure.map (fun x : N ↦ (⟨x, q'⟩ : N ⋊[act] Q)) (TauCeti.haarProb N)
          ((fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) '' S) =
        if q' = q then TauCeti.haarProb N S else 0 := fun q' ↦ by
    rw [(measurableEmbedding_mk_left q').map_apply]
    by_cases hq : q' = q
    · subst hq
      have hinj : Function.Injective (fun x : N ↦ (⟨x, q'⟩ : N ⋊[act] Q)) :=
        fun _ _ h ↦ congrArg SemidirectProduct.left h
      rw [Set.preimage_image_eq _ hinj]
      simp
    · have hemp : (fun x : N ↦ (⟨x, q'⟩ : N ⋊[act] Q)) ⁻¹'
          ((fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) '' S) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        rintro y - hy
        exact hq (congrArg SemidirectProduct.right hy).symm
      rw [hemp, measure_empty]
      simp [hq]
  simp_rw [hterm]
  exact tsum_ite_eq q (fun _ ↦ TauCeti.haarProb N S)

/-- If a slice `{x : N | (⟨x, q⟩ : N ⋊[act] Q) ∈ T}` has positive normalized Haar measure in `N`,
then `T` has positive normalized Haar measure in `N ⋊[act] Q`. -/
theorem haarProb_pos_of_slice_pos {act : Q →* MulAut N} {T : Set (N ⋊[act] Q)} (q : Q)
    [ContinuousAction act] [MeasurableSpace (N ⋊[act] Q)] [BorelSpace (N ⋊[act] Q)]
    (hT : 0 < TauCeti.haarProb N ((fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) ⁻¹' T)) :
    0 < TauCeti.haarProb (N ⋊[act] Q) T := by
  have hsub : (fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) ''
      ((fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) ⁻¹' T) ⊆ T := Set.image_preimage_subset _ _
  have hq_pos : (0 : ℝ≥0∞) < (Nat.card Q : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  calc
    (0 : ℝ≥0∞) < (Nat.card Q : ℝ≥0∞)⁻¹ *
        TauCeti.haarProb N ((fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) ⁻¹' T) :=
      ENNReal.mul_pos hq_pos.ne' hT.ne'
    _ = TauCeti.haarProb (N ⋊[act] Q) ((fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) ''
        ((fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) ⁻¹' T)) := (haarProb_image_mk_eq q _).symm
    _ ≤ TauCeti.haarProb (N ⋊[act] Q) T := measure_mono hsub

end HaarMeasure

section SemidirectWitness

/-- Concrete semidirect product Haar witness: on the non-abelian order-`6` dihedral group
`Multiplicative (ZMod 3) ⋊[signInvAction (N := Multiplicative (ZMod 3)) (MonoidHom.id _)]
  Multiplicative (ZMod 2)`,
a `2`-element slice at `Multiplicative.ofAdd 1` has normalized Haar probability `3⁻¹`. -/
theorem haarProb_dihedralThree_slice_witness :
    let _ : MeasurableSpace (Multiplicative (ZMod 3)) := borel _
    let _ : BorelSpace (Multiplicative (ZMod 3)) := ⟨rfl⟩
    let _ : MeasurableSpace
        (Multiplicative (ZMod 3) ⋊[signInvAction (N := Multiplicative (ZMod 3)) (MonoidHom.id _)]
          Multiplicative (ZMod 2)) :=
      borel _
    let _ : BorelSpace
        (Multiplicative (ZMod 3) ⋊[signInvAction (N := Multiplicative (ZMod 3)) (MonoidHom.id _)]
          Multiplicative (ZMod 2)) :=
      ⟨rfl⟩
    TauCeti.haarProb
        (Multiplicative (ZMod 3) ⋊[signInvAction (N := Multiplicative (ZMod 3)) (MonoidHom.id _)]
          Multiplicative (ZMod 2))
        ((fun x : Multiplicative (ZMod 3) ↦
          (⟨x, Multiplicative.ofAdd (1 : ZMod 2)⟩ :
            Multiplicative (ZMod 3) ⋊[signInvAction (N := Multiplicative (ZMod 3))
              (MonoidHom.id _)] Multiplicative (ZMod 2))) ''
          ({Multiplicative.ofAdd (0 : ZMod 3), Multiplicative.ofAdd (1 : ZMod 3)} :
            Set (Multiplicative (ZMod 3)))) =
      (3 : ℝ≥0∞)⁻¹ := by
  intro _ _ _ _
  rw [haarProb_image_mk_eq, TauCeti.haarProb_apply,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hnc : ({Multiplicative.ofAdd (0 : ZMod 3), Multiplicative.ofAdd (1 : ZMod 3)} :
      Set (Multiplicative (ZMod 3))).ncard = 2 :=
    Set.ncard_pair (by decide)
  rw [hnc]
  refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp)
    (ENNReal.div_ne_top (by norm_num) (by norm_num))) (by simp)).mp ?_
  simp [ENNReal.toReal_mul, ENNReal.toReal_div]
  norm_num

end SemidirectWitness

end SemidirectProduct

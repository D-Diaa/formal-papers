module

public import PaperLib.Dynamics.OrnsteinWeiss.BernoulliShift
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.Topology.Instances.ZMod
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Finite-Group and Non-Free Hypothesis Sharpness for Ornstein–Weiss Rigidity

Hypothesis-sharpness counterexamples (under standard Lean axioms) establishing the necessity of
`[Infinite G]` and
`[IsEssentiallyFree G X μ]` in the Ornstein–Weiss Sinai factor theorem:
1. **Sharpness of `[Infinite G]`**: on `G := Multiplicative (ZMod 2)` (which admits Følner sets),
   nontrivial Bernoulli shifts are non-ergodic, and the transitive 2-point uniform action has
   positive amenable entropy `log 2 / 2` yet admits no nontrivial Bernoulli shift as a mod-zero
   factor.
2. **Sharpness of `[IsEssentiallyFree G X μ]`**: on the countable infinite abelian group
   `G := Multiplicative (ℤ × ZMod 2)`, the fair `ℤ`-Bernoulli shift acting through the first
   coordinate (`FirstProjIntShift`) is ergodic, measure-preserving, standard Borel, and of
   positive amenable entropy `≥ log 2 / 2`, yet is not essentially free and admits no nontrivial
   Bernoulli shift as a mod-zero factor.

## Main declarations

- `MulAction.BernoulliShift.hasFoelnerSets_multiplicative_zmod_two`,
  `MulAction.BernoulliShift.not_ergodicSMul_multiplicative_zmod_two`,
  `MulAction.BernoulliShift.not_ergodicSMul_fairCoin_multiplicative_zmod_two`,
  `MulAction.BernoulliShift.standardBorelSpace_multiplicative_zmod_two`,
  `MulAction.BernoulliShift.measurableConstSMul_multiplicative_zmod_two`,
  `MulAction.BernoulliShift.smulInvariantMeasure_uniformOn_multiplicative_zmod_two`,
  `MulAction.BernoulliShift.ergodicSMul_uniformOn_multiplicative_zmod_two`,
  `MulAction.BernoulliShift.isEssentiallyFree_uniformOn_multiplicative_zmod_two`,
  `MulAction.BernoulliShift.amenableKSEntropy_uniformOn_multiplicative_zmod_two`,
  `MulAction.BernoulliShift.amenableKSEntropy_uniformOn_multiplicative_zmod_two_pos`,
  `MulAction.BernoulliShift.not_isModZeroFactor_uniformOn_multiplicative_zmod_two`:
  sharpness of `[Infinite G]`.
- `MulAction.BernoulliShift.countable_multiplicative_int_prod_zmod_two`,
  `MulAction.BernoulliShift.infinite_multiplicative_int_prod_zmod_two`,
  `MulAction.BernoulliShift.hasFoelnerSets_multiplicative_int_prod_zmod_two`,
  `MulAction.BernoulliShift.FirstProjIntShift`,
  `MulAction.BernoulliShift.FirstProjIntShift.not_isModZeroFactor`:
  sharpness of `[IsEssentiallyFree G X μ]`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise Topology

namespace MulAction.BernoulliShift

/-! ### Part (iii): Sharpness of `[Infinite G]` -/

section FiniteGroupSharpness

private lemma card_multiplicative_zmod_two :
    Fintype.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Fintype.card_multiplicative (α := ZMod 2), ZMod.card]

/-- The finite group `Multiplicative (ZMod 2)` admits Følner sets. -/
theorem hasFoelnerSets_multiplicative_zmod_two :
    TauCeti.HasFoelnerSets (Multiplicative (ZMod 2)) := by
  rw [TauCeti.hasFoelnerSets_iff]
  intro K ε hε
  refine ⟨Finset.univ, Finset.univ_nonempty, fun g _ ↦ ?_⟩
  have hsmul : g • (Finset.univ : Finset (Multiplicative (ZMod 2))) = Finset.univ := by
    ext x
    simp only [Finset.mem_smul_finset, Finset.mem_univ, smul_eq_mul, true_and, iff_true]
    exact ⟨g⁻¹ * x, mul_inv_cancel_left g x⟩
  rw [hsmul, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero]
  positivity

/-- Over the finite group `Multiplicative (ZMod 2)`, no Bernoulli shift whose base space admits a
measurable subset `E` with `0 < ν E < 1` is ergodic. -/
theorem not_ergodicSMul_multiplicative_zmod_two
    {K : Type*} [MeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    {E : Set K} (hE : MeasurableSet E) (hE0 : 0 < ν E) (hE1 : ν E < 1) :
    ¬ ErgodicSMul (Multiplicative (ZMod 2))
        (BernoulliShift (Multiplicative (ZMod 2)) K)
        (measure (Multiplicative (ZMod 2)) ν) := by
  intro herg
  let G := Multiplicative (ZMod 2)
  let D : Set (BernoulliShift G K) := {ω | ∀ g : G, ω g ∈ E}
  have hD_meas : MeasurableSet D := by
    let _ : Countable G := Countable.of_equiv (ZMod 2) Multiplicative.ofAdd
    have hD_eq' : D = ⋂ g : G, (fun ω : BernoulliShift G K ↦ ω g) ⁻¹' E := by ext ω; simp [D]
    rw [hD_eq']
    exact MeasurableSet.iInter fun g ↦ measurable_eval g hE
  have hD_inv : ∀ g : G, (g • ·) ⁻¹' D = D := fun g ↦ by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, smul_apply, D]
    exact ⟨fun h x ↦ by simpa [mul_inv_cancel_left] using h (g * x), fun h x ↦ h _⟩
  have hD_meas_eq : measure G ν D = (ν E) ^ 2 := by
    have hD_eq : D = {ω | ∀ g ∈ (Finset.univ : Finset G), ω g ∈ E} := by ext ω; simp [D]
    have hcard : (Finset.univ : Finset G).card = 2 := card_multiplicative_zmod_two
    rw [hD_eq, measure_pi ν (fun _ _ ↦ hE), Finset.prod_const, hcard]
  have hD_pos : 0 < measure G ν D := by
    rw [hD_meas_eq, sq]
    exact ENNReal.mul_pos hE0.ne' hE0.ne'
  have hD_lt : measure G ν D < 1 := by
    rw [hD_meas_eq, sq]
    exact (mul_le_mul' le_rfl prob_le_one).trans_lt (by simpa using hE1)
  have hconst := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G) hD_meas
    (fun g ↦ show (g • ·) ⁻¹' D =ᵐ[measure G ν] D from by rw [hD_inv g])
  rw [eventuallyEmptyOrUniv_iff'] at hconst
  rcases hconst with h0 | h1
  · exact hD_pos.ne' (ae_eq_empty.mp h0)
  · exact hD_lt.ne ((prob_compl_eq_zero_iff hD_meas).mp (ae_eq_univ.mp h1))

/-- The fair coin Bernoulli shift over `Multiplicative (ZMod 2)` is not ergodic. -/
theorem not_ergodicSMul_fairCoin_multiplicative_zmod_two :
    ¬ ErgodicSMul (Multiplicative (ZMod 2))
        (BernoulliShift (Multiplicative (ZMod 2)) Bool)
        (measure (Multiplicative (ZMod 2))
          (ProbabilityTheory.uniformOn (Set.univ : Set Bool))) := by
  let ν : Measure Bool := ProbabilityTheory.uniformOn (Set.univ : Set Bool)
  have htrue : ν {true} = 1 / 2 := by
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_bool, Nat.cast_ofNat]
  exact not_ergodicSMul_multiplicative_zmod_two ν (MeasurableSet.singleton true)
    (by rw [htrue]; norm_num) (by rw [htrue]; norm_num)

/-- `Multiplicative (ZMod 2)` with its canonical discrete σ-algebra is a standard Borel space. -/
theorem standardBorelSpace_multiplicative_zmod_two :
    StandardBorelSpace (Multiplicative (ZMod 2)) := by
  have _ : DiscreteMeasurableSpace (Multiplicative (ZMod 2)) := by
    change DiscreteMeasurableSpace (ZMod 2)
    infer_instance
  have _ : Countable (Multiplicative (ZMod 2)) := Countable.of_equiv (ZMod 2) Multiplicative.ofAdd
  infer_instance

/-- Left multiplication on `Multiplicative (ZMod 2)` has measurable left translations. -/
theorem measurableConstSMul_multiplicative_zmod_two :
    MeasurableConstSMul (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
  ⟨fun g ↦ by
    change Measurable (fun x : ZMod 2 ↦ g.toAdd + x)
    exact measurable_of_countable _⟩

/-- Left multiplication on `Multiplicative (ZMod 2)` preserves the uniform probability measure. -/
theorem smulInvariantMeasure_uniformOn_multiplicative_zmod_two :
    SMulInvariantMeasure (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
      (ProbabilityTheory.uniformOn (Set.univ : Set (Multiplicative (ZMod 2)))) :=
  ⟨fun g s _ ↦ by
    have _ : MeasurableSingletonClass (Multiplicative (ZMod 2)) := by
      change MeasurableSingletonClass (ZMod 2)
      infer_instance
    have hpre : (g • ·) ⁻¹' s = (fun x : Multiplicative (ZMod 2) ↦ g⁻¹ * x) '' s := by
      ext x
      simp only [Set.mem_preimage, smul_eq_mul, Set.mem_image]
      exact ⟨fun h ↦ ⟨g * x, h, inv_mul_cancel_left g x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa using hy⟩
    rw [uniformOn_univ, uniformOn_univ, hpre,
      Measure.count_injective_image (mul_right_injective g⁻¹)]⟩

/-- The regular action of `Multiplicative (ZMod 2)` on itself with the uniform probability measure
is ergodic. -/
theorem ergodicSMul_uniformOn_multiplicative_zmod_two :
    ErgodicSMul (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
      (ProbabilityTheory.uniformOn (Set.univ : Set (Multiplicative (ZMod 2)))) := by
  have := smulInvariantMeasure_uniformOn_multiplicative_zmod_two
  refine ⟨fun {s} _ hinv ↦ ?_⟩
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hne : s.Nonempty
  · right
    obtain ⟨x₀, hx₀⟩ := hne
    have hs_univ : s = Set.univ := by
      ext y
      simp only [Set.mem_univ, iff_true]
      let g : Multiplicative (ZMod 2) := y * x₀⁻¹
      have heq := hinv g
      have hmem : g • x₀ = y := by simp [g, smul_eq_mul]
      have hsing :
          (ProbabilityTheory.uniformOn (Set.univ : Set (Multiplicative (ZMod 2)))) {x₀} ≠ 0 := by
        have _ : MeasurableSingletonClass (Multiplicative (ZMod 2)) := by
          change MeasurableSingletonClass (ZMod 2)
          infer_instance
        rw [uniformOn_univ, Measure.count_singleton]
        simp
      by_contra hny
      have hx₀_diff : x₀ ∈ s \ ((g • ·) ⁻¹' s) :=
        ⟨hx₀, fun hx ↦ hny (hmem ▸ hx)⟩
      have hnull : (ProbabilityTheory.uniformOn (Set.univ : Set (Multiplicative (ZMod 2))))
          (s \ ((g • ·) ⁻¹' s)) = 0 := (ae_eq_set.mp heq).2
      exact hsing (measure_mono_null (Set.singleton_subset_iff.mpr hx₀_diff) hnull)
    rw [hs_univ]
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp hne]

/-- The regular action of `Multiplicative (ZMod 2)` on itself with the uniform probability measure
is essentially free. -/
theorem isEssentiallyFree_uniformOn_multiplicative_zmod_two :
    IsEssentiallyFree (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
      (ProbabilityTheory.uniformOn (Set.univ : Set (Multiplicative (ZMod 2)))) := by
  rw [isEssentiallyFree_iff]
  have htriv :
      {x : Multiplicative (ZMod 2) | stabilizer (Multiplicative (ZMod 2)) x = ⊥}ᶜ = ∅ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Subgroup.eq_bot_iff_forall,
      mem_stabilizer_iff, smul_eq_mul, mul_eq_right, Set.mem_empty_iff_false, iff_false, not_not]
    exact fun g hg ↦ hg
  rw [htriv, measure_empty]

/-- The uniform regular action of `Multiplicative (ZMod 2)` on itself has amenable
Kolmogorov–Sinai entropy `ENNReal.ofReal (Real.log 2 / 2)`. -/
theorem amenableKSEntropy_uniformOn_multiplicative_zmod_two :
    amenableKSEntropy (Multiplicative (ZMod 2))
        (ProbabilityTheory.uniformOn (Set.univ : Set (Multiplicative (ZMod 2)))) =
      ENNReal.ofReal (Real.log 2 / 2) := by
  let G := Multiplicative (ZMod 2)
  let μ : Measure G := ProbabilityTheory.uniformOn (Set.univ : Set G)
  have _ : MeasurableSingletonClass G := by
    change MeasurableSingletonClass (ZMod 2)
    infer_instance
  let P₀ : Finpartition (Set.univ : Set G) := Finpartition.ofFibers id
  have hP₀_meas : ∀ A ∈ P₀.parts, MeasurableSet A :=
    fun _ hA ↦ Finpartition.measurableSet_of_mem_ofFibers measurable_id hA
  have hP₀_entropy : partitionEntropy μ P₀ = Real.log 2 := by
    rw [partitionEntropy_def]
    have hparts : P₀.parts = Finset.univ.image (fun x : G ↦ ({x} : Set G)) := by
      ext A
      simp only [P₀, Finpartition.mem_ofFibers_parts, Finset.mem_image, Finset.mem_univ,
        true_and, Set.preimage_id_eq, id_eq]
    rw [hparts, Finset.sum_image (fun x _ y _ hxy ↦ Set.singleton_eq_singleton_iff.mp hxy)]
    have hpt (x : G) : μ.real {x} = (2 : ℝ)⁻¹ := by
      rw [Measure.real, uniformOn_univ, Measure.count_singleton, card_multiplicative_zmod_two]
      norm_num
    simp_rw [hpt, Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg, Finset.sum_const,
      Finset.card_univ, show Fintype.card G = 2 from card_multiplicative_zmod_two, nsmul_eq_mul]
    ring
  have hP₀_le (F : Finset G) : P₀.groupRefinement F ≤ P₀ ∨ F = ∅ := by
    by_cases hF : F.Nonempty
    · left
      obtain ⟨g₀, hg₀⟩ := hF
      intro C hC
      obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr ((P₀.groupRefinement F).ne_bot hC)
      obtain ⟨A, hA, hCA⟩ := (P₀.groupRefinement_le_preimage hg₀) hC
      obtain ⟨_, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hA
      obtain ⟨y, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hB
      have hCx : C = {x₀} := Set.Subset.antisymm (fun z hz ↦ by
        have hz_eq : g₀ * z = y := hCA hz
        have hx_eq : g₀ * x₀ = y := hCA hx₀
        exact Set.mem_singleton_iff.mpr (mul_left_cancel (hz_eq.trans hx_eq.symm)))
        (Set.singleton_subset_iff.mpr hx₀)
      exact ⟨{x₀}, Finpartition.mem_ofFibers_parts.mpr ⟨x₀, by simp⟩, hCx.le⟩
    · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp hF)
  have hle_univ (Q : Finpartition (Set.univ : Set G)) :
      P₀ ≤ Q.groupRefinement (Finset.univ : Finset G) := by
    intro A hA
    obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hA
    have hx_univ : x ∈ ((Q.groupRefinement (Finset.univ : Finset G)).parts.sup id : Set G) := by
      rw [(Q.groupRefinement (Finset.univ : Finset G)).sup_parts]
      exact Set.mem_univ x
    rw [Finset.sup_id_set_eq_sUnion] at hx_univ
    obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx_univ
    exact ⟨C, hC, Set.singleton_subset_iff.mpr (by simpa using hxC)⟩
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun Q _ ↦ ENNReal.ofReal_le_ofReal ?_
    have h1 := amenablePartitionEntropy_le_div (G := G) (μ := μ) Q
      (Finset.univ_nonempty (α := G))
    have h2 : partitionEntropy μ (Q.groupRefinement (Finset.univ : Finset G)) ≤
        partitionEntropy μ P₀ :=
      partitionEntropy_anti hP₀_meas (hle_univ Q)
    rw [Finset.card_univ, show Fintype.card G = 2 from card_multiplicative_zmod_two,
      Nat.cast_ofNat] at h1
    rw [hP₀_entropy] at h2
    exact h1.trans (div_le_div_of_nonneg_right h2 (by norm_num))
  · refine le_iSup₂_of_le P₀ hP₀_meas (ENNReal.ofReal_le_ofReal ?_)
    refine le_amenablePartitionEntropy_iff.mpr fun F hFne ↦ ?_
    have hcard_le : (F.card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_univ F).trans_eq card_multiplicative_zmod_two
    have hFpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFne.card_pos
    have href_eq : P₀.groupRefinement F = P₀ := by
      rcases hP₀_le F with hle | rfl
      · exact le_antisymm hle (fun A hA ↦ by
          obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hA
          have hx_univ : x ∈ ((P₀.groupRefinement F).parts.sup id : Set G) := by
            rw [(P₀.groupRefinement F).sup_parts]; exact Set.mem_univ x
          rw [Finset.sup_id_set_eq_sUnion] at hx_univ
          obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx_univ
          exact ⟨C, hC, Set.singleton_subset_iff.mpr (by simpa using hxC)⟩)
      · exact absurd hFne (by simp)
    rw [href_eq, hP₀_entropy, le_div_iff₀ hFpos]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    nlinarith

/-- The uniform regular action of `Multiplicative (ZMod 2)` on itself has strictly positive
amenable Kolmogorov–Sinai entropy. -/
theorem amenableKSEntropy_uniformOn_multiplicative_zmod_two_pos :
    0 < amenableKSEntropy (Multiplicative (ZMod 2))
      (ProbabilityTheory.uniformOn (Set.univ : Set (Multiplicative (ZMod 2)))) := by
  rw [amenableKSEntropy_uniformOn_multiplicative_zmod_two, ENNReal.ofReal_pos]
  exact div_pos (Real.log_pos one_lt_two) two_pos

/-- The uniform regular action of `Multiplicative (ZMod 2)` on itself admits no nontrivial
Bernoulli shift as a mod-zero measurable factor. -/
theorem not_isModZeroFactor_uniformOn_multiplicative_zmod_two
    {K : Type*} [MeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    {E : Set K} (hE : MeasurableSet E) (hE0 : 0 < ν E) (hE1 : ν E < 1) :
    ¬ IsModZeroFactor (Multiplicative (ZMod 2))
        (measure (Multiplicative (ZMod 2)) ν)
        (ProbabilityTheory.uniformOn (Set.univ : Set (Multiplicative (ZMod 2)))) := by
  rintro ⟨π, hπ⟩
  have := ergodicSMul_uniformOn_multiplicative_zmod_two
  exact not_ergodicSMul_multiplicative_zmod_two ν hE hE0 hE1 hπ.ergodicSMul

end FiniteGroupSharpness

/-! ### Part (iv): Sharpness of `[IsEssentiallyFree G X μ]` -/

section NonFreeSharpness

/-- `Multiplicative (ℤ × ZMod 2)` is countable. -/
theorem countable_multiplicative_int_prod_zmod_two :
    Countable (Multiplicative (ℤ × ZMod 2)) :=
  Countable.of_equiv (ℤ × ZMod 2) Multiplicative.ofAdd

/-- `Multiplicative (ℤ × ZMod 2)` is infinite. -/
theorem infinite_multiplicative_int_prod_zmod_two :
    Infinite (Multiplicative (ℤ × ZMod 2)) :=
  Infinite.of_surjective (fun g : Multiplicative (ℤ × ZMod 2) ↦ g.toAdd.1)
    fun z ↦ ⟨Multiplicative.ofAdd (z, 0), rfl⟩

/-- `Multiplicative (ℤ × ZMod 2)` admits Følner sets. -/
theorem hasFoelnerSets_multiplicative_int_prod_zmod_two :
    TauCeti.HasFoelnerSets (Multiplicative (ℤ × ZMod 2)) := by
  let _ : TopologicalSpace (Multiplicative (ℤ × ZMod 2)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ℤ × ZMod 2)) := ⟨rfl⟩
  have _ : IsTopologicalGroup (Multiplicative (ℤ × ZMod 2)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  exact TauCeti.Amenable.hasFoelnerSets

private lemma standardBorelSpace_of_equiv_comap {α β : Type*} [mβ : MeasurableSpace β]
    [StandardBorelSpace β] (e : α ≃ β) :
    @StandardBorelSpace α (MeasurableSpace.comap e mβ) := by
  let _ := upgradeStandardBorel β
  let _ : MeasurableSpace α := MeasurableSpace.comap e mβ
  let τ : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have hp : @PolishSpace α τ := e.polishSpace_induced
  have hb : @BorelSpace α τ (MeasurableSpace.comap e mβ) := ⟨by
    rw [eq_borel_upgradeStandardBorel β, borel_comap]⟩
  exact @standardBorel_of_polish α (MeasurableSpace.comap e mβ) τ hb hp

/-- Fair `ℤ`-Bernoulli shift `Ω_ℤ(Bool)` equipped with the non-faithful action of
`Multiplicative (ℤ × ZMod 2)` factoring through the first-coordinate projection `ℤ × ZMod 2 → ℤ`. -/
@[ext]
structure FirstProjIntShift where
  /-- Underlying `ℤ`-Bernoulli shift configuration. -/
  toShift : BernoulliShift (Multiplicative ℤ) Bool

namespace FirstProjIntShift

/-- Equivalence identifying `FirstProjIntShift` with `BernoulliShift (Multiplicative ℤ) Bool`. -/
def equivShift : FirstProjIntShift ≃ BernoulliShift (Multiplicative ℤ) Bool where
  toFun := toShift
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coercion of `x : FirstProjIntShift` to its underlying function `Multiplicative ℤ → Bool`. -/
instance : CoeFun FirstProjIntShift (fun _ ↦ Multiplicative ℤ → Bool) :=
  ⟨fun x ↦ x.toShift⟩

@[simp]
lemma mk_apply (ω : BernoulliShift (Multiplicative ℤ) Bool) (n : Multiplicative ℤ) :
    (mk ω) n = ω n := rfl

/-- `FirstProjIntShift` is nonempty, witnessed by the constant `false` configuration. -/
instance : Nonempty FirstProjIntShift := ⟨⟨ofFn fun _ ↦ false⟩⟩

/-- Product σ-algebra on `FirstProjIntShift` pulled back from
`BernoulliShift (Multiplicative ℤ) Bool`. -/
instance : MeasurableSpace FirstProjIntShift :=
  MeasurableSpace.comap toShift inferInstance

/-- Characterization of measurable sets in `FirstProjIntShift` via preimages under `mk`. -/
theorem measurableSet_iff {s : Set FirstProjIntShift} :
    MeasurableSet s ↔ MeasurableSet (mk ⁻¹' s) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hs
    exact ⟨mk ⁻¹' s, hs, Set.ext fun _ ↦ Iff.rfl⟩

/-- `FirstProjIntShift` is a standard Borel space. -/
instance : StandardBorelSpace FirstProjIntShift := by
  let _ : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  exact standardBorelSpace_of_equiv_comap equivShift

/-- Measurable equivalence identifying `FirstProjIntShift` with
`BernoulliShift (Multiplicative ℤ) Bool`. -/
def measurableEquiv : FirstProjIntShift ≃ᵐ BernoulliShift (Multiplicative ℤ) Bool where
  toEquiv := equivShift
  measurable_toFun := measurable_iff_comap_le.mpr le_rfl
  measurable_invFun := fun _ hs ↦ by
    rcases hs with ⟨t, ht, hts⟩
    rw [← hts]
    exact ht

@[simp, grind =]
lemma measurableEquiv_apply (x : FirstProjIntShift) :
    measurableEquiv x = x.toShift := rfl

@[simp, grind =]
lemma measurableEquiv_symm_apply (ω : BernoulliShift (Multiplicative ℤ) Bool) :
    measurableEquiv.symm ω = mk ω := rfl

/-- First-coordinate projection homomorphism `Multiplicative (ℤ × ZMod 2) →* Multiplicative ℤ`. -/
def projZ : Multiplicative (ℤ × ZMod 2) →* Multiplicative ℤ :=
  (AddMonoidHom.fst ℤ (ZMod 2)).toMultiplicative

lemma projZ_def : projZ = (AddMonoidHom.fst ℤ (ZMod 2)).toMultiplicative := rfl

@[simp, grind =]
lemma projZ_apply (g : Multiplicative (ℤ × ZMod 2)) :
    projZ g = Multiplicative.ofAdd g.toAdd.1 := rfl

/-- Action of `Multiplicative (ℤ × ZMod 2)` on `FirstProjIntShift` via `projZ`. -/
instance : MulAction (Multiplicative (ℤ × ZMod 2)) FirstProjIntShift where
  smul g x := ⟨projZ g • x.toShift⟩
  one_smul x := by ext n; change ((1 : Multiplicative ℤ) • x.toShift) n = _; simp
  mul_smul g₁ g₂ x := by
    ext n
    change x.toShift ((projZ (g₁ * g₂))⁻¹ * n) = x.toShift ((projZ g₂)⁻¹ * ((projZ g₁)⁻¹ * n))
    rw [map_mul, mul_inv_rev, mul_assoc]

@[simp, grind =]
lemma toShift_smul (g : Multiplicative (ℤ × ZMod 2)) (x : FirstProjIntShift) :
    (g • x).toShift = projZ g • x.toShift := rfl

@[simp, grind =]
lemma smul_apply (g : Multiplicative (ℤ × ZMod 2)) (x : FirstProjIntShift) (n : Multiplicative ℤ) :
    (g • x) n = x ((projZ g)⁻¹ * n) := rfl

/-- Each element of `Multiplicative (ℤ × ZMod 2)` acts measurably on `FirstProjIntShift`. -/
instance : MeasurableConstSMul (Multiplicative (ℤ × ZMod 2)) FirstProjIntShift where
  measurable_const_smul g := by
    change Measurable (measurableEquiv.symm ∘ (projZ g • ·) ∘ measurableEquiv)
    exact measurableEquiv.symm.measurable.comp
      ((measurable_const_smul (projZ g)).comp measurableEquiv.measurable)

/-- Fair Bernoulli product probability measure on `FirstProjIntShift`. -/
noncomputable def measure : Measure FirstProjIntShift :=
  (BernoulliShift.measure (Multiplicative ℤ)
    (ProbabilityTheory.uniformOn (Set.univ : Set Bool))).map measurableEquiv.symm

lemma measure_def :
    FirstProjIntShift.measure =
      (BernoulliShift.measure (Multiplicative ℤ)
        (ProbabilityTheory.uniformOn (Set.univ : Set Bool))).map measurableEquiv.symm := rfl

/-- `FirstProjIntShift.measure` is a probability measure. -/
instance : IsProbabilityMeasure FirstProjIntShift.measure := by
  rw [measure_def]
  infer_instance

lemma measurePreserving_measurableEquiv :
    MeasurePreserving measurableEquiv FirstProjIntShift.measure
      (BernoulliShift.measure (Multiplicative ℤ)
        (ProbabilityTheory.uniformOn (Set.univ : Set Bool))) := by
  refine ⟨measurableEquiv.measurable, ?_⟩
  rw [measure_def, Measure.map_map measurableEquiv.measurable measurableEquiv.symm.measurable]
  simp

/-- The action of `Multiplicative (ℤ × ZMod 2)` on `FirstProjIntShift` preserves
`FirstProjIntShift.measure`. -/
instance : SMulInvariantMeasure (Multiplicative (ℤ × ZMod 2)) FirstProjIntShift
    FirstProjIntShift.measure where
  measure_preimage_smul g s hs := by
    rw [measure_def,
      Measure.map_apply measurableEquiv.symm.measurable (hs.preimage (measurable_const_smul g)),
      Measure.map_apply measurableEquiv.symm.measurable hs]
    have hpre : measurableEquiv.symm ⁻¹' ((g • ·) ⁻¹' s) =
        (projZ g • ·) ⁻¹' (measurableEquiv.symm ⁻¹' s) := by
      ext ω
      rfl
    rw [hpre]
    exact MeasureTheory.measure_preimage_smul
      (BernoulliShift.measure (Multiplicative ℤ)
        (ProbabilityTheory.uniformOn (Set.univ : Set Bool))) (projZ g)
      (measurableEquiv.symm ⁻¹' s)

/-- The action of `Multiplicative (ℤ × ZMod 2)` on `FirstProjIntShift` is ergodic. -/
instance : ErgodicSMul (Multiplicative (ℤ × ZMod 2)) FirstProjIntShift
    FirstProjIntShift.measure where
  toSMulInvariantMeasure := inferInstance
  aeconst_of_forall_preimage_smul_ae_eq {s} hs hinv := by
    have _ : Infinite (Multiplicative ℤ) :=
      Infinite.of_surjective Multiplicative.toAdd Multiplicative.toAdd.surjective
    let μℤ := BernoulliShift.measure (Multiplicative ℤ)
      (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
    have hsm : MeasurableSet (measurableEquiv.symm ⁻¹' s) := measurableEquiv.symm.measurable hs
    have hinvℤ : ∀ n : Multiplicative ℤ,
        (n • ·) ⁻¹' (measurableEquiv.symm ⁻¹' s) =ᵐ[μℤ] measurableEquiv.symm ⁻¹' s := fun n ↦ by
      have hg := hinv (Multiplicative.ofAdd (n.toAdd, 0))
      rw [measure_def] at hg
      have hae := ae_of_ae_map measurableEquiv.symm.measurable.aemeasurable hg
      have heq_act (ω : BernoulliShift (Multiplicative ℤ) Bool) :
          Multiplicative.ofAdd (n.toAdd, (0 : ZMod 2)) • measurableEquiv.symm ω =
            measurableEquiv.symm (n • ω) := by
        ext k
        simp [measurableEquiv_symm_apply]
      filter_upwards [hae] with ω hω
      simpa only [Set.mem_preimage, heq_act] using hω
    have hconst := (inferInstance : ErgodicSMul (Multiplicative ℤ)
      (BernoulliShift (Multiplicative ℤ) Bool) μℤ).aeconst_of_forall_preimage_smul_ae_eq
      hsm hinvℤ
    rw [eventuallyEmptyOrUniv_iff'] at hconst ⊢
    rcases hconst with h0 | h1
    · left
      rw [ae_eq_empty, measure_def, Measure.map_apply measurableEquiv.symm.measurable hs]
      exact ae_eq_empty.mp h0
    · right
      rw [ae_eq_univ, measure_def, Measure.map_apply measurableEquiv.symm.measurable hs.compl]
      exact ae_eq_univ.mp h1

/-- Lower bound `ENNReal.ofReal (Real.log 2 / 2) ≤ amenableKSEntropy ...` for
`FirstProjIntShift`. -/
theorem ofReal_half_log_two_le_amenableKSEntropy :
    ENNReal.ofReal (Real.log 2 / 2) ≤
      amenableKSEntropy (Multiplicative (ℤ × ZMod 2)) FirstProjIntShift.measure := by
  let Q₀ : Finpartition (Set.univ : Set Bool) := Finpartition.ofFibers id
  have hQ₀ : ∀ A ∈ Q₀.parts, MeasurableSet A :=
    fun _ hA ↦ Finpartition.measurableSet_of_mem_ofFibers measurable_id hA
  let P₀ : Finpartition (Set.univ : Set (BernoulliShift (Multiplicative ℤ) Bool)) :=
    coordPartition (Multiplicative ℤ) Q₀
  have hP₀ : ∀ A ∈ P₀.parts, MeasurableSet A := fun _ hA ↦
    Finpartition.measurableSet_of_mem_preimage hQ₀ (measurable_eval (1 : Multiplicative ℤ)) hA
  let P : Finpartition (Set.univ : Set FirstProjIntShift) := P₀.preimage measurableEquiv
  have hP : ∀ A ∈ P.parts, MeasurableSet A :=
    fun _ hA ↦ Finpartition.measurableSet_of_mem_preimage hP₀ measurableEquiv.measurable hA
  refine le_iSup₂_of_le P hP (ENNReal.ofReal_le_ofReal ?_)
  refine le_amenablePartitionEntropy_iff.mpr fun F hFne ↦ ?_
  let F₁ : Finset (Multiplicative ℤ) := F.image projZ
  have href_eq : P.groupRefinement F = (P₀.groupRefinement F₁).preimage measurableEquiv := by
    rw [Finpartition.groupRefinement_def, Finpartition.groupRefinement_def]
    dsimp only [F₁]
    rw [Finset.inf_image]
    have hstep (a : Multiplicative (ℤ × ZMod 2)) :
        P.preimage (a • ·) = (P₀.preimage (projZ a • ·)).preimage measurableEquiv := by
      dsimp only [P]
      rw [← Finpartition.preimage_comp P₀ measurableEquiv (a • ·),
        ← Finpartition.preimage_comp P₀ (projZ a • ·) measurableEquiv]
      rfl
    refine Finset.Nonempty.cons_induction (fun a ↦ ?_) (fun a S _ _ ih ↦ ?_) hFne
    · simp only [Finset.inf_singleton, hstep]
      rfl
    · rw [Finset.inf_cons, Finset.inf_cons, ih, Finpartition.preimage_inf, hstep]
      rfl
  have hPE_eq : partitionEntropy FirstProjIntShift.measure (P.groupRefinement F) =
      (F₁.card : ℝ) * Real.log 2 := by
    rw [href_eq, measurePreserving_measurableEquiv.partitionEntropy_preimage
      (fun _ ↦ P₀.measurableSet_of_mem_groupRefinement hP₀ F₁),
      partitionEntropy_groupRefinement_coordPartition _ hQ₀ F₁]
    congr 1
    rw [partitionEntropy_def]
    have hparts : Q₀.parts = Finset.univ.image (fun b : Bool ↦ ({b} : Set Bool)) := by
      ext A
      simp only [Q₀, Finpartition.mem_ofFibers_parts, Finset.mem_image, Finset.mem_univ,
        true_and, Set.preimage_id_eq, id_eq]
    rw [hparts, Finset.sum_image (fun x _ y _ hxy ↦ Set.singleton_eq_singleton_iff.mp hxy)]
    have hpt (b : Bool) : (ProbabilityTheory.uniformOn (Set.univ : Set Bool)).real {b} = 2⁻¹ := by
      rw [Measure.real, uniformOn_univ, Measure.count_singleton, Fintype.card_bool, Nat.cast_ofNat]
      norm_num
    simp_rw [hpt, Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg, Finset.sum_const,
      Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    ring
  have hcard_le : F.card ≤ F₁.card * 2 := by
    let ι : Multiplicative (ℤ × ZMod 2) → Multiplicative ℤ × ZMod 2 :=
      fun g ↦ (projZ g, g.toAdd.2)
    have hι_inj : Function.Injective ι := fun g₁ g₂ h ↦ by
      have h1 : g₁.toAdd.1 = g₂.toAdd.1 :=
        Multiplicative.ofAdd.injective (Prod.ext_iff.mp h).1
      exact Multiplicative.ext (Prod.ext h1 (Prod.ext_iff.mp h).2)
    have hsub : F.image ι ⊆ F₁ ×ˢ (Finset.univ : Finset (ZMod 2)) := fun p hp ↦ by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hg, Finset.mem_univ _⟩
    calc F.card = (F.image ι).card := (Finset.card_image_of_injective F hι_inj).symm
      _ ≤ (F₁ ×ˢ (Finset.univ : Finset (ZMod 2))).card := Finset.card_le_card hsub
      _ = F₁.card * 2 := by rw [Finset.card_product, Finset.card_univ, ZMod.card]
  have hFpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFne.card_pos
  have hcard_real : (F.card : ℝ) ≤ 2 * (F₁.card : ℝ) := by
    have : (F.card : ℝ) ≤ (F₁.card : ℝ) * 2 := by exact_mod_cast hcard_le
    linarith
  rw [hPE_eq, le_div_iff₀ hFpos]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

/-- `FirstProjIntShift` has strictly positive amenable Kolmogorov–Sinai entropy under the action of
`Multiplicative (ℤ × ZMod 2)`. -/
theorem amenableKSEntropy_pos :
    0 < amenableKSEntropy (Multiplicative (ℤ × ZMod 2)) FirstProjIntShift.measure :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos (Real.log_pos one_lt_two) two_pos))
    ofReal_half_log_two_le_amenableKSEntropy

/-- The action of `Multiplicative (ℤ × ZMod 2)` on `FirstProjIntShift` is not essentially free. -/
theorem not_isEssentiallyFree :
    ¬ IsEssentiallyFree (Multiplicative (ℤ × ZMod 2)) FirstProjIntShift
        FirstProjIntShift.measure := by
  let _ : Countable (Multiplicative (ℤ × ZMod 2)) :=
    countable_multiplicative_int_prod_zmod_two
  rw [isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero]
  push Not
  let g₀ : Multiplicative (ℤ × ZMod 2) := Multiplicative.ofAdd (0, 1)
  have hg₀_ne : g₀ ≠ 1 := fun h ↦
    one_ne_zero (congrArg Prod.snd (ofAdd_eq_one.mp h))
  have hfix : fixedBy FirstProjIntShift g₀ = Set.univ := by
    ext x
    simp only [mem_fixedBy, Set.mem_univ, iff_true]
    ext n
    change x ((projZ g₀)⁻¹ * n) = x n
    have hp : projZ g₀ = 1 := rfl
    rw [hp, inv_one, one_mul]
  refine ⟨g₀, hg₀_ne, ?_⟩
  rw [hfix, measure_univ]
  exact one_ne_zero

/-- `FirstProjIntShift` admits no nontrivial Bernoulli shift over `Multiplicative (ℤ × ZMod 2)`
as a mod-zero measurable factor. -/
theorem not_isModZeroFactor
    {K : Type*} [MeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    {E : Set K} (hE : MeasurableSet E) (hE0 : 0 < ν E) (hE1 : ν E < 1) :
    ¬ IsModZeroFactor (Multiplicative (ℤ × ZMod 2))
        (BernoulliShift.measure (Multiplicative (ℤ × ZMod 2)) ν) FirstProjIntShift.measure := by
  rintro ⟨π, hπ⟩
  let _ : Countable (Multiplicative (ℤ × ZMod 2)) := countable_multiplicative_int_prod_zmod_two
  let _ : Infinite (Multiplicative (ℤ × ZMod 2)) := infinite_multiplicative_int_prod_zmod_two
  have _ : IsEssentiallyFree (Multiplicative (ℤ × ZMod 2))
      (BernoulliShift (Multiplicative (ℤ × ZMod 2)) K)
      (BernoulliShift.measure (Multiplicative (ℤ × ZMod 2)) ν) :=
    isEssentiallyFree_of_exists_measure_lt_one ν hE hE0 hE1
  exact not_isEssentiallyFree hπ.isEssentiallyFree

end FirstProjIntShift

end NonFreeSharpness

end MulAction.BernoulliShift

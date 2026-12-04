module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundary
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Probability.ProductMeasure

/-!
# Visual Measure and End Stabilizers on `TreeBoundary X` (`TreeBoundaryMeasure`)

Construction (under standard Lean axioms) of the canonical visual probability measure `visualMeasure
X` on
`TreeBoundary X`, its exact Radon--Nikodym derivative `visualJac` under `AltTreeGroup X`,
north--south dynamics of `hypShift x₀`, the horospherical-plus-shift decomposition of the end
stabilizer `endStab X x₀`, and Cartan generation `ballStab X 0 ⊔ zpowers (hypShift x₀) = ⊤`.
-/

@[expose] public section

open SimpleGraph Topology Filter MeasureTheory
open scoped ENNReal NNReal

namespace Group.BurgerMozes.TreeBoundary

/-! ### 4. Visual Probability Measure and Radon--Nikodym Derivative -/

section VisualMeasure

/-- Coding space for `TreeBoundary X`: initial letter in `Fin (2 |X|)` together with a sequence of
non-backtracking choices in `Fin (2 |X| - 1)`. -/
abbrev BoundaryCode (X : Type*) [Fintype X] : Type :=
  Fin (2 * Fintype.card X) × (ℕ → Fin (2 * Fintype.card X - 1))

/-- Bijection between `Fin (2 * |X|)` and the alphabet `X × Bool` of signed letters. -/
noncomputable def firstLetterEquiv (X : Type*) [Fintype X] :
    Fin (2 * Fintype.card X) ≃ X × Bool :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_bool, mul_comm])).symm

/-- Bijection between `Fin (2 * |X| - 1)` and the signed letters not inverting `l`. -/
noncomputable def nextLetterEquiv {X : Type*} [Fintype X] (l : X × Bool) :
    Fin (2 * Fintype.card X - 1) ≃ {l' : X × Bool // l' ≠ invLetter l} := by
  classical
  have hcard : Fintype.card {l' : X × Bool // l' ≠ invLetter l} = 2 * Fintype.card X - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_bool, mul_comm,
      Fintype.card_unique (α := {l' : X × Bool // l' = invLetter l})]
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- Recursive letter decoding `BoundaryCode X → ℕ → X × Bool`. -/
noncomputable def decodeSeq {X : Type*} [Fintype X] (p : BoundaryCode X) : ℕ → X × Bool
  | 0 => firstLetterEquiv X p.1
  | n + 1 => (nextLetterEquiv (decodeSeq p n) (p.2 n)).1

/-- Decoding map `BoundaryCode X → TreeBoundary X`. -/
noncomputable def decodeBoundary {X : Type*} [Fintype X] (p : BoundaryCode X) :
    TreeBoundary X where
  seq := decodeSeq p
  reduced n := (nextLetterEquiv (decodeSeq p n) (p.2 n)).2

/-- Encoding map `TreeBoundary X → BoundaryCode X`. -/
noncomputable def encodeBoundary {X : Type*} [Fintype X] (ξ : TreeBoundary X) : BoundaryCode X :=
  ((firstLetterEquiv X).symm (ξ.seq 0),
    fun n ↦ (nextLetterEquiv (ξ.seq n)).symm ⟨ξ.seq (n + 1), ξ.reduced n⟩)

private lemma decodeSeq_encode {X : Type*} [Fintype X] (ξ : TreeBoundary X) :
    ∀ n : ℕ, decodeSeq (encodeBoundary ξ) n = ξ.seq n
  | 0 => by simp [decodeSeq, encodeBoundary]
  | n + 1 => by
    rw [decodeSeq, decodeSeq_encode ξ n]
    simp [encodeBoundary]

@[simp] lemma decodeBoundary_encode {X : Type*} [Fintype X] (ξ : TreeBoundary X) :
    decodeBoundary (encodeBoundary ξ) = ξ :=
  ext (decodeSeq_encode ξ)

@[simp] lemma encodeBoundary_decode {X : Type*} [Fintype X] (p : BoundaryCode X) :
    encodeBoundary (decodeBoundary p) = p := by
  refine Prod.ext ?_ (funext fun n ↦ ?_)
  · simp [encodeBoundary, decodeBoundary, decodeSeq]
  · change (nextLetterEquiv (decodeSeq p n)).symm
      ((nextLetterEquiv (decodeSeq p n)) (p.2 n)) = p.2 n
    exact Equiv.symm_apply_apply _ _

private lemma continuous_decodeSeq {X : Type*} [Fintype X] (n : ℕ) :
    @Continuous (BoundaryCode X) (X × Bool) _ ⊥ (fun p ↦ decodeSeq p n) := by
  let _ : TopologicalSpace (X × Bool) := ⊥
  have _ : DiscreteTopology (X × Bool) := discreteTopology_bot _
  change Continuous (fun p ↦ decodeSeq p n)
  induction n with
  | zero =>
    exact continuous_of_discreteTopology.comp continuous_fst
  | succ k ih =>
    have hpair : Continuous (fun p : BoundaryCode X ↦ (decodeSeq p k, p.2 k)) :=
      ih.prodMk ((continuous_apply k).comp continuous_snd)
    have hstep : Continuous (fun q : (X × Bool) × Fin (2 * Fintype.card X - 1) ↦
        (nextLetterEquiv q.1 q.2).1) := continuous_of_discreteTopology
    change Continuous ((fun q : (X × Bool) × Fin (2 * Fintype.card X - 1) ↦
        (nextLetterEquiv q.1 q.2).1) ∘ (fun p : BoundaryCode X ↦ (decodeSeq p k, p.2 k)))
    exact hstep.comp hpair

/-- Canonical homeomorphism `BoundaryCode X ≃ₜ TreeBoundary X`. -/
noncomputable def decodeHomeo (X : Type*) [Fintype X] :
    BoundaryCode X ≃ₜ TreeBoundary X where
  toFun := decodeBoundary
  invFun := encodeBoundary
  left_inv := encodeBoundary_decode
  right_inv := decodeBoundary_encode
  continuous_toFun := by
    let _ : TopologicalSpace (X × Bool) := ⊥
    have _ : DiscreteTopology (X × Bool) := discreteTopology_bot _
    rw [isInducing_seq.continuous_iff]
    exact continuous_pi fun n ↦ (continuous_decodeSeq n : Continuous (fun p ↦ decodeSeq p n))
  continuous_invFun := by
    classical
    let _ : TopologicalSpace (X × Bool) := ⊥
    have _ : DiscreteTopology (X × Bool) := discreteTopology_bot _
    have hseq : ∀ n, Continuous (fun ξ : TreeBoundary X ↦ ξ.seq n) :=
      fun n ↦ (continuous_apply n).comp isInducing_seq.continuous
    refine Continuous.prodMk (continuous_of_discreteTopology.comp (hseq 0))
      (continuous_pi fun n ↦ ?_)
    have hpair : Continuous (fun ξ : TreeBoundary X ↦ (ξ.seq n, ξ.seq (n + 1))) :=
      (hseq n).prodMk (hseq (n + 1))
    let step : (X × Bool) × (X × Bool) → Fin (2 * Fintype.card X - 1) :=
      fun p ↦ if h : p.2 ≠ invLetter p.1 then (nextLetterEquiv p.1).symm ⟨p.2, h⟩
        else (nextLetterEquiv p.1).symm ⟨p.1, (invLetter_ne_self p.1).symm⟩
    have hfun : (fun ξ : TreeBoundary X ↦
        (nextLetterEquiv (ξ.seq n)).symm ⟨ξ.seq (n + 1), ξ.reduced n⟩) =
      step ∘ (fun ξ ↦ (ξ.seq n, ξ.seq (n + 1))) := by
      funext ξ
      change _ =
        if h : ξ.seq (n + 1) ≠ invLetter (ξ.seq n) then
          (nextLetterEquiv (ξ.seq n)).symm ⟨ξ.seq (n + 1), h⟩
        else (nextLetterEquiv (ξ.seq n)).symm ⟨ξ.seq n, (invLetter_ne_self (ξ.seq n)).symm⟩
      rw [dite_eq_left_of_eq_true (eq_true (ξ.reduced n))]
    rw [hfun]
    exact continuous_of_discreteTopology.comp hpair

/-- Uniform probability measure on `Fin n`. -/
noncomputable def uniformFin (n : ℕ) : Measure (Fin n) :=
  ((n : ℝ≥0∞)⁻¹) • Measure.count

@[simp] lemma uniformFin_singleton (n : ℕ) (i : Fin n) :
    uniformFin n {i} = (n : ℝ≥0∞)⁻¹ := by
  simp [uniformFin]

lemma isProbabilityMeasure_uniformFin {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformFin n) := by
  refine ⟨?_⟩
  simp only [uniformFin, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top n)

/-- Product uniform measure on `BoundaryCode X`. -/
noncomputable def codeMeasure (X : Type*) [Fintype X] : Measure (BoundaryCode X) :=
  (uniformFin (2 * Fintype.card X)).prod
    (Measure.infinitePi fun _ : ℕ ↦ uniformFin (2 * Fintype.card X - 1))

lemma isProbabilityMeasure_codeMeasure {X : Type*} [Fintype X] (hX : 1 ≤ Fintype.card X) :
    IsProbabilityMeasure (codeMeasure X) := by
  have _ : IsProbabilityMeasure (uniformFin (2 * Fintype.card X)) :=
    isProbabilityMeasure_uniformFin (by omega)
  have _ : ∀ _ : ℕ, IsProbabilityMeasure (uniformFin (2 * Fintype.card X - 1)) :=
    fun _ ↦ isProbabilityMeasure_uniformFin (by omega)
  unfold codeMeasure
  infer_instance

/-- The canonical visual probability measure on `TreeBoundary X`, uniform on every sphere. -/
noncomputable def visualMeasure (X : Type*) [Fintype X] :
    Measure (TreeBoundary X) :=
  (codeMeasure X).map (decodeHomeo X)

lemma isProbabilityMeasure_visualMeasure {X : Type*} [Fintype X] (hX : 1 ≤ Fintype.card X) :
    IsProbabilityMeasure (visualMeasure X) := by
  have _ := isProbabilityMeasure_codeMeasure hX
  refine ⟨?_⟩
  rw [visualMeasure, Measure.map_apply (decodeHomeo X).continuous.measurable .univ,
    Set.preimage_univ, measure_univ]

section VisualMeasureProps

variable {X : Type*} [Fintype X]

section VisualMeasureAction

variable [DecidableEq X]

lemma visualMeasure_cyl (hX : 1 ≤ Fintype.card X) {u : FreeGroup X} (hu : u ≠ 1) :
    visualMeasure X (cyl u) =
      ((2 * Fintype.card X : ℕ) : ℝ≥0∞)⁻¹ *
        (((2 * Fintype.card X - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (FreeGroup.norm u - 1) := by
  have _ : IsProbabilityMeasure (uniformFin (2 * Fintype.card X)) :=
    isProbabilityMeasure_uniformFin (by omega)
  have _ : ∀ _ : ℕ, IsProbabilityMeasure (uniformFin (2 * Fintype.card X - 1)) :=
    fun _ ↦ isProbabilityMeasure_uniformFin (by omega)
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let ξ₀ := rayOfVertex x₀ u
  let p₀ := encodeBoundary ξ₀
  have hnorm_pos : 1 ≤ FreeGroup.norm u := by
    have : FreeGroup.norm u ≠ 0 := by rwa [ne_eq, FreeGroup.norm_eq_zero]
    omega
  have hpre : (decodeHomeo X) ⁻¹' (cyl u) =
      ({p₀.1} : Set (Fin (2 * Fintype.card X))) ×ˢ
        Set.pi (Finset.range (FreeGroup.norm u - 1) : Set ℕ) (fun k ↦ {p₀.2 k}) := by
    ext p
    simp only [Set.mem_preimage, mem_cyl_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_pi,
      Finset.mem_coe, Finset.mem_range]
    change ray (decodeBoundary p) (FreeGroup.norm u) = u ↔ _
    have hr_iff : ray (decodeBoundary p) (FreeGroup.norm u) = u ↔
        ∀ k < FreeGroup.norm u, (decodeBoundary p).seq k = ξ₀.seq k := by
      rw [← ray_eq_iff_seq_eq]
      exact ⟨fun h ↦ h.trans (ray_rayOfVertex x₀ u).symm,
        fun h ↦ h.trans (ray_rayOfVertex x₀ u)⟩
    rw [hr_iff]
    constructor
    · intro h
      have h0 : p.1 = p₀.1 := by
        have hs0 := h 0 (by omega)
        change firstLetterEquiv X p.1 = ξ₀.seq 0 at hs0
        simp [p₀, encodeBoundary, ← hs0]
      refine ⟨h0, fun k hk ↦ ?_⟩
      have hsk := h k (by omega)
      have hsk1 := h (k + 1) (by omega)
      have hsub : (⟨decodeSeq p (k + 1), (nextLetterEquiv (decodeSeq p k) (p.2 k)).2⟩ :
          {l' : X × Bool // l' ≠ invLetter (decodeSeq p k)}) =
          nextLetterEquiv (decodeSeq p k) (p.2 k) := Subtype.ext rfl
      have hp2 : p.2 k = (nextLetterEquiv (decodeSeq p k)).symm
          ⟨decodeSeq p (k + 1), (nextLetterEquiv (decodeSeq p k) (p.2 k)).2⟩ := by
        rw [hsub, Equiv.symm_apply_apply]
      rw [hp2]
      change (nextLetterEquiv (decodeSeq p k)).symm ⟨decodeSeq p (k + 1), _⟩ =
        (nextLetterEquiv (ξ₀.seq k)).symm ⟨ξ₀.seq (k + 1), ξ₀.reduced k⟩
      have hdk : decodeSeq p k = ξ₀.seq k := hsk
      have hdk1 : decodeSeq p (k + 1) = ξ₀.seq (k + 1) := hsk1
      generalize_proofs hp_ne
      revert hp_ne
      rw [hdk, hdk1]
      intro _
      rfl
    · rintro ⟨hp1, hp2⟩ k hk
      induction k with
      | zero =>
        change firstLetterEquiv X p.1 = ξ₀.seq 0
        rw [hp1]
        simp [p₀, encodeBoundary]
      | succ j ih =>
        have hj : decodeSeq p j = ξ₀.seq j := ih (by omega)
        change (nextLetterEquiv (decodeSeq p j) (p.2 j)).1 = ξ₀.seq (j + 1)
        rw [hj, hp2 j (by omega)]
        simp [p₀, encodeBoundary]
  rw [visualMeasure, Measure.map_apply (decodeHomeo X).continuous.measurable (measurableSet_cyl u),
    hpre, codeMeasure, Measure.prod_prod, uniformFin_singleton]
  have hpi := @Measure.infinitePi_pi ℕ (fun _ ↦ Fin (2 * Fintype.card X - 1)) _
    (fun _ ↦ uniformFin (2 * Fintype.card X - 1))
    (fun _ ↦ isProbabilityMeasure_uniformFin (by omega))
    (Finset.range (FreeGroup.norm u - 1))
    (fun k ↦ {p₀.2 k}) (fun _ _ ↦ MeasurableSet.singleton _)
  rw [hpi]
  simp [uniformFin_singleton]

omit [DecidableEq X] in
lemma visualMeasure_singleton (hX : 2 ≤ Fintype.card X) (ξ : TreeBoundary X) :
    visualMeasure X {ξ} = 0 := by
  classical
  have hq : (1 : ℝ≥0∞) < ((2 * Fintype.card X - 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : 1 < 2 * Fintype.card X - 1)
  have hinv_lt : (((2 * Fintype.card X - 1 : ℕ) : ℝ≥0∞)⁻¹) < 1 := by
    rw [ENNReal.inv_lt_one]
    exact hq
  have htend : Tendsto
      (fun n : ℕ ↦ ((2 * Fintype.card X : ℕ) : ℝ≥0∞)⁻¹ *
        (((2 * Fintype.card X - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ n) atTop (𝓝 0) := by
    have h0 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hinv_lt)
      (a := ((2 * Fintype.card X : ℕ) : ℝ≥0∞)⁻¹)
      (Or.inr (ENNReal.inv_ne_top.mpr (by exact_mod_cast (by omega : 2 * Fintype.card X ≠ 0))))
    simpa using h0
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_) zero_le
  filter_upwards with n
  calc visualMeasure X {ξ}
      ≤ visualMeasure X (cyl (ray ξ (n + 1))) :=
        measure_mono (Set.singleton_subset_iff.mpr (cyl_ray_mem ξ (n + 1)))
    _ = ((2 * Fintype.card X : ℕ) : ℝ≥0∞)⁻¹ *
          (((2 * Fintype.card X - 1 : ℕ) : ℝ≥0∞)⁻¹) ^ n := by
        rw [visualMeasure_cyl (by omega) (ray_succ_ne_one ξ n), norm_ray]
        simp

/-- Exact Radon--Nikodym derivative of `Measure.map (g • ·) (visualMeasure X)` with respect to
`visualMeasure X`: `q ^ (-busemann g⁻¹ η)` where `q = 2 |X| - 1`. -/
noncomputable def visualJac (g : AltTreeGroup X) (η : TreeBoundary X) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 * Fintype.card X - 1 : ℕ) : ℝ) ^ (-busemann g⁻¹ η))

lemma measurable_visualJac (g : AltTreeGroup X) : Measurable (visualJac g) := by
  have hmeas_b : Measurable (fun η : TreeBoundary X ↦ busemann g⁻¹ η) := by
    intro s _
    apply IsOpen.measurableSet
    rw [isOpen_iff_mem_nhds]
    intro η hη
    let D := FreeGroup.norm (g⁻¹ 1)
    refine Filter.mem_of_superset ((isOpen_cyl (ray η D)).mem_nhds (cyl_ray_mem η D))
      fun ξ hξ ↦ ?_
    have hray : ray ξ D = ray η D := by rw [mem_cyl_iff, norm_ray] at hξ; exact hξ
    have heq : busemann g⁻¹ ξ = busemann g⁻¹ η := by
      rw [busemann_eq_sub g⁻¹ ξ (m := D) le_rfl, busemann_eq_sub g⁻¹ η (m := D) le_rfl, hray]
    rwa [Set.mem_preimage, heq]
  exact (measurable_of_countable fun k : ℤ ↦
    ENNReal.ofReal (((2 * Fintype.card X - 1 : ℕ) : ℝ) ^ (-k))).comp hmeas_b

lemma visualJac_pos (hX : 1 ≤ Fintype.card X) (g : AltTreeGroup X) (η : TreeBoundary X) :
    0 < visualJac g η := by
  unfold visualJac
  rw [ENNReal.ofReal_pos]
  exact zpow_pos (by exact_mod_cast (by omega : 0 < 2 * Fintype.card X - 1)) _

lemma visualJac_ne_top (g : AltTreeGroup X) (η : TreeBoundary X) :
    visualJac g η ≠ ∞ := ENNReal.ofReal_ne_top

lemma visualJac_eq_one_of_ballStab_zero {k : AltTreeGroup X}
    (hk : k ∈ AltTreeGroup.ballStab X 0) (η : TreeBoundary X) :
    visualJac k η = 1 := by
  have hk' : k⁻¹ ∈ AltTreeGroup.ballStab X 0 := inv_mem hk
  simp [visualJac, busemann_eq_zero_of_mem_ballStab_zero hk']

lemma visualJac_le (hX : 1 ≤ Fintype.card X) (g : AltTreeGroup X) (η : TreeBoundary X) :
    visualJac g η ≤
      ENNReal.ofReal (((2 * Fintype.card X - 1 : ℕ) : ℝ) ^ (FreeGroup.norm (g 1))) := by
  unfold visualJac
  apply ENNReal.ofReal_le_ofReal
  have hq1 : (1 : ℝ) ≤ ((2 * Fintype.card X - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 2 * Fintype.card X - 1)
  have habs := abs_busemann_le g⁻¹ η
  rw [norm_inv_one, abs_le] at habs
  have hle : -busemann g⁻¹ η ≤ (FreeGroup.norm (g 1) : ℤ) := by omega
  simpa using zpow_le_zpow_right₀ hq1 hle

private lemma ofReal_zpow_mul_inv_pow {q : ℕ} (hq : 0 < q) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ENNReal.ofReal ((q : ℝ) ^ ((b : ℤ) - (a : ℤ))) * (((q : ℝ≥0∞)⁻¹) ^ (b - 1)) =
      ((q : ℝ≥0∞)⁻¹) ^ (a - 1) := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by positivity
  have hqt : (q : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top q
  have hinv_eq : ∀ n : ℕ,
      ((q : ℝ≥0∞)⁻¹) ^ n = ENNReal.ofReal (((q : ℝ) ^ (-(n : ℤ)))) := fun n ↦ by
    rw [zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (pow_pos hqr n),
      ENNReal.ofReal_pow (le_of_lt hqr), ENNReal.ofReal_natCast, ENNReal.inv_pow]
  rw [hinv_eq (b - 1), hinv_eq (a - 1), ← ENNReal.ofReal_mul (le_of_lt (zpow_pos hqr _)),
    ← zpow_add₀ (ne_of_gt hqr)]
  congr 2
  omega

theorem map_smul_visualMeasure (hX : 1 ≤ Fintype.card X) (g : AltTreeGroup X) :
    Measure.map (fun ξ : TreeBoundary X ↦ g • ξ) (visualMeasure X) =
      (visualMeasure X).withDensity (visualJac g) := by
  have _ := isProbabilityMeasure_visualMeasure hX
  have hcont : Continuous (fun ξ : TreeBoundary X ↦ g • ξ) := continuous_const_smul g
  have hmeas_jac : Measurable (visualJac g) := measurable_visualJac g
  have hagree_deep : ∀ v : FreeGroup X, 2 * FreeGroup.norm (g 1) + 1 ≤ FreeGroup.norm v →
      (Measure.map (fun ξ : TreeBoundary X ↦ g • ξ) (visualMeasure X)) (cyl v) =
        ((visualMeasure X).withDensity (visualJac g)) (cyl v) := by
    intro v hv
    let u := g⁻¹ v
    have hgu : g u = v := g.apply_inv_apply v
    have hv_ne : v ≠ 1 := by
      intro h; rw [h, FreeGroup.norm_one] at hv; omega
    have hu_norm : FreeGroup.norm (g 1) + 1 ≤ FreeGroup.norm u := by
      have htri := wordDist_triangle (g⁻¹ 1) (1 : FreeGroup X) (g⁻¹ v)
      have h1 : wordDist (g⁻¹ 1) (g⁻¹ v) = FreeGroup.norm v := by
        rw [g⁻¹.map_wordDist]; simp [wordDist]
      have h2 : wordDist (g⁻¹ 1) 1 = FreeGroup.norm (g 1) := by
        rw [wordDist_comm]; simpa [wordDist] using norm_inv_one g
      have h3 : wordDist (1 : FreeGroup X) (g⁻¹ v) = FreeGroup.norm u := by simp [wordDist, u]
      omega
    have hu_ne : u ≠ 1 := by
      intro h; rw [h, FreeGroup.norm_one] at hu_norm; omega
    have hpre : (fun ξ : TreeBoundary X ↦ g • ξ) ⁻¹' cyl v = cyl u := by
      ext ξ
      simp only [Set.mem_preimage]
      constructor
      · intro h
        have := smul_mem_cyl_of_le g⁻¹ (u := v) (by rw [norm_inv_one]; omega) h
        rwa [inv_smul_smul] at this
      · intro h
        have := smul_mem_cyl_of_le g (u := u) (by omega) h
        rwa [hgu] at this
    rw [Measure.map_apply hcont.measurable (measurableSet_cyl v), hpre,
      withDensity_apply _ (measurableSet_cyl v)]
    have hconst : ∀ η ∈ cyl v,
        visualJac g η =
          ENNReal.ofReal (((2 * Fintype.card X - 1 : ℕ) : ℝ) ^
            ((FreeGroup.norm v : ℤ) - (FreeGroup.norm u : ℤ))) := by
      intro η hη
      have hb : busemann g⁻¹ η = (FreeGroup.norm u : ℤ) - (FreeGroup.norm v : ℤ) := by
        rw [busemann_eq_sub g⁻¹ η (m := FreeGroup.norm v) (by rw [norm_inv_one]; omega),
          mem_cyl_iff.mp hη]
      unfold visualJac
      rw [hb]
      congr 2
      omega
    rw [setLIntegral_congr_fun (measurableSet_cyl v) hconst, setLIntegral_const,
      visualMeasure_cyl hX hu_ne, visualMeasure_cyl hX hv_ne]
    rw [← mul_assoc, mul_comm (ENNReal.ofReal _) ((2 * Fintype.card X : ℕ) : ℝ≥0∞)⁻¹,
      mul_assoc]
    congr 1
    exact (ofReal_zpow_mul_inv_pow (q := 2 * Fintype.card X - 1) (by omega)
      (a := FreeGroup.norm u) (b := FreeGroup.norm v) (by omega) (by omega)).symm
  have hagree_all : ∀ w : FreeGroup X,
      (Measure.map (fun ξ : TreeBoundary X ↦ g • ξ) (visualMeasure X)) (cyl w) =
        ((visualMeasure X).withDensity (visualJac g)) (cyl w) := by
    intro w
    let r := max (FreeGroup.norm w) (2 * FreeGroup.norm (g 1) + 1)
    let S := (sphere X r).filter (fun v ↦ parent^[r - FreeGroup.norm w] v = w)
    have hcov : cyl w = ⋃ v ∈ S, cyl v := cyl_eq_biUnion_sphere w (le_max_left _ _)
    have hdisj : (S : Set (FreeGroup X)).PairwiseDisjoint cyl := by
      intro v₁ hv₁ v₂ hv₂ hne
      have h1 : FreeGroup.norm v₁ = r := mem_sphere_iff.mp (Finset.mem_filter.mp hv₁).1
      have h2 : FreeGroup.norm v₂ = r := mem_sphere_iff.mp (Finset.mem_filter.mp hv₂).1
      exact cyl_disjoint_of_norm_eq (h1.trans h2.symm) hne
    rw [hcov, measure_biUnion_finset hdisj (fun v _ ↦ measurableSet_cyl v),
      measure_biUnion_finset hdisj (fun v _ ↦ measurableSet_cyl v)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hnv : FreeGroup.norm v = r := mem_sphere_iff.mp (Finset.mem_filter.mp hv).1
    exact hagree_deep v (by omega)
  have _ : IsProbabilityMeasure
      (Measure.map (fun ξ : TreeBoundary X ↦ g • ξ) (visualMeasure X)) :=
    ⟨by rw [Measure.map_apply hcont.measurable .univ, Set.preimage_univ, measure_univ]⟩
  refine ext_of_generate_finite (Set.range (cyl (X := X))) borel_eq_generateFrom_cyl
    isPiSystem_cyl ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact hagree_all w
  · simpa [cyl_one] using hagree_all 1

theorem map_smul_visualMeasure_of_ballStab_zero (hX : 1 ≤ Fintype.card X)
    {k : AltTreeGroup X} (hk : k ∈ AltTreeGroup.ballStab X 0) :
    Measure.map (fun ξ : TreeBoundary X ↦ k • ξ) (visualMeasure X) = visualMeasure X := by
  rw [map_smul_visualMeasure hX k]
  have h1 : visualJac k = 1 := funext (visualJac_eq_one_of_ballStab_zero hk)
  rw [h1, withDensity_one]

lemma quasiMeasurePreserving_smul (hX : 1 ≤ Fintype.card X) (g : AltTreeGroup X) :
    QuasiMeasurePreserving (fun ξ : TreeBoundary X ↦ g • ξ)
      (visualMeasure X) (visualMeasure X) := by
  refine ⟨(continuous_const_smul g).measurable.aemeasurable, ?_⟩
  rw [map_smul_visualMeasure hX g]
  exact withDensity_absolutelyContinuous _ _

end VisualMeasureAction

end VisualMeasureProps

end VisualMeasure

/-! ### 5. North--South Dynamics, End Stabilizer `endStab X x₀`, and Generation -/

section NorthSouthAndEndStab

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Positive axis end `x₀, x₀, x₀, ...` of `hypShift x₀`. -/
def posEnd (x₀ : X) : TreeBoundary X where
  seq _ := (x₀, true)
  reduced _ := (invLetter_ne_self (x₀, true)).symm

/-- Negative axis end `x₀⁻¹, x₀⁻¹, x₀⁻¹, ...` of `hypShift x₀`. -/
def negEnd (x₀ : X) : TreeBoundary X where
  seq _ := (x₀, false)
  reduced _ := (invLetter_ne_self (x₀, false)).symm

omit [Fintype X] [DecidableEq X] in
lemma ray_posEnd (x₀ : X) : ∀ n : ℕ, ray (posEnd x₀) n = (FreeGroup.of x₀) ^ n
  | 0 => by simp [ray]
  | n + 1 => by
    rw [ray_succ, ray_posEnd x₀ n, pow_succ]
    rfl

omit [Fintype X] [DecidableEq X] in
lemma ray_negEnd (x₀ : X) : ∀ n : ℕ, ray (negEnd x₀) n = (FreeGroup.of x₀)⁻¹ ^ n
  | 0 => by simp [ray]
  | n + 1 => by
    rw [ray_succ, ray_negEnd x₀ n, pow_succ]
    rfl

lemma hypShift_smul_posEnd (x₀ : X) :
    AltTreeGroup.hypShift x₀ • posEnd x₀ = posEnd x₀ := by
  symm
  refine eq_smul_of_eventually (M := FreeGroup.norm (AltTreeGroup.hypShift x₀ 1)) fun m _ ↦ ?_
  have happ : AltTreeGroup.hypShift x₀ (ray (posEnd x₀) m) = (FreeGroup.of x₀) ^ (m + 2) := by
    have h1 := AltTreeGroup.hypShift_pow_apply x₀ 1 (ray (posEnd x₀) m)
    rw [pow_one] at h1
    rw [h1, ray_posEnd, show (2 : ℤ) * (1 : ℕ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast,
      ← pow_add, add_comm]
  rw [happ, AltTreeGroup.norm_of_pow, ray_posEnd]

lemma hypShift_smul_negEnd (x₀ : X) :
    AltTreeGroup.hypShift x₀ • negEnd x₀ = negEnd x₀ := by
  symm
  refine eq_smul_of_eventually
    (M := FreeGroup.norm (AltTreeGroup.hypShift x₀ 1) + 2) fun m hm ↦ ?_
  have happ : AltTreeGroup.hypShift x₀ (ray (negEnd x₀) m) =
      (FreeGroup.of x₀)⁻¹ ^ (m - 2) := by
    have h1 := AltTreeGroup.hypShift_pow_apply x₀ 1 (ray (negEnd x₀) m)
    rw [pow_one] at h1
    rw [h1, ray_negEnd, show (2 : ℤ) * (1 : ℕ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast]
    have hdecomp : (FreeGroup.of x₀)⁻¹ ^ m =
        (FreeGroup.of x₀)⁻¹ ^ 2 * (FreeGroup.of x₀)⁻¹ ^ (m - 2) := by
      rw [← pow_add, show 2 + (m - 2) = m by omega]
    rw [hdecomp, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  have hnorm : FreeGroup.norm ((FreeGroup.of x₀)⁻¹ ^ (m - 2)) = m - 2 := by
    have hinv : FreeGroup.norm ((FreeGroup.of x₀)⁻¹ ^ (m - 2)) =
        FreeGroup.norm ((FreeGroup.of x₀) ^ (m - 2)) := by
      rw [inv_pow]
      simp
    rw [hinv, AltTreeGroup.norm_of_pow]
  rw [happ, hnorm, ray_negEnd]

lemma busemann_hypShift_posEnd (x₀ : X) :
    busemann (AltTreeGroup.hypShift x₀) (posEnd x₀) = 2 := by
  let D := FreeGroup.norm (AltTreeGroup.hypShift x₀ 1)
  rw [busemann_eq_sub _ _ (m := D) le_rfl]
  have happ : AltTreeGroup.hypShift x₀ (ray (posEnd x₀) D) = (FreeGroup.of x₀) ^ (D + 2) := by
    have h1 := AltTreeGroup.hypShift_pow_apply x₀ 1 (ray (posEnd x₀) D)
    rw [pow_one] at h1
    rw [h1, ray_posEnd, show (2 : ℤ) * (1 : ℕ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast,
      ← pow_add, add_comm]
  rw [happ, AltTreeGroup.norm_of_pow]
  omega

lemma busemann_hypShift_zpow_posEnd (x₀ : X) (k : ℤ) :
    busemann (AltTreeGroup.hypShift x₀ ^ k) (posEnd x₀) = 2 * k := by
  have hfix : ∀ z : ℤ, (AltTreeGroup.hypShift x₀ ^ z) • posEnd x₀ = posEnd x₀ := by
    intro z
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one, mul_smul, hypShift_smul_posEnd, ih]
    | pred n ih =>
      rw [zpow_sub_one, mul_smul]
      have hinv : (AltTreeGroup.hypShift x₀)⁻¹ • posEnd x₀ = posEnd x₀ := by
        rw [inv_smul_eq_iff, hypShift_smul_posEnd]
      rw [hinv, ih]
  induction k using Int.induction_on with
  | zero => simp [busemann_one]
  | succ n ih =>
    rw [zpow_add_one, busemann_mul, hypShift_smul_posEnd, busemann_hypShift_posEnd, ih]
    omega
  | pred n ih =>
    have hinv_smul : (AltTreeGroup.hypShift x₀)⁻¹ • posEnd x₀ = posEnd x₀ := by
      rw [inv_smul_eq_iff, hypShift_smul_posEnd]
    rw [zpow_sub_one, busemann_mul, hinv_smul]
    have hinv : busemann (AltTreeGroup.hypShift x₀)⁻¹ (posEnd x₀) = -2 := by
      have h := busemann_inv (AltTreeGroup.hypShift x₀) (posEnd x₀)
      rw [hypShift_smul_posEnd, busemann_hypShift_posEnd] at h
      exact h
    rw [hinv, ih]
    omega

omit [Fintype X] in
private lemma norm_of_pow_mul_tail (x₀ : X) (u : FreeGroup X)
    (hu : ∀ tl, u.toWord ≠ (x₀, false) :: tl) :
    ∀ k : ℕ, ((FreeGroup.of x₀) ^ k * u).toWord = List.replicate k (x₀, true) ++ u.toWord
  | 0 => by simp
  | k + 1 => by
    have ih := norm_of_pow_mul_tail x₀ u hu k
    have hsg : FreeGroup.of x₀ * ((FreeGroup.of x₀) ^ k * u) =
        signedGen (x₀, true) * ((FreeGroup.of x₀) ^ k * u) := rfl
    rw [pow_succ', mul_assoc, hsg, toWord_signedGen_mul, ih]
    cases k with
    | zero =>
      cases h : u.toWord with
      | nil => simp
      | cons hd tl =>
        have hne : (x₀, true) ≠ invLetter hd := by
          intro heq
          have : hd = (x₀, false) := by
            have h1 := congrArg invLetter heq
            rw [invLetter_invLetter] at h1
            exact h1.symm
          exact hu tl (this ▸ h)
        simp [hne]
    | succ j =>
      simp [List.replicate_succ]

/-- North--south dynamics: for `ξ ≠ negEnd x₀`, `(hypShift x₀ ^ n) • ξ` converges to
`posEnd x₀`. -/
theorem tendsto_hypShift_pow_smul (x₀ : X) {ξ : TreeBoundary X} (hξ : ξ ≠ negEnd x₀) :
    Tendsto (fun n : ℕ ↦ (AltTreeGroup.hypShift x₀ ^ n) • ξ)
      atTop (𝓝 (posEnd x₀)) := by
  have hex : ∃ k : ℕ, ξ.seq k ≠ (x₀, false) := by
    by_contra hall
    push Not at hall
    exact hξ (ext hall)
  classical
  let k₀ : ℕ := Nat.find hex
  have hk₀_ne : ξ.seq k₀ ≠ (x₀, false) := Nat.find_spec hex
  have hk₀_lt : ∀ j < k₀, ξ.seq j = (x₀, false) := fun j hj ↦ by
    by_contra hne
    exact Nat.find_min hex hj hne
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  obtain ⟨r, hr⟩ := mem_nhds_iff_exists_cyl.mp hs
  rw [Filter.eventually_atTop]
  refine ⟨k₀ + r, fun n hn ↦ hr ?_⟩
  let m := 2 * n + k₀ + 1
  have hnorm_g1 : FreeGroup.norm ((AltTreeGroup.hypShift x₀ ^ n) 1) = 2 * n := by
    rw [AltTreeGroup.hypShift_pow_apply, mul_one,
      show (2 : ℤ) * (n : ℤ) = ((2 * n : ℕ) : ℤ) by omega,
      zpow_natCast, AltTreeGroup.norm_of_pow]
  have hm_ge : FreeGroup.norm ((AltTreeGroup.hypShift x₀ ^ n) 1) ≤ m := by omega
  have hray_k0 : ray ξ k₀ = (FreeGroup.of x₀)⁻¹ ^ k₀ := by
    have h1 : ray ξ k₀ = ray (negEnd x₀) k₀ := ray_eq_iff_seq_eq.mpr hk₀_lt
    rw [h1, ray_negEnd]
  let tail : FreeGroup X := (ray ξ k₀)⁻¹ * ray ξ m
  have htail_word : ∀ tl, tail.toWord ≠ (x₀, false) :: tl := by
    intro tl htl
    have hmul : ray ξ k₀ * tail = ray ξ m := mul_inv_cancel_left _ _
    have hstep : ray ξ (k₀ + 1) = ray ξ k₀ * signedGen (ξ.seq k₀) := ray_succ ξ k₀
    have hlen_tail : FreeGroup.norm tail = m - k₀ := by
      have := wordDist_ray_of_le ξ (show k₀ ≤ m by omega)
      simpa [wordDist, tail] using this
    have hred_seq : ∀ d : ℕ, ((ray ξ k₀)⁻¹ * ray ξ (k₀ + d + 1))⁻¹.toWord =
        invLetter (ξ.seq (k₀ + d)) :: ((ray ξ k₀)⁻¹ * ray ξ (k₀ + d))⁻¹.toWord := by
      intro d
      induction d with
      | zero =>
        rw [add_zero, ray_succ, ← mul_assoc, inv_mul_cancel, toWord_inv_mul_signedGen]
        simp
      | succ j ih =>
        rw [show k₀ + (j + 1) + 1 = (k₀ + j + 1) + 1 by omega, ray_succ, ← mul_assoc,
          toWord_inv_mul_signedGen, ih]
        have hne : invLetter (ξ.seq (k₀ + j)) ≠ ξ.seq (k₀ + j + 1) :=
          (ξ.reduced (k₀ + j)).symm
        simp only [hne, ↓reduceIte]
        rw [show k₀ + (j + 1) = k₀ + j + 1 by omega, ih]
    have hfirst_eq : ∀ d : ℕ, ∃ l, ((ray ξ k₀)⁻¹ * ray ξ (k₀ + d + 1)).toWord =
        ξ.seq k₀ :: l := by
      intro d
      induction d with
      | zero =>
        refine ⟨[], ?_⟩
        rw [add_zero, ray_succ, ← mul_assoc, inv_mul_cancel, one_mul, signedGen_toWord]
      | succ j ih =>
        rcases ih with ⟨l, hl⟩
        have hinv : ∀ z : FreeGroup X,
            z.toWord = (z⁻¹.toWord).reverse.map invLetter := fun z ↦ by
          have h1 := FreeGroup.toWord_inv (x := z⁻¹)
          rw [inv_inv] at h1
          rw [h1]
          simp [FreeGroup.invRev]
        rw [hinv, hred_seq (j + 1), List.reverse_cons, List.map_append, ← hinv,
          show k₀ + (j + 1) = k₀ + j + 1 by omega, hl]
        exact ⟨l ++ [ξ.seq (k₀ + j + 1)], by simp [invLetter_invLetter]⟩
    obtain ⟨l, hl⟩ := hfirst_eq (m - k₀ - 1)
    rw [show k₀ + (m - k₀ - 1) + 1 = m by omega] at hl
    change tail.toWord = _ at hl
    rw [hl] at htl
    exact hk₀_ne (List.cons.inj htl).1
  have happ : (AltTreeGroup.hypShift x₀ ^ n) (ray ξ m) =
      (FreeGroup.of x₀) ^ (2 * n - k₀) * tail := by
    rw [AltTreeGroup.hypShift_pow_apply,
      show ray ξ m = ray ξ k₀ * tail from (mul_inv_cancel_left _ _).symm, hray_k0, ← mul_assoc,
      show (2 : ℤ) * (n : ℤ) = ((2 * n : ℕ) : ℤ) by omega, zpow_natCast]
    congr 1
    rw [show (FreeGroup.of x₀) ^ (2 * n) =
        (FreeGroup.of x₀) ^ (2 * n - k₀) * (FreeGroup.of x₀) ^ k₀ by
      rw [← pow_add, show 2 * n - k₀ + k₀ = 2 * n by omega],
      mul_assoc, inv_pow, mul_inv_cancel, mul_one]
  have hword := norm_of_pow_mul_tail x₀ tail htail_word (2 * n - k₀)
  have hnorm_v : FreeGroup.norm ((AltTreeGroup.hypShift x₀ ^ n) (ray ξ m)) =
      (2 * n - k₀) + FreeGroup.norm tail := by
    rw [happ]
    change ((FreeGroup.of x₀) ^ (2 * n - k₀) * tail).toWord.length = _
    rw [hword, List.length_append, List.length_replicate]
    rfl
  have hr_le : r ≤ FreeGroup.norm ((AltTreeGroup.hypShift x₀ ^ n) (ray ξ m)) := by omega
  have hray_m := ray_smul_map_ray (AltTreeGroup.hypShift x₀ ^ n) ξ hm_ge
  rw [mem_cyl_iff, norm_ray, ray_posEnd]
  have hpar := parent_iter_ray ((AltTreeGroup.hypShift x₀ ^ n) • ξ)
    (FreeGroup.norm ((AltTreeGroup.hypShift x₀ ^ n) (ray ξ m)) - r) r
  rw [show r + (FreeGroup.norm ((AltTreeGroup.hypShift x₀ ^ n) (ray ξ m)) - r) =
    FreeGroup.norm ((AltTreeGroup.hypShift x₀ ^ n) (ray ξ m)) by omega, hray_m] at hpar
  rw [← hpar]
  have hparent_word : ∀ z : FreeGroup X, ∀ d ≤ FreeGroup.norm z,
      (parent^[d] z).toWord = z.toWord.take (FreeGroup.norm z - d) := by
    intro z d
    induction d generalizing z with
    | zero => intro _; simp [FreeGroup.norm]
    | succ j ih =>
      intro hd
      have hz1 : z ≠ 1 := by
        rintro rfl; rw [FreeGroup.norm_one] at hd; omega
      have hnp := norm_parent_add_one hz1
      rw [Function.iterate_succ_apply, ih (parent z) (by omega)]
      have hdrop : (parent z).toWord = z.toWord.take (FreeGroup.norm z - 1) := by
        have h1 : z = parent z * signedGen (invLetter (parentStep z hz1)) :=
          (parent_mul_inv_parentStep hz1).symm
        have h2 : z⁻¹.toWord = parentStep z hz1 :: (parent z)⁻¹.toWord :=
          toWord_inv_parent_cons hz1
        have hinv : ∀ w : FreeGroup X,
            w.toWord = (w⁻¹.toWord).reverse.map invLetter := fun w ↦ by
          have h := FreeGroup.toWord_inv (x := w⁻¹)
          rw [inv_inv] at h
          rw [h]
          simp [FreeGroup.invRev]
        rw [hinv z, h2, List.reverse_cons, List.map_append, ← hinv (parent z)]
        have hlen_p : (parent z).toWord.length = FreeGroup.norm z - 1 := by
          change FreeGroup.norm (parent z) = _; omega
        rw [← hlen_p, List.take_left]
      rw [hdrop, List.take_take, min_eq_left (by omega)]
      congr 1
      omega
  apply FreeGroup.toWord_injective
  rw [hparent_word _ _ (by omega), happ, hword,
    show FreeGroup.norm ((FreeGroup.of x₀) ^ (2 * n - k₀) * tail) -
      (FreeGroup.norm ((FreeGroup.of x₀) ^ (2 * n - k₀) * tail) - r) = r by
      rw [← happ]; omega,
    List.take_append_of_le_length (by rw [List.length_replicate]; omega),
    List.take_replicate, min_eq_left (by omega), AltTreeGroup.toWord_of_pow]

end NorthSouthAndEndStab

section EndStab

/-- The stabilizer in `AltTreeGroup X` of the positive axis end `posEnd x₀`. -/
def endStab (X : Type*) [Fintype X] [DecidableEq X] (x₀ : X) : Subgroup (AltTreeGroup X) :=
  MulAction.stabilizer (AltTreeGroup X) (posEnd x₀)

@[simp] lemma mem_endStab_iff {X : Type*} [Fintype X] [DecidableEq X] {x₀ : X}
    {g : AltTreeGroup X} :
    g ∈ endStab X x₀ ↔ g • posEnd x₀ = posEnd x₀ := Iff.rfl

lemma hypShift_mem_endStab {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) :
    AltTreeGroup.hypShift x₀ ∈ endStab X x₀ :=
  hypShift_smul_posEnd x₀

lemma isClosed_endStab {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) :
    IsClosed (endStab X x₀ : Set (AltTreeGroup X)) :=
  isClosed_singleton.preimage (continuous_id.smul continuous_const)

lemma not_isCompact_endStab {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) :
    ¬ IsCompact (endStab X x₀ : Set (AltTreeGroup X)) := by
  intro hc
  have hcont : Continuous (fun g : AltTreeGroup X ↦ busemann g (posEnd x₀)) :=
    (isLocallyConstant_busemann.comp_continuous (continuous_id.prodMk continuous_const)).continuous
  have hfin : ((fun g : AltTreeGroup X ↦ busemann g (posEnd x₀)) ''
      (endStab X x₀ : Set _)).Finite :=
    (hc.image hcont).finite_of_discrete
  have hsub : Set.range (fun n : ℕ ↦ (2 * (n : ℤ))) ⊆
      (fun g : AltTreeGroup X ↦ busemann g (posEnd x₀)) '' (endStab X x₀ : Set _) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨AltTreeGroup.hypShift x₀ ^ (n : ℤ), zpow_mem (hypShift_mem_endStab x₀) (n : ℤ),
      busemann_hypShift_zpow_posEnd x₀ n⟩
  have hinf : (Set.range (fun n : ℕ ↦ (2 * (n : ℤ)))).Infinite :=
    Set.infinite_range_of_injective fun a b hab ↦ by omega
  exact hinf (hfin.subset hsub)

/-- Compact subgroup of `endStab X x₀` fixing the vertex `ray (posEnd x₀) r = (of x₀)^r`. -/
def endStabCompact (X : Type*) [Fintype X] [DecidableEq X] (x₀ : X) (r : ℕ) :
    Subgroup (AltTreeGroup X) where
  carrier := {g | g ∈ endStab X x₀ ∧ g (ray (posEnd x₀) r) = ray (posEnd x₀) r}
  one_mem' := ⟨one_mem _, rfl⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by simp [hb.2, ha.2]⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by
    calc a⁻¹ (ray (posEnd x₀) r) = a⁻¹ (a (ray (posEnd x₀) r)) := by rw [ha.2]
      _ = ray (posEnd x₀) r := a.inv_apply_apply _⟩

lemma isCompact_endStabCompact {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (x₀ : X) (r : ℕ) :
    IsCompact (endStabCompact X x₀ r : Set (AltTreeGroup X)) := by
  have hclosed : IsClosed (endStabCompact X x₀ r : Set (AltTreeGroup X)) :=
    (isClosed_endStab x₀).inter (AltTreeGroup.isClosed_eval_eq _ _)
  have hsub : (endStabCompact X x₀ r : Set (AltTreeGroup X)) ⊆
      {g : AltTreeGroup X | FreeGroup.norm (g 1) ≤ 2 * r} := by
    intro g hg
    have htri := wordDist_triangle (1 : FreeGroup X) (ray (posEnd x₀) r) (g 1)
    have h1 : wordDist (1 : FreeGroup X) (ray (posEnd x₀) r) = r := by
      simpa [wordDist] using norm_ray (posEnd x₀) r
    have h2 : wordDist (ray (posEnd x₀) r) (g 1) = r := by
      rw [← hg.2, g.map_wordDist, wordDist_comm]
      simpa [wordDist] using norm_ray (posEnd x₀) r
    change FreeGroup.norm (g 1) ≤ 2 * r
    have h3 : wordDist (1 : FreeGroup X) (g 1) = FreeGroup.norm (g 1) := by simp [wordDist]
    omega
  exact (AltTreeGroup.isCompact_norm_one_le hX x₀ r).of_isClosed_subset hclosed hsub

lemma busemann_eq_zero_of_mem_endStabCompact {X : Type*} [Fintype X] [DecidableEq X]
    {x₀ : X} {r : ℕ} {g : AltTreeGroup X}
    (hg : g ∈ endStabCompact X x₀ r) : busemann g (posEnd x₀) = 0 := by
  let b := busemann g (posEnd x₀)
  let m := FreeGroup.norm (g 1) + r + b.natAbs + 1
  have hm : FreeGroup.norm (g 1) ≤ m := by omega
  have hgm : g (ray (posEnd x₀) m) =
      ray (posEnd x₀) (FreeGroup.norm (g (ray (posEnd x₀) m))) := by
    have h := ray_smul_map_ray g (posEnd x₀) hm
    rw [mem_endStab_iff.mp hg.1] at h
    exact h.symm
  have hb_eq := busemann_eq_sub g (posEnd x₀) hm
  have hnorm_m : FreeGroup.norm (g (ray (posEnd x₀) m)) = (m + b).toNat := by omega
  have hd1 : wordDist (ray (posEnd x₀) r) (ray (posEnd x₀) m) = m - r :=
    wordDist_ray_of_le (posEnd x₀) (by omega)
  have hd2 : wordDist (g (ray (posEnd x₀) r)) (g (ray (posEnd x₀) m)) =
      (m + b).toNat - r := by
    rw [hg.2, hgm, hnorm_m]
    exact wordDist_ray_of_le (posEnd x₀) (by omega)
  rw [g.map_wordDist] at hd2
  omega

lemma endStabCompact_mono {X : Type*} [Fintype X] [DecidableEq X]
    {x₀ : X} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    endStabCompact X x₀ r₁ ≤ endStabCompact X x₀ r₂ := by
  intro g hg
  refine ⟨hg.1, ?_⟩
  have hb := busemann_eq_zero_of_mem_endStabCompact hg
  let M := FreeGroup.norm (g 1) + r₂ + 1
  have hM : FreeGroup.norm (g 1) ≤ M := by omega
  have hgM : g (ray (posEnd x₀) M) = ray (posEnd x₀) M := by
    have h1 := ray_smul_map_ray g (posEnd x₀) hM
    rw [mem_endStab_iff.mp hg.1] at h1
    have h2 := busemann_eq_sub g (posEnd x₀) hM
    have hnm : FreeGroup.norm (g (ray (posEnd x₀) M)) = M := by omega
    rw [hnm] at h1
    exact h1.symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  suffices ∀ k ≤ d, g (ray (posEnd x₀) (r₁ + k)) = ray (posEnd x₀) (r₁ + k) from
    this d le_rfl
  intro k
  induction k with
  | zero => intro _; exact hg.2
  | succ k ih =>
    intro hk
    have hprev : g (ray (posEnd x₀) (r₁ + k)) = ray (posEnd x₀) (r₁ + k) := ih (by omega)
    have hadj : (freeCayleyTree X).Adj (ray (posEnd x₀) (r₁ + k))
        (g (ray (posEnd x₀) (r₁ + k + 1))) := by
      rw [← hprev]
      exact g.map_adj.mpr (adj_ray_succ (posEnd x₀) (r₁ + k))
    have hadj₀ : (freeCayleyTree X).Adj (ray (posEnd x₀) (r₁ + k))
        (ray (posEnd x₀) (r₁ + k + 1)) := adj_ray_succ (posEnd x₀) (r₁ + k)
    have hdist : wordDist (g (ray (posEnd x₀) (r₁ + k + 1))) (ray (posEnd x₀) M) =
        M - (r₁ + k + 1) := by
      rw [← hgM, g.map_wordDist]
      exact wordDist_ray_of_le (posEnd x₀) (by omega)
    have hdist₀ : wordDist (ray (posEnd x₀) (r₁ + k + 1)) (ray (posEnd x₀) M) =
        M - (r₁ + k + 1) := wordDist_ray_of_le (posEnd x₀) (by omega)
    have hdist_p : wordDist (ray (posEnd x₀) (r₁ + k)) (ray (posEnd x₀) M) =
        M - (r₁ + k) := wordDist_ray_of_le (posEnd x₀) (by omega)
    by_contra hne
    exact inBranch_disjoint (x := ray (posEnd x₀) M) hadj hadj₀ hne
      ⟨by rw [inBranch_iff]; omega, by rw [inBranch_iff]; omega⟩

/-- Horospherical subgroup `endStab₀ X x₀ = ⨆ r, endStabCompact X x₀ r`. -/
def endStab₀ (X : Type*) [Fintype X] [DecidableEq X] (x₀ : X) : Subgroup (AltTreeGroup X) :=
  ⨆ r : ℕ, endStabCompact X x₀ r

section EndStabProps

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma mem_endStab₀_iff {x₀ : X} {g : AltTreeGroup X} :
    g ∈ endStab₀ X x₀ ↔ g ∈ endStab X x₀ ∧ busemann g (posEnd x₀) = 0 := by
  constructor
  · intro hg
    have hle : endStab₀ X x₀ ≤
        { carrier := {h | h ∈ endStab X x₀ ∧ busemann h (posEnd x₀) = 0}
          one_mem' := ⟨one_mem _, busemann_one _⟩
          mul_mem' := fun {a b} ha hb ↦ ⟨mul_mem ha.1 hb.1, by
            rw [busemann_mul, mem_endStab_iff.mp hb.1, ha.2, hb.2, add_zero]⟩
          inv_mem' := fun {a} ha ↦ ⟨inv_mem ha.1, by
            have h := busemann_inv a (posEnd x₀)
            rw [mem_endStab_iff.mp ha.1, ha.2] at h
            simpa using h⟩ : Subgroup (AltTreeGroup X) } := by
      refine iSup_le fun r h hr ↦ ⟨hr.1, busemann_eq_zero_of_mem_endStabCompact hr⟩
    exact hle hg
  · rintro ⟨hg, hb⟩
    let r := FreeGroup.norm (g 1)
    have hmem : g ∈ endStabCompact X x₀ r := by
      refine ⟨hg, ?_⟩
      have h1 := ray_smul_map_ray g (posEnd x₀) (m := r) le_rfl
      rw [mem_endStab_iff.mp hg] at h1
      have h2 := busemann_eq_sub g (posEnd x₀) (m := r) le_rfl
      have hnr : FreeGroup.norm (g (ray (posEnd x₀) r)) = r := by omega
      rw [hnr] at h1
      exact h1.symm
    exact Subgroup.mem_iSup_of_mem r hmem

lemma endStab₀_conj_hypShift (x₀ : X) (k : ℤ) {u : AltTreeGroup X}
    (hu : u ∈ endStab₀ X x₀) :
    (AltTreeGroup.hypShift x₀ ^ k) * u * (AltTreeGroup.hypShift x₀ ^ k)⁻¹ ∈
      endStab₀ X x₀ := by
  rw [mem_endStab₀_iff] at hu ⊢
  have hk : AltTreeGroup.hypShift x₀ ^ k ∈ endStab X x₀ :=
    zpow_mem (hypShift_mem_endStab x₀) k
  have hinv := busemann_inv (AltTreeGroup.hypShift x₀ ^ k) (posEnd x₀)
  rw [mem_endStab_iff.mp hk] at hinv
  refine ⟨mul_mem (mul_mem hk hu.1) (inv_mem hk), ?_⟩
  rw [busemann_mul, busemann_mul,
    mem_endStab_iff.mp (inv_mem hk), mem_endStab_iff.mp hu.1, hu.2, hinv]
  omega

/-- Every `g ∈ endStab X x₀` factors as `(hypShift x₀ ^ k) * u` with
`u ∈ endStab₀ X x₀`. -/
theorem endStab_decomp (x₀ : X) {g : AltTreeGroup X} (hg : g ∈ endStab X x₀) :
    ∃ (k : ℤ) (u : AltTreeGroup X), u ∈ endStab₀ X x₀ ∧
      g = (AltTreeGroup.hypShift x₀ ^ k) * u := by
  obtain ⟨k, hk⟩ := even_busemann g (posEnd x₀)
  let u := (AltTreeGroup.hypShift x₀ ^ (-k)) * g
  have hkm : AltTreeGroup.hypShift x₀ ^ (-k) ∈ endStab X x₀ :=
    zpow_mem (hypShift_mem_endStab x₀) (-k)
  refine ⟨k, u, mem_endStab₀_iff.mpr ⟨mul_mem hkm hg, ?_⟩, ?_⟩
  · rw [busemann_mul, mem_endStab_iff.mp hg, busemann_hypShift_zpow_posEnd, hk]
    omega
  · simp [u, ← mul_assoc]

/-- Cartan generation: `ballStab X 0` and `hypShift x₀` generate `AltTreeGroup X`. -/
theorem sup_ballStab_zero_zpowers_hypShift (hX : 3 ≤ Fintype.card X) (x₀ : X) :
    AltTreeGroup.ballStab X 0 ⊔ Subgroup.zpowers (AltTreeGroup.hypShift x₀) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨k₁, k₂, n, hk₁, hk₂, rfl, -⟩ := AltTreeGroup.exists_cartan_decomp hX x₀ g
  refine mul_mem (mul_mem (Subgroup.mem_sup_left hk₁) ?_) (Subgroup.mem_sup_left hk₂)
  exact Subgroup.mem_sup_right ⟨(n : ℤ), by simp⟩

end EndStabProps

end EndStab

end Group.BurgerMozes.TreeBoundary

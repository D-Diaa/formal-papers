module

public import PaperLib.Probability.ContactProcessPhaseTransition.OrientedContour
public import PaperLib.Probability.ContactProcessPhaseTransition.BoxLauncher

/-!
# Tilted Macro-Block Renormalization for the Supercritical 1D Contact Process

Tilted `(+3d, +2d)` three-path macro-blocks `blockGoodAt`, deterministic planar chaining,
and even/odd parity decoupling combined with the oriented Peierls contour bound from
`OrientedContour`.

## Main declarations
- `ProbabilityTheory.macroX`, `ProbabilityTheory.macroT`, `ProbabilityTheory.blockGoodAt`,
  `ProbabilityTheory.hasOpenPathIn_chain_of_macro_seq`.
- `ProbabilityTheory.exists_tilted_macro_renormalization`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter SimpleGraph
open scoped Topology ENNReal NNReal

section MacroBlocks

/-- Spatial offset `macroX d (i, j) = (3 i + 2 j) * d` of macro-block `(i, j)`. -/
def macroX (d : ℕ) (z : ℕ × ℕ) : ℤ :=
  ((3 * z.1 + 2 * z.2 : ℕ) : ℤ) * (d : ℤ)

/-- Time offset `macroT T (i, j) = (i + j) * (2 * T)` of macro-block `(i, j)`. -/
def macroT (T : ℕ) (z : ℕ × ℕ) : ℕ :=
  (z.1 + z.2) * (2 * T)

/-- Definitional expansion of `macroX`. -/
@[simp] theorem macroX_def (d : ℕ) (z : ℕ × ℕ) :
    macroX d z = ((3 * z.1 + 2 * z.2 : ℕ) : ℤ) * (d : ℤ) := rfl

/-- Definitional expansion of `macroT`. -/
@[simp] theorem macroT_def (T : ℕ) (z : ℕ × ℕ) :
    macroT T z = (z.1 + z.2) * (2 * T) := rfl

/-- Tilted `(+3d, +2d)` three-path macro-block goodness predicate at `(x₀, t₀)`. -/
def blockGoodAt (rate : ℝ) (T d K : ℕ) (x₀ : ℤ) (t₀ : ℕ)
    (ω : ContactGraphicalSample ℤ) : Prop :=
  (∃ u ∈ Set.Icc (x₀ + (d : ℤ)) (x₀ + 2 * (d : ℤ)),
    ∃ w ∈ Set.Icc (x₀ - 7 * (d : ℤ)) (x₀ - 2 * (d : ℤ)),
    ∃ v : ℤ, v ≤ x₀ - 11 * (d : ℤ) ∧
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate (x₀ - (K : ℤ)) (x₀ + (K : ℤ))
        (t₀ : ℝ) u ((t₀ + T : ℕ) : ℝ) w ∧
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate (x₀ - (K : ℤ)) (x₀ + (K : ℤ))
        ((t₀ + T : ℕ) : ℝ) w ((t₀ + 2 * T : ℕ) : ℝ) v) ∧
  (∃ u₁ ∈ Set.Icc (x₀ - 8 * (d : ℤ)) (x₀ - 7 * (d : ℤ)),
    ∃ w₁ ∈ Set.Icc (x₀ - 4 * (d : ℤ)) (x₀ + (d : ℤ)),
    ∃ v₁ : ℤ, x₀ + 5 * (d : ℤ) ≤ v₁ ∧
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate (x₀ - (K : ℤ)) (x₀ + (K : ℤ))
        ((t₀ + T : ℕ) : ℝ) u₁ ((t₀ + 2 * T : ℕ) : ℝ) w₁ ∧
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate (x₀ - (K : ℤ)) (x₀ + (K : ℤ))
        ((t₀ + 2 * T : ℕ) : ℝ) w₁ ((t₀ + 3 * T : ℕ) : ℝ) v₁) ∧
  (∃ u₂ ∈ Set.Icc (x₀ - 9 * (d : ℤ)) (x₀ - 8 * (d : ℤ)),
    ∃ w₂ ∈ Set.Icc (x₀ - 5 * (d : ℤ)) x₀,
    ∃ v₂ : ℤ, x₀ + 4 * (d : ℤ) ≤ v₂ ∧
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate (x₀ - (K : ℤ)) (x₀ + (K : ℤ))
        ((t₀ + T : ℕ) : ℝ) u₂ ((t₀ + 2 * T : ℕ) : ℝ) w₂ ∧
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate (x₀ - (K : ℤ)) (x₀ + (K : ℤ))
        ((t₀ + 2 * T : ℕ) : ℝ) w₂ ((t₀ + 3 * T : ℕ) : ℝ) v₂)

theorem measurableSet_blockGoodAt (rate : ℝ) (T d K : ℕ) (x₀ : ℤ) (t₀ : ℕ) :
    MeasurableSet {ω | blockGoodAt rate T d K x₀ t₀ ω} := by
  have hm_trip : ∀ (a₁ b₁ a₂ b₂ : ℤ) (P : ℤ → Prop) (s₁ s₂ s₃ : ℝ),
      MeasurableSet {ω | ∃ u ∈ Set.Icc a₁ b₁, ∃ w ∈ Set.Icc a₂ b₂, ∃ v : ℤ,
        P v ∧
        HasOpenPathIn (canonicalHarrisEnv rate ω) rate
          (x₀ - (K : ℤ)) (x₀ + (K : ℤ)) s₁ u s₂ w ∧
        HasOpenPathIn (canonicalHarrisEnv rate ω) rate
          (x₀ - (K : ℤ)) (x₀ + (K : ℤ)) s₂ w s₃ v} :=
    fun a₁ b₁ a₂ b₂ P s₁ s₂ s₃ ↦ by
      have heq : {ω | ∃ u ∈ Set.Icc a₁ b₁, ∃ w ∈ Set.Icc a₂ b₂, ∃ v : ℤ,
          P v ∧
          HasOpenPathIn (canonicalHarrisEnv rate ω) rate
            (x₀ - (K : ℤ)) (x₀ + (K : ℤ)) s₁ u s₂ w ∧
          HasOpenPathIn (canonicalHarrisEnv rate ω) rate
            (x₀ - (K : ℤ)) (x₀ + (K : ℤ)) s₂ w s₃ v} =
        ⋃ u : ℤ, ⋃ (_ : u ∈ Set.Icc a₁ b₁),
        ⋃ w : ℤ, ⋃ (_ : w ∈ Set.Icc a₂ b₂),
        ⋃ v : ℤ, ⋃ (_ : P v),
          ({ω | HasOpenPathIn (canonicalHarrisEnv rate ω) rate
              (x₀ - (K : ℤ)) (x₀ + (K : ℤ)) s₁ u s₂ w} ∩
           {ω | HasOpenPathIn (canonicalHarrisEnv rate ω) rate
              (x₀ - (K : ℤ)) (x₀ + (K : ℤ)) s₂ w s₃ v}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      rw [heq]
      exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
          (measurableSet_hasOpenPathIn rate _ _ _ _ _ _).inter
            (measurableSet_hasOpenPathIn rate _ _ _ _ _ _)
  exact (hm_trip _ _ _ _ _ _ _ _).inter
    ((hm_trip _ _ _ _ _ _ _ _).inter (hm_trip _ _ _ _ _ _ _ _))

theorem dependsOnCoords_blockGoodAt (rate : ℝ) (T d K : ℕ) (x₀ : ℤ) (t₀ : ℕ) :
    dependsOnCoords (boxCoords (x₀ - (K : ℤ)) (x₀ + (K : ℤ)))
      {ω | blockGoodAt rate T d K x₀ t₀ ω} := by
  intro ω₁ ω₂ hω
  simp only [Set.mem_ofPred_eq, blockGoodAt]
  refine and_congr ?_ (and_congr ?_ ?_) <;>
    exact exists_congr fun u ↦ and_congr_right fun _ ↦
      exists_congr fun w ↦ and_congr_right fun _ ↦
      exists_congr fun v ↦ and_congr_right fun _ ↦
      and_congr (hasOpenPathIn_congr_boxCoords hω) (hasOpenPathIn_congr_boxCoords hω)

theorem blockGoodAt_comap_add_iff (rate : ℝ) (T d K : ℕ) (x₀ a : ℤ) (t₀ : ℕ)
    (ω : ContactGraphicalSample ℤ) :
    blockGoodAt rate T d K x₀ t₀ (comapGraphicalSample (· + a) ω) ↔
      blockGoodAt rate T d K (x₀ + a) t₀ ω := by
  have htrip : ∀ (a₁ b₁ a₂ b₂ : ℤ) (P Q : ℤ → Prop) (s₁ s₂ s₃ : ℝ),
      (∀ v, P v ↔ Q (v + a)) →
      ((∃ u ∈ Set.Icc a₁ b₁, ∃ w ∈ Set.Icc a₂ b₂, ∃ v : ℤ, P v ∧
          HasOpenPathIn (canonicalHarrisEnv rate (comapGraphicalSample (· + a) ω))
            rate (x₀ - (K : ℤ)) (x₀ + (K : ℤ)) s₁ u s₂ w ∧
          HasOpenPathIn (canonicalHarrisEnv rate (comapGraphicalSample (· + a) ω))
            rate (x₀ - (K : ℤ)) (x₀ + (K : ℤ)) s₂ w s₃ v) ↔
        (∃ u ∈ Set.Icc (a₁ + a) (b₁ + a), ∃ w ∈ Set.Icc (a₂ + a) (b₂ + a),
          ∃ v : ℤ, Q v ∧
          HasOpenPathIn (canonicalHarrisEnv rate ω)
            rate (x₀ + a - (K : ℤ)) (x₀ + a + (K : ℤ)) s₁ u s₂ w ∧
          HasOpenPathIn (canonicalHarrisEnv rate ω)
            rate (x₀ + a - (K : ℤ)) (x₀ + a + (K : ℤ)) s₂ w s₃ v)) := by
    intro a₁ b₁ a₂ b₂ P Q s₁ s₂ s₃ hPQ
    have hlo : x₀ - (K : ℤ) + a = x₀ + a - (K : ℤ) := by omega
    have hhi : x₀ + (K : ℤ) + a = x₀ + a + (K : ℤ) := by omega
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, w, ⟨hw1, hw2⟩, v, hv, hp1, hp2⟩
      rw [hasOpenPathIn_comap_add_iff, hlo, hhi] at hp1 hp2
      exact ⟨u + a, ⟨by omega, by omega⟩, w + a, ⟨by omega, by omega⟩,
        v + a, (hPQ v).mp hv, hp1, hp2⟩
    · rintro ⟨u, ⟨hu1, hu2⟩, w, ⟨hw1, hw2⟩, v, hv, hp1, hp2⟩
      refine ⟨u - a, ⟨by omega, by omega⟩, w - a, ⟨by omega, by omega⟩,
        v - a, (hPQ (v - a)).mpr (by simpa using hv), ?_, ?_⟩
      · rw [hasOpenPathIn_comap_add_iff, hlo, hhi]; simpa [sub_add_cancel] using hp1
      · rw [hasOpenPathIn_comap_add_iff, hlo, hhi]; simpa [sub_add_cancel] using hp2
  simp only [blockGoodAt]
  have h1 := htrip (x₀ + d) (x₀ + 2 * d) (x₀ - 7 * d) (x₀ - 2 * d)
    (fun v ↦ v ≤ x₀ - 11 * d) (fun v ↦ v ≤ x₀ + a - 11 * d)
    (t₀ : ℝ) ((t₀ + T : ℕ) : ℝ) ((t₀ + 2 * T : ℕ) : ℝ) (fun v ↦ by omega)
  have h2 := htrip (x₀ - 8 * d) (x₀ - 7 * d) (x₀ - 4 * d) (x₀ + d)
    (fun v ↦ x₀ + 5 * d ≤ v) (fun v ↦ x₀ + a + 5 * d ≤ v)
    ((t₀ + T : ℕ) : ℝ) ((t₀ + 2 * T : ℕ) : ℝ) ((t₀ + 3 * T : ℕ) : ℝ)
    (fun v ↦ by omega)
  have h3 := htrip (x₀ - 9 * d) (x₀ - 8 * d) (x₀ - 5 * d) x₀
    (fun v ↦ x₀ + 4 * d ≤ v) (fun v ↦ x₀ + a + 4 * d ≤ v)
    ((t₀ + T : ℕ) : ℝ) ((t₀ + 2 * T : ℕ) : ℝ) ((t₀ + 3 * T : ℕ) : ℝ)
    (fun v ↦ by omega)
  have heq1 : x₀ + (d : ℤ) + a = x₀ + a + (d : ℤ) ∧
      x₀ + 2 * (d : ℤ) + a = x₀ + a + 2 * (d : ℤ) ∧
      x₀ - 7 * (d : ℤ) + a = x₀ + a - 7 * (d : ℤ) ∧
      x₀ - 2 * (d : ℤ) + a = x₀ + a - 2 * (d : ℤ) := by omega
  have heq2 : x₀ - 8 * (d : ℤ) + a = x₀ + a - 8 * (d : ℤ) ∧
      x₀ - 4 * (d : ℤ) + a = x₀ + a - 4 * (d : ℤ) ∧
      x₀ - 9 * (d : ℤ) + a = x₀ + a - 9 * (d : ℤ) ∧
      x₀ - 5 * (d : ℤ) + a = x₀ + a - 5 * (d : ℤ) := by omega
  rw [heq1.1, heq1.2.1, heq1.2.2.1, heq1.2.2.2] at h1
  rw [heq2.1, heq1.2.2.1, heq2.2.1, heq1.1] at h2
  rw [heq2.2.2.1, heq2.1, heq2.2.2.2] at h3
  exact and_congr h1 (and_congr h2 h3)

private lemma blockGoodAt_truncateSample_iff {rate : ℝ} (hrate : 0 < rate)
    {ω : ContactGraphicalSample ℤ} (hgood : ω ∈ goodGraphicalSet ℤ)
    {T d K t₀ t_cut : ℕ} (hle : t₀ + 3 * T ≤ t_cut) (x₀ : ℤ) :
    blockGoodAt rate T d K x₀ t₀ (truncateSample rate (t_cut : ℝ≥0) ω) ↔
      blockGoodAt rate T d K x₀ t₀ ω := by
  have ht1 : ((t₀ + T : ℕ) : ℝ) ≤ ((t_cut : ℝ≥0) : ℝ) := by
    exact_mod_cast (by omega : t₀ + T ≤ t_cut)
  have ht2 : ((t₀ + 2 * T : ℕ) : ℝ) ≤ ((t_cut : ℝ≥0) : ℝ) := by
    exact_mod_cast (by omega : t₀ + 2 * T ≤ t_cut)
  have ht3 : ((t₀ + 3 * T : ℕ) : ℝ) ≤ ((t_cut : ℝ≥0) : ℝ) := by exact_mod_cast hle
  simp only [blockGoodAt]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact exists_congr fun u ↦ and_congr_right fun _ ↦
      exists_congr fun w ↦ and_congr_right fun _ ↦
      exists_congr fun v ↦ and_congr_right fun _ ↦
      and_congr (hasOpenPathIn_truncateSample_iff hrate hgood ht1)
        (hasOpenPathIn_truncateSample_iff hrate hgood ht2)
  · exact exists_congr fun u ↦ and_congr_right fun _ ↦
      exists_congr fun w ↦ and_congr_right fun _ ↦
      exists_congr fun v ↦ and_congr_right fun _ ↦
      and_congr (hasOpenPathIn_truncateSample_iff hrate hgood ht2)
        (hasOpenPathIn_truncateSample_iff hrate hgood ht3)
  · exact exists_congr fun u ↦ and_congr_right fun _ ↦
      exists_congr fun w ↦ and_congr_right fun _ ↦
      exists_congr fun v ↦ and_congr_right fun _ ↦
      and_congr (hasOpenPathIn_truncateSample_iff hrate hgood ht2)
        (hasOpenPathIn_truncateSample_iff hrate hgood ht3)

theorem blockGoodAt_timeShiftSample_iff {rate : ℝ} (hrate : 0 < rate)
    {ω : ContactGraphicalSample ℤ} (hgood : ω ∈ goodGraphicalSet ℤ)
    {t_cut : ℕ} (hno : NoMarkAt (canonicalHarrisEnv rate ω) (t_cut : ℝ))
    {T d K t₀ : ℕ} (x₀ : ℤ) :
    blockGoodAt rate T d K x₀ t₀ (timeShiftSample rate (t_cut : ℝ≥0) ω) ↔
      blockGoodAt rate T d K x₀ (t₀ + t_cut) ω := by
  have hno' : NoMarkAt (canonicalHarrisEnv rate ω) ((t_cut : ℝ≥0) : ℝ) := by simpa using hno
  have hs0 : (t₀ : ℝ) + ((t_cut : ℝ≥0) : ℝ) = ((t₀ + t_cut : ℕ) : ℝ) := by
    push_cast; ring
  have hs1 : ((t₀ + T : ℕ) : ℝ) + ((t_cut : ℝ≥0) : ℝ) =
      ((t₀ + t_cut + T : ℕ) : ℝ) := by
    push_cast; ring
  have hs2 : ((t₀ + 2 * T : ℕ) : ℝ) + ((t_cut : ℝ≥0) : ℝ) =
      ((t₀ + t_cut + 2 * T : ℕ) : ℝ) := by push_cast; ring
  have hs3 : ((t₀ + 3 * T : ℕ) : ℝ) + ((t_cut : ℝ≥0) : ℝ) =
      ((t₀ + t_cut + 3 * T : ℕ) : ℝ) := by push_cast; ring
  simp only [blockGoodAt]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact exists_congr fun u ↦ and_congr_right fun _ ↦
      exists_congr fun w ↦ and_congr_right fun _ ↦
      exists_congr fun v ↦ and_congr_right fun _ ↦
      and_congr
        (by rw [hasOpenPathIn_timeShiftSample_iff hrate hgood hno' (Nat.cast_nonneg _), hs0, hs1])
        (by rw [hasOpenPathIn_timeShiftSample_iff hrate hgood hno' (Nat.cast_nonneg _), hs1, hs2])
  · exact exists_congr fun u ↦ and_congr_right fun _ ↦
      exists_congr fun w ↦ and_congr_right fun _ ↦
      exists_congr fun v ↦ and_congr_right fun _ ↦
      and_congr
        (by rw [hasOpenPathIn_timeShiftSample_iff hrate hgood hno' (Nat.cast_nonneg _), hs1, hs2])
        (by rw [hasOpenPathIn_timeShiftSample_iff hrate hgood hno' (Nat.cast_nonneg _), hs2, hs3])
  · exact exists_congr fun u ↦ and_congr_right fun _ ↦
      exists_congr fun w ↦ and_congr_right fun _ ↦
      exists_congr fun v ↦ and_congr_right fun _ ↦
      and_congr
        (by rw [hasOpenPathIn_timeShiftSample_iff hrate hgood hno' (Nat.cast_nonneg _), hs1, hs2])
        (by rw [hasOpenPathIn_timeShiftSample_iff hrate hgood hno' (Nat.cast_nonneg _), hs2, hs3])

private lemma measureReal_not_blockGoodAt_le {rate : ℝ} (hrate : 0 < rate)
    {T d B K : ℕ} (hK : 12 * d + B ≤ K) :
    (contactGraphicalMeasure ℤ).real {ω | ¬ blockGoodAt rate T d K 0 0 ω} ≤
      3 * (contactGraphicalMeasure ℤ).real (launcherEvent rate T d B)ᶜ := by
  let P := contactGraphicalMeasure ℤ
  let f1 : ContactGraphicalSample ℤ → ContactGraphicalSample ℤ :=
    comapGraphicalSample Neg.neg ∘ comapGraphicalSample (· + (2 * (d : ℤ)))
  let f2 : ContactGraphicalSample ℤ → ContactGraphicalSample ℤ :=
    timeShiftSample rate (T : ℝ≥0) ∘ comapGraphicalSample (· + (-(8 * (d : ℤ))))
  let f3 : ContactGraphicalSample ℤ → ContactGraphicalSample ℤ :=
    timeShiftSample rate (T : ℝ≥0) ∘ comapGraphicalSample (· + (-(9 * (d : ℤ))))
  have hmp1 : MeasurePreserving f1 P P :=
    measurePreserving_comap_neg.comp (measurePreserving_comap_add _)
  have hmp2 : MeasurePreserving f2 P P :=
    (measurePreserving_timeShiftSample rate (T : ℝ≥0)).comp (measurePreserving_comap_add _)
  have hmp3 : MeasurePreserving f3 P P :=
    (measurePreserving_timeShiftSample rate (T : ℝ≥0)).comp (measurePreserving_comap_add _)
  have hsub_ae : {ω | ¬ blockGoodAt rate T d K 0 0 ω} ≤ᵐ[P]
      ((f1 ⁻¹' (launcherEvent rate T d B)ᶜ) ∪
       (f2 ⁻¹' (launcherEvent rate T d B)ᶜ) ∪
       (f3 ⁻¹' (launcherEvent rate T d B)ᶜ) : Set _) := by
    filter_upwards [ae_mem_goodGraphicalSet (V := ℤ),
      ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate (Nat.cast_nonneg T)] with ω hgood hnoT
    intro hnot
    by_contra hmem
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at hmem
    obtain ⟨⟨h1, h2⟩, h3⟩ := hmem
    refine hnot ⟨?_, ?_, ?_⟩
    · rcases h1 with ⟨u, ⟨hu1, hu2⟩, w, ⟨hw1, hw2⟩, v, hv, hp1, hp2⟩
      dsimp only [f1, Function.comp_apply] at hp1 hp2
      rw [hasOpenPathIn_comap_neg_iff, hasOpenPathIn_comap_add_iff] at hp1 hp2
      refine ⟨-u + 2 * (d : ℤ), ⟨by omega, by omega⟩,
        -w + 2 * (d : ℤ), ⟨by omega, by omega⟩, -v + 2 * (d : ℤ), by omega, ?_, ?_⟩
      · simpa using hp1.mono_box (lo' := -(K : ℤ)) (hi' := (K : ℤ)) (by omega) (by omega)
      · simpa using hp2.mono_box (lo' := -(K : ℤ)) (hi' := (K : ℤ)) (by omega) (by omega)
    · rcases h2 with ⟨u, ⟨hu1, hu2⟩, w, ⟨hw1, hw2⟩, v, hv, hp1, hp2⟩
      dsimp only [f2, Function.comp_apply] at hp1 hp2
      have hgood_s : comapGraphicalSample (· + (-(8 * (d : ℤ)))) ω ∈
          goodGraphicalSet ℤ := by
        intro i; cases i with
        | inl x => exact hgood (.inl (x + -(8 * (d : ℤ))))
        | inr p => exact hgood (.inr (p.1 + -(8 * (d : ℤ)), p.2 + -(8 * (d : ℤ))))
      have hno_s : NoMarkAt
          (canonicalHarrisEnv rate (comapGraphicalSample (· + (-(8 * (d : ℤ)))) ω))
          ((T : ℝ≥0) : ℝ) := by
        rw [canonicalHarrisEnv_comapGraphicalSample]
        exact ⟨fun x hx ↦ hnoT.1 (x + -(8 * (d : ℤ))) (by simpa using hx),
          fun x y hxy ↦ hnoT.2 (x + -(8 * (d : ℤ))) (y + -(8 * (d : ℤ)))
            (by simpa using hxy)⟩
      rw [hasOpenPathIn_timeShiftSample_iff hrate hgood_s hno_s le_rfl,
        hasOpenPathIn_comap_add_iff] at hp1
      rw [hasOpenPathIn_timeShiftSample_iff hrate hgood_s hno_s (Nat.cast_nonneg T),
        hasOpenPathIn_comap_add_iff] at hp2
      have ht1 : (0 : ℝ) + ((T : ℝ≥0) : ℝ) = ((0 + T : ℕ) : ℝ) := by simp
      have ht2 : (T : ℝ) + ((T : ℝ≥0) : ℝ) = ((0 + 2 * T : ℕ) : ℝ) := by push_cast; ring
      have ht3 : ((2 * T : ℕ) : ℝ) + ((T : ℝ≥0) : ℝ) = ((0 + 3 * T : ℕ) : ℝ) := by
        push_cast; ring
      rw [ht1, ht2] at hp1; rw [ht2, ht3] at hp2
      refine ⟨u + -(8 * (d : ℤ)), ⟨by omega, by omega⟩,
        w + -(8 * (d : ℤ)), ⟨by omega, by omega⟩, v + -(8 * (d : ℤ)), by omega, ?_, ?_⟩
      · simpa using hp1.mono_box (lo' := -(K : ℤ)) (hi' := (K : ℤ)) (by omega) (by omega)
      · simpa using hp2.mono_box (lo' := -(K : ℤ)) (hi' := (K : ℤ)) (by omega) (by omega)
    · rcases h3 with ⟨u, ⟨hu1, hu2⟩, w, ⟨hw1, hw2⟩, v, hv, hp1, hp2⟩
      dsimp only [f3, Function.comp_apply] at hp1 hp2
      have hgood_s : comapGraphicalSample (· + (-(9 * (d : ℤ)))) ω ∈
          goodGraphicalSet ℤ := by
        intro i; cases i with
        | inl x => exact hgood (.inl (x + -(9 * (d : ℤ))))
        | inr p => exact hgood (.inr (p.1 + -(9 * (d : ℤ)), p.2 + -(9 * (d : ℤ))))
      have hno_s : NoMarkAt
          (canonicalHarrisEnv rate (comapGraphicalSample (· + (-(9 * (d : ℤ)))) ω))
          ((T : ℝ≥0) : ℝ) := by
        rw [canonicalHarrisEnv_comapGraphicalSample]
        exact ⟨fun x hx ↦ hnoT.1 (x + -(9 * (d : ℤ))) (by simpa using hx),
          fun x y hxy ↦ hnoT.2 (x + -(9 * (d : ℤ))) (y + -(9 * (d : ℤ)))
            (by simpa using hxy)⟩
      rw [hasOpenPathIn_timeShiftSample_iff hrate hgood_s hno_s le_rfl,
        hasOpenPathIn_comap_add_iff] at hp1
      rw [hasOpenPathIn_timeShiftSample_iff hrate hgood_s hno_s (Nat.cast_nonneg T),
        hasOpenPathIn_comap_add_iff] at hp2
      have ht1 : (0 : ℝ) + ((T : ℝ≥0) : ℝ) = ((0 + T : ℕ) : ℝ) := by simp
      have ht2 : (T : ℝ) + ((T : ℝ≥0) : ℝ) = ((0 + 2 * T : ℕ) : ℝ) := by push_cast; ring
      have ht3 : ((2 * T : ℕ) : ℝ) + ((T : ℝ≥0) : ℝ) = ((0 + 3 * T : ℕ) : ℝ) := by
        push_cast; ring
      rw [ht1, ht2] at hp1; rw [ht2, ht3] at hp2
      refine ⟨u + -(9 * (d : ℤ)), ⟨by omega, by omega⟩,
        w + -(9 * (d : ℤ)), ⟨by omega, by omega⟩, v + -(9 * (d : ℤ)), by omega, ?_, ?_⟩
      · simpa using hp1.mono_box (lo' := -(K : ℤ)) (hi' := (K : ℤ)) (by omega) (by omega)
      · simpa using hp2.mono_box (lo' := -(K : ℤ)) (hi' := (K : ℤ)) (by omega) (by omega)
  have hle_m := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  have hmL : NullMeasurableSet (launcherEvent rate T d B)ᶜ P :=
    (measurableSet_launcherEvent rate T d B).compl.nullMeasurableSet
  have hu1 := measureReal_union_le (μ := P)
    (f1 ⁻¹' (launcherEvent rate T d B)ᶜ ∪ f2 ⁻¹' (launcherEvent rate T d B)ᶜ)
    (f3 ⁻¹' (launcherEvent rate T d B)ᶜ)
  have hu2 := measureReal_union_le (μ := P)
    (f1 ⁻¹' (launcherEvent rate T d B)ᶜ) (f2 ⁻¹' (launcherEvent rate T d B)ᶜ)
  rw [hmp1.measureReal_preimage hmL, hmp2.measureReal_preimage hmL] at hu2
  rw [hmp3.measureReal_preimage hmL] at hu1
  rw [← Measure.real_def, ← Measure.real_def] at hle_m
  change P.real _ ≤ 3 * P.real _
  linarith

private lemma macro_step_chain {rate : ℝ} {T d K : ℕ} {x₀ : ℤ} {t₀ : ℕ}
    {ω : ContactGraphicalSample ℤ} {z z' : ℕ × ℕ}
    (hstep : OrientedQuadStep z z')
    (hgood : blockGoodAt rate T d K (x₀ + macroX d z) (t₀ + macroT T z) ω)
    {L R : ℤ} (hL : L ≤ x₀ + macroX d z - (K : ℤ))
    (hR : x₀ + macroX d z + (K : ℤ) ≤ R)
    {a b : ℤ} (ha : a ≤ x₀ + macroX d z - (d : ℤ))
    (hb : x₀ + macroX d z + (d : ℤ) ≤ b)
    (hseed : HasOpenPathIn (canonicalHarrisEnv rate ω) rate L R
      ((t₀ + macroT T z : ℕ) : ℝ) a ((t₀ + macroT T z + T : ℕ) : ℝ) b) :
    ∃ a' b' : ℤ,
      a' ∈ Set.Icc (x₀ + macroX d z' - 7 * (d : ℤ)) (x₀ + macroX d z' - 2 * (d : ℤ)) ∧
      x₀ + macroX d z' + (d : ℤ) ≤ b' ∧
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate L R
        ((t₀ + macroT T z : ℕ) : ℝ) a ((t₀ + macroT T z' : ℕ) : ℝ) a' ∧
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate L R
        ((t₀ + macroT T z' : ℕ) : ℝ) a' ((t₀ + macroT T z' + T : ℕ) : ℝ) b' := by
  let X := x₀ + macroX d z
  let s := t₀ + macroT T z
  have hs' : t₀ + macroT T z' = s + 2 * T := by
    have hadd := hstep.add_eq
    dsimp [s]
    rw [hadd]
    ring
  obtain ⟨⟨u, ⟨hu1, hu2⟩, w, ⟨hw1, hw2⟩, v, hv, hpC1, hpC2⟩,
    ⟨u₁, ⟨hu₁1, hu₁2⟩, w₁, ⟨hw₁1, hw₁2⟩, v₁, hv₁, hpL3a, hpL3b⟩,
    ⟨u₂, ⟨hu₂1, hu₂2⟩, w₂, ⟨hw₂1, hw₂2⟩, v₂, hv₂,
      hpL2a, hpL2b⟩⟩ := hgood
  have hpC1' := hpC1.mono_box hL hR
  have hpC2' := hpC2.mono_box hL hR
  have haw : HasOpenPathIn (canonicalHarrisEnv rate ω) rate L R
      (s : ℝ) a ((s + T : ℕ) : ℝ) w :=
    (hseed.cross hpC1' (by omega) (by omega)).1
  rcases hstep with rfl | rfl
  · have hX' : x₀ + macroX d (z.1 + 1, z.2) = X + 3 * (d : ℤ) := by
      dsimp [X]; ring
    have hpL3a' := hpL3a.mono_box hL hR
    have hpL3b' := hpL3b.mono_box hL hR
    have hww1 : HasOpenPathIn (canonicalHarrisEnv rate ω) rate L R
        ((s + T : ℕ) : ℝ) w ((s + 2 * T : ℕ) : ℝ) w₁ :=
      (hpL3a'.cross hpC2' (by omega) (by omega)).2
    have ht2 : t₀ + macroT T z + 2 * T = t₀ + macroT T (z.1 + 1, z.2) := by
      dsimp only [s] at hs'; omega
    have ht3 : t₀ + macroT T z + 3 * T = t₀ + macroT T (z.1 + 1, z.2) + T := by omega
    refine ⟨w₁, v₁, ⟨by omega, by omega⟩, by omega, ?_, ?_⟩
    · rw [hs']; exact haw.trans hww1
    · simpa only [ht2, ht3] using hpL3b'
  · have hX' : x₀ + macroX d (z.1, z.2 + 1) = X + 2 * (d : ℤ) := by
      dsimp [X]; ring
    have hpL2a' := hpL2a.mono_box hL hR
    have hpL2b' := hpL2b.mono_box hL hR
    have hww2 : HasOpenPathIn (canonicalHarrisEnv rate ω) rate L R
        ((s + T : ℕ) : ℝ) w ((s + 2 * T : ℕ) : ℝ) w₂ :=
      (hpL2a'.cross hpC2' (by omega) (by omega)).2
    have ht2 : t₀ + macroT T z + 2 * T = t₀ + macroT T (z.1, z.2 + 1) := by
      dsimp only [s] at hs'; omega
    have ht3 : t₀ + macroT T z + 3 * T = t₀ + macroT T (z.1, z.2 + 1) + T := by omega
    refine ⟨w₂, v₂, ⟨by omega, by omega⟩, by omega, ?_, ?_⟩
    · rw [hs']; exact haw.trans hww2
    · simpa only [ht2, ht3] using hpL2b'

private lemma hasOpenPathIn_self_of_hasOpenPathIn {E : HarrisEnv ℤ} {rate : ℝ}
    {lo hi u v : ℤ} {s t : ℝ} (hp : HasOpenPathIn E rate lo hi s u t v) :
    HasOpenPathIn E rate lo hi s u s u := by
  refine ⟨hp.1, ?_⟩
  cases hp.2 with
  | residence hst hfree =>
    exact .residence le_rfl (hfree.mono_right (Set.Icc_subset_Icc le_rfl hst))
  | arrowStep hsm _ hfree _ _ =>
    exact .residence le_rfl (hfree.mono_right (Set.Icc_subset_Icc le_rfl hsm))

/-- Deterministic planar chaining along an infinite oriented macro-block sequence `seq`. -/
theorem hasOpenPathIn_chain_of_macro_seq {rate : ℝ} {T d K : ℕ} {x₀ : ℤ} {t₀ : ℕ}
    {ω : ContactGraphicalSample ℤ} {z₀ : ℕ × ℕ} {seq : ℕ → ℕ × ℕ}
    (hseq0 : seq 0 = z₀) (hstep : ∀ m, OrientedQuadStep (seq m) (seq (m + 1)))
    (hgood : ∀ m, blockGoodAt rate T d K
      (x₀ + macroX d (seq m)) (t₀ + macroT T (seq m)) ω) :
    ∃ (u : ℤ) (a : ℕ → ℤ),
      u ∈ Set.Icc (x₀ + macroX d z₀ + (d : ℤ)) (x₀ + macroX d z₀ + 2 * (d : ℤ)) ∧
      a 0 = u ∧
      (∀ m ≥ 1, a m ∈ Set.Icc
        (x₀ + macroX d (seq m) - 7 * (d : ℤ)) (x₀ + macroX d (seq m) - 2 * (d : ℤ))) ∧
      ∀ m₁ m₂, m₁ ≤ m₂ →
        HasOpenPathIn (canonicalHarrisEnv rate ω) rate
          (x₀ + macroX d z₀ - (K : ℤ)) (x₀ + macroX d (seq m₂) + (K : ℤ))
          ((t₀ + macroT T (seq m₁) : ℕ) : ℝ) (a m₁)
          ((t₀ + macroT T (seq m₂) : ℕ) : ℝ) (a m₂) := by
  have hmonoX : ∀ m₁ m₂, m₁ ≤ m₂ → macroX d (seq m₁) ≤ macroX d (seq m₂) := by
    intro m₁ m₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step k _ ih =>
      refine ih.trans ?_
      rcases hstep k with h | h <;> simp only [macroX_def, h] <;> push_cast <;> nlinarith
  obtain ⟨⟨u, ⟨hu1, hu2⟩, w0, ⟨hw01, hw02⟩, v0, hv0, hpC1, hpC2⟩,
    ⟨u₁, ⟨hu₁1, hu₁2⟩, w₁, ⟨hw₁1, hw₁2⟩, v₁, hv₁, hpL3a, hpL3b⟩,
    ⟨u₂, ⟨hu₂1, hu₂2⟩, w₂, ⟨hw₂1, hw₂2⟩, v₂, hv₂,
      hpL2a, hpL2b⟩⟩ := hgood 0
  have h1 : ∃ a1 b1 : ℤ,
      a1 ∈ Set.Icc (x₀ + macroX d (seq 1) - 7 * (d : ℤ))
        (x₀ + macroX d (seq 1) - 2 * (d : ℤ)) ∧
      x₀ + macroX d (seq 1) + (d : ℤ) ≤ b1 ∧
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate
        (x₀ + macroX d z₀ - (K : ℤ)) (x₀ + macroX d (seq 1) + (K : ℤ))
        ((t₀ + macroT T (seq 0) : ℕ) : ℝ) u ((t₀ + macroT T (seq 1) : ℕ) : ℝ) a1 ∧
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate
        (x₀ + macroX d z₀ - (K : ℤ)) (x₀ + macroX d (seq 1) + (K : ℤ))
        ((t₀ + macroT T (seq 1) : ℕ) : ℝ) a1
        ((t₀ + macroT T (seq 1) + T : ℕ) : ℝ) b1 := by
    have hL : x₀ + macroX d z₀ - (K : ℤ) ≤ x₀ + macroX d (seq 0) - (K : ℤ) := by
      rw [hseq0]
    have hR : x₀ + macroX d (seq 0) + (K : ℤ) ≤ x₀ + macroX d (seq 1) + (K : ℤ) := by
      have := hmonoX 0 1 (Nat.zero_le 1); omega
    have hs1 : t₀ + macroT T (seq 1) = t₀ + macroT T (seq 0) + 2 * T := by
      have hadd := (hstep 0).add_eq
      simp only [macroT_def]
      rw [hadd]
      ring
    rcases hstep 0 with hst | hst
    · have hX1 : x₀ + macroX d (seq 1) = x₀ + macroX d (seq 0) + 3 * (d : ℤ) := by
        rw [hst]; simp only [macroX_def]; push_cast; ring
      have hww1 := ((hpL3a.mono_box hL hR).cross (hpC2.mono_box hL hR)
        (by omega) (by omega)).2
      have ht3 : t₀ + macroT T (seq 0) + 3 * T = t₀ + macroT T (seq 1) + T := by omega
      refine ⟨w₁, v₁, ⟨by omega, by omega⟩, by omega, ?_, ?_⟩
      · rw [hs1]; exact (hpC1.mono_box hL hR).trans hww1
      · simpa only [← hs1, ht3] using hpL3b.mono_box hL hR
    · have hX1 : x₀ + macroX d (seq 1) = x₀ + macroX d (seq 0) + 2 * (d : ℤ) := by
        rw [hst]; simp only [macroX_def]; push_cast; ring
      have hww2 := ((hpL2a.mono_box hL hR).cross (hpC2.mono_box hL hR)
        (by omega) (by omega)).2
      have ht3 : t₀ + macroT T (seq 0) + 3 * T = t₀ + macroT T (seq 1) + T := by omega
      refine ⟨w₂, v₂, ⟨by omega, by omega⟩, by omega, ?_, ?_⟩
      · rw [hs1]; exact (hpC1.mono_box hL hR).trans hww2
      · simpa only [← hs1, ht3] using hpL2b.mono_box hL hR
  -- Recursively choose `(a (m + 1), b (m + 1))` for all `m ≥ 0`.
  let State (m : ℕ) := {p : ℤ × ℤ //
    p.1 ∈ Set.Icc (x₀ + macroX d (seq (m + 1)) - 7 * (d : ℤ))
      (x₀ + macroX d (seq (m + 1)) - 2 * (d : ℤ)) ∧
    x₀ + macroX d (seq (m + 1)) + (d : ℤ) ≤ p.2 ∧
    HasOpenPathIn (canonicalHarrisEnv rate ω) rate
      (x₀ + macroX d z₀ - (K : ℤ)) (x₀ + macroX d (seq (m + 1)) + (K : ℤ))
      ((t₀ + macroT T (seq (m + 1)) : ℕ) : ℝ) p.1
      ((t₀ + macroT T (seq (m + 1)) + T : ℕ) : ℝ) p.2}
  have hstep_st : ∀ m (st : State m),
      ∃ st' : State (m + 1),
        HasOpenPathIn (canonicalHarrisEnv rate ω) rate
          (x₀ + macroX d z₀ - (K : ℤ)) (x₀ + macroX d (seq (m + 2)) + (K : ℤ))
          ((t₀ + macroT T (seq (m + 1)) : ℕ) : ℝ) st.1.1
          ((t₀ + macroT T (seq (m + 2)) : ℕ) : ℝ) st'.1.1 := by
    intro m ⟨⟨am, bm⟩, ham, hbm, hseedm⟩
    have hL : x₀ + macroX d z₀ - (K : ℤ) ≤ x₀ + macroX d (seq (m + 1)) - (K : ℤ) := by
      have := hmonoX 0 (m + 1) (Nat.zero_le _); rw [hseq0] at this; omega
    have hR : x₀ + macroX d (seq (m + 1)) + (K : ℤ) ≤
        x₀ + macroX d (seq (m + 2)) + (K : ℤ) := by
      have := hmonoX (m + 1) (m + 2) (Nat.le_succ _); omega
    obtain ⟨a', b', ha', hb', hlink, hseed'⟩ := macro_step_chain (hstep (m + 1)) (hgood (m + 1))
      hL hR (by have := ham.2; omega) hbm (hseedm.mono_box le_rfl hR)
    exact ⟨⟨(a', b'), ha', hb', hseed'⟩, hlink⟩
  obtain ⟨a1, b1, ha1, hb1, hu_a1, hseed1⟩ := h1
  let st0 : State 0 := ⟨(a1, b1), ha1, hb1, hseed1⟩
  let nextSt : ∀ m, State m → State (m + 1) := fun m st ↦ Classical.choose (hstep_st m st)
  let seqSt : ∀ m, State m := Nat.rec st0 nextSt
  have hlink_st : ∀ m,
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate
        (x₀ + macroX d z₀ - (K : ℤ)) (x₀ + macroX d (seq (m + 2)) + (K : ℤ))
        ((t₀ + macroT T (seq (m + 1)) : ℕ) : ℝ) (seqSt m).1.1
        ((t₀ + macroT T (seq (m + 2)) : ℕ) : ℝ) (seqSt (m + 1)).1.1 :=
    fun m ↦ Classical.choose_spec (hstep_st m (seqSt m))
  let a : ℕ → ℤ := fun m ↦ match m with
    | 0 => u
    | m + 1 => (seqSt m).1.1
  have hstep_a : ∀ m,
      HasOpenPathIn (canonicalHarrisEnv rate ω) rate
        (x₀ + macroX d z₀ - (K : ℤ)) (x₀ + macroX d (seq (m + 1)) + (K : ℤ))
        ((t₀ + macroT T (seq m) : ℕ) : ℝ) (a m)
        ((t₀ + macroT T (seq (m + 1)) : ℕ) : ℝ) (a (m + 1)) := by
    intro m
    cases m with
    | zero => exact hu_a1
    | succ k => exact hlink_st k
  refine ⟨u, a, ⟨by rw [← hseq0]; exact hu1, by rw [← hseq0]; exact hu2⟩, rfl, ?_, ?_⟩
  · intro m hm
    cases m with
    | zero => omega
    | succ k => exact (seqSt k).2.1
  · intro m₁ m₂ hle
    induction hle with
    | refl =>
      cases m₁ with
      | zero =>
        have h0 := hasOpenPathIn_self_of_hasOpenPathIn hpC1
        have hL : x₀ + macroX d z₀ - (K : ℤ) ≤
            x₀ + macroX d (seq 0) - (K : ℤ) := by rw [hseq0]
        exact h0.mono_box hL le_rfl
      | succ k =>
        exact hasOpenPathIn_self_of_hasOpenPathIn (seqSt k).2.2.2
    | @step k hmk ih =>
      have hR : x₀ + macroX d (seq k) + (K : ℤ) ≤
          x₀ + macroX d (seq (k + 1)) + (K : ℤ) := by
        have := hmonoX k (k + 1) (Nat.le_succ k); omega
      exact (ih.mono_box le_rfl hR).trans (hstep_a k)

end MacroBlocks

section ParityDecouplingAndPeierls

private def NatPairSep (R₀ : ℕ) (u v : ℕ × ℕ) : Prop :=
  R₀ < Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) ∨ R₀ < Int.natAbs ((u.2 : ℤ) - (v.2 : ℤ))

private def natPairBall (R₀ : ℕ) (u : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (u.1 - R₀) (u.1 + R₀)) ×ˢ (Finset.Icc (u.2 - R₀) (u.2 + R₀))

private lemma mem_natPairBall_of_not_sep {R₀ : ℕ} {u v : ℕ × ℕ}
    (h : ¬ NatPairSep R₀ u v) : v ∈ natPairBall R₀ u := by
  simp only [NatPairSep, not_or, not_lt] at h
  simp only [natPairBall, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma card_natPairBall_le (R₀ : ℕ) (u : ℕ × ℕ) :
    (natPairBall R₀ u).card ≤ (2 * R₀ + 1) ^ 2 := by
  simp only [natPairBall, Finset.card_product, Nat.card_Icc, sq]
  exact Nat.mul_le_mul (by omega) (by omega)

private lemma exists_separated_same_parity_subset (R₀ : ℕ) (S : Finset (ℕ × ℕ)) :
    ∃ (I : Finset (ℕ × ℕ)) (par : ℕ), I ⊆ S ∧
      (∀ z ∈ I, (z.1 + z.2) % 2 = par) ∧
      (∀ u ∈ I, ∀ v ∈ I, u ≠ v → NatPairSep R₀ u v) ∧
      S.card ≤ 2 * (2 * R₀ + 1) ^ 2 * I.card := by
  have hsep : ∀ n (T : Finset (ℕ × ℕ)), T.card ≤ n →
      ∃ I ⊆ T, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → NatPairSep R₀ u v) ∧
        T.card ≤ (2 * R₀ + 1) ^ 2 * I.card := by
    intro n
    induction n with
    | zero =>
      intro T hT
      have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hT)
      subst hTe
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    | succ n ih =>
      intro T hT
      by_cases hTe : T = ∅
      · subst hTe; exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
      · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
        let T' := T \ natPairBall R₀ u
        have hu_ball : u ∈ natPairBall R₀ u :=
          mem_natPairBall_of_not_sep (by simp [NatPairSep])
        have hlt : T'.card < T.card := by
          refine Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub ↦ ?_⟩
          have := hsub hu
          exact (Finset.mem_sdiff.mp this).2 hu_ball
        obtain ⟨I', hI'sub, hI'sep, hI'card⟩ := ih T' (by omega)
        have huI' : u ∉ I' := fun h ↦ (Finset.mem_sdiff.mp (hI'sub h)).2 hu_ball
        refine ⟨insert u I',
          Finset.insert_subset_iff.mpr ⟨hu, hI'sub.trans Finset.sdiff_subset⟩,
          ?_, ?_⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact False.elim (hab rfl)
            · by_contra hns
              exact (Finset.mem_sdiff.mp (hI'sub hb')).2 (mem_natPairBall_of_not_sep hns)
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · by_contra hns
              have hns' : ¬ NatPairSep R₀ b a := by
                simp only [NatPairSep, not_or, not_lt] at hns ⊢; omega
              exact (Finset.mem_sdiff.mp (hI'sub ha')).2 (mem_natPairBall_of_not_sep hns')
            · exact hI'sep a ha' b hb' hab
        · have hcov : T ⊆ T' ∪ natPairBall R₀ u := fun x hx ↦ by
            by_cases hx' : x ∈ natPairBall R₀ u
            · exact Finset.mem_union_right _ hx'
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
          have h1 : T.card ≤ T'.card + (natPairBall R₀ u).card :=
            (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
          have h2 := card_natPairBall_le R₀ u
          rw [Finset.card_insert_of_notMem huI']
          nlinarith
  obtain ⟨I, hIsub, hIsep, hIcard⟩ := hsep S.card S le_rfl
  let I0 := I.filter fun z ↦ (z.1 + z.2) % 2 = 0
  let I1 := I.filter fun z ↦ (z.1 + z.2) % 2 = 1
  have hI_eq : I.card = I0.card + I1.card := by
    have hdisj : Disjoint I0 I1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    have hunion : I0 ∪ I1 = I := by
      ext z
      simp only [I0, I1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hpar : (z.1 + z.2) % 2 = 0 ∨ (z.1 + z.2) % 2 = 1 := by omega
        rcases hpar with h0 | h1
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h1⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  by_cases h01 : I1.card ≤ I0.card
  · refine ⟨I0, 0, (Finset.filter_subset _ _).trans hIsub,
      fun z hz ↦ (Finset.mem_filter.mp hz).2,
      fun u hu v hv huv ↦ hIsep u (Finset.filter_subset _ _ hu) v
        (Finset.filter_subset _ _ hv) huv,
      ?_⟩
    nlinarith
  · refine ⟨I1, 1, (Finset.filter_subset _ _).trans hIsub,
      fun z hz ↦ (Finset.mem_filter.mp hz).2,
      fun u hu v hv huv ↦ hIsep u (Finset.filter_subset _ _ hu) v
        (Finset.filter_subset _ _ hv) huv,
      ?_⟩
    nlinarith

private lemma measure_iInter_same_layer_eq {rate : ℝ} (hrate : 0 < rate)
    {T d K R₀ : ℕ} (hsepK : 2 * K < (R₀ + 1) * d) (x₀ : ℤ) (t₀ L : ℕ)
    (J : Finset (ℕ × ℕ)) (hL : ∀ z ∈ J, z.1 + z.2 = L)
    (hsep : ∀ u ∈ J, ∀ v ∈ J, u ≠ v → NatPairSep R₀ u v) :
    contactGraphicalMeasure ℤ
      (⋂ z ∈ J, {ω | ¬ blockGoodAt rate T d K
        (x₀ + macroX d z) (t₀ + macroT T z) ω}) =
      (contactGraphicalMeasure ℤ {ω | ¬ blockGoodAt rate T d K 0 0 ω}) ^ J.card := by
  let P := contactGraphicalMeasure ℤ
  let t_cut : ℕ := t₀ + L * (2 * T)
  let B₀ : ℕ × ℕ → Set (ContactGraphicalSample ℤ) := fun z ↦
    {ω | ¬ blockGoodAt rate T d K (x₀ + macroX d z) 0 ω}
  have hB₀_meas : ∀ z, MeasurableSet (B₀ z) :=
    fun z ↦ (measurableSet_blockGoodAt rate T d K _ _).compl
  have hae : (⋂ z ∈ J, {ω | ¬ blockGoodAt rate T d K
      (x₀ + macroX d z) (t₀ + macroT T z) ω}) =ᵐ[P]
      (timeShiftSample rate (t_cut : ℝ≥0) ⁻¹' (⋂ z ∈ J, B₀ z) : Set _) := by
    filter_upwards [ae_mem_goodGraphicalSet (V := ℤ),
      ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate (Nat.cast_nonneg t_cut)] with ω hgood hno
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, B₀]
    refine forall₂_congr fun z hz ↦ not_congr ?_
    have hteq : t₀ + macroT T z = 0 + t_cut := by
      dsimp [t_cut]; rw [hL z hz]; omega
    rw [hteq]
    exact (blockGoodAt_timeShiftSample_iff hrate hgood hno (x₀ + macroX d z)).symm
  rw [measure_congr hae,
    (measurePreserving_timeShiftSample rate (t_cut : ℝ≥0)).measure_preimage
      (Finset.measurableSet_biInter J fun z _ ↦ hB₀_meas z).nullMeasurableSet]
  have hdisj : ∀ u ∈ J, ∀ v ∈ J, u ≠ v →
      Disjoint (boxCoords (x₀ + macroX d u - (K : ℤ)) (x₀ + macroX d u + (K : ℤ)))
        (boxCoords (x₀ + macroX d v - (K : ℤ)) (x₀ + macroX d v + (K : ℤ))) := by
    intro u hu v hv huv
    have hLu := hL u hu
    have hLv := hL v hv
    have hs := hsep u hu v hv huv
    have hdiff : R₀ < Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) := by
      rcases hs with h1 | h2
      · exact h1
      · have heq : (u.2 : ℤ) - (v.2 : ℤ) = -((u.1 : ℤ) - (v.1 : ℤ)) := by omega
        rw [heq, Int.natAbs_neg] at h2
        exact h2
    have hXdiff : macroX d u - macroX d v = ((u.1 : ℤ) - (v.1 : ℤ)) * (d : ℤ) := by
      have hu2 : (u.2 : ℤ) = (L : ℤ) - (u.1 : ℤ) := by omega
      have hv2 : (v.2 : ℤ) = (L : ℤ) - (v.1 : ℤ) := by omega
      simp only [macroX_def]; push_cast; rw [hu2, hv2]; ring
    have hge : 2 * (K : ℤ) < |macroX d u - macroX d v| := by
      have h1 : ((R₀ + 1 : ℕ) : ℤ) ≤ |(u.1 : ℤ) - (v.1 : ℤ)| := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hdiff
      have h2 : ((R₀ + 1 : ℕ) : ℤ) * (d : ℤ) ≤ |macroX d u - macroX d v| := by
        rw [hXdiff, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
        exact mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg d)
      have h3 : 2 * (K : ℤ) < ((R₀ + 1 : ℕ) : ℤ) * (d : ℤ) := by exact_mod_cast hsepK
      linarith
    refine disjoint_boxCoords_of_lt ?_
    rcases lt_or_ge (macroX d u) (macroX d v) with hlt | hge'
    · left; rw [abs_of_neg (by omega)] at hge; omega
    · right; rw [abs_of_nonneg (by omega)] at hge; omega
  rw [measure_iInter_eq_prod_of_disjoint_coords J
    (fun z ↦ boxCoords (x₀ + macroX d z - (K : ℤ)) (x₀ + macroX d z + (K : ℤ)))
    B₀ hdisj (fun z _ ↦ hB₀_meas z)
    (fun z _ ↦ fun ω₁ ω₂ hω ↦
      not_congr (dependsOnCoords_blockGoodAt rate T d K _ _ ω₁ ω₂ hω))]
  have hsingle : ∀ z : ℕ × ℕ,
      contactGraphicalMeasure ℤ (B₀ z) =
        contactGraphicalMeasure ℤ {ω | ¬ blockGoodAt rate T d K 0 0 ω} :=
    fun z ↦ by
    have hpre : B₀ z = comapGraphicalSample (· + (x₀ + macroX d z)) ⁻¹'
        {ω | ¬ blockGoodAt rate T d K 0 0 ω} := by
      ext ω
      simp only [B₀, Set.mem_preimage, Set.mem_ofPred_eq]
      exact not_congr (by simpa using (blockGoodAt_comap_add_iff rate T d K 0
        (x₀ + macroX d z) 0 ω).symm)
    rw [hpre]
    exact (measurePreserving_comap_add (x₀ + macroX d z)).measure_preimage
      (measurableSet_blockGoodAt rate T d K 0 0).compl.nullMeasurableSet
  simp_rw [hsingle]
  simp

/-- Even/odd parity decoupling: for a finite set `I` of macro-blocks of constant parity whose
same-layer elements are `R₀`-separated (with `2 * K < (R₀ + 1) * d`), the joint failure
probability is at most `q ^ I.card`. -/
private lemma measure_iInter_not_blockGoodAt_le {rate : ℝ} (hrate : 0 < rate)
    {T d K R₀ : ℕ} (hsepK : 2 * K < (R₀ + 1) * d) (x₀ : ℤ) (t₀ : ℕ)
    (I : Finset (ℕ × ℕ)) (par : ℕ)
    (hpar : ∀ z ∈ I, (z.1 + z.2) % 2 = par)
    (hsep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → NatPairSep R₀ u v) :
    contactGraphicalMeasure ℤ
      (⋂ z ∈ I, {ω | ¬ blockGoodAt rate T d K
        (x₀ + macroX d z) (t₀ + macroT T z) ω}) ≤
      (contactGraphicalMeasure ℤ {ω | ¬ blockGoodAt rate T d K 0 0 ω}) ^ I.card := by
  let P := contactGraphicalMeasure ℤ
  let q := P {ω | ¬ blockGoodAt rate T d K 0 0 ω}
  let B : ℕ × ℕ → Set (ContactGraphicalSample ℤ) := fun z ↦
    {ω | ¬ blockGoodAt rate T d K (x₀ + macroX d z) (t₀ + macroT T z) ω}
  have hB_meas : ∀ z, MeasurableSet (B z) :=
    fun z ↦ (measurableSet_blockGoodAt rate T d K _ _).compl
  suffices h : ∀ (L : ℕ) (J : Finset (ℕ × ℕ)),
      (∀ z ∈ J, z.1 + z.2 ≤ L) →
      (∀ z ∈ J, (z.1 + z.2) % 2 = par) →
      (∀ u ∈ J, ∀ v ∈ J, u ≠ v → NatPairSep R₀ u v) →
      P (⋂ z ∈ J, B z) ≤ q ^ J.card by
    exact h (I.sup fun z ↦ z.1 + z.2) I
      (fun z hz ↦ Finset.le_sup (f := fun z : ℕ × ℕ ↦ z.1 + z.2) hz) hpar hsep
  intro L
  induction L with
  | zero =>
    intro J hJL _ hJsep
    exact (measure_iInter_same_layer_eq hrate hsepK x₀ t₀ 0 J
      (fun z hz ↦ Nat.le_zero.mp (hJL z hz)) hJsep).le
  | succ L ih =>
    intro J hJL hJpar hJsep
    let Jtop := J.filter fun z ↦ z.1 + z.2 = L + 1
    let Jbot := J.filter fun z ↦ z.1 + z.2 ≤ L
    have hdisj_tb : Disjoint Jtop Jbot :=
      Finset.disjoint_filter.mpr fun z _ h1 h2 ↦ by omega
    have hunion_tb : Jtop ∪ Jbot = J := by
      ext z
      simp only [Jtop, Jbot, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      · intro hz
        rcases Nat.lt_or_eq_of_le (hJL z hz) with hlt | heq
        · exact Or.inr ⟨hz, Nat.lt_succ_iff.mp hlt⟩
        · exact Or.inl ⟨hz, heq⟩
    rcases Finset.eq_empty_or_nonempty Jtop with htop_e | ⟨ztop, hztop⟩
    · have hJeq : J = Jbot := by rw [← hunion_tb, htop_e, Finset.empty_union]
      rw [hJeq]
      exact ih Jbot (fun z hz ↦ (Finset.mem_filter.mp hz).2)
        (fun z hz ↦ hJpar z (Finset.filter_subset _ _ hz))
        (fun u hu v hv huv ↦ hJsep u (Finset.filter_subset _ _ hu)
          v (Finset.filter_subset _ _ hv) huv)
    · have hLpar : (L + 1) % 2 = par := by
        have h1 := hJpar ztop (Finset.filter_subset _ _ hztop)
        have h2 := (Finset.mem_filter.mp hztop).2
        omega
      let t_cut : ℕ := t₀ + (L + 1) * (2 * T)
      let B₀ : ℕ × ℕ → Set (ContactGraphicalSample ℤ) := fun z ↦
        {ω | ¬ blockGoodAt rate T d K (x₀ + macroX d z) 0 ω}
      have hbot_le : ∀ z ∈ Jbot, t₀ + macroT T z + 3 * T ≤ t_cut := fun z hz ↦ by
        have h1 := (Finset.mem_filter.mp hz).2
        have h2 := hJpar z (Finset.filter_subset _ _ hz)
        have hgap : z.1 + z.2 + 2 ≤ L + 1 := by omega
        dsimp [t_cut]
        have hmul : (z.1 + z.2 + 2) * (2 * T) ≤ (L + 1) * (2 * T) :=
          Nat.mul_le_mul_right (2 * T) hgap
        have hexp : (z.1 + z.2 + 2) * (2 * T) = (z.1 + z.2) * (2 * T) + 4 * T := by ring
        omega
      have hae_bot : (⋂ z ∈ Jbot, B z) =ᵐ[P]
          (truncateSample rate (t_cut : ℝ≥0) ⁻¹' (⋂ z ∈ Jbot, B z) : Set _) := by
        filter_upwards [ae_mem_goodGraphicalSet (V := ℤ)] with ω hgood
        simp only [Set.mem_preimage, Set.mem_iInter, B, Set.mem_ofPred_eq]
        exact forall₂_congr fun z hz ↦
          not_congr (blockGoodAt_truncateSample_iff hrate hgood (hbot_le z hz) _).symm
      have hae_both : (⋂ z ∈ J, B z) =ᵐ[P]
          ((truncateSample rate (t_cut : ℝ≥0) ⁻¹' (⋂ z ∈ Jbot, B z)) ∩
           (timeShiftSample rate (t_cut : ℝ≥0) ⁻¹' (⋂ z ∈ Jtop, B₀ z)) : Set _) := by
        filter_upwards [ae_mem_goodGraphicalSet (V := ℤ),
          ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate (Nat.cast_nonneg t_cut)] with ω hgood hno
        rw [← hunion_tb]
        simp only [Finset.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
          B, B₀, Set.mem_ofPred_eq]
        constructor
        · intro hall
          refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
          · rw [blockGoodAt_truncateSample_iff hrate hgood (hbot_le z hz)]
            exact hall z (Or.inr hz)
          · have hteq : t₀ + macroT T z = 0 + t_cut := by
              have h1 := (Finset.mem_filter.mp hz).2
              dsimp [t_cut]; rw [h1]; omega
            rw [blockGoodAt_timeShiftSample_iff hrate hgood hno, ← hteq]
            exact hall z (Or.inl hz)
        · rintro ⟨hbot, htop⟩ z (hz | hz)
          · have hteq : t₀ + macroT T z = 0 + t_cut := by
              have h1 := (Finset.mem_filter.mp hz).2
              dsimp [t_cut]; rw [h1]; omega
            have h1 := htop z hz
            rw [blockGoodAt_timeShiftSample_iff hrate hgood hno, ← hteq] at h1
            exact h1
          · have h1 := hbot z hz
            rw [blockGoodAt_truncateSample_iff hrate hgood (hbot_le z hz)] at h1
            exact h1
      have hmeas_bot : MeasurableSet (⋂ z ∈ Jbot, B z) :=
        Finset.measurableSet_biInter Jbot fun z _ ↦ hB_meas z
      have hmeas_top : MeasurableSet (⋂ z ∈ Jtop, B₀ z) :=
        Finset.measurableSet_biInter Jtop fun z _ ↦
          (measurableSet_blockGoodAt rate T d K _ _).compl
      have hind := indepFun_truncateSample_timeShiftSample (V := ℤ) rate (t_cut : ℝ≥0)
      have hprod : P (⋂ z ∈ J, B z) = P (⋂ z ∈ Jbot, B z) * P (⋂ z ∈ Jtop, B₀ z) := by
        rw [measure_congr hae_both,
          (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) _ _ hmeas_bot hmeas_top,
          ← measure_congr hae_bot,
          (measurePreserving_timeShiftSample rate (t_cut : ℝ≥0)).measure_preimage
            hmeas_top.nullMeasurableSet]
      have htop_eq : P (⋂ z ∈ Jtop, B₀ z) = q ^ Jtop.card := by
        have hts : P (⋂ z ∈ Jtop, B z) = P (⋂ z ∈ Jtop, B₀ z) := by
          have hae_top : (⋂ z ∈ Jtop, B z) =ᵐ[P]
              (timeShiftSample rate (t_cut : ℝ≥0) ⁻¹' (⋂ z ∈ Jtop, B₀ z) : Set _) := by
            filter_upwards [ae_mem_goodGraphicalSet (V := ℤ),
              ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate (Nat.cast_nonneg t_cut)] with
              ω hgood hno
            simp only [Set.mem_preimage, Set.mem_iInter, B, B₀, Set.mem_ofPred_eq]
            refine forall₂_congr fun z hz ↦ not_congr ?_
            have hteq : t₀ + macroT T z = 0 + t_cut := by
              have h1 := (Finset.mem_filter.mp hz).2
              dsimp [t_cut]; rw [h1]; omega
            rw [hteq]
            exact (blockGoodAt_timeShiftSample_iff hrate hgood hno _).symm
          rw [measure_congr hae_top,
            (measurePreserving_timeShiftSample rate (t_cut : ℝ≥0)).measure_preimage
              hmeas_top.nullMeasurableSet]
        rw [← hts]
        exact measure_iInter_same_layer_eq hrate hsepK x₀ t₀ (L + 1) Jtop
          (fun z hz ↦ (Finset.mem_filter.mp hz).2)
          (fun u hu v hv huv ↦ hJsep u (Finset.filter_subset _ _ hu)
            v (Finset.filter_subset _ _ hv) huv)
      have hbot_le_q : P (⋂ z ∈ Jbot, B z) ≤ q ^ Jbot.card :=
        ih Jbot (fun z hz ↦ (Finset.mem_filter.mp hz).2)
          (fun z hz ↦ hJpar z (Finset.filter_subset _ _ hz))
          (fun u hu v hv huv ↦ hJsep u (Finset.filter_subset _ _ hu)
            v (Finset.filter_subset _ _ hv) huv)
      have hcard : J.card = Jbot.card + Jtop.card := by
        rw [← hunion_tb, Finset.card_union_of_disjoint hdisj_tb, add_comm]
      rw [hprod, htop_eq, hcard, pow_add]
      exact mul_le_mul_left hbot_le_q _

private lemma mem_list_of_mem_contourStepPairs :
    ∀ {c : List (ℤ × ℤ)} {e : (ℤ × ℤ) × (ℤ × ℤ)},
      e ∈ contourStepPairs c → e.1 ∈ c ∧ e.2 ∈ c
  | [], _, h => by cases h
  | [_], _, h => by cases h
  | a :: b :: rest, e, h => by
    change e ∈ (a, b) :: contourStepPairs (b :: rest) at h
    rw [List.mem_cons] at h
    rcases h with rfl | h'
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := mem_list_of_mem_contourStepPairs h'
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

private lemma manhattan_tour_le_length :
    ∀ (l : List (ℤ × ℤ)) (a b v : ℤ × ℤ),
      l.head? = some a → l.getLast? = some b →
      List.IsChain (fun p q : ℤ × ℤ ↦ (q.1 - p.1).natAbs + (q.2 - p.2).natAbs = 1) l →
      v ∈ l →
      (v.1 - a.1).natAbs + (v.2 - a.2).natAbs +
        (b.1 - v.1).natAbs + (b.2 - v.2).natAbs + 1 ≤ l.length
  | [], _, _, _, _, _, _, hv => by cases hv
  | [x], a, b, v, hhd, hlst, _, hv => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton,
      List.mem_singleton] at hhd hlst hv
    subst hhd; subst hlst; subst hv; simp
  | x :: y :: rest, a, b, v, hhd, hlst, hchain, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    have hlst' : (y :: rest).getLast? = some b := by simpa using hlst
    rw [List.isChain_cons_cons] at hchain
    obtain ⟨hxy, hchain'⟩ := hchain
    rcases List.mem_cons.mp hv with rfl | hv'
    · have ih := manhattan_tour_le_length (y :: rest) y b y rfl hlst' hchain' List.mem_cons_self
      simp only [sub_self, Int.natAbs_zero, zero_add] at ih
      simp only [sub_self, Int.natAbs_zero, zero_add]
      change (b.1 - v.1).natAbs + (b.2 - v.2).natAbs + 1 ≤ (y :: rest).length + 1
      have h1 : (b.1 - v.1).natAbs ≤ (b.1 - y.1).natAbs + (y.1 - v.1).natAbs := by
        simpa [sub_add_sub_cancel] using Int.natAbs_add_le (b.1 - y.1) (y.1 - v.1)
      have h2 : (b.2 - v.2).natAbs ≤ (b.2 - y.2).natAbs + (y.2 - v.2).natAbs := by
        simpa [sub_add_sub_cancel] using Int.natAbs_add_le (b.2 - y.2) (y.2 - v.2)
      omega
    · have ih := manhattan_tour_le_length (y :: rest) y b v rfl hlst' hchain' hv'
      change (v.1 - x.1).natAbs + (v.2 - x.2).natAbs +
        (b.1 - v.1).natAbs + (b.2 - v.2).natAbs + 1 ≤ (y :: rest).length + 1
      have h1 : (v.1 - x.1).natAbs ≤ (v.1 - y.1).natAbs + (y.1 - x.1).natAbs := by
        simpa [sub_add_sub_cancel] using Int.natAbs_add_le (v.1 - y.1) (y.1 - x.1)
      have h2 : (v.2 - x.2).natAbs ≤ (v.2 - y.2).natAbs + (y.2 - x.2).natAbs := by
        simpa [sub_add_sub_cancel] using Int.natAbs_add_le (v.2 - y.2) (y.2 - x.2)
      omega

private lemma add_le_succ_of_mem_contourClosedSites {k : ℕ} {c : List (ℤ × ℤ)}
    (hc : c ∈ anchorDualContours k) {z : ℕ × ℕ} (hz : z ∈ contourClosedSites c) :
    z.1 + z.2 ≤ k + 1 := by
  obtain ⟨hlen, hhd, _, hlst, _, hchain, _⟩ := mem_anchorDualContours_iff.mp hc
  rw [contourClosedSites_def, List.mem_toFinset, List.mem_filterMap] at hz
  obtain ⟨e, he_f, hopt⟩ := hz
  obtain ⟨he_sp, he_dir⟩ := List.mem_filter.mp he_f
  dsimp only at hopt
  split_ifs at hopt with hq
  simp only [Option.some.injEq] at hopt
  have hmem_e := mem_list_of_mem_contourStepPairs he_sp
  have hdir : e.2 = (e.1.1, e.1.2 + 1) ∨ e.2 = (e.1.1 - 1, e.1.2) :=
    of_decide_eq_true he_dir
  have hq_mem : dualStepRightCell e ∈ c := by
    rcases hdir with hup | hleft
    · have hrc : dualStepRightCell e = e.1 := ite_eq_left hup
      rw [hrc]; exact hmem_e.1
    · by_cases hup : e.2 = (e.1.1, e.1.2 + 1)
      · have hrc : dualStepRightCell e = e.1 := ite_eq_left hup
        rw [hrc]; exact hmem_e.1
      · have hrc : dualStepRightCell e = (e.1.1 - 1, e.1.2) := ite_eq_right hup
        rw [hrc, ← hleft]; exact hmem_e.2
  have htour := manhattan_tour_le_length c (0, 1) (0, 1) (dualStepRightCell e)
    hhd hlst hchain hq_mem
  rw [hlen] at htour
  have hq1 : (z.1 : ℤ) = (dualStepRightCell e).1 := by
    rw [← hopt]; exact Int.natAbs_of_nonneg hq.1
  have hq2 : (z.2 : ℤ) = (dualStepRightCell e).2 := by
    rw [← hopt]; exact Int.natAbs_of_nonneg hq.2.1
  omega

/-- König extraction: if the modified configuration forcing levels `< N` to `true` has an infinite
wet cluster, then there exists an infinite oriented path starting at level `N` whose sites are all
open in the original configuration `ω₀`. -/
private lemma exists_inf_oriented_seq_of_infinite {ω₀ : ℕ × ℕ → Bool} {N : ℕ}
    (hinf : (orientedWetCluster (fun z ↦ if z.1 + z.2 < N then true else ω₀ z)).Infinite) :
    ∃ (z₀ : ℕ × ℕ) (seq : ℕ → ℕ × ℕ),
      z₀.1 + z₀.2 = N ∧ seq 0 = z₀ ∧
      (∀ m, OrientedQuadStep (seq m) (seq (m + 1))) ∧
      ∀ m, ω₀ (seq m) = true := by
  let ωN : ℕ × ℕ → Bool := fun z ↦ if z.1 + z.2 < N then true else ω₀ z
  let IsDeep (z : ℕ × ℕ) : Prop :=
    ∀ M : ℕ, ∃ v : ℕ × ℕ, M ≤ v.1 + v.2 ∧ HasOpenOrientedPath ωN z v
  have hlevel_deep : ∃ z₀ ∈ orientedLevelFinset N, IsDeep z₀ := by
    by_contra hnone
    push Not at hnone
    have hnone' : ∀ z ∈ orientedLevelFinset N, ∃ M : ℕ,
        ∀ v : ℕ × ℕ, M ≤ v.1 + v.2 → ¬ HasOpenOrientedPath ωN z v := by
      intro z hz
      have h1 := hnone z hz
      dsimp only [IsDeep] at h1
      push Not at h1
      exact h1
    choose M hM using hnone'
    let Mmax : ℕ := max N ((orientedLevelFinset N).sup'
      ⟨(N, 0), mem_orientedLevelFinset_iff.mpr (by omega)⟩
      fun z ↦ if hz : z ∈ orientedLevelFinset N then M z hz else 0)
    have hsub : orientedWetCluster ωN ⊆
        (Finset.range (Mmax + 1) : Set ℕ) ×ˢ (Finset.range (Mmax + 1) : Set ℕ) := by
      intro v hv
      by_contra hbig
      simp only [Finset.coe_range, Set.mem_prod, Set.mem_Iio,
        not_and_or, not_lt] at hbig
      have hv_ge : Mmax < v.1 + v.2 := by omega
      have hN_le : N ≤ v.1 + v.2 := (le_max_left _ _).trans hv_ge.le
      obtain ⟨z, hzN, _, hzv⟩ := (mem_orientedWetCluster_iff.mp hv).exists_prefix_of_add_eq
        (Nat.zero_le N) hN_le
      have hz_mem : z ∈ orientedLevelFinset N := mem_orientedLevelFinset_iff.mpr hzN
      have hMz_le : M z hz_mem ≤ Mmax := by
        have hsup := Finset.le_sup' (f := fun x ↦ if hx : x ∈ orientedLevelFinset N then M x hx
          else 0) hz_mem
        rw [dite_eq_left hz_mem] at hsup
        exact hsup.trans (le_max_right _ _)
      exact hM z hz_mem v (hMz_le.trans hv_ge.le) hzv
    exact hinf (((Finset.finite_toSet _).prod (Finset.finite_toSet _)).subset hsub)
  have hstep_deep : ∀ z : ℕ × ℕ,
      IsDeep z → IsDeep (z.1 + 1, z.2) ∨ IsDeep (z.1, z.2 + 1) := by
    intro z hz
    by_contra hneither
    dsimp only [IsDeep] at hneither
    push Not at hneither
    obtain ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ := hneither
    obtain ⟨v, hvM, hp⟩ := hz (max (z.1 + z.2 + 1) (max M₁ M₂))
    cases hp with
    | refl _ => have := le_max_left (z.1 + z.2 + 1) (max M₁ M₂); omega
    | step _ hs hrest =>
      have hv1 : M₁ ≤ v.1 + v.2 := (le_max_left _ _).trans ((le_max_right _ _).trans hvM)
      have hv2 : M₂ ≤ v.1 + v.2 := (le_max_right _ _).trans ((le_max_right _ _).trans hvM)
      rcases hs with rfl | rfl
      · exact hM₁ v hv1 hrest
      · exact hM₂ v hv2 hrest
  obtain ⟨z₀, hz₀_mem, hz₀_deep⟩ := hlevel_deep
  have hnext : ∀ st : {z : ℕ × ℕ // IsDeep z},
      ∃ st' : {z : ℕ × ℕ // IsDeep z}, OrientedQuadStep st.1 st'.1 := fun ⟨z, hz⟩ ↦ by
    rcases hstep_deep z hz with h1 | h2
    · exact ⟨⟨(z.1 + 1, z.2), h1⟩, Or.inl rfl⟩
    · exact ⟨⟨(z.1, z.2 + 1), h2⟩, Or.inr rfl⟩
  let seqSub : ℕ → {z : ℕ × ℕ // IsDeep z} :=
    Nat.rec ⟨z₀, hz₀_deep⟩ fun _ st ↦ Classical.choose (hnext st)
  let seq : ℕ → ℕ × ℕ := fun m ↦ (seqSub m).1
  have hstep_seq : ∀ m, OrientedQuadStep (seq m) (seq (m + 1)) :=
    fun m ↦ Classical.choose_spec (hnext (seqSub m))
  have hadd_seq : ∀ m, (seq m).1 + (seq m).2 = N + m := fun m ↦ by
    induction m with
    | zero => exact (mem_orientedLevelFinset_iff.mp hz₀_mem).trans (add_zero N).symm
    | succ m ih => have := (hstep_seq m).add_eq; omega
  refine ⟨z₀, seq, mem_orientedLevelFinset_iff.mp hz₀_mem, rfl, hstep_seq, fun m ↦ ?_⟩
  obtain ⟨v, _, hp⟩ := (seqSub m).2 0
  have htrue : ωN (seq m) = true := hp.start_true
  dsimp only [ωN] at htrue
  have hge : ¬ (seq m).1 + (seq m).2 < N := by have := hadd_seq m; omega
  rw [ite_eq_right hge] at htrue
  exact htrue

/-- Main tilted macro-block renormalization theorem: for any supercritical rate on `ℤ`, there
exist macro-block parameters `T, d, K` (`1 ≤ T`, `1 ≤ d`, `12 * d ≤ K`) such that from every
space-time basepoint `(x₀, t₀)` and every level `N ≥ 1`, an infinite oriented sequence of good
macro-blocks starting at level `N` fails to exist with probability at most `(1 / 2) ^ N`. -/
theorem exists_tilted_macro_renormalization {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    ∃ (T d K : ℕ), 1 ≤ T ∧ 1 ≤ d ∧ 12 * d ≤ K ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (x₀ : ℤ) (t₀ : ℕ),
        (contactGraphicalMeasure ℤ).real
          {ω | ¬ ∃ (z₀ : ℕ × ℕ) (seq : ℕ → ℕ × ℕ),
            z₀.1 + z₀.2 = N ∧ seq 0 = z₀ ∧
            (∀ m, OrientedQuadStep (seq m) (seq (m + 1))) ∧
            ∀ m, blockGoodAt rate T d K
              (x₀ + macroX d (seq m)) (t₀ + macroT T (seq m)) ω} ≤
          (1 / 2 : ℝ) ^ N := by
  have hlt_top := contactCritRate_intLineGraph_lt_top 0
  have hhalf := half_le_contactCritRate_intLineGraph 0
  have hrate_pos : 0 < rate := by
    have h1 : (contactCritRate intLineGraph 0).toReal < rate :=
      (ENNReal.lt_ofReal_iff_toReal_lt hlt_top.ne).mp hrate
    have h2 : (1 : ℝ) / 2 ≤ (contactCritRate intLineGraph 0).toReal := by
      simpa using ENNReal.toReal_mono hlt_top.ne hhalf
    linarith
  have hpos_theta :
      0 < (contactGraphicalMeasure ℤ).real (globalSurvivalEvent intLineGraph rate {0}) := by
    rw [contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
    exact contactThetaVert_pos_of_contactCritRate_lt intLineGraph hrate_pos.le hrate
  have hα : 0 < edgeSpeed rate := edgeSpeed_pos_of_contactCritRate_lt hrate
  obtain ⟨C, hC_pos, hC_bound⟩ := exists_linear_speed_right_bound hrate_pos
  let α := edgeSpeed rate
  -- Choose `R₀` independent of `T` so `2 * K(T) < (R₀ + 1) * d(T)` for all large `T`.
  let R₀ : ℕ := 2 * (12 + Nat.ceil (30 * (C : ℝ) / α)) + 4
  let Bpow : ℕ := 4 * (2 * R₀ + 1) ^ 2
  have hBpow_pos : 1 ≤ Bpow := by
    have h0 : 0 < Bpow := by dsimp [Bpow]; positivity
    omega
  let q_target : ℝ := (1 / 128 : ℝ) ^ Bpow
  have hq_pos : 0 < q_target := by dsimp [q_target]; positivity
  have htend_L := tendsto_measureReal_launcherEvent_compl hrate_pos hpos_theta hα
    (fun m ↦ (hC_bound m).1)
  have hev_L : ∀ᶠ T : ℕ in atTop,
      (contactGraphicalMeasure ℤ).real
        (launcherEvent rate T (Nat.floor ((2 / 15 : ℝ) * α * (T : ℝ))) (2 * C * T))ᶜ ≤
        q_target / 3 := by
    have hmem : Set.Iio (q_target / 3) ∈ 𝓝 (0 : ℝ) :=
      Iio_mem_nhds (div_pos hq_pos (by norm_num))
    filter_upwards [htend_L.eventually hmem] with T hT
    exact le_of_lt hT
  let T_min : ℕ := max 1 (Nat.ceil (30 / α) + 1)
  have hev_all := hev_L.and (eventually_ge_atTop T_min)
  obtain ⟨T, hTq, hTmin⟩ := hev_all.exists
  have hT_ge1 : 1 ≤ T := (le_max_left _ _).trans hTmin
  let d : ℕ := Nat.floor ((2 / 15 : ℝ) * α * (T : ℝ))
  let B : ℕ := 2 * C * T
  let K : ℕ := 12 * d + B
  have hT_big : 30 / α ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hTmin))
  have hαT : 30 ≤ α * (T : ℝ) := by
    have := (div_le_iff₀ hα).mp hT_big; linarith
  have hd_ge1 : 1 ≤ d := by
    refine Nat.le_floor ?_
    nlinarith
  have hd_lower : (1 / 15 : ℝ) * α * (T : ℝ) ≤ (d : ℝ) := by
    have h1 := Nat.sub_one_lt_floor ((2 / 15 : ℝ) * α * (T : ℝ))
    nlinarith
  have hsepK : 2 * K < (R₀ + 1) * d := by
    have hceil : 30 * (C : ℝ) / α ≤ (Nat.ceil (30 * (C : ℝ) / α) : ℝ) := Nat.le_ceil _
    have hB_le : (B : ℝ) ≤ (Nat.ceil (30 * (C : ℝ) / α) : ℝ) * (d : ℝ) := by
      have h1 : 30 * (C : ℝ) ≤ (Nat.ceil (30 * (C : ℝ) / α) : ℝ) * α := by
        have := (div_le_iff₀ hα).mp hceil; linarith
      have h2 : (B : ℝ) = 2 * (C : ℝ) * (T : ℝ) := by dsimp [B]; push_cast; ring
      rw [h2]
      have h3 : 2 * (C : ℝ) * (T : ℝ) ≤ (Nat.ceil (30 * (C : ℝ) / α) : ℝ) *
          ((1 / 15 : ℝ) * α * (T : ℝ)) := by
        have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
        nlinarith
      exact h3.trans (mul_le_mul_of_nonneg_left hd_lower (Nat.cast_nonneg _))
    have hK_le : (2 * K : ℝ) < ((R₀ + 1 : ℕ) : ℝ) * (d : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_ge1
      dsimp only [K, R₀]
      push_cast
      nlinarith
    exact_mod_cast hK_le
  have hq_block : (contactGraphicalMeasure ℤ).real {ω | ¬ blockGoodAt rate T d K 0 0 ω} ≤
      q_target := by
    have h1 := measureReal_not_blockGoodAt_le hrate_pos (T := T) (d := d) (B := B) (K := K) le_rfl
    have h2 : 3 * (contactGraphicalMeasure ℤ).real (launcherEvent rate T d B)ᶜ ≤
        3 * (q_target / 3) := mul_le_mul_of_nonneg_left hTq (by norm_num)
    exact h1.trans (h2.trans (by rw [mul_div_cancel₀ _ (by norm_num)]))
  have hq_enn : contactGraphicalMeasure ℤ {ω | ¬ blockGoodAt rate T d K 0 0 ω} ≤
      ENNReal.ofReal q_target := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hq_block
  refine ⟨T, d, K, hT_ge1, hd_ge1, Nat.le_add_right _ _, fun N hN x₀ t₀ ↦ ?_⟩
  let P := contactGraphicalMeasure ℤ
  let badEv : Set (ContactGraphicalSample ℤ) :=
    {ω | ¬ ∃ (z₀ : ℕ × ℕ) (seq : ℕ → ℕ × ℕ),
      z₀.1 + z₀.2 = N ∧ seq 0 = z₀ ∧
      (∀ m, OrientedQuadStep (seq m) (seq (m + 1))) ∧
      ∀ m, blockGoodAt rate T d K (x₀ + macroX d (seq m)) (t₀ + macroT T (seq m)) ω}
  let contourEv (c : List (ℤ × ℤ)) : Set (ContactGraphicalSample ℤ) :=
    ⋂ z ∈ contourClosedSites c,
      {ω | ¬ blockGoodAt rate T d K (x₀ + macroX d z) (t₀ + macroT T z) ω}
  let k0 : ℕ := max 2 (N - 1)
  have hbad_sub : badEv ⊆
      ⋃ k : ℕ, ⋃ (_ : k0 ≤ k), ⋃ c ∈ anchorDualContours k, contourEv c := by
    intro ω hω
    let ω₀ : ℕ × ℕ → Bool := fun z ↦
      @decide (blockGoodAt rate T d K (x₀ + macroX d z) (t₀ + macroT T z) ω)
        (Classical.propDecidable _)
    let ωN : ℕ × ℕ → Bool := fun z ↦ if z.1 + z.2 < N then true else ω₀ z
    have hfin : (orientedWetCluster ωN).Finite := by
      by_contra hinf
      obtain ⟨z₀, seq, hz₀, hseq0, hstep, htrue⟩ := exists_inf_oriented_seq_of_infinite hinf
      refine hω ⟨z₀, seq, hz₀, hseq0, hstep, fun m ↦ ?_⟩
      exact @of_decide_eq_true _ (Classical.propDecidable _) (htrue m)
    have h0 : ωN (0, 0) = true := by
      dsimp [ωN]; rw [ite_eq_left (by omega : 0 + 0 < N)]
    obtain ⟨k, c, hk2, hc, hclosed⟩ :=
      exists_anchorDualContour_closed_of_finite_orientedWetCluster h0 hfin
    have hcard_pos : 1 ≤ (contourClosedSites c).card := by
      have := le_two_mul_card_contourClosedSites hc; omega
    obtain ⟨z_ex, hz_ex⟩ := Finset.card_pos.mp hcard_pos
    have hz_geN : N ≤ z_ex.1 + z_ex.2 := by
      have hf := hclosed z_ex hz_ex
      dsimp [ωN] at hf
      by_contra hlt
      rw [ite_eq_left (not_le.mp hlt)] at hf
      cases hf
    have hk_ge_N : N - 1 ≤ k := by
      have := add_le_succ_of_mem_contourClosedSites hc hz_ex; omega
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨max_le hk2 hk_ge_N,
      Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩⟩⟩
    simp only [contourEv, Set.mem_iInter, Set.mem_ofPred_eq]
    intro z hz
    have hf := hclosed z hz
    dsimp [ωN] at hf
    by_cases hlt : z.1 + z.2 < N
    · rw [ite_eq_left hlt] at hf; cases hf
    · rw [ite_eq_right hlt] at hf
      exact @of_decide_eq_false _ (Classical.propDecidable _) hf
  have hcontour_le : ∀ k, ∀ c ∈ anchorDualContours k,
      P (contourEv c) ≤ ENNReal.ofReal ((1 / 128 : ℝ) ^ k) := by
    intro k c hc
    obtain ⟨I, par, hIsub, hIpar, hIsep, hIcard⟩ :=
      exists_separated_same_parity_subset R₀ (contourClosedSites c)
    have hk_le : k ≤ Bpow * I.card := by
      have h1 := le_two_mul_card_contourClosedSites hc
      dsimp only [Bpow]
      nlinarith
    have hmono : contourEv c ⊆ ⋂ z ∈ I,
        {ω | ¬ blockGoodAt rate T d K (x₀ + macroX d z) (t₀ + macroT T z) ω} := by
      intro ω hω
      simp only [contourEv, Set.mem_iInter] at hω ⊢
      exact fun z hz ↦ hω z (hIsub hz)
    calc P (contourEv c)
        ≤ P (⋂ z ∈ I, {ω | ¬ blockGoodAt rate T d K
            (x₀ + macroX d z) (t₀ + macroT T z) ω}) := measure_mono hmono
      _ ≤ (P {ω | ¬ blockGoodAt rate T d K 0 0 ω}) ^ I.card :=
          measure_iInter_not_blockGoodAt_le hrate_pos hsepK x₀ t₀ I par hIpar hIsep
      _ ≤ (ENNReal.ofReal q_target) ^ I.card := pow_le_pow_left' hq_enn _
      _ = ENNReal.ofReal ((1 / 128 : ℝ) ^ (Bpow * I.card)) := by
          rw [← ENNReal.ofReal_pow hq_pos.le]
          dsimp [q_target]
          rw [← pow_mul]
      _ ≤ ENNReal.ofReal ((1 / 128 : ℝ) ^ k) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by positivity) (by norm_num) hk_le)
  have hlayer_le : ∀ k : ℕ,
      P (⋃ c ∈ anchorDualContours k, contourEv c) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ k) := by
    intro k
    have hfin_c : (anchorDualContours k).Finite := by
      let box := (Finset.Icc (-(2 * (k : ℤ) + 2)) (2 * (k : ℤ) + 2)) ×ˢ
        (Finset.Icc (-(2 * (k : ℤ) + 2)) (2 * (k : ℤ) + 2))
      have hsub : anchorDualContours k ⊆
          {c : List (ℤ × ℤ) | c.length = 2 * k + 1 ∧ ∀ z ∈ c, z ∈ box} := by
        intro c hc
        obtain ⟨hlen, hhd, _, hlst, _, hchain, _⟩ := mem_anchorDualContours_iff.mp hc
        refine ⟨hlen, fun z hz ↦ ?_⟩
        have ht := manhattan_tour_le_length c (0, 1) (0, 1) z hhd hlst hchain hz
        rw [hlen] at ht
        simp only [box, Finset.mem_product, Finset.mem_Icc]
        omega
      have hfin_box :
          ({c : List (ℤ × ℤ) | c.length = 2 * k + 1 ∧ ∀ z ∈ c, z ∈ box}).Finite := by
        let φ : (Fin (2 * k + 1) → box) → List (ℤ × ℤ) :=
          fun f ↦ List.ofFn fun i ↦ (f i).1
        refine (Set.finite_range φ).subset ?_
        rintro c ⟨hlen, hcbox⟩
        refine ⟨fun i ↦ ⟨c.get (i.cast hlen.symm), hcbox _ (List.get_mem _ _)⟩, ?_⟩
        dsimp [φ]
        apply List.ext_getElem
        · simp [hlen]
        · intro i h1 h2
          simp only [List.getElem_ofFn]
      exact hfin_box.subset hsub
    have hcard_le : hfin_c.toFinset.card ≤ 16 ^ k := by
      have h1 : hfin_c.toFinset.card = (anchorDualContours k).ncard :=
        (Set.ncard_eq_toFinset_card (anchorDualContours k) hfin_c).symm
      rw [h1]
      refine (ncard_anchorDualContours_le k).trans ?_
      have h2 : 4 ^ (2 * k - 1) ≤ 4 ^ (2 * k) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      have h3 : 4 ^ (2 * k) = 16 ^ k := by rw [pow_mul]; norm_num
      omega
    have hunion_eq : (⋃ c ∈ anchorDualContours k, contourEv c) =
        ⋃ c ∈ hfin_c.toFinset, contourEv c := by
      ext ω; simp [Set.Finite.mem_toFinset]
    calc P (⋃ c ∈ anchorDualContours k, contourEv c)
        = P (⋃ c ∈ hfin_c.toFinset, contourEv c) := by rw [hunion_eq]
      _ ≤ ∑ c ∈ hfin_c.toFinset, P (contourEv c) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ hfin_c.toFinset, ENNReal.ofReal ((1 / 128 : ℝ) ^ k) :=
          Finset.sum_le_sum fun c hc ↦ hcontour_le k c (hfin_c.mem_toFinset.mp hc)
      _ = (hfin_c.toFinset.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 128 : ℝ) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16 ^ k : ℝ≥0∞) * ENNReal.ofReal ((1 / 128 : ℝ) ^ k) := by
          refine mul_le_mul_left ?_ _
          exact_mod_cast hcard_le
      _ = ENNReal.ofReal ((1 / 8 : ℝ) ^ k) := by
          rw [show (16 ^ k : ℝ≥0∞) = ENNReal.ofReal ((16 : ℝ) ^ k) by
              rw [ENNReal.ofReal_pow (by positivity)]; norm_num,
            ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
          norm_num
  have hbad_sub' : badEv ⊆ ⋃ m : ℕ, ⋃ c ∈ anchorDualContours (k0 + m), contourEv c := by
    intro ω hω
    obtain ⟨k, hk, hmem⟩ := Set.mem_iUnion₂.mp (hbad_sub hω)
    refine Set.mem_iUnion.mpr ⟨k - k0, ?_⟩
    rwa [Nat.add_sub_of_le hk]
  have hsum_enn : P badEv ≤ ENNReal.ofReal ((8 / 7 : ℝ) * (1 / 8 : ℝ) ^ k0) := by
    have hgeom : ∑' m : ℕ, (1 / 8 : ℝ) ^ (k0 + m) = (8 / 7 : ℝ) * (1 / 8 : ℝ) ^ k0 := by
      have h1 : ∀ m : ℕ, (1 / 8 : ℝ) ^ (k0 + m) = (1 / 8 : ℝ) ^ k0 * (1 / 8 : ℝ) ^ m :=
        fun m ↦ pow_add _ _ _
      simp_rw [h1]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      ring
    have hsumm : Summable fun m : ℕ ↦ (1 / 8 : ℝ) ^ (k0 + m) := by
      have h1 : (fun m : ℕ ↦ (1 / 8 : ℝ) ^ (k0 + m)) =
          fun m ↦ (1 / 8 : ℝ) ^ k0 * (1 / 8 : ℝ) ^ m := funext fun m ↦ pow_add _ _ _
      rw [h1]
      exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    calc P badEv
        ≤ P (⋃ m : ℕ, ⋃ c ∈ anchorDualContours (k0 + m), contourEv c) :=
          measure_mono hbad_sub'
      _ ≤ ∑' m : ℕ, P (⋃ c ∈ anchorDualContours (k0 + m), contourEv c) :=
          measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((1 / 8 : ℝ) ^ (k0 + m)) :=
          tsum_le_tsum fun m ↦ hlayer_le (k0 + m)
      _ = ENNReal.ofReal (∑' m : ℕ, (1 / 8 : ℝ) ^ (k0 + m)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm).symm
      _ = ENNReal.ofReal ((8 / 7 : ℝ) * (1 / 8 : ℝ) ^ k0) := by rw [hgeom]
  have hreal_le : P.real badEv ≤ (8 / 7 : ℝ) * (1 / 8 : ℝ) ^ k0 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  refine hreal_le.trans ?_
  by_cases hN4 : N ≤ 3
  · have hk0_ge : 2 ≤ k0 := le_max_left _ _
    have hpow8 : (1 / 8 : ℝ) ^ k0 ≤ (1 / 8 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hk0_ge
    have hpow2 : (1 / 2 : ℝ) ^ 3 ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hN4
    norm_num at hpow8 hpow2 ⊢
    linarith
  · have hN_ge4 : 4 ≤ N := by omega
    have hk0_ge : N - 1 ≤ k0 := le_max_right _ _
    have h1 : (1 / 8 : ℝ) ^ k0 ≤ (1 / 8 : ℝ) ^ (N - 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hk0_ge
    have h2 : (1 / 8 : ℝ) ^ (N - 1) = (1 / 4 : ℝ) ^ (N - 1) * (1 / 2 : ℝ) ^ (N - 1) := by
      rw [← mul_pow]; norm_num
    have h3 : (1 / 4 : ℝ) ^ (N - 1) ≤ (1 / 4 : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have h4 : (1 / 2 : ℝ) ^ N = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N - 1) := by positivity
    norm_num at h3
    nlinarith

end ParityDecouplingAndPeierls

end ProbabilityTheory


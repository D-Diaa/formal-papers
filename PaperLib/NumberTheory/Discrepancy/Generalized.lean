module

public import PaperLib.NumberTheory.Discrepancy.Sequence

/-!
# Generalized Star Discrepancy on Bounded Regions and Boxes

Theory of normalized generalized star discrepancy $D^*(A, \Omega)$ for finite point sets
$A \subset \mathbb{R}^d$ relative to measurable regions $\Omega \subset \mathbb{R}^d$, unit-cube
equivalence with `linfStarDiscrepancy`, affine box scaling and Halton boxes, and region-union
discrepancy inequalities for null-intersecting measurable regions.

## Main declarations

* `NumberTheory.Discrepancy.nonnegOrthant`, `NumberTheory.Discrepancy.closedBox`:
  the nonnegative orthant $[0, \infty)^d$ and closed boxes $\prod_{i=1}^d [a_i, b_i]$, with
  measurability, compactness, boundedness, volume formula, and boundary-nullness.
* `NumberTheory.Discrepancy.genStarDiscrepancy`,
  `NumberTheory.Discrepancy.genStarDiscrepancy_nonneg`,
  `NumberTheory.Discrepancy.genStarDiscrepancy_le_one`,
  `NumberTheory.Discrepancy.abs_div_card_sub_volume_le_genStarDiscrepancy`:
  normalized generalized star discrepancy $D^*(A, \Omega)$ and its basic bounds.
* `NumberTheory.Discrepancy.genStarDiscrepancy_unitCube`,
  `NumberTheory.Discrepancy.genStarDiscrepancy_image_unitCube`,
  `NumberTheory.Discrepancy.boxScale`, `NumberTheory.Discrepancy.boxUnscale`,
  `NumberTheory.Discrepancy.genStarDiscrepancy_image_boxScale_eq`,
  `NumberTheory.Discrepancy.genStarDiscrepancy_image_boxUnscale_eq`,
  `NumberTheory.Discrepancy.genStarDiscrepancy_image_sub_eq_boxUnscale`:
  unit-cube equivalence with `linfStarDiscrepancy P / N` and affine box scaling/unscaling.
* `NumberTheory.Discrepancy.radicalInverse_injective`,
  `NumberTheory.Discrepancy.haltonSeq_injective`, `NumberTheory.Discrepancy.haltonBox`,
  `NumberTheory.Discrepancy.exists_genStarDiscrepancy_haltonBox_le`,
  `NumberTheory.Discrepancy.tendsto_genStarDiscrepancy_haltonBox_zero`:
  injectivity of Halton sequences, scaled Halton boxes, and $O_d((\log M)^d / M)$ discrepancy
  upper bounds on $[a, b]$.
* `NumberTheory.Discrepancy.genStarDiscrepancy_union_le`,
  `NumberTheory.Discrepancy.genStarDiscrepancy_union_lt`,
  `NumberTheory.Discrepancy.genStarDiscrepancy_biUnion_le`:
  region-union discrepancy inequalities for null-intersecting measurable regions.
-/

public section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal

namespace NumberTheory.Discrepancy

/-! ### 1. Nonnegative Orthant and Closed Boxes -/

/-- The nonnegative orthant $[0, \infty)^d \subset \mathbb{R}^d$. -/
def nonnegOrthant (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- Definitional expansion of `nonnegOrthant`. -/
theorem nonnegOrthant_def (d : ℕ) : nonnegOrthant d = {x | ∀ i, 0 ≤ x i} := by rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =] theorem mem_nonnegOrthant {d : ℕ} {x : Fin d → ℝ} :
    x ∈ nonnegOrthant d ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- The nonnegative orthant `nonnegOrthant d` is measurable. -/
@[measurability] theorem measurableSet_nonnegOrthant (d : ℕ) :
    MeasurableSet (nonnegOrthant d) := by
  rw [show nonnegOrthant d = ⋂ i : Fin d, (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Ici 0 by ext; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ici.preimage (measurable_pi_apply i)

/-- The closed axis-aligned box $\prod_{i=1}^d [a_i, b_i] \subset \mathbb{R}^d$. -/
def closedBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)

/-- Definitional expansion of `closedBox`. -/
theorem closedBox_def {d : ℕ} (a b : Fin d → ℝ) :
    closedBox a b = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := by rfl

/-- Membership characterization for `closedBox`. -/
@[simp, grind =] theorem mem_closedBox {d : ℕ} {a b x : Fin d → ℝ} :
    x ∈ closedBox a b ↔ ∀ i, x i ∈ Set.Icc (a i) (b i) := Set.mem_univ_pi

/-- Every closed box `closedBox a b` is measurable. -/
@[measurability] theorem measurableSet_closedBox {d : ℕ} (a b : Fin d → ℝ) :
    MeasurableSet (closedBox a b) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Every half-open box `axisBox a b` is contained in `closedBox a b`. -/
theorem axisBox_subset_closedBox {d : ℕ} (a b : Fin d → ℝ) :
    axisBox a b ⊆ closedBox a b := fun _ hx ↦
  mem_closedBox.mpr fun i ↦ Set.Ico_subset_Icc_self (mem_axisBox.mp hx i)

/-- If $0 \le a_i$ for all $i$, then `closedBox a b ⊆ nonnegOrthant d`. -/
theorem closedBox_subset_nonnegOrthant {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) :
    closedBox a b ⊆ nonnegOrthant d := fun _ hx ↦
  mem_nonnegOrthant.mpr fun i ↦ (ha i).trans (mem_closedBox.mp hx i).1

/-- Every closed box `closedBox a b` is closed in $\mathbb{R}^d$. -/
theorem isClosed_closedBox {d : ℕ} (a b : Fin d → ℝ) : IsClosed (closedBox a b) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Every closed box `closedBox a b` is compact in $\mathbb{R}^d$. -/
theorem isCompact_closedBox {d : ℕ} (a b : Fin d → ℝ) : IsCompact (closedBox a b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every closed box `closedBox a b` is bounded in $\mathbb{R}^d$. -/
theorem isBounded_closedBox {d : ℕ} (a b : Fin d → ℝ) : Bornology.IsBounded (closedBox a b) :=
  (isCompact_closedBox a b).isBounded

/-- Real-valued Lebesgue volume of `closedBox a b` when $a_i \le b_i$ for all $i$. -/
theorem volume_real_closedBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) :
    volume.real (closedBox a b) = ∏ i : Fin d, (b i - a i) := by
  rw [measureReal_def, closedBox_def, volume_pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i))]

/-- The upper boundary `closedBox a b \ axisBox a b` has Lebesgue measure zero. -/
theorem volume_closedBox_sdiff_axisBox_eq_zero {d : ℕ} (a b : Fin d → ℝ) :
    volume (closedBox a b \ axisBox a b) = 0 := by
  let face (i : Fin d) : Set (Fin d → ℝ) :=
    Set.pi Set.univ (Function.update (fun j ↦ Set.Icc (a j) (b j)) i {b i})
  have hsub : closedBox a b \ axisBox a b ⊆ ⋃ i : Fin d, face i := by
    intro x hx; have hcl := mem_closedBox.mp hx.1
    have hnot : ¬ ∀ i, x i ∈ Set.Ico (a i) (b i) := fun h ↦ hx.2 (mem_axisBox.mpr h)
    push Not at hnot; obtain ⟨i, hi⟩ := hnot
    refine Set.mem_iUnion.mpr ⟨i, fun j _ ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self, Set.mem_singleton_iff]
      exact le_antisymm (hcl j).2 (not_lt.mp fun hlt ↦ hi ⟨(hcl j).1, hlt⟩)
    · simpa [Function.update_of_ne hji] using hcl j
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [show face i = Set.pi Set.univ
      (Function.update (fun j ↦ Set.Icc (a j) (b j)) i {b i}) from rfl, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Lebesgue measure of `closedBox a b` equals that of `axisBox a b`. -/
theorem volume_closedBox_eq_axisBox {d : ℕ} (a b : Fin d → ℝ) :
    volume (closedBox a b) = volume (axisBox a b) := by
  classical
  have hsub : closedBox a b ⊆ axisBox a b ∪ (closedBox a b \ axisBox a b) := fun x hx ↦
    if h : x ∈ axisBox a b then Or.inl h else Or.inr ⟨hx, h⟩
  exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
    (by rw [volume_closedBox_sdiff_axisBox_eq_zero, add_zero])))
    (measure_mono (axisBox_subset_closedBox a b))

/-- Real-valued Lebesgue volume of `closedBox a b` equals that of `axisBox a b`. -/
theorem volume_real_closedBox_eq_axisBox {d : ℕ} (a b : Fin d → ℝ) :
    volume.real (closedBox a b) = volume.real (axisBox a b) := by
  simp only [measureReal_def, volume_closedBox_eq_axisBox]

private lemma volume_real_closedBox_inter_eq_axisBox {d : ℕ} (a b : Fin d → ℝ)
    (B : Set (Fin d → ℝ)) :
    volume.real (closedBox a b ∩ B) = volume.real (axisBox a b ∩ B) := by
  classical
  have hsub : closedBox a b ∩ B ⊆ (axisBox a b ∩ B) ∪ (closedBox a b \ axisBox a b) := fun x hx ↦
    if h : x ∈ axisBox a b then Or.inl ⟨h, hx.2⟩ else Or.inr ⟨hx.1, h⟩
  have h1 : volume (closedBox a b ∩ B) ≤ volume (axisBox a b ∩ B) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans_eq
      (by rw [volume_closedBox_sdiff_axisBox_eq_zero, add_zero]))
  simp only [measureReal_def, le_antisymm h1
    (measure_mono (Set.inter_subset_inter_left B (axisBox_subset_closedBox a b)))]

/-- Every closed box has finite Lebesgue measure. -/
theorem volume_closedBox_ne_top {d : ℕ} (a b : Fin d → ℝ) : volume (closedBox a b) ≠ ⊤ :=
  (isBounded_closedBox a b).measure_lt_top.ne

/-- If $a_i < b_i$ for all $i$, then `closedBox a b` has strictly positive Lebesgue measure. -/
theorem volume_closedBox_pos {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    0 < volume (closedBox a b) := by
  have hvr : 0 < volume.real (closedBox a b) := by
    rw [volume_real_closedBox (fun i ↦ (hab i).le)]
    exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
  by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; simp [measureReal_def, h0] at hvr

/-- `closedBox (0 : Fin d → ℝ) 1` coincides with `Set.Icc (0 : Fin d → ℝ) 1`. -/
theorem closedBox_zero_one_eq_Icc (d : ℕ) :
    closedBox (0 : Fin d → ℝ) 1 = Set.Icc (0 : Fin d → ℝ) 1 := by
  ext x; simp [mem_closedBox, Pi.le_def, forall_and]

/-! ### 2. Generalized Star Discrepancy -/

/-- Normalized generalized star discrepancy $D^*(A, \Omega)$ of a finite point set
$A \subset \mathbb{R}^d$ relative to a region $\Omega \subset \mathbb{R}^d$. -/
noncomputable def genStarDiscrepancy {d : ℕ} (A : Finset (Fin d → ℝ))
    (Ω : Set (Fin d → ℝ)) : ℝ := by
  classical
  exact sSup {r : ℝ | ∃ a : Fin d → ℝ, (∀ i, 0 ≤ a i) ∧
    r = |((A.filter (· ∈ axisBox 0 a)).card : ℝ) / (A.card : ℝ) -
      volume.real (Ω ∩ axisBox 0 a) / volume.real Ω|}

/-- Definitional expansion of `genStarDiscrepancy`. -/
theorem genStarDiscrepancy_def {d : ℕ} (A : Finset (Fin d → ℝ)) (Ω : Set (Fin d → ℝ)) :
    genStarDiscrepancy A Ω =
      sSup {r : ℝ | ∃ a : Fin d → ℝ, (∀ i, 0 ≤ a i) ∧
        r = |((@Finset.filter (Fin d → ℝ) (· ∈ axisBox 0 a)
          (fun _ ↦ Classical.propDecidable _) A).card : ℝ) / (A.card : ℝ) -
          volume.real (Ω ∩ axisBox 0 a) / volume.real Ω|} := by rfl

private lemma card_filter_congr_decidable {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ s).card = (@Finset.filter α p d₂ s).card :=
  Subsingleton.elim d₁ d₂ ▸ rfl

private lemma genStarDiscrepancy_le_of_forall {d : ℕ} {A : Finset (Fin d → ℝ)}
    {Ω : Set (Fin d → ℝ)} {M : ℝ}
    (h : ∀ a : Fin d → ℝ, (∀ i, 0 ≤ a i) →
      |((@Finset.filter (Fin d → ℝ) (· ∈ axisBox 0 a)
          (fun _ ↦ Classical.propDecidable _) A).card : ℝ) / (A.card : ℝ) -
        volume.real (Ω ∩ axisBox 0 a) / volume.real Ω| ≤ M) :
    genStarDiscrepancy A Ω ≤ M := by
  rw [genStarDiscrepancy_def]
  refine csSup_le ⟨|((@Finset.filter (Fin d → ℝ) (· ∈ axisBox 0 (0 : Fin d → ℝ))
      (fun _ ↦ Classical.propDecidable _) A).card : ℝ) / (A.card : ℝ) -
      volume.real (Ω ∩ axisBox 0 (0 : Fin d → ℝ)) / volume.real Ω|, 0, fun _ ↦ le_rfl, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩; exact h a ha

private lemma abs_div_card_sub_volume_le_one_uncond {d : ℕ} (A : Finset (Fin d → ℝ))
    (Ω : Set (Fin d → ℝ)) (a : Fin d → ℝ) [DecidablePred fun x : Fin d → ℝ ↦ x ∈ axisBox 0 a] :
    |((A.filter (· ∈ axisBox 0 a)).card : ℝ) / (A.card : ℝ) -
        volume.real (Ω ∩ axisBox 0 a) / volume.real Ω| ≤ 1 := by
  have h1_nn : 0 ≤ ((A.filter (· ∈ axisBox 0 a)).card : ℝ) / (A.card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1_le : ((A.filter (· ∈ axisBox 0 a)).card : ℝ) / (A.card : ℝ) ≤ 1 := by
    rcases eq_or_ne A.card 0 with h0 | hne
    · simp [h0]
    · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hne)).mpr
        (Nat.cast_le.mpr (Finset.card_filter_le A _))
  have h2_nn : 0 ≤ volume.real (Ω ∩ axisBox 0 a) / volume.real Ω :=
    div_nonneg measureReal_nonneg measureReal_nonneg
  have h2_le : volume.real (Ω ∩ axisBox 0 a) / volume.real Ω ≤ 1 := by
    by_cases htop : volume Ω = ⊤
    · simp [measureReal_def, htop]
    · by_cases hzero : volume Ω = 0
      · simp [measureReal_def, hzero]
      · refine (div_le_one (by rw [measureReal_def]; exact ENNReal.toReal_pos hzero htop)).mpr ?_
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono htop (measure_mono Set.inter_subset_left)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma bddAbove_genStarDiscrepancy {d : ℕ} (A : Finset (Fin d → ℝ)) (Ω : Set (Fin d → ℝ)) :
    BddAbove {r : ℝ | ∃ a : Fin d → ℝ, (∀ i, 0 ≤ a i) ∧
      r = |((@Finset.filter (Fin d → ℝ) (· ∈ axisBox 0 a)
        (fun _ ↦ Classical.propDecidable _) A).card : ℝ) / (A.card : ℝ) -
        volume.real (Ω ∩ axisBox 0 a) / volume.real Ω|} := by
  refine ⟨1, ?_⟩; rintro _ ⟨a, _, rfl⟩
  let _ : DecidablePred fun x : Fin d → ℝ ↦ x ∈ axisBox 0 a := fun _ ↦ Classical.propDecidable _
  exact abs_div_card_sub_volume_le_one_uncond A Ω a

/-- Pointwise anchored-box frequency error is bounded by `genStarDiscrepancy A Ω`. -/
theorem abs_div_card_sub_volume_le_genStarDiscrepancy {d : ℕ} (A : Finset (Fin d → ℝ))
    (Ω : Set (Fin d → ℝ)) {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i)
    [DecidablePred fun x : Fin d → ℝ ↦ x ∈ axisBox 0 a] :
    |((A.filter (· ∈ axisBox 0 a)).card : ℝ) / (A.card : ℝ) -
        volume.real (Ω ∩ axisBox 0 a) / volume.real Ω| ≤
      genStarDiscrepancy A Ω := by
  rw [genStarDiscrepancy_def]
  refine le_csSup (bddAbove_genStarDiscrepancy A Ω) ⟨a, ha, ?_⟩
  congr 4; exact card_filter_congr_decidable A (· ∈ axisBox 0 a) _ _

/-- Nonnegativity of `genStarDiscrepancy`. -/
theorem genStarDiscrepancy_nonneg {d : ℕ} (A : Finset (Fin d → ℝ)) (Ω : Set (Fin d → ℝ)) :
    0 ≤ genStarDiscrepancy A Ω := by
  classical
  exact (abs_nonneg _).trans
    (abs_div_card_sub_volume_le_genStarDiscrepancy A Ω (a := 0) fun _ ↦ le_rfl)

/-- Upper bound `genStarDiscrepancy A Ω ≤ 1` on a nonempty finite set and finite positive-measure
measurable region. -/
theorem genStarDiscrepancy_le_one {d : ℕ} {A : Finset (Fin d → ℝ)} {Ω : Set (Fin d → ℝ)}
    (hA : A.Nonempty) (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volume Ω)
    (hΩ_ne : volume Ω ≠ ⊤) :
    genStarDiscrepancy A Ω ≤ 1 := by
  classical
  refine genStarDiscrepancy_le_of_forall fun a _ ↦ ?_
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hVpos : (0 : ℝ) < volume.real Ω := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hΩ_pos.ne' hΩ_ne
  have hcard_le : ((@Finset.filter (Fin d → ℝ) (· ∈ axisBox 0 a)
        (fun _ ↦ Classical.propDecidable _) A).card : ℝ) / (A.card : ℝ) ≤ 1 :=
    (div_le_one hApos).mpr (Nat.cast_le.mpr (Finset.card_filter_le A _))
  have hsum : volume (Ω ∩ axisBox 0 a) + volume (Ω \ axisBox 0 a) = volume Ω := by
    rw [← measure_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
      (hΩ_meas.diff (measurableSet_axisBox 0 a)), Set.inter_union_sdiff]
  have hvol_le : volume.real (Ω ∩ axisBox 0 a) / volume.real Ω ≤ 1 := by
    refine (div_le_one hVpos).mpr ?_
    rw [measureReal_def, measureReal_def]; exact ENNReal.toReal_mono hΩ_ne (hsum ▸ le_self_add)
  have h1 : 0 ≤ ((@Finset.filter (Fin d → ℝ) (· ∈ axisBox 0 a)
      (fun _ ↦ Classical.propDecidable _) A).card : ℝ) / (A.card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hApos.le
  exact abs_le.mpr ⟨by linarith,
    by linarith [div_nonneg (measureReal_nonneg (μ := volume) (s := Ω ∩ axisBox 0 a)) hVpos.le]⟩

/-- Generalized star discrepancy is unchanged when replacing `closedBox a b` by `axisBox a b`. -/
theorem genStarDiscrepancy_closedBox_eq_axisBox {d : ℕ} (A : Finset (Fin d → ℝ))
    (a b : Fin d → ℝ) :
    genStarDiscrepancy A (closedBox a b) = genStarDiscrepancy A (axisBox a b) := by
  simp only [genStarDiscrepancy_def, volume_real_closedBox_eq_axisBox,
    volume_real_closedBox_inter_eq_axisBox]

/-! ### 3. Unit-Cube Equivalence and Affine Box Scaling -/

/-- Affine scaling map $u \mapsto (a_i + (b_i - a_i) u_i)_{i}$ from $[0, 1]^d$ onto
`closedBox a b`. -/
def boxScale {d : ℕ} (a b u : Fin d → ℝ) : Fin d → ℝ := fun i ↦ a i + (b i - a i) * u i

/-- Definitional expansion of `boxScale`. -/
theorem boxScale_def {d : ℕ} (a b u : Fin d → ℝ) :
    boxScale a b u = fun i ↦ a i + (b i - a i) * u i := by rfl

/-- Coordinatewise evaluation of `boxScale`. -/
@[simp, grind =] theorem boxScale_apply {d : ℕ} (a b u : Fin d → ℝ) (i : Fin d) :
    boxScale a b u i = a i + (b i - a i) * u i := by rfl

/-- Affine unscaling map $x \mapsto ((x_i - a_i) / (b_i - a_i))_i$ from `closedBox a b` onto
$[0, 1]^d$. -/
noncomputable def boxUnscale {d : ℕ} (a b x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (x i - a i) / (b i - a i)

/-- Definitional expansion of `boxUnscale`. -/
theorem boxUnscale_def {d : ℕ} (a b x : Fin d → ℝ) :
    boxUnscale a b x = fun i ↦ (x i - a i) / (b i - a i) := by rfl

/-- Coordinatewise evaluation of `boxUnscale`. -/
@[simp, grind =] theorem boxUnscale_apply {d : ℕ} (a b x : Fin d → ℝ) (i : Fin d) :
    boxUnscale a b x i = (x i - a i) / (b i - a i) := by rfl

/-- Unscaling cancels scaling whenever $a_i < b_i$ for all $i$. -/
@[simp, grind =] theorem boxUnscale_boxScale {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (u : Fin d → ℝ) : boxUnscale a b (boxScale a b u) = u := by
  ext i; simp [boxUnscale_apply, boxScale_apply, mul_div_cancel_left₀ _ (sub_pos.mpr (hab i)).ne']

/-- Scaling cancels unscaling whenever $a_i < b_i$ for all $i$. -/
@[simp, grind =] theorem boxScale_boxUnscale {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (x : Fin d → ℝ) : boxScale a b (boxUnscale a b x) = x := by
  ext i; simp [boxScale_apply, boxUnscale_apply, mul_div_cancel₀ _ (sub_pos.mpr (hab i)).ne']

/-- Injectivity of `boxScale a b` when $a_i < b_i$ for all $i$. -/
theorem boxScale_injective {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    Function.Injective (boxScale a b) := fun _ _ h ↦ by
  simpa [boxUnscale_boxScale hab] using congrArg (boxUnscale a b) h

/-- Injectivity of `boxUnscale a b` when $a_i < b_i$ for all $i$. -/
theorem boxUnscale_injective {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    Function.Injective (boxUnscale a b) := fun _ _ h ↦ by
  simpa [boxScale_boxUnscale hab] using congrArg (boxScale a b) h

/-- Characterization of `boxScale a b u ∈ axisBox a b` when $a_i < b_i$ for all $i$. -/
theorem boxScale_mem_axisBox_iff {d : ℕ} {a b u : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    boxScale a b u ∈ axisBox a b ↔ u ∈ unitCube d := by
  simp only [mem_axisBox, mem_unitCube, Set.mem_Ico, boxScale_apply]
  refine forall_congr' fun i ↦ ?_; have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨nonneg_of_mul_nonneg_right (by linarith) hpos,
    (mul_lt_iff_lt_one_right hpos).mp (by linarith)⟩, fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- Characterization of `boxScale a b u ∈ closedBox a b` when $a_i < b_i$ for all $i$. -/
theorem boxScale_mem_closedBox_iff {d : ℕ} {a b u : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    boxScale a b u ∈ closedBox a b ↔ u ∈ closedBox 0 1 := by
  simp only [mem_closedBox, Set.mem_Icc, Pi.zero_apply, Pi.one_apply, boxScale_apply]
  refine forall_congr' fun i ↦ ?_; have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨nonneg_of_mul_nonneg_right (by linarith) hpos,
    (mul_le_iff_le_one_right hpos).mp (by linarith)⟩, fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- Characterization of `boxUnscale a b x ∈ unitCube d` when $a_i < b_i$ for all $i$. -/
theorem boxUnscale_mem_unitCube_iff {d : ℕ} {a b x : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    boxUnscale a b x ∈ unitCube d ↔ x ∈ axisBox a b := by
  rw [← boxScale_mem_axisBox_iff hab, boxScale_boxUnscale hab]

/-- Characterization of `boxUnscale a b x ∈ closedBox 0 1` when $a_i < b_i$ for all $i$. -/
theorem boxUnscale_mem_closedBox_iff {d : ℕ} {a b x : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    boxUnscale a b x ∈ closedBox 0 1 ↔ x ∈ closedBox a b := by
  rw [← boxScale_mem_closedBox_iff hab, boxScale_boxUnscale hab]

private lemma sSup_image_div_eq {α : Type*} {S : Set α} (hSne : S.Nonempty)
    {f : α → ℝ} (hbdd : BddAbove (f '' S)) {N : ℝ} (hN : 0 < N) :
    sSup ((fun t ↦ f t / N) '' S) = sSup (f '' S) / N := by
  obtain ⟨t₀, ht₀⟩ := hSne
  have hbdd_div : BddAbove ((fun t ↦ f t / N) '' S) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M / N, fun _ ⟨t, ht, he⟩ ↦ he ▸ div_le_div_of_nonneg_right (hM ⟨t, ht, rfl⟩) hN.le⟩
  refine le_antisymm
    (csSup_le ⟨f t₀ / N, t₀, ht₀, rfl⟩ fun _ ⟨t, ht, he⟩ ↦
      he ▸ div_le_div_of_nonneg_right (le_csSup hbdd ⟨t, ht, rfl⟩) hN.le)
    ((div_le_iff₀ hN).mpr (csSup_le ⟨f t₀, t₀, ht₀, rfl⟩ fun _ ⟨t, ht, he⟩ ↦
      he ▸ (div_le_iff₀ hN).mp (le_csSup hbdd_div ⟨t, ht, rfl⟩)))

private lemma volume_real_closedBox_inter_axisBox_zero_div {d : ℕ} {a b c : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) :
    volume.real (closedBox a b ∩ axisBox 0 c) / volume.real (closedBox a b) =
      volume.real (axisBox 0 fun i ↦ min 1 (max 0 ((c i - a i) / (b i - a i)))) := by
  let t : Fin d → ℝ := fun i ↦ min 1 (max 0 ((c i - a i) / (b i - a i)))
  have ht0 : ∀ i, 0 ≤ t i := fun i ↦ le_min zero_le_one (le_max_left _ _)
  rw [volume_real_closedBox_inter_eq_axisBox, volume_real_axisBox_zero ht0]
  by_cases hlt : ∀ i, a i < c i
  · have hinter : axisBox a b ∩ axisBox 0 c = axisBox a fun i ↦ min (b i) (c i) := by
      ext z; simp only [Set.mem_inter_iff, mem_axisBox, Set.mem_Ico, Pi.zero_apply]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨(h1 i).1, lt_min (h1 i).2 (h2 i).2⟩,
        fun h ↦ ⟨fun i ↦ ⟨(h i).1, (h i).2.trans_le (min_le_left _ _)⟩,
          fun i ↦ ⟨(ha i).trans (h i).1, (h i).2.trans_le (min_le_right _ _)⟩⟩⟩
    rw [hinter, volume_real_axisBox (fun i ↦ le_min (hab i).le (hlt i).le),
      volume_real_closedBox (fun i ↦ (hab i).le), ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
    have hnn : 0 ≤ (c i - a i) / (b i - a i) := div_nonneg (sub_nonneg.mpr (hlt i).le) hpos.le
    dsimp only [t]; rw [max_eq_right hnn]
    rcases le_total (b i) (c i) with hbc | hcb
    · rw [min_eq_left hbc, div_self hpos.ne', min_eq_left ((one_le_div hpos).mpr (by linarith))]
    · rw [min_eq_right hcb, min_eq_right ((div_le_one hpos).mpr (by linarith))]
  · push Not at hlt; obtain ⟨i₀, hi₀⟩ := hlt
    have hempty : axisBox a b ∩ axisBox 0 c = ∅ := by
      ext z; simp only [Set.mem_inter_iff, mem_axisBox, Set.mem_Ico, Pi.zero_apply,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; linarith [(h1 i₀).1, (h2 i₀).2]
    have ht0' : t i₀ = 0 := by
      have hle : (c i₀ - a i₀) / (b i₀ - a i₀) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi₀) (sub_pos.mpr (hab i₀)).le
      dsimp only [t]; rw [max_eq_left hle, min_eq_right zero_le_one]
    rw [hempty, measureReal_empty, zero_div, Finset.prod_eq_zero (Finset.mem_univ i₀) ht0']

private lemma boxScale_mem_axisBox_zero_iff {d : ℕ} {a b c u : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) (hu : u ∈ unitCube d) :
    boxScale a b u ∈ axisBox 0 c ↔
      u ∈ axisBox 0 fun i ↦ min 1 (max 0 ((c i - a i) / (b i - a i))) := by
  simp only [mem_axisBox, Set.mem_Ico, Pi.zero_apply, boxScale_apply]
  refine forall_congr' fun i ↦ ?_
  have hui := mem_unitCube.mp hu i; have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
  simp only [hui.1, add_nonneg (ha i) (mul_nonneg hpos.le hui.1), true_and]
  by_cases hca : c i ≤ a i
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hca) hpos.le),
      min_eq_right zero_le_one]
    exact ⟨fun h ↦ by exfalso; nlinarith [hui.1], fun h ↦ by exfalso; linarith [hui.1]⟩
  · push Not at hca
    rw [max_eq_right (div_nonneg (sub_nonneg.mpr hca.le) hpos.le)]
    by_cases hcb : b i ≤ c i
    · rw [min_eq_left ((one_le_div hpos).mpr (by linarith))]
      exact ⟨fun _ ↦ hui.2, fun _ ↦ by nlinarith [hui.2]⟩
    · push Not at hcb
      rw [min_eq_right ((div_le_one hpos).mpr (by linarith)), lt_div_iff₀ hpos]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- On `unitCube d`, `genStarDiscrepancy A (unitCube d)` reduces to the supremum over
`t ∈ Set.Icc 0 1` whenever `(A : Set _) ⊆ unitCube d`. -/
theorem genStarDiscrepancy_unitCube {d : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : (A : Set (Fin d → ℝ)) ⊆ unitCube d) :
    genStarDiscrepancy A (unitCube d) =
      sSup ((fun t ↦ |((@Finset.filter (Fin d → ℝ) (· ∈ axisBox 0 t)
          (fun _ ↦ Classical.propDecidable _) A).card : ℝ) / (A.card : ℝ) -
        volume.real (axisBox 0 t)|) '' Set.Icc (0 : Fin d → ℝ) 1) := by
  classical
  have hvol1 : volume.real (unitCube d) = 1 := volume_real_unitCube d
  have hinter_icc (t : Fin d → ℝ) (ht : t ∈ Set.Icc (0 : Fin d → ℝ) 1) :
      unitCube d ∩ axisBox 0 t = axisBox 0 t := by
    ext z; simp only [Set.mem_inter_iff, mem_unitCube, mem_axisBox, Set.mem_Ico, Pi.zero_apply]
    exact and_iff_right_of_imp fun hz i ↦ ⟨(hz i).1, (hz i).2.trans_le (ht.2 i)⟩
  refine le_antisymm ?_ ?_
  · refine genStarDiscrepancy_le_of_forall fun a ha ↦ ?_
    let t : Fin d → ℝ := fun i ↦ min (a i) 1
    have ht_mem : t ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
      ⟨fun i ↦ le_min (ha i) zero_le_one, fun i ↦ min_le_right _ _⟩
    have hfilt : A.filter (· ∈ axisBox 0 a) = A.filter (· ∈ axisBox 0 t) := by
      ext z; simp only [Finset.mem_filter]; refine and_congr_right fun hz ↦ ?_
      have hzu := mem_unitCube.mp (hA hz)
      simp only [mem_axisBox, Set.mem_Ico, Pi.zero_apply, t]
      exact forall_congr' fun i ↦ ⟨fun h ↦ ⟨h.1, lt_min h.2 (hzu i).2⟩,
        fun h ↦ ⟨h.1, h.2.trans_le (min_le_left _ _)⟩⟩
    have hinter : unitCube d ∩ axisBox 0 a = axisBox 0 t := by
      ext z; simp only [Set.mem_inter_iff, mem_unitCube, mem_axisBox, Set.mem_Ico, Pi.zero_apply, t]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨(h1 i).1, lt_min (h2 i).2 (h1 i).2⟩,
        fun h ↦ ⟨fun i ↦ ⟨(h i).1, (h i).2.trans_le (min_le_right _ _)⟩,
          fun i ↦ ⟨(h i).1, (h i).2.trans_le (min_le_left _ _)⟩⟩⟩
    have hbdd : BddAbove ((fun t ↦ |((@Finset.filter (Fin d → ℝ) (· ∈ axisBox 0 t)
          (fun _ ↦ Classical.propDecidable _) A).card : ℝ) / (A.card : ℝ) -
        volume.real (axisBox 0 t)|) '' Set.Icc (0 : Fin d → ℝ) 1) := by
      refine ⟨1, ?_⟩; rintro _ ⟨t', ht', rfl⟩
      have hle := abs_div_card_sub_volume_le_one_uncond A (unitCube d) t'
      rw [hinter_icc t' ht', hvol1, div_one] at hle
      dsimp only; rw [← card_filter_congr_decidable A (· ∈ axisBox 0 t') _ _]; exact hle
    refine le_csSup hbdd ⟨t, ht_mem, ?_⟩
    rw [hinter, hvol1, div_one, card_filter_congr_decidable A (· ∈ axisBox 0 a) _ _]
    rw [hfilt, card_filter_congr_decidable A (· ∈ axisBox 0 t) _ _]
  · refine csSup_le ⟨|((A.filter (· ∈ axisBox 0 (0 : Fin d → ℝ))).card : ℝ) / (A.card : ℝ) -
        volume.real (axisBox 0 (0 : Fin d → ℝ))|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hle := abs_div_card_sub_volume_le_genStarDiscrepancy A (unitCube d) fun i ↦ ht.1 i
    rw [hinter_icc t ht, hvol1, div_one] at hle
    rwa [card_filter_congr_decidable A (· ∈ axisBox 0 t) _ _] at hle

/-- Equivalence between `genStarDiscrepancy (Finset.univ.image P) (unitCube d)` and
`linfStarDiscrepancy P / N` for any injective `N`-point configuration ($N \ge 1$) in
$[0, 1)^d$. -/
theorem genStarDiscrepancy_image_unitCube {d N : ℕ} (hN : 0 < N)
    {P : Fin N → Fin d → ℝ} (hPinj : Function.Injective P) (hPmem : ∀ k, P k ∈ unitCube d) :
    genStarDiscrepancy (Finset.univ.image P) (unitCube d) = linfStarDiscrepancy P / (N : ℝ) := by
  classical
  have himg_sub : (Finset.univ.image P : Set (Fin d → ℝ)) ⊆ unitCube d := by
    rintro _ hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact hPmem k
  have hcard : (Finset.univ.image P).card = N := by
    rw [Finset.card_image_of_injective _ hPinj, Finset.card_univ, Fintype.card_fin]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hterm (t : Fin d → ℝ) :
      |(((@Finset.filter (Fin d → ℝ) (· ∈ axisBox 0 t)
            (fun _ ↦ Classical.propDecidable _) (Finset.univ.image P)).card : ℝ) /
          ((Finset.univ.image P).card : ℝ) - volume.real (axisBox 0 t))| =
        |localDiscrepancy P (axisBox 0 t)| / (N : ℝ) := by
    have hfilt : (@Finset.filter (Fin d → ℝ) (· ∈ axisBox 0 t)
          (fun _ ↦ Classical.propDecidable _) (Finset.univ.image P)).card =
        pointCount P (axisBox 0 t) := by
      rw [card_filter_congr_decidable _ _ _ (fun _ ↦ Classical.propDecidable _),
        Finset.filter_image, Finset.card_image_of_injOn (fun _ _ _ _ h ↦ hPinj h),
        pointCount_eq_card_filter]
    rw [hfilt, hcard, localDiscrepancy_def,
      show (pointCount P (axisBox 0 t) : ℝ) / (N : ℝ) - volume.real (axisBox 0 t) =
        ((pointCount P (axisBox 0 t) : ℝ) - (N : ℝ) * volume.real (axisBox 0 t)) / (N : ℝ) by
        field_simp [hNpos.ne'], abs_div, abs_of_pos hNpos]
  rw [genStarDiscrepancy_unitCube himg_sub, linfStarDiscrepancy_def]
  simp_rw [hterm]
  exact sSup_image_div_eq (S := Set.Icc (0 : Fin d → ℝ) 1) ⟨0, le_rfl, zero_le_one⟩
    (bddAbove_abs_localDiscrepancy_star P) hNpos

/-- Affine box-scaling equivalence: for $0 \le a_i < b_i$ and an injective $M$-point
configuration $P$ in $[0, 1)^d$ ($M \ge 1$), the generalized star discrepancy of the rescaled
configuration in `closedBox a b` equals `linfStarDiscrepancy P / M`. -/
theorem genStarDiscrepancy_image_boxScale_eq {d M : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) (hM : 0 < M)
    {P : Fin M → Fin d → ℝ} (hPinj : Function.Injective P) (hPmem : ∀ k, P k ∈ unitCube d) :
    genStarDiscrepancy (Finset.univ.image fun k ↦ boxScale a b (P k)) (closedBox a b) =
      linfStarDiscrepancy P / (M : ℝ) := by
  classical
  let A : Finset (Fin d → ℝ) := Finset.univ.image fun k ↦ boxScale a b (P k)
  have hQinj : Function.Injective fun k ↦ boxScale a b (P k) :=
    (boxScale_injective hab).comp hPinj
  have hAcard : A.card = M := by
    rw [Finset.card_image_of_injective _ hQinj, Finset.card_univ, Fintype.card_fin]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hfilt_eq (c : Fin d → ℝ) :
      ((A.filter (· ∈ axisBox 0 c)).card : ℝ) =
        (pointCount P (axisBox 0 fun i ↦ min 1 (max 0 ((c i - a i) / (b i - a i)))) : ℝ) := by
    congr 1; rw [Finset.filter_image, Finset.card_image_of_injOn (fun _ _ _ _ h ↦ hQinj h),
      pointCount_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_congr fun k _ ↦
      boxScale_mem_axisBox_zero_iff ha hab (hPmem k))
  have hle1 : genStarDiscrepancy A (closedBox a b) ≤ linfStarDiscrepancy P / (M : ℝ) := by
    refine genStarDiscrepancy_le_of_forall fun c _ ↦ ?_
    let t : Fin d → ℝ := fun i ↦ min 1 (max 0 ((c i - a i) / (b i - a i)))
    have ht_mem : t ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
      ⟨fun i ↦ le_min zero_le_one (le_max_left _ _), fun i ↦ min_le_left _ _⟩
    have hcard_c : ((@Finset.filter (Fin d → ℝ) (· ∈ axisBox 0 c)
        (fun _ ↦ Classical.propDecidable _) A).card : ℝ) = (pointCount P (axisBox 0 t) : ℝ) := by
      rw [card_filter_congr_decidable _ _ _ (fun _ ↦ Classical.propDecidable _)]; exact hfilt_eq c
    rw [hcard_c, hAcard, volume_real_closedBox_inter_axisBox_zero_div ha hab,
      show (pointCount P (axisBox 0 t) : ℝ) / (M : ℝ) - volume.real (axisBox 0 t) =
        localDiscrepancy P (axisBox 0 t) / (M : ℝ) by
        rw [localDiscrepancy_def]; field_simp [hMpos.ne'], abs_div, abs_of_pos hMpos]
    exact div_le_div_of_nonneg_right
      (abs_localDiscrepancy_le_linfStarDiscrepancy P ht_mem) hMpos.le
  have hle2 : linfStarDiscrepancy P / (M : ℝ) ≤ genStarDiscrepancy A (closedBox a b) := by
    rw [linfStarDiscrepancy_def, div_le_iff₀ hMpos]
    refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩; refine (div_le_iff₀ hMpos).mp ?_
    let c : Fin d → ℝ := boxScale a b t
    have hc0 : ∀ i, 0 ≤ c i := fun i ↦
      add_nonneg (ha i) (mul_nonneg (sub_pos.mpr (hab i)).le (ht.1 i))
    have ht_eq : (fun i ↦ min 1 (max 0 ((c i - a i) / (b i - a i)))) = t := by
      ext i; have hne : b i - a i ≠ 0 := (sub_pos.mpr (hab i)).ne'
      have h0 : (0 : ℝ) ≤ t i := ht.1 i; have h1 : t i ≤ 1 := ht.2 i
      simp only [c, boxScale_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ hne,
        max_eq_right h0, min_eq_right h1]
    have hcard_c : (pointCount P (axisBox 0 t) : ℝ) = ((A.filter (· ∈ axisBox 0 c)).card : ℝ) := by
      simpa [ht_eq] using (hfilt_eq c).symm
    have hvol_c : volume.real (axisBox 0 t) =
        volume.real (closedBox a b ∩ axisBox 0 c) / volume.real (closedBox a b) := by
      simpa [ht_eq] using (volume_real_closedBox_inter_axisBox_zero_div ha hab (c := c)).symm
    rw [show |localDiscrepancy P (axisBox 0 t)| / (M : ℝ) =
        |((A.filter (· ∈ axisBox 0 c)).card : ℝ) / (A.card : ℝ) -
          volume.real (closedBox a b ∩ axisBox 0 c) / volume.real (closedBox a b)| by
        rw [localDiscrepancy_def, hcard_c, hvol_c, hAcard,
          show ((A.filter (· ∈ axisBox 0 c)).card : ℝ) -
            (M : ℝ) * (volume.real (closedBox a b ∩ axisBox 0 c) / volume.real (closedBox a b)) =
            (M : ℝ) * (((A.filter (· ∈ axisBox 0 c)).card : ℝ) / (M : ℝ) -
              volume.real (closedBox a b ∩ axisBox 0 c) / volume.real (closedBox a b)) by
            field_simp [hMpos.ne'], abs_mul, abs_of_pos hMpos, mul_div_cancel_left₀ _ hMpos.ne']]
    exact abs_div_card_sub_volume_le_genStarDiscrepancy A (closedBox a b) hc0
  exact le_antisymm hle1 hle2

private lemma card_filter_image_eq {α : Type*} [DecidableEq α] (A : Finset α) (f : α → α)
    (hf : Function.Injective f) (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ x ∈ A, q (f x) ↔ p x) :
    ((A.image f).filter q).card = (A.filter p).card := by
  rw [Finset.filter_image, Finset.card_image_of_injOn (fun _ _ _ _ h ↦ hf h)]
  exact congrArg Finset.card (Finset.filter_congr hpq)

/-- For $0 \le a_i < b_i$ and $A \subseteq \mathrm{closedBox}\,a\,b$, unscaling preserves
generalized star discrepancy:
$D^*(\mathrm{boxUnscale}\,a\,b(A), [0, 1]^d) = D^*(A, [a, b])$. -/
theorem genStarDiscrepancy_image_boxUnscale_eq {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) {A : Finset (Fin d → ℝ)}
    (hA : (A : Set (Fin d → ℝ)) ⊆ closedBox a b) :
    genStarDiscrepancy (A.image (boxUnscale a b)) (closedBox 0 1) =
      genStarDiscrepancy A (closedBox a b) := by
  classical
  have hinj := boxUnscale_injective hab
  have hcard : (A.image (boxUnscale a b)).card = A.card := Finset.card_image_of_injective A hinj
  have hmem (x : Fin d → ℝ) (hx : x ∈ A) (t : Fin d → ℝ) :
      boxUnscale a b x ∈ axisBox 0 t ↔ x ∈ axisBox 0 (boxScale a b t) := by
    have hcl := mem_closedBox.mp (hA hx)
    simp only [mem_axisBox, Set.mem_Ico, Pi.zero_apply, boxUnscale_apply, boxScale_apply]
    refine forall_congr' fun i ↦ ?_; have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
    simp only [(ha i).trans (hcl i).1, div_nonneg (sub_nonneg.mpr (hcl i).1) hpos.le, true_and]
    rw [div_lt_iff₀ hpos]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hvol (t : Fin d → ℝ) : volume.real (closedBox (0 : Fin d → ℝ) 1 ∩ axisBox 0 t) /
      volume.real (closedBox (0 : Fin d → ℝ) 1) =
      volume.real (closedBox a b ∩ axisBox 0 (boxScale a b t)) / volume.real (closedBox a b) := by
    rw [volume_real_closedBox_inter_axisBox_zero_div (a := (0 : Fin d → ℝ)) (b := 1)
      (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one),
      volume_real_closedBox_inter_axisBox_zero_div ha hab (c := boxScale a b t)]
    congr 2; ext i; simp [boxScale_apply, mul_div_cancel_left₀ _ (sub_pos.mpr (hab i)).ne']
  refine le_antisymm ?_ ?_
  · refine genStarDiscrepancy_le_of_forall fun t ht ↦ ?_
    let c := boxScale a b t
    rw [card_filter_congr_decidable _ _ _ (fun _ ↦ Classical.propDecidable _),
      card_filter_image_eq A (boxUnscale a b) hinj (· ∈ axisBox 0 c) (· ∈ axisBox 0 t)
        fun x hx ↦ hmem x hx t, hcard, hvol t]
    exact abs_div_card_sub_volume_le_genStarDiscrepancy A (closedBox a b) fun i ↦
      add_nonneg (ha i) (mul_nonneg (sub_pos.mpr (hab i)).le (ht i))
  · refine genStarDiscrepancy_le_of_forall fun c _ ↦ ?_
    by_cases hca : ∀ i, a i ≤ c i
    · let t := boxUnscale a b c
      have ht : ∀ i, 0 ≤ t i := fun i ↦ div_nonneg (sub_nonneg.mpr (hca i)) (sub_pos.mpr (hab i)).le
      have hc_eq : boxScale a b t = c := boxScale_boxUnscale hab c
      rw [card_filter_congr_decidable _ _ _ (fun _ ↦ Classical.propDecidable _),
        ← card_filter_image_eq A (boxUnscale a b) hinj (· ∈ axisBox 0 c) (· ∈ axisBox 0 t)
          fun x hx ↦ hc_eq ▸ hmem x hx t, ← hcard, ← hc_eq, ← hvol t]
      exact abs_div_card_sub_volume_le_genStarDiscrepancy (A.image (boxUnscale a b))
        (closedBox 0 1) ht
    · push Not at hca; obtain ⟨i₀, hi₀⟩ := hca
      have hfilt0 : (@Finset.filter (Fin d → ℝ) (· ∈ axisBox 0 c)
          (fun _ ↦ Classical.propDecidable _) A) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro x hx hbox
        linarith [(mem_closedBox.mp (hA hx) i₀).1, (mem_axisBox.mp hbox i₀).2]
      have hinter0 : closedBox a b ∩ axisBox 0 c = ∅ := by
        ext x; simp only [Set.mem_inter_iff, mem_closedBox, mem_axisBox, Set.mem_Icc, Set.mem_Ico,
          Pi.zero_apply, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩; linarith [(h1 i₀).1, (h2 i₀).2]
      rw [hfilt0, Finset.card_empty, Nat.cast_zero, zero_div, hinter0, measureReal_empty,
        zero_div, sub_self, abs_zero]
      exact genStarDiscrepancy_nonneg _ _

/-- For arbitrary $a_i < b_i$, shifted discrepancy on `closedBox 0 (b - a)` equals the unscaled
discrepancy on `closedBox 0 1`. -/
theorem genStarDiscrepancy_image_sub_eq_boxUnscale {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (A : Finset (Fin d → ℝ)) :
    genStarDiscrepancy (A.image fun x ↦ x - a) (closedBox 0 (b - a)) =
      genStarDiscrepancy (A.image (boxUnscale a b)) (closedBox 0 1) := by
  classical
  have hinj_sub : Function.Injective (fun x : Fin d → ℝ ↦ x - a) := sub_left_injective
  have hinj_un : Function.Injective (boxUnscale a b) := boxUnscale_injective hab
  have hcard1 : (A.image fun x ↦ x - a).card = A.card := Finset.card_image_of_injective A hinj_sub
  have hcard2 : (A.image (boxUnscale a b)).card = A.card := Finset.card_image_of_injective A hinj_un
  have hmem (x c : Fin d → ℝ) :
      x - a ∈ axisBox 0 c ↔ boxUnscale a b x ∈ axisBox 0 fun i ↦ c i / (b i - a i) := by
    simp only [mem_axisBox, Set.mem_Ico, Pi.zero_apply, Pi.sub_apply, boxUnscale_apply]
    refine forall_congr' fun i ↦ ?_; have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
    rw [le_div_iff₀ hpos, zero_mul, div_lt_div_iff_of_pos_right hpos]
  have hvol (c : Fin d → ℝ) :
      volume.real (closedBox (0 : Fin d → ℝ) (b - a) ∩ axisBox 0 c) /
          volume.real (closedBox (0 : Fin d → ℝ) (b - a)) =
        volume.real (closedBox (0 : Fin d → ℝ) 1 ∩ axisBox 0 fun i ↦ c i / (b i - a i)) /
          volume.real (closedBox (0 : Fin d → ℝ) 1) := by
    rw [volume_real_closedBox_inter_axisBox_zero_div (a := (0 : Fin d → ℝ)) (b := b - a)
      (fun _ ↦ le_rfl) (fun i ↦ sub_pos.mpr (hab i)),
      volume_real_closedBox_inter_axisBox_zero_div (a := (0 : Fin d → ℝ)) (b := 1)
      (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one)]
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.one_apply, sub_zero, div_one]
  refine le_antisymm ?_ ?_
  · refine genStarDiscrepancy_le_of_forall fun c hc ↦ ?_
    let t : Fin d → ℝ := fun i ↦ c i / (b i - a i)
    have ht : ∀ i, 0 ≤ t i := fun i ↦ div_nonneg (hc i) (sub_pos.mpr (hab i)).le
    rw [card_filter_congr_decidable _ _ _ (fun _ ↦ Classical.propDecidable _),
      card_filter_image_eq A (fun x ↦ x - a) hinj_sub (fun x ↦ boxUnscale a b x ∈ axisBox 0 t)
        (· ∈ axisBox 0 c) (fun x _ ↦ hmem x c),
      ← card_filter_image_eq A (boxUnscale a b) hinj_un (fun x ↦ boxUnscale a b x ∈ axisBox 0 t)
        (· ∈ axisBox 0 t) (fun _ _ ↦ Iff.rfl), hcard1, ← hcard2, hvol c]
    exact abs_div_card_sub_volume_le_genStarDiscrepancy (A.image (boxUnscale a b))
      (closedBox 0 1) ht
  · refine genStarDiscrepancy_le_of_forall fun t ht ↦ ?_
    let c : Fin d → ℝ := fun i ↦ (b i - a i) * t i
    have hc : ∀ i, 0 ≤ c i := fun i ↦ mul_nonneg (sub_pos.mpr (hab i)).le (ht i)
    have ht_eq : (fun i ↦ c i / (b i - a i)) = t := by
      ext i; exact mul_div_cancel_left₀ _ (sub_pos.mpr (hab i)).ne'
    rw [card_filter_congr_decidable _ _ _ (fun _ ↦ Classical.propDecidable _),
      card_filter_image_eq A (boxUnscale a b) hinj_un (fun x ↦ x - a ∈ axisBox 0 c)
        (· ∈ axisBox 0 t) (fun x _ ↦ (ht_eq ▸ (hmem x c)).symm),
      ← card_filter_image_eq A (fun x ↦ x - a) hinj_sub (fun x ↦ x - a ∈ axisBox 0 c)
        (· ∈ axisBox 0 c) (fun _ _ ↦ Iff.rfl), hcard2, ← hcard1, ← ht_eq, ← hvol c]
    exact abs_div_card_sub_volume_le_genStarDiscrepancy (A.image fun x ↦ x - a)
      (closedBox 0 (b - a)) hc

/-! ### 4. Halton Boxes and Logarithmic Discrepancy Bounds -/

private lemma radicalInverse_eq_zero_iff {b : ℕ} (hb : 1 < b) (n : ℕ) :
    radicalInverse b n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ radicalInverse_zero b⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    · have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      rw [radicalInverse_rec hb n, div_eq_zero_iff] at h
      rcases h with hsum | hb0
      · rcases (add_eq_zero_iff_of_nonneg (Nat.cast_nonneg _)
            (radicalInverse_nonneg b (n / b))).mp hsum with ⟨h1, h2⟩
        have hmod : n % b = 0 := by exact_mod_cast h1
        have hdiv : n / b = 0 := ih (n / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hb) h2
        have hnat := Nat.div_add_mod n b; rw [hdiv, hmod, mul_zero, zero_add] at hnat
        exact hnat.symm
      · exact absurd hb0 hbpos.ne'

/-- The base-$b$ radical-inverse map `radicalInverse b` is injective whenever $b > 1$. -/
theorem radicalInverse_injective {b : ℕ} (hb : 1 < b) :
    Function.Injective (radicalInverse b) := by
  intro m n h
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · rw [radicalInverse_zero] at h
      exact ((radicalInverse_eq_zero_iff hb n).mp h.symm).symm
    · have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      rw [radicalInverse_rec hb m, radicalInverse_rec hb n] at h
      have hmul : ((m % b : ℕ) : ℝ) + radicalInverse b (m / b) =
          ((n % b : ℕ) : ℝ) + radicalInverse b (n / b) := by
        simpa [div_mul_cancel₀ _ hbpos.ne'] using congrArg (· * (b : ℝ)) h
      have hm_mem := radicalInverse_mem_Ico b (m / b)
      have hn_mem := radicalInverse_mem_Ico b (n / b)
      have hlt1 : m % b < n % b + 1 := by
        exact_mod_cast (show ((m % b : ℕ) : ℝ) < ((n % b + 1 : ℕ) : ℝ) by
          push_cast; exact ((le_add_of_nonneg_right hm_mem.1).trans_eq hmul).trans_lt
            (add_lt_add_right hn_mem.2 _))
      have hlt2 : n % b < m % b + 1 := by
        exact_mod_cast (show ((n % b : ℕ) : ℝ) < ((m % b + 1 : ℕ) : ℝ) by
          push_cast; exact ((le_add_of_nonneg_right hn_mem.1).trans_eq hmul.symm).trans_lt
            (add_lt_add_right hm_mem.2 _))
      have hmod : m % b = n % b := by omega
      have hcast : ((m % b : ℕ) : ℝ) = ((n % b : ℕ) : ℝ) := by exact_mod_cast hmod
      have hdiv := ih (m / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) hb)
        (add_left_cancel (hcast ▸ hmul))
      have h1 := Nat.div_add_mod m b; have h2 := Nat.div_add_mod n b
      rw [hdiv, hmod] at h1; exact h1.symm.trans h2

/-- The $d$-dimensional Halton sequence `haltonSeq d` is injective for every $d \ge 1$. -/
theorem haltonSeq_injective {d : ℕ} (hd : 1 ≤ d) : Function.Injective (haltonSeq d) := fun m n h ↦
  radicalInverse_injective (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).one_lt
    (by simpa [haltonSeq_apply] using congrFun h ⟨0, hd⟩)

/-- The $M$-point Halton box `haltonBox a b M` obtained by affinely scaling the first $M$
points of `haltonSeq d` into $[a, b]$. -/
noncomputable def haltonBox {d : ℕ} (a b : Fin d → ℝ) (M : ℕ) : Finset (Fin d → ℝ) :=
  Finset.univ.image fun k : Fin M ↦ boxScale a b (seqPrefix (haltonSeq d) M k)

/-- Definitional expansion of `haltonBox`. -/
theorem haltonBox_def {d : ℕ} (a b : Fin d → ℝ) (M : ℕ) :
    haltonBox a b M =
      Finset.univ.image (fun k : Fin M ↦ boxScale a b (seqPrefix (haltonSeq d) M k)) := by rfl

/-- In dimension $d \ge 1$ on any nondegenerate box ($a_i < b_i$), `haltonBox a b M` has exact
cardinality $M$. -/
theorem haltonBox_card {d : ℕ} (hd : 1 ≤ d) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (M : ℕ) :
    (haltonBox a b M).card = M := by
  have hinj : Function.Injective fun k : Fin M ↦ boxScale a b (seqPrefix (haltonSeq d) M k) := by
    intro k₁ k₂ h
    have h2 : haltonSeq d (k₁.val + 1) = haltonSeq d (k₂.val + 1) := by
      simpa [seqPrefix_apply] using boxScale_injective hab h
    exact Fin.ext (by have := haltonSeq_injective hd h2; omega)
  rw [haltonBox_def, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Every point of `haltonBox a b M` lies in `axisBox a b` whenever $a_i < b_i$ for all $i$. -/
theorem haltonBox_subset_axisBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (M : ℕ) :
    (haltonBox a b M : Set (Fin d → ℝ)) ⊆ axisBox a b := by
  intro x hx; rw [haltonBox_def, Finset.mem_coe, Finset.mem_image] at hx
  obtain ⟨k, _, rfl⟩ := hx
  exact (boxScale_mem_axisBox_iff hab).mpr (haltonSeq_mem_unitCube d _)

/-- Every point of `haltonBox a b M` lies in `closedBox a b` whenever $a_i < b_i$ for all $i$. -/
theorem haltonBox_subset_closedBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (M : ℕ) :
    (haltonBox a b M : Set (Fin d → ℝ)) ⊆ closedBox a b :=
  (haltonBox_subset_axisBox hab M).trans (axisBox_subset_closedBox a b)

/-- Halton-box upper bound: for $d \ge 1$ and $0 \le a_i < b_i$, there exists $C > 0$ such that
$D^*(\mathrm{haltonBox}\,a\,b\,M, [a, b]) \le C (\log M)^d / M$ for all $M \ge 2$. -/
theorem exists_genStarDiscrepancy_haltonBox_le {d : ℕ} (hd : 1 ≤ d) {a b : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      genStarDiscrepancy (haltonBox a b M) (closedBox a b) ≤
        C * (Real.log (M : ℝ)) ^ d / (M : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_seqStarDiscrepancy_haltonSeq_le d
  refine ⟨C, hC, fun M hM ↦ ?_⟩
  have hPinj : Function.Injective (seqPrefix (haltonSeq d) M) := fun k₁ k₂ h ↦
    Fin.ext (by have := haltonSeq_injective hd (by simpa [seqPrefix_apply] using h); omega)
  rw [haltonBox_def, genStarDiscrepancy_image_boxScale_eq ha hab (by omega) hPinj
    (fun k ↦ haltonSeq_mem_unitCube d _), ← seqStarDiscrepancy_def]
  exact hbound M hM

/-- Vanishing generalized star discrepancy for `haltonBox a b M` as $M \to \infty$. -/
theorem tendsto_genStarDiscrepancy_haltonBox_zero {d : ℕ} (hd : 1 ≤ d) {a b : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) :
    Filter.Tendsto (fun M ↦ genStarDiscrepancy (haltonBox a b M) (closedBox a b))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hbound⟩ := exists_genStarDiscrepancy_haltonBox_le hd ha hab
  have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 d one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Filter.Eventually.of_forall fun M ↦ genStarDiscrepancy_nonneg _ _)
    ((Filter.eventually_ge_atTop 2).mono hbound)
    (by simpa [one_mul, add_zero, mul_div_assoc] using h0.const_mul C)

/-! ### 5. Region-Union Discrepancy Inequalities -/

private lemma volume_biUnion_eq_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {Ω : ι → Set (Fin d → ℝ)} (hΩmeas : ∀ i ∈ s, MeasurableSet (Ω i))
    (hΩnull : (s : Set ι).Pairwise fun i j ↦ volume (Ω i ∩ Ω j) = 0) :
    volume (⋃ i ∈ s, Ω i) = ∑ i ∈ s, volume (Ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hm_s : ∀ i ∈ s, MeasurableSet (Ω i) := fun i hi ↦ hΩmeas i (Finset.mem_insert_of_mem hi)
    have hn_s : (s : Set ι).Pairwise fun i j ↦ volume (Ω i ∩ Ω j) = 0 :=
      hΩnull.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hinter : volume (Ω a ∩ ⋃ i ∈ s, Ω i) = 0 := by
      rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff s.countable_toSet).mpr fun i hi ↦
        hΩnull (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    have hadd := measure_union_add_inter (μ := volume) (Ω a)
      (Finset.measurableSet_biUnion s fun i hi ↦ hm_s i hi)
    rw [hinter, add_zero] at hadd
    rw [show (⋃ i ∈ insert a s, Ω i) = Ω a ∪ ⋃ i ∈ s, Ω i by ext; simp [Finset.mem_insert],
      Finset.sum_insert ha, hadd, ih hm_s hn_s]

/-- Region-union discrepancy inequality for two measurable bounded regions with null
intersection. -/
theorem genStarDiscrepancy_union_le {d : ℕ} {Ω₁ Ω₂ : Set (Fin d → ℝ)}
    (hΩ₁_meas : MeasurableSet Ω₁) (hΩ₂_meas : MeasurableSet Ω₂)
    (hΩ₁_bdd : Bornology.IsBounded Ω₁) (hΩ₂_bdd : Bornology.IsBounded Ω₂)
    (hΩ₁_pos : 0 < volume Ω₁) (hΩ₂_pos : 0 < volume Ω₂) (hΩ_inter : volume (Ω₁ ∩ Ω₂) = 0)
    {S₁ S₂ : Finset (Fin d → ℝ)} (hS₁_ne : S₁.Nonempty) (hS₂_ne : S₂.Nonempty)
    (hS_disj : Disjoint S₁ S₂) :
    genStarDiscrepancy (S₁ ∪ S₂) (Ω₁ ∪ Ω₂) ≤
      |(S₁.card : ℝ) / ((S₁ ∪ S₂).card : ℝ) -
          volume.real Ω₁ / (volume.real Ω₁ + volume.real Ω₂)| +
        (volume.real Ω₁ / (volume.real Ω₁ + volume.real Ω₂)) * genStarDiscrepancy S₁ Ω₁ +
        (volume.real Ω₂ / (volume.real Ω₁ + volume.real Ω₂)) * genStarDiscrepancy S₂ Ω₂ := by
  classical
  have hΩ₁_ne : volume Ω₁ ≠ ⊤ := hΩ₁_bdd.measure_lt_top.ne
  have hΩ₂_ne : volume Ω₂ ≠ ⊤ := hΩ₂_bdd.measure_lt_top.ne
  have hV₁ : 0 < volume.real Ω₁ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hΩ₁_pos.ne' hΩ₁_ne
  have hV₂ : 0 < volume.real Ω₂ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hΩ₂_pos.ne' hΩ₂_ne
  have hV : 0 < volume.real Ω₁ + volume.real Ω₂ := add_pos hV₁ hV₂
  have hS₁_pos : (0 : ℝ) < (S₁.card : ℝ) := by exact_mod_cast hS₁_ne.card_pos
  have hS₂_pos : (0 : ℝ) < (S₂.card : ℝ) := by exact_mod_cast hS₂_ne.card_pos
  have hcard_union : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hS_disj
  have hS_pos : (0 : ℝ) < ((S₁ ∪ S₂).card : ℝ) := by
    exact_mod_cast (hcard_union ▸ Nat.add_pos_left hS₁_ne.card_pos _)
  have hvol_union : volume.real (Ω₁ ∪ Ω₂) = volume.real Ω₁ + volume.real Ω₂ := by
    have hadd := measure_union_add_inter (μ := volume) Ω₁ hΩ₂_meas
    rw [hΩ_inter, add_zero] at hadd
    simp only [measureReal_def, hadd, ENNReal.toReal_add hΩ₁_ne hΩ₂_ne]
  refine genStarDiscrepancy_le_of_forall fun a ha ↦ ?_
  let B := axisBox (0 : Fin d → ℝ) a
  have hcnt_union : ((@Finset.filter (Fin d → ℝ) (· ∈ B)
        (fun _ ↦ Classical.propDecidable _) (S₁ ∪ S₂)).card : ℝ) =
      ((S₁.filter (· ∈ B)).card : ℝ) + ((S₂.filter (· ∈ B)).card : ℝ) := by
    have hdisj_f := Disjoint.mono (Finset.filter_subset (· ∈ B) S₁)
      (Finset.filter_subset (· ∈ B) S₂) hS_disj
    rw [card_filter_congr_decidable _ _ _ (fun _ ↦ Classical.propDecidable _),
      Finset.filter_union, Finset.card_union_of_disjoint hdisj_f, Nat.cast_add]
  have hvol_inter : volume.real ((Ω₁ ∪ Ω₂) ∩ B) = volume.real (Ω₁ ∩ B) + volume.real (Ω₂ ∩ B) := by
    have hinter_null : volume ((Ω₂ ∩ B) ∩ (Ω₁ ∩ B)) = 0 :=
      measure_mono_null (by rintro _ ⟨h2, h1⟩; exact ⟨h1.1, h2.1⟩) hΩ_inter
    have hadd := measure_union_add_inter (μ := volume) (Ω₂ ∩ B)
      (hΩ₁_meas.inter (measurableSet_axisBox 0 a))
    rw [hinter_null, add_zero, ← Set.union_inter_distrib_right, Set.union_comm Ω₂ Ω₁] at hadd
    rw [measureReal_def, measureReal_def, measureReal_def, hadd, ENNReal.toReal_add
      ((measure_mono Set.inter_subset_left).trans_lt hΩ₂_ne.lt_top).ne
      ((measure_mono Set.inter_subset_left).trans_lt hΩ₁_ne.lt_top).ne, add_comm]
  let p₁ : ℝ := (S₁.card : ℝ) / ((S₁ ∪ S₂).card : ℝ)
  let p₂ : ℝ := (S₂.card : ℝ) / ((S₁ ∪ S₂).card : ℝ)
  let w₁ : ℝ := volume.real Ω₁ / (volume.real Ω₁ + volume.real Ω₂)
  let w₂ : ℝ := volume.real Ω₂ / (volume.real Ω₁ + volume.real Ω₂)
  let f₁ : ℝ := ((S₁.filter (· ∈ B)).card : ℝ) / (S₁.card : ℝ)
  let f₂ : ℝ := ((S₂.filter (· ∈ B)).card : ℝ) / (S₂.card : ℝ)
  let g₁ : ℝ := volume.real (Ω₁ ∩ B) / volume.real Ω₁
  let g₂ : ℝ := volume.real (Ω₂ ∩ B) / volume.real Ω₂
  have hp_sum : p₁ + p₂ = 1 := by
    dsimp only [p₁, p₂]; rw [← add_div, ← Nat.cast_add, ← hcard_union, div_self hS_pos.ne']
  have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; rw [← add_div, div_self hV.ne']
  have hf_diff : |f₁ - f₂| ≤ 1 := abs_le.mpr ⟨
    by linarith [div_nonneg (Nat.cast_nonneg (S₁.filter (· ∈ B)).card) hS₁_pos.le,
      (div_le_one hS₂_pos).mpr (Nat.cast_le.mpr (Finset.card_filter_le S₂ (· ∈ B)))],
    by linarith [div_nonneg (Nat.cast_nonneg (S₂.filter (· ∈ B)).card) hS₂_pos.le,
      (div_le_one hS₁_pos).mpr (Nat.cast_le.mpr (Finset.card_filter_le S₁ (· ∈ B)))]⟩
  have hid :
      (((@Finset.filter (Fin d → ℝ) (· ∈ B)
            (fun _ ↦ Classical.propDecidable _) (S₁ ∪ S₂)).card : ℝ) / ((S₁ ∪ S₂).card : ℝ) -
          volume.real ((Ω₁ ∪ Ω₂) ∩ B) / volume.real (Ω₁ ∪ Ω₂)) =
        (p₁ - w₁) * (f₁ - f₂) + w₁ * (f₁ - g₁) + w₂ * (f₂ - g₂) := by
    rw [hcnt_union, hvol_inter, hvol_union, show (p₁ - w₁) * (f₁ - f₂) + w₁ * (f₁ - g₁) +
        w₂ * (f₂ - g₂) = (p₁ * f₁ + p₂ * f₂) - (w₁ * g₁ + w₂ * g₂) by
      rw [show p₂ = 1 - p₁ by linarith, show w₂ = 1 - w₁ by linarith]; ring]
    dsimp only [p₁, p₂, w₁, w₂, f₁, f₂, g₁, g₂]
    field_simp [hS₁_pos.ne', hS₂_pos.ne', hS_pos.ne', hV₁.ne', hV₂.ne', hV.ne']
  rw [hid]
  calc |(p₁ - w₁) * (f₁ - f₂) + w₁ * (f₁ - g₁) + w₂ * (f₂ - g₂)|
      ≤ |(p₁ - w₁) * (f₁ - f₂)| + |w₁ * (f₁ - g₁)| + |w₂ * (f₂ - g₂)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |p₁ - w₁| * |f₁ - f₂| + w₁ * |f₁ - g₁| + w₂ * |f₂ - g₂| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hV₁.le hV.le),
          abs_of_nonneg (div_nonneg hV₂.le hV.le)]
    _ ≤ |p₁ - w₁| * 1 + w₁ * genStarDiscrepancy S₁ Ω₁ + w₂ * genStarDiscrepancy S₂ Ω₂ :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hf_diff (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (abs_div_card_sub_volume_le_genStarDiscrepancy S₁ Ω₁ ha)
            (div_nonneg hV₁.le hV.le)))
          (mul_le_mul_of_nonneg_left (abs_div_card_sub_volume_le_genStarDiscrepancy S₂ Ω₂ ha)
            (div_nonneg hV₂.le hV.le))
    _ = _ := by rw [mul_one]

/-- Strict $\varepsilon$-form of the region-union discrepancy inequality for two null-intersecting
measurable bounded regions. -/
theorem genStarDiscrepancy_union_lt {d : ℕ} {Ω₁ Ω₂ : Set (Fin d → ℝ)}
    (hΩ₁_meas : MeasurableSet Ω₁) (hΩ₂_meas : MeasurableSet Ω₂)
    (hΩ₁_bdd : Bornology.IsBounded Ω₁) (hΩ₂_bdd : Bornology.IsBounded Ω₂)
    (hΩ₁_pos : 0 < volume Ω₁) (hΩ₂_pos : 0 < volume Ω₂) (hΩ_inter : volume (Ω₁ ∩ Ω₂) = 0)
    {S₁ S₂ : Finset (Fin d → ℝ)} (hS₁_ne : S₁.Nonempty) (hS₂_ne : S₂.Nonempty)
    (hS_disj : Disjoint S₁ S₂) {ε : ℝ}
    (hD₁ : genStarDiscrepancy S₁ Ω₁ < ε / 2) (hD₂ : genStarDiscrepancy S₂ Ω₂ < ε / 2)
    (hbal : |(S₁.card : ℝ) / ((S₁ ∪ S₂).card : ℝ) -
        volume.real Ω₁ / (volume.real Ω₁ + volume.real Ω₂)| < ε / 2) :
    genStarDiscrepancy (S₁ ∪ S₂) (Ω₁ ∪ Ω₂) < ε := by
  have hle := genStarDiscrepancy_union_le hΩ₁_meas hΩ₂_meas hΩ₁_bdd hΩ₂_bdd hΩ₁_pos hΩ₂_pos
    hΩ_inter hS₁_ne hS₂_ne hS_disj
  have hV₁ : 0 < volume.real Ω₁ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hΩ₁_pos.ne' hΩ₁_bdd.measure_lt_top.ne
  have hV₂ : 0 < volume.real Ω₂ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hΩ₂_pos.ne' hΩ₂_bdd.measure_lt_top.ne
  have hV : 0 < volume.real Ω₁ + volume.real Ω₂ := add_pos hV₁ hV₂
  have hsum_rhs : (volume.real Ω₁ / (volume.real Ω₁ + volume.real Ω₂)) * (ε / 2) +
      (volume.real Ω₂ / (volume.real Ω₁ + volume.real Ω₂)) * (ε / 2) = ε / 2 := by
    rw [← add_mul, ← add_div, div_self hV.ne', one_mul]
  linarith [add_lt_add (mul_lt_mul_of_pos_left hD₁ (div_pos hV₁ hV))
    (mul_lt_mul_of_pos_left hD₂ (div_pos hV₂ hV))]

/-- General finite-union discrepancy inequality over any nonempty `s : Finset ι` of
pairwise null-intersecting measurable finite-measure regions. -/
theorem genStarDiscrepancy_biUnion_le {d : ℕ} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {S : ι → Finset (Fin d → ℝ)} (hSne : ∀ i ∈ s, (S i).Nonempty)
    (hSdisj : (s : Set ι).PairwiseDisjoint S)
    {Ω : ι → Set (Fin d → ℝ)} (hΩmeas : ∀ i ∈ s, MeasurableSet (Ω i))
    (hΩpos : ∀ i ∈ s, 0 < volume (Ω i)) (hΩne : ∀ i ∈ s, volume (Ω i) ≠ ⊤)
    (hΩnull : (s : Set ι).Pairwise fun i j ↦ volume (Ω i ∩ Ω j) = 0) :
    genStarDiscrepancy (s.biUnion S) (⋃ i ∈ s, Ω i) ≤
      (∑ i ∈ s, |((S i).card : ℝ) / ((s.biUnion S).card : ℝ) -
          volume.real (Ω i) / (∑ j ∈ s, volume.real (Ω j))|) +
        (∑ i ∈ s, (volume.real (Ω i) / (∑ j ∈ s, volume.real (Ω j))) *
          genStarDiscrepancy (S i) (Ω i)) := by
  classical
  have hVi_pos (i : ι) (hi : i ∈ s) : 0 < volume.real (Ω i) := by
    rw [measureReal_def]; exact ENNReal.toReal_pos (hΩpos i hi).ne' (hΩne i hi)
  have hV_pos : 0 < ∑ j ∈ s, volume.real (Ω j) := Finset.sum_pos hVi_pos hs
  have hSi_pos (i : ι) (hi : i ∈ s) : (0 : ℝ) < ((S i).card : ℝ) := by
    exact_mod_cast (hSne i hi).card_pos
  have hS_pos : (0 : ℝ) < ((s.biUnion S).card : ℝ) := by
    rw [Finset.card_biUnion hSdisj, Nat.cast_sum]; exact Finset.sum_pos hSi_pos hs
  have hvol_tot : volume.real (⋃ i ∈ s, Ω i) = ∑ j ∈ s, volume.real (Ω j) := by
    rw [measureReal_def, volume_biUnion_eq_sum s hΩmeas hΩnull, ENNReal.toReal_sum hΩne]; rfl
  refine genStarDiscrepancy_le_of_forall fun a ha ↦ ?_
  let B := axisBox (0 : Fin d → ℝ) a
  have hcnt_tot : ((@Finset.filter (Fin d → ℝ) (· ∈ B)
        (fun _ ↦ Classical.propDecidable _) (s.biUnion S)).card : ℝ) =
      ∑ i ∈ s, ((S i |>.filter (· ∈ B)).card : ℝ) := by
    rw [show (@Finset.filter (Fin d → ℝ) (· ∈ B) (fun _ ↦ Classical.propDecidable _) (s.biUnion S))
        = s.biUnion fun i ↦ (S i).filter (· ∈ B) by
      ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]; tauto,
      Finset.card_biUnion (fun i hi j hj hij ↦ Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) (hSdisj hi hj hij)), Nat.cast_sum]
  have hvol_inter : volume.real ((⋃ i ∈ s, Ω i) ∩ B) = ∑ i ∈ s, volume.real (Ω i ∩ B) := by
    have hrew : (⋃ i ∈ s, Ω i) ∩ B = ⋃ i ∈ s, (Ω i ∩ B) := by
      ext; simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨⟨i, hi, hx⟩, hB⟩ ↦ ⟨i, hi, hx, hB⟩, fun ⟨i, hi, hx, hB⟩ ↦ ⟨⟨i, hi, hx⟩, hB⟩⟩
    rw [hrew, measureReal_def, volume_biUnion_eq_sum s
      (fun i hi ↦ (hΩmeas i hi).inter (measurableSet_axisBox 0 a))
      (fun i hi j hj hij ↦
        measure_mono_null (by rintro _ ⟨h1, h2⟩; exact ⟨h1.1, h2.1⟩) (hΩnull hi hj hij)),
      ENNReal.toReal_sum fun i hi ↦
        ((measure_mono Set.inter_subset_left).trans_lt (hΩne i hi).lt_top).ne]; rfl
  let p (i : ι) : ℝ := ((S i).card : ℝ) / ((s.biUnion S).card : ℝ)
  let w (i : ι) : ℝ := volume.real (Ω i) / ∑ j ∈ s, volume.real (Ω j)
  let f (i : ι) : ℝ := (((S i).filter (· ∈ B)).card : ℝ) / ((S i).card : ℝ)
  let g (i : ι) : ℝ := volume.real (Ω i ∩ B) / volume.real (Ω i)
  have hid :
      (((@Finset.filter (Fin d → ℝ) (· ∈ B)
            (fun _ ↦ Classical.propDecidable _) (s.biUnion S)).card : ℝ) /
          ((s.biUnion S).card : ℝ) -
        volume.real ((⋃ i ∈ s, Ω i) ∩ B) / volume.real (⋃ i ∈ s, Ω i)) =
        ∑ i ∈ s, ((p i - w i) * f i + w i * (f i - g i)) := by
    rw [hcnt_tot, hvol_inter, hvol_tot, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; dsimp only [p, w, f, g]
    field_simp [(hSi_pos i hi).ne', (hVi_pos i hi).ne', hS_pos.ne', hV_pos.ne']; ring
  rw [hid]
  calc |∑ i ∈ s, ((p i - w i) * f i + w i * (f i - g i))|
      ≤ ∑ i ∈ s, |(p i - w i) * f i + w i * (f i - g i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (|p i - w i| * |f i| + |w i| * |f i - g i|) :=
        Finset.sum_le_sum fun i _ ↦ (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ ∑ i ∈ s, (|p i - w i| + w i * genStarDiscrepancy (S i) (Ω i)) :=
        Finset.sum_le_sum fun i hi ↦ add_le_add
          ((mul_le_mul_of_nonneg_left (by
            rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (hSi_pos i hi).le)]
            exact (div_le_one (hSi_pos i hi)).mpr (Nat.cast_le.mpr (Finset.card_filter_le _ _)))
            (abs_nonneg _)).trans_eq (mul_one _))
          (by have hw_nn : 0 ≤ w i := div_nonneg (hVi_pos i hi).le hV_pos.le
              rw [abs_of_nonneg hw_nn]; exact mul_le_mul_of_nonneg_left
                (abs_div_card_sub_volume_le_genStarDiscrepancy (S i) (Ω i) ha) hw_nn)
    _ = _ := Finset.sum_add_distrib
end NumberTheory.Discrepancy

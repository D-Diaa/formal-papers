module

public import PaperLib.Analysis.Approximation.ReluNetwork.Basic
public import PaperLib.Analysis.Approximation.SoftplusNetwork.Covering
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.UniformConvergence

import Mathlib.Data.Nat.Choose.Bounds

/-!
# Covering Numbers and Metric Entropy for Deep ReLU Neural Networks

Develops uniform $L^\infty$ covering-number and logarithmic metric-entropy bounds on hypercubes
$[-R, R]^{p_0}$ and $[0, 1]^{p_0}$ for the deep feedforward ReLU network classes
`ReluNetwork.totalNetworkClass` and `ReluNetwork.networkClass` from
`PaperLib.Analysis.Approximation.ReluNetwork.Basic`:

1. **Box and unit-cube uniform restriction (`boxSet`, `unitCubeSet`, `restrictBox`,
   `restrictUnitCube`)**:
   compact hypercube domains $[-R, R]^d$ and $[0, 1]^d$, uniform-convergence restriction maps into
   `boxSet d R →ᵤ (Fin m → ℝ)` and `unitCubeSet d →ᵤ (Fin m → ℝ)`, exact `edist`
   characterizations, and the `1`-Lipschitz restriction map `unitCubeRestrictOfBox`.
2. **Layerwise parameter sensitivity (Schmidt-Hieber Lemma 5)**:
   explicit inductive perturbation bound `layerSens` and final sensitivity constant
   `paramSensConst L p R = (L + 1) * (R + L + 1) * ∏ j, (p j + 1)` bounding
   `‖eval θ z - eval θ' z‖_∞` in terms of entrywise parameter distance on `boxSet (p 0) R` for
   all `1`-weight-bounded parameters, without extra positivity assumptions on widths or `R`.
3. **Combinatorial covering numbers and logarithmic metric entropy**:
   total parameter count `totalParamCount L p`, finite external `(ε / 2)`-nets over active support
   subsets of cardinality `min s (totalParamCount L p)` via `SoftplusNetwork` 1D and product
   covering tools, internal covering bounds for `totalNetworkClass` and (for `1 ≤ L`)
   `networkClass` on both `boxSet (p 0) R` and `unitCubeSet (p 0)`, and logarithmic metric-entropy
   bounds for `0 < ε ≤ 1`.
4. **Concrete non-vacuity witnesses**:
   explicit depth-`1` bounded ReLU clip network on width profile `(1, 2, 1)` establishing
   `1 < Metric.coveringNumber (1 / 4) (...) < ⊤` on both `[-1, 1]` and `[0, 1]`.

## Main declarations

* `ReluNetwork.boxSet`, `ReluNetwork.unitCubeSet`, `ReluNetwork.restrictBox`,
  `ReluNetwork.restrictUnitCube`, `ReluNetwork.unitCubeRestrictOfBox`,
  `ReluNetwork.edist_restrictBox_le_iff`, `ReluNetwork.edist_restrictUnitCube_le_iff`.
* `ReluNetwork.layerSens`, `ReluNetwork.paramSensConst`, `ReluNetwork.abs_layerEval_sub_le`,
  `ReluNetwork.abs_eval_sub_le_of_param_dist`, `ReluNetwork.edist_restrictBox_eval_le`.
* `ReluNetwork.totalParamCount`, `ReluNetwork.totalParamCount_le`,
  `ReluNetwork.exists_finset_half_cover_restrictBox_totalNetworkClass`,
  `ReluNetwork.coveringNumber_restrictBox_totalNetworkClass_le`,
  `ReluNetwork.coveringNumber_restrictBox_networkClass_le`,
  `ReluNetwork.coveringNumber_restrictUnitCube_totalNetworkClass_le`,
  `ReluNetwork.coveringNumber_restrictUnitCube_networkClass_le`,
  `ReluNetwork.log_coveringNumber_restrictBox_totalNetworkClass_le`,
  `ReluNetwork.log_coveringNumber_restrictBox_totalNetworkClass_unit_le`,
  `ReluNetwork.log_coveringNumber_restrictUnitCube_totalNetworkClass_le`,
  `ReluNetwork.log_coveringNumber_restrictBox_networkClass_le`,
  `ReluNetwork.log_coveringNumber_restrictBox_networkClass_unit_le`,
  `ReluNetwork.log_coveringNumber_restrictUnitCube_networkClass_le`.
* `ReluNetwork.one_lt_coveringNumber_restrictBox_totalNetworkClass_witness`,
  `ReluNetwork.one_lt_coveringNumber_restrictUnitCube_networkClass_witness`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ENNReal NNReal UniformConvergence

namespace ReluNetwork

/-! ### 1. Domain Boxes and Uniform Restriction Maps -/

section DomainBoxes

/-- Symmetric hypercube `[-R, R]^d` in `Fin d → ℝ`. -/
def boxSet (d : ℕ) (R : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-R) R

/-- Definitional expansion of `ReluNetwork.boxSet`. -/
theorem boxSet_def (d : ℕ) (R : ℝ) :
    boxSet d R = Set.pi Set.univ fun _ ↦ Set.Icc (-R) R := by rfl

@[simp, grind =] theorem mem_boxSet {d : ℕ} {R : ℝ} {z : Fin d → ℝ} :
    z ∈ boxSet d R ↔ ∀ i, z i ∈ Set.Icc (-R) R := by
  rw [boxSet_def, Set.mem_pi]
  simp only [Set.mem_univ, forall_true_left]

/-- Membership in `boxSet d R` characterized by coordinatewise absolute-value bounds `|z i| ≤ R`. -/
theorem mem_boxSet_iff_abs {d : ℕ} {R : ℝ} {z : Fin d → ℝ} :
    z ∈ boxSet d R ↔ ∀ i, |z i| ≤ R := by
  simp [mem_boxSet, abs_le]

/-- Zero lies in `boxSet d R` whenever `0 ≤ R`. -/
theorem zero_mem_boxSet {d : ℕ} {R : ℝ} (hR : 0 ≤ R) : (0 : Fin d → ℝ) ∈ boxSet d R :=
  mem_boxSet_iff_abs.mpr fun _ ↦ by simpa using hR

/-- Monotonicity of `boxSet d R` in the radius `R`. -/
theorem boxSet_mono {d : ℕ} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) : boxSet d R₁ ⊆ boxSet d R₂ := by
  intro z hz
  exact mem_boxSet_iff_abs.mpr fun i ↦ (mem_boxSet_iff_abs.mp hz i).trans hR

/-- `boxSet d R` is compact for every dimension `d` and radius `R`. -/
theorem isCompact_boxSet (d : ℕ) (R : ℝ) : IsCompact (boxSet d R) := by
  rw [boxSet_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Closed unit cube `[0, 1]^d` in `Fin d → ℝ`. -/
def unitCubeSet (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional expansion of `ReluNetwork.unitCubeSet`. -/
theorem unitCubeSet_def (d : ℕ) :
    unitCubeSet d = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by rfl

@[simp, grind =] theorem mem_unitCubeSet {d : ℕ} {z : Fin d → ℝ} :
    z ∈ unitCubeSet d ↔ ∀ i, z i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitCubeSet_def, Set.mem_pi]
  simp only [Set.mem_univ, forall_true_left]

/-- The unit cube `[0, 1]^d` is contained in `[-1, 1]^d`. -/
theorem unitCubeSet_subset_boxSet_one (d : ℕ) : unitCubeSet d ⊆ boxSet d 1 := by
  intro z hz
  rw [mem_unitCubeSet] at hz
  rw [mem_boxSet]
  intro i
  exact ⟨by linarith [(hz i).1], (hz i).2⟩

/-- `unitCubeSet d` is compact for every dimension `d`. -/
theorem isCompact_unitCubeSet (d : ℕ) : IsCompact (unitCubeSet d) := by
  rw [unitCubeSet_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Restriction of a map `(Fin d → ℝ) → (Fin m → ℝ)` to `boxSet d R` inside the uniform-metric
space `(boxSet d R) →ᵤ (Fin m → ℝ)`. -/
def restrictBox {d m : ℕ} (R : ℝ) (f : (Fin d → ℝ) → (Fin m → ℝ)) :
    (boxSet d R) →ᵤ (Fin m → ℝ) :=
  UniformFun.ofFun fun z ↦ f z.1

/-- Definitional expansion of `ReluNetwork.restrictBox`. -/
theorem restrictBox_def {d m : ℕ} (R : ℝ) (f : (Fin d → ℝ) → (Fin m → ℝ)) :
    restrictBox R f = UniformFun.ofFun fun z ↦ f z.1 := by rfl

@[simp, grind =] theorem restrictBox_toFun {d m : ℕ} (R : ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ)) (z : boxSet d R) :
    UniformFun.toFun (restrictBox R f) z = f z.1 := by rfl

/-- Characterization of `edist (restrictBox R f) (restrictBox R g) ≤ (δ : ℝ≥0∞)` on `boxSet d R`. -/
theorem edist_restrictBox_le_iff {d m : ℕ} {R : ℝ} {δ : ℝ≥0}
    {f g : (Fin d → ℝ) → (Fin m → ℝ)} :
    edist (restrictBox R f) (restrictBox R g) ≤ (δ : ℝ≥0∞) ↔
      ∀ z ∈ boxSet d R, ∀ i, |f z i - g z i| ≤ (δ : ℝ) := by
  rw [UniformFun.edist_le]
  constructor
  · intro h z hz i
    have hpt := (edist_pi_le_iff.mp (h ⟨z, hz⟩)) i
    rw [restrictBox_toFun, restrictBox_toFun, edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_coe_nnreal] at hpt
    exact (ENNReal.ofReal_le_ofReal_iff δ.2).mp hpt
  · intro h z
    refine edist_pi_le_iff.mpr fun i ↦ ?_
    rw [restrictBox_toFun, restrictBox_toFun, edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (h z.1 z.2 i)

/-- Real-valued characterization of `edist (restrictBox R f) (restrictBox R g) ≤ ENNReal.ofReal δ`
for `0 ≤ δ`. -/
theorem edist_restrictBox_le_ofReal_iff {d m : ℕ} {R δ : ℝ} (hδ : 0 ≤ δ)
    {f g : (Fin d → ℝ) → (Fin m → ℝ)} :
    edist (restrictBox R f) (restrictBox R g) ≤ ENNReal.ofReal δ ↔
      ∀ z ∈ boxSet d R, ∀ i, |f z i - g z i| ≤ δ := by
  have h := edist_restrictBox_le_iff (d := d) (m := m) (R := R) (δ := Real.toNNReal δ)
    (f := f) (g := g)
  rwa [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal δ hδ] at h

/-- Sufficient pointwise condition for `edist (restrictBox R f) (restrictBox R g) ≤ (δ : ℝ≥0∞)`. -/
theorem edist_restrictBox_le {d m : ℕ} {R : ℝ} {δ : ℝ≥0}
    {f g : (Fin d → ℝ) → (Fin m → ℝ)}
    (h : ∀ z ∈ boxSet d R, ∀ i, |f z i - g z i| ≤ (δ : ℝ)) :
    edist (restrictBox R f) (restrictBox R g) ≤ (δ : ℝ≥0∞) :=
  edist_restrictBox_le_iff.mpr h

/-- Restriction of a map `(Fin d → ℝ) → (Fin m → ℝ)` to `unitCubeSet d` inside the
uniform-metric space `(unitCubeSet d) →ᵤ (Fin m → ℝ)`. -/
def restrictUnitCube {d m : ℕ} (f : (Fin d → ℝ) → (Fin m → ℝ)) :
    (unitCubeSet d) →ᵤ (Fin m → ℝ) :=
  UniformFun.ofFun fun z ↦ f z.1

/-- Definitional expansion of `ReluNetwork.restrictUnitCube`. -/
theorem restrictUnitCube_def {d m : ℕ} (f : (Fin d → ℝ) → (Fin m → ℝ)) :
    restrictUnitCube f = UniformFun.ofFun fun z ↦ f z.1 := by rfl

@[simp, grind =] theorem restrictUnitCube_toFun {d m : ℕ}
    (f : (Fin d → ℝ) → (Fin m → ℝ)) (z : unitCubeSet d) :
    UniformFun.toFun (restrictUnitCube f) z = f z.1 := by rfl

/-- Characterization of `edist (restrictUnitCube f) (restrictUnitCube g) ≤ (δ : ℝ≥0∞)`. -/
theorem edist_restrictUnitCube_le_iff {d m : ℕ} {δ : ℝ≥0}
    {f g : (Fin d → ℝ) → (Fin m → ℝ)} :
    edist (restrictUnitCube f) (restrictUnitCube g) ≤ (δ : ℝ≥0∞) ↔
      ∀ z ∈ unitCubeSet d, ∀ i, |f z i - g z i| ≤ (δ : ℝ) := by
  rw [UniformFun.edist_le]
  constructor
  · intro h z hz i
    have hpt := (edist_pi_le_iff.mp (h ⟨z, hz⟩)) i
    rw [restrictUnitCube_toFun, restrictUnitCube_toFun, edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_coe_nnreal] at hpt
    exact (ENNReal.ofReal_le_ofReal_iff δ.2).mp hpt
  · intro h z
    refine edist_pi_le_iff.mpr fun i ↦ ?_
    rw [restrictUnitCube_toFun, restrictUnitCube_toFun, edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (h z.1 z.2 i)

/-- Restrict a function from `boxSet d 1` to `unitCubeSet d` in the uniform-metric space. -/
def unitCubeRestrictOfBox {d m : ℕ} (g : (boxSet d 1) →ᵤ (Fin m → ℝ)) :
    (unitCubeSet d) →ᵤ (Fin m → ℝ) :=
  UniformFun.ofFun fun z ↦ UniformFun.toFun g ⟨z.1, unitCubeSet_subset_boxSet_one d z.2⟩

/-- Definitional expansion of `ReluNetwork.unitCubeRestrictOfBox`. -/
theorem unitCubeRestrictOfBox_def {d m : ℕ} (g : (boxSet d 1) →ᵤ (Fin m → ℝ)) :
    unitCubeRestrictOfBox g =
      UniformFun.ofFun fun z ↦ UniformFun.toFun g ⟨z.1, unitCubeSet_subset_boxSet_one d z.2⟩ := by
  rfl

@[simp, grind =] theorem unitCubeRestrictOfBox_toFun {d m : ℕ}
    (g : (boxSet d 1) →ᵤ (Fin m → ℝ)) (z : unitCubeSet d) :
    UniformFun.toFun (unitCubeRestrictOfBox g) z =
      UniformFun.toFun g ⟨z.1, unitCubeSet_subset_boxSet_one d z.2⟩ := by rfl

/-- Applying `unitCubeRestrictOfBox` to `restrictBox 1 f` yields `restrictUnitCube f`. -/
@[simp, grind =] theorem unitCubeRestrictOfBox_restrictBox {d m : ℕ}
    (f : (Fin d → ℝ) → (Fin m → ℝ)) :
    unitCubeRestrictOfBox (restrictBox 1 f) = restrictUnitCube f := by rfl

/-- `unitCubeRestrictOfBox` is `1`-Lipschitz. -/
theorem lipschitzWith_unitCubeRestrictOfBox (d m : ℕ) :
    LipschitzWith 1 (unitCubeRestrictOfBox (d := d) (m := m)) := by
  refine LipschitzWith.of_edist_le fun g₁ g₂ ↦ ?_
  rw [UniformFun.edist_le]
  intro z
  simpa [unitCubeRestrictOfBox_toFun] using
    (UniformFun.edist_eval_le (f := g₁) (g := g₂)
      (x := ⟨z.1, unitCubeSet_subset_boxSet_one d z.2⟩))

end DomainBoxes

/-! ### 2. Layerwise Parameter Perturbation Bounds (Schmidt-Hieber Lemma 5) -/

section LayerPerturbation

/-- Layer-`j` uniform parameter sensitivity factor
`(j + 1) * (R + j + 1) * ∏ l ≤ j, (p l + 1)`. -/
def layerSens (L : ℕ) (p : Fin (L + 2) → ℕ) (R : ℝ) (j : Fin (L + 1)) : ℝ :=
  ((j.val : ℝ) + 1) * (R + (j.val : ℝ) + 1) * ∏ l ∈ Finset.Iic j, ((p l.castSucc : ℝ) + 1)

/-- Definitional expansion of `ReluNetwork.layerSens`. -/
theorem layerSens_def (L : ℕ) (p : Fin (L + 2) → ℕ) (R : ℝ) (j : Fin (L + 1)) :
    layerSens L p R j =
      ((j.val : ℝ) + 1) * (R + (j.val : ℝ) + 1) *
        ∏ l ∈ Finset.Iic j, ((p l.castSucc : ℝ) + 1) := by rfl

/-- Full-network uniform parameter sensitivity constant
`(L + 1) * (R + L + 1) * ∏ j : Fin (L + 1), (p j + 1)` on `boxSet (p 0) R`. -/
def paramSensConst (L : ℕ) (p : Fin (L + 2) → ℕ) (R : ℝ) : ℝ :=
  ((L : ℝ) + 1) * (R + (L : ℝ) + 1) * ∏ j : Fin (L + 1), ((p j.castSucc : ℝ) + 1)

/-- Definitional expansion of `ReluNetwork.paramSensConst`. -/
theorem paramSensConst_def (L : ℕ) (p : Fin (L + 2) → ℕ) (R : ℝ) :
    paramSensConst L p R =
      ((L : ℝ) + 1) * (R + (L : ℝ) + 1) * ∏ j : Fin (L + 1), ((p j.castSucc : ℝ) + 1) := by rfl

/-- `layerSens` at the output layer `Fin.last L` equals `paramSensConst L p R`. -/
@[simp] theorem layerSens_last (L : ℕ) (p : Fin (L + 2) → ℕ) (R : ℝ) :
    layerSens L p R (Fin.last L) = paramSensConst L p R := by
  have huniv : Finset.Iic (Fin.last L) = Finset.univ := by
    ext a
    simp [Finset.mem_Iic, Fin.le_last]
  simp [layerSens_def, paramSensConst_def, huniv]

private lemma finset_Iic_succ_eq {n : ℕ} (j : Fin n) :
    Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
  ext a
  have ha := a.isLt
  have hj := j.isLt
  simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.val_succ,
    Fin.val_castSucc, Fin.ext_iff]
  omega

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma one_le_prod_width_succ {L : ℕ} (p : Fin (L + 2) → ℕ) (s : Finset (Fin (L + 1))) :
    1 ≤ ∏ l ∈ s, ((p l.castSucc : ℝ) + 1) :=
  one_le_prod_real s _ fun l _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) (p l.castSucc)]

/-- `1 ≤ layerSens L p R j` whenever `0 ≤ R`. -/
theorem one_le_layerSens {L : ℕ} {p : Fin (L + 2) → ℕ} {R : ℝ} (hR : 0 ≤ R)
    (j : Fin (L + 1)) : 1 ≤ layerSens L p R j := by
  rw [layerSens_def]
  have h1 : 1 ≤ (j.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have h2 : 1 ≤ R + (j.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have h3 := one_le_prod_width_succ p (Finset.Iic j)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3

/-- `1 ≤ paramSensConst L p R` whenever `0 ≤ R`. -/
theorem one_le_paramSensConst {L : ℕ} {p : Fin (L + 2) → ℕ} {R : ℝ} (hR : 0 ≤ R) :
    1 ≤ paramSensConst L p R := by
  rw [← layerSens_last]
  exact one_le_layerSens hR (Fin.last L)

/-- Strict positivity of `paramSensConst L p R` whenever `0 ≤ R`. -/
theorem paramSensConst_pos {L : ℕ} {p : Fin (L + 2) → ℕ} {R : ℝ} (hR : 0 ≤ R) :
    0 < paramSensConst L p R :=
  lt_of_lt_of_le zero_lt_one (one_le_paramSensConst hR)

/-- Upper bound `paramSensConst L p R ≤ (L + 1) * (R + L + 1) * ∏ l, (p l + 1)` including the
output width factor. -/
theorem paramSensConst_le {L : ℕ} {p : Fin (L + 2) → ℕ} {R : ℝ} (hR : 0 ≤ R) :
    paramSensConst L p R ≤
      ((L : ℝ) + 1) * (R + (L : ℝ) + 1) * ∏ l : Fin (L + 2), ((p l : ℝ) + 1) := by
  rw [paramSensConst_def]
  have hprod_eq : ∏ l : Fin (L + 2), ((p l : ℝ) + 1) =
      (∏ j : Fin (L + 1), ((p j.castSucc : ℝ) + 1)) * ((p (Fin.last (L + 1)) : ℝ) + 1) :=
    Fin.prod_univ_castSucc _
  rw [hprod_eq]
  have hpref : 0 ≤ ((L : ℝ) + 1) * (R + (L : ℝ) + 1) := by positivity
  have hprod : 0 ≤ ∏ j : Fin (L + 1), ((p j.castSucc : ℝ) + 1) :=
    le_trans zero_le_one (one_le_prod_width_succ p Finset.univ)
  have hlast : 1 ≤ (p (Fin.last (L + 1)) : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (p (Fin.last (L + 1)))]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hprod hlast) hpref

private lemma layerBoxBound_one_nonneg (L : ℕ) (p : Fin (L + 2) → ℕ) {R : ℝ} (hR : 0 ≤ R)
    (j : Fin (L + 1)) : 0 ≤ layerBoxBound L p 1 R j := by
  induction j using Fin.induction with
  | zero => rw [layerBoxBound_zero]; positivity
  | succ _ ih => rw [layerBoxBound_succ]; positivity

/-- Upper bound on `layerBoxBound L p 1 R j` using `(p l + 1)` factors without positivity
hypotheses on layer widths. -/
theorem layerBoxBound_one_le {L : ℕ} {p : Fin (L + 2) → ℕ} {R : ℝ} (hR : 0 ≤ R)
    (j : Fin (L + 1)) :
    layerBoxBound L p 1 R j ≤
      (R + (j.val : ℝ)) * ∏ l ∈ Finset.Iic j, ((p l.castSucc : ℝ) + 1) := by
  induction j using Fin.induction with
  | zero =>
    have h0 : Finset.Iic (0 : Fin (L + 1)) = {0} := by
      ext a
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val,
        Fin.val_zero]
      omega
    rw [layerBoxBound_zero, h0, Finset.prod_singleton]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, mul_one]
    have hp0 : (p 0 : ℝ) ≤ (p (0 : Fin (L + 1)).castSucc : ℝ) + 1 := by
      change (p 0 : ℝ) ≤ (p 0 : ℝ) + 1
      linarith
    calc (p 0 : ℝ) * R
        ≤ ((p (0 : Fin (L + 1)).castSucc : ℝ) + 1) * R := mul_le_mul_of_nonneg_right hp0 hR
      _ = R * ((p (0 : Fin (L + 1)).castSucc : ℝ) + 1) := mul_comm _ _
  | succ j ih =>
    rw [layerBoxBound_succ]
    set P : ℝ := ∏ l ∈ Finset.Iic j.castSucc, ((p l.castSucc : ℝ) + 1)
    have hP1 : 1 ≤ P := one_le_prod_width_succ p (Finset.Iic j.castSucc)
    have hadd : layerBoxBound L p 1 R j.castSucc + 1 ≤ (R + (j.succ.val : ℝ)) * P := by
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      rw [show (j.castSucc.val : ℝ) = (j.val : ℝ) by simp] at ih
      linarith
    have hnot : j.succ ∉ Finset.Iic j.castSucc := by
      simp [Finset.mem_Iic, Fin.le_iff_val_le_val]
    rw [finset_Iic_succ_eq, Finset.prod_insert hnot]
    have hbox0 : 0 ≤ layerBoxBound L p 1 R j.castSucc + 1 :=
      add_nonneg (layerBoxBound_one_nonneg L p hR j.castSucc) zero_le_one
    have hw : (p j.succ.castSucc : ℝ) * 1 ≤ (p j.succ.castSucc : ℝ) + 1 := by linarith
    calc (p j.succ.castSucc : ℝ) * 1 * (layerBoxBound L p 1 R j.castSucc + 1)
        ≤ ((p j.succ.castSucc : ℝ) + 1) * ((R + (j.succ.val : ℝ)) * P) :=
          mul_le_mul hw hadd hbox0 (by positivity)
      _ = (R + (j.succ.val : ℝ)) * (((p j.succ.castSucc : ℝ) + 1) * P) := by ring

private lemma mulVec_sub_mulVec_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (i : Fin m) :
    A.mulVec z i - B.mulVec z i = ∑ k : Fin n, (A i k - B i k) * z k := by
  rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Layerwise perturbation bound**: for `1`-weight-bounded parameters `θ, θ' : Params L p` within
entrywise distance `η ≥ 0` and inputs `z ∈ boxSet (p 0) R` (`0 ≤ R`), every pre-activation layer
`j` satisfies `|layerEval θ j z i - layerEval θ' j z i| ≤ layerSens L p R j * η`. -/
theorem abs_layerEval_sub_le {L : ℕ} {p : Fin (L + 2) → ℕ} {θ θ' : Params L p} {R η : ℝ}
    (hR : 0 ≤ R) (hη : 0 ≤ η) (hθ : IsWeightBounded θ 1) (hθ' : IsWeightBounded θ' 1)
    (hw : ∀ j i k, |θ.weights j i k - θ'.weights j i k| ≤ η)
    (hv : ∀ j i, |θ.shifts j i - θ'.shifts j i| ≤ η)
    {z : Fin (p 0) → ℝ} (hz : z ∈ boxSet (p 0) R) (j : Fin (L + 1)) (i : Fin (p j.succ)) :
    |layerEval θ j z i - layerEval θ' j z i| ≤ layerSens L p R j * η := by
  have hzAbs : ∀ k, |z k| ≤ R := mem_boxSet_iff_abs.mp hz
  induction j using Fin.induction with
  | zero =>
    have hdiff : layerEval θ 0 z i - layerEval θ' 0 z i =
        ∑ k : Fin (p 0), (θ.weights 0 i k - θ'.weights 0 i k) * z k := by
      rw [layerEval_zero, layerEval_zero]
      exact mulVec_sub_mulVec_apply (θ.weights 0) (θ'.weights 0) z i
    rw [hdiff, layerSens_def]
    have h0 : Finset.Iic (0 : Fin (L + 1)) = {0} := by
      ext a
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val,
        Fin.val_zero]
      omega
    rw [h0, Finset.prod_singleton]
    have hsum : |∑ k : Fin (p 0), (θ.weights 0 i k - θ'.weights 0 i k) * z k| ≤
        (p 0 : ℝ) * R * η := by
      calc |∑ k : Fin (p 0), (θ.weights 0 i k - θ'.weights 0 i k) * z k|
          ≤ ∑ k : Fin (p 0), |(θ.weights 0 i k - θ'.weights 0 i k) * z k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin (p 0), |θ.weights 0 i k - θ'.weights 0 i k| * |z k| := by
            simp_rw [abs_mul]
        _ ≤ ∑ _k : Fin (p 0), η * R := Finset.sum_le_sum fun k _ ↦
            mul_le_mul (hw 0 i k) (hzAbs k) (abs_nonneg _) hη
        _ = (p 0 : ℝ) * R * η := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    refine hsum.trans ?_
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, add_zero, one_mul, Fin.castSucc_zero]
    have hbase : (p 0 : ℝ) * R ≤ (R + 1) * ((p 0 : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (p 0)]
    exact mul_le_mul_of_nonneg_right hbase hη
  | succ j ih =>
    rw [layerEval_succ, layerEval_succ, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
      ← Finset.sum_sub_distrib]
    set y := layerEval θ j.castSucc z
    set y' := layerEval θ' j.castSucc z
    set u := reluVec (θ.shifts j) y
    set u' := reluVec (θ'.shifts j) y'
    set P : ℝ := ∏ l ∈ Finset.Iic j.castSucc, ((p l.castSucc : ℝ) + 1)
    have hP1 : 1 ≤ P := one_le_prod_width_succ p (Finset.Iic j.castSucc)
    have hu_bd : ∀ k, |u k| ≤ (R + (j.val : ℝ) + 1) * P := fun k ↦ by
      have hrel : |u k| ≤ |y k| + |θ.shifts j k| := by
        change |reluVec (θ.shifts j) y k| ≤ _
        rw [reluVec_apply, abs_of_nonneg (Real.relu_nonneg _)]
        exact (Real.relu_le_abs _).trans (abs_sub _ _)
      have hy_bd : |y k| ≤ (R + (j.val : ℝ)) * P := by
        have h1 := abs_layerEval_le zero_le_one hR hθ hzAbs j.castSucc k
        have h2 := layerBoxBound_one_le hR (p := p) j.castSucc
        rw [show (j.castSucc.val : ℝ) = (j.val : ℝ) by simp] at h2
        exact h1.trans h2
      have hsh_bd : |θ.shifts j k| ≤ 1 := (isWeightBounded_iff θ 1).mp hθ |>.2 j k
      nlinarith
    have hudiff_bd : ∀ k, |u k - u' k| ≤ (layerSens L p R j.castSucc + 1) * η := fun k ↦ by
      have hrel := abs_reluVec_sub_le (θ.shifts j) (θ'.shifts j) y y' k
      have hy_diff : |y k - y' k| ≤ layerSens L p R j.castSucc * η := ih k
      have hsh_diff : |θ.shifts j k - θ'.shifts j k| ≤ η := hv j k
      linarith
    have hterm_bd : ∀ k, |θ.weights j.succ i k * u k - θ'.weights j.succ i k * u' k| ≤
        (((j.val : ℝ) + 2) * (R + (j.val : ℝ) + 2) * P) * η := fun k ↦ by
      have hsplit : θ.weights j.succ i k * u k - θ'.weights j.succ i k * u' k =
          (θ.weights j.succ i k - θ'.weights j.succ i k) * u k +
            θ'.weights j.succ i k * (u k - u' k) := by ring
      have hw'_bd : |θ'.weights j.succ i k| ≤ 1 := (isWeightBounded_iff θ' 1).mp hθ' |>.1 j.succ i k
      have h1 : |(θ.weights j.succ i k - θ'.weights j.succ i k) * u k| ≤
          η * ((R + (j.val : ℝ) + 1) * P) := by
        rw [abs_mul]
        exact mul_le_mul (hw j.succ i k) (hu_bd k) (abs_nonneg _) hη
      have h2 : |θ'.weights j.succ i k * (u k - u' k)| ≤
          1 * ((layerSens L p R j.castSucc + 1) * η) := by
        rw [abs_mul]
        exact mul_le_mul hw'_bd (hudiff_bd k) (abs_nonneg _) zero_le_one
      have htri : |θ.weights j.succ i k * u k - θ'.weights j.succ i k * u' k| ≤
          ((R + (j.val : ℝ) + 1) * P + layerSens L p R j.castSucc + 1) * η := by
        rw [hsplit]
        exact (abs_add_le _ _).trans (by linarith)
      have hls : layerSens L p R j.castSucc =
          ((j.val : ℝ) + 1) * (R + (j.val : ℝ) + 1) * P := by
        rw [layerSens_def, Fin.val_castSucc]
      have hj2 : 1 ≤ ((j.val : ℝ) + 2) * P := by
        have h1' : 1 ≤ (j.val : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
        exact one_le_mul_of_one_le_of_one_le h1' hP1
      have hcoeff : (R + (j.val : ℝ) + 1) * P + layerSens L p R j.castSucc + 1 ≤
          ((j.val : ℝ) + 2) * (R + (j.val : ℝ) + 2) * P := by
        rw [hls]
        nlinarith
      exact htri.trans (mul_le_mul_of_nonneg_right hcoeff hη)
    have hsum : |∑ k : Fin (p j.succ.castSucc),
          (θ.weights j.succ i k * u k - θ'.weights j.succ i k * u' k)| ≤
        (p j.succ.castSucc : ℝ) * (((j.val : ℝ) + 2) * (R + (j.val : ℝ) + 2) * P * η) := by
      calc |∑ k : Fin (p j.succ.castSucc),
              (θ.weights j.succ i k * u k - θ'.weights j.succ i k * u' k)|
          ≤ ∑ k : Fin (p j.succ.castSucc),
              |θ.weights j.succ i k * u k - θ'.weights j.succ i k * u' k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin (p j.succ.castSucc),
              (((j.val : ℝ) + 2) * (R + (j.val : ℝ) + 2) * P) * η :=
            Finset.sum_le_sum fun k _ ↦ hterm_bd k
        _ = (p j.succ.castSucc : ℝ) * (((j.val : ℝ) + 2) * (R + (j.val : ℝ) + 2) * P * η) := by
            simp [mul_assoc]
    refine hsum.trans ?_
    have hnot : j.succ ∉ Finset.Iic j.castSucc := by
      simp [Finset.mem_Iic, Fin.le_iff_val_le_val]
    rw [layerSens_def, finset_Iic_succ_eq, Finset.prod_insert hnot]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hnonneg : 0 ≤ ((j.val : ℝ) + 2) * (R + (j.val : ℝ) + 2) * P * η := by positivity
    have hw_le : (p j.succ.castSucc : ℝ) ≤ (p j.succ.castSucc : ℝ) + 1 := by linarith
    calc (p j.succ.castSucc : ℝ) * (((j.val : ℝ) + 2) * (R + (j.val : ℝ) + 2) * P * η)
        ≤ ((p j.succ.castSucc : ℝ) + 1) * (((j.val : ℝ) + 2) * (R + (j.val : ℝ) + 2) * P * η) :=
          mul_le_mul_of_nonneg_right hw_le hnonneg
      _ = ((j.val : ℝ) + 1 + 1) * (R + ((j.val : ℝ) + 1) + 1) *
            (((p j.succ.castSucc : ℝ) + 1) * P) * η := by ring

/-- **Full-network perturbation bound (Schmidt-Hieber Lemma 5)**: for `1`-weight-bounded
parameters `θ, θ' : Params L p` within entrywise distance `η ≥ 0` and inputs `z ∈ boxSet (p 0) R`
(`0 ≤ R`), `|eval θ z i - eval θ' z i| ≤ paramSensConst L p R * η`. -/
theorem abs_eval_sub_le_of_param_dist {L : ℕ} {p : Fin (L + 2) → ℕ} {θ θ' : Params L p}
    {R η : ℝ} (hR : 0 ≤ R) (hη : 0 ≤ η) (hθ : IsWeightBounded θ 1)
    (hθ' : IsWeightBounded θ' 1)
    (hw : ∀ j i k, |θ.weights j i k - θ'.weights j i k| ≤ η)
    (hv : ∀ j i, |θ.shifts j i - θ'.shifts j i| ≤ η)
    {z : Fin (p 0) → ℝ} (hz : z ∈ boxSet (p 0) R) (i : Fin (p (Fin.last (L + 1)))) :
    |eval θ z i - eval θ' z i| ≤ paramSensConst L p R * η := by
  rw [eval_def, eval_def, ← layerSens_last]
  exact abs_layerEval_sub_le hR hη hθ hθ' hw hv hz (Fin.last L) i

/-- Uniform `edist` perturbation bound on `boxSet (p 0) R` for `eval θ` and `eval θ'`. -/
theorem edist_restrictBox_eval_le {L : ℕ} {p : Fin (L + 2) → ℕ} {θ θ' : Params L p} {R η : ℝ}
    (hR : 0 ≤ R) (hη : 0 ≤ η) (hθ : IsWeightBounded θ 1) (hθ' : IsWeightBounded θ' 1)
    (hw : ∀ j i k, |θ.weights j i k - θ'.weights j i k| ≤ η)
    (hv : ∀ j i, |θ.shifts j i - θ'.shifts j i| ≤ η) :
    edist (restrictBox R (eval θ)) (restrictBox R (eval θ')) ≤
      ENNReal.ofReal (paramSensConst L p R * η) := by
  have hnonneg : 0 ≤ paramSensConst L p R * η := mul_nonneg (paramSensConst_pos hR).le hη
  refine (edist_restrictBox_le_ofReal_iff hnonneg).mpr fun z hz i ↦ ?_
  exact abs_eval_sub_le_of_param_dist hR hη hθ hθ' hw hv hz i

end LayerPerturbation

/-! ### 3. Parameter Space Covering Numbers and Metric Entropy -/

section CoveringEntropy

/-- Total number of scalar parameter entries (all weight matrices and hidden shifts) for depth `L`
and width profile `p`. -/
def totalParamCount (L : ℕ) (p : Fin (L + 2) → ℕ) : ℕ :=
  (∑ j : Fin (L + 1), p j.succ * p j.castSucc) + ∑ j : Fin L, p j.succ.castSucc

/-- Definitional expansion of `ReluNetwork.totalParamCount`. -/
theorem totalParamCount_def (L : ℕ) (p : Fin (L + 2) → ℕ) :
    totalParamCount L p =
      (∑ j : Fin (L + 1), p j.succ * p j.castSucc) + ∑ j : Fin L, p j.succ.castSucc := by rfl

private lemma one_le_prod_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Upper bound `totalParamCount L p ≤ (L + 1) * ∏ l, (p l + 1)`. -/
theorem totalParamCount_le (L : ℕ) (p : Fin (L + 2) → ℕ) :
    totalParamCount L p ≤ (L + 1) * ∏ l : Fin (L + 2), (p l + 1) := by
  rw [totalParamCount_def]
  have hshifts : (∑ j : Fin L, p j.succ.castSucc) ≤ ∑ j : Fin (L + 1), p j.succ := by
    rw [Fin.sum_univ_castSucc]
    have heq : (∑ j : Fin L, p j.succ.castSucc) = ∑ j : Fin L, p j.castSucc.succ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact congrArg p (Fin.ext (by simp))
    rw [heq]
    exact Nat.le_add_right _ _
  have hsum : (∑ j : Fin (L + 1), p j.succ * p j.castSucc) + ∑ j : Fin L, p j.succ.castSucc ≤
      ∑ j : Fin (L + 1), (p j.succ + 1) * (p j.castSucc + 1) := by
    calc (∑ j : Fin (L + 1), p j.succ * p j.castSucc) + ∑ j : Fin L, p j.succ.castSucc
        ≤ (∑ j : Fin (L + 1), p j.succ * p j.castSucc) + ∑ j : Fin (L + 1), p j.succ :=
          Nat.add_le_add_left hshifts _
      _ = ∑ j : Fin (L + 1), (p j.succ * p j.castSucc + p j.succ) :=
          Finset.sum_add_distrib.symm
      _ ≤ ∑ j : Fin (L + 1), (p j.succ + 1) * (p j.castSucc + 1) :=
          Finset.sum_le_sum fun j _ ↦ by nlinarith
  have hterm : ∀ j : Fin (L + 1),
      (p j.succ + 1) * (p j.castSucc + 1) ≤ ∏ l : Fin (L + 2), (p l + 1) := by
    intro j
    have hne : j.castSucc ≠ j.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    let s₁ : Finset (Fin (L + 2)) := Finset.univ.erase j.succ
    have hmem₁ : j.succ ∈ (Finset.univ : Finset (Fin (L + 2))) := Finset.mem_univ _
    have hmem₂ : j.castSucc ∈ s₁ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hsplit : ∏ l : Fin (L + 2), (p l + 1) =
        (p j.succ + 1) * ((p j.castSucc + 1) * ∏ l ∈ s₁.erase j.castSucc, (p l + 1)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ p l + 1) hmem₁]
      congr 1
      exact (Finset.mul_prod_erase s₁ (fun l ↦ p l + 1) hmem₂).symm
    have hrem : 1 ≤ ∏ l ∈ s₁.erase j.castSucc, (p l + 1) :=
      one_le_prod_nat _ _ fun l _ ↦ Nat.succ_le_succ (Nat.zero_le _)
    rw [hsplit]
    calc (p j.succ + 1) * (p j.castSucc + 1)
        = (p j.succ + 1) * ((p j.castSucc + 1) * 1) := by ring
      _ ≤ (p j.succ + 1) * ((p j.castSucc + 1) * ∏ l ∈ s₁.erase j.castSucc, (p l + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrem)
  calc (∑ j : Fin (L + 1), p j.succ * p j.castSucc) + ∑ j : Fin L, p j.succ.castSucc
      ≤ ∑ j : Fin (L + 1), (p j.succ + 1) * (p j.castSucc + 1) := hsum
    _ ≤ ∑ _j : Fin (L + 1), ∏ l : Fin (L + 2), (p l + 1) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (L + 1) * ∏ l : Fin (L + 2), (p l + 1) := by simp

private abbrev ParamIdx (L : ℕ) (p : Fin (L + 2) → ℕ) : Type :=
  (Σ j : Fin (L + 1), Fin (p j.succ) × Fin (p j.castSucc)) ⊕
    (Σ j : Fin L, Fin (p j.succ.castSucc))

private lemma card_paramIdx (L : ℕ) (p : Fin (L + 2) → ℕ) :
    Fintype.card (ParamIdx L p) = totalParamCount L p := by
  simp [ParamIdx, totalParamCount_def]

private def paramsToVec {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    ParamIdx L p → ℝ :=
  Sum.elim (fun ⟨j, q⟩ ↦ θ.weights j q.1 q.2) (fun ⟨j, i⟩ ↦ θ.shifts j i)

private def vecToParams {L : ℕ} {p : Fin (L + 2) → ℕ} (x : ParamIdx L p → ℝ) :
    Params L p where
  weights j := Matrix.of fun i k ↦ x (Sum.inl ⟨j, i, k⟩)
  shifts j i := x (Sum.inr ⟨j, i⟩)

private lemma vecToParams_paramsToVec {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    vecToParams (paramsToVec θ) = θ := by
  ext j i k
  · rfl
  · rfl

private lemma support_card_paramsToVec_eq {L : ℕ} {p : Fin (L + 2) → ℕ}
    (θ : Params L p) :
    (Finset.univ.filter fun idx : ParamIdx L p ↦ paramsToVec θ idx ≠ 0).card =
      totalSparsity θ := by
  classical
  have hsp : ∀ j : Fin (L + 1), matrixSparsity (θ.weights j) =
      (Finset.univ.filter fun q : Fin (p j.succ) × Fin (p j.castSucc) ↦
        θ.weights j q.1 q.2 ≠ 0).card := fun j ↦ by
    rw [matrixSparsity_def, ← Set.ncard_coe_finset]
    congr 1
    ext q
    simp
  have hsh : ∀ j : Fin L, vecSparsity (θ.shifts j) =
      (Finset.univ.filter fun i : Fin (p j.succ.castSucc) ↦ θ.shifts j i ≠ 0).card :=
    fun j ↦ by
      rw [vecSparsity_def, ← Set.ncard_coe_finset]
      congr 1
      ext i
      simp
  have htot : totalSparsity θ =
      (∑ j : Fin (L + 1), matrixSparsity (θ.weights j)) +
        ∑ j : Fin L, vecSparsity (θ.shifts j) := by
    rw [totalSparsity_def, hiddenSparsity_def, Finset.sum_add_distrib, ← add_assoc]
    congr 1
    rw [Fin.sum_univ_succ]
  let S₁ := Finset.univ.sigma fun j : Fin (L + 1) ↦
    Finset.univ.filter fun q : Fin (p j.succ) × Fin (p j.castSucc) ↦ θ.weights j q.1 q.2 ≠ 0
  let S₂ := Finset.univ.sigma fun j : Fin L ↦
    Finset.univ.filter fun i : Fin (p j.succ.castSucc) ↦ θ.shifts j i ≠ 0
  let f₁ : (Σ j : Fin (L + 1), Fin (p j.succ) × Fin (p j.castSucc)) → ParamIdx L p := Sum.inl
  let f₂ : (Σ j : Fin L, Fin (p j.succ.castSucc)) → ParamIdx L p := Sum.inr
  have hdisj : Disjoint (S₁.image f₁) (S₂.image f₂) := by
    rw [Finset.disjoint_left]
    rintro _ hx hy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, h⟩
    cases h
  have hunion : (Finset.univ.filter fun idx : ParamIdx L p ↦ paramsToVec θ idx ≠ 0) =
      S₁.image f₁ ∪ S₂.image f₂ := by
    ext idx
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image, Finset.mem_filter]
    rcases idx with ⟨j, i, k⟩ | ⟨j, i⟩ <;>
      simp [S₁, S₂, f₁, f₂, paramsToVec]
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective, htot]
  simp_rw [hsp, hsh]
  rw [← Finset.card_sigma, ← Finset.card_sigma]

private def extendZero {L : ℕ} {p : Fin (L + 2) → ℕ}
    (S : Finset (ParamIdx L p)) (u : S → ℝ) : ParamIdx L p → ℝ :=
  fun idx ↦ if h : idx ∈ S then u ⟨idx, h⟩ else 0

private def paramsOfSupport {L : ℕ} {p : Fin (L + 2) → ℕ}
    (S : Finset (ParamIdx L p)) (u : S → ℝ) : Params L p :=
  vecToParams (extendZero S u)

private lemma isWeightBounded_paramsOfSupport {L : ℕ} {p : Fin (L + 2) → ℕ}
    (S : Finset (ParamIdx L p)) {u : S → ℝ}
    (hu : u ∈ Set.pi Set.univ fun _ : S ↦ Set.Icc (-1 : ℝ) 1) :
    IsWeightBounded (paramsOfSupport S u) 1 := by
  refine (isWeightBounded_iff _ 1).mpr ⟨fun j i k ↦ ?_, fun j i ↦ ?_⟩
  · change |extendZero S u (Sum.inl ⟨j, i, k⟩)| ≤ 1
    dsimp [extendZero]
    split_ifs with h
    · exact abs_le.mpr (hu ⟨Sum.inl ⟨j, i, k⟩, h⟩ trivial)
    · norm_num
  · change |extendZero S u (Sum.inr ⟨j, i⟩)| ≤ 1
    dsimp [extendZero]
    split_ifs with h
    · exact abs_le.mpr (hu ⟨Sum.inr ⟨j, i⟩, h⟩ trivial)
    · norm_num

private lemma abs_extendZero_sub_le_dist {L : ℕ} {p : Fin (L + 2) → ℕ}
    (S : Finset (ParamIdx L p)) (u u' : S → ℝ) (idx : ParamIdx L p) :
    |extendZero S u idx - extendZero S u' idx| ≤ dist u u' := by
  dsimp [extendZero]
  split_ifs with h
  · simpa [Real.dist_eq] using dist_le_pi_dist u u' ⟨idx, h⟩
  · simp

private lemma exists_superset_card_eq_min {α : Type*} [Fintype α]
    (S₀ : Finset α) {s : ℕ} (hs : S₀.card ≤ s) :
    ∃ S : Finset α, S₀ ⊆ S ∧ S.card = min s (Fintype.card α) := by
  classical
  have hle : S₀.card ≤ min s (Fintype.card α) := le_min hs (S₀.card_le_univ)
  have hcompl : min s (Fintype.card α) - S₀.card ≤ (Finset.univ \ S₀).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have h1 := min_le_right s (Fintype.card α)
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcompl
  refine ⟨S₀ ∪ T, Finset.subset_union_left, ?_⟩
  have hdisj : Disjoint S₀ T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    exact (Finset.mem_sdiff.mp (hTsub hxT)).2 hxS
  rw [Finset.card_union_of_disjoint hdisj, hTcard]
  omega

/-- Finite external `(ε / 2)`-cover of `restrictBox R '' totalNetworkClass L p s F` of cardinality
at most `Nat.choose (totalParamCount L p) s' * (Nat.ceil (2 * paramSensConst L p R / ε)) ^ s'`,
where `s' = min s (totalParamCount L p)`. -/
theorem exists_finset_half_cover_restrictBox_totalNetworkClass
    {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F R : ℝ} (hR : 0 ≤ R) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ C : Finset ((boxSet (p 0) R) →ᵤ (Fin (p (Fin.last (L + 1))) → ℝ)),
      Metric.IsCover (ε / 2) (restrictBox R '' totalNetworkClass L p s F) (C : Set _) ∧
      C.card ≤
        (totalParamCount L p).choose (min s (totalParamCount L p)) *
          (Nat.ceil (2 * paramSensConst L p R / (ε : ℝ))) ^
            (min s (totalParamCount L p)) := by
  classical
  set s' : ℕ := min s (totalParamCount L p)
  set K : ℝ≥0 := Real.toNNReal (paramSensConst L p R)
  have hKpos : 0 < K := Real.toNNReal_pos.mpr (paramSensConst_pos hR)
  set η : ℝ≥0 := (ε / 2) / K
  have hηpos : 0 < η := div_pos (half_pos hε) hKpos
  have hKη : K * η = ε / 2 := mul_div_cancel₀ _ hKpos.ne'
  set M : ℕ := (Nat.ceil (2 * paramSensConst L p R / (ε : ℝ))) ^ s'
  have hperS : ∀ S ∈ (Finset.univ.powersetCard s' : Finset (Finset (ParamIdx L p))),
      ∃ CS : Finset ((boxSet (p 0) R) →ᵤ (Fin (p (Fin.last (L + 1))) → ℝ)),
        Metric.IsCover (ε / 2)
          ((fun u : S → ℝ ↦ restrictBox R (eval (paramsOfSupport S u))) ''
            (Set.pi Set.univ fun _ : S ↦ Set.Icc (-1 : ℝ) 1))
          (CS : Set _) ∧
        CS.card ≤ M := by
    intro S hS
    have hScard : S.card = s' := (Finset.mem_powersetCard.mp hS).2
    let boxS : Set (S → ℝ) := Set.pi Set.univ fun _ : S ↦ Set.Icc (-1 : ℝ) 1
    let phi : (S → ℝ) → (boxSet (p 0) R) →ᵤ (Fin (p (Fin.last (L + 1))) → ℝ) :=
      fun u ↦ restrictBox R (eval (paramsOfSupport S u))
    have hlip : LipschitzOnWith K phi boxS := by
      intro u hu u' hu'
      have hbd : IsWeightBounded (paramsOfSupport S u) 1 :=
        isWeightBounded_paramsOfSupport S hu
      have hbd' : IsWeightBounded (paramsOfSupport S u') 1 :=
        isWeightBounded_paramsOfSupport S hu'
      have hed := edist_restrictBox_eval_le (θ := paramsOfSupport S u)
        (θ' := paramsOfSupport S u') hR dist_nonneg hbd hbd'
        (fun j i k ↦ abs_extendZero_sub_le_dist S u u' (Sum.inl ⟨j, i, k⟩))
        (fun j i ↦ abs_extendZero_sub_le_dist S u u' (Sum.inr ⟨j, i⟩))
      refine hed.trans_eq ?_
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal _ (paramSensConst_pos hR).le,
        ← ENNReal.ofReal_mul (paramSensConst_pos hR).le]
    have hcov_num : Metric.coveringNumber (ε / 2) (phi '' boxS) ≤ (M : ℕ∞) := by
      calc Metric.coveringNumber (ε / 2) (phi '' boxS)
          = Metric.coveringNumber (K * η) (phi '' boxS) := by rw [hKη]
        _ ≤ Metric.coveringNumber η boxS :=
            SoftplusNetwork.coveringNumber_image_le_of_lipschitzOnWith hlip η
        _ ≤ (Metric.coveringNumber η (Set.Icc (-1 : ℝ) 1)) ^ Fintype.card S :=
            SoftplusNetwork.coveringNumber_pi_univ_le η (Set.Icc (-1 : ℝ) 1)
        _ ≤ ((Nat.ceil (1 / (η : ℝ)) : ℕ∞)) ^ Fintype.card S :=
            pow_le_pow_left' (SoftplusNetwork.coveringNumber_Icc_neg_self_le zero_lt_one hηpos) _
        _ = (M : ℕ∞) := by
            have hinv : 1 / (η : ℝ) = 2 * paramSensConst L p R / (ε : ℝ) := by
              have hKcoe : (K : ℝ) = paramSensConst L p R :=
                Real.coe_toNNReal _ (paramSensConst_pos hR).le
              simp only [η, NNReal.coe_div, NNReal.coe_ofNat, hKcoe]
              field_simp [(paramSensConst_pos hR).ne', (NNReal.coe_pos.mpr hε).ne']
            rw [hinv, Fintype.card_coe, hScard]
            push_cast [M]
            rfl
    have hne_top : Metric.coveringNumber (ε / 2) (phi '' boxS) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top M) hcov_num
    obtain ⟨Cset, _, hCfin, hCcov, hCcard⟩ :=
      Metric.exists_set_encard_eq_coveringNumber hne_top
    have hcov' : Metric.IsCover (ε / 2) (phi '' boxS) (hCfin.toFinset : Set _) := by
      rwa [hCfin.coe_toFinset]
    refine ⟨hCfin.toFinset, hcov', ?_⟩
    have hcard_le : (hCfin.toFinset.card : ℕ∞) ≤ (M : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hCfin.coe_toFinset, hCcard]
      exact hcov_num
    exact_mod_cast hcard_le
  choose CS hCS_cov hCS_card using hperS
  let powS := (Finset.univ.powersetCard s' : Finset (Finset (ParamIdx L p)))
  refine ⟨powS.attach.biUnion fun S ↦ CS S.1 S.2, ?_, ?_⟩
  · rintro g ⟨f, hf, rfl⟩
    rcases hf with ⟨θ, rfl, hbd, hsp, _⟩
    let S₀ : Finset (ParamIdx L p) :=
      Finset.univ.filter fun idx : ParamIdx L p ↦ paramsToVec θ idx ≠ 0
    have hS₀_card : S₀.card ≤ s := (support_card_paramsToVec_eq θ).symm ▸ hsp
    obtain ⟨S, hS₀S, hScard⟩ := exists_superset_card_eq_min S₀ hS₀_card
    rw [card_paramIdx] at hScard
    have hS_mem : S ∈ powS := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    let u : S → ℝ := fun idx ↦ paramsToVec θ idx.1
    have hu_mem : u ∈ Set.pi Set.univ fun _ : S ↦ Set.Icc (-1 : ℝ) 1 := by
      intro idx _
      rcases idx with ⟨⟨j, i, k⟩ | ⟨j, i⟩, _⟩
      · exact abs_le.mp ((isWeightBounded_iff θ 1).mp hbd |>.1 j i k)
      · exact abs_le.mp ((isWeightBounded_iff θ 1).mp hbd |>.2 j i)
    have hθ_eq : paramsOfSupport S u = θ := by
      have hvec : extendZero S u = paramsToVec θ := by
        ext idx
        dsimp [extendZero, u]
        split_ifs with h
        · rfl
        · by_contra hne
          exact h (hS₀S (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, Ne.symm hne⟩))
      rw [paramsOfSupport, hvec, vecToParams_paramsToVec]
    have himg : restrictBox R (eval θ) ∈
        (fun u' : S → ℝ ↦ restrictBox R (eval (paramsOfSupport S u'))) ''
          (Set.pi Set.univ fun _ : S ↦ Set.Icc (-1 : ℝ) 1) :=
      ⟨u, hu_mem, by dsimp only; rw [hθ_eq]⟩
    obtain ⟨c, hcCS, hdist⟩ := hCS_cov S hS_mem himg
    refine ⟨c, ?_, hdist⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨⟨S, hS_mem⟩, Finset.mem_attach _ _, hcCS⟩
  · calc (powS.attach.biUnion fun S ↦ CS S.1 S.2).card
        ≤ ∑ S ∈ powS.attach, (CS S.1 S.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ powS.attach, M := Finset.sum_le_sum fun S _ ↦ hCS_card S.1 S.2
      _ = powS.card * M := by simp
      _ = (totalParamCount L p).choose s' * M := by
          rw [Finset.card_powersetCard, Finset.card_univ, card_paramIdx]

/-- **Covering-number bound for `totalNetworkClass` on `boxSet (p 0) R`**. -/
theorem coveringNumber_restrictBox_totalNetworkClass_le {L : ℕ} {p : Fin (L + 2) → ℕ}
    {s : ℕ} {F R : ℝ} (hR : 0 ≤ R) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (restrictBox R '' totalNetworkClass L p s F) ≤
      (((totalParamCount L p).choose (min s (totalParamCount L p)) *
        (Nat.ceil (2 * paramSensConst L p R / (ε : ℝ))) ^
          (min s (totalParamCount L p)) : ℕ) : ℕ∞) := by
  obtain ⟨C, hCcov, hCcard⟩ :=
    exists_finset_half_cover_restrictBox_totalNetworkClass (L := L) (p := p) (s := s) (F := F)
      hR hε
  refine (le_of_eq_of_le (by rw [mul_div_cancel₀ _ two_ne_zero])
    (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _)).trans ?_
  refine hCcov.externalCoveringNumber_le_encard.trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard C]
  exact Nat.cast_le.mpr hCcard

/-- Finiteness of the covering number of `restrictBox R '' totalNetworkClass L p s F`. -/
theorem coveringNumber_restrictBox_totalNetworkClass_ne_top {L : ℕ} {p : Fin (L + 2) → ℕ}
    {s : ℕ} {F R : ℝ} (hR : 0 ≤ R) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (restrictBox R '' totalNetworkClass L p s F) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (coveringNumber_restrictBox_totalNetworkClass_le hR hε)

/-- **Covering-number bound for `networkClass` on `boxSet (p 0) R`** when `1 ≤ L`, via the
row-zeroing reduction replacing `s` by `(p 0 + 1) * s`. -/
theorem coveringNumber_restrictBox_networkClass_le {L : ℕ} {p : Fin (L + 2) → ℕ}
    {s : ℕ} {F R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (restrictBox R '' networkClass L p s F) ≤
      (((totalParamCount L p).choose (min ((p 0 + 1) * s) (totalParamCount L p)) *
        (Nat.ceil (2 * paramSensConst L p R / (ε : ℝ))) ^
          (min ((p 0 + 1) * s) (totalParamCount L p)) : ℕ) : ℕ∞) := by
  obtain ⟨C, hCcov, hCcard⟩ :=
    exists_finset_half_cover_restrictBox_totalNetworkClass (L := L) (p := p)
      (s := (p 0 + 1) * s) (F := F) hR hε
  have hsub : restrictBox R '' networkClass L p s F ⊆
      restrictBox R '' totalNetworkClass L p ((p 0 + 1) * s) F :=
    Set.image_mono (networkClass_subset_totalNetworkClass hL)
  refine (le_of_eq_of_le (by rw [mul_div_cancel₀ _ two_ne_zero])
    (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _)).trans ?_
  refine (hCcov.anti hsub).externalCoveringNumber_le_encard.trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard C]
  exact Nat.cast_le.mpr hCcard

/-- Finiteness of the covering number of `restrictBox R '' networkClass L p s F` when `1 ≤ L`. -/
theorem coveringNumber_restrictBox_networkClass_ne_top {L : ℕ} {p : Fin (L + 2) → ℕ}
    {s : ℕ} {F R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (restrictBox R '' networkClass L p s F) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (coveringNumber_restrictBox_networkClass_le hL hR hε)

/-- **Covering-number bound for `totalNetworkClass` on the unit cube `[0, 1]^{p₀}`**. -/
theorem coveringNumber_restrictUnitCube_totalNetworkClass_le {L : ℕ} {p : Fin (L + 2) → ℕ}
    {s : ℕ} {F : ℝ} {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (restrictUnitCube '' totalNetworkClass L p s F) ≤
      (((totalParamCount L p).choose (min s (totalParamCount L p)) *
        (Nat.ceil (2 * paramSensConst L p 1 / (ε : ℝ))) ^
          (min s (totalParamCount L p)) : ℕ) : ℕ∞) := by
  classical
  obtain ⟨C, hCcov, hCcard⟩ :=
    exists_finset_half_cover_restrictBox_totalNetworkClass (L := L) (p := p) (s := s) (F := F)
      zero_le_one hε
  let Cu := C.image (unitCubeRestrictOfBox (d := p 0) (m := p (Fin.last (L + 1))))
  have hCu_cov : Metric.IsCover (ε / 2)
      (restrictUnitCube '' totalNetworkClass L p s F) (Cu : Set _) := by
    have himg : unitCubeRestrictOfBox '' (restrictBox 1 '' totalNetworkClass L p s F) =
        restrictUnitCube '' totalNetworkClass L p s F := by
      rw [← Set.image_comp]
      rfl
    rw [← himg]
    have hcov := hCcov.image_lipschitz (lipschitzWith_unitCubeRestrictOfBox _ _)
    simpa [Cu, Finset.coe_image] using hcov
  refine (le_of_eq_of_le (by rw [mul_div_cancel₀ _ two_ne_zero])
    (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _)).trans ?_
  refine hCu_cov.externalCoveringNumber_le_encard.trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard Cu]
  exact Nat.cast_le.mpr (Finset.card_image_le.trans hCcard)

/-- Finiteness of the covering number of `restrictUnitCube '' totalNetworkClass L p s F`. -/
theorem coveringNumber_restrictUnitCube_totalNetworkClass_ne_top {L : ℕ}
    {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ} {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (restrictUnitCube '' totalNetworkClass L p s F) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (coveringNumber_restrictUnitCube_totalNetworkClass_le hε)

/-- **Covering-number bound for `networkClass` on the unit cube `[0, 1]^{p₀}`** when `1 ≤ L`. -/
theorem coveringNumber_restrictUnitCube_networkClass_le {L : ℕ} {p : Fin (L + 2) → ℕ}
    {s : ℕ} {F : ℝ} (hL : 1 ≤ L) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (restrictUnitCube '' networkClass L p s F) ≤
      (((totalParamCount L p).choose (min ((p 0 + 1) * s) (totalParamCount L p)) *
        (Nat.ceil (2 * paramSensConst L p 1 / (ε : ℝ))) ^
          (min ((p 0 + 1) * s) (totalParamCount L p)) : ℕ) : ℕ∞) := by
  classical
  obtain ⟨C, hCcov, hCcard⟩ :=
    exists_finset_half_cover_restrictBox_totalNetworkClass (L := L) (p := p)
      (s := (p 0 + 1) * s) (F := F) zero_le_one hε
  let Cu := C.image (unitCubeRestrictOfBox (d := p 0) (m := p (Fin.last (L + 1))))
  have hsub : restrictUnitCube '' networkClass L p s F ⊆
      restrictUnitCube '' totalNetworkClass L p ((p 0 + 1) * s) F :=
    Set.image_mono (networkClass_subset_totalNetworkClass hL)
  have hCu_cov : Metric.IsCover (ε / 2)
      (restrictUnitCube '' totalNetworkClass L p ((p 0 + 1) * s) F) (Cu : Set _) := by
    have himg : unitCubeRestrictOfBox ''
          (restrictBox 1 '' totalNetworkClass L p ((p 0 + 1) * s) F) =
        restrictUnitCube '' totalNetworkClass L p ((p 0 + 1) * s) F := by
      rw [← Set.image_comp]
      rfl
    rw [← himg]
    have hcov := hCcov.image_lipschitz (lipschitzWith_unitCubeRestrictOfBox _ _)
    simpa [Cu, Finset.coe_image] using hcov
  refine (le_of_eq_of_le (by rw [mul_div_cancel₀ _ two_ne_zero])
    (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _)).trans ?_
  refine (hCu_cov.anti hsub).externalCoveringNumber_le_encard.trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard Cu]
  exact Nat.cast_le.mpr (Finset.card_image_le.trans hCcard)

/-- Finiteness of the covering number of `restrictUnitCube '' networkClass L p s F` when `1 ≤ L`. -/
theorem coveringNumber_restrictUnitCube_networkClass_ne_top {L : ℕ} {p : Fin (L + 2) → ℕ}
    {s : ℕ} {F : ℝ} (hL : 1 ≤ L) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (restrictUnitCube '' networkClass L p s F) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (coveringNumber_restrictUnitCube_networkClass_le hL hε)

private lemma log_covering_combinatorial_le {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {R : ℝ}
    (hR : 0 ≤ R) {ε : ℝ≥0} (hε : 0 < ε) (hε1 : (ε : ℝ) ≤ 1) {N : ℕ∞}
    (hN : N ≤ (((totalParamCount L p).choose (min s (totalParamCount L p)) *
        (Nat.ceil (2 * paramSensConst L p R / (ε : ℝ))) ^
          (min s (totalParamCount L p)) : ℕ) : ℕ∞)) :
    Real.log (N.toNat : ℝ) ≤
      (s : ℝ) *
        (Real.log 4 + 2 * Real.log ((L : ℝ) + 1) + Real.log (R + (L : ℝ) + 1) +
          2 * ∑ l : Fin (L + 2), Real.log ((p l : ℝ) + 1) + Real.log (ε : ℝ)⁻¹) := by
  set V := totalParamCount L p
  set s' := min s V
  set P : ℝ := ∏ l : Fin (L + 2), ((p l : ℝ) + 1)
  set Q : ℝ := 4 * ((L : ℝ) + 1) ^ 2 * (R + (L : ℝ) + 1) * P ^ 2 * (ε : ℝ)⁻¹
  have hne : N ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hN
  have hN_nat : N.toNat ≤ V.choose s' * (Nat.ceil (2 * paramSensConst L p R / (ε : ℝ))) ^ s' := by
    exact_mod_cast (ENat.natCast_toNat hne).symm ▸ hN
  have hP1 : 1 ≤ P :=
    one_le_prod_real _ _ fun l _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) (p l)]
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have hεpos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hεinv1 : 1 ≤ (ε : ℝ)⁻¹ := (one_le_inv₀ hεpos).mpr hε1
  have hQ4 : 4 ≤ Q := by
    have hL1 : 1 ≤ ((L : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
    have hR1 : 1 ≤ R + (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
    have hmul : 1 ≤ ((L : ℝ) + 1) ^ 2 * (R + (L : ℝ) + 1) * P ^ 2 * (ε : ℝ)⁻¹ :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL1 hR1) hP2) hεinv1
    calc (4 : ℝ) = 4 * 1 := by ring
      _ ≤ 4 * (((L : ℝ) + 1) ^ 2 * (R + (L : ℝ) + 1) * P ^ 2 * (ε : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = Q := by ring
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hV_real : (V : ℝ) ≤ ((L : ℝ) + 1) * P := by
    have hnat : (V : ℝ) ≤ (((L + 1) * ∏ l : Fin (L + 2), (p l + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (totalParamCount_le L p)
    simpa [P] using hnat
  have hceil_le : (Nat.ceil (2 * paramSensConst L p R / (ε : ℝ)) : ℝ) ≤
      4 * ((L : ℝ) + 1) * (R + (L : ℝ) + 1) * P * (ε : ℝ)⁻¹ := by
    set x := 2 * paramSensConst L p R / (ε : ℝ)
    have hx1 : 1 ≤ x := by
      have hs1 : 1 ≤ paramSensConst L p R := one_le_paramSensConst hR
      calc (1 : ℝ) ≤ 2 * 1 * 1 := by norm_num
        _ ≤ 2 * paramSensConst L p R * (ε : ℝ)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by norm_num)) hεinv1 zero_le_one
              (by positivity)
        _ = x := by simp [x, div_eq_mul_inv]
    have hx_ceil : (Nat.ceil x : ℝ) ≤ 2 * x := by
      have hlt := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le
      linarith
    have hsens := paramSensConst_le hR (p := p)
    calc (Nat.ceil x : ℝ) ≤ 2 * x := hx_ceil
      _ = 4 * paramSensConst L p R * (ε : ℝ)⁻¹ := by simp [x, div_eq_mul_inv]; ring
      _ ≤ 4 * (((L : ℝ) + 1) * (R + (L : ℝ) + 1) * P) * (ε : ℝ)⁻¹ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsens (by norm_num)) (by positivity)
      _ = 4 * ((L : ℝ) + 1) * (R + (L : ℝ) + 1) * P * (ε : ℝ)⁻¹ := by ring
  have hbase : (V : ℝ) * (Nat.ceil (2 * paramSensConst L p R / (ε : ℝ)) : ℝ) ≤ Q := by
    have hmul : (V : ℝ) * (Nat.ceil (2 * paramSensConst L p R / (ε : ℝ)) : ℝ) ≤
        (((L : ℝ) + 1) * P) * (4 * ((L : ℝ) + 1) * (R + (L : ℝ) + 1) * P * (ε : ℝ)⁻¹) :=
      mul_le_mul hV_real hceil_le (Nat.cast_nonneg _) (by positivity)
    exact hmul.trans_eq (by simp [Q]; ring)
  have hN_real : (N.toNat : ℝ) ≤ Q ^ s := by
    have hch : (V.choose s' : ℝ) ≤ (V : ℝ) ^ s' := by
      exact_mod_cast Nat.choose_le_pow V s'
    calc (N.toNat : ℝ)
        ≤ (V.choose s' : ℝ) * (Nat.ceil (2 * paramSensConst L p R / (ε : ℝ)) : ℝ) ^ s' := by
          exact_mod_cast hN_nat
      _ ≤ (V : ℝ) ^ s' * (Nat.ceil (2 * paramSensConst L p R / (ε : ℝ)) : ℝ) ^ s' :=
          mul_le_mul_of_nonneg_right hch (by positivity)
      _ = ((V : ℝ) * (Nat.ceil (2 * paramSensConst L p R / (ε : ℝ)) : ℝ)) ^ s' :=
          (mul_pow _ _ _).symm
      _ ≤ Q ^ s' := pow_le_pow_left₀ (by positivity) hbase s'
      _ ≤ Q ^ s := pow_le_pow_right₀ hQ1 (min_le_left _ _)
  have hlogQ_eq : Real.log Q =
      Real.log 4 + 2 * Real.log ((L : ℝ) + 1) + Real.log (R + (L : ℝ) + 1) +
        2 * ∑ l : Fin (L + 2), Real.log ((p l : ℝ) + 1) + Real.log (ε : ℝ)⁻¹ := by
    have hRLpos : (0 : ℝ) < R + (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have hP_log : Real.log P = ∑ l : Fin (L + 2), Real.log ((p l : ℝ) + 1) :=
      Real.log_prod fun l _ ↦ by positivity
    have h1 : Real.log Q = Real.log (4 * ((L : ℝ) + 1) ^ 2 * (R + (L : ℝ) + 1) * P ^ 2) +
        Real.log (ε : ℝ)⁻¹ := by
      rw [← Real.log_mul (by positivity) (inv_ne_zero hεpos.ne')]
    have h2 : Real.log (4 * ((L : ℝ) + 1) ^ 2 * (R + (L : ℝ) + 1) * P ^ 2) =
        Real.log (4 * ((L : ℝ) + 1) ^ 2 * (R + (L : ℝ) + 1)) + Real.log (P ^ 2) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
    have h3 : Real.log (4 * ((L : ℝ) + 1) ^ 2 * (R + (L : ℝ) + 1)) =
        Real.log (4 * ((L : ℝ) + 1) ^ 2) + Real.log (R + (L : ℝ) + 1) := by
      rw [← Real.log_mul (by positivity) hRLpos.ne']
    have h4 : Real.log (4 * ((L : ℝ) + 1) ^ 2) = Real.log 4 + Real.log (((L : ℝ) + 1) ^ 2) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
    rw [h1, h2, h3, h4, Real.log_pow, Real.log_pow, hP_log]
    ring
  rw [← hlogQ_eq]
  by_cases hN0 : N.toNat = 0
  · simp only [hN0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hQ1)
  · have hNpos : (0 : ℝ) < (N.toNat : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    calc Real.log (N.toNat : ℝ) ≤ Real.log (Q ^ s) := Real.log_le_log hNpos hN_real
      _ = (s : ℝ) * Real.log Q := Real.log_pow Q s

private lemma log_unit_radius_coeff_le (L : ℕ) (p : Fin (L + 2) → ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hR1 : R ≤ 1) (ε : ℝ) :
    Real.log 4 + 2 * Real.log ((L : ℝ) + 1) + Real.log (R + (L : ℝ) + 1) +
        2 * ∑ l : Fin (L + 2), Real.log ((p l : ℝ) + 1) + Real.log ε⁻¹ ≤
      Real.log 8 + 3 * Real.log ((L : ℝ) + 1) +
        2 * ∑ l : Fin (L + 2), Real.log ((p l : ℝ) + 1) + Real.log ε⁻¹ := by
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hRLpos : (0 : ℝ) < R + (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hRL : Real.log (R + (L : ℝ) + 1) ≤ Real.log 2 + Real.log ((L : ℝ) + 1) := by
    calc Real.log (R + (L : ℝ) + 1)
        ≤ Real.log (2 * ((L : ℝ) + 1)) := Real.log_le_log hRLpos (by linarith)
      _ = Real.log 2 + Real.log ((L : ℝ) + 1) := Real.log_mul (by norm_num) hLpos.ne'
  have h8 : Real.log (4 : ℝ) + Real.log 2 = Real.log 8 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- **Logarithmic metric-entropy bound for `totalNetworkClass` on `boxSet (p 0) R`**
(`0 ≤ R`, `0 < ε ≤ 1`). -/
theorem log_coveringNumber_restrictBox_totalNetworkClass_le {L : ℕ} {p : Fin (L + 2) → ℕ}
    {s : ℕ} {F R : ℝ} (hR : 0 ≤ R) {ε : ℝ≥0} (hε : 0 < ε) (hε1 : (ε : ℝ) ≤ 1) :
    Real.log
        ((Metric.coveringNumber ε (restrictBox R '' totalNetworkClass L p s F)).toNat : ℝ) ≤
      (s : ℝ) *
        (Real.log 4 + 2 * Real.log ((L : ℝ) + 1) + Real.log (R + (L : ℝ) + 1) +
          2 * ∑ l : Fin (L + 2), Real.log ((p l : ℝ) + 1) + Real.log (ε : ℝ)⁻¹) :=
  log_covering_combinatorial_le hR hε hε1 (coveringNumber_restrictBox_totalNetworkClass_le hR hε)

/-- **Unit-scale logarithmic metric-entropy bound (Schmidt-Hieber Lemma 5)** for
`totalNetworkClass` on `boxSet (p 0) R` whenever `0 ≤ R ≤ 1` and `0 < ε ≤ 1`. -/
theorem log_coveringNumber_restrictBox_totalNetworkClass_unit_le {L : ℕ} {p : Fin (L + 2) → ℕ}
    {s : ℕ} {F R : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1) {ε : ℝ≥0} (hε : 0 < ε) (hε1 : (ε : ℝ) ≤ 1) :
    Real.log
        ((Metric.coveringNumber ε (restrictBox R '' totalNetworkClass L p s F)).toNat : ℝ) ≤
      (s : ℝ) *
        (Real.log 8 + 3 * Real.log ((L : ℝ) + 1) +
          2 * ∑ l : Fin (L + 2), Real.log ((p l : ℝ) + 1) + Real.log (ε : ℝ)⁻¹) :=
  (log_coveringNumber_restrictBox_totalNetworkClass_le hR hε hε1).trans
    (mul_le_mul_of_nonneg_left (log_unit_radius_coeff_le L p hR hR1 _) (Nat.cast_nonneg _))

/-- **Logarithmic metric-entropy bound on the unit cube `[0, 1]^{p₀}`** for `totalNetworkClass`
(`0 < ε ≤ 1`). -/
theorem log_coveringNumber_restrictUnitCube_totalNetworkClass_le {L : ℕ}
    {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ} {ε : ℝ≥0} (hε : 0 < ε) (hε1 : (ε : ℝ) ≤ 1) :
    Real.log
        ((Metric.coveringNumber ε (restrictUnitCube '' totalNetworkClass L p s F)).toNat : ℝ) ≤
      (s : ℝ) *
        (Real.log 8 + 3 * Real.log ((L : ℝ) + 1) +
          2 * ∑ l : Fin (L + 2), Real.log ((p l : ℝ) + 1) + Real.log (ε : ℝ)⁻¹) :=
  (log_covering_combinatorial_le zero_le_one hε hε1
    (coveringNumber_restrictUnitCube_totalNetworkClass_le hε)).trans
    (mul_le_mul_of_nonneg_left (log_unit_radius_coeff_le L p zero_le_one le_rfl _)
      (Nat.cast_nonneg _))

/-- **Logarithmic metric-entropy bound for `networkClass` on `boxSet (p 0) R`** (`1 ≤ L`,
`0 ≤ R`, `0 < ε ≤ 1`). -/
theorem log_coveringNumber_restrictBox_networkClass_le {L : ℕ} {p : Fin (L + 2) → ℕ}
    {s : ℕ} {F R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R) {ε : ℝ≥0} (hε : 0 < ε) (hε1 : (ε : ℝ) ≤ 1) :
    Real.log ((Metric.coveringNumber ε (restrictBox R '' networkClass L p s F)).toNat : ℝ) ≤
      (((p 0 + 1) * s : ℕ) : ℝ) *
        (Real.log 4 + 2 * Real.log ((L : ℝ) + 1) + Real.log (R + (L : ℝ) + 1) +
          2 * ∑ l : Fin (L + 2), Real.log ((p l : ℝ) + 1) + Real.log (ε : ℝ)⁻¹) :=
  log_covering_combinatorial_le hR hε hε1 (coveringNumber_restrictBox_networkClass_le hL hR hε)

/-- **Unit-scale logarithmic metric-entropy bound for `networkClass` on `boxSet (p 0) R`**
(`1 ≤ L`, `0 ≤ R ≤ 1`, `0 < ε ≤ 1`). -/
theorem log_coveringNumber_restrictBox_networkClass_unit_le {L : ℕ} {p : Fin (L + 2) → ℕ}
    {s : ℕ} {F R : ℝ} (hL : 1 ≤ L) (hR : 0 ≤ R) (hR1 : R ≤ 1) {ε : ℝ≥0} (hε : 0 < ε)
    (hε1 : (ε : ℝ) ≤ 1) :
    Real.log ((Metric.coveringNumber ε (restrictBox R '' networkClass L p s F)).toNat : ℝ) ≤
      (((p 0 + 1) * s : ℕ) : ℝ) *
        (Real.log 8 + 3 * Real.log ((L : ℝ) + 1) +
          2 * ∑ l : Fin (L + 2), Real.log ((p l : ℝ) + 1) + Real.log (ε : ℝ)⁻¹) :=
  (log_coveringNumber_restrictBox_networkClass_le hL hR hε hε1).trans
    (mul_le_mul_of_nonneg_left (log_unit_radius_coeff_le L p hR hR1 _) (Nat.cast_nonneg _))

/-- **Logarithmic metric-entropy bound on the unit cube `[0, 1]^{p₀}`** for `networkClass`
(`1 ≤ L`, `0 < ε ≤ 1`). -/
theorem log_coveringNumber_restrictUnitCube_networkClass_le {L : ℕ} {p : Fin (L + 2) → ℕ}
    {s : ℕ} {F : ℝ} (hL : 1 ≤ L) {ε : ℝ≥0} (hε : 0 < ε) (hε1 : (ε : ℝ) ≤ 1) :
    Real.log ((Metric.coveringNumber ε (restrictUnitCube '' networkClass L p s F)).toNat : ℝ) ≤
      (((p 0 + 1) * s : ℕ) : ℝ) *
        (Real.log 8 + 3 * Real.log ((L : ℝ) + 1) +
          2 * ∑ l : Fin (L + 2), Real.log ((p l : ℝ) + 1) + Real.log (ε : ℝ)⁻¹) :=
  (log_covering_combinatorial_le zero_le_one hε hε1
    (coveringNumber_restrictUnitCube_networkClass_le hL hε)).trans
    (mul_le_mul_of_nonneg_left (log_unit_radius_coeff_le L p zero_le_one le_rfl _)
      (Nat.cast_nonneg _))

end CoveringEntropy

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

private def clipWitnessArch : Fin 3 → ℕ :=
  fun i ↦ if i.val = 1 then 2 else 1

private def clipWitnessParams : Params 1 clipWitnessArch where
  weights j :=
    match j with
    | ⟨0, _⟩ => Matrix.of fun _ _ ↦ 1
    | ⟨1, _⟩ => Matrix.of fun _ k ↦ if k.val = 0 then 1 else -1
  shifts _ k := if k.val = 0 then 0 else 1

private lemma eval_clipWitness (z : Fin (clipWitnessArch 0) → ℝ)
    (k : Fin (clipWitnessArch 0)) (i : Fin (clipWitnessArch (Fin.last 2))) :
    eval clipWitnessParams z i = Real.relu (z k) - Real.relu (z k - 1) := by
  rw [eval_def]
  change layerEval clipWitnessParams (0 : Fin 1).succ z i = _
  rw [layerEval_succ]
  have hzero : layerEval clipWitnessParams (0 : Fin 1).castSucc z =
      (clipWitnessParams.weights (0 : Fin 2)).mulVec z := by
    change layerEval clipWitnessParams (0 : Fin 2) z = _
    exact layerEval_zero clipWitnessParams z
  rw [hzero, Matrix.mulVec_apply_eq_sum]
  have hmul : ∀ r : Fin (clipWitnessArch (0 : Fin 2).succ),
      ((clipWitnessParams.weights (0 : Fin 2)).mulVec z) r = z k := fun r ↦ by
    rw [Matrix.mulVec_apply_eq_sum]
    have huniq : ∀ a b : Fin (clipWitnessArch (0 : Fin 2).castSucc), a = b := fun a b ↦
      Fin.ext (by
        have ha := a.isLt
        have hb := b.isLt
        simp [clipWitnessArch] at ha hb
        omega)
    have hk : clipWitnessArch (0 : Fin 2).castSucc = clipWitnessArch 0 := rfl
    rw [Finset.sum_eq_single (Fin.cast hk.symm k)
      (fun a _ ha ↦ absurd (huniq a _) ha)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [clipWitnessParams]
  have hsum2 : ∀ f : Fin (clipWitnessArch (0 : Fin 1).succ.castSucc) → ℝ,
      ∑ j, f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
    intro f
    have hfin : (Finset.univ : Finset (Fin (clipWitnessArch (0 : Fin 1).succ.castSucc))) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
      have hj := j.isLt
      simp [clipWitnessArch] at hj
      omega
    rw [hfin, Finset.sum_pair (by decide)]
  rw [hsum2]
  simp only [reluVec_apply]
  rw [hmul ⟨0, by decide⟩, hmul ⟨1, by decide⟩]
  simp [clipWitnessParams]
  ring

private lemma isWeightBounded_clipWitness : IsWeightBounded clipWitnessParams 1 := by
  refine ⟨fun j i k ↦ ?_, fun j i ↦ ?_⟩
  · fin_cases j
    · simp [clipWitnessParams]
    · simp [clipWitnessParams]; split_ifs <;> norm_num
  · fin_cases j
    simp [clipWitnessParams]; split_ifs <;> norm_num

private lemma abs_eval_clipWitness_le_one (z : Fin (clipWitnessArch 0) → ℝ)
    (i : Fin (clipWitnessArch (Fin.last 2))) :
    |eval clipWitnessParams z i| ≤ 1 := by
  let k : Fin (clipWitnessArch 0) := ⟨0, by decide⟩
  rw [eval_clipWitness z k i, Real.relu_def, Real.relu_def]
  have hlo : 0 ≤ max 0 (z k) - max 0 (z k - 1) := by
    have h1 : z k - 1 ≤ z k := by linarith
    exact sub_nonneg.mpr (max_le_max_left 0 h1)
  have hhi : max 0 (z k) - max 0 (z k - 1) ≤ 1 := by
    have h1 : max 0 (z k) ≤ max 0 (z k - 1) + 1 :=
      max_le (by linarith [le_max_left 0 (z k - 1)]) (by linarith [le_max_right 0 (z k - 1)])
    linarith
  exact abs_le.mpr ⟨by linarith, hhi⟩

private lemma hiddenSparsity_clipWitness_le : hiddenSparsity clipWitnessParams ≤ 3 := by
  rw [hiddenSparsity_def, Fin.sum_univ_one]
  have hm1 : matrixSparsity (clipWitnessParams.weights (0 : Fin 1).succ) ≤ 2 :=
    (matrixSparsity_le _).trans (by decide)
  have hv0 : vecSparsity (clipWitnessParams.shifts 0) = 1 := by
    rw [vecSparsity_def]
    have hs : {i : Fin (clipWitnessArch (0 : Fin 1).succ.castSucc) |
        clipWitnessParams.shifts 0 i ≠ 0} = {⟨1, by decide⟩} := by
      ext i
      have hi := i.isLt
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]
      dsimp [clipWitnessParams]
      dsimp [clipWitnessArch] at hi
      split_ifs with h0
      · simp [h0]
      · simp; omega
    rw [hs, Set.ncard_singleton]
  omega

private lemma clipWitness_mem_totalNetworkClass :
    eval clipWitnessParams ∈ totalNetworkClass 1 clipWitnessArch 5 1 := by
  refine ⟨clipWitnessParams, rfl, isWeightBounded_clipWitness, ?_, abs_eval_clipWitness_le_one⟩
  rw [totalSparsity_def]
  have hm0 : matrixSparsity (clipWitnessParams.weights 0) ≤ 2 :=
    (matrixSparsity_le _).trans (by decide)
  have hhid := hiddenSparsity_clipWitness_le
  omega

private lemma clipWitness_mem_networkClass :
    eval clipWitnessParams ∈ networkClass 1 clipWitnessArch 3 1 :=
  ⟨clipWitnessParams, rfl, isWeightBounded_clipWitness, hiddenSparsity_clipWitness_le,
    abs_eval_clipWitness_le_one⟩

private lemma one_lt_coveringNumber_of_edist_gt_two_mul {X : Type*} [PseudoEMetricSpace X]
    {A : Set X} {ε : ℝ≥0} {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hxy : 2 * (ε : ℝ≥0∞) < edist x y) :
    1 < Metric.coveringNumber ε A := by
  by_contra hle
  rw [not_lt] at hle
  have hne : Metric.coveringNumber ε A ≠ ⊤ :=
    ne_top_of_le_ne_top ENat.one_ne_top hle
  obtain ⟨C, _, _, hCcov, hCcard⟩ := Metric.exists_set_encard_eq_coveringNumber hne
  have hC_ne : C.Nonempty := hCcov.nonempty ⟨x, hx⟩
  have hC_one : C.encard = 1 := by
    have hpos : 0 < C.encard := Set.encard_pos.mpr hC_ne
    have hle1 : C.encard ≤ 1 := hCcard ▸ hle
    exact le_antisymm hle1 (Order.one_le_iff_pos.mpr hpos)
  obtain ⟨c, hCeq⟩ := Set.encard_eq_one.mp hC_one
  subst hCeq
  obtain ⟨cx, hcx, hdx⟩ := hCcov hx
  obtain ⟨cy, hcy, hdy⟩ := hCcov hy
  rw [Set.mem_singleton_iff] at hcx hcy
  rw [hcx] at hdx
  rw [hcy] at hdy
  have htri : edist x y ≤ 2 * (ε : ℝ≥0∞) := by
    calc edist x y ≤ edist x c + edist c y := edist_triangle x c y
      _ = edist x c + edist y c := by rw [edist_comm c y]
      _ ≤ (ε : ℝ≥0∞) + (ε : ℝ≥0∞) := add_le_add hdx hdy
      _ = 2 * (ε : ℝ≥0∞) := (two_mul _).symm
  exact not_le_of_gt hxy htri

/-- **Non-vacuity witness**: on depth `1` and architecture `(1, 2, 1)`, the `1 / 4`-covering
number of `restrictBox 1 '' totalNetworkClass 1 p 5 1` is strictly greater than `1` and finite. -/
theorem one_lt_coveringNumber_restrictBox_totalNetworkClass_witness :
    let p : Fin 3 → ℕ := fun i ↦ if i.val = 1 then 2 else 1
    1 < Metric.coveringNumber (1 / 4 : ℝ≥0) (restrictBox 1 '' totalNetworkClass 1 p 5 1) ∧
      Metric.coveringNumber (1 / 4 : ℝ≥0) (restrictBox 1 '' totalNetworkClass 1 p 5 1) ≠ ⊤ := by
  change 1 < Metric.coveringNumber (1 / 4 : ℝ≥0)
      (restrictBox 1 '' totalNetworkClass 1 clipWitnessArch 5 1) ∧
    Metric.coveringNumber (1 / 4 : ℝ≥0)
      (restrictBox 1 '' totalNetworkClass 1 clipWitnessArch 5 1) ≠ ⊤
  refine ⟨?_, coveringNumber_restrictBox_totalNetworkClass_ne_top zero_le_one (by norm_num)⟩
  have h0 : (0 : (Fin (clipWitnessArch 0) → ℝ) → (Fin (clipWitnessArch (Fin.last 2)) → ℝ)) ∈
      totalNetworkClass 1 clipWitnessArch 5 1 :=
    zero_mem_totalNetworkClass zero_le_one
  let z1 : Fin (clipWitnessArch 0) → ℝ := fun _ ↦ 1
  have hz : z1 ∈ boxSet (clipWitnessArch 0) 1 :=
    mem_boxSet_iff_abs.mpr fun _ ↦ by norm_num [z1]
  let k0 : Fin (clipWitnessArch 0) := ⟨0, by decide⟩
  let i0 : Fin (clipWitnessArch (Fin.last 2)) := ⟨0, by decide⟩
  have hgt : 2 * ((1 / 4 : ℝ≥0) : ℝ≥0∞) <
      edist (restrictBox 1 (eval clipWitnessParams)) (restrictBox 1 0) := by
    have hpt : edist (UniformFun.toFun (restrictBox 1 (eval clipWitnessParams)) ⟨z1, hz⟩)
        (UniformFun.toFun (restrictBox 1 0) ⟨z1, hz⟩) ≤
        edist (restrictBox 1 (eval clipWitnessParams)) (restrictBox 1 0) :=
      UniformFun.edist_eval_le
    have hed0 : (1 : ℝ≥0∞) ≤
        edist ((UniformFun.toFun (restrictBox 1 (eval clipWitnessParams)) ⟨z1, hz⟩) i0)
          ((UniformFun.toFun (restrictBox 1 0) ⟨z1, hz⟩) i0) := by
      rw [restrictBox_toFun, restrictBox_toFun, eval_clipWitness z1 k0 i0,
        edist_dist, Real.dist_eq]
      simp only [Pi.zero_apply]
      have hval : |Real.relu (z1 k0) - Real.relu (z1 k0 - 1) - 0| = 1 := by
        simp [z1, Real.relu_def]
      rw [hval, ENNReal.ofReal_one]
    have hed1 := hed0.trans (edist_le_pi_edist _ _ i0)
    have hhalf : 2 * ((1 / 4 : ℝ≥0) : ℝ≥0∞) < ((1 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
      exact ENNReal.coe_lt_coe.mpr (by norm_num)
    exact lt_of_lt_of_le (by simpa using hhalf) (hed1.trans hpt)
  exact one_lt_coveringNumber_of_edist_gt_two_mul
    ⟨eval clipWitnessParams, clipWitness_mem_totalNetworkClass, rfl⟩ ⟨0, h0, rfl⟩ hgt

/-- **Unit-cube non-vacuity witness**: on depth `1` and architecture `(1, 2, 1)`, the
`1 / 4`-covering number of `restrictUnitCube '' networkClass 1 p 3 1` is strictly greater than `1`
and finite. -/
theorem one_lt_coveringNumber_restrictUnitCube_networkClass_witness :
    let p : Fin 3 → ℕ := fun i ↦ if i.val = 1 then 2 else 1
    1 < Metric.coveringNumber (1 / 4 : ℝ≥0) (restrictUnitCube '' networkClass 1 p 3 1) ∧
      Metric.coveringNumber (1 / 4 : ℝ≥0) (restrictUnitCube '' networkClass 1 p 3 1) ≠ ⊤ := by
  change 1 < Metric.coveringNumber (1 / 4 : ℝ≥0)
      (restrictUnitCube '' networkClass 1 clipWitnessArch 3 1) ∧
    Metric.coveringNumber (1 / 4 : ℝ≥0)
      (restrictUnitCube '' networkClass 1 clipWitnessArch 3 1) ≠ ⊤
  refine ⟨?_, coveringNumber_restrictUnitCube_networkClass_ne_top le_rfl (by norm_num)⟩
  have h0 : (0 : (Fin (clipWitnessArch 0) → ℝ) → (Fin (clipWitnessArch (Fin.last 2)) → ℝ)) ∈
      networkClass 1 clipWitnessArch 3 1 :=
    zero_mem_networkClass zero_le_one
  let z1 : Fin (clipWitnessArch 0) → ℝ := fun _ ↦ 1
  have hz : z1 ∈ unitCubeSet (clipWitnessArch 0) :=
    mem_unitCubeSet.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩
  let k0 : Fin (clipWitnessArch 0) := ⟨0, by decide⟩
  let i0 : Fin (clipWitnessArch (Fin.last 2)) := ⟨0, by decide⟩
  have hgt : 2 * ((1 / 4 : ℝ≥0) : ℝ≥0∞) <
      edist (restrictUnitCube (eval clipWitnessParams)) (restrictUnitCube 0) := by
    have hpt : edist (UniformFun.toFun (restrictUnitCube (eval clipWitnessParams)) ⟨z1, hz⟩)
        (UniformFun.toFun (restrictUnitCube 0) ⟨z1, hz⟩) ≤
        edist (restrictUnitCube (eval clipWitnessParams)) (restrictUnitCube 0) :=
      UniformFun.edist_eval_le
    have hed0 : (1 : ℝ≥0∞) ≤
        edist ((UniformFun.toFun (restrictUnitCube (eval clipWitnessParams)) ⟨z1, hz⟩) i0)
          ((UniformFun.toFun (restrictUnitCube 0) ⟨z1, hz⟩) i0) := by
      rw [restrictUnitCube_toFun, restrictUnitCube_toFun,
        eval_clipWitness z1 k0 i0, edist_dist, Real.dist_eq]
      simp only [Pi.zero_apply]
      have hval : |Real.relu (z1 k0) - Real.relu (z1 k0 - 1) - 0| = 1 := by
        simp [z1, Real.relu_def]
      rw [hval, ENNReal.ofReal_one]
    have hed1 := hed0.trans (edist_le_pi_edist _ _ i0)
    have hhalf : 2 * ((1 / 4 : ℝ≥0) : ℝ≥0∞) < ((1 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
      exact ENNReal.coe_lt_coe.mpr (by norm_num)
    exact lt_of_lt_of_le (by simpa using hhalf) (hed1.trans hpt)
  exact one_lt_coveringNumber_of_edist_gt_two_mul
    ⟨eval clipWitnessParams, clipWitness_mem_networkClass, rfl⟩ ⟨0, h0, rfl⟩ hgt

end Witnesses

end ReluNetwork

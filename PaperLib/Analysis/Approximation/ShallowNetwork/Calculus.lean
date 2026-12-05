module

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Calculus.ContinuousMap.Local

/-!
# Parameter-Space Calculus and $L^2([0, 1]^d)$ Operator Regularity

Develops the Euclidean inner-product structure on shallow network parameter spaces and the
parameter-space calculus and $L^2([0, 1]^d)$ evaluation-operator regularity:

1. **Unit cube and $L^2([0, 1]^d)$ network embedding (`unitCube`, `unitCubeVolume`, `evalL2`)**:
   compactness and unit Lebesgue measure of `unitCube d`, separability of
   `Lp ℝ 2 (unitCubeVolume d)`, continuous-map embedding `unitCubeToLp`, ridge-atom and network
   embeddings `ridgeAtomL2` and `evalL2`, algebraic rules, and $L^2$ bounds.
2. **Euclidean inner-product structure on `Params d N`**: vector-space, `NormedAddCommGroup`,
   `InnerProductSpace ℝ`, and `FiniteDimensional ℝ` instances on `Params d N`, isometric
   equivalence `Params.toEuclidean`, coordinate continuous linear maps, and the canonical
   orthonormal basis `Params.basis` (`basisWeight`, `basisDir`, `basisBias`).
3. **Parameter-space differentiability and exact derivatives (`ContDiff ℝ 2`, Fréchet
   derivatives)**: `ContDiff` regularity and exact first and second Fréchet derivatives of
   `P ↦ eval σ P x` with all three first partial derivative blocks and all six second partial
   derivative blocks; `ContDiff ℝ 2` regularity of the Hilbert-space map
   `evalL2 σ hσ : Params d N → Lp ℝ 2 (unitCubeVolume d)` for $C^2$ activations, local
   Lipschitz continuity of `fderiv ℝ (evalL2 σ hσ)`, and a.e. identification of its directional
   and basis derivatives with explicit $L^2$ partial derivatives.

## Main declarations

* `ShallowNetwork.unitCube`, `ShallowNetwork.openUnitCube`, `ShallowNetwork.unitCubeVolume`,
  `ShallowNetwork.isCompact_unitCube`, `ShallowNetwork.volume_unitCube`,
  `ShallowNetwork.separableSpace_lp_unitCubeVolume`, `ShallowNetwork.unitCubeToLp`,
  `ShallowNetwork.ridgeAtomL2`, `ShallowNetwork.evalL2`, `ShallowNetwork.evalL2_ae`,
  `ShallowNetwork.evalL2_add_weights`, `ShallowNetwork.evalL2_smul_weights`,
  `ShallowNetwork.norm_evalL2_le_of_bound`.
* `ShallowNetwork.Params.toEuclidean`, `ShallowNetwork.Params.inner_eq`,
  `ShallowNetwork.Params.norm_sq_eq`, `ShallowNetwork.Params.basisWeight`,
  `ShallowNetwork.Params.basisDir`, `ShallowNetwork.Params.basisBias`,
  `ShallowNetwork.Params.basis`.
* `ShallowNetwork.evalFirstFDerivCLM`, `ShallowNetwork.hasFDerivAt_eval_params`,
  `ShallowNetwork.contDiff_eval_params`, `ShallowNetwork.evalSecondFDerivCLM`,
  `ShallowNetwork.hasFDerivAt_fderiv_eval_params`, `ShallowNetwork.iteratedFDeriv_two_eval_params`,
  `ShallowNetwork.contDiff_evalL2`, `ShallowNetwork.locallyLipschitz_fderiv_evalL2`,
  `ShallowNetwork.hasFDerivAt_evalL2`, `ShallowNetwork.partialWeightL2`,
  `ShallowNetwork.partialDirL2`, `ShallowNetwork.partialBiasL2`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace ShallowNetwork

/-! ### 1. Unit Cube $[0, 1]^d$, `unitCubeVolume`, and $L^2([0, 1]^d)$ Embedding -/

section UnitCube

/-- The closed unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional equation for `ShallowNetwork.unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The open unit cube `(0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def openUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1}

/-- Definitional equation for `ShallowNetwork.openUnitCube`. -/
theorem openUnitCube_def (d : ℕ) :
    openUnitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_openUnitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openUnitCube d ↔ ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

/-- The open unit cube is a subset of the closed unit cube. -/
theorem openUnitCube_subset_unitCube (d : ℕ) : openUnitCube d ⊆ unitCube d :=
  fun _ hx i ↦ Ioo_subset_Icc_self (hx i)

/-- The open unit cube is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_openUnitCube (d : ℕ) : IsOpen (openUnitCube d) := by
  have heq : openUnitCube d = (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹'
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x; simp only [mem_openUnitCube, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]; rfl
  rw [heq]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).continuous

/-- The center `(1/2, …, 1/2)` belongs to `openUnitCube d`. -/
theorem half_mem_openUnitCube (d : ℕ) :
    (WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))) ∈ openUnitCube d := fun _ ↦ by norm_num

/-- `openUnitCube d` is nonempty for every dimension `d : ℕ`. -/
theorem openUnitCube_nonempty (d : ℕ) : (openUnitCube d).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)), half_mem_openUnitCube d⟩

/-- `unitCube d` is nonempty for every dimension `d : ℕ`. -/
theorem unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty :=
  (openUnitCube_nonempty d).mono (openUnitCube_subset_unitCube d)

/-- `unitCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have heq : unitCube d = (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹'
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [mem_unitCube, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]; rfl
  rw [heq]
  exact (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isClosedEmbedding.isCompact_preimage
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Canonical `CompactSpace` instance on `↥(unitCube d)`. -/
instance instCompactSpaceUnitCube (d : ℕ) : CompactSpace ↥(unitCube d) :=
  isCompact_iff_compactSpace.mp (isCompact_unitCube d)

/-- `unitCube d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := (isCompact_unitCube d).isClosed

/-- `unitCube d` is measurable in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isClosed_unitCube d).measurableSet

/-- Every point of `unitCube d` has Euclidean norm at most `√d`. -/
theorem norm_le_sqrt_of_mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) : ‖x‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ‖x i‖ ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hx i).1, (hx i).2]
    _ = d := by simp

/-- The closure of `openUnitCube d` equals `unitCube d`. -/
theorem closure_openUnitCube (d : ℕ) : closure (openUnitCube d) = unitCube d := by
  have hmap : unitCube d = (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm ''
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩,
      fun ⟨y, hy, h⟩ ↦ h ▸ fun i ↦ hy i (Set.mem_univ i)⟩
  have hopen : openUnitCube d = (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm ''
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x; exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩,
      fun ⟨y, hy, h⟩ ↦ h ▸ fun i ↦ hy i (Set.mem_univ i)⟩
  rw [hopen, hmap, ← Homeomorph.image_closure, closure_pi_set]
  congr 1; ext i; simp [closure_Ioo zero_ne_one]

/-- Lebesgue volume restricted to the closed unit cube `[0, 1]^d`. -/
def unitCubeVolume (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (unitCube d)

/-- Definitional equation for `ShallowNetwork.unitCubeVolume`. -/
theorem unitCubeVolume_def (d : ℕ) : unitCubeVolume d = volume.restrict (unitCube d) := rfl

/-- The Lebesgue measure of `unitCube d` equals `1`. -/
theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  have hpre : unitCube d = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, mem_unitCube]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet), volume_pi_pi]
  simp

/-- `unitCube d` has finite Lebesgue volume (`< ⊤`). -/
theorem volume_unitCube_lt_top (d : ℕ) : volume (unitCube d) < ⊤ := by
  rw [volume_unitCube]; exact ENNReal.one_lt_top

/-- `unitCube d` has finite Lebesgue volume (`≠ ⊤`). -/
theorem volume_unitCube_ne_top (d : ℕ) : volume (unitCube d) ≠ ⊤ := (volume_unitCube_lt_top d).ne

/-- `unitCubeVolume d` is a finite measure. -/
instance instIsFiniteMeasureUnitCubeVolume (d : ℕ) : IsFiniteMeasure (unitCubeVolume d) :=
  ⟨by rw [unitCubeVolume_def, Measure.restrict_apply_univ]; exact volume_unitCube_lt_top d⟩

/-- `unitCubeVolume d` gives total mass `1` to `Set.univ`. -/
theorem unitCubeVolume_univ (d : ℕ) : unitCubeVolume d Set.univ = 1 := by
  rw [unitCubeVolume_def, Measure.restrict_apply_univ, volume_unitCube]

/-- `unitCubeVolume d` is a probability measure. -/
instance instIsProbabilityMeasureUnitCubeVolume (d : ℕ) : IsProbabilityMeasure (unitCubeVolume d) :=
  ⟨unitCubeVolume_univ d⟩

/-- `Lp ℝ 2 (unitCubeVolume d)` is a separable Hilbert space. -/
theorem separableSpace_lp_unitCubeVolume (d : ℕ) :
    TopologicalSpace.SeparableSpace ↥(Lp ℝ 2 (unitCubeVolume d)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

/-- Every nonempty open set intersecting `openUnitCube d` has strictly positive
`unitCubeVolume d` measure. -/
theorem unitCubeVolume_pos_of_inter_openUnitCube {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hne : (U ∩ openUnitCube d).Nonempty) : 0 < unitCubeVolume d U := by
  rw [unitCubeVolume_def, Measure.restrict_apply' (measurableSet_unitCube d)]
  exact ((hU.inter (isOpen_openUnitCube d)).measure_pos volume hne).trans_le
    (measure_mono (Set.inter_subset_inter_right U (openUnitCube_subset_unitCube d)))

/-- If a continuous function `f : EuclideanSpace ℝ (Fin d) → ℝ` vanishes a.e. with respect to
`unitCubeVolume d`, then `f` vanishes pointwise everywhere on `unitCube d`. -/
theorem eq_zero_on_unitCube_of_ae_zero_continuous {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (h0 : f =ᵐ[unitCubeVolume d] 0) :
    ∀ x ∈ unitCube d, f x = 0 := by
  have hopen_zero : ∀ x ∈ openUnitCube d, f x = 0 := fun x hx ↦ by
    by_contra hfx
    exact (unitCubeVolume_pos_of_inter_openUnitCube (isOpen_ne.preimage hf)
      ⟨x, hfx, hx⟩).ne' (ae_iff.mp h0)
  intro x hx; rw [← closure_openUnitCube d] at hx
  exact (isClosed_eq hf continuous_const).closure_subset_iff.mpr hopen_zero hx

/-- Any function continuous on `unitCube d` belongs to `Lp ℝ 2 (unitCubeVolume d)`. -/
theorem memLp_unitCubeVolume_of_continuousOn {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (unitCube d)) : MemLp f 2 (unitCubeVolume d) := by
  obtain ⟨C, hC⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn hf
  refine MemLp.of_bound ?_ C ?_
  · rw [unitCubeVolume_def]; exact hf.aestronglyMeasurable (measurableSet_unitCube d)
  · filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with x hx; exact hC x hx

/-- Any globally continuous function belongs to `Lp ℝ 2 (unitCubeVolume d)`. -/
theorem continuous_memLp_unitCubeVolume {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) : MemLp f 2 (unitCubeVolume d) :=
  memLp_unitCubeVolume_of_continuousOn hf.continuousOn

/-- Continuous coordinatewise retraction from `EuclideanSpace ℝ (Fin d)` onto `unitCube d`. -/
def projUnitCube (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ↥(unitCube d) :=
  ⟨WithLp.toLp 2 (fun i : Fin d ↦ (Set.projIcc 0 1 zero_le_one (x i) : ℝ)),
    fun i ↦ (Set.projIcc 0 1 zero_le_one (x i)).2⟩

private lemma continuous_projUnitCube (d : ℕ) : Continuous (projUnitCube d) :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦
    continuous_subtype_val.comp (continuous_projIcc.comp
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)))) _

private lemma projUnitCube_eq_of_mem {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) : projUnitCube d x = ⟨x, hx⟩ := by
  ext i; exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hx i))

/-- `MemLp` witness for `g ∘ projUnitCube d`. -/
lemma memLp_comp_projUnitCube (d : ℕ) (g : C(↥(unitCube d), ℝ)) :
    MemLp (fun x ↦ g (projUnitCube d x)) 2 (unitCubeVolume d) :=
  continuous_memLp_unitCubeVolume (g.continuous.comp (continuous_projUnitCube d))

/-- Continuous linear embedding `C(unitCube d, ℝ) →L[ℝ] Lp ℝ 2 (unitCubeVolume d)`. -/
def unitCubeToLp (d : ℕ) : C(↥(unitCube d), ℝ) →L[ℝ] Lp ℝ 2 (unitCubeVolume d) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_comp_projUnitCube d g).toLp (fun x ↦ g (projUnitCube d x))
      map_add' := fun g₁ g₂ ↦ by
        ext1
        filter_upwards [(memLp_comp_projUnitCube d (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_comp_projUnitCube d g₁).toLp _)
            ((memLp_comp_projUnitCube d g₂).toLp _),
          (memLp_comp_projUnitCube d g₁).coeFn_toLp,
          (memLp_comp_projUnitCube d g₂).coeFn_toLp] with x h12 ha h1 h2
        rw [h12, ha]; simp only [Pi.add_apply, ContinuousMap.add_apply, h1, h2]
      map_smul' := fun c g ↦ by
        ext1
        filter_upwards [(memLp_comp_projUnitCube d (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_comp_projUnitCube d g).toLp _),
          (memLp_comp_projUnitCube d g).coeFn_toLp] with x h1 hs h2
        simp only [RingHom.id_apply]; rw [h1, hs]
        simp only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, h2] }
    1
    fun g ↦ by
      rw [one_mul]
      have hle := Lp.norm_le_of_ae_bound (norm_nonneg g) (by
        filter_upwards [(memLp_comp_projUnitCube d g).coeFn_toLp] with x hx
        rw [hx]; exact ContinuousMap.norm_coe_le_norm g _)
      simpa [measureUnivNNReal, unitCubeVolume_univ] using hle

/-- `unitCubeToLp d g` agrees almost everywhere with `g` on `unitCube d`. -/
theorem unitCubeToLp_ae_on {d : ℕ} (g : C(↥(unitCube d), ℝ)) :
    ∀ᵐ x ∂unitCubeVolume d, ∃ hx : x ∈ unitCube d, unitCubeToLp d g x = g ⟨x, hx⟩ := by
  filter_upwards [(memLp_comp_projUnitCube d g).coeFn_toLp,
    ae_restrict_mem (measurableSet_unitCube d)] with x hcoe hx
  exact ⟨hx, by
    change ((memLp_comp_projUnitCube d g).toLp (fun y ↦ g (projUnitCube d y))) x = _
    rw [hcoe, projUnitCube_eq_of_mem hx]⟩

/-- For any globally continuous `f : EuclideanSpace ℝ (Fin d) → ℝ`, `unitCubeToLp d` of its
restriction to `unitCube d` equals `MemLp.toLp f`. -/
theorem unitCubeToLp_restrict_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    unitCubeToLp d ⟨fun x : ↥(unitCube d) ↦ f x.1, hf.comp continuous_subtype_val⟩ =
      (continuous_memLp_unitCubeVolume hf).toLp f := by
  ext1
  filter_upwards [unitCubeToLp_ae_on
      (⟨fun x : ↥(unitCube d) ↦ f x.1, hf.comp continuous_subtype_val⟩ : C(↥(unitCube d), ℝ)),
    (continuous_memLp_unitCubeVolume hf).coeFn_toLp] with x ⟨_, h1⟩ h2
  rw [h1, h2]; rfl

/-- Operator norm bound `‖unitCubeToLp d‖ ≤ 1`. -/
theorem norm_unitCubeToLp_le (d : ℕ) : ‖unitCubeToLp d‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Continuous-map restriction of a ridge atom to `unitCube d`. -/
def ridgeAtomC (σ : ℝ → ℝ) (hσ : Continuous σ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) : C(↥(unitCube d), ℝ) :=
  ⟨fun x ↦ ridgeAtom σ w b x.1, (continuous_ridgeAtom hσ w b).comp continuous_subtype_val⟩

@[simp, grind =] theorem ridgeAtomC_apply (σ : ℝ → ℝ) (hσ : Continuous σ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (x : ↥(unitCube d)) :
    ridgeAtomC σ hσ w b x = ridgeAtom σ w b x.1 := rfl

/-- Continuous-map restriction of a shallow network evaluation to `unitCube d`. -/
def evalC (σ : ℝ → ℝ) (hσ : Continuous σ) {d N : ℕ} (P : Params d N) : C(↥(unitCube d), ℝ) :=
  ⟨fun x ↦ eval σ P x.1, (continuous_eval hσ P).comp continuous_subtype_val⟩

/-- `evalC` decomposes as a finite sum of `ridgeAtomC`. -/
theorem evalC_eq_sum_ridgeAtomC (σ : ℝ → ℝ) (hσ : Continuous σ) {d N : ℕ} (P : Params d N) :
    evalC σ hσ P = ∑ i : Fin N, P.weights i • ridgeAtomC σ hσ (P.dirs i) (P.biases i) := by
  ext x; simp [evalC, ridgeAtomC, eval_def]

/-- Ridge atom embedded into `Lp ℝ 2 (unitCubeVolume d)` for any continuous activation `σ`. -/
def ridgeAtomL2 (σ : ℝ → ℝ) (hσ : Continuous σ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) : Lp ℝ 2 (unitCubeVolume d) :=
  (continuous_memLp_unitCubeVolume (continuous_ridgeAtom hσ w b)).toLp (ridgeAtom σ w b)

/-- Definitional equation for `ShallowNetwork.ridgeAtomL2`. -/
theorem ridgeAtomL2_def (σ : ℝ → ℝ) (hσ : Continuous σ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ridgeAtomL2 σ hσ w b =
      (continuous_memLp_unitCubeVolume (continuous_ridgeAtom hσ w b)).toLp (ridgeAtom σ w b) := rfl

/-- Almost-everywhere evaluation of `ridgeAtomL2 σ hσ w b`. -/
theorem ridgeAtomL2_ae (σ : ℝ → ℝ) (hσ : Continuous σ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    (ridgeAtomL2 σ hσ w b : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[unitCubeVolume d]
      ridgeAtom σ w b :=
  (continuous_memLp_unitCubeVolume (continuous_ridgeAtom hσ w b)).coeFn_toLp

/-- `unitCubeToLp d (ridgeAtomC σ hσ w b) = ridgeAtomL2 σ hσ w b`. -/
theorem unitCubeToLp_ridgeAtomC (σ : ℝ → ℝ) (hσ : Continuous σ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    unitCubeToLp d (ridgeAtomC σ hσ w b) = ridgeAtomL2 σ hσ w b :=
  unitCubeToLp_restrict_eq (continuous_ridgeAtom hσ w b)

/-- Shallow-network evaluation embedded into `Lp ℝ 2 (unitCubeVolume d)`. -/
def evalL2 (σ : ℝ → ℝ) (hσ : Continuous σ) {d N : ℕ} (P : Params d N) :
    Lp ℝ 2 (unitCubeVolume d) :=
  (continuous_memLp_unitCubeVolume (continuous_eval hσ P)).toLp (eval σ P)

/-- Definitional equation for `ShallowNetwork.evalL2`. -/
theorem evalL2_def (σ : ℝ → ℝ) (hσ : Continuous σ) {d N : ℕ} (P : Params d N) :
    evalL2 σ hσ P =
      (continuous_memLp_unitCubeVolume (continuous_eval hσ P)).toLp (eval σ P) := rfl

/-- Almost-everywhere evaluation of `evalL2 σ hσ P`. -/
theorem evalL2_ae (σ : ℝ → ℝ) (hσ : Continuous σ) {d N : ℕ} (P : Params d N) :
    (evalL2 σ hσ P : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[unitCubeVolume d] eval σ P :=
  (continuous_memLp_unitCubeVolume (continuous_eval hσ P)).coeFn_toLp

/-- `unitCubeToLp d (evalC σ hσ P) = evalL2 σ hσ P`. -/
theorem unitCubeToLp_evalC (σ : ℝ → ℝ) (hσ : Continuous σ) {d N : ℕ} (P : Params d N) :
    unitCubeToLp d (evalC σ hσ P) = evalL2 σ hσ P :=
  unitCubeToLp_restrict_eq (continuous_eval hσ P)

/-- Congruence lemma: two networks agreeing a.e. on `unitCube d` define the same `evalL2`
element. -/
theorem evalL2_eq_of_ae {σ₁ σ₂ : ℝ → ℝ} (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    {d N₁ N₂ : ℕ} {P₁ : Params d N₁} {P₂ : Params d N₂}
    (hae : eval σ₁ P₁ =ᵐ[unitCubeVolume d] eval σ₂ P₂) :
    evalL2 σ₁ hσ₁ P₁ = evalL2 σ₂ hσ₂ P₂ := by
  ext1; exact (evalL2_ae σ₁ hσ₁ P₁).trans (hae.trans (evalL2_ae σ₂ hσ₂ P₂).symm)

@[simp, grind =] theorem evalL2_zero_width (σ : ℝ → ℝ) (hσ : Continuous σ) (d : ℕ)
    (P : Params d 0) : evalL2 σ hσ P = 0 := by
  ext1; filter_upwards [evalL2_ae σ hσ P, Lp.coeFn_zero ℝ 2 (unitCubeVolume d)] with x h1 _
  simp [h1]

@[simp, grind =] theorem evalL2_withWeights_zero (σ : ℝ → ℝ) (hσ : Continuous σ) {d N : ℕ}
    (P : Params d N) : evalL2 σ hσ (P.withWeights 0) = 0 := by
  ext1; filter_upwards [evalL2_ae σ hσ (P.withWeights 0),
    Lp.coeFn_zero ℝ 2 (unitCubeVolume d)] with x h1 _; simp [h1]

/-- Additivity of `evalL2` in the output weights (`P.withWeights (w₁ + w₂)`). -/
theorem evalL2_add_weights (σ : ℝ → ℝ) (hσ : Continuous σ) {d N : ℕ} (P : Params d N)
    (w₁ w₂ : Fin N → ℝ) :
    evalL2 σ hσ (P.withWeights (w₁ + w₂)) =
      evalL2 σ hσ (P.withWeights w₁) + evalL2 σ hσ (P.withWeights w₂) := by
  ext1
  filter_upwards [evalL2_ae σ hσ (P.withWeights (w₁ + w₂)),
    Lp.coeFn_add (evalL2 σ hσ (P.withWeights w₁)) (evalL2 σ hσ (P.withWeights w₂)),
    evalL2_ae σ hσ (P.withWeights w₁), evalL2_ae σ hσ (P.withWeights w₂)] with x h12 ha h1 h2
  simp only [h12, ha, Pi.add_apply, h1, h2, eval_withWeights_add]

/-- Homogeneity of `evalL2` in the output weights (`P.withWeights (c • w)`). -/
theorem evalL2_smul_weights (σ : ℝ → ℝ) (hσ : Continuous σ) {d N : ℕ} (P : Params d N)
    (c : ℝ) (w : Fin N → ℝ) :
    evalL2 σ hσ (P.withWeights (c • w)) = c • evalL2 σ hσ (P.withWeights w) := by
  ext1
  filter_upwards [evalL2_ae σ hσ (P.withWeights (c • w)),
    Lp.coeFn_smul c (evalL2 σ hσ (P.withWeights w)),
    evalL2_ae σ hσ (P.withWeights w)] with x h1 hs h2
  simp only [h1, hs, Pi.smul_apply, smul_eq_mul, h2, eval_withWeights_smul]

/-- Expansion of `evalL2` as a finite linear combination of `ridgeAtomL2` elements. -/
theorem evalL2_eq_sum_ridgeAtomL2 (σ : ℝ → ℝ) (hσ : Continuous σ) {d N : ℕ} (P : Params d N) :
    evalL2 σ hσ P = ∑ i : Fin N, P.weights i • ridgeAtomL2 σ hσ (P.dirs i) (P.biases i) := by
  rw [← unitCubeToLp_evalC, evalC_eq_sum_ridgeAtomC, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, unitCubeToLp_ridgeAtomC]

/-- Uniform bound on `|eval σ P x|` on `unitCube d` bounds `‖evalL2 σ hσ P‖`. -/
theorem norm_evalL2_le_of_bound {σ : ℝ → ℝ} (hσ : Continuous σ) {d N : ℕ} (P : Params d N)
    {M : ℝ} (hM : ∀ x ∈ unitCube d, |eval σ P x| ≤ M) : ‖evalL2 σ hσ P‖ ≤ M := by
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (hM (WithLp.toLp 2 (fun _ ↦ 0)) (fun _ ↦ ⟨le_rfl, zero_le_one⟩))
  have hae : ∀ᵐ x ∂unitCubeVolume d, ‖(evalL2 σ hσ P : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ M := by
    have hmem : ∀ᵐ x ∂unitCubeVolume d, x ∈ unitCube d := by
      rw [unitCubeVolume_def]; exact ae_restrict_mem (measurableSet_unitCube d)
    filter_upwards [evalL2_ae σ hσ P, hmem] with x h1 hx
    rw [h1, Real.norm_eq_abs]; exact hM x hx
  have hle := Lp.norm_le_of_ae_bound hM0 hae
  simpa [measureUnivNNReal, unitCubeVolume_univ] using hle

end UnitCube

/-! ### 2. Euclidean Inner-Product Structure and Orthonormal Basis on `Params d N` -/

section ParamsInnerProduct

namespace Params

instance instZeroParams (d N : ℕ) : Zero (Params d N) := ⟨Params.zero d N⟩

instance instAddParams (d N : ℕ) : Add (Params d N) :=
  ⟨fun P Q ↦ ⟨P.weights + Q.weights, P.dirs + Q.dirs, P.biases + Q.biases⟩⟩

instance instNegParams (d N : ℕ) : Neg (Params d N) :=
  ⟨fun P ↦ ⟨-P.weights, -P.dirs, -P.biases⟩⟩

instance instSubParams (d N : ℕ) : Sub (Params d N) :=
  ⟨fun P Q ↦ ⟨P.weights - Q.weights, P.dirs - Q.dirs, P.biases - Q.biases⟩⟩

instance instSMulRealParams (d N : ℕ) : SMul ℝ (Params d N) :=
  ⟨fun c P ↦ ⟨c • P.weights, c • P.dirs, c • P.biases⟩⟩

@[simp, grind =] theorem zero_eq_weights (d N : ℕ) : (0 : Params d N).weights = 0 :=
  Params.zero_weights d N

@[simp, grind =] theorem zero_eq_dirs (d N : ℕ) : (0 : Params d N).dirs = 0 :=
  Params.zero_dirs d N

@[simp, grind =] theorem zero_eq_biases (d N : ℕ) : (0 : Params d N).biases = 0 :=
  Params.zero_biases d N

@[simp, grind =] theorem add_weights {d N : ℕ} (P Q : Params d N) :
    (P + Q).weights = P.weights + Q.weights := rfl

@[simp, grind =] theorem add_dirs {d N : ℕ} (P Q : Params d N) :
    (P + Q).dirs = P.dirs + Q.dirs := rfl

@[simp, grind =] theorem add_biases {d N : ℕ} (P Q : Params d N) :
    (P + Q).biases = P.biases + Q.biases := rfl

@[simp, grind =] theorem neg_weights {d N : ℕ} (P : Params d N) : (-P).weights = -P.weights := rfl

@[simp, grind =] theorem neg_dirs {d N : ℕ} (P : Params d N) : (-P).dirs = -P.dirs := rfl

@[simp, grind =] theorem neg_biases {d N : ℕ} (P : Params d N) : (-P).biases = -P.biases := rfl

@[simp, grind =] theorem sub_weights {d N : ℕ} (P Q : Params d N) :
    (P - Q).weights = P.weights - Q.weights := rfl

@[simp, grind =] theorem sub_dirs {d N : ℕ} (P Q : Params d N) :
    (P - Q).dirs = P.dirs - Q.dirs := rfl

@[simp, grind =] theorem sub_biases {d N : ℕ} (P Q : Params d N) :
    (P - Q).biases = P.biases - Q.biases := rfl

@[simp, grind =] theorem smul_weights {d N : ℕ} (c : ℝ) (P : Params d N) :
    (c • P).weights = c • P.weights := rfl

@[simp, grind =] theorem smul_dirs {d N : ℕ} (c : ℝ) (P : Params d N) :
    (c • P).dirs = c • P.dirs := rfl

@[simp, grind =] theorem smul_biases {d N : ℕ} (c : ℝ) (P : Params d N) :
    (c • P).biases = c • P.biases := rfl

instance instAddCommGroupParams (d N : ℕ) : AddCommGroup (Params d N) where
  add_assoc P Q R := by ext <;> simp [add_assoc]
  zero_add P := by ext <;> simp
  add_zero P := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel P := by ext <;> simp
  add_comm P Q := by ext <;> simp [add_comm]
  sub_eq_add_neg P Q := by ext <;> simp [sub_eq_add_neg]

instance instModuleRealParams (d N : ℕ) : Module ℝ (Params d N) where
  one_smul P := by ext <;> simp
  mul_smul a b P := by ext <;> simp [mul_smul, mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a P Q := by ext <;> simp [smul_add, mul_add]
  add_smul a b P := by ext <;> simp [add_smul, add_mul]
  zero_smul P := by ext <;> simp

/-- Linear equivalence lifting `Params.flattenEquiv d N` to `ℝ`-modules. -/
def flattenLinearEquiv (d N : ℕ) : Params d N ≃ₗ[ℝ] (Fin (N * d + (N + N)) → ℝ) where
  __ := flattenEquiv d N
  map_add' P Q := by
    funext k; refine Fin.addCases (fun m ↦ by simp) (fun m ↦ ?_) k
    refine Fin.addCases (fun i ↦ by simp) (fun i ↦ by simp) m
  map_smul' c P := by
    funext k; refine Fin.addCases (fun m ↦ by simp) (fun m ↦ ?_) k
    refine Fin.addCases (fun i ↦ by simp) (fun i ↦ by simp) m

/-- Linear equivalence from `Params d N` to `EuclideanSpace ℝ (Fin (N * d + (N + N)))`. -/
def toEuclideanLinear (d N : ℕ) :
    Params d N ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (N * d + (N + N))) :=
  (flattenLinearEquiv d N).trans (WithLp.linearEquiv 2 ℝ _).symm

/-- Euclidean `NormedAddCommGroup` structure on `Params d N` induced by `toEuclideanLinear`. -/
noncomputable instance instNormedAddCommGroupParams (d N : ℕ) :
    NormedAddCommGroup (Params d N) :=
  fast_instance% NormedAddCommGroup.induced (Params d N)
    (EuclideanSpace ℝ (Fin (N * d + (N + N))))
    (toEuclideanLinear d N) (toEuclideanLinear d N).injective

/-- Euclidean `InnerProductSpace ℝ` structure on `Params d N` induced by `toEuclideanLinear`. -/
noncomputable instance instInnerProductSpaceParams (d N : ℕ) :
    InnerProductSpace ℝ (Params d N) :=
  fast_instance% InnerProductSpace.induced (toEuclideanLinear d N)

/-- `Params d N` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalParams (d N : ℕ) : FiniteDimensional ℝ (Params d N) :=
  Module.Finite.equiv (toEuclideanLinear d N).symm

/-- Canonical linear isometric equivalence
`Params d N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N * d + (N + N)))`. -/
def toEuclidean (d N : ℕ) : Params d N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N * d + (N + N))) where
  __ := toEuclideanLinear d N
  norm_map' _ := rfl

@[simp, grind =] theorem toEuclidean_apply {d N : ℕ} (P : Params d N) :
    toEuclidean d N P = WithLp.toLp 2 (flatten P) := by
  simp [toEuclidean, toEuclideanLinear, flattenLinearEquiv]

@[simp, grind =] theorem toEuclidean_symm_apply {d N : ℕ}
    (v : EuclideanSpace ℝ (Fin (N * d + (N + N)))) :
    (toEuclidean d N).symm v = unflatten v.ofLp := by
  apply (toEuclidean d N).injective
  rw [(toEuclidean d N).apply_symm_apply, toEuclidean_apply, flatten_unflatten, WithLp.toLp_ofLp]

/-- Explicit Euclidean inner product formula on `Params d N`. -/
theorem inner_eq {d N : ℕ} (P Q : Params d N) :
    ⟪P, Q⟫_ℝ =
      (∑ i : Fin N, P.weights i * Q.weights i) +
      (∑ i : Fin N, ⟪P.dirs i, Q.dirs i⟫_ℝ) +
      (∑ i : Fin N, P.biases i * Q.biases i) := by
  change ⟪toEuclidean d N P, toEuclidean d N Q⟫_ℝ = _
  rw [PiLp.inner_apply]
  simp only [toEuclidean_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have h1 : (∑ k : Fin (N * d),
      flatten Q (Fin.castAdd (N + N) k) * flatten P (Fin.castAdd (N + N) k)) =
      ∑ i : Fin N, ⟪P.dirs i, Q.dirs i⟫_ℝ := by
    simp_rw [flatten_castAdd]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply]
  have h2 : (∑ i : Fin N, flatten Q (Fin.natAdd (N * d) (Fin.castAdd N i)) *
      flatten P (Fin.natAdd (N * d) (Fin.castAdd N i))) =
      ∑ i : Fin N, P.biases i * Q.biases i :=
    Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have h3 : (∑ i : Fin N, flatten Q (Fin.natAdd (N * d) (Fin.natAdd N i)) *
      flatten P (Fin.natAdd (N * d) (Fin.natAdd N i))) =
      ∑ i : Fin N, P.weights i * Q.weights i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [flatten_natAdd_natAdd, flatten_natAdd_natAdd, mul_comm]
  rw [h1, h2, h3]; ring

/-- Explicit squared Euclidean norm formula on `Params d N`. -/
theorem norm_sq_eq {d N : ℕ} (P : Params d N) :
    ‖P‖ ^ 2 =
      (∑ i : Fin N, P.weights i ^ 2) +
      (∑ i : Fin N, ‖P.dirs i‖ ^ 2) +
      (∑ i : Fin N, P.biases i ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  simp_rw [real_inner_self_eq_norm_sq, ← sq]

/-- Each output weight is bounded in absolute value by `‖P‖`. -/
theorem abs_weights_le_norm {d N : ℕ} (P : Params d N) (i : Fin N) : |P.weights i| ≤ ‖P‖ := by
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg P), norm_sq_eq]
  refine Real.sqrt_le_sqrt ?_; rw [sq_abs]
  linarith [Finset.single_le_sum (fun j _ ↦ sq_nonneg (P.weights j)) (Finset.mem_univ i),
    Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ sq_nonneg (‖P.dirs j‖)),
    Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ sq_nonneg (P.biases j))]

/-- Each hidden direction norm is bounded by `‖P‖`. -/
theorem norm_dirs_le_norm {d N : ℕ} (P : Params d N) (i : Fin N) : ‖P.dirs i‖ ≤ ‖P‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg P), norm_sq_eq]
  refine Real.sqrt_le_sqrt ?_
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ sq_nonneg (P.weights j)),
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖P.dirs j‖)) (Finset.mem_univ i),
    Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ sq_nonneg (P.biases j))]

/-- Each hidden bias is bounded in absolute value by `‖P‖`. -/
theorem abs_biases_le_norm {d N : ℕ} (P : Params d N) (i : Fin N) : |P.biases i| ≤ ‖P‖ := by
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg P), norm_sq_eq]
  refine Real.sqrt_le_sqrt ?_; rw [sq_abs]
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ sq_nonneg (P.weights j)),
    Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ sq_nonneg (‖P.dirs j‖)),
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (P.biases j)) (Finset.mem_univ i)]

/-- Continuous linear map extracting the `s`-th output weight `P.weights s`. -/
def weightsCLM (d N : ℕ) (s : Fin N) : Params d N →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun P ↦ P.weights s, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun P ↦ by simpa [Real.norm_eq_abs] using abs_weights_le_norm P s

@[simp, grind =] theorem weightsCLM_apply {d N : ℕ} (s : Fin N) (P : Params d N) :
    weightsCLM d N s P = P.weights s := rfl

/-- Continuous linear map extracting the `s`-th hidden direction `P.dirs s`. -/
def dirsCLM (d N : ℕ) (s : Fin N) : Params d N →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun P ↦ P.dirs s, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun P ↦ by simpa using norm_dirs_le_norm P s

@[simp, grind =] theorem dirsCLM_apply {d N : ℕ} (s : Fin N) (P : Params d N) :
    dirsCLM d N s P = P.dirs s := rfl

/-- Continuous linear map extracting the `s`-th hidden bias `P.biases s`. -/
def biasesCLM (d N : ℕ) (s : Fin N) : Params d N →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun P ↦ P.biases s, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun P ↦ by simpa [Real.norm_eq_abs] using abs_biases_le_norm P s

@[simp, grind =] theorem biasesCLM_apply {d N : ℕ} (s : Fin N) (P : Params d N) :
    biasesCLM d N s P = P.biases s := rfl

/-- Canonical unit basis parameter vector for the `s`-th output weight `α_s`. -/
def basisWeight (d N : ℕ) (s : Fin N) : Params d N where
  weights := Pi.single s 1; dirs := 0; biases := 0

/-- Canonical unit basis parameter vector for the `(s, t)`-th hidden direction coordinate
`w_s^t`. -/
def basisDir (d N : ℕ) (s : Fin N) (t : Fin d) : Params d N where
  weights := 0; dirs := Pi.single s (EuclideanSpace.single t 1); biases := 0

/-- Canonical unit basis parameter vector for the `s`-th hidden bias `θ_s`. -/
def basisBias (d N : ℕ) (s : Fin N) : Params d N where
  weights := 0; dirs := 0; biases := Pi.single s 1

@[simp, grind =] theorem basisWeight_weights (d N : ℕ) (s : Fin N) :
    (basisWeight d N s).weights = Pi.single s 1 := rfl

@[simp, grind =] theorem basisWeight_dirs (d N : ℕ) (s : Fin N) :
    (basisWeight d N s).dirs = 0 := rfl

@[simp, grind =] theorem basisWeight_biases (d N : ℕ) (s : Fin N) :
    (basisWeight d N s).biases = 0 := rfl

@[simp, grind =] theorem basisDir_weights (d N : ℕ) (s : Fin N) (t : Fin d) :
    (basisDir d N s t).weights = 0 := rfl

@[simp, grind =] theorem basisDir_dirs (d N : ℕ) (s : Fin N) (t : Fin d) :
    (basisDir d N s t).dirs = Pi.single s (EuclideanSpace.single t 1) := rfl

@[simp, grind =] theorem basisDir_biases (d N : ℕ) (s : Fin N) (t : Fin d) :
    (basisDir d N s t).biases = 0 := rfl

@[simp, grind =] theorem basisBias_weights (d N : ℕ) (s : Fin N) :
    (basisBias d N s).weights = 0 := rfl

@[simp, grind =] theorem basisBias_dirs (d N : ℕ) (s : Fin N) :
    (basisBias d N s).dirs = 0 := rfl

@[simp, grind =] theorem basisBias_biases (d N : ℕ) (s : Fin N) :
    (basisBias d N s).biases = Pi.single s 1 := rfl

/-- Canonical orthonormal basis of `Params d N` indexed by `Fin (N * d + (N + N))`. -/
def basis (d N : ℕ) : OrthonormalBasis (Fin (N * d + (N + N))) ℝ (Params d N) :=
  (EuclideanSpace.basisFun (Fin (N * d + (N + N))) ℝ).map (toEuclidean d N).symm

private lemma basis_eq_of_flatten {d N : ℕ} (k : Fin (N * d + (N + N))) (P : Params d N)
    (h : flatten P = Pi.single k 1) : basis d N k = P := by
  apply (toEuclidean d N).injective
  rw [basis, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
  simp only [LinearIsometryEquiv.apply_symm_apply, toEuclidean_apply, h]
  rfl

/-- On the direction block, `Params.basis` evaluates to `basisDir`. -/
theorem basis_castAdd_finProdFinEquiv (d N : ℕ) (s : Fin N) (t : Fin d) :
    basis d N (Fin.castAdd (N + N) (finProdFinEquiv (s, t))) = basisDir d N s t := by
  classical
  refine basis_eq_of_flatten _ _ (funext fun k ↦ ?_)
  have hsLt := s.isLt; have htLt := t.isLt
  refine Fin.addCases (fun m ↦ ?_) (fun m ↦ ?_) k
  · simp only [flatten_castAdd, basisDir_dirs, Pi.single_apply, Fin.ext_iff, Fin.val_castAdd]
    rcases eq_or_ne m (finProdFinEquiv (s, t)) with rfl | hm
    · simp
    · have hne : finProdFinEquiv.symm m ≠ (s, t) :=
        fun h ↦ hm (finProdFinEquiv.symm.injective (by simpa using h))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hm)]
      rcases eq_or_ne (finProdFinEquiv.symm m).1 s with hs | hs
      · have ht : (finProdFinEquiv.symm m).2 ≠ t := fun h2 ↦ hne (Prod.ext hs h2)
        change m.divNat = s at hs; change m.modNat ≠ t at ht; simp [hs, ht]
      · change m.divNat ≠ s at hs
        have hs' : ↑m / d ≠ (s : ℕ) := fun h ↦ hs (Fin.ext h)
        simp [hs']
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) m <;>
      [simp only [flatten_natAdd_castAdd, basisDir_biases, Pi.zero_apply];
       simp only [flatten_natAdd_natAdd, basisDir_weights, Pi.zero_apply]] <;>
      · rw [Pi.single_apply]; split_ifs with h
        · exfalso; have h1 := (finProdFinEquiv (s, t)).isLt
          have hv := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
        · rfl

/-- On the bias block, `Params.basis` evaluates to `basisBias`. -/
theorem basis_natAdd_castAdd (d N : ℕ) (s : Fin N) :
    basis d N (Fin.natAdd (N * d) (Fin.castAdd N s)) = basisBias d N s := by
  classical
  refine basis_eq_of_flatten _ _ (funext fun k ↦ ?_)
  have hs := s.isLt
  refine Fin.addCases (fun m ↦ ?_) (fun m ↦ ?_) k
  · have hm := m.isLt; simp [Fin.ext_iff, Pi.single_apply]; omega
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) m
    · have hi := i.isLt
      simp only [flatten_natAdd_castAdd, basisBias_biases, Pi.single_apply, Fin.ext_iff,
        Fin.val_natAdd, Fin.val_castAdd]
      split_ifs <;> simp_all
    · have hi := i.isLt; simp [Fin.ext_iff, Pi.single_apply]; omega

/-- On the output-weight block, `Params.basis` evaluates to `basisWeight`. -/
theorem basis_natAdd_natAdd (d N : ℕ) (s : Fin N) :
    basis d N (Fin.natAdd (N * d) (Fin.natAdd N s)) = basisWeight d N s := by
  classical
  refine basis_eq_of_flatten _ _ (funext fun k ↦ ?_)
  have hs := s.isLt
  refine Fin.addCases (fun m ↦ ?_) (fun m ↦ ?_) k
  · have hm := m.isLt; simp [Fin.ext_iff, Pi.single_apply]; omega
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) m
    · have hi := i.isLt; simp [Fin.ext_iff, Pi.single_apply]; omega
    · have hi := i.isLt
      simp only [flatten_natAdd_natAdd, basisWeight_weights, Pi.single_apply, Fin.ext_iff,
        Fin.val_natAdd]
      split_ifs <;> simp_all

end Params

end ParamsInnerProduct

/-! ### 3. Parameter-Space Calculus: Pointwise and $L^2([0, 1]^d)$ Regularity -/

section ParameterCalculus

variable {d N : ℕ}

/-- Continuous linear map extracting the pre-activation `⟪P.dirs s, x⟫_ℝ + P.biases s`. -/
def neuronPreActCLM (d N : ℕ) (s : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    Params d N →L[ℝ] ℝ :=
  ((innerSL ℝ x).comp (Params.dirsCLM d N s)) + Params.biasesCLM d N s

@[simp] lemma neuronPreActCLM_apply (s : Fin N) (x : EuclideanSpace ℝ (Fin d))
    (P : Params d N) :
    neuronPreActCLM d N s x P = ⟪P.dirs s, x⟫_ℝ + P.biases s := by
  simp [neuronPreActCLM, real_inner_comm]

/-- First Fréchet derivative linear map of `P ↦ eval σ P x` at `P`. -/
def evalFirstFDerivCLM (σ : ℝ → ℝ) (P : Params d N) (x : EuclideanSpace ℝ (Fin d)) :
    Params d N →L[ℝ] ℝ :=
  ∑ s : Fin N,
    (σ (⟪P.dirs s, x⟫_ℝ + P.biases s) • Params.weightsCLM d N s +
      (P.weights s * deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s)) • neuronPreActCLM d N s x)

/-- Evaluation formula for `evalFirstFDerivCLM`. -/
theorem evalFirstFDerivCLM_apply (σ : ℝ → ℝ) (P V : Params d N)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalFirstFDerivCLM σ P x V =
      ∑ s : Fin N,
        (V.weights s * σ (⟪P.dirs s, x⟫_ℝ + P.biases s) +
          P.weights s * deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s) *
            (⟪V.dirs s, x⟫_ℝ + V.biases s)) := by
  simp only [evalFirstFDerivCLM, FunLike.coe_sum, Finset.sum_apply, add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Params.weightsCLM_apply,
    neuronPreActCLM_apply]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Pointwise parameter-space Fréchet derivative of `P ↦ eval σ P x`. -/
theorem hasFDerivAt_eval_params {σ : ℝ → ℝ} (P : Params d N) (x : EuclideanSpace ℝ (Fin d))
    (hσ : ∀ s : Fin N, DifferentiableAt ℝ σ (⟪P.dirs s, x⟫_ℝ + P.biases s)) :
    HasFDerivAt (fun Q : Params d N ↦ eval σ Q x) (evalFirstFDerivCLM σ P x) P := by
  have hev : (fun Q : Params d N ↦ eval σ Q x) =
      fun Q ↦ ∑ s : Fin N, Params.weightsCLM d N s Q * σ (neuronPreActCLM d N s x Q) := by
    funext Q; simp [eval_def, ridgeAtom_def]
  rw [hev]
  have hsum : HasFDerivAt
      (fun Q : Params d N ↦
        ∑ s : Fin N, Params.weightsCLM d N s Q * σ (neuronPreActCLM d N s x Q))
      (∑ s : Fin N,
        (Params.weightsCLM d N s P •
            (deriv σ (neuronPreActCLM d N s x P) • neuronPreActCLM d N s x) +
          σ (neuronPreActCLM d N s x P) • Params.weightsCLM d N s)) P := by
    refine HasFDerivAt.fun_sum (𝕜 := ℝ) fun s _ ↦ ?_
    have hw : HasFDerivAt (Params.weightsCLM d N s) (Params.weightsCLM d N s) P :=
      (Params.weightsCLM d N s).hasFDerivAt
    have hd1 : HasDerivAt σ (deriv σ (neuronPreActCLM d N s x P)) (neuronPreActCLM d N s x P) := by
      simpa only [neuronPreActCLM_apply] using (hσ s).hasDerivAt
    have hact : HasFDerivAt (fun Q : Params d N ↦ σ (neuronPreActCLM d N s x Q))
        (deriv σ (neuronPreActCLM d N s x P) • neuronPreActCLM d N s x) P :=
      hd1.comp_hasFDerivAt P (neuronPreActCLM d N s x).hasFDerivAt
    exact hw.mul hact
  refine hsum.congr_fderiv ?_
  ext V
  simp only [evalFirstFDerivCLM_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Params.weightsCLM_apply,
    neuronPreActCLM_apply]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Exact Fréchet derivative `fderiv ℝ (fun Q ↦ eval σ Q x) P`. -/
theorem fderiv_eval_params {σ : ℝ → ℝ} (P : Params d N) (x : EuclideanSpace ℝ (Fin d))
    (hσ : ∀ s : Fin N, DifferentiableAt ℝ σ (⟪P.dirs s, x⟫_ℝ + P.biases s)) :
    fderiv ℝ (fun Q : Params d N ↦ eval σ Q x) P = evalFirstFDerivCLM σ P x :=
  (hasFDerivAt_eval_params P x hσ).fderiv

/-- Parameter-space `ContDiff` regularity of `P ↦ eval σ P x`. -/
theorem contDiff_eval_params {n : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ n σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (fun Q : Params d N ↦ eval σ Q x) := by
  have hev : (fun Q : Params d N ↦ eval σ Q x) =
      fun Q ↦ ∑ s : Fin N, Params.weightsCLM d N s Q * σ (neuronPreActCLM d N s x Q) := by
    funext Q; simp [eval_def, ridgeAtom_def]
  rw [hev]
  exact ContDiff.sum fun s _ ↦
    (Params.weightsCLM d N s).contDiff.mul (hσ.comp (neuronPreActCLM d N s x).contDiff)

private lemma inner_single_one_left (u : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪EuclideanSpace.single u (1 : ℝ), x⟫_ℝ = x u := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, PiLp.single_apply]
  rw [Finset.sum_eq_single u (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp

/-- Exact first partial derivative with respect to output weight `α_s`. -/
@[simp] theorem fderiv_eval_basisWeight {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (P : Params d N)
    (x : EuclideanSpace ℝ (Fin d)) (s : Fin N) :
    fderiv ℝ (fun Q : Params d N ↦ eval σ Q x) P (Params.basisWeight d N s) =
      σ (⟪P.dirs s, x⟫_ℝ + P.biases s) := by
  rw [fderiv_eval_params P x (fun _ ↦ hσ _), evalFirstFDerivCLM_apply,
    Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [hs']) (by simp)]
  simp

/-- Exact first partial derivative with respect to hidden direction coordinate `w_s^t`. -/
@[simp] theorem fderiv_eval_basisDir {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (P : Params d N)
    (x : EuclideanSpace ℝ (Fin d)) (s : Fin N) (t : Fin d) :
    fderiv ℝ (fun Q : Params d N ↦ eval σ Q x) P (Params.basisDir d N s t) =
      P.weights s * deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s) * x t := by
  rw [fderiv_eval_params P x (fun _ ↦ hσ _), evalFirstFDerivCLM_apply,
    Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [hs']) (by simp)]
  simp [inner_single_one_left]

/-- Exact first partial derivative with respect to hidden bias `θ_s`. -/
@[simp] theorem fderiv_eval_basisBias {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (P : Params d N)
    (x : EuclideanSpace ℝ (Fin d)) (s : Fin N) :
    fderiv ℝ (fun Q : Params d N ↦ eval σ Q x) P (Params.basisBias d N s) =
      P.weights s * deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s) := by
  rw [fderiv_eval_params P x (fun _ ↦ hσ _), evalFirstFDerivCLM_apply,
    Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [hs']) (by simp)]
  simp

private lemma hasDerivAt_eval_line {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (P V : Params d N)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun h : ℝ ↦ eval σ (P + h • V) x)
      (fderiv ℝ (fun Q : Params d N ↦ eval σ Q x) P V) 0 := by
  have hline : HasDerivAt (fun h : ℝ ↦ P + h • V) V (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add P
  have hf : HasFDerivAt (fun Q : Params d N ↦ eval σ Q x) (evalFirstFDerivCLM σ P x)
      (P + (0 : ℝ) • V) := by
    simpa only [zero_smul, add_zero] using hasFDerivAt_eval_params P x (fun _ ↦ hσ _)
  have hcomp := hf.comp_hasDerivAt (0 : ℝ) hline
  simpa only [Function.comp_def, fderiv_eval_params P x (fun _ ↦ hσ _)] using hcomp

/-- Scalar `HasDerivAt` partial derivative along `α_s`. -/
theorem hasDerivAt_eval_weight {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (P : Params d N)
    (x : EuclideanSpace ℝ (Fin d)) (s : Fin N) :
    HasDerivAt (fun h : ℝ ↦ eval σ (P + h • Params.basisWeight d N s) x)
      (σ (⟪P.dirs s, x⟫_ℝ + P.biases s)) 0 := by
  simpa [fderiv_eval_basisWeight hσ P x s] using
    hasDerivAt_eval_line hσ P (Params.basisWeight d N s) x

/-- Scalar `HasDerivAt` partial derivative along `w_s^t`. -/
theorem hasDerivAt_eval_dir {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (P : Params d N)
    (x : EuclideanSpace ℝ (Fin d)) (s : Fin N) (t : Fin d) :
    HasDerivAt (fun h : ℝ ↦ eval σ (P + h • Params.basisDir d N s t) x)
      (P.weights s * deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s) * x t) 0 := by
  simpa [fderiv_eval_basisDir hσ P x s t] using
    hasDerivAt_eval_line hσ P (Params.basisDir d N s t) x

/-- Scalar `HasDerivAt` partial derivative along `θ_s`. -/
theorem hasDerivAt_eval_bias {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (P : Params d N)
    (x : EuclideanSpace ℝ (Fin d)) (s : Fin N) :
    HasDerivAt (fun h : ℝ ↦ eval σ (P + h • Params.basisBias d N s) x)
      (P.weights s * deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s)) 0 := by
  simpa [fderiv_eval_basisBias hσ P x s] using
    hasDerivAt_eval_line hσ P (Params.basisBias d N s) x

/-- Second Fréchet derivative continuous bilinear map of `P ↦ eval σ P x` at `P`. -/
def evalSecondFDerivCLM (σ : ℝ → ℝ) (P : Params d N) (x : EuclideanSpace ℝ (Fin d)) :
    Params d N →L[ℝ] Params d N →L[ℝ] ℝ :=
  ∑ s : Fin N,
    (((deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s) • neuronPreActCLM d N s x).smulRight
        (Params.weightsCLM d N s)) +
      ((deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s) • Params.weightsCLM d N s +
        (P.weights s * deriv (deriv σ) (⟪P.dirs s, x⟫_ℝ + P.biases s)) •
          neuronPreActCLM d N s x).smulRight (neuronPreActCLM d N s x)))

/-- Evaluation formula for `evalSecondFDerivCLM`. -/
theorem evalSecondFDerivCLM_apply (σ : ℝ → ℝ) (P V W : Params d N)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalSecondFDerivCLM σ P x V W =
      ∑ s : Fin N,
        (V.weights s * deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s) * (⟪W.dirs s, x⟫_ℝ + W.biases s) +
          W.weights s * deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s) * (⟪V.dirs s, x⟫_ℝ + V.biases s) +
          P.weights s * deriv (deriv σ) (⟪P.dirs s, x⟫_ℝ + P.biases s) *
            (⟪V.dirs s, x⟫_ℝ + V.biases s) * (⟪W.dirs s, x⟫_ℝ + W.biases s)) := by
  simp only [evalSecondFDerivCLM, FunLike.coe_sum, Finset.sum_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Params.weightsCLM_apply, neuronPreActCLM_apply]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Second Fréchet derivative of `P ↦ eval σ P x` for `C^2` activations `σ`. -/
theorem hasFDerivAt_fderiv_eval_params {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (P : Params d N)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun Q : Params d N ↦ fderiv ℝ (fun R : Params d N ↦ eval σ R x) Q)
      (evalSecondFDerivCLM σ P x) P := by
  have hσ1 : Differentiable ℝ σ := hσ.differentiable (by norm_num)
  have hσ' : Differentiable ℝ (deriv σ) := hσ.differentiable_deriv_two
  have heq : (fun Q : Params d N ↦ fderiv ℝ (fun R : Params d N ↦ eval σ R x) Q) =
      fun Q ↦ ∑ s : Fin N,
        (σ (neuronPreActCLM d N s x Q) • Params.weightsCLM d N s +
          (Params.weightsCLM d N s Q * deriv σ (neuronPreActCLM d N s x Q)) •
            neuronPreActCLM d N s x) := by
    funext Q; rw [fderiv_eval_params Q x fun _ ↦ hσ1 _]
    simp [evalFirstFDerivCLM, neuronPreActCLM_apply]
  rw [heq]
  have hsum : HasFDerivAt
      (fun Q : Params d N ↦ ∑ s : Fin N,
        (σ (neuronPreActCLM d N s x Q) • Params.weightsCLM d N s +
          (Params.weightsCLM d N s Q * deriv σ (neuronPreActCLM d N s x Q)) •
            neuronPreActCLM d N s x))
      (∑ s : Fin N,
        (((deriv σ (neuronPreActCLM d N s x P) • neuronPreActCLM d N s x).smulRight
            (Params.weightsCLM d N s)) +
          ((Params.weightsCLM d N s P • (deriv (deriv σ) (neuronPreActCLM d N s x P) •
              neuronPreActCLM d N s x) +
            deriv σ (neuronPreActCLM d N s x P) • Params.weightsCLM d N s).smulRight
              (neuronPreActCLM d N s x)))) P := by
    refine HasFDerivAt.fun_sum (𝕜 := ℝ) fun s _ ↦ ?_
    have hz : HasFDerivAt (neuronPreActCLM d N s x) (neuronPreActCLM d N s x) P :=
      (neuronPreActCLM d N s x).hasFDerivAt
    have hact : HasFDerivAt (fun Q : Params d N ↦ σ (neuronPreActCLM d N s x Q))
        (deriv σ (neuronPreActCLM d N s x P) • neuronPreActCLM d N s x) P :=
      (hσ1 _).hasDerivAt.comp_hasFDerivAt P hz
    have hterm1 : HasFDerivAt
        (fun Q : Params d N ↦ σ (neuronPreActCLM d N s x Q) • Params.weightsCLM d N s)
        ((deriv σ (neuronPreActCLM d N s x P) • neuronPreActCLM d N s x).smulRight
          (Params.weightsCLM d N s)) P :=
      hact.smul_const (Params.weightsCLM d N s)
    have hderiv_act : HasFDerivAt (fun Q : Params d N ↦ deriv σ (neuronPreActCLM d N s x Q))
        (deriv (deriv σ) (neuronPreActCLM d N s x P) • neuronPreActCLM d N s x) P :=
      (hσ' _).hasDerivAt.comp_hasFDerivAt P hz
    have hprod : HasFDerivAt
        (fun Q : Params d N ↦ Params.weightsCLM d N s Q * deriv σ (neuronPreActCLM d N s x Q))
        (Params.weightsCLM d N s P • (deriv (deriv σ) (neuronPreActCLM d N s x P) •
            neuronPreActCLM d N s x) +
          deriv σ (neuronPreActCLM d N s x P) • Params.weightsCLM d N s) P :=
      (Params.weightsCLM d N s).hasFDerivAt.mul hderiv_act
    exact hterm1.add (hprod.smul_const (neuronPreActCLM d N s x))
  refine hsum.congr_fderiv ?_
  ext V W
  simp only [evalSecondFDerivCLM_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Params.weightsCLM_apply, neuronPreActCLM_apply]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Exact second Fréchet derivative / `iteratedFDeriv ℝ 2` of `Q ↦ eval σ Q x`. -/
theorem iteratedFDeriv_two_eval_params {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (P V W : Params d N)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 (fun Q : Params d N ↦ eval σ Q x) P ![V, W] =
      evalSecondFDerivCLM σ P x V W := by
  rw [iteratedFDeriv_two_apply]
  exact congrArg (fun T : Params d N →L[ℝ] Params d N →L[ℝ] ℝ ↦ T V W)
    (hasFDerivAt_fderiv_eval_params hσ P x).fderiv

private lemma sum_eq_ite_pair {N : ℕ} (s s' : Fin N) (f : Fin N → ℝ) (v : ℝ)
    (h0 : ∀ r, r ≠ s ∨ r ≠ s' → f r = 0) (hv : s = s' → f s = v) :
    ∑ r : Fin N, f r = if s = s' then v else 0 := by
  by_cases hss' : s = s'
  · simp only [hss', ite_true]
    rw [Finset.sum_eq_single s (fun r _ hr ↦ h0 r (Or.inl hr)) (by simp), hv hss']
  · simp only [hss', ite_false]
    exact Finset.sum_eq_zero fun r _ ↦ by
      by_cases hrs : r = s
      · exact h0 r (Or.inr (hrs ▸ hss'))
      · exact h0 r (Or.inl hrs)

/-- Block (1) of the Hessian of `P ↦ eval σ P x`: `∂² / (∂α_s ∂α_{s'}) = 0`. -/
@[simp] theorem secondFDeriv_eval_basisWeight_basisWeight {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    (P : Params d N) (x : EuclideanSpace ℝ (Fin d)) (s s' : Fin N) :
    iteratedFDeriv ℝ 2 (fun Q : Params d N ↦ eval σ Q x) P
      ![Params.basisWeight d N s, Params.basisWeight d N s'] = 0 := by
  rw [iteratedFDeriv_two_eval_params hσ, evalSecondFDerivCLM_apply]; simp

/-- Block (2) of the Hessian of `P ↦ eval σ P x`: `∂² / (∂α_s ∂w_{s'}^{t'})`. -/
@[simp] theorem secondFDeriv_eval_basisWeight_basisDir {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    (P : Params d N) (x : EuclideanSpace ℝ (Fin d)) (s s' : Fin N) (t' : Fin d) :
    iteratedFDeriv ℝ 2 (fun Q : Params d N ↦ eval σ Q x) P
      ![Params.basisWeight d N s, Params.basisDir d N s' t'] =
      if s = s' then deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s) * x t' else 0 := by
  rw [iteratedFDeriv_two_eval_params hσ, evalSecondFDerivCLM_apply]
  refine sum_eq_ite_pair s s' _ _ (fun r hr ↦ by rcases hr with h | h <;> simp [h]) ?_
  intro h; subst h; simp [inner_single_one_left]

/-- Block (3) of the Hessian of `P ↦ eval σ P x`: `∂² / (∂α_s ∂θ_{s'})`. -/
@[simp] theorem secondFDeriv_eval_basisWeight_basisBias {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    (P : Params d N) (x : EuclideanSpace ℝ (Fin d)) (s s' : Fin N) :
    iteratedFDeriv ℝ 2 (fun Q : Params d N ↦ eval σ Q x) P
      ![Params.basisWeight d N s, Params.basisBias d N s'] =
      if s = s' then deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s) else 0 := by
  rw [iteratedFDeriv_two_eval_params hσ, evalSecondFDerivCLM_apply]
  refine sum_eq_ite_pair s s' _ _ (fun r hr ↦ by rcases hr with h | h <;> simp [h]) ?_
  intro h; subst h; simp

/-- Block (4) of the Hessian of `P ↦ eval σ P x`: `∂² / (∂w_s^t ∂w_{s'}^{t'})`. -/
@[simp] theorem secondFDeriv_eval_basisDir_basisDir {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    (P : Params d N) (x : EuclideanSpace ℝ (Fin d)) (s s' : Fin N) (t t' : Fin d) :
    iteratedFDeriv ℝ 2 (fun Q : Params d N ↦ eval σ Q x) P
      ![Params.basisDir d N s t, Params.basisDir d N s' t'] =
      if s = s' then
        P.weights s * deriv (deriv σ) (⟪P.dirs s, x⟫_ℝ + P.biases s) * x t * x t'
      else 0 := by
  rw [iteratedFDeriv_two_eval_params hσ, evalSecondFDerivCLM_apply]
  refine sum_eq_ite_pair s s' _ _ (fun r hr ↦ by rcases hr with h | h <;> simp [h]) ?_
  intro h; subst h; simp [inner_single_one_left, mul_assoc]

/-- Block (5) of the Hessian of `P ↦ eval σ P x`: `∂² / (∂w_s^t ∂θ_{s'})`. -/
@[simp] theorem secondFDeriv_eval_basisDir_basisBias {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    (P : Params d N) (x : EuclideanSpace ℝ (Fin d)) (s s' : Fin N) (t : Fin d) :
    iteratedFDeriv ℝ 2 (fun Q : Params d N ↦ eval σ Q x) P
      ![Params.basisDir d N s t, Params.basisBias d N s'] =
      if s = s' then
        P.weights s * deriv (deriv σ) (⟪P.dirs s, x⟫_ℝ + P.biases s) * x t
      else 0 := by
  rw [iteratedFDeriv_two_eval_params hσ, evalSecondFDerivCLM_apply]
  refine sum_eq_ite_pair s s' _ _ (fun r hr ↦ by rcases hr with h | h <;> simp [h]) ?_
  intro h; subst h; simp [inner_single_one_left]

/-- Block (6) of the Hessian of `P ↦ eval σ P x`: `∂² / (∂θ_s ∂θ_{s'})`. -/
@[simp] theorem secondFDeriv_eval_basisBias_basisBias {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ)
    (P : Params d N) (x : EuclideanSpace ℝ (Fin d)) (s s' : Fin N) :
    iteratedFDeriv ℝ 2 (fun Q : Params d N ↦ eval σ Q x) P
      ![Params.basisBias d N s, Params.basisBias d N s'] =
      if s = s' then
        P.weights s * deriv (deriv σ) (⟪P.dirs s, x⟫_ℝ + P.biases s)
      else 0 := by
  rw [iteratedFDeriv_two_eval_params hσ, evalSecondFDerivCLM_apply]
  refine sum_eq_ite_pair s s' _ _ (fun r hr ↦ by rcases hr with h | h <;> simp [h]) ?_
  intro h; subst h; simp

/-- Continuous linear map embedding neuron pre-activation into `C(unitCube d, ℝ)`. -/
def affineNeuronC (d N : ℕ) (s : Fin N) : Params d N →L[ℝ] C(↥(unitCube d), ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun P ↦ ⟨fun x ↦ ⟪P.dirs s, x.1⟫_ℝ + P.biases s, by fun_prop⟩
      map_add' := fun P Q ↦ by ext x; simp [inner_add_left]; ring
      map_smul' := fun c P ↦ by ext x; simp [inner_smul_left]; ring }
    (Real.sqrt d + 1)
    fun P ↦ by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
      simp only [Real.norm_eq_abs]
      calc |⟪P.dirs s, x.1⟫_ℝ + P.biases s|
          ≤ |⟪P.dirs s, x.1⟫_ℝ| + |P.biases s| := abs_add_le _ _
        _ ≤ ‖P.dirs s‖ * ‖x.1‖ + |P.biases s| := by gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ ‖P‖ * Real.sqrt d + ‖P‖ := by
            gcongr
            · exact Params.norm_dirs_le_norm P s
            · exact norm_le_sqrt_of_mem_unitCube x.2
            · exact Params.abs_biases_le_norm P s
        _ = (Real.sqrt d + 1) * ‖P‖ := by ring

@[simp] lemma affineNeuronC_apply (d N : ℕ) (s : Fin N) (P : Params d N) (x : ↥(unitCube d)) :
    affineNeuronC d N s P x = ⟪P.dirs s, x.1⟫_ℝ + P.biases s := rfl

/-- Regularity of `evalC σ hσ : Params d N → C(unitCube d, ℝ)` for `ContDiff ℝ n σ`. -/
theorem contDiff_evalC {n : ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (n : ℕ∞ω) σ) :
    ContDiff ℝ (n : ℕ∞ω) (evalC σ hσ.continuous (d := d) (N := N)) := by
  have hev : evalC σ hσ.continuous (d := d) (N := N) = fun P ↦
      ∑ s : Fin N, Params.weightsCLM d N s P •
        ((⟨σ, hσ.continuous⟩ : C(ℝ, ℝ)).comp (affineNeuronC d N s P)) := by
    funext P; ext x; simp [evalC, eval_def, ridgeAtom_def]
  rw [hev]
  refine ContDiff.sum fun s _ ↦ ?_
  have hcomp : ContDiff ℝ (n : ℕ∞ω)
      (fun g : C(↥(unitCube d), ℝ) ↦ (⟨σ, hσ.continuous⟩ : C(ℝ, ℝ)).comp g) :=
    ContinuousMap.contDiff_postcomp n ⟨σ, hσ.continuous⟩ hσ
  exact (Params.weightsCLM d N s).contDiff.smul (hcomp.comp (affineNeuronC d N s).contDiff)

/-- **`ContDiff` regularity of `evalL2 σ hσ : Params d N → Lp ℝ 2 (unitCubeVolume d)`**. -/
theorem contDiff_evalL2 {n : ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (n : ℕ∞ω) σ) :
    ContDiff ℝ (n : ℕ∞ω) (evalL2 σ hσ.continuous (d := d) (N := N)) := by
  have heq : evalL2 σ hσ.continuous (d := d) (N := N) =
      fun P ↦ unitCubeToLp d (evalC σ hσ.continuous P) :=
    funext fun P ↦ (unitCubeToLp_evalC σ hσ.continuous P).symm
  rw [heq]
  exact (unitCubeToLp d).contDiff.comp (contDiff_evalC hσ)

/-- For `C^2` activations `σ`, `evalL2 σ hσ` is `C^2`, hence `fderiv ℝ (evalL2 σ hσ)` is
`C^1`. -/
theorem contDiff_fderiv_evalL2 {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) :
    ContDiff ℝ 1 (fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N))) :=
  (contDiff_evalL2 (n := 2) hσ).fderiv_right (by norm_num)

/-- For `C^2` activations `σ`, `fderiv ℝ (evalL2 σ hσ)` is locally Lipschitz. -/
theorem locallyLipschitz_fderiv_evalL2 {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) :
    LocallyLipschitz (fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N))) :=
  (contDiff_fderiv_evalL2 hσ).locallyLipschitz

/-- Continuous linear map representing the Fréchet derivative of `evalC σ hσ` at `P`. -/
def evalCFDerivCLM {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (P : Params d N) :
    Params d N →L[ℝ] C(↥(unitCube d), ℝ) :=
  ∑ s : Fin N,
    (((ContinuousLinearMap.id ℝ ℝ).smulRight ((⟨σ, hσ.continuous⟩ : C(ℝ, ℝ)).comp
        (affineNeuronC d N s P))).comp (Params.weightsCLM d N s) +
      (P.weights s • ((ContinuousMap.applyContinuousLinearMap
        ((⟨fderiv ℝ σ, hσ.continuous_fderiv one_ne_zero⟩ : C(ℝ, ℝ →L[ℝ] ℝ)).comp
          (affineNeuronC d N s P))).comp (affineNeuronC d N s))))

private lemma hasFDerivAt_evalC {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (P : Params d N) :
    HasFDerivAt (evalC σ hσ.continuous (d := d) (N := N)) (evalCFDerivCLM hσ P) P := by
  have hev : evalC σ hσ.continuous (d := d) (N := N) = fun Q : Params d N ↦
      ∑ s : Fin N, Params.weightsCLM d N s Q •
        ((⟨σ, hσ.continuous⟩ : C(ℝ, ℝ)).comp (affineNeuronC d N s Q)) := by
    funext Q; ext x; simp [evalC, eval_def, ridgeAtom_def]
  rw [hev]
  have hterm : ∀ s : Fin N, HasFDerivAt
      (fun Q : Params d N ↦
        Params.weightsCLM d N s Q • ((⟨σ, hσ.continuous⟩ : C(ℝ, ℝ)).comp (affineNeuronC d N s Q)))
      (((ContinuousLinearMap.id ℝ ℝ).smulRight ((⟨σ, hσ.continuous⟩ : C(ℝ, ℝ)).comp
          (affineNeuronC d N s P))).comp (Params.weightsCLM d N s) +
        (P.weights s • ((ContinuousMap.applyContinuousLinearMap
          ((⟨fderiv ℝ σ, hσ.continuous_fderiv one_ne_zero⟩ : C(ℝ, ℝ →L[ℝ] ℝ)).comp
            (affineNeuronC d N s P))).comp (affineNeuronC d N s)))) P := by
    intro s
    have hw : HasFDerivAt (Params.weightsCLM d N s) (Params.weightsCLM d N s) P :=
      (Params.weightsCLM d N s).hasFDerivAt
    have hpost : HasFDerivAt
        (fun Q : Params d N ↦ (⟨σ, hσ.continuous⟩ : C(ℝ, ℝ)).comp (affineNeuronC d N s Q))
        ((ContinuousMap.applyContinuousLinearMap
          ((⟨fderiv ℝ σ, hσ.continuous_fderiv one_ne_zero⟩ : C(ℝ, ℝ →L[ℝ] ℝ)).comp
            (affineNeuronC d N s P))).comp (affineNeuronC d N s)) P :=
      (ContinuousMap.hasFDerivAt_postcomp ⟨σ, hσ.continuous⟩ hσ (affineNeuronC d N s P)).comp P
        (affineNeuronC d N s).hasFDerivAt
    refine (hw.smul hpost).congr_fderiv ?_
    ext V x
    simp; ring
  exact HasFDerivAt.fun_sum (𝕜 := ℝ) fun s _ ↦ hterm s

/-- Continuous linear map representing the Fréchet derivative of `evalL2 σ hσ` at `P`
for `C^1` `σ`. -/
def evalL2FDerivCLM {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (P : Params d N) :
    Params d N →L[ℝ] Lp ℝ 2 (unitCubeVolume d) :=
  (unitCubeToLp d).comp (evalCFDerivCLM hσ P)

/-- Explicit Fréchet derivative theorem `HasFDerivAt (evalL2 σ hσ)` for `C^1` activations. -/
theorem hasFDerivAt_evalL2 {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (P : Params d N) :
    HasFDerivAt (evalL2 σ hσ.continuous (d := d) (N := N)) (evalL2FDerivCLM hσ P) P := by
  have heq : evalL2 σ hσ.continuous (d := d) (N := N) =
      (unitCubeToLp d) ∘ (evalC σ hσ.continuous (d := d) (N := N)) :=
    funext fun Q ↦ (unitCubeToLp_evalC σ hσ.continuous Q).symm
  rw [heq]
  exact (unitCubeToLp d).hasFDerivAt.comp P (hasFDerivAt_evalC hσ P)

/-- Pointwise a.e. identification of `fderiv ℝ (evalL2 σ hσ) P V` with
`evalFirstFDerivCLM σ P x V`. -/
theorem fderiv_evalL2_apply_ae {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (P V : Params d N) :
    (fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P V :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[unitCubeVolume d]
      fun x ↦ evalFirstFDerivCLM σ P x V := by
  rw [(hasFDerivAt_evalL2 hσ P).fderiv, evalL2FDerivCLM, ContinuousLinearMap.comp_apply]
  filter_upwards [unitCubeToLp_ae_on (evalCFDerivCLM hσ P V)] with x ⟨_, hx⟩
  rw [hx]
  simp only [evalCFDerivCLM, FunLike.coe_sum, Finset.sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, Params.weightsCLM_apply, ContinuousMap.coe_sum,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, affineNeuronC_apply, evalFirstFDerivCLM_apply, smul_eq_mul, smul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [ContinuousMap.applyContinuousLinearMap_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, affineNeuronC_apply, fderiv_eq_smul_deriv, smul_eq_mul]
  ring

/-- Explicit `L^2([0, 1]^d)` partial derivative with respect to output weight `α_s`. -/
def partialWeightL2 {σ : ℝ → ℝ} (hσ : Continuous σ) (P : Params d N) (s : Fin N) :
    Lp ℝ 2 (unitCubeVolume d) :=
  ridgeAtomL2 σ hσ (P.dirs s) (P.biases s)

/-- Definitional equation for `ShallowNetwork.partialWeightL2`. -/
theorem partialWeightL2_def {σ : ℝ → ℝ} (hσ : Continuous σ) (P : Params d N) (s : Fin N) :
    partialWeightL2 hσ P s = ridgeAtomL2 σ hσ (P.dirs s) (P.biases s) := rfl

/-- Almost-everywhere evaluation of `partialWeightL2`. -/
theorem partialWeightL2_ae {σ : ℝ → ℝ} (hσ : Continuous σ) (P : Params d N) (s : Fin N) :
    (partialWeightL2 hσ P s : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[unitCubeVolume d]
      ridgeAtom σ (P.dirs s) (P.biases s) :=
  ridgeAtomL2_ae σ hσ (P.dirs s) (P.biases s)

/-- Continuity of the integrand for `partialDirL2`. -/
lemma continuous_partialDir {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (P : Params d N)
    (s : Fin N) (t : Fin d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      P.weights s * deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s) * x t) :=
  (continuous_const.mul ((hσ.continuous_deriv le_rfl).comp
    ((continuous_const.inner continuous_id).add continuous_const))).mul
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) t)

/-- Explicit `L^2([0, 1]^d)` partial derivative with respect to direction coordinate `w_s^t`. -/
def partialDirL2 {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (P : Params d N) (s : Fin N) (t : Fin d) :
    Lp ℝ 2 (unitCubeVolume d) :=
  (continuous_memLp_unitCubeVolume (continuous_partialDir hσ P s t)).toLp _

/-- Almost-everywhere evaluation of `partialDirL2`. -/
theorem partialDirL2_ae {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (P : Params d N) (s : Fin N)
    (t : Fin d) :
    (partialDirL2 hσ P s t : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[unitCubeVolume d]
      fun x ↦ P.weights s * deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s) * x t :=
  (continuous_memLp_unitCubeVolume (continuous_partialDir hσ P s t)).coeFn_toLp

/-- Continuity of the integrand for `partialBiasL2`. -/
lemma continuous_partialBias {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (P : Params d N)
    (s : Fin N) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      P.weights s * deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s)) :=
  continuous_const.mul ((hσ.continuous_deriv le_rfl).comp
    ((continuous_const.inner continuous_id).add continuous_const))

/-- Explicit `L^2([0, 1]^d)` partial derivative with respect to hidden bias `θ_s`. -/
def partialBiasL2 {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (P : Params d N) (s : Fin N) :
    Lp ℝ 2 (unitCubeVolume d) :=
  (continuous_memLp_unitCubeVolume (continuous_partialBias hσ P s)).toLp _

/-- Almost-everywhere evaluation of `partialBiasL2`. -/
theorem partialBiasL2_ae {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (P : Params d N) (s : Fin N) :
    (partialBiasL2 hσ P s : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[unitCubeVolume d]
      fun x ↦ P.weights s * deriv σ (⟪P.dirs s, x⟫_ℝ + P.biases s) :=
  (continuous_memLp_unitCubeVolume (continuous_partialBias hσ P s)).coeFn_toLp

/-- `fderiv ℝ (evalL2 σ hσ) P (basisWeight s) = partialWeightL2 hσ P s`. -/
theorem fderiv_evalL2_basisWeight {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (P : Params d N)
    (s : Fin N) :
    fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P (Params.basisWeight d N s) =
      partialWeightL2 hσ.continuous P s := by
  have hdiff : Differentiable ℝ σ := hσ.differentiable one_ne_zero
  simp only [partialWeightL2]
  ext1
  filter_upwards [fderiv_evalL2_apply_ae hσ P (Params.basisWeight d N s),
    ridgeAtomL2_ae σ hσ.continuous (P.dirs s) (P.biases s)] with x h1 h2
  rw [h1, h2, ← fderiv_eval_params P x (fun _ ↦ hdiff _),
    fderiv_eval_basisWeight hdiff P x s, ridgeAtom_def]

/-- `fderiv ℝ (evalL2 σ hσ) P (basisDir s t) = partialDirL2 hσ P s t`. -/
theorem fderiv_evalL2_basisDir {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (P : Params d N)
    (s : Fin N) (t : Fin d) :
    fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P (Params.basisDir d N s t) =
      partialDirL2 hσ P s t := by
  have hdiff : Differentiable ℝ σ := hσ.differentiable one_ne_zero
  simp only [partialDirL2]
  ext1
  filter_upwards [fderiv_evalL2_apply_ae hσ P (Params.basisDir d N s t),
    (continuous_memLp_unitCubeVolume (continuous_partialDir hσ P s t)).coeFn_toLp] with x h1 h2
  rw [h1, h2, ← fderiv_eval_params P x (fun _ ↦ hdiff _), fderiv_eval_basisDir hdiff P x s t]

/-- `fderiv ℝ (evalL2 σ hσ) P (basisBias s) = partialBiasL2 hσ P s`. -/
theorem fderiv_evalL2_basisBias {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (P : Params d N)
    (s : Fin N) :
    fderiv ℝ (evalL2 σ hσ.continuous (d := d) (N := N)) P (Params.basisBias d N s) =
      partialBiasL2 hσ P s := by
  have hdiff : Differentiable ℝ σ := hσ.differentiable one_ne_zero
  simp only [partialBiasL2]
  ext1
  filter_upwards [fderiv_evalL2_apply_ae hσ P (Params.basisBias d N s),
    (continuous_memLp_unitCubeVolume (continuous_partialBias hσ P s)).coeFn_toLp] with x h1 h2
  rw [h1, h2, ← fderiv_eval_params P x (fun _ ↦ hdiff _), fderiv_eval_basisBias hdiff P x s]

end ParameterCalculus

end ShallowNetwork

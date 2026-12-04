module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Cadlag

/-!
# Compact-Interval Skorokhod Space $D([0, T], E)$ and the $J_1$ Metric

This module develops the general compact-interval Skorokhod space $D([0, T], E)$ of càdlàg paths
from $[0, T]$ (for any $T \in \mathbb{R}_{\ge 0}$) into an arbitrary topological or metric space
$E$, equipped with the Skorokhod $J_1$ metric and its Borel $\sigma$-algebra, using standard Lean
axioms.

## Main declarations

- `ProbabilityTheory.IccT`: abbreviation for the compact interval `Set.Icc (0 : ℝ) (T : ℝ)`.
- `ProbabilityTheory.SkorokhodIcc`: the type of càdlàg paths `[0, T] → E`, with `FunLike`,
  extensionality, constant paths (`const`), continuous-path embedding (`ofContinuous`), point
  evaluation (`eval`), continuous pushforward (`map`), and `IsContinuousPath`.
- `ProbabilityTheory.TimeChangeIcc`: the group of strictly increasing homeomorphisms of `[0, T]`
  fixing both endpoints `0` and `T`.
- `ProbabilityTheory.timeChangeIccDist`, `ProbabilityTheory.skorokhodIccSupDist`,
  `ProbabilityTheory.skorokhodIccJ1Cost`, `ProbabilityTheory.skorokhodIccJ1Dist`: the Skorokhod
  $J_1$ distortion, supremum distance, cost, and metric on `SkorokhodIcc T E`.
- `ProbabilityTheory.SkorokhodIcc.instMetricSpace`,
  `ProbabilityTheory.SkorokhodIcc.instMeasurableSpace`,
  `ProbabilityTheory.SkorokhodIcc.instBorelSpace`: metric and Borel measurable space structures.
- `ProbabilityTheory.SkorokhodIcc.dist_le_supDist`,
  `ProbabilityTheory.SkorokhodIcc.continuous_ofContinuous`,
  `ProbabilityTheory.SkorokhodIcc.continuous_eval_at_zero`,
  `ProbabilityTheory.SkorokhodIcc.continuous_eval_at_end`,
  `ProbabilityTheory.SkorokhodIcc.continuousAt_eval_of_continuousAt`,
  `ProbabilityTheory.SkorokhodIcc.continuous_const`: topological bridge theorems.
- `ProbabilityTheory.SkorokhodIcc.stepHalfIcc`,
  `ProbabilityTheory.SkorokhodIcc.dist_stepHalfIcc_const_zero_pos`,
  `ProbabilityTheory.SkorokhodIcc.not_isCadlag_strictStepHalfIcc`: positive and negative witnesses.
-/

open Filter Metric Set
open scoped NNReal Topology

public section

namespace ProbabilityTheory

/-- The compact real interval `[0, T]` for `T : ℝ≥0`. -/
abbrev IccT (T : ℝ≥0) : Type := Set.Icc (0 : ℝ) (T : ℝ)

/-! ### Càdlàg paths on `[0, T]` -/

/-- The Skorokhod space $D([0, T], E)$ of càdlàg paths from `[0, T]` into a topological space `E`.
-/
structure SkorokhodIcc (T : ℝ≥0) (E : Type*) [TopologicalSpace E] where
  /-- The underlying path `[0, T] → E`. -/
  toFun : Set.Icc (0 : ℝ) (T : ℝ) → E
  /-- The càdlàg property of `toFun`. -/
  isCadlag' : IsCadlag toFun

namespace SkorokhodIcc

section Topological

variable {T : ℝ≥0} {E : Type*} [TopologicalSpace E]

/-- Coercion of a compact-interval càdlàg path to a function `[0, T] → E`. -/
instance instFunLike : FunLike (SkorokhodIcc T E) (Set.Icc (0 : ℝ) (T : ℝ)) E where
  coe x := x.toFun
  coe_injective x y h := by cases x; cases y; congr

@[simp]
lemma toFun_eq_coe (x : SkorokhodIcc T E) : x.toFun = x := rfl

@[simp]
lemma coe_mk (f : Set.Icc (0 : ℝ) (T : ℝ) → E) (hf : IsCadlag f) :
    ⇑(⟨f, hf⟩ : SkorokhodIcc T E) = f := rfl

/-- Two paths in `SkorokhodIcc T E` are equal if they agree pointwise on `[0, T]`. -/
@[ext]
lemma ext {x y : SkorokhodIcc T E} (h : ∀ t : Set.Icc (0 : ℝ) (T : ℝ), x t = y t) : x = y :=
  DFunLike.ext x y h

/-- Every element of `SkorokhodIcc T E` is càdlàg. -/
lemma isCadlag (x : SkorokhodIcc T E) : IsCadlag x := x.isCadlag'

/-- Every element of `SkorokhodIcc T E` is right-continuous. -/
lemma isRightContinuous (x : SkorokhodIcc T E) : IsRightContinuous x :=
  x.isCadlag'.isRightContinuous

/-- Constant path in `SkorokhodIcc T E` with value `c : E`. -/
@[expose] def const (c : E) : SkorokhodIcc T E where
  toFun _ := c
  isCadlag' := IsCadlag.const

lemma const_def (c : E) : (const (T := T) c : Set.Icc (0 : ℝ) (T : ℝ) → E) = fun _ ↦ c := rfl

@[simp]
lemma const_apply (c : E) (t : Set.Icc (0 : ℝ) (T : ℝ)) : const c t = c := rfl

/-- `SkorokhodIcc T E` is inhabited whenever `E` is inhabited. -/
instance instInhabited [Inhabited E] : Inhabited (SkorokhodIcc T E) := ⟨const default⟩

/-- `SkorokhodIcc T E` is nontrivial whenever `E` is nontrivial. -/
instance instNontrivial [Nontrivial E] : Nontrivial (SkorokhodIcc T E) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  refine ⟨const a, const b, fun h ↦ hab ?_⟩
  simpa using congrArg (fun x : SkorokhodIcc T E ↦ x ⟨0, left_mem_Icc.mpr T.coe_nonneg⟩) h

/-- Canonical inclusion of continuous paths `C([0, T], E)` into `SkorokhodIcc T E`. -/
@[expose] def ofContinuous (f : C(Set.Icc (0 : ℝ) (T : ℝ), E)) : SkorokhodIcc T E where
  toFun := f
  isCadlag' := f.continuous.isCadlag

lemma ofContinuous_def (f : C(Set.Icc (0 : ℝ) (T : ℝ), E)) :
    (ofContinuous f : Set.Icc (0 : ℝ) (T : ℝ) → E) = f := rfl

@[simp]
lemma ofContinuous_apply (f : C(Set.Icc (0 : ℝ) (T : ℝ), E)) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    ofContinuous f t = f t := rfl

lemma coe_ofContinuous (f : C(Set.Icc (0 : ℝ) (T : ℝ), E)) : ⇑(ofContinuous f) = ⇑f := rfl

/-- Point evaluation of a path in `SkorokhodIcc T E` at a time `t ∈ [0, T]`. -/
@[expose] def eval (t : Set.Icc (0 : ℝ) (T : ℝ)) (x : SkorokhodIcc T E) : E := x t

lemma eval_def (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    eval (T := T) (E := E) t = fun x ↦ x t := rfl

@[simp]
lemma eval_apply (t : Set.Icc (0 : ℝ) (T : ℝ)) (x : SkorokhodIcc T E) : eval t x = x t := rfl

/-- Post-composition of a path in `SkorokhodIcc T E` by a continuous map `g : E → F`. -/
@[expose] def map {F : Type*} [TopologicalSpace F] (g : E → F) (hg : Continuous g)
    (x : SkorokhodIcc T E) : SkorokhodIcc T F where
  toFun := g ∘ x
  isCadlag' := x.isCadlag.continuous_comp hg

lemma map_def {F : Type*} [TopologicalSpace F] (g : E → F) (hg : Continuous g)
    (x : SkorokhodIcc T E) : (x.map g hg : Set.Icc (0 : ℝ) (T : ℝ) → F) = g ∘ x := rfl

@[simp]
lemma map_apply {F : Type*} [TopologicalSpace F] (g : E → F) (hg : Continuous g)
    (x : SkorokhodIcc T E) (t : Set.Icc (0 : ℝ) (T : ℝ)) : x.map g hg t = g (x t) := rfl

@[simp]
lemma map_id (x : SkorokhodIcc T E) : x.map id continuous_id = x := by
  ext t; rfl

lemma map_comp {F G : Type*} [TopologicalSpace F] [TopologicalSpace G]
    (h : F → G) (hh : Continuous h) (g : E → F) (hg : Continuous g) (x : SkorokhodIcc T E) :
    (x.map g hg).map h hh = x.map (h ∘ g) (hh.comp hg) := by
  ext t; rfl

/-- Predicate stating that a path in `SkorokhodIcc T E` is continuous on `[0, T]`. -/
@[expose] def IsContinuousPath (x : SkorokhodIcc T E) : Prop := Continuous x

lemma isContinuousPath_def :
    IsContinuousPath (T := T) (E := E) = fun x : SkorokhodIcc T E ↦ Continuous x := rfl

@[simp]
lemma isContinuousPath_iff (x : SkorokhodIcc T E) : IsContinuousPath x ↔ Continuous x := Iff.rfl

/-- Every path coming from `ofContinuous` satisfies `IsContinuousPath`. -/
lemma isContinuousPath_ofContinuous (f : C(Set.Icc (0 : ℝ) (T : ℝ), E)) :
    IsContinuousPath (ofContinuous f) :=
  f.continuous

end Topological

end SkorokhodIcc

/-! ### Order-preserving time changes on `[0, T]` -/

/-- The group of strictly increasing homeomorphisms (time changes) of `[0, T]`. -/
structure TimeChangeIcc (T : ℝ≥0) extends
    Set.Icc (0 : ℝ) (T : ℝ) ≃ₜ Set.Icc (0 : ℝ) (T : ℝ) where
  /-- A time change is strictly increasing on `[0, T]`. -/
  strictMono' : StrictMono toFun

namespace TimeChangeIcc

variable {T : ℝ≥0}

/-- Coercion of a time change on `[0, T]` to a function `[0, T] → [0, T]`. -/
instance instFunLike : FunLike (TimeChangeIcc T) (Set.Icc (0 : ℝ) (T : ℝ))
    (Set.Icc (0 : ℝ) (T : ℝ)) where
  coe lam := lam.toHomeomorph
  coe_injective lam mu h := by
    cases lam; cases mu; congr; exact DFunLike.coe_injective h

@[simp]
lemma mk_apply (h : Set.Icc (0 : ℝ) (T : ℝ) ≃ₜ Set.Icc (0 : ℝ) (T : ℝ)) (hs : StrictMono h)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) : (⟨h, hs⟩ : TimeChangeIcc T) t = h t := rfl

/-- Two time changes on `[0, T]` are equal if they agree pointwise. -/
@[ext]
lemma ext {lam mu : TimeChangeIcc T}
    (h : ∀ t : Set.Icc (0 : ℝ) (T : ℝ), lam t = mu t) : lam = mu :=
  DFunLike.ext lam mu h

/-- Every time change on `[0, T]` is strictly increasing. -/
lemma strictMono (lam : TimeChangeIcc T) : StrictMono lam := lam.strictMono'

/-- Every time change on `[0, T]` is monotone. -/
lemma monotone (lam : TimeChangeIcc T) : Monotone lam := lam.strictMono.monotone

/-- Every time change on `[0, T]` is continuous. -/
@[continuity, fun_prop]
lemma continuous (lam : TimeChangeIcc T) : Continuous lam := lam.toHomeomorph.continuous

/-- Every time change on `[0, T]` is bijective. -/
lemma bijective (lam : TimeChangeIcc T) : Function.Bijective lam := lam.toHomeomorph.bijective

/-- Every time change on `[0, T]` is injective. -/
lemma injective (lam : TimeChangeIcc T) : Function.Injective lam := lam.strictMono.injective

/-- Every time change on `[0, T]` is surjective. -/
lemma surjective (lam : TimeChangeIcc T) : Function.Surjective lam := lam.bijective.2

/-- Every time change on `[0, T]` fixes the left endpoint `0`. -/
@[simp]
lemma apply_zero (lam : TimeChangeIcc T) :
    lam ⟨0, left_mem_Icc.mpr T.coe_nonneg⟩ = ⟨0, left_mem_Icc.mpr T.coe_nonneg⟩ := by
  let z : Set.Icc (0 : ℝ) (T : ℝ) := ⟨0, left_mem_Icc.mpr T.coe_nonneg⟩
  have hle : z ≤ lam.toHomeomorph.symm z := (lam.toHomeomorph.symm z).2.1
  have h1 : lam z ≤ z := (lam.monotone hle).trans_eq (lam.toHomeomorph.apply_symm_apply z)
  have h2 : z ≤ lam z := (lam z).2.1
  exact le_antisymm h1 h2

/-- Every time change on `[0, T]` fixes the right endpoint `T`. -/
@[simp]
lemma apply_end (lam : TimeChangeIcc T) :
    lam ⟨(T : ℝ), right_mem_Icc.mpr T.coe_nonneg⟩ =
      ⟨(T : ℝ), right_mem_Icc.mpr T.coe_nonneg⟩ := by
  let e : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(T : ℝ), right_mem_Icc.mpr T.coe_nonneg⟩
  have hle : lam.toHomeomorph.symm e ≤ e := (lam.toHomeomorph.symm e).2.2
  have h1 : e ≤ lam e := (lam.toHomeomorph.apply_symm_apply e).symm.trans_le (lam.monotone hle)
  have h2 : lam e ≤ e := (lam e).2.2
  exact le_antisymm h2 h1

/-- The identity time change on `[0, T]`. -/
@[expose] def refl : TimeChangeIcc T where
  toHomeomorph := Homeomorph.refl (Set.Icc (0 : ℝ) (T : ℝ))
  strictMono' := strictMono_id

/-- Identity element of `TimeChangeIcc T`. -/
instance instOne : One (TimeChangeIcc T) := ⟨refl⟩

/-- `TimeChangeIcc T` is inhabited by the identity time change. -/
instance instInhabited : Inhabited (TimeChangeIcc T) := ⟨1⟩

@[simp]
lemma one_apply (t : Set.Icc (0 : ℝ) (T : ℝ)) : (1 : TimeChangeIcc T) t = t := rfl

@[simp]
lemma refl_apply (t : Set.Icc (0 : ℝ) (T : ℝ)) : (refl (T := T)) t = t := rfl

/-- Composition of two time changes on `[0, T]`. -/
@[expose] def comp (lam mu : TimeChangeIcc T) : TimeChangeIcc T where
  toHomeomorph := mu.toHomeomorph.trans lam.toHomeomorph
  strictMono' := lam.strictMono.comp mu.strictMono

/-- Multiplication on `TimeChangeIcc T` given by composition. -/
instance instMul : Mul (TimeChangeIcc T) := ⟨comp⟩

@[simp]
lemma mul_apply (lam mu : TimeChangeIcc T) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    (lam * mu) t = lam (mu t) := rfl

@[simp]
lemma comp_apply (lam mu : TimeChangeIcc T) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    comp lam mu t = lam (mu t) := rfl

/-- The inverse of a time change on `[0, T]` is strictly increasing. -/
lemma strictMono_symm (lam : TimeChangeIcc T) : StrictMono lam.toHomeomorph.symm := by
  intro a b hab
  by_contra hnot
  have hba : b ≤ a :=
    (lam.toHomeomorph.apply_symm_apply b).symm.trans_le
      ((lam.monotone (not_lt.mp hnot)).trans_eq (lam.toHomeomorph.apply_symm_apply a))
  exact not_le_of_gt hab hba

/-- The inverse time change on `[0, T]`. -/
@[expose] def symm (lam : TimeChangeIcc T) : TimeChangeIcc T where
  toHomeomorph := lam.toHomeomorph.symm
  strictMono' := strictMono_symm lam

/-- Inversion on `TimeChangeIcc T`. -/
instance instInv : Inv (TimeChangeIcc T) := ⟨symm⟩

@[simp]
lemma apply_inv_apply (lam : TimeChangeIcc T) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    lam (lam⁻¹ t) = t :=
  lam.toHomeomorph.apply_symm_apply t

@[simp]
lemma inv_apply_apply (lam : TimeChangeIcc T) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    lam⁻¹ (lam t) = t :=
  lam.toHomeomorph.symm_apply_apply t

@[simp]
lemma symm_apply (lam : TimeChangeIcc T) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    lam.symm t = lam⁻¹ t := rfl

/-- Characterization of the inverse time change: `lam⁻¹ t = s ↔ t = lam s`. -/
lemma inv_apply_eq_iff (lam : TimeChangeIcc T) {t s : Set.Icc (0 : ℝ) (T : ℝ)} :
    lam⁻¹ t = s ↔ t = lam s :=
  ⟨fun h ↦ by rw [← h, apply_inv_apply], fun h ↦ by rw [h, inv_apply_apply]⟩

/-- Group structure on `TimeChangeIcc T` under composition. -/
instance instGroup : Group (TimeChangeIcc T) where
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl
  inv_mul_cancel lam := by ext t; exact congrArg Subtype.val (inv_apply_apply lam t)

/-- For any time change $\lambda$ on `[0, T]`, the range of $|\lambda(t) - t|$ is bounded above
by `T`. -/
lemma bddAbove_range_abs_sub (lam : TimeChangeIcc T) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ) (T : ℝ) ↦ |(lam t : ℝ) - (t : ℝ)|) := by
  refine ⟨(T : ℝ), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact abs_sub_le_iff.mpr ⟨by linarith [(lam t).2.2, t.2.1], by linarith [(lam t).2.1, t.2.2]⟩

end TimeChangeIcc

/-! ### The Skorokhod $J_1$ metric on `SkorokhodIcc T E` -/

section J1Metric

variable {T : ℝ≥0} {E : Type*} [MetricSpace E]

private def zeroIcc (T : ℝ≥0) : Set.Icc (0 : ℝ) (T : ℝ) :=
  ⟨0, left_mem_Icc.mpr T.coe_nonneg⟩

private def endIcc (T : ℝ≥0) : Set.Icc (0 : ℝ) (T : ℝ) :=
  ⟨(T : ℝ), right_mem_Icc.mpr T.coe_nonneg⟩

private instance instNonemptyIccT (T : ℝ≥0) : Nonempty (Set.Icc (0 : ℝ) (T : ℝ)) :=
  ⟨zeroIcc T⟩

/-- Uniform distortion $\sup_{t \in [0, T]} |\lambda(t) - t|$ of a time change $\lambda$. -/
@[expose] noncomputable def timeChangeIccDist (lam : TimeChangeIcc T) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) (T : ℝ), |(lam t : ℝ) - (t : ℝ)|

lemma timeChangeIccDist_def (lam : TimeChangeIcc T) :
    timeChangeIccDist lam = ⨆ t : Set.Icc (0 : ℝ) (T : ℝ), |(lam t : ℝ) - (t : ℝ)| := rfl

lemma abs_sub_le_timeChangeIccDist (lam : TimeChangeIcc T) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    |(lam t : ℝ) - (t : ℝ)| ≤ timeChangeIccDist lam :=
  le_ciSup lam.bddAbove_range_abs_sub t

lemma timeChangeIccDist_le {lam : TimeChangeIcc T} {c : ℝ}
    (h : ∀ t : Set.Icc (0 : ℝ) (T : ℝ), |(lam t : ℝ) - (t : ℝ)| ≤ c) :
    timeChangeIccDist lam ≤ c :=
  ciSup_le h

lemma timeChangeIccDist_nonneg (lam : TimeChangeIcc T) : 0 ≤ timeChangeIccDist lam :=
  (abs_nonneg _).trans (abs_sub_le_timeChangeIccDist lam (zeroIcc T))

@[simp]
lemma timeChangeIccDist_one : timeChangeIccDist (1 : TimeChangeIcc T) = 0 := by
  simp [timeChangeIccDist]

@[simp]
lemma timeChangeIccDist_inv (lam : TimeChangeIcc T) :
    timeChangeIccDist lam⁻¹ = timeChangeIccDist lam := by
  refine le_antisymm (timeChangeIccDist_le fun t ↦ ?_) (timeChangeIccDist_le fun t ↦ ?_)
  · simpa [abs_sub_comm] using abs_sub_le_timeChangeIccDist lam (lam⁻¹ t)
  · simpa [abs_sub_comm] using abs_sub_le_timeChangeIccDist lam⁻¹ (lam t)

lemma timeChangeIccDist_mul_le (lam₁ lam₂ : TimeChangeIcc T) :
    timeChangeIccDist (lam₁ * lam₂) ≤ timeChangeIccDist lam₁ + timeChangeIccDist lam₂ := by
  refine timeChangeIccDist_le fun t ↦ ?_
  calc
    |((lam₁ * lam₂) t : ℝ) - (t : ℝ)|
      = |(lam₁ (lam₂ t) : ℝ) - (lam₂ t : ℝ) + ((lam₂ t : ℝ) - (t : ℝ))| := by
        rw [TimeChangeIcc.mul_apply, sub_add_sub_cancel]
    _ ≤ |(lam₁ (lam₂ t) : ℝ) - (lam₂ t : ℝ)| + |(lam₂ t : ℝ) - (t : ℝ)| := abs_add_le _ _
    _ ≤ timeChangeIccDist lam₁ + timeChangeIccDist lam₂ :=
        add_le_add (abs_sub_le_timeChangeIccDist lam₁ (lam₂ t))
          (abs_sub_le_timeChangeIccDist lam₂ t)

/-- Boundedness of the image of a compact-interval càdlàg path gives a uniform upper bound on
`dist (x t) (y (lam t))`. -/
lemma bddAbove_range_dist_comp (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ) (T : ℝ) ↦ dist (x t) (y (lam t))) := by
  have hx_bdd : Bornology.IsBounded (x '' (Set.univ : Set (Set.Icc (0 : ℝ) (T : ℝ)))) :=
    isBounded_image_of_isCadlag_of_isCompact x.isCadlag isCompact_univ
  have hy_bdd : Bornology.IsBounded (y '' (Set.univ : Set (Set.Icc (0 : ℝ) (T : ℝ)))) :=
    isBounded_image_of_isCadlag_of_isCompact y.isCadlag isCompact_univ
  rcases hx_bdd.subset_closedBall (x (zeroIcc T)) with ⟨Rx, hRx⟩
  rcases hy_bdd.subset_closedBall (y (zeroIcc T)) with ⟨Ry, hRy⟩
  refine ⟨Rx + dist (x (zeroIcc T)) (y (zeroIcc T)) + Ry, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 : dist (x t) (x (zeroIcc T)) ≤ Rx := hRx ⟨t, trivial, rfl⟩
  have h2 : dist (y (lam t)) (y (zeroIcc T)) ≤ Ry := hRy ⟨lam t, trivial, rfl⟩
  calc
    dist (x t) (y (lam t))
      ≤ dist (x t) (x (zeroIcc T)) + dist (x (zeroIcc T)) (y (lam t)) := dist_triangle _ _ _
    _ ≤ dist (x t) (x (zeroIcc T)) +
          (dist (x (zeroIcc T)) (y (zeroIcc T)) + dist (y (zeroIcc T)) (y (lam t))) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ = dist (x t) (x (zeroIcc T)) + dist (x (zeroIcc T)) (y (zeroIcc T)) +
          dist (y (lam t)) (y (zeroIcc T)) := by rw [dist_comm (y (zeroIcc T)), add_assoc]
    _ ≤ Rx + dist (x (zeroIcc T)) (y (zeroIcc T)) + Ry := by linarith

/-- Uniform distance $\sup_{t \in [0, T]} d_E(x(t), y(\lambda(t)))$ between two càdlàg paths
aligned by a time change $\lambda$. -/
@[expose] noncomputable def skorokhodIccSupDist (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T) :
    ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) (T : ℝ), dist (x t) (y (lam t))

lemma skorokhodIccSupDist_def (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T) :
    skorokhodIccSupDist x y lam = ⨆ t : Set.Icc (0 : ℝ) (T : ℝ), dist (x t) (y (lam t)) := rfl

lemma dist_le_skorokhodIccSupDist (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    dist (x t) (y (lam t)) ≤ skorokhodIccSupDist x y lam :=
  le_ciSup (bddAbove_range_dist_comp x y lam) t

lemma skorokhodIccSupDist_le {x y : SkorokhodIcc T E} {lam : TimeChangeIcc T} {c : ℝ}
    (h : ∀ t : Set.Icc (0 : ℝ) (T : ℝ), dist (x t) (y (lam t)) ≤ c) :
    skorokhodIccSupDist x y lam ≤ c :=
  ciSup_le h

lemma skorokhodIccSupDist_nonneg (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T) :
    0 ≤ skorokhodIccSupDist x y lam :=
  dist_nonneg.trans (dist_le_skorokhodIccSupDist x y lam (zeroIcc T))

@[simp]
lemma skorokhodIccSupDist_self_one (x : SkorokhodIcc T E) :
    skorokhodIccSupDist x x 1 = 0 := by
  simp [skorokhodIccSupDist]

lemma skorokhodIccSupDist_inv (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T) :
    skorokhodIccSupDist y x lam⁻¹ = skorokhodIccSupDist x y lam := by
  refine le_antisymm (skorokhodIccSupDist_le fun t ↦ ?_) (skorokhodIccSupDist_le fun t ↦ ?_)
  · rw [dist_comm]
    simpa using dist_le_skorokhodIccSupDist x y lam (lam⁻¹ t)
  · rw [dist_comm]
    simpa using dist_le_skorokhodIccSupDist y x lam⁻¹ (lam t)

lemma skorokhodIccSupDist_mul_le (x y z : SkorokhodIcc T E) (lam₁ lam₂ : TimeChangeIcc T) :
    skorokhodIccSupDist x z (lam₂ * lam₁) ≤
      skorokhodIccSupDist x y lam₁ + skorokhodIccSupDist y z lam₂ := by
  refine skorokhodIccSupDist_le fun t ↦ ?_
  calc
    dist (x t) (z ((lam₂ * lam₁) t))
      = dist (x t) (z (lam₂ (lam₁ t))) := rfl
    _ ≤ dist (x t) (y (lam₁ t)) + dist (y (lam₁ t)) (z (lam₂ (lam₁ t))) := dist_triangle _ _ _
    _ ≤ skorokhodIccSupDist x y lam₁ + skorokhodIccSupDist y z lam₂ :=
        add_le_add (dist_le_skorokhodIccSupDist x y lam₁ t)
          (dist_le_skorokhodIccSupDist y z lam₂ (lam₁ t))

/-- Skorokhod $J_1$ cost of a time change $\lambda$ between `x` and `y`. -/
@[expose] noncomputable def skorokhodIccJ1Cost (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T) :
    ℝ :=
  max (timeChangeIccDist lam) (skorokhodIccSupDist x y lam)

lemma skorokhodIccJ1Cost_def (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T) :
    skorokhodIccJ1Cost x y lam = max (timeChangeIccDist lam) (skorokhodIccSupDist x y lam) := rfl

lemma skorokhodIccJ1Cost_nonneg (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T) :
    0 ≤ skorokhodIccJ1Cost x y lam :=
  le_trans (timeChangeIccDist_nonneg lam) (le_max_left _ _)

lemma bddBelow_range_skorokhodIccJ1Cost (x y : SkorokhodIcc T E) :
    BddBelow (Set.range (skorokhodIccJ1Cost x y)) :=
  ⟨0, by rintro _ ⟨lam, rfl⟩; exact skorokhodIccJ1Cost_nonneg x y lam⟩

lemma timeChangeIccDist_le_skorokhodIccJ1Cost (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T) :
    timeChangeIccDist lam ≤ skorokhodIccJ1Cost x y lam :=
  le_max_left _ _

lemma skorokhodIccSupDist_le_skorokhodIccJ1Cost (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T) :
    skorokhodIccSupDist x y lam ≤ skorokhodIccJ1Cost x y lam :=
  le_max_right _ _

lemma abs_timeChange_sub_le_skorokhodIccJ1Cost (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    |(lam t : ℝ) - (t : ℝ)| ≤ skorokhodIccJ1Cost x y lam :=
  (abs_sub_le_timeChangeIccDist lam t).trans (timeChangeIccDist_le_skorokhodIccJ1Cost x y lam)

lemma dist_apply_le_skorokhodIccJ1Cost (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    dist (x t) (y (lam t)) ≤ skorokhodIccJ1Cost x y lam :=
  (dist_le_skorokhodIccSupDist x y lam t).trans (skorokhodIccSupDist_le_skorokhodIccJ1Cost x y lam)

lemma skorokhodIccJ1Cost_le {x y : SkorokhodIcc T E} {lam : TimeChangeIcc T} {c : ℝ}
    (hlam : ∀ t : Set.Icc (0 : ℝ) (T : ℝ), |(lam t : ℝ) - (t : ℝ)| ≤ c)
    (hval : ∀ t : Set.Icc (0 : ℝ) (T : ℝ), dist (x t) (y (lam t)) ≤ c) :
    skorokhodIccJ1Cost x y lam ≤ c :=
  max_le (timeChangeIccDist_le hlam) (skorokhodIccSupDist_le hval)

@[simp]
lemma skorokhodIccJ1Cost_self_one (x : SkorokhodIcc T E) : skorokhodIccJ1Cost x x 1 = 0 := by
  simp [skorokhodIccJ1Cost]

lemma skorokhodIccJ1Cost_inv (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T) :
    skorokhodIccJ1Cost y x lam⁻¹ = skorokhodIccJ1Cost x y lam := by
  rw [skorokhodIccJ1Cost_def, skorokhodIccJ1Cost_def, timeChangeIccDist_inv,
    skorokhodIccSupDist_inv]

lemma skorokhodIccJ1Cost_mul_le (x y z : SkorokhodIcc T E) (lam₁ lam₂ : TimeChangeIcc T) :
    skorokhodIccJ1Cost x z (lam₂ * lam₁) ≤
      skorokhodIccJ1Cost x y lam₁ + skorokhodIccJ1Cost y z lam₂ := by
  rw [skorokhodIccJ1Cost_def]
  refine max_le ?_ ?_
  · calc
      timeChangeIccDist (lam₂ * lam₁)
        ≤ timeChangeIccDist lam₂ + timeChangeIccDist lam₁ := timeChangeIccDist_mul_le lam₂ lam₁
      _ = timeChangeIccDist lam₁ + timeChangeIccDist lam₂ := add_comm _ _
      _ ≤ skorokhodIccJ1Cost x y lam₁ + skorokhodIccJ1Cost y z lam₂ :=
          add_le_add (timeChangeIccDist_le_skorokhodIccJ1Cost x y lam₁)
            (timeChangeIccDist_le_skorokhodIccJ1Cost y z lam₂)
  · exact (skorokhodIccSupDist_mul_le x y z lam₁ lam₂).trans
      (add_le_add (skorokhodIccSupDist_le_skorokhodIccJ1Cost x y lam₁)
        (skorokhodIccSupDist_le_skorokhodIccJ1Cost y z lam₂))

/-- The Skorokhod $J_1$ distance on `SkorokhodIcc T E`, defined as the infimum over
`lam : TimeChangeIcc T` of `max (timeChangeIccDist lam) (skorokhodIccSupDist x y lam)`. -/
@[expose] noncomputable def skorokhodIccJ1Dist (x y : SkorokhodIcc T E) : ℝ :=
  ⨅ lam : TimeChangeIcc T, skorokhodIccJ1Cost x y lam

lemma skorokhodIccJ1Dist_def (x y : SkorokhodIcc T E) :
    skorokhodIccJ1Dist x y = ⨅ lam : TimeChangeIcc T, skorokhodIccJ1Cost x y lam := rfl

lemma skorokhodIccJ1Dist_le_cost (x y : SkorokhodIcc T E) (lam : TimeChangeIcc T) :
    skorokhodIccJ1Dist x y ≤ skorokhodIccJ1Cost x y lam :=
  ciInf_le (bddBelow_range_skorokhodIccJ1Cost x y) lam

lemma exists_timeChangeIcc_skorokhodIccJ1Cost_lt {x y : SkorokhodIcc T E} {r : ℝ}
    (h : skorokhodIccJ1Dist x y < r) :
    ∃ lam : TimeChangeIcc T, skorokhodIccJ1Cost x y lam < r :=
  exists_lt_of_ciInf_lt h

lemma skorokhodIccJ1Dist_nonneg (x y : SkorokhodIcc T E) : 0 ≤ skorokhodIccJ1Dist x y :=
  le_ciInf fun lam ↦ skorokhodIccJ1Cost_nonneg x y lam

@[simp]
lemma skorokhodIccJ1Dist_self (x : SkorokhodIcc T E) : skorokhodIccJ1Dist x x = 0 :=
  le_antisymm ((skorokhodIccJ1Dist_le_cost x x 1).trans_eq (skorokhodIccJ1Cost_self_one x))
    (skorokhodIccJ1Dist_nonneg x x)

lemma skorokhodIccJ1Dist_comm (x y : SkorokhodIcc T E) :
    skorokhodIccJ1Dist x y = skorokhodIccJ1Dist y x := by
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun lam ↦
      (skorokhodIccJ1Dist_le_cost x y lam⁻¹).trans_eq (skorokhodIccJ1Cost_inv y x lam)
  · exact le_ciInf fun lam ↦
      (skorokhodIccJ1Dist_le_cost y x lam⁻¹).trans_eq (skorokhodIccJ1Cost_inv x y lam)

lemma skorokhodIccJ1Dist_triangle (x y z : SkorokhodIcc T E) :
    skorokhodIccJ1Dist x z ≤ skorokhodIccJ1Dist x y + skorokhodIccJ1Dist y z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases exists_timeChangeIcc_skorokhodIccJ1Cost_lt
      (lt_add_of_pos_right (skorokhodIccJ1Dist x y) (half_pos hε)) with ⟨lam₁, h₁⟩
  rcases exists_timeChangeIcc_skorokhodIccJ1Cost_lt
      (lt_add_of_pos_right (skorokhodIccJ1Dist y z) (half_pos hε)) with ⟨lam₂, h₂⟩
  calc
    skorokhodIccJ1Dist x z
      ≤ skorokhodIccJ1Cost x z (lam₂ * lam₁) := skorokhodIccJ1Dist_le_cost x z (lam₂ * lam₁)
    _ ≤ skorokhodIccJ1Cost x y lam₁ + skorokhodIccJ1Cost y z lam₂ :=
        skorokhodIccJ1Cost_mul_le x y z lam₁ lam₂
    _ ≤ skorokhodIccJ1Dist x y + skorokhodIccJ1Dist y z + ε := by linarith

/-- At the left endpoint `0`, $d_E(x(0), y(0)) \le d_{J_1}(x, y)$. -/
lemma dist_apply_zero_le_skorokhodIccJ1Dist (x y : SkorokhodIcc T E) :
    dist (x ⟨0, left_mem_Icc.mpr T.coe_nonneg⟩) (y ⟨0, left_mem_Icc.mpr T.coe_nonneg⟩) ≤
      skorokhodIccJ1Dist x y :=
  le_ciInf fun lam ↦ by
    simpa using dist_apply_le_skorokhodIccJ1Cost x y lam ⟨0, left_mem_Icc.mpr T.coe_nonneg⟩

/-- At the right endpoint `T`, $d_E(x(T), y(T)) \le d_{J_1}(x, y)$. -/
lemma dist_apply_end_le_skorokhodIccJ1Dist (x y : SkorokhodIcc T E) :
    dist (x ⟨(T : ℝ), right_mem_Icc.mpr T.coe_nonneg⟩)
        (y ⟨(T : ℝ), right_mem_Icc.mpr T.coe_nonneg⟩) ≤
      skorokhodIccJ1Dist x y :=
  le_ciInf fun lam ↦ by
    simpa using dist_apply_le_skorokhodIccJ1Cost x y lam
      ⟨(T : ℝ), right_mem_Icc.mpr T.coe_nonneg⟩

private lemma exists_delta_rightContinuous {x : SkorokhodIcc T E}
    {t : Set.Icc (0 : ℝ) (T : ℝ)} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : Set.Icc (0 : ℝ) (T : ℝ), t < u → (u : ℝ) - (t : ℝ) < δ →
      dist (x u) (x t) < ε := by
  rcases Metric.tendsto_nhdsWithin_nhds.mp (x.isRightContinuous t) ε hε with
    ⟨δ, hδ, hxδ⟩
  refine ⟨δ, hδ, fun u htu hdist ↦ ?_⟩
  have hdu : dist u t < δ := by
    change |(u : ℝ) - (t : ℝ)| < δ
    have hlt : (t : ℝ) < (u : ℝ) := htu
    rwa [abs_of_pos (sub_pos.mpr hlt)]
  exact hxδ htu hdu

private lemma dist_apply_le_of_skorokhodIccJ1Dist_eq_zero {x y : SkorokhodIcc T E}
    (h : skorokhodIccJ1Dist x y = 0) {t : Set.Icc (0 : ℝ) (T : ℝ)} (ht : (t : ℝ) < (T : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    dist (x t) (y t) ≤ ε := by
  rcases exists_delta_rightContinuous (x := x) (t := t) (by linarith : 0 < ε / 3) with
    ⟨δ₁, hδ₁, hxδ⟩
  rcases exists_delta_rightContinuous (x := y) (t := t) (by linarith : 0 < ε / 3) with
    ⟨δ₂, hδ₂, hyδ⟩
  set δ := min (min δ₁ δ₂) ((T : ℝ) - (t : ℝ))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr ht)
  let s : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(t : ℝ) + δ / 2,
    ⟨by linarith [t.2.1, hδ_pos], by linarith [min_le_right (min δ₁ δ₂) ((T : ℝ) - (t : ℝ))]⟩⟩
  have hts : t < s := by
    change (t : ℝ) < (t : ℝ) + δ / 2
    linarith
  have hinf_lt : skorokhodIccJ1Dist x y < min (δ / 2) (ε / 3) := by
    rw [h]; exact lt_min (half_pos hδ_pos) (by linarith)
  rcases exists_timeChangeIcc_skorokhodIccJ1Cost_lt hinf_lt with ⟨lam, hlam⟩
  have hlam_dist : |(lam s : ℝ) - (s : ℝ)| < δ / 2 :=
    (abs_timeChange_sub_le_skorokhodIccJ1Cost x y lam s).trans_lt
      (hlam.trans_le (min_le_left _ _))
  have hlam_val : dist (x s) (y (lam s)) < ε / 3 :=
    (dist_apply_le_skorokhodIccJ1Cost x y lam s).trans_lt
      (hlam.trans_le (min_le_right _ _))
  have htlams : t < lam s := by
    change (t : ℝ) < (lam s : ℝ)
    linarith [(abs_lt.mp hlam_dist).1, show (s : ℝ) = (t : ℝ) + δ / 2 from rfl]
  have hxt : dist (x s) (x t) < ε / 3 := hxδ s hts (by
    have : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    linarith [show (s : ℝ) = (t : ℝ) + δ / 2 from rfl])
  have hyt : dist (y (lam s)) (y t) < ε / 3 := hyδ (lam s) htlams (by
    have : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    linarith [(abs_lt.mp hlam_dist).2, show (s : ℝ) = (t : ℝ) + δ / 2 from rfl])
  have htri1 : dist (x t) (y t) ≤ dist (x t) (x s) + dist (x s) (y t) := dist_triangle _ _ _
  have htri2 : dist (x s) (y t) ≤ dist (x s) (y (lam s)) + dist (y (lam s)) (y t) :=
    dist_triangle _ _ _
  rw [dist_comm (x t) (x s)] at htri1
  linarith

/-- Separation of points for the Skorokhod $J_1$ distance on `SkorokhodIcc T E`. -/
lemma eq_of_skorokhodIccJ1Dist_eq_zero {x y : SkorokhodIcc T E} (h : skorokhodIccJ1Dist x y = 0) :
    x = y := by
  ext t
  rcases eq_or_lt_of_le t.2.2 with htT | htT
  · have ht_eq : t = ⟨(T : ℝ), right_mem_Icc.mpr T.coe_nonneg⟩ := Subtype.ext htT
    rw [ht_eq]
    have h1 := dist_apply_end_le_skorokhodIccJ1Dist x y
    rw [h] at h1
    exact dist_le_zero.mp h1
  · exact eq_of_forall_dist_le fun _ hε ↦ dist_apply_le_of_skorokhodIccJ1Dist_eq_zero h htT hε

@[simp]
lemma skorokhodIccJ1Dist_eq_zero_iff {x y : SkorokhodIcc T E} :
    skorokhodIccJ1Dist x y = 0 ↔ x = y :=
  ⟨eq_of_skorokhodIccJ1Dist_eq_zero, by rintro rfl; exact skorokhodIccJ1Dist_self x⟩

namespace SkorokhodIcc

/-- The Skorokhod $J_1$ metric space structure on `SkorokhodIcc T E`. -/
noncomputable instance instMetricSpace : MetricSpace (SkorokhodIcc T E) where
  dist := skorokhodIccJ1Dist
  dist_self := skorokhodIccJ1Dist_self
  dist_comm := skorokhodIccJ1Dist_comm
  dist_triangle := skorokhodIccJ1Dist_triangle
  eq_of_dist_eq_zero := eq_of_skorokhodIccJ1Dist_eq_zero

@[simp]
lemma dist_eq (x y : SkorokhodIcc T E) : dist x y = skorokhodIccJ1Dist x y := rfl

/-- Borel measurable space structure on `SkorokhodIcc T E` induced by the $J_1$ topology. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (SkorokhodIcc T E) :=
  borel (SkorokhodIcc T E)

/-- `SkorokhodIcc T E` is a Borel space with respect to its $J_1$ metric topology. -/
instance instBorelSpace : BorelSpace (SkorokhodIcc T E) := ⟨rfl⟩

/-- The Skorokhod $J_1$ distance is bounded above by the uniform supremum distance. -/
theorem dist_le_supDist (x y : SkorokhodIcc T E) :
    dist x y ≤ ⨆ t : Set.Icc (0 : ℝ) (T : ℝ), dist (x t) (y t) := by
  have h0 : 0 ≤ ⨆ t : Set.Icc (0 : ℝ) (T : ℝ), dist (x t) (y t) :=
    skorokhodIccSupDist_nonneg x y 1
  calc
    dist x y = skorokhodIccJ1Dist x y := rfl
    _ ≤ skorokhodIccJ1Cost x y 1 := skorokhodIccJ1Dist_le_cost x y 1
    _ = max 0 (⨆ t : Set.Icc (0 : ℝ) (T : ℝ), dist (x t) (y t)) := by
        simp [skorokhodIccJ1Cost, skorokhodIccSupDist]
    _ = ⨆ t : Set.Icc (0 : ℝ) (T : ℝ), dist (x t) (y t) := max_eq_right h0

/-- The inclusion `ofContinuous : C([0, T], E) → SkorokhodIcc T E` is 1-Lipschitz. -/
lemma lipschitzWith_ofContinuous :
    LipschitzWith 1 (ofContinuous (T := T) (E := E)) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun f g ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  exact (dist_le_supDist (ofContinuous f) (ofContinuous g)).trans
    (ciSup_le fun t ↦ ContinuousMap.dist_apply_le_dist t)

/-- The canonical inclusion `ofContinuous : C([0, T], E) → SkorokhodIcc T E` is continuous. -/
@[continuity]
theorem continuous_ofContinuous : Continuous (ofContinuous (T := T) (E := E)) :=
  lipschitzWith_ofContinuous.continuous

/-- Point evaluation at `0` is 1-Lipschitz on `SkorokhodIcc T E`. -/
lemma lipschitzWith_eval_at_zero :
    LipschitzWith 1 (fun x : SkorokhodIcc T E ↦ x ⟨0, left_mem_Icc.mpr T.coe_nonneg⟩) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    simpa using dist_apply_zero_le_skorokhodIccJ1Dist x y

/-- Point evaluation at the left endpoint `0` is continuous on `SkorokhodIcc T E`. -/
@[continuity]
theorem continuous_eval_at_zero :
    Continuous (fun x : SkorokhodIcc T E ↦ x ⟨0, left_mem_Icc.mpr T.coe_nonneg⟩) :=
  lipschitzWith_eval_at_zero.continuous

/-- Point evaluation at `T` is 1-Lipschitz on `SkorokhodIcc T E`. -/
lemma lipschitzWith_eval_at_end :
    LipschitzWith 1 (fun x : SkorokhodIcc T E ↦ x ⟨(T : ℝ), right_mem_Icc.mpr T.coe_nonneg⟩) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    simpa using dist_apply_end_le_skorokhodIccJ1Dist x y

/-- Point evaluation at the right endpoint `T` is continuous on `SkorokhodIcc T E`. -/
@[continuity]
theorem continuous_eval_at_end :
    Continuous (fun x : SkorokhodIcc T E ↦ x ⟨(T : ℝ), right_mem_Icc.mpr T.coe_nonneg⟩) :=
  lipschitzWith_eval_at_end.continuous

/-- Point evaluation $y \mapsto y(t)$ on `SkorokhodIcc T E` is continuous at every path `x`
that is continuous at `t`. -/
theorem continuousAt_eval_of_continuousAt {x : SkorokhodIcc T E} {t : Set.Icc (0 : ℝ) (T : ℝ)}
    (hx : ContinuousAt x t) :
    ContinuousAt (fun y : SkorokhodIcc T E ↦ y t) x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε) with ⟨δ, hδ, hxδ⟩
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun y hyx ↦ ?_⟩
  rcases exists_timeChangeIcc_skorokhodIccJ1Cost_lt hyx with ⟨lam, hlam⟩
  have hdt : dist (lam t) t < δ :=
    (abs_timeChange_sub_le_skorokhodIccJ1Cost y x lam t).trans_lt
      (hlam.trans_le (min_le_left _ _))
  have h1 : dist (x (lam t)) (x t) < ε / 2 := hxδ hdt
  have h2 : dist (y t) (x (lam t)) < ε / 2 :=
    (dist_apply_le_skorokhodIccJ1Cost y x lam t).trans_lt (hlam.trans_le (min_le_right _ _))
  exact (dist_triangle (y t) (x (lam t)) (x t)).trans_lt (by linarith)

/-- The constant-path embedding `const : E → SkorokhodIcc T E` is an isometry. -/
theorem isometry_const : Isometry (const (T := T) (E := E)) := by
  refine Isometry.of_dist_eq fun a b ↦ le_antisymm ?_ ?_
  · exact (dist_le_supDist (const a) (const b)).trans (ciSup_le fun _ ↦ le_rfl)
  · simpa using dist_apply_zero_le_skorokhodIccJ1Dist (const (T := T) a) (const (T := T) b)

/-- The constant-path embedding `const : E → SkorokhodIcc T E` is continuous. -/
@[continuity]
theorem continuous_const : Continuous (const (T := T) (E := E)) :=
  isometry_const.continuous

/-! ### Positive and negative witnesses -/

/-- Positive witness: the step indicator of `[1/2, 1]` on `[0, 1]` is càdlàg. -/
theorem isCadlag_stepHalfIcc :
    IsCadlag (fun t : Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) ↦
      if (1 / 2 : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases ht : (1 / 2 : ℝ) ≤ (t : ℝ)
    · simp only [ContinuousWithinAt, ht, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hts : (t : ℝ) < (s : ℝ) := hs
      simp only [le_trans ht hts.le, ↓reduceIte]
    · simp only [ContinuousWithinAt, ht, ↓reduceIte]
      have hopen : IsOpen {s : Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) | (s : ℝ) < (1 / 2 : ℝ)} :=
        isOpen_Iio.preimage continuous_subtype_val
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (not_le.mp ht))] with s hs
      simp only [not_le_of_gt hs, ↓reduceIte]
  · by_cases ht : (1 / 2 : ℝ) < (t : ℝ)
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      have hopen : IsOpen {s : Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) | (1 / 2 : ℝ) < (s : ℝ)} :=
        isOpen_Ioi.preimage continuous_subtype_val
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht)] with s hs
      simp only [le_of_lt hs, ↓reduceIte]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hst : (s : ℝ) < (t : ℝ) := hs
      simp only [not_le_of_gt (lt_of_lt_of_le hst (not_lt.mp ht)), ↓reduceIte]

/-- A non-constant càdlàg step path in `SkorokhodIcc 1 ℝ` jumping from `0` to `1` at `1 / 2`. -/
@[expose] noncomputable def stepHalfIcc : SkorokhodIcc 1 ℝ :=
  ⟨fun t ↦ if (1 / 2 : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0, isCadlag_stepHalfIcc⟩

lemma stepHalfIcc_def :
    (stepHalfIcc : Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) → ℝ) =
      fun t : Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) ↦ if (1 / 2 : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0 :=
  rfl

lemma stepHalfIcc_apply (t : Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) :
    stepHalfIcc t = if (1 / 2 : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0 := rfl

/-- The step path `stepHalfIcc` has strictly positive $J_1$ distance from the zero path. -/
theorem dist_stepHalfIcc_const_zero_pos :
    0 < dist stepHalfIcc (const (T := (1 : ℝ≥0)) (0 : ℝ)) := by
  have h1 := dist_apply_end_le_skorokhodIccJ1Dist stepHalfIcc (const (T := (1 : ℝ≥0)) (0 : ℝ))
  have hval : dist (stepHalfIcc ⟨((1 : ℝ≥0) : ℝ), right_mem_Icc.mpr (1 : ℝ≥0).coe_nonneg⟩)
      ((const (T := (1 : ℝ≥0)) (0 : ℝ))
        ⟨((1 : ℝ≥0) : ℝ), right_mem_Icc.mpr (1 : ℝ≥0).coe_nonneg⟩) = 1 := by
    rw [stepHalfIcc_apply, const_apply]
    simp only [NNReal.coe_one, Real.dist_eq]
    norm_num
  rw [hval] at h1
  exact zero_lt_one.trans_le h1

/-- The step path `stepHalfIcc` is distinct from `const 0`. -/
theorem stepHalfIcc_ne_const_zero :
    stepHalfIcc ≠ const (T := (1 : ℝ≥0)) (0 : ℝ) :=
  dist_pos.mp dist_stepHalfIcc_const_zero_pos

/-- Negative witness: the strict-inequality indicator of `(1/2, 1]` on `[0, 1]` is not càdlàg
because it fails right-continuity at `1 / 2`. -/
theorem not_isCadlag_strictStepHalfIcc :
    ¬ IsCadlag (fun t : Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) ↦
      if (1 / 2 : ℝ) < (t : ℝ) then (1 : ℝ) else 0) := by
  intro h
  let t0 : Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := ⟨1 / 2, by norm_num, by norm_num⟩
  rcases Metric.tendsto_nhdsWithin_nhds.mp (h.isRightContinuous t0)
      (1 / 2) (by norm_num) with ⟨δ, hδ, hδ_lt⟩
  have hpos : (0 : ℝ) < min (δ / 2) (1 / 4) := lt_min (half_pos hδ) (by norm_num)
  let s : Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := ⟨(1 / 2 : ℝ) + min (δ / 2) (1 / 4),
    ⟨by positivity, by simp only [NNReal.coe_one]; linarith [min_le_right (δ / 2) (1 / 4)]⟩⟩
  have hts : t0 < s := by
    change (1 / 2 : ℝ) < (1 / 2 : ℝ) + min (δ / 2) (1 / 4)
    linarith
  have hds : dist s t0 < δ := by
    change |(s : ℝ) - (1 / 2 : ℝ)| < δ
    have hsub : (s : ℝ) - (1 / 2 : ℝ) = min (δ / 2) (1 / 4) := by simp [s]
    rw [hsub, abs_of_pos hpos]
    exact (min_le_left (δ / 2) (1 / 4)).trans_lt (half_lt_self hδ)
  have hval := hδ_lt hts hds
  have hs_gt : (1 / 2 : ℝ) < (s : ℝ) := lt_add_of_pos_right (1 / 2 : ℝ) hpos
  simp only [Real.dist_eq, t0, hs_gt, ↓reduceIte, lt_self_iff_false, sub_zero, abs_one] at hval
  norm_num at hval

end SkorokhodIcc

end J1Metric

end ProbabilityTheory

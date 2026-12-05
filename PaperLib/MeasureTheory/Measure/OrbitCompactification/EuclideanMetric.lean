module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Euclidean Mukherjee–Varadhan Orbit Carrier and Metric

Defines the Mukherjee–Varadhan translation-orbit compactification carrier
`MeasureTheory.EuclideanOrbitComp d`, diagonally invariant vanishing test functions
`MeasureTheory.EuclideanOrbitComp.EuclidDiagC0`, the test-function metric
`MeasureTheory.EuclideanOrbitComp.euclidMVDist`, and its metric definiteness via Fourier kernels
and Vandermonde separation.

## Main declarations

- **Measures, orbits, and carrier**: `MeasureTheory.EuclideanOrbitComp.SubProbMeasure`,
  `MeasureTheory.EuclideanOrbitComp.ProbMeasure`, `MeasureTheory.EuclideanOrbitComp.mass`,
  `MeasureTheory.EuclideanOrbitComp.translate`, `MeasureTheory.EuclideanOrbitComp.SubProbOrbit`,
  `MeasureTheory.EuclideanOrbitComp.ProbOrbit`,
  `MeasureTheory.EuclideanOrbitComp.NonzeroSubProbOrbit`, `MeasureTheory.EuclideanOrbitComp`,
  `MeasureTheory.EuclideanOrbitComp.embedProbOrbit`.
- **Test functions and metric**: `MeasureTheory.EuclideanOrbitComp.EuclidDiagC0`,
  `MeasureTheory.EuclideanOrbitComp.evalSubProb`,
  `MeasureTheory.EuclideanOrbitComp.evalEuclidComp`,
  `MeasureTheory.EuclideanOrbitComp.EuclidDenseTestSeq`,
  `MeasureTheory.EuclideanOrbitComp.exists_euclidDenseTestSeq`,
  `MeasureTheory.EuclideanOrbitComp.euclidMVDist`.
- **Metric definiteness**: `MeasureTheory.EuclideanOrbitComp.eq_of_euclidMVDist_eq_zero`,
  `MeasureTheory.EuclideanOrbitComp.metricSpace`,
  `MeasureTheory.EuclideanOrbitComp.probOrbitMetricSpace`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal BigOperators RealInnerProductSpace CompactlySupported
  BoundedContinuousFunction ZeroAtInfty

namespace MeasureTheory

/-! ### 1. Sub-probability measures, translation orbits, and `EuclideanOrbitComp` -/

namespace EuclideanOrbitComp

section Orbits

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Borel sub-probability measures on `EuclideanSpace ℝ (Fin d)`. -/
abbrev SubProbMeasure (d : ℕ) : Type :=
  { μ : Measure (EuclideanSpace ℝ (Fin d)) // μ Set.univ ≤ 1 }

/-- Borel probability measures on `EuclideanSpace ℝ (Fin d)` as a subtype of `SubProbMeasure d`. -/
abbrev ProbMeasure (d : ℕ) : Type := { μ : SubProbMeasure d // μ.1 Set.univ = 1 }

/-- Every sub-probability measure on `EuclideanSpace ℝ (Fin d)` is finite. -/
instance instIsFiniteMeasureSubProb (μ : SubProbMeasure d) : IsFiniteMeasure μ.1 :=
  ⟨lt_of_le_of_lt μ.2 ENNReal.one_lt_top⟩

/-- Every element of `ProbMeasure d` is a probability measure. -/
instance instIsProbabilityMeasureProb (μ : ProbMeasure d) : IsProbabilityMeasure μ.1.1 := ⟨μ.2⟩

/-- Total real mass `(μ.1 Set.univ).toReal` of a sub-probability measure. -/
def mass (μ : SubProbMeasure d) : ℝ := (μ.1 Set.univ).toReal

lemma mass_def (μ : SubProbMeasure d) : mass μ = (μ.1 Set.univ).toReal := rfl

lemma mass_nonneg (μ : SubProbMeasure d) : 0 ≤ mass μ := ENNReal.toReal_nonneg

lemma mass_le_one (μ : SubProbMeasure d) : mass μ ≤ 1 := by
  simpa [mass_def] using ENNReal.toReal_mono ENNReal.one_ne_top μ.2

@[simp, grind =] lemma mass_eq_zero_iff (μ : SubProbMeasure d) : mass μ = 0 ↔ μ.1 = 0 := by
  rw [mass_def, ENNReal.toReal_eq_zero_iff]
  simp [measure_ne_top μ.1 Set.univ, Measure.measure_univ_eq_zero]

@[simp, grind =] lemma mass_pos_iff (μ : SubProbMeasure d) : 0 < mass μ ↔ μ.1 ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (mass_nonneg μ), ne_comm, Ne, mass_eq_zero_iff]

@[simp, grind =] lemma mass_prob (μ : ProbMeasure d) : mass μ.1 = 1 := by simp [mass_def, μ.2]

/-- Pushforward of a Borel measure on `EuclideanSpace ℝ (Fin d)` by translation `x ↦ a + x`. -/
def translate (a : E) (μ : Measure E) : Measure E := Measure.map (fun x ↦ a + x) μ

lemma translate_def (a : E) (μ : Measure E) : translate a μ = Measure.map (fun x ↦ a + x) μ := rfl

@[simp, grind =] lemma translate_zero (μ : Measure E) : translate 0 μ = μ := by
  simp [translate_def]

@[simp, grind =] lemma translate_add (a b : E) (μ : Measure E) :
    translate a (translate b μ) = translate (a + b) μ := by
  rw [translate_def, translate_def, translate_def, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; exact (add_assoc a b x).symm

@[simp, grind =] lemma translate_univ (a : E) (μ : Measure E) :
    translate a μ Set.univ = μ Set.univ := by
  rw [translate_def, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ]

/-- Translation preserves finiteness of measures. -/
instance instIsFiniteMeasureTranslate (a : E) (μ : Measure E) [IsFiniteMeasure μ] :
    IsFiniteMeasure (translate a μ) := ⟨by rw [translate_univ]; exact measure_lt_top μ Set.univ⟩

/-- Change of variables for integrals against a translated measure. -/
lemma integral_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E) (μ : Measure E) (f : E → F) : ∫ x, f x ∂(translate a μ) = ∫ x, f (a + x) ∂μ :=
  (MeasurableEquiv.addLeft a).measurableEmbedding.integral_map f

/-- Translation action on `SubProbMeasure d`. -/
def translateSubProb (a : E) (μ : SubProbMeasure d) : SubProbMeasure d :=
  ⟨translate a μ.1, by rw [translate_univ]; exact μ.2⟩

lemma translateSubProb_def (a : E) (μ : SubProbMeasure d) :
    (translateSubProb a μ).1 = translate a μ.1 := rfl

@[simp, grind =] lemma translateSubProb_zero (μ : SubProbMeasure d) : translateSubProb 0 μ = μ :=
  Subtype.ext (translate_zero μ.1)

@[simp, grind =] lemma translateSubProb_add (a b : E) (μ : SubProbMeasure d) :
    translateSubProb a (translateSubProb b μ) = translateSubProb (a + b) μ :=
  Subtype.ext (translate_add a b μ.1)

@[simp, grind =] lemma mass_translateSubProb (a : E) (μ : SubProbMeasure d) :
    mass (translateSubProb a μ) = mass μ := by simp [mass_def, translateSubProb_def]

/-- Translation-orbit equivalence relation on `SubProbMeasure d`. -/
def subProbOrbitSetoid (d : ℕ) : Setoid (SubProbMeasure d) where
  r μ ν := ∃ a : EuclideanSpace ℝ (Fin d), translateSubProb a μ = ν
  iseqv :=
    ⟨fun μ ↦ ⟨0, translateSubProb_zero μ⟩,
     fun ⟨a, ha⟩ ↦ ⟨-a, by rw [← ha, translateSubProb_add, neg_add_cancel, translateSubProb_zero]⟩,
     fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨b + a, by rw [← translateSubProb_add, ha, hb]⟩⟩

/-- Quotient space of sub-probability measures on `EuclideanSpace ℝ (Fin d)` modulo translations. -/
def SubProbOrbit (d : ℕ) : Type := Quotient (subProbOrbitSetoid d)

/-- Canonical projection from `SubProbMeasure d` to `SubProbOrbit d`. -/
def toSubProbOrbit (μ : SubProbMeasure d) : SubProbOrbit d := Quotient.mk (subProbOrbitSetoid d) μ

@[simp, grind =] lemma toSubProbOrbit_eq_iff {μ ν : SubProbMeasure d} :
    toSubProbOrbit μ = toSubProbOrbit ν ↔ ∃ a : E, translateSubProb a μ = ν :=
  Quotient.eq (r := subProbOrbitSetoid d)

/-- Total mass of a sub-probability translation orbit. -/
def SubProbOrbit.mass (o : SubProbOrbit d) : ℝ :=
  Quotient.liftOn o EuclideanOrbitComp.mass fun _ _ ⟨a, ha⟩ ↦ by rw [← ha, mass_translateSubProb]

@[simp, grind =] lemma SubProbOrbit.mass_toSubProbOrbit (μ : SubProbMeasure d) :
    (toSubProbOrbit μ).mass = EuclideanOrbitComp.mass μ := rfl

/-- Chosen representative sub-probability measure of an orbit. -/
def SubProbOrbit.rep (o : SubProbOrbit d) : SubProbMeasure d := Quotient.out o

@[simp, grind =] lemma SubProbOrbit.toSubProbOrbit_rep (o : SubProbOrbit d) :
    toSubProbOrbit o.rep = o := Quotient.out_eq o

@[simp, grind =] lemma SubProbOrbit.mass_rep (o : SubProbOrbit d) :
    EuclideanOrbitComp.mass o.rep = o.mass := by
  rw [← SubProbOrbit.mass_toSubProbOrbit, SubProbOrbit.toSubProbOrbit_rep]

/-- Quotient space of probability measures on `EuclideanSpace ℝ (Fin d)` modulo translations. -/
abbrev ProbOrbit (d : ℕ) : Type := { o : SubProbOrbit d // o.mass = 1 }

/-- Canonical projection from `ProbMeasure d` to `ProbOrbit d`. -/
def toProbOrbit (μ : ProbMeasure d) : ProbOrbit d := ⟨toSubProbOrbit μ.1, mass_prob μ⟩

@[simp, grind =] lemma toProbOrbit_eq_iff {μ ν : ProbMeasure d} :
    toProbOrbit μ = toProbOrbit ν ↔ ∃ a : E, translateSubProb a μ.1 = ν.1 := by
  simp [toProbOrbit, Subtype.ext_iff]

/-- Chosen representative probability measure of a probability orbit. -/
def ProbOrbit.rep (p : ProbOrbit d) : ProbMeasure d :=
  ⟨p.1.rep, (ENNReal.toReal_eq_one_iff _).mp (by rw [← mass_def, p.1.mass_rep, p.2])⟩

/-- Nonzero sub-probability translation orbits (`0 < o.mass ≤ 1`). -/
abbrev NonzeroSubProbOrbit (d : ℕ) : Type := { o : SubProbOrbit d // 0 < o.mass }

/-- Total mass of a nonzero sub-probability orbit. -/
def NonzeroSubProbOrbit.mass (o : NonzeroSubProbOrbit d) : ℝ := o.1.mass

/-- Chosen representative sub-probability measure of a nonzero orbit. -/
def NonzeroSubProbOrbit.rep (o : NonzeroSubProbOrbit d) : SubProbMeasure d := o.1.rep

lemma NonzeroSubProbOrbit.mass_pos (o : NonzeroSubProbOrbit d) : 0 < o.mass := o.2

lemma NonzeroSubProbOrbit.mass_le_one (o : NonzeroSubProbOrbit d) : o.mass ≤ 1 := by
  simpa [NonzeroSubProbOrbit.mass, SubProbOrbit.mass_rep] using
    EuclideanOrbitComp.mass_le_one o.1.rep

@[simp, grind =] lemma NonzeroSubProbOrbit.mass_rep (o : NonzeroSubProbOrbit d) :
    EuclideanOrbitComp.mass o.rep = o.mass := SubProbOrbit.mass_rep o.1

/-- Canonical injection of a probability orbit into `NonzeroSubProbOrbit d`. -/
def ProbOrbit.toNonzeroOrbit (p : ProbOrbit d) : NonzeroSubProbOrbit d :=
  ⟨p.1, by rw [p.2]; exact zero_lt_one⟩

@[simp, grind =] lemma ProbOrbit.mass_toNonzeroOrbit (p : ProbOrbit d) :
    p.toNonzeroOrbit.mass = 1 := p.2

lemma ProbOrbit.toNonzeroOrbit_injective :
    Function.Injective (ProbOrbit.toNonzeroOrbit (d := d)) := fun _ _ h ↦
  Subtype.ext (by simpa [ProbOrbit.toNonzeroOrbit] using congrArg Subtype.val h)

end Orbits

end EuclideanOrbitComp

/-- The Mukherjee–Varadhan translation-orbit compactification on `EuclideanSpace ℝ (Fin d)`:
countable multisets of nonzero sub-probability orbits with total mass at most `1`. -/
@[ext]
structure EuclideanOrbitComp (d : ℕ) where
  /-- Multiplicity of each nonzero sub-probability orbit. -/
  mult : EuclideanOrbitComp.NonzeroSubProbOrbit d → ℕ
  /-- Summability of the mass series across nonzero orbits. -/
  summable_mass : Summable (fun o ↦ (mult o : ℝ) * o.mass)
  /-- Total mass bound `∑_o mult(o) · mass(o) ≤ 1`. -/
  totalMass_le_one : ∑' o, (mult o : ℝ) * o.mass ≤ 1

namespace EuclideanOrbitComp

section CarrierAPI

variable {d : ℕ}

/-- The empty orbit collection (`{0̃}`) in `EuclideanOrbitComp d`. -/
def zeroComp (d : ℕ) : EuclideanOrbitComp d := ⟨fun _ ↦ 0, by simp, by simp⟩

/-- Canonical embedding of `ProbOrbit d` into `EuclideanOrbitComp d` sending `p` to `{p}`. -/
def embedProbOrbit (p : ProbOrbit d) : EuclideanOrbitComp d := by
  classical
  refine ⟨fun o ↦ if o = p.toNonzeroOrbit then 1 else 0,
    summable_of_ne_finset_zero (s := {p.toNonzeroOrbit}) fun o ho ↦ by
      have hne : o ≠ p.toNonzeroOrbit := by simpa using ho
      simp [hne], ?_⟩
  rw [tsum_eq_single p.toNonzeroOrbit] <;> simp +contextual

lemma embedProbOrbit_mult (p : ProbOrbit d) (o : NonzeroSubProbOrbit d) :
    (embedProbOrbit p).mult o = by classical exact if o = p.toNonzeroOrbit then 1 else 0 := rfl

lemma embedProbOrbit_injective : Function.Injective (embedProbOrbit (d := d)) := by
  classical
  intro p q hpq
  have h1 := congrArg (fun ξ : EuclideanOrbitComp d ↦ ξ.mult p.toNonzeroOrbit) hpq
  simp only [embedProbOrbit_mult, ↓reduceIte] at h1
  by_contra hne
  simp [show p.toNonzeroOrbit ≠ q.toNonzeroOrbit from
    fun h ↦ hne (ProbOrbit.toNonzeroOrbit_injective h)] at h1

/-- Only finitely many orbits of mass at least `ε > 0` occur with positive multiplicity in `ξ`. -/
lemma finite_support_ge_mass (ξ : EuclideanOrbitComp d) {ε : ℝ} (hε : 0 < ε) :
    { o : NonzeroSubProbOrbit d | ξ.mult o ≠ 0 ∧ ε ≤ o.mass }.Finite := by
  refine Set.Finite.subset (s := { o | ε ≤ (ξ.mult o : ℝ) * o.mass }) ?_ fun o ⟨hm, hmass⟩ ↦ by
    change ε ≤ (ξ.mult o : ℝ) * o.mass
    have hm1 : (1 : ℝ) ≤ (ξ.mult o : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    nlinarith [o.mass_pos]
  simpa only [Filter.eventually_cofinite, not_lt] using
    ξ.summable_mass.tendsto_cofinite_zero.eventually (gt_mem_nhds hε)

end CarrierAPI

/-! ### 2. Diagonally invariant vanishing test functions and the metric `euclidMVDist` -/

section TestFunctions

variable {d k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Embeds `(k - 1)` difference coordinates into a `k`-tuple anchored at `0` in coordinate `0`. -/
def embedDiff (hk : 1 ≤ k) (y : Fin (k - 1) → E) : Fin k → E :=
  fun i ↦ if h : i.1 = 0 then 0 else y ⟨i.1 - 1, by omega⟩

/-- Extracts the `(k - 1)` difference coordinates `j ↦ x (j + 1) - x 0` of a `k`-tuple. -/
def diffCoords (hk : 1 ≤ k) (x : Fin k → E) : Fin (k - 1) → E :=
  fun j ↦ x ⟨j.1 + 1, by omega⟩ - x ⟨0, hk⟩

lemma continuous_embedDiff (hk : 1 ≤ k) : Continuous (embedDiff (d := d) hk) := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : i.1 = 0
  · simpa [embedDiff, h] using continuous_const
  · simpa [embedDiff, h] using continuous_apply (⟨i.1 - 1, by omega⟩ : Fin (k - 1))

lemma continuous_diffCoords (hk : 1 ≤ k) : Continuous (diffCoords (d := d) hk) :=
  continuous_pi fun _ ↦ (continuous_apply _).sub (continuous_apply _)

@[simp, grind =] lemma diffCoords_embedDiff (hk : 1 ≤ k) (y : Fin (k - 1) → E) :
    diffCoords hk (embedDiff hk y) = y := by ext j; simp [diffCoords, embedDiff]

@[simp] lemma diffCoords_translate (hk : 1 ≤ k) (a : E) (x : Fin k → E) :
    diffCoords hk (fun i ↦ a + x i) = diffCoords hk x := by ext j; simp [diffCoords]

lemma embedDiff_diffCoords (hk : 1 ≤ k) (x : Fin k → E) :
    embedDiff hk (diffCoords hk x) = fun i ↦ (-x ⟨0, hk⟩) + x i := by
  ext i; by_cases h : i.1 = 0
  · have hi : i = ⟨0, hk⟩ := Fin.ext h; simp [embedDiff, hi]
  · have hi : (⟨i.1 - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext (Nat.sub_add_cancel (by omega))
    simp [embedDiff, diffCoords, h, hi, sub_eq_neg_add]

/-- Continuous real functions on `(EuclideanSpace ℝ (Fin d))^k` that are diagonally
translation-invariant and vanish at infinity in difference coordinates. -/
@[ext]
structure EuclidDiagC0 (d k : ℕ) where
  /-- Underlying real-valued function on `k`-tuples in `EuclideanSpace ℝ (Fin d)`. -/
  toFun : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ
  /-- Continuity of the underlying function. -/
  continuous_toFun : Continuous toFun
  /-- Diagonal translation invariance `f(a + x₁, …, a + xₖ) = f(x₁, …, xₖ)`. -/
  trans_inv : ∀ (a : EuclideanSpace ℝ (Fin d)) (x : Fin k → EuclideanSpace ℝ (Fin d)),
    toFun (fun i ↦ a + x i) = toFun x
  /-- Vanishing at infinity in difference coordinates. -/
  zero_at_infty : ∀ (hk : 1 ≤ k),
    Tendsto (fun y : Fin (k - 1) → EuclideanSpace ℝ (Fin d) ↦ toFun (embedDiff hk y))
      (cocompact _) (𝓝 0)

instance instFunLikeEuclidDiagC0 : FunLike (EuclidDiagC0 d k) (Fin k → E) ℝ where
  coe := EuclidDiagC0.toFun
  coe_injective := fun f g h ↦ by cases f; cases g; congr

lemma EuclidDiagC0.apply_eq_embedDiff_diffCoords (f : EuclidDiagC0 d k) (hk : 1 ≤ k)
    (x : Fin k → E) : f x = f (embedDiff hk (diffCoords hk x)) := by
  rw [embedDiff_diffCoords hk x]; exact (f.trans_inv (-x ⟨0, hk⟩) x).symm

/-- Underlying `C₀((ℝ^d)^(k-1), ℝ)` function associated to `f : EuclidDiagC0 d k` (`1 ≤ k`). -/
def EuclidDiagC0.toC0 (hk : 1 ≤ k) (f : EuclidDiagC0 d k) : C₀(Fin (k - 1) → E, ℝ) :=
  ⟨⟨fun y ↦ f (embedDiff hk y), f.continuous_toFun.comp (continuous_embedDiff hk)⟩,
    f.zero_at_infty hk⟩

/-- Constructs an `EuclidDiagC0 d k` test function from `g ∈ C₀((ℝ^d)^(k-1), ℝ)` (`1 ≤ k`). -/
def EuclidDiagC0.ofC0 (hk : 1 ≤ k) (g : C₀(Fin (k - 1) → E, ℝ)) : EuclidDiagC0 d k where
  toFun x := g (diffCoords hk x)
  continuous_toFun := g.continuous.comp (continuous_diffCoords hk)
  trans_inv _ _ := by rw [diffCoords_translate]
  zero_at_infty hk' := by
    have hfun : (fun y ↦ g (diffCoords hk (embedDiff hk' y))) = g := by
      ext y; simp [diffCoords_embedDiff]
    rw [hfun]; exact g.zero_at_infty'

@[simp, grind =] lemma EuclidDiagC0.ofC0_apply (hk : 1 ≤ k) (g : C₀(Fin (k - 1) → E, ℝ))
    (x : Fin k → E) : EuclidDiagC0.ofC0 hk g x = g (diffCoords hk x) := rfl

@[simp, grind =] lemma EuclidDiagC0.toC0_apply (hk : 1 ≤ k) (f : EuclidDiagC0 d k)
    (y : Fin (k - 1) → E) : f.toC0 hk y = f (embedDiff hk y) := rfl

/-- Uniform supremum norm of `f : EuclidDiagC0 d k`. -/
def EuclidDiagC0.supNorm (f : EuclidDiagC0 d k) : ℝ :=
  if hk : 1 ≤ k then ‖(f.toC0 hk).toBCF‖ else |f (fun _ ↦ 0)|

lemma EuclidDiagC0.supNorm_nonneg (f : EuclidDiagC0 d k) : 0 ≤ f.supNorm := by
  unfold EuclidDiagC0.supNorm; split_ifs; · exact norm_nonneg _
  · exact abs_nonneg _

lemma EuclidDiagC0.abs_apply_le_supNorm (f : EuclidDiagC0 d k) (x : Fin k → E) :
    |f x| ≤ f.supNorm := by
  unfold EuclidDiagC0.supNorm; split_ifs with hk
  · rw [f.apply_eq_embedDiff_diffCoords hk x]
    simpa [Real.norm_eq_abs] using
      BoundedContinuousFunction.norm_coe_le_norm (f.toC0 hk).toBCF (diffCoords hk x)
  · rw [show x = fun _ ↦ 0 by ext i; exact False.elim (by have := i.2; omega)]

/-- Bounded continuous function underlying `f : EuclidDiagC0 d k`. -/
def EuclidDiagC0.toBCF (f : EuclidDiagC0 d k) : (Fin k → E) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, f.continuous_toFun⟩ (2 * f.supNorm) fun x y ↦ by
    change |f x - f y| ≤ 2 * f.supNorm
    linarith [abs_sub (f x) (f y), f.abs_apply_le_supNorm x, f.abs_apply_le_supNorm y]

@[simp, grind =] lemma EuclidDiagC0.toBCF_apply (f : EuclidDiagC0 d k) (x : Fin k → E) :
    f.toBCF x = f x := rfl

/-- Characterization of vanishing at infinity via pairwise distances: for `ε > 0`, there is
`R > 0` such that `|f x| < ε` whenever two coordinates of `x` are separated by more than `R`. -/
lemma EuclidDiagC0.exists_radius_abs_lt (f : EuclidDiagC0 d k) (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Fin k → E, (∃ i j : Fin k, R < ‖x i - x j‖) → |f x| < ε := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp
    ((f.zero_at_infty hk1) (Metric.ball_mem_nhds (0 : ℝ) hε))
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : Fin (k - 1) → E)
  refine ⟨2 * max R₀ 1, by positivity, fun x ⟨i, j, hij⟩ ↦ ?_⟩
  rw [f.apply_eq_embedDiff_diffCoords hk1 x]
  have hnot : diffCoords hk1 x ∉ K := fun hmemK ↦ by
    have hnorm : ‖diffCoords hk1 x‖ ≤ max R₀ 1 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hmemK : _ ≤ R₀).trans
        (le_max_left R₀ 1)
    have hcoord : ∀ a : Fin k, ‖x a - x ⟨0, hk1⟩‖ ≤ max R₀ 1 := fun a ↦ by
      by_cases ha : a.1 = 0
      · have ha0 : a = ⟨0, hk1⟩ := Fin.ext ha; rw [ha0, sub_self, norm_zero]; positivity
      · have ha' : (⟨a.1 - 1 + 1, by omega⟩ : Fin k) = a := Fin.ext (Nat.sub_add_cancel (by omega))
        simpa [diffCoords, ha'] using
          (norm_le_pi_norm (diffCoords hk1 x) ⟨a.1 - 1, by omega⟩).trans hnorm
    have htri : ‖x i - x j‖ ≤ ‖x i - x ⟨0, hk1⟩‖ + ‖x j - x ⟨0, hk1⟩‖ := by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (x i - x ⟨0, hk1⟩) (x j - x ⟨0, hk1⟩)
    linarith [hcoord i, hcoord j]
  change |f.toFun _| < ε; simpa [Metric.mem_ball, Real.dist_eq] using hK_sub hnot

/-- Evaluation of `f : EuclidDiagC0 d k` against the `k`-fold product measure `μ^⊗k`. -/
def evalSubProb (f : EuclidDiagC0 d k) (μ : SubProbMeasure d) : ℝ :=
  ∫ x : Fin k → E, f x ∂(Measure.pi fun _ : Fin k ↦ μ.1)

lemma evalSubProb_def (f : EuclidDiagC0 d k) (μ : SubProbMeasure d) :
    evalSubProb f μ = ∫ x : Fin k → E, f x ∂(Measure.pi fun _ : Fin k ↦ μ.1) := rfl

@[simp, grind =] lemma evalSubProb_translateSubProb (f : EuclidDiagC0 d k) (a : E)
    (μ : SubProbMeasure d) : evalSubProb f (translateSubProb a μ) = evalSubProb f μ := by
  rw [evalSubProb_def, evalSubProb_def]
  have hpi : (Measure.pi fun _ : Fin k ↦ (translateSubProb a μ).1) =
      (Measure.pi fun _ : Fin k ↦ μ.1).map (fun x i ↦ a + x i) :=
    (Measure.pi_map_pi (fun _ : Fin k ↦ (continuous_const.add continuous_id).aemeasurable)).symm
  rw [hpi]
  let e : (Fin k → E) ≃ᵐ (Fin k → E) := MeasurableEquiv.addLeft (fun _ ↦ a)
  change ∫ x, f x ∂((Measure.pi fun _ : Fin k ↦ μ.1).map e) = _
  rw [e.measurableEmbedding.integral_map]
  exact integral_congr_ae (ae_of_all _ fun x ↦ f.trans_inv a x)

lemma pi_real_univ (μ : SubProbMeasure d) :
    (Measure.pi fun _ : Fin k ↦ μ.1).real Set.univ = (mass μ) ^ k := by
  rw [Measure.real, ← Set.pi_univ (Set.univ : Set (Fin k)), Measure.pi_pi]
  simp [mass_def, ENNReal.toReal_pow]

lemma EuclidDiagC0.integrable_pi (f : EuclidDiagC0 d k) (μ : SubProbMeasure d) :
    Integrable f (Measure.pi fun _ : Fin k ↦ μ.1) :=
  Integrable.of_bound f.continuous_toFun.aestronglyMeasurable f.supNorm
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact f.abs_apply_le_supNorm x)

lemma abs_evalSubProb_le (f : EuclidDiagC0 d k) (μ : SubProbMeasure d) :
    |evalSubProb f μ| ≤ f.supNorm * (mass μ) ^ k := by
  rw [evalSubProb_def, ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin k ↦ μ.1)
    (C := f.supNorm) (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact f.abs_apply_le_supNorm x)
  rwa [pi_real_univ] at h

lemma abs_evalSubProb_sub_le {f g : EuclidDiagC0 d k} {C : ℝ} (hC : ∀ x, |f x - g x| ≤ C)
    (μ : SubProbMeasure d) : |evalSubProb f μ - evalSubProb g μ| ≤ C * (mass μ) ^ k := by
  rw [evalSubProb_def, evalSubProb_def, ← integral_sub (f.integrable_pi μ) (g.integrable_pi μ),
    ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin k ↦ μ.1)
    (C := C) (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
  rwa [pi_real_univ] at h

lemma evalSubProb_eq_of_toSubProbOrbit_eq (f : EuclidDiagC0 d k) {μ ν : SubProbMeasure d}
    (h : toSubProbOrbit μ = toSubProbOrbit ν) : evalSubProb f μ = evalSubProb f ν := by
  obtain ⟨a, ha⟩ := toSubProbOrbit_eq_iff.mp h; rw [← ha, evalSubProb_translateSubProb]

/-- Evaluation of a test function `f : EuclidDiagC0 d k` on `ξ : EuclideanOrbitComp d`. -/
def evalEuclidComp (f : EuclidDiagC0 d k) (ξ : EuclideanOrbitComp d) : ℝ :=
  ∑' o : NonzeroSubProbOrbit d, (ξ.mult o : ℝ) * evalSubProb f o.rep

lemma evalEuclidComp_def (f : EuclidDiagC0 d k) (ξ : EuclideanOrbitComp d) :
    evalEuclidComp f ξ = ∑' o : NonzeroSubProbOrbit d, (ξ.mult o : ℝ) * evalSubProb f o.rep := rfl

lemma pow_mass_le_mass (hk : 1 ≤ k) (o : NonzeroSubProbOrbit d) : o.mass ^ k ≤ o.mass :=
  (pow_le_pow_of_le_one o.mass_pos.le o.mass_le_one hk).trans_eq (pow_one _)

private lemma summable_and_abs_tsum_mult_le {F : NonzeroSubProbOrbit d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ o, |F o| ≤ C * o.mass) (ξ : EuclideanOrbitComp d) :
    Summable (fun o ↦ (ξ.mult o : ℝ) * F o) ∧ |∑' o, (ξ.mult o : ℝ) * F o| ≤ C := by
  have hle : ∀ o, ‖(ξ.mult o : ℝ) * F o‖ ≤ C * ((ξ.mult o : ℝ) * o.mass) := fun o ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (ξ.mult o : ℝ) * |F o| ≤ (ξ.mult o : ℝ) * (C * o.mass) :=
          mul_le_mul_of_nonneg_left (hF o) (Nat.cast_nonneg _)
      _ = C * ((ξ.mult o : ℝ) * o.mass) := by ring
  have hsum := Summable.of_norm_bounded (ξ.summable_mass.mul_left C) hle
  refine ⟨hsum, ?_⟩; rw [← Real.norm_eq_abs]
  calc ‖∑' o, (ξ.mult o : ℝ) * F o‖ ≤ ∑' o, ‖(ξ.mult o : ℝ) * F o‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' o, C * ((ξ.mult o : ℝ) * o.mass) :=
        Summable.tsum_le_tsum hle hsum.norm (ξ.summable_mass.mul_left C)
    _ = C * ∑' o, (ξ.mult o : ℝ) * o.mass := tsum_mul_left
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left ξ.totalMass_le_one hC
    _ = C := mul_one _

lemma summable_evalEuclidComp (f : EuclidDiagC0 d k) (hk : 1 ≤ k) (ξ : EuclideanOrbitComp d) :
    Summable (fun o : NonzeroSubProbOrbit d ↦ (ξ.mult o : ℝ) * evalSubProb f o.rep) :=
  (summable_and_abs_tsum_mult_le f.supNorm_nonneg (fun o ↦
    (by simpa using abs_evalSubProb_le f o.rep : |evalSubProb f o.rep| ≤ f.supNorm * o.mass ^ k)
      |>.trans (mul_le_mul_of_nonneg_left (pow_mass_le_mass hk o) f.supNorm_nonneg)) ξ).1

lemma abs_evalEuclidComp_le (f : EuclidDiagC0 d k) (hk : 1 ≤ k) (ξ : EuclideanOrbitComp d) :
    |evalEuclidComp f ξ| ≤ f.supNorm :=
  (summable_and_abs_tsum_mult_le f.supNorm_nonneg (fun o ↦
    (by simpa using abs_evalSubProb_le f o.rep : |evalSubProb f o.rep| ≤ f.supNorm * o.mass ^ k)
      |>.trans (mul_le_mul_of_nonneg_left (pow_mass_le_mass hk o) f.supNorm_nonneg)) ξ).2

lemma abs_evalEuclidComp_sub_le {f g : EuclidDiagC0 d k} (hk : 1 ≤ k) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |f x - g x| ≤ C) (ξ : EuclideanOrbitComp d) :
    |evalEuclidComp f ξ - evalEuclidComp g ξ| ≤ C := by
  rw [evalEuclidComp_def, evalEuclidComp_def,
    ← Summable.tsum_sub (summable_evalEuclidComp f hk ξ) (summable_evalEuclidComp g hk ξ)]
  have hfun : (fun o : NonzeroSubProbOrbit d ↦
      (ξ.mult o : ℝ) * evalSubProb f o.rep - (ξ.mult o : ℝ) * evalSubProb g o.rep) =
      fun o ↦ (ξ.mult o : ℝ) * (evalSubProb f o.rep - evalSubProb g o.rep) := by ext o; ring
  rw [hfun]
  exact (summable_and_abs_tsum_mult_le hC0 (fun o ↦
    (by simpa using abs_evalSubProb_sub_le hC o.rep : _ ≤ C * o.mass ^ k).trans
      (mul_le_mul_of_nonneg_left (pow_mass_le_mass hk o) hC0)) ξ).2

@[simp, grind =] lemma evalEuclidComp_embedProbOrbit (f : EuclidDiagC0 d k) (p : ProbOrbit d) :
    evalEuclidComp f (embedProbOrbit p) = evalSubProb f p.rep.1 := by
  classical
  rw [evalEuclidComp_def, tsum_eq_single p.toNonzeroOrbit]
  · simp [embedProbOrbit_mult, NonzeroSubProbOrbit.rep, ProbOrbit.toNonzeroOrbit, ProbOrbit.rep]
  · intro o ho; simp [embedProbOrbit_mult, ho]

@[simp, grind =] lemma evalEuclidComp_zeroComp (f : EuclidDiagC0 d k) :
    evalEuclidComp f (zeroComp d) = 0 := by simp [evalEuclidComp_def, zeroComp]

/-- A countable family of test functions `(k r, f r)` in `⋃_{m ≥ 2} EuclidDiagC0 d m` that is
uniformly dense in `EuclidDiagC0 d m` for every `m ≥ 2`. -/
structure EuclidDenseTestSeq (d : ℕ) where
  /-- Arity `k r ≥ 2` of the `r`-th test function. -/
  k : ℕ → ℕ
  /-- Every test function has arity at least `2`. -/
  hk : ∀ r, 2 ≤ k r
  /-- The `r`-th diagonally invariant vanishing test function. -/
  f : ∀ r, EuclidDiagC0 d (k r)
  /-- Uniform density in `EuclidDiagC0 d m` for every `m ≥ 2`. -/
  dense : ∀ (m : ℕ), 2 ≤ m → ∀ (g : EuclidDiagC0 d m) {ε : ℝ}, 0 < ε →
    ∃ r, ∃ h : k r = m, ∀ x : Fin (k r) → EuclideanSpace ℝ (Fin d),
      |f r x - g (fun i ↦ x (i.cast h.symm))| ≤ ε

/-- Supremum norm `(T.f r).supNorm` of the `r`-th test function in `T`. -/
def EuclidDenseTestSeq.supNorm (T : EuclidDenseTestSeq d) (r : ℕ) : ℝ := (T.f r).supNorm

lemma EuclidDenseTestSeq.supNorm_nonneg (T : EuclidDenseTestSeq d) (r : ℕ) : 0 ≤ T.supNorm r :=
  (T.f r).supNorm_nonneg

private def ofCompactlySupported {m : ℕ} (hm : 1 ≤ m) (h : C_c(Fin (m - 1) → E, ℝ)) :
    EuclidDiagC0 d m :=
  EuclidDiagC0.ofC0 hm ⟨h.toContinuousMap, HasCompactSupport.is_zero_at_infty h.hasCompactSupport⟩

/-- Existence of a countable uniformly dense test sequence `EuclidDenseTestSeq d`. -/
theorem exists_euclidDenseTestSeq (d : ℕ) : Nonempty (EuclidDenseTestSeq d) := by
  choose D hD using fun m : ℕ ↦ MeasureTheory.exists_countable_dense_compactlySupported
    (α := Fin (m - 1) → EuclideanSpace ℝ (Fin d))
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let kFun : ℕ → ℕ := fun r ↦ (e r).1 + 2
  refine ⟨⟨kFun, fun _ ↦ by dsimp [kFun]; omega,
    fun r ↦ ofCompactlySupported (by dsimp [kFun]; omega) (D (kFun r) (e r).2),
    fun m hm g ε hε ↦ ?_⟩⟩
  have hm1 : 1 ≤ m := by omega
  let g0 : C₀(Fin (m - 1) → EuclideanSpace ℝ (Fin d), ℝ) := g.toC0 hm1
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    Filter.mem_cocompact.mp (g0.zero_at_infty' (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε)))
  obtain ⟨χ, hχ1, hχ2, _, hχ4⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK_comp isOpen_univ (subset_univ K)
  let h_cc : C_c(Fin (m - 1) → EuclideanSpace ℝ (Fin d), ℝ) :=
    ⟨g0.toContinuousMap * χ, HasCompactSupport.mul_left (hasCompactSupport_def.mpr hχ2)⟩
  obtain ⟨_, _, _, hDj⟩ := hD m h_cc
  obtain ⟨j, _, hj⟩ := hDj (ε / 2) (half_pos hε)
  let r₀ : ℕ := e.symm (m - 2, j)
  have hkr₀ : kFun r₀ = m := by dsimp [kFun, r₀, e]; simp; omega
  have hr₀2 : (e r₀).2 = j := by simp [r₀, e]
  refine ⟨r₀, hkr₀, fun x ↦ ?_⟩
  have hmain : ∀ (k' j' : ℕ) (hk1 : 1 ≤ k') (hk' : k' = m) (hj' : j' = j)
      (z : Fin k' → EuclideanSpace ℝ (Fin d)),
      |ofCompactlySupported hk1 (D k' j') z - g (fun i ↦ z (i.cast hk'.symm))| ≤ ε := by
    intro k' j' hk1 hk' hj' z; subst hk'; subst hj'
    change |D k' j' (diffCoords hk1 z) - g z| ≤ ε
    rw [g.apply_eq_embedDiff_diffCoords hk1 z]; set y := diffCoords hk1 z
    have hfg0 : |h_cc y - g0 y| ≤ ε / 2 := by
      change |g0 y * χ y - g0 y| ≤ ε / 2
      by_cases hy : y ∈ K
      · simp [hχ1 hy]; linarith
      · have hg_lt : |g0 y| < ε / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hK_sub hy
        rw [show g0 y * χ y - g0 y = -(g0 y * (1 - χ y)) by ring, abs_neg, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (hχ4 y).2)]
        nlinarith [(hχ4 y).1, abs_nonneg (g0 y)]
    change |D k' j' y - g0 y| ≤ ε
    linarith [abs_sub_le (D k' j' y) (h_cc y) (g0 y), abs_sub_comm (D k' j' y) (h_cc y), hj y]
  exact hmain (kFun r₀) (e r₀).2 (by dsimp [kFun]; omega) hkr₀ hr₀2 x

/-- The Mukherjee–Varadhan metric on `EuclideanOrbitComp d` induced by a dense test sequence `T`. -/
def euclidMVDist (T : EuclidDenseTestSeq d) (ξ ξ' : EuclideanOrbitComp d) : ℝ :=
  ∑' r : ℕ, (1 / 2 ^ (r + 1) : ℝ) * (1 / (1 + T.supNorm r)) *
    |evalEuclidComp (T.f r) ξ - evalEuclidComp (T.f r) ξ'|

lemma euclidMVDist_def (T : EuclidDenseTestSeq d) (ξ ξ' : EuclideanOrbitComp d) :
    euclidMVDist T ξ ξ' = ∑' r : ℕ, (1 / 2 ^ (r + 1) : ℝ) * (1 / (1 + T.supNorm r)) *
      |evalEuclidComp (T.f r) ξ - evalEuclidComp (T.f r) ξ'| := rfl

lemma euclidMVDist_term_nonneg (T : EuclidDenseTestSeq d) (ξ ξ' : EuclideanOrbitComp d)
    (r : ℕ) : 0 ≤ (1 / 2 ^ (r + 1) : ℝ) * (1 / (1 + T.supNorm r)) *
      |evalEuclidComp (T.f r) ξ - evalEuclidComp (T.f r) ξ'| := by
  have h1 : 0 < 1 + T.supNorm r := by linarith [T.supNorm_nonneg r]
  positivity

lemma euclidMVDist_term_le (T : EuclidDenseTestSeq d) (ξ ξ' : EuclideanOrbitComp d)
    (r : ℕ) : (1 / 2 ^ (r + 1) : ℝ) * (1 / (1 + T.supNorm r)) *
      |evalEuclidComp (T.f r) ξ - evalEuclidComp (T.f r) ξ'| ≤ (1 / 2 : ℝ) ^ r := by
  have hk1 : 1 ≤ T.k r := by linarith [T.hk r]
  have hpos : 0 < 1 + T.supNorm r := by linarith [T.supNorm_nonneg r]
  have hdiff : |evalEuclidComp (T.f r) ξ - evalEuclidComp (T.f r) ξ'| ≤ 2 * (1 + T.supNorm r) := by
    have h1 := abs_evalEuclidComp_le (T.f r) hk1 ξ; have h2 := abs_evalEuclidComp_le (T.f r) hk1 ξ'
    have h3 := abs_sub (evalEuclidComp (T.f r) ξ) (evalEuclidComp (T.f r) ξ')
    change _ ≤ 2 * (1 + (T.f r).supNorm); linarith
  calc _ ≤ (1 / 2 ^ (r + 1) : ℝ) * (1 / (1 + T.supNorm r)) * (2 * (1 + T.supNorm r)) := by gcongr
    _ = (1 / 2 : ℝ) ^ r := by rw [one_div_pow, pow_succ]; field_simp

lemma summable_euclidMVDist (T : EuclidDenseTestSeq d) (ξ ξ' : EuclideanOrbitComp d) :
    Summable fun r : ℕ ↦ (1 / 2 ^ (r + 1) : ℝ) * (1 / (1 + T.supNorm r)) *
      |evalEuclidComp (T.f r) ξ - evalEuclidComp (T.f r) ξ'| :=
  Summable.of_nonneg_of_le (euclidMVDist_term_nonneg T ξ ξ') (euclidMVDist_term_le T ξ ξ')
    summable_geometric_two

@[simp, grind =] lemma euclidMVDist_self (T : EuclidDenseTestSeq d) (ξ : EuclideanOrbitComp d) :
    euclidMVDist T ξ ξ = 0 := by simp [euclidMVDist_def]

lemma euclidMVDist_nonneg (T : EuclidDenseTestSeq d) (ξ ξ' : EuclideanOrbitComp d) :
    0 ≤ euclidMVDist T ξ ξ' := tsum_nonneg (euclidMVDist_term_nonneg T ξ ξ')

lemma euclidMVDist_comm (T : EuclidDenseTestSeq d) (ξ ξ' : EuclideanOrbitComp d) :
    euclidMVDist T ξ ξ' = euclidMVDist T ξ' ξ := by simp only [euclidMVDist_def, abs_sub_comm]

lemma euclidMVDist_triangle (T : EuclidDenseTestSeq d) (ξ₁ ξ₂ ξ₃ : EuclideanOrbitComp d) :
    euclidMVDist T ξ₁ ξ₃ ≤ euclidMVDist T ξ₁ ξ₂ + euclidMVDist T ξ₂ ξ₃ := by
  rw [euclidMVDist_def, euclidMVDist_def, euclidMVDist_def,
    ← Summable.tsum_add (summable_euclidMVDist T ξ₁ ξ₂) (summable_euclidMVDist T ξ₂ ξ₃)]
  refine Summable.tsum_le_tsum (fun r ↦ ?_) (summable_euclidMVDist T ξ₁ ξ₃)
    ((summable_euclidMVDist T ξ₁ ξ₂).add (summable_euclidMVDist T ξ₂ ξ₃))
  have h1 : 0 < 1 + T.supNorm r := by linarith [T.supNorm_nonneg r]
  have hw : 0 ≤ (1 / 2 ^ (r + 1) : ℝ) * (1 / (1 + T.supNorm r)) := by positivity
  calc _ ≤ (1 / 2 ^ (r + 1) : ℝ) * (1 / (1 + T.supNorm r)) *
        (|evalEuclidComp (T.f r) ξ₁ - evalEuclidComp (T.f r) ξ₂| +
         |evalEuclidComp (T.f r) ξ₂ - evalEuclidComp (T.f r) ξ₃|) :=
        mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) hw
    _ = _ := by ring

/-- Convergence in `euclidMVDist T` is equivalent to convergence of `evalEuclidComp (T.f r)` for
every `r : ℕ`. -/
lemma tendsto_euclidMVDist_zero_iff (T : EuclidDenseTestSeq d)
    (ξ : ℕ → EuclideanOrbitComp d) (η : EuclideanOrbitComp d) :
    Tendsto (fun n ↦ euclidMVDist T (ξ n) η) atTop (𝓝 0) ↔
      ∀ r : ℕ, Tendsto (fun n ↦ evalEuclidComp (T.f r) (ξ n)) atTop
        (𝓝 (evalEuclidComp (T.f r) η)) := by
  constructor
  · intro h r; rw [Metric.tendsto_atTop] at h ⊢; intro ε hε
    have h1 : 0 < 1 + T.supNorm r := by linarith [T.supNorm_nonneg r]
    have hw : 0 < (1 / 2 ^ (r + 1) : ℝ) * (1 / (1 + T.supNorm r)) := by positivity
    obtain ⟨N, hN⟩ := h (((1 / 2 ^ (r + 1) : ℝ) * (1 / (1 + T.supNorm r))) * ε) (mul_pos hw hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle := Summable.le_tsum (summable_euclidMVDist T (ξ n) η) r
      fun j _ ↦ euclidMVDist_term_nonneg T (ξ n) η j
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (euclidMVDist_nonneg T (ξ n) η)] at hlt
    rw [Real.dist_eq]; exact (mul_lt_mul_iff_right₀ hw).mp (lt_of_le_of_lt hle hlt)
  · intro h; rw [show (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) by simp]
    refine tendsto_tsum_of_dominated_convergence summable_geometric_two (fun r ↦ ?_)
      (Eventually.of_forall fun n r ↦ ?_)
    · have hsub : Tendsto (fun n ↦ |evalEuclidComp (T.f r) (ξ n) - evalEuclidComp (T.f r) η|)
          atTop (𝓝 0) := by
        simpa [sub_self] using ((h r).sub (tendsto_const_nhds (x := evalEuclidComp (T.f r) η))).abs
      simpa using tendsto_const_nhds.mul hsub
    · rw [Real.norm_eq_abs, abs_of_nonneg (euclidMVDist_term_nonneg T (ξ n) η r)]
      exact euclidMVDist_term_le T (ξ n) η r

lemma tendsto_euclidMVDist_of_forall_eval (T : EuclidDenseTestSeq d)
    (ξ : ℕ → EuclideanOrbitComp d) (η : EuclideanOrbitComp d)
    (h : ∀ (k : ℕ), 2 ≤ k → ∀ (f : EuclidDiagC0 d k),
      Tendsto (fun n ↦ evalEuclidComp f (ξ n)) atTop (𝓝 (evalEuclidComp f η))) :
    Tendsto (fun n ↦ euclidMVDist T (ξ n) η) atTop (𝓝 0) :=
  (tendsto_euclidMVDist_zero_iff T ξ η).mpr fun r ↦ h (T.k r) (T.hk r) (T.f r)

end TestFunctions

/-! ### 3. Metric definiteness via Fourier kernels and Vandermonde separation -/

section Definiteness

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Casts an `EuclidDiagC0 d k₂` test function along an arity equality `k₁ = k₂`. -/
def castDiag {k₁ k₂ : ℕ} (h : k₁ = k₂) (g : EuclidDiagC0 d k₂) : EuclidDiagC0 d k₁ where
  toFun x := g (fun i ↦ x (i.cast h.symm))
  continuous_toFun := g.continuous_toFun.comp (continuous_pi fun _ ↦ continuous_apply _)
  trans_inv a x := g.trans_inv a (fun i ↦ x (i.cast h.symm))
  zero_at_infty hk₁ := by subst h; exact g.zero_at_infty hk₁

private lemma evalEuclidComp_eq_of_euclidMVDist_eq_zero {T : EuclidDenseTestSeq d}
    {ξ ξ' : EuclideanOrbitComp d} (hdist : euclidMVDist T ξ ξ' = 0)
    {k : ℕ} (hk : 2 ≤ k) (g : EuclidDiagC0 d k) : evalEuclidComp g ξ = evalEuclidComp g ξ' := by
  have hT : ∀ r, evalEuclidComp (T.f r) ξ = evalEuclidComp (T.f r) ξ' := fun r ↦ by
    have hle := Summable.le_tsum (summable_euclidMVDist T ξ ξ') r
      fun j _ ↦ euclidMVDist_term_nonneg T ξ ξ' j
    rw [← euclidMVDist_def, hdist] at hle
    have h1 : 0 < 1 + T.supNorm r := by linarith [T.supNorm_nonneg r]
    have hw : 0 < (1 / 2 ^ (r + 1) : ℝ) * (1 / (1 + T.supNorm r)) := by positivity
    exact sub_eq_zero.mp (abs_eq_zero.mp
      ((mul_eq_zero.mp (le_antisymm hle (euclidMVDist_term_nonneg T ξ ξ' r))).resolve_left hw.ne'))
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨r, hkr, hr⟩ := T.dense k hk g (half_pos hε)
  have hcast : ∀ η, evalEuclidComp (castDiag hkr g) η = evalEuclidComp g η := by
    intro η; revert hr; cases hkr; intro _; rfl
  have h1 := abs_evalEuclidComp_sub_le (f := T.f r) (g := castDiag hkr g)
    (by linarith [T.hk r]) (half_pos hε).le hr ξ
  have h2 := abs_evalEuclidComp_sub_le (f := T.f r) (g := castDiag hkr g)
    (by linarith [T.hk r]) (half_pos hε).le hr ξ'
  rw [hcast] at h1 h2; rw [Real.dist_eq]
  calc |evalEuclidComp g ξ - evalEuclidComp g ξ'|
      ≤ |evalEuclidComp g ξ - evalEuclidComp (T.f r) ξ| +
          |evalEuclidComp (T.f r) ξ - evalEuclidComp g ξ'| := abs_sub_le _ _ _
    _ = |evalEuclidComp (T.f r) ξ - evalEuclidComp g ξ| +
          |evalEuclidComp (T.f r) ξ' - evalEuclidComp g ξ'| := by
        rw [abs_sub_comm (evalEuclidComp g ξ), hT r]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

private def charFunProd (o : NonzeroSubProbOrbit d) {k : ℕ} (t : Fin k → E) : ℂ :=
  ∏ i : Fin k, charFun o.rep.1 (t i)

private lemma norm_charFunProd_le (o : NonzeroSubProbOrbit d) {k : ℕ} (t : Fin k → E) :
    ‖charFunProd o t‖ ≤ o.mass ^ k := by
  rw [charFunProd, norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
    simpa [Measure.real, ← mass_def, NonzeroSubProbOrbit.mass_rep] using
      norm_charFun_le (μ := o.rep.1) (t i)).trans_eq (by simp)

private lemma tsum_charFunProd_eq_of_euclidMVDist_eq_zero {T : EuclidDenseTestSeq d}
    {ξ ξ' : EuclideanOrbitComp d} (hdist : euclidMVDist T ξ ξ' = 0)
    {k : ℕ} (hk : 2 ≤ k) (t : Fin k → E) (ht : ∑ i, t i = 0) :
    ∑' o : NonzeroSubProbOrbit d, (ξ.mult o : ℂ) * charFunProd o t =
      ∑' o : NonzeroSubProbOrbit d, (ξ'.mult o : ℂ) * charFunProd o t := by
  have hk1 : 1 ≤ k := by omega
  choose χ hχ1 hχ2 _ hχ4 using fun n : ℕ ↦ exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_closedBall (0 : Fin (k - 1) → E) (n : ℝ)) isOpen_univ (subset_univ _)
  have hinner : Continuous fun x : Fin k → E ↦ ∑ i, ⟪x i, t i⟫ := by fun_prop
  let cut (trig : ℝ → ℝ) (htc : Continuous trig) (n : ℕ) : EuclidDiagC0 d k :=
    ⟨fun x ↦ trig (∑ i, ⟪x i, t i⟫) * χ n (diffCoords hk1 x),
      (htc.comp hinner).mul ((χ n).continuous.comp (continuous_diffCoords hk1)),
      fun a x ↦ by
        rw [show ∑ i, ⟪a + x i, t i⟫ = ∑ i, ⟪x i, t i⟫ by
          simp_rw [inner_add_left, Finset.sum_add_distrib, ← inner_sum, ht, inner_zero_right,
            zero_add], diffCoords_translate],
      fun hk' ↦ by
        rw [show (fun y ↦ trig (∑ i, ⟪embedDiff hk' y i, t i⟫) *
            χ n (diffCoords hk1 (embedDiff hk' y))) =
            fun y ↦ trig (∑ i, ⟪embedDiff hk' y i, t i⟫) * χ n y by
          ext y; simp [diffCoords_embedDiff]]
        exact (HasCompactSupport.mul_left (hasCompactSupport_def.mpr (hχ2 n))).is_zero_at_infty⟩
  have htrig : ∀ (trig : ℝ → ℝ), Continuous trig → (∀ r, |trig r| ≤ 1) →
      ∑' o : NonzeroSubProbOrbit d, (ξ.mult o : ℝ) *
        ∫ x : Fin k → E, trig (∑ i, ⟪x i, t i⟫) ∂(Measure.pi fun _ : Fin k ↦ o.rep.1) =
      ∑' o : NonzeroSubProbOrbit d, (ξ'.mult o : ℝ) *
        ∫ x : Fin k → E, trig (∑ i, ⟪x i, t i⟫) ∂(Measure.pi fun _ : Fin k ↦ o.rep.1) := by
    intro trig htc htl
    have hle1 : ∀ n x, |cut trig htc n x| ≤ 1 := fun n x ↦ by
      change |trig _ * χ n _| ≤ 1; rw [abs_mul, abs_of_nonneg (hχ4 n _).1]
      nlinarith [htl (∑ i, ⟪x i, t i⟫), (hχ4 n (diffCoords hk1 x)).1, (hχ4 n (diffCoords hk1 x)).2]
    have htend : ∀ η : EuclideanOrbitComp d, Tendsto (fun n ↦ evalEuclidComp (cut trig htc n) η)
        atTop (𝓝 (∑' o : NonzeroSubProbOrbit d, (η.mult o : ℝ) *
          ∫ x : Fin k → E, trig (∑ i, ⟪x i, t i⟫) ∂(Measure.pi fun _ : Fin k ↦ o.rep.1))) :=
      fun η ↦ tendsto_tsum_of_dominated_convergence η.summable_mass (fun o ↦
        tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun n ↦ (cut trig htc n).continuous_toFun.aestronglyMeasurable) (integrable_const 1)
          (fun n ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hle1 n x)
          (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <| by
            obtain ⟨N, hN⟩ := exists_nat_ge ‖diffCoords hk1 x‖
            filter_upwards [Filter.eventually_ge_atTop N] with n hn
            have hm : diffCoords hk1 x ∈ Metric.closedBall (0 : Fin (k - 1) → E) (n : ℝ) := by
              rw [Metric.mem_closedBall, dist_zero_right]; exact hN.trans (by exact_mod_cast hn)
            change trig _ = trig _ * χ n (diffCoords hk1 x); rw [hχ1 n hm, Pi.one_apply, mul_one])))
        (Eventually.of_forall fun n o ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hb := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin k ↦ o.rep.1)
            (C := 1) (f := cut trig htc n)
            (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hle1 n x)
          rw [pi_real_univ, NonzeroSubProbOrbit.mass_rep, one_mul, Real.norm_eq_abs] at hb
          exact mul_le_mul_of_nonneg_left (hb.trans (pow_mass_le_mass hk1 o)) (Nat.cast_nonneg _))
    have h1 := htend ξ
    rw [show (fun n ↦ evalEuclidComp (cut trig htc n) ξ) =
      fun n ↦ evalEuclidComp (cut trig htc n) ξ' from
      funext fun _ ↦ evalEuclidComp_eq_of_euclidMVDist_eq_zero hdist hk _] at h1
    exact tendsto_nhds_unique h1 (htend ξ')
  have hsum_t : ∀ (trig : ℝ → ℝ), (∀ r, |trig r| ≤ 1) → ∀ (η : EuclideanOrbitComp d),
      Summable fun o : NonzeroSubProbOrbit d ↦ (η.mult o : ℝ) *
        ∫ x : Fin k → E, trig (∑ i, ⟪x i, t i⟫) ∂(Measure.pi fun _ : Fin k ↦ o.rep.1) :=
    fun trig htl η ↦ Summable.of_norm_bounded η.summable_mass fun o ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hb := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin k ↦ o.rep.1)
        (C := 1) (f := fun x : Fin k → E ↦ trig (∑ i, ⟪x i, t i⟫))
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact htl _)
      rw [pi_real_univ, NonzeroSubProbOrbit.mass_rep, one_mul, Real.norm_eq_abs] at hb
      exact mul_le_mul_of_nonneg_left (hb.trans (pow_mass_le_mass hk1 o)) (Nat.cast_nonneg _)
  have hsplit : ∀ (η : EuclideanOrbitComp d),
      ∑' o : NonzeroSubProbOrbit d, (η.mult o : ℂ) * charFunProd o t =
        ((∑' o : NonzeroSubProbOrbit d, (η.mult o : ℝ) *
          ∫ x, Real.cos (∑ i, ⟪x i, t i⟫) ∂(Measure.pi fun _ : Fin k ↦ o.rep.1) : ℝ) : ℂ) +
        ((∑' o : NonzeroSubProbOrbit d, (η.mult o : ℝ) *
          ∫ x, Real.sin (∑ i, ⟪x i, t i⟫) ∂(Measure.pi fun _ : Fin k ↦ o.rep.1) : ℝ) : ℂ) *
          Complex.I := fun η ↦ by
    have hsc : Summable (fun o : NonzeroSubProbOrbit d ↦ (((η.mult o : ℝ) *
        ∫ x, Real.cos (∑ i, ⟪x i, t i⟫) ∂(Measure.pi fun _ : Fin k ↦ o.rep.1) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.summable (hsum_t Real.cos Real.abs_cos_le_one η)
    have hss : Summable (fun o : NonzeroSubProbOrbit d ↦ (((η.mult o : ℝ) *
        ∫ x, Real.sin (∑ i, ⟪x i, t i⟫) ∂(Measure.pi fun _ : Fin k ↦ o.rep.1) : ℝ) : ℂ) *
        Complex.I) :=
      (Complex.ofRealCLM.summable (hsum_t Real.sin Real.abs_sin_le_one η)).mul_right _
    rw [Complex.ofReal_tsum, Complex.ofReal_tsum, ← tsum_mul_right, ← Summable.tsum_add hsc hss]
    congr 1; ext o
    have hexp_eq : ∫ x : Fin k → E, Complex.exp ((∑ i, ⟪x i, t i⟫ : ℝ) * Complex.I)
        ∂(Measure.pi fun _ : Fin k ↦ o.rep.1) = charFunProd o t := by
      rw [show (fun x : Fin k → E ↦ Complex.exp ((∑ i, ⟪x i, t i⟫ : ℝ) * Complex.I)) =
          fun x ↦ ∏ i : Fin k, Complex.exp ((⟪x i, t i⟫ : ℂ) * Complex.I) by
        ext x; rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]]
      exact integral_fintype_prod_eq_prod fun i y ↦ Complex.exp ((⟪y, t i⟫ : ℂ) * Complex.I)
    rw [← hexp_eq]; simp_rw [Complex.exp_ofReal_mul_I, ← Complex.ofRealCLM_apply]
    have hci : Integrable (fun x : Fin k → E ↦ Real.cos (∑ i, ⟪x i, t i⟫))
        (Measure.pi fun _ : Fin k ↦ o.rep.1) := Integrable.of_bound
      (Real.continuous_cos.comp hinner).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hsi : Integrable (fun x : Fin k → E ↦ Real.sin (∑ i, ⟪x i, t i⟫))
        (Measure.pi fun _ : Fin k ↦ o.rep.1) := Integrable.of_bound
      (Real.continuous_sin.comp hinner).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    rw [integral_add (Complex.ofRealCLM.integrable_comp hci)
        ((Complex.ofRealCLM.integrable_comp hsi).mul_const Complex.I), integral_mul_const,
      Complex.ofRealCLM.integral_comp_comm hci, Complex.ofRealCLM.integral_comp_comm hsi]
    simp only [Complex.ofRealCLM_apply]; push_cast; ring
  rw [hsplit ξ, hsplit ξ', htrig Real.cos Real.continuous_cos Real.abs_cos_le_one,
    htrig Real.sin Real.continuous_sin Real.abs_sin_le_one]

private lemma exists_inner_of_local_add {φ : E → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : ContinuousAt φ 0)
    (hadd : ∀ u v, ‖u‖ < δ / 2 → ‖v‖ < δ / 2 → φ (u + v) = φ u + φ v) :
    ∃ a : E, ∀ t, ‖t‖ < δ / 4 → φ t = ⟪a, t⟫ := by
  have h2_le : ∀ {k m : ℕ}, k ≤ m → ∀ t : E, ‖t‖ < (2 : ℝ) ^ k * (δ / 4) →
      (2 : ℝ) ^ k * φ ((1 / (2 : ℝ) ^ k) • t) = (2 : ℝ) ^ m * φ ((1 / (2 : ℝ) ^ m) • t) := by
    intro k m hkm t ht; induction hkm with
    | refl => rfl
    | @step m hkm ih =>
      have hm_lt : ‖t‖ < (2 : ℝ) ^ m * (δ / 4) := lt_of_lt_of_le ht
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hkm) (by positivity))
      have hnorm : ‖(1 / (2 : ℝ) ^ (m + 1)) • t‖ < δ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div_mul_eq_div,
          div_lt_iff₀ (by positivity), pow_succ]; nlinarith [pow_pos (zero_lt_two (α := ℝ)) m]
      refine ih.trans ?_
      rw [show (1 / (2 : ℝ) ^ m) • t = (1 / (2 : ℝ) ^ (m + 1)) • t + (1 / (2 : ℝ) ^ (m + 1)) • t by
        rw [← add_smul]; congr 1; rw [pow_succ]; field_simp; ring, hadd _ _ hnorm hnorm, pow_succ]
      ring
  have hex : ∀ t : E, ∃ k : ℕ, ‖t‖ < (2 : ℝ) ^ k * (δ / 4) := fun t ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (‖t‖ / (δ / 4))
    exact ⟨k, lt_of_lt_of_le ((div_lt_iff₀ (by positivity)).mp hk)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
        (by positivity))⟩
  choose K hK using hex
  let Ψfun : E → ℝ := fun t ↦ (2 : ℝ) ^ K t * φ ((1 / (2 : ℝ) ^ K t) • t)
  have hΨ_eq : ∀ (k : ℕ) (t : E), ‖t‖ < (2 : ℝ) ^ k * (δ / 4) →
      Ψfun t = (2 : ℝ) ^ k * φ ((1 / (2 : ℝ) ^ k) • t) := fun k t ht ↦ by
    rcases le_total (K t) k with hle | hle
    · exact h2_le hle t (hK t)
    · exact (h2_le hle t ht).symm
  let Ψ : E →+ ℝ :=
    { toFun := Ψfun
      map_zero' := by
        rw [hΨ_eq 0 0 (by simp only [norm_zero, pow_zero, one_mul]; positivity)]
        have h0 := hadd 0 0 (by simp only [norm_zero]; positivity)
          (by simp only [norm_zero]; positivity)
        simp only [add_zero, pow_zero, div_one, one_smul, one_mul] at h0 ⊢; linarith
      map_add' := fun u v ↦ by
        let m := max (max (K u) (K v)) (K (u + v))
        have hle_m : ∀ w : E, K w ≤ m → ‖w‖ < (2 : ℝ) ^ m * (δ / 4) := fun w hw ↦
          lt_of_lt_of_le (hK w) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw)
            (by positivity))
        have hm_u := hle_m u ((le_max_left _ _).trans (le_max_left _ _))
        have hm_v := hle_m v ((le_max_right _ _).trans (le_max_left _ _))
        have hm_uv := hle_m (u + v) (le_max_right _ _)
        have hsc : ∀ w : E, ‖w‖ < (2 : ℝ) ^ m * (δ / 4) → ‖(1 / (2 : ℝ) ^ m) • w‖ < δ / 2 :=
          fun w hw ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div_mul_eq_div,
              div_lt_iff₀ (by positivity)]
            nlinarith [pow_pos (zero_lt_two (α := ℝ)) m]
        rw [hΨ_eq m (u + v) hm_uv, hΨ_eq m u hm_u, hΨ_eq m v hm_v, smul_add,
          hadd _ _ (hsc u hm_u) (hsc v hm_v)]; ring }
  have hΨ_small : ∀ t, ‖t‖ < δ / 4 → Ψ t = φ t := fun t ht ↦ by
    simpa [Ψ] using hΨ_eq 0 t (by simpa using ht)
  have hΨ_cont : Continuous Ψ := continuous_of_continuousAt_zero Ψ <| hcont.congr <| by
    filter_upwards [Metric.ball_mem_nhds (0 : E) (by positivity : 0 < δ / 4)] with t ht
    exact (hΨ_small t (by simpa [Metric.mem_ball, dist_zero_right] using ht)).symm
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (Ψ.toRealLinearMap hΨ_cont), fun t ht ↦ ?_⟩
  simpa [InnerProductSpace.toDual_symm_apply] using (hΨ_small t ht).symm

private lemma eq_of_charFunProd_eq {o₁ o₂ : NonzeroSubProbOrbit d}
    (hΦ : ∀ (k : ℕ), 2 ≤ k → ∀ (t : Fin k → E), ∑ i, t i = 0 →
      charFunProd o₁ t = charFunProd o₂ t) : o₁ = o₂ := by
  let μ₁ := o₁.rep.1; let μ₂ := o₂.rep.1
  have hmass : o₁.mass = o₂.mass := by
    have h2 := hΦ 2 le_rfl (fun _ ↦ 0) (by simp)
    simp only [charFunProd, Fin.prod_univ_two, charFun_zero, Measure.real,
      ← mass_def, NonzeroSubProbOrbit.mass_rep] at h2
    have hsq : o₁.mass ^ 2 = o₂.mass ^ 2 := by
      exact_mod_cast (by simpa [sq] using h2 : ((o₁.mass ^ 2 : ℝ) : ℂ) = ((o₂.mass ^ 2 : ℝ) : ℂ))
    nlinarith [o₁.mass_pos, o₂.mass_pos]
  have hnorm_eq : ∀ t : E, ‖charFun μ₁ t‖ = ‖charFun μ₂ t‖ := fun t ↦ by
    have h2 := hΦ 2 le_rfl ![t, -t] (by simp)
    simp only [charFunProd, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      charFun_neg] at h2
    have hsq : ‖charFun μ₁ t‖ ^ 2 = ‖charFun μ₂ t‖ ^ 2 := by
      exact_mod_cast (by simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq] using h2 :
        (‖charFun μ₁ t‖ ^ 2 : ℂ) = (‖charFun μ₂ t‖ ^ 2 : ℂ))
    nlinarith [norm_nonneg (charFun μ₁ t), norm_nonneg (charFun μ₂ t)]
  have hcf2_zero : charFun μ₂ 0 ≠ 0 := by
    rw [charFun_zero, show μ₂.real Set.univ = o₂.mass by simp [Measure.real, ← mass_def, μ₂]]
    exact Complex.ofReal_ne_zero.mpr o₂.mass_pos.ne'
  have hq0 : charFun μ₁ 0 / charFun μ₂ 0 = 1 := by
    rw [charFun_zero, charFun_zero,
      show μ₁.real Set.univ = o₁.mass by simp [Measure.real, ← mass_def, μ₁],
      show μ₂.real Set.univ = o₂.mass by simp [Measure.real, ← mass_def, μ₂], hmass,
      div_self (Complex.ofReal_ne_zero.mpr o₂.mass_pos.ne')]
  have hcont_q : ContinuousAt (fun t ↦ charFun μ₁ t / charFun μ₂ t) 0 :=
    (continuous_charFun (μ := μ₁)).continuousAt.div
      (continuous_charFun (μ := μ₂)).continuousAt hcf2_zero
  have hball_ev : ∀ᶠ t in 𝓝 (0 : E), ‖charFun μ₁ t / charFun μ₂ t - 1‖ < 1 := by
    have hmem : Metric.ball (1 : ℂ) 1 ∈ 𝓝 (charFun μ₁ 0 / charFun μ₂ 0) := by
      rw [hq0]; exact Metric.ball_mem_nhds 1 zero_lt_one
    filter_upwards [hcont_q.eventually_mem hmem] with t ht
    simpa [Metric.mem_ball, dist_eq_norm] using ht
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp <|
    ((continuous_charFun (μ := μ₂)).continuousAt.eventually_ne hcf2_zero).and hball_ev
  let q : E → ℂ := fun t ↦ charFun μ₁ t / charFun μ₂ t
  let φ : E → ℝ := fun t ↦ Complex.arg (q t)
  have hq_norm : ∀ t ∈ Metric.ball (0 : E) δ, ‖q t‖ = 1 := fun t ht ↦ by
    rw [norm_div, hnorm_eq t, div_self (norm_ne_zero_iff.mpr (hδ t ht).1)]
  have hq_re_pos : ∀ t ∈ Metric.ball (0 : E) δ, 0 < (q t).re := fun t ht ↦ by
    have hre := (Complex.abs_re_le_norm (q t - 1)).trans_lt (hδ t ht).2
    linarith [(abs_lt.mp (by simpa using hre)).1]
  have hq_exp : ∀ t ∈ Metric.ball (0 : E) δ,
      Complex.exp ((φ t : ℂ) * Complex.I) = q t := fun t ht ↦ by
    simpa [hq_norm t ht] using Complex.norm_mul_exp_arg_mul_I (q t)
  have hφ_lt : ∀ t ∈ Metric.ball (0 : E) δ, |φ t| < Real.pi / 2 :=
    fun t ht ↦ Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hq_re_pos t ht))
  have hφ_add : ∀ u v, ‖u‖ < δ / 2 → ‖v‖ < δ / 2 → φ (u + v) = φ u + φ v := fun u v hu hv ↦ by
    have hu_m : u ∈ Metric.ball (0 : E) δ := by rw [Metric.mem_ball, dist_zero_right]; linarith
    have hv_m : v ∈ Metric.ball (0 : E) δ := by rw [Metric.mem_ball, dist_zero_right]; linarith
    have huv_m : u + v ∈ Metric.ball (0 : E) δ := by
      rw [Metric.mem_ball, dist_zero_right]; exact (norm_add_le u v).trans_lt (by linarith)
    have hneg_m : -(u + v) ∈ Metric.ball (0 : E) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_neg]
      simpa [Metric.mem_ball, dist_zero_right] using huv_m
    have h3 := hΦ 3 (by omega) ![u, v, -(u + v)] (by simp [Fin.sum_univ_three])
    have h2 := hΦ 2 le_rfl ![u + v, -(u + v)] (by simp)
    simp only [charFunProd, Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at h3 h2
    have hq_uv : q (u + v) = q u * q v := by
      have h1 := (hδ u hu_m).1; have h2' := (hδ v hv_m).1
      have h3' := (hδ (-(u + v)) hneg_m).1; have h4 := (hδ (u + v) huv_m).1
      have hprod1 : q u * q v * q (-(u + v)) = 1 := by dsimp only [q]; field_simp; exact h3
      have hinv : q (u + v) * q (-(u + v)) = 1 := by dsimp only [q]; field_simp; exact h2
      have hne : q (-(u + v)) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hinv; exact zero_ne_one hinv
      exact mul_right_cancel₀ hne (by rw [hinv, hprod1])
    have hexp : Complex.exp ((φ (u + v) : ℂ) * Complex.I) =
        Complex.exp (((φ u + φ v : ℝ) : ℂ) * Complex.I) := by
      rw [hq_exp _ huv_m, hq_uv, ← hq_exp _ hu_m, ← hq_exp _ hv_m, ← Complex.exp_add]
      congr 1; push_cast; ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
    have h1 := abs_lt.mp (hφ_lt (u + v) huv_m)
    have h2' := abs_lt.mp (hφ_lt u hu_m); have h3' := abs_lt.mp (hφ_lt v hv_m)
    have habs : |(n : ℝ)| < 1 := by rw [abs_lt]; constructor <;> nlinarith [Real.pi_pos]
    have hint : |n| < 1 := by exact_mod_cast habs
    have hn0 : n = 0 := by rw [abs_lt] at hint; omega
    subst hn0; simpa using him
  have hφ_cont : ContinuousAt φ 0 :=
    (Complex.continuousAt_arg (by change charFun μ₁ 0 / charFun μ₂ 0 ∈ _
                                  rw [hq0]; exact Or.inl zero_lt_one)).comp hcont_q
  obtain ⟨a, ha⟩ := exists_inner_of_local_add (φ := φ) hδ_pos hφ_cont hφ_add
  have hcf_small : ∀ t : E, ‖t‖ < δ / 4 →
      charFun μ₁ t = charFun μ₂ t * Complex.exp ((⟪a, t⟫ : ℂ) * Complex.I) := fun t ht ↦ by
    have ht_ball : t ∈ Metric.ball (0 : E) δ := by rw [Metric.mem_ball, dist_zero_right]; linarith
    have hq := hq_exp t ht_ball; rw [ha t ht] at hq
    exact ((div_eq_iff (hδ t ht_ball).1).mp hq.symm).trans (mul_comm _ _)
  have hcf_all : ∀ t : E, charFun μ₁ t = charFun (translate a μ₂) t := fun t ↦ by
    rw [translate_def, charFun_map_const_add]
    obtain ⟨n, hn⟩ := exists_nat_gt (‖t‖ / (δ / 4))
    let N : ℕ := n + 1; let u : E := (-(1 / (N : ℝ))) • t
    have hu_small : ‖u‖ < δ / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), one_div_mul_eq_div,
        div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ))]
      have h1 := (div_lt_iff₀ (by positivity : 0 < δ / 4)).mp hn
      dsimp only [N]; push_cast; nlinarith
    let w : Fin (N + 1) → E := fun i ↦ if i.1 < N then u else t
    have hlast : w (Fin.last N) = t := by simp [w]
    have hinit : ∀ i : Fin N, w i.castSucc = u := fun i ↦ by simp [w, i.2]
    have hw_sum : ∑ i : Fin (N + 1), w i = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [hinit, hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ N u]
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      dsimp only [u]; rw [smul_smul, show (N : ℝ) * -(1 / (N : ℝ)) = -1 by field_simp,
        neg_one_smul, neg_add_cancel]
    have hprod := hΦ (N + 1) (by omega) w hw_sum
    simp only [charFunProd, Fin.prod_univ_castSucc, hinit, hlast, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at hprod
    rw [hcf_small u hu_small, mul_pow, ← Complex.exp_nat_mul] at hprod
    have hpow_eq : (N : ℂ) * ((⟪a, u⟫ : ℂ) * Complex.I) = -(⟪a, t⟫ : ℂ) * Complex.I := by
      rw [show ⟪a, u⟫ = -(1 / (N : ℝ)) * ⟪a, t⟫ by dsimp only [u]; rw [real_inner_smul_right]]
      push_cast; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
    rw [hpow_eq] at hprod
    have hu_ball : u ∈ Metric.ball (0 : E) δ := by rw [Metric.mem_ball, dist_zero_right]; linarith
    have hcancel : Complex.exp (-(⟪a, t⟫ : ℂ) * Complex.I) * charFun μ₁ t = charFun μ₂ t :=
      mul_left_cancel₀ (pow_ne_zero N (hδ u hu_ball).1) (by linear_combination hprod)
    calc charFun μ₁ t = Complex.exp ((⟪a, t⟫ : ℂ) * Complex.I) *
            (Complex.exp (-(⟪a, t⟫ : ℂ) * Complex.I) * charFun μ₁ t) := by
          rw [← mul_assoc, ← Complex.exp_add,
            show (⟪a, t⟫ : ℂ) * Complex.I + -(⟪a, t⟫ : ℂ) * Complex.I = 0 by ring,
            Complex.exp_zero, one_mul]
      _ = charFun μ₂ t * Complex.exp ((⟪a, t⟫ : ℂ) * Complex.I) := by rw [hcancel, mul_comm]
  have hmeas_eq : μ₁ = translate a μ₂ := Measure.ext_of_charFun (funext hcf_all)
  apply Subtype.ext; rw [← o₁.1.toSubProbOrbit_rep, ← o₂.1.toSubProbOrbit_rep]
  exact toSubProbOrbit_eq_iff.mpr ⟨-a, Subtype.ext <| by
    change translate (-a) μ₁ = μ₂; rw [hmeas_eq, translate_add, neg_add_cancel, translate_zero]⟩

private lemma sum_filter_eq_zero_of_sum_mul_pow_eq_zero {α : Type*}
    (S : Finset α) (w z : α → ℂ) (h : ∀ r : ℕ, ∑ a ∈ S, w a * (z a) ^ r = 0) (z₀ : ℂ) :
    ∑ a ∈ S.filter (fun a ↦ z a = z₀), w a = 0 := by
  classical
  have hpoly : ∀ P : Polynomial ℂ, ∑ a ∈ S, w a * P.eval (z a) = 0 := fun P ↦ by
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    calc ∑ a ∈ S, w a * (P.coeff r * z a ^ r) = P.coeff r * ∑ a ∈ S, w a * z a ^ r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [h r, mul_zero]
  let Z : Finset ℂ := (S.image z).erase z₀
  let P : Polynomial ℂ := ∏ ζ ∈ Z, (Polynomial.X - Polynomial.C ζ)
  have hP_z0 : P.eval z₀ ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun η hη ↦ sub_ne_zero.mpr (Finset.ne_of_mem_erase hη).symm
  have hzero := hpoly P
  rw [← Finset.sum_filter_add_sum_filter_not S (fun a ↦ z a = z₀)] at hzero
  have hrest : ∑ a ∈ S.filter (fun a ↦ ¬ z a = z₀), w a * P.eval (z a) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      rw [Finset.mem_filter] at ha
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ha.2, Finset.mem_image_of_mem z ha.1⟩)
        (sub_self _), mul_zero]
  rw [hrest, add_zero] at hzero
  have hmain : ∑ a ∈ S.filter (fun a ↦ z a = z₀), w a * P.eval (z a) =
      (∑ a ∈ S.filter (fun a ↦ z a = z₀), w a) * P.eval z₀ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
  rw [hmain] at hzero; exact (mul_eq_zero.mp hzero).resolve_right hP_z0

private lemma coeff_eq_zero_of_finset_sum_charFunProd_eq_zero (c : NonzeroSubProbOrbit d → ℂ) :
    ∀ (n : ℕ) (S : Finset (NonzeroSubProbOrbit d)), S.card = n →
      (∀ (k : ℕ), 2 ≤ k → ∀ (t : Fin k → E), ∑ i, t i = 0 →
        ∑ o ∈ S, c o * charFunProd o t = 0) → ∀ o ∈ S, c o = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    intro S hcard hsum o ho
    by_cases h1 : S.card ≤ 1
    · have hS : S = {o} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨ho, fun o' ho' ↦ Finset.card_le_one.mp h1 o' ho' o ho⟩
      have h2 := hsum 2 le_rfl (fun _ ↦ 0) (by simp)
      rw [hS, Finset.sum_singleton, show charFunProd o (fun _ : Fin 2 ↦ (0 : E)) =
        ((o.mass ^ 2 : ℝ) : ℂ) by
        simp [charFunProd, charFun_zero, Measure.real, ← mass_def, sq]] at h2
      exact (mul_eq_zero.mp h2).resolve_right
        (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 o.mass_pos.ne'))
    · obtain ⟨o₁, ho₁, o₂, ho₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hsep : ∃ (k₁ : ℕ) (_ : 2 ≤ k₁) (t₁ : Fin k₁ → E),
          ∑ i, t₁ i = 0 ∧ charFunProd o₁ t₁ ≠ charFunProd o₂ t₁ := by
        by_contra hno; push Not at hno
        exact hne12 (eq_of_charFunProd_eq fun k hk t ht ↦ hno k hk t ht)
      obtain ⟨k₁, hk₁, t₁, ht₁, hdiff⟩ := hsep
      let S₀ := S.filter (fun o' ↦ charFunProd o' t₁ = charFunProd o t₁)
      have hS₀_lt : S₀.card < n := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
        intro heq
        exact hdiff ((Finset.mem_filter.mp (heq ▸ ho₁)).2.trans
          (Finset.mem_filter.mp (heq ▸ ho₂)).2.symm)
      refine ih S₀.card hS₀_lt S₀ rfl (fun k₂ hk₂ t₂ ht₂ ↦ ?_) o
        (Finset.mem_filter.mpr ⟨ho, rfl⟩)
      refine sum_filter_eq_zero_of_sum_mul_pow_eq_zero S
        (fun o' ↦ c o' * charFunProd o' t₂) (fun o' ↦ charFunProd o' t₁) (fun r ↦ ?_) _
      let u : Fin (k₂ + r * k₁) → E := fun i ↦
        if h : i.1 < k₂ then t₂ ⟨i.1, h⟩ else t₁ ⟨(i.1 - k₂) % k₁, Nat.mod_lt _ (by omega)⟩
      let e : Fin k₂ ⊕ (Fin r × Fin k₁) ≃ Fin (k₂ + r * k₁) :=
        (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
      have hleft : ∀ i : Fin k₂, u (e (Sum.inl i)) = t₂ i := fun i ↦ by simp [u, e, i.2]
      have hright : ∀ (a : Fin r) (b : Fin k₁), u (e (Sum.inr (a, b))) = t₁ b := fun a b ↦ by
        have hval : (e (Sum.inr (a, b))).1 = k₂ + (k₁ * a.1 + b.1) := by
          simp [e, finProdFinEquiv, finSumFinEquiv]; ring
        have hnot : ¬ (e (Sum.inr (a, b))).1 < k₂ := by omega
        simp only [u, hnot, ↓reduceDIte]; congr 1; apply Fin.ext
        simp only [hval, Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      have hu_sum : ∑ i : Fin (k₂ + r * k₁), u i = 0 := by
        rw [← Equiv.sum_comp e]; simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp_rw [hleft, hright, ht₂, ht₁, Finset.sum_const_zero, add_zero]
      have hu_prod : ∀ o', charFunProd o' u = charFunProd o' t₂ * (charFunProd o' t₁) ^ r := by
        intro o'; rw [charFunProd, ← Equiv.prod_comp e]
        simp only [Fintype.prod_sum_type, Fintype.prod_prod_type]
        simp_rw [hleft, hright, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
      simpa [hu_prod, mul_assoc] using hsum (k₂ + r * k₁) (by omega) u hu_sum

/-- **Definiteness of the Mukherjee–Varadhan metric**: if `euclidMVDist T ξ ξ' = 0` for a dense
test sequence `T`, then `ξ = ξ'`. -/
theorem eq_of_euclidMVDist_eq_zero (T : EuclidDenseTestSeq d) {ξ ξ' : EuclideanOrbitComp d}
    (hdist : euclidMVDist T ξ ξ' = 0) : ξ = ξ' := by
  classical
  by_contra hne
  obtain ⟨o₀, ho₀⟩ : ∃ o : NonzeroSubProbOrbit d, ξ.mult o ≠ ξ'.mult o := by
    by_contra hall; push Not at hall; exact hne (EuclideanOrbitComp.ext (funext hall))
  let c : NonzeroSubProbOrbit d → ℤ := fun o ↦ (ξ.mult o : ℤ) - (ξ'.mult o : ℤ)
  have hc₀ : c o₀ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ho₀)
  have hA_fin : { o : NonzeroSubProbOrbit d | c o ≠ 0 ∧ o₀.mass ≤ o.mass }.Finite :=
    ((finite_support_ge_mass ξ o₀.mass_pos).union (finite_support_ge_mass ξ' o₀.mass_pos)).subset
      fun o ⟨hco, hmo⟩ ↦ by
        by_cases h1 : ξ.mult o = 0
        · exact Or.inr ⟨fun h2 ↦ hco (by simp [c, h1, h2]), hmo⟩
        · exact Or.inl ⟨h1, hmo⟩
  let A := hA_fin.toFinset
  obtain ⟨o_max, ho_max_mem, ho_max_ge⟩ :=
    A.exists_max_image NonzeroSubProbOrbit.mass ⟨o₀, hA_fin.mem_toFinset.mpr ⟨hc₀, le_rfl⟩⟩
  let m_star := o_max.mass; have hm_pos : 0 < m_star := o_max.mass_pos
  have hc_le : ∀ o, c o ≠ 0 → o.mass ≤ m_star := fun o hco ↦ by
    by_cases hmo : o₀.mass ≤ o.mass
    · exact ho_max_ge o (hA_fin.mem_toFinset.mpr ⟨hco, hmo⟩)
    · exact (le_of_not_ge hmo).trans (ho_max_ge o₀ (hA_fin.mem_toFinset.mpr ⟨hc₀, le_rfl⟩))
  let S_star := A.filter (fun o ↦ o.mass = m_star)
  have hS_iff : ∀ o, o ∈ S_star ↔ c o ≠ 0 ∧ o.mass = m_star := fun o ↦ by
    simp only [S_star, A, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hco, _⟩, hm⟩ ↦ ⟨hco, hm⟩,
      fun ⟨hco, hm⟩ ↦ ⟨⟨hco, hm.symm ▸ ho_max_ge o₀ (hA_fin.mem_toFinset.mpr ⟨hc₀, le_rfl⟩)⟩, hm⟩⟩
  have hS_sum : ∀ (k : ℕ), 2 ≤ k → ∀ (t : Fin k → E), ∑ i, t i = 0 →
      ∑ o ∈ S_star, (c o : ℂ) * charFunProd o t = 0 := fun k hk t ht ↦ by
    have hzero_r : ∀ r : ℕ, ∑' o : NonzeroSubProbOrbit d,
        (c o : ℂ) * charFunProd o t * ((o.mass / m_star : ℝ) : ℂ) ^ r = 0 := fun r ↦ by
      let tr : Fin (k + r) → E := fun i ↦ if h : i.1 < k then t ⟨i.1, h⟩ else 0
      have hl : ∀ i : Fin k, tr (finSumFinEquiv (Sum.inl i)) = t i := fun i ↦ by simp [tr, i.2]
      have hr : ∀ i : Fin r, tr (finSumFinEquiv (Sum.inr i)) = 0 := fun _ ↦ by simp [tr]
      have htr_sum : ∑ i : Fin (k + r), tr i = 0 := by
        rw [← Equiv.sum_comp finSumFinEquiv]; simp only [Fintype.sum_sum_type]
        simp_rw [hl, hr, ht, Finset.sum_const_zero, add_zero]
      have htr_prod : ∀ o, charFunProd o tr = charFunProd o t * (o.mass : ℂ) ^ r := fun o ↦ by
        rw [charFunProd, ← Equiv.prod_comp finSumFinEquiv]; simp only [Fintype.prod_sum_type]
        simp_rw [hl, hr, charFun_zero, Measure.real, ← mass_def, NonzeroSubProbOrbit.mass_rep,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
      have hsum_of : ∀ (η : EuclideanOrbitComp d),
          Summable fun o : NonzeroSubProbOrbit d ↦ (η.mult o : ℂ) * charFunProd o tr := fun η ↦
        Summable.of_norm_bounded η.summable_mass fun o ↦ by
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left
            ((norm_charFunProd_le o tr).trans (pow_mass_le_mass (by omega) o)) (Nat.cast_nonneg _)
      have hsub0 : ∑' o : NonzeroSubProbOrbit d, (c o : ℂ) * charFunProd o tr = 0 := by
        rw [show (fun o ↦ (c o : ℂ) * charFunProd o tr) =
            fun o ↦ (ξ.mult o : ℂ) * charFunProd o tr - (ξ'.mult o : ℂ) * charFunProd o tr by
          ext o; simp only [c, Int.cast_sub, Int.cast_natCast, sub_mul],
          Summable.tsum_sub (hsum_of ξ) (hsum_of ξ'),
          tsum_charFunProd_eq_of_euclidMVDist_eq_zero hdist (by omega) tr htr_sum, sub_self]
      rw [show (∑' o : NonzeroSubProbOrbit d,
          (c o : ℂ) * charFunProd o t * ((o.mass / m_star : ℝ) : ℂ) ^ r) =
          ((m_star : ℂ) ^ r)⁻¹ * ∑' o, (c o : ℂ) * charFunProd o tr by
        rw [← tsum_mul_left]; congr 1; ext o; rw [htr_prod o, Complex.ofReal_div, div_pow]; ring,
        hsub0, mul_zero]
    have hlim : Tendsto (fun r : ℕ ↦ ∑' o : NonzeroSubProbOrbit d,
        (c o : ℂ) * charFunProd o t * ((o.mass / m_star : ℝ) : ℂ) ^ r) atTop
        (𝓝 (∑' o : NonzeroSubProbOrbit d,
          if o ∈ S_star then (c o : ℂ) * charFunProd o t else 0)) := by
      refine tendsto_tsum_of_dominated_convergence (ξ.summable_mass.add ξ'.summable_mass)
        (fun o ↦ ?_) (Eventually.of_forall fun r o ↦ ?_)
      · by_cases ho : o ∈ S_star
        · simp only [ho, ↓reduceIte, ((hS_iff o).mp ho).2, div_self hm_pos.ne',
            Complex.ofReal_one, one_pow, mul_one]; exact tendsto_const_nhds
        · simp only [ho, ↓reduceIte]; by_cases hco : c o = 0
          · simp [hco]
          · have hlt : o.mass / m_star < 1 := (div_lt_one hm_pos).mpr
              (lt_of_le_of_ne (hc_le o hco) fun h ↦ ho ((hS_iff o).mpr ⟨hco, h⟩))
            have hpow : Tendsto (fun r : ℕ ↦ ((o.mass / m_star : ℝ) : ℂ) ^ r) atTop (𝓝 0) := by
              rw [show (fun r : ℕ ↦ ((o.mass / m_star : ℝ) : ℂ) ^ r) =
                Complex.ofReal ∘ fun r : ℕ ↦ (o.mass / m_star) ^ r by ext r; simp]
              exact (Complex.continuous_ofReal.tendsto 0).comp
                (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg o.mass_pos.le hm_pos.le) hlt)
            simpa using tendsto_const_nhds.mul hpow
      · by_cases hco : c o = 0
        · simp only [hco, Int.cast_zero, zero_mul, norm_zero]
          exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) o.mass_pos.le)
            (mul_nonneg (Nat.cast_nonneg _) o.mass_pos.le)
        · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (div_pos o.mass_pos hm_pos)]
          have hpow_r : (o.mass / m_star) ^ r ≤ 1 :=
            pow_le_one₀ (div_nonneg o.mass_pos.le hm_pos.le) ((div_le_one hm_pos).mpr (hc_le o hco))
          have hc_le_sum : ‖(c o : ℂ)‖ ≤ (ξ.mult o : ℝ) + (ξ'.mult o : ℝ) := by
            rw [Complex.norm_intCast,
              show |(c o : ℝ)| = |(ξ.mult o : ℝ) - (ξ'.mult o : ℝ)| by simp [c]]
            calc |(ξ.mult o : ℝ) - (ξ'.mult o : ℝ)|
                ≤ |(ξ.mult o : ℝ)| + |(ξ'.mult o : ℝ)| := abs_sub _ _
              _ = (ξ.mult o : ℝ) + (ξ'.mult o : ℝ) := by
                  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
          have h1 : ‖(c o : ℂ)‖ * ‖charFunProd o t‖ ≤
              ((ξ.mult o : ℝ) + (ξ'.mult o : ℝ)) * o.mass :=
            mul_le_mul hc_le_sum ((norm_charFunProd_le o t).trans (pow_mass_le_mass (by omega) o))
              (norm_nonneg _) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          have h2 : 0 ≤ ((ξ.mult o : ℝ) + (ξ'.mult o : ℝ)) * o.mass :=
            mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) o.mass_pos.le
          have h3 : 0 ≤ (o.mass / m_star) ^ r := pow_nonneg (div_nonneg o.mass_pos.le hm_pos.le) r
          nlinarith
    simp_rw [hzero_r] at hlim
    have heq0 := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [tsum_eq_sum (s := S_star) (fun o ho ↦ by simp [ho])] at heq0
    simpa using (Finset.sum_congr rfl fun o ho ↦ by simp [ho]).symm.trans heq0
  have hall := coeff_eq_zero_of_finset_sum_charFunProd_eq_zero (fun o ↦ (c o : ℂ))
    S_star.card S_star rfl hS_sum
  have hc_zero : c o_max = 0 := by
    exact_mod_cast hall o_max (Finset.mem_filter.mpr ⟨ho_max_mem, rfl⟩)
  exact ((hS_iff o_max).mp (Finset.mem_filter.mpr ⟨ho_max_mem, rfl⟩)).1 hc_zero

/-- Genuine metric space structure on `EuclideanOrbitComp d` induced by a dense test
sequence `T`. -/
@[instance_reducible]
def metricSpace (T : EuclidDenseTestSeq d) : MetricSpace (EuclideanOrbitComp d) where
  dist := euclidMVDist T
  dist_self := euclidMVDist_self T
  dist_comm := euclidMVDist_comm T
  dist_triangle := euclidMVDist_triangle T
  eq_of_dist_eq_zero := eq_of_euclidMVDist_eq_zero T

/-- Subspace metric space structure on `ProbOrbit d` induced by `embedProbOrbit` and `T`. -/
@[instance_reducible]
def probOrbitMetricSpace (T : EuclidDenseTestSeq d) : MetricSpace (ProbOrbit d) :=
  MetricSpace.induced (embedProbOrbit (d := d)) embedProbOrbit_injective (metricSpace T)

@[simp] lemma dist_metricSpace (T : EuclidDenseTestSeq d) (ξ ξ' : EuclideanOrbitComp d) :
    @dist (EuclideanOrbitComp d) (metricSpace T).toDist ξ ξ' = euclidMVDist T ξ ξ' := rfl

/-- `embedProbOrbit` is an isometry from `(ProbOrbit d, probOrbitMetricSpace T)` into
`(EuclideanOrbitComp d, metricSpace T)`. -/
lemma isometry_embedProbOrbit (T : EuclidDenseTestSeq d) :
    let _ : MetricSpace (EuclideanOrbitComp d) := metricSpace T
    let _ : MetricSpace (ProbOrbit d) := probOrbitMetricSpace T
    Isometry (embedProbOrbit (d := d)) :=
  let _ : MetricSpace (EuclideanOrbitComp d) := metricSpace T
  let _ : MetricSpace (ProbOrbit d) := probOrbitMetricSpace T
  Isometry.of_dist_eq fun _ _ ↦ rfl

end Definiteness

end EuclideanOrbitComp

end MeasureTheory


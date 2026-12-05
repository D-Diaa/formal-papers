module

public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Tropical Projective Torus, Generalized Hilbert Metric, and Nearest-Point Projection

This module develops the metric, topological, measurable, and convex-geometric theory of the
max-tropical projective torus `TropicalProjectiveTorus ι := (ι → ℝ) ⧸ ℝ · 1`:

1. **Max-Tropical Vector Operations**: `MaxTropical.vecSmul`, `MaxTropical.vecAdd`, and bridges
   to `MaxTropical ℝ` and `MaxTropical (WithBot ℝ)`.
2. **Projective Torus and Affine Charts**: `TropicalProjectiveTorus ι` carries `AddCommGroup` and
   `Module ℝ` via `Submodule.Quotient`, with quotient map `mk`, normalized representative
   `repAt i₀`, and affine chart `equivCoordDiff i₀`.
3. **Generalized Hilbert Metric and Topology**: On `[Fintype ι] [Nonempty ι]`, `tropDist` gives
   `MetricSpace`, `MeasurableSpace`, `BorelSpace`, `CompleteSpace`, permutation isometries
   `permuteEquiv`, bi-Lipschitz `coordDiffHomeomorph`, and scaling `toQuotientIsometryEquiv`.
4. **Tropical Convexity and Projection**: `tropLinearCombo`, `IsTropConvex`, `tropConvHull`,
   `tropFinConvHull`, `tropSegment`, and the Maclagan–Sturmfels projection `tropProj` (optimality,
   fixed-point characterization, idempotence, and `1`-Lipschitz non-expansiveness).
5. **Line Segments and `Fin 3` Witnesses**: Isometric geodesic parameterization
   `tropSegmentRepParam` (`tropSegmentParam`) onto `tropSegment`, plus `Fin 3` witnesses.

## Main declarations

* `MaxTropical.vecSmul`, `MaxTropical.vecAdd`, `MaxTropical.trop_coe_vecSmul`,
  `MaxTropical.trop_coe_vecAdd`, `MaxTropical.trop_coe_sup'_add`
* `TropicalProjectiveTorus`, `TropicalProjectiveTorus.mk`, `TropicalProjectiveTorus.mk_eq_mk_iff`,
  `TropicalProjectiveTorus.repAt`, `TropicalProjectiveTorus.equivCoordDiff`
* `TropicalProjectiveTorus.tropDist`, `TropicalProjectiveTorus.instMetricSpace`,
  `TropicalProjectiveTorus.instBorelSpace`, `TropicalProjectiveTorus.permuteEquiv`,
  `TropicalProjectiveTorus.coordDiffHomeomorph`, `TropicalProjectiveTorus.toQuotientIsometryEquiv`,
  `TropicalProjectiveTorus.quotientHomeomorph`, `TropicalProjectiveTorus.instCompleteSpace`
* `TropicalProjectiveTorus.tropLinearCombo`, `TropicalProjectiveTorus.IsTropConvex`,
  `TropicalProjectiveTorus.tropConvHull`, `TropicalProjectiveTorus.tropFinConvHull`,
  `TropicalProjectiveTorus.tropSegment`, `TropicalProjectiveTorus.tropProj`,
  `TropicalProjectiveTorus.tropDist_tropProj_le`, `TropicalProjectiveTorus.tropProj_eq_self_iff`,
  `TropicalProjectiveTorus.tropProj_idempotent`, `TropicalProjectiveTorus.lipschitzWith_tropProj`
* `TropicalProjectiveTorus.tropSegmentRepParam`, `TropicalProjectiveTorus.tropSegmentParam`,
  `TropicalProjectiveTorus.tropDist_tropSegmentRepParam_eq`,
  `TropicalProjectiveTorus.bijOn_tropSegmentRepParam`,
  `TropicalProjectiveTorus.fin3_tropDist_witness`
-/

public section

namespace MaxTropical

section VectorOps

variable {ι : Type*}

/-- Tropical scalar multiplication on `ι → ℝ` in the max-plus convention: `a + v i`. -/
def vecSmul (a : ℝ) (v : ι → ℝ) : ι → ℝ := fun i ↦ a + v i

theorem vecSmul_def (a : ℝ) (v : ι → ℝ) : vecSmul a v = fun i ↦ a + v i := by rfl

@[simp, grind =]
theorem vecSmul_apply (a : ℝ) (v : ι → ℝ) (i : ι) : vecSmul a v i = a + v i := by rfl

/-- Tropical vector addition on `ι → ℝ` in the max-plus convention: `max (v i) (w i)`. -/
def vecAdd (v w : ι → ℝ) : ι → ℝ := fun i ↦ max (v i) (w i)

theorem vecAdd_def (v w : ι → ℝ) : vecAdd v w = fun i ↦ max (v i) (w i) := by rfl

@[simp, grind =]
theorem vecAdd_apply (v w : ι → ℝ) (i : ι) : vecAdd v w i = max (v i) (w i) := by rfl

theorem vecAdd_comm (v w : ι → ℝ) : vecAdd v w = vecAdd w v := funext fun _ ↦ max_comm _ _

theorem vecAdd_assoc (u v w : ι → ℝ) : vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) :=
  funext fun _ ↦ max_assoc _ _ _

@[simp] theorem vecAdd_self (v : ι → ℝ) : vecAdd v v = v := funext fun i ↦ max_self (v i)

@[simp] theorem zero_vecSmul (v : ι → ℝ) : vecSmul 0 v = v := funext fun i ↦ zero_add (v i)

theorem add_vecSmul (a b : ℝ) (v : ι → ℝ) : vecSmul (a + b) v = vecSmul a (vecSmul b v) :=
  funext fun i ↦ add_assoc a b (v i)

theorem vecSmul_vecAdd (a : ℝ) (v w : ι → ℝ) :
    vecSmul a (vecAdd v w) = vecAdd (vecSmul a v) (vecSmul a w) :=
  funext fun i ↦ add_max a (v i) (w i)

/-- Bridge from `MaxTropical.vecSmul` to tropical multiplication in `MaxTropical ℝ`. -/
theorem trop_vecSmul (a : ℝ) (v : ι → ℝ) (i : ι) :
    trop (vecSmul a v i) = trop a * trop (v i) := by rfl

/-- Bridge from `MaxTropical.vecAdd` to tropical addition in `MaxTropical ℝ`. -/
theorem trop_vecAdd (v w : ι → ℝ) (i : ι) :
    trop (vecAdd v w i) = trop (v i) + trop (w i) := by rfl

/-- Bridge from `MaxTropical.vecSmul` to multiplication in `MaxTropical (WithBot ℝ)`. -/
theorem trop_coe_vecSmul (a : ℝ) (v : ι → ℝ) (i : ι) :
    trop ((vecSmul a v i : ℝ) : WithBot ℝ) = trop (a : WithBot ℝ) * trop (v i : WithBot ℝ) :=
  untrop_injective (WithBot.coe_add a (v i)).symm

/-- Bridge from `MaxTropical.vecAdd` to addition in `MaxTropical (WithBot ℝ)`. -/
theorem trop_coe_vecAdd (v w : ι → ℝ) (i : ι) :
    trop ((vecAdd v w i : ℝ) : WithBot ℝ) = trop (v i : WithBot ℝ) + trop (w i : WithBot ℝ) :=
  untrop_injective (WithBot.coe_max (v i) (w i)).symm

/-- Bridge from a finite max-tropical combination to a sum in `MaxTropical (WithBot ℝ)`. -/
theorem trop_coe_sup'_add {κ : Type*} (s : Finset κ) (hs : s.Nonempty) (a : κ → ℝ)
    (v : κ → ι → ℝ) (i : ι) :
    trop ((s.sup' hs (fun l ↦ a l + v l i) : ℝ) : WithBot ℝ) =
      ∑ l ∈ s, trop (a l : WithBot ℝ) * trop (v l i : WithBot ℝ) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k => simp [← WithBot.coe_add, ← trop_add]
  | cons k t hkt ht ih =>
    rw [Finset.sup'_cons ht, Finset.sum_cons, WithBot.coe_max, trop_max, ← ih,
      WithBot.coe_add, trop_add]

end VectorOps

end MaxTropical

/-- The max-tropical projective torus `ℝ^ι / ℝ · 1`, realized as the quotient of `ι → ℝ` by the
diagonal subspace spanned by `(1 : ι → ℝ)`. -/
structure TropicalProjectiveTorus (ι : Type*) : Type _ where
  /-- Construct a projective point from a class in `(ι → ℝ) ⧸ span ℝ {(1 : ι → ℝ)}`. -/
  ofQuot ::
  /-- Underlying class in `(ι → ℝ) ⧸ span ℝ {(1 : ι → ℝ)}`. -/
  toQuotient : (ι → ℝ) ⧸ Submodule.span ℝ {(1 : ι → ℝ)}

namespace TropicalProjectiveTorus

section QuotientModule

variable {ι : Type*}

private lemma mem_diagSpan_iff {x : ι → ℝ} :
    x ∈ Submodule.span ℝ {(1 : ι → ℝ)} ↔ ∃ c : ℝ, ∀ i : ι, x i = c := by
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun i ↦ by simpa [smul_eq_mul] using (congrFun hc i).symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, funext fun i ↦ by simp [smul_eq_mul, hc i]⟩⟩

instance instAddCommGroup : AddCommGroup (TropicalProjectiveTorus ι) where
  zero := ⟨0⟩
  add x y := ⟨x.toQuotient + y.toQuotient⟩
  neg x := ⟨-x.toQuotient⟩
  sub x y := ⟨x.toQuotient - y.toQuotient⟩
  nsmul n x := ⟨n • x.toQuotient⟩
  zsmul z x := ⟨z • x.toQuotient⟩
  add_assoc a b c := by cases a; cases b; cases c; exact congrArg ofQuot (add_assoc _ _ _)
  zero_add a := by cases a; exact congrArg ofQuot (zero_add _)
  add_zero a := by cases a; exact congrArg ofQuot (add_zero _)
  nsmul_zero a := by cases a; exact congrArg ofQuot (zero_nsmul _)
  nsmul_succ n a := by cases a; exact congrArg ofQuot (succ_nsmul _ _)
  neg_add_cancel a := by cases a; exact congrArg ofQuot (neg_add_cancel _)
  zsmul_zero' a := by cases a; exact congrArg ofQuot (zero_zsmul _)
  zsmul_succ' n a := by cases a; exact congrArg ofQuot (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := by cases a; exact congrArg ofQuot (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg a b := by cases a; cases b; exact congrArg ofQuot (sub_eq_add_neg _ _)
  add_comm a b := by cases a; cases b; exact congrArg ofQuot (add_comm _ _)

instance instModuleReal : Module ℝ (TropicalProjectiveTorus ι) where
  smul c x := ⟨c • x.toQuotient⟩
  one_smul a := by cases a; exact congrArg ofQuot (one_smul ℝ _)
  mul_smul c d a := by cases a; exact congrArg ofQuot (mul_smul c d _)
  smul_zero c := congrArg ofQuot (smul_zero c)
  smul_add c a b := by cases a; cases b; exact congrArg ofQuot (smul_add c _ _)
  add_smul c d a := by cases a; exact congrArg ofQuot (add_smul c d _)
  zero_smul a := by cases a; exact congrArg ofQuot (zero_smul ℝ _)

instance instInhabited : Inhabited (TropicalProjectiveTorus ι) := ⟨0⟩

/-- Canonical `ℝ`-linear identification of `TropicalProjectiveTorus ι` with
`(ι → ℝ) ⧸ Submodule.span ℝ {(1 : ι → ℝ)}`. -/
def toQuotientEquiv :
    TropicalProjectiveTorus ι ≃ₗ[ℝ]
      ((ι → ℝ) ⧸ Submodule.span ℝ {(1 : ι → ℝ)}) where
  toFun := toQuotient; invFun := ofQuot
  left_inv a := by cases a; rfl
  right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem toQuotientEquiv_apply (x : TropicalProjectiveTorus ι) :
    toQuotientEquiv x = x.toQuotient := by rfl

@[simp, grind =] theorem toQuotientEquiv_symm_apply
    (q : (ι → ℝ) ⧸ Submodule.span ℝ {(1 : ι → ℝ)}) :
    toQuotientEquiv.symm q = ofQuot q := by rfl

/-- Canonical `ℝ`-linear quotient projection from `ι → ℝ` onto `TropicalProjectiveTorus ι`. -/
def mk : (ι → ℝ) →ₗ[ℝ] TropicalProjectiveTorus ι :=
  toQuotientEquiv.symm.toLinearMap.comp (Submodule.span ℝ {(1 : ι → ℝ)}).mkQ

theorem toQuotient_mk (x : ι → ℝ) :
    (mk x).toQuotient = (Submodule.span ℝ {(1 : ι → ℝ)}).mkQ x := by rfl

/-- Surjectivity of `TropicalProjectiveTorus.mk`. -/
theorem mk_surjective : Function.Surjective (mk (ι := ι)) :=
  toQuotientEquiv.symm.surjective.comp (Submodule.mkQ_surjective _)

theorem exists_mk (v : TropicalProjectiveTorus ι) : ∃ x : ι → ℝ, mk x = v := mk_surjective v

@[elab_as_elim]
theorem induction_on {C : TropicalProjectiveTorus ι → Prop}
    (v : TropicalProjectiveTorus ι) (h : ∀ x : ι → ℝ, C (mk x)) : C v := by
  obtain ⟨x, rfl⟩ := exists_mk v; exact h x

/-- Two vectors in `ι → ℝ` represent the same point iff they differ by a constant shift. -/
theorem mk_eq_mk_iff {x y : ι → ℝ} : mk x = mk y ↔ ∃ c : ℝ, ∀ i : ι, x i = y i + c := by
  rw [← toQuotientEquiv.injective.eq_iff]
  change Submodule.Quotient.mk x = Submodule.Quotient.mk y ↔ _
  rw [Submodule.Quotient.eq, mem_diagSpan_iff]
  exact exists_congr fun c ↦ forall_congr' fun i ↦ by
    simp only [Pi.sub_apply, sub_eq_iff_eq_add', add_comm]

theorem mk_eq_mk_iff_sub {x y : ι → ℝ} : mk x = mk y ↔ ∃ c : ℝ, ∀ i : ι, x i - y i = c := by
  simp only [mk_eq_mk_iff, sub_eq_iff_eq_add', add_comm]

@[simp] theorem mk_const (c : ℝ) : mk (Function.const ι c) = 0 := by
  rw [← map_zero (mk (ι := ι)), mk_eq_mk_iff]; exact ⟨c, fun _ ↦ by simp⟩

@[simp] theorem mk_add_const (x : ι → ℝ) (c : ℝ) : mk (fun i ↦ x i + c) = mk x :=
  mk_eq_mk_iff.mpr ⟨c, fun _ ↦ rfl⟩

@[simp] theorem mk_const_add (c : ℝ) (x : ι → ℝ) : mk (fun i ↦ c + x i) = mk x :=
  mk_eq_mk_iff.mpr ⟨c, fun i ↦ add_comm c (x i)⟩

@[simp] theorem mk_vecSmul (a : ℝ) (v : ι → ℝ) : mk (MaxTropical.vecSmul a v) = mk v :=
  mk_const_add a v

/-! ### Canonical Normalized Representatives and Affine Coordinate Charts -/

private def repAtAux (i₀ : ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v i := v i - v i₀
  map_add' _ _ := funext fun _ ↦ by simp; ring
  map_smul' _ _ := funext fun _ ↦ by simp; ring

private lemma diagSpan_le_ker_repAtAux (i₀ : ι) :
    Submodule.span ℝ {(1 : ι → ℝ)} ≤ LinearMap.ker (repAtAux i₀) := by
  intro x hx; rw [LinearMap.mem_ker]
  obtain ⟨c, hc⟩ := mem_diagSpan_iff.mp hx; funext i; simp [repAtAux, hc i, hc i₀]

/-- Canonical representative of `x : TropicalProjectiveTorus ι` normalized to vanish at `i₀`. -/
def repAt (i₀ : ι) : TropicalProjectiveTorus ι →ₗ[ℝ] (ι → ℝ) :=
  ((Submodule.span ℝ {(1 : ι → ℝ)}).liftQ (repAtAux i₀)
    (diagSpan_le_ker_repAtAux i₀)).comp toQuotientEquiv.toLinearMap

theorem repAt_def (i₀ : ι) (x : ι → ℝ) : repAt i₀ (mk x) = fun i ↦ x i - x i₀ := by rfl

@[simp, grind =] theorem repAt_apply_mk (i₀ : ι) (x : ι → ℝ) (i : ι) :
    repAt i₀ (mk x) i = x i - x i₀ := by rfl

@[simp] theorem repAt_apply_self (i₀ : ι) (x : TropicalProjectiveTorus ι) :
    repAt i₀ x i₀ = 0 := by obtain ⟨v, rfl⟩ := exists_mk x; simp

@[simp] theorem mk_repAt (i₀ : ι) (x : TropicalProjectiveTorus ι) : mk (repAt i₀ x) = x := by
  obtain ⟨v, rfl⟩ := exists_mk x
  exact mk_eq_mk_iff.mpr ⟨-v i₀, fun i ↦ by simp [sub_eq_add_neg]⟩

/-- `repAt i₀ x` is the unique representative of `x` whose `i₀`-th entry is `0`. -/
theorem repAt_unique {i₀ : ι} {v : ι → ℝ} {x : TropicalProjectiveTorus ι}
    (hmk : mk v = x) (h0 : v i₀ = 0) : v = repAt i₀ x := by subst hmk; funext i; simp [h0]

theorem repAt_changeBase (i₀ i₁ : ι) (x : TropicalProjectiveTorus ι) (i : ι) :
    repAt i₁ x i = repAt i₀ x i - repAt i₀ x i₁ := by
  obtain ⟨v, rfl⟩ := exists_mk x; simp only [repAt_apply_mk]; ring

theorem repAt_add (i₀ : ι) (x y : TropicalProjectiveTorus ι) :
    repAt i₀ (x + y) = repAt i₀ x + repAt i₀ y := map_add (repAt i₀) x y

theorem repAt_smul (i₀ : ι) (c : ℝ) (x : TropicalProjectiveTorus ι) :
    repAt i₀ (c • x) = c • repAt i₀ x := map_smul (repAt i₀) c x

private noncomputable def extendZero (i₀ : ι) (y : {i : ι // i ≠ i₀} → ℝ) (i : ι) : ℝ := by
  classical exact if h : i = i₀ then 0 else y ⟨i, h⟩

private noncomputable def coordDiffInv (i₀ : ι) :
    ({i : ι // i ≠ i₀} → ℝ) →ₗ[ℝ] TropicalProjectiveTorus ι where
  toFun y := mk (extendZero i₀ y)
  map_add' y₁ y₂ := by
    rw [← map_add]; congr 1; funext i
    classical by_cases hi : i = i₀ <;> simp [extendZero, hi]
  map_smul' c y := by
    simp only [RingHom.id_apply]; rw [← map_smul]; congr 1; funext i
    classical by_cases hi : i = i₀ <;> simp [extendZero, hi]

/-- Affine coordinate-difference linear isomorphism
`TropicalProjectiveTorus ι ≃ₗ[ℝ] ({i : ι // i ≠ i₀} → ℝ)` sending `[x]` to `i ↦ x i.1 - x i₀`. -/
noncomputable def equivCoordDiff (i₀ : ι) :
    TropicalProjectiveTorus ι ≃ₗ[ℝ] ({i : ι // i ≠ i₀} → ℝ) where
  toFun x i := repAt i₀ x i.1
  map_add' _ _ := funext fun _ ↦ by simp [repAt_add]
  map_smul' _ _ := funext fun _ ↦ by simp [map_smul]
  invFun := coordDiffInv i₀
  left_inv x := by
    obtain ⟨v, rfl⟩ := exists_mk x; refine mk_eq_mk_iff.mpr ⟨-v i₀, fun i ↦ ?_⟩
    classical by_cases hi : i = i₀ <;> simp [extendZero, hi, sub_eq_add_neg]
  right_inv y := by
    funext i; change repAt i₀ (mk (extendZero i₀ y)) i.1 = y i
    classical simp [extendZero, i.2]

theorem equivCoordDiff_def (i₀ : ι) (x : TropicalProjectiveTorus ι) :
    equivCoordDiff i₀ x = fun i ↦ repAt i₀ x i.1 := by rfl

@[simp, grind =] theorem equivCoordDiff_apply (i₀ : ι) (x : ι → ℝ) (i : {j : ι // j ≠ i₀}) :
    equivCoordDiff i₀ (mk x) i = x i.1 - x i₀ := by rfl

theorem equivCoordDiff_apply_repAt (i₀ : ι) (x : TropicalProjectiveTorus ι)
    (i : {j : ι // j ≠ i₀}) : equivCoordDiff i₀ x i = repAt i₀ x i.1 := by rfl

@[simp, grind =] theorem repAt_equivCoordDiff_symm_of_ne (i₀ : ι) (y : {j : ι // j ≠ i₀} → ℝ)
    {i : ι} (hi : i ≠ i₀) : repAt i₀ ((equivCoordDiff i₀).symm y) i = y ⟨i, hi⟩ :=
  congrFun ((equivCoordDiff i₀).apply_symm_apply y) ⟨i, hi⟩

end QuotientModule

/-! ### Generalized Hilbert Projective Metric, Topology, and Quotient Isometry -/

section HilbertMetric

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma sup'_add_const (f : ι → ℝ) (c : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i + c) =
      Finset.univ.sup' Finset.univ_nonempty f + c := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ add_le_add (Finset.le_sup' f (Finset.mem_univ j)) le_rfl)
    (hi ▸ Finset.le_sup' (fun j ↦ f j + c) (Finset.mem_univ i))

private lemma inf'_add_const (f : ι → ℝ) (c : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i + c) =
      Finset.univ.inf' Finset.univ_nonempty f + c := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact le_antisymm (hi ▸ Finset.inf'_le (fun j ↦ f j + c) (Finset.mem_univ i))
    (Finset.le_inf' _ _ fun j _ ↦ add_le_add (Finset.inf'_le f (Finset.mem_univ j)) le_rfl)

private lemma sup'_neg (f : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -f i) =
      -Finset.univ.inf' Finset.univ_nonempty f :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ neg_le_neg (Finset.inf'_le f (Finset.mem_univ i)))
    (neg_le.mp <| Finset.le_inf' _ _ fun i _ ↦
      neg_le.mp (Finset.le_sup' (fun j ↦ -f j) (Finset.mem_univ i)))

private lemma inf'_neg (f : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ -f i) =
      -Finset.univ.sup' Finset.univ_nonempty f := by
  have h := sup'_neg (fun i ↦ -f i); simp only [neg_neg] at h; linarith

private lemma sup'_mul_of_nonneg (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ c * f i) =
      c * Finset.univ.sup' Finset.univ_nonempty f := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact le_antisymm (Finset.sup'_le _ _ fun j hj ↦ mul_le_mul_of_nonneg_left
    (Finset.le_sup' f hj) hc) (hi ▸ Finset.le_sup' (fun j ↦ c * f j) (Finset.mem_univ i))

private lemma inf'_mul_of_nonneg (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ c * f i) =
      c * Finset.univ.inf' Finset.univ_nonempty f := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact le_antisymm (hi ▸ Finset.inf'_le (fun j ↦ c * f j) (Finset.mem_univ i))
    (Finset.le_inf' _ _ fun j hj ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le f hj) hc)

private def rawTropDist (x y : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) -
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i)

private lemma rawTropDist_congr {x₁ x₂ y₁ y₂ : ι → ℝ}
    (hx : (Submodule.span ℝ {(1 : ι → ℝ)}).quotientRel x₁ x₂)
    (hy : (Submodule.span ℝ {(1 : ι → ℝ)}).quotientRel y₁ y₂) :
    rawTropDist x₁ y₁ = rawTropDist x₂ y₂ := by
  obtain ⟨c₁, hc₁⟩ := mk_eq_mk_iff.mp (congrArg ofQuot (Quotient.sound hx))
  obtain ⟨c₂, hc₂⟩ := mk_eq_mk_iff.mp (congrArg ofQuot (Quotient.sound hy))
  have hfun : (fun i ↦ x₁ i - y₁ i) = fun i ↦ (x₂ i - y₂ i) + (c₁ - c₂) :=
    funext fun i ↦ by rw [hc₁ i, hc₂ i]; ring
  simp only [rawTropDist, hfun, sup'_add_const, inf'_add_const]; ring

/-- The generalized Hilbert projective metric on `TropicalProjectiveTorus ι`:
`tropDist [x] [y] = max_i (x_i - y_i) - min_i (x_i - y_i)`. -/
def tropDist (v w : TropicalProjectiveTorus ι) : ℝ :=
  Quotient.lift₂ rawTropDist (fun _ _ _ _ hx hy ↦ rawTropDist_congr hx hy)
    v.toQuotient w.toQuotient

@[simp, grind =] theorem tropDist_mk (x y : ι → ℝ) :
    tropDist (mk x) (mk y) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) -
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i) := by rfl

/-- Evaluating `tropDist v w` via canonical representatives `repAt i₀`. -/
theorem tropDist_eq_sup'_sub_inf'_repAt (i₀ : ι) (v w : TropicalProjectiveTorus ι) :
    tropDist v w =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ repAt i₀ v i - repAt i₀ w i) -
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ repAt i₀ v i - repAt i₀ w i) := by
  conv_lhs => rw [← mk_repAt i₀ v, ← mk_repAt i₀ w]
  exact tropDist_mk _ _

@[simp] theorem tropDist_mk_zero (x : ι → ℝ) :
    tropDist (mk x) 0 =
      Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x := by
  rw [← map_zero (mk (ι := ι)), tropDist_mk]; simp only [Pi.zero_apply, sub_zero]

/-- Nonnegativity of `tropDist`. -/
theorem tropDist_nonneg (v w : TropicalProjectiveTorus ι) : 0 ≤ tropDist v w := by
  obtain ⟨x, rfl⟩ := exists_mk v; obtain ⟨y, rfl⟩ := exists_mk w; obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [tropDist_mk, sub_nonneg]
  exact (Finset.inf'_le (fun i ↦ x i - y i) (Finset.mem_univ i₀)).trans
    (Finset.le_sup' (fun i ↦ x i - y i) (Finset.mem_univ i₀))

@[simp] theorem tropDist_self (v : TropicalProjectiveTorus ι) : tropDist v v = 0 := by
  obtain ⟨x, rfl⟩ := exists_mk v; simp [tropDist_mk]

/-- Symmetry of `tropDist`. -/
theorem tropDist_comm (v w : TropicalProjectiveTorus ι) : tropDist v w = tropDist w v := by
  obtain ⟨x, rfl⟩ := exists_mk v; obtain ⟨y, rfl⟩ := exists_mk w
  have hneg : (fun i ↦ y i - x i) = fun i ↦ -(x i - y i) := funext fun i ↦ by ring
  rw [tropDist_mk, tropDist_mk, hneg, sup'_neg, inf'_neg]; ring

/-- Definiteness of `tropDist`: `tropDist v w = 0` implies `v = w`. -/
theorem eq_of_tropDist_eq_zero {v w : TropicalProjectiveTorus ι} (h : tropDist v w = 0) :
    v = w := by
  obtain ⟨x, rfl⟩ := exists_mk v; obtain ⟨y, rfl⟩ := exists_mk w
  rw [tropDist_mk, sub_eq_zero] at h
  refine mk_eq_mk_iff_sub.mpr ⟨Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i),
    fun i ↦ ?_⟩
  linarith [Finset.le_sup' (fun j ↦ x j - y j) (Finset.mem_univ i),
    Finset.inf'_le (fun j ↦ x j - y j) (Finset.mem_univ i)]

/-- Triangle inequality for `tropDist`. -/
theorem tropDist_triangle (u v w : TropicalProjectiveTorus ι) :
    tropDist u w ≤ tropDist u v + tropDist v w := by
  obtain ⟨x, rfl⟩ := exists_mk u; obtain ⟨y, rfl⟩ := exists_mk v; obtain ⟨z, rfl⟩ := exists_mk w
  have hsplit : (fun i ↦ x i - z i) = fun i ↦ (x i - y i) + (y i - z i) := funext fun i ↦ by ring
  rw [tropDist_mk, tropDist_mk, tropDist_mk, hsplit]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (x i - y i) + (y i - z i)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) +
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i - z i) := Finset.sup'_le _ _ fun i hi ↦
    add_le_add (Finset.le_sup' (fun j ↦ x j - y j) hi) (Finset.le_sup' (fun j ↦ y j - z j) hi)
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i) +
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ y i - z i) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (x i - y i) + (y i - z i)) :=
    Finset.le_inf' _ _ fun i hi ↦
      add_le_add (Finset.inf'_le (fun j ↦ x j - y j) hi) (Finset.inf'_le (fun j ↦ y j - z j) hi)
  linarith

/-- Right-translation invariance of `tropDist`. -/
theorem tropDist_add_right (u v w : TropicalProjectiveTorus ι) :
    tropDist (u + w) (v + w) = tropDist u v := by
  obtain ⟨x, rfl⟩ := exists_mk u; obtain ⟨y, rfl⟩ := exists_mk v; obtain ⟨z, rfl⟩ := exists_mk w
  rw [← map_add, ← map_add, tropDist_mk, tropDist_mk]
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

/-- Left-translation invariance of `tropDist`. -/
theorem tropDist_add_left (w u v : TropicalProjectiveTorus ι) :
    tropDist (w + u) (w + v) = tropDist u v := by
  rw [add_comm w u, add_comm w v, tropDist_add_right]

/-- Negation invariance of `tropDist`. -/
theorem tropDist_neg (u v : TropicalProjectiveTorus ι) : tropDist (-u) (-v) = tropDist u v := by
  obtain ⟨x, rfl⟩ := exists_mk u; obtain ⟨y, rfl⟩ := exists_mk v
  have hfun : (fun i ↦ (-x) i - (-y) i) = fun i ↦ -(x i - y i) := funext fun i ↦ by simp; ring
  rw [← map_neg, ← map_neg, tropDist_mk, tropDist_mk, hfun, sup'_neg, inf'_neg]; ring

/-- Absolute homogeneity of `tropDist` under real scalar multiplication. -/
theorem tropDist_smul (c : ℝ) (u v : TropicalProjectiveTorus ι) :
    tropDist (c • u) (c • v) = |c| * tropDist u v := by
  obtain ⟨x, rfl⟩ := exists_mk u; obtain ⟨y, rfl⟩ := exists_mk v
  rw [← map_smul, ← map_smul, tropDist_mk, tropDist_mk]
  rcases le_total 0 c with hc | hc
  · have hfun : (fun i ↦ (c • x) i - (c • y) i) = fun i ↦ c * (x i - y i) :=
      funext fun i ↦ by simp [smul_eq_mul]; ring
    rw [abs_of_nonneg hc, hfun, sup'_mul_of_nonneg _ hc, inf'_mul_of_nonneg _ hc, mul_sub]
  · have hfun : (fun i ↦ (c • x) i - (c • y) i) = fun i ↦ -((-c) * (x i - y i)) :=
      funext fun i ↦ by simp [smul_eq_mul]; ring
    have hnc := neg_nonneg.mpr hc
    rw [abs_of_nonpos hc, hfun, sup'_neg, inf'_neg, sup'_mul_of_nonneg _ hnc,
      inf'_mul_of_nonneg _ hnc]; ring

/-- Canonical `MetricSpace` structure on `TropicalProjectiveTorus ι` induced by `tropDist`. -/
noncomputable instance instMetricSpace : MetricSpace (TropicalProjectiveTorus ι) where
  dist := tropDist; dist_self := tropDist_self; dist_comm := tropDist_comm
  dist_triangle := tropDist_triangle; eq_of_dist_eq_zero := eq_of_tropDist_eq_zero

theorem tropDist_eq_dist (v w : TropicalProjectiveTorus ι) : tropDist v w = dist v w := by rfl

/-- Canonical Borel measurable space on `TropicalProjectiveTorus ι`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (TropicalProjectiveTorus ι) :=
  borel _

/-- The measurable space on `TropicalProjectiveTorus ι` is its Hilbert-metric Borel σ-algebra. -/
instance instBorelSpace : BorelSpace (TropicalProjectiveTorus ι) := ⟨rfl⟩

end HilbertMetric

section Permutations

variable {ι : Type*}

private def permuteRaw (σ : Equiv.Perm ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := x (σ⁻¹ i); map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma diagSpan_le_ker_mk_permuteRaw (σ : Equiv.Perm ι) :
    Submodule.span ℝ {(1 : ι → ℝ)} ≤ LinearMap.ker (mk.comp (permuteRaw σ)) := by
  intro x hx; rw [LinearMap.mem_ker, LinearMap.comp_apply]
  obtain ⟨c, hc⟩ := mem_diagSpan_iff.mp hx
  rw [show permuteRaw σ x = Function.const ι c from funext fun i ↦ hc (σ⁻¹ i), mk_const]

private def permuteMap (σ : Equiv.Perm ι) :
    TropicalProjectiveTorus ι →ₗ[ℝ] TropicalProjectiveTorus ι :=
  ((Submodule.span ℝ {(1 : ι → ℝ)}).liftQ (mk.comp (permuteRaw σ))
    (diagSpan_le_ker_mk_permuteRaw σ)).comp toQuotientEquiv.toLinearMap

/-- Coordinate permutation `σ : Equiv.Perm ι` as an `ℝ`-linear automorphism `[x] ↦ [x ∘ σ⁻¹]`. -/
def permuteLinearEquiv (σ : Equiv.Perm ι) :
    TropicalProjectiveTorus ι ≃ₗ[ℝ] TropicalProjectiveTorus ι where
  toLinearMap := permuteMap σ; invFun := permuteMap σ⁻¹
  left_inv x := by
    obtain ⟨v, rfl⟩ := exists_mk x; change mk (fun i ↦ v (σ⁻¹ ((σ⁻¹)⁻¹ i))) = _; simp
  right_inv x := by
    obtain ⟨v, rfl⟩ := exists_mk x; change mk (fun i ↦ v ((σ⁻¹)⁻¹ (σ⁻¹ i))) = _; simp

@[simp, grind =] theorem permuteLinearEquiv_apply_mk (σ : Equiv.Perm ι) (x : ι → ℝ) :
    permuteLinearEquiv σ (mk x) = mk (fun i ↦ x (σ⁻¹ i)) := by rfl

@[simp, grind =] theorem permuteLinearEquiv_symm_apply_mk (σ : Equiv.Perm ι) (x : ι → ℝ) :
    (permuteLinearEquiv σ).symm (mk x) = mk (fun i ↦ x (σ i)) := by
  change mk (fun i ↦ x ((σ⁻¹)⁻¹ i)) = _; simp

/-- Coordinate permutation `σ : Equiv.Perm ι` as an isometric equivalence on
`TropicalProjectiveTorus ι`. -/
noncomputable def permuteEquiv [Fintype ι] [Nonempty ι] (σ : Equiv.Perm ι) :
    TropicalProjectiveTorus ι ≃ᵢ TropicalProjectiveTorus ι where
  toEquiv := (permuteLinearEquiv σ).toEquiv
  isometry_toFun u v := by
    obtain ⟨x, rfl⟩ := exists_mk u; obtain ⟨y, rfl⟩ := exists_mk v
    change edist (permuteLinearEquiv σ (mk x)) (permuteLinearEquiv σ (mk y)) = edist (mk x) (mk y)
    rw [permuteLinearEquiv_apply_mk, permuteLinearEquiv_apply_mk, edist_dist, edist_dist,
      ← tropDist_eq_dist, ← tropDist_eq_dist, tropDist_mk, tropDist_mk]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x (σ⁻¹ i) - y (σ⁻¹ i)) =
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i - y i) := le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' (fun j ↦ x j - y j) (Finset.mem_univ _))
      (Finset.sup'_le _ _ fun i _ ↦ by
        simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using
          Finset.le_sup' (fun j ↦ x (σ⁻¹ j) - y (σ⁻¹ j)) (Finset.mem_univ (σ i)))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x (σ⁻¹ i) - y (σ⁻¹ i)) =
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x i - y i) := le_antisymm
      (Finset.le_inf' _ _ fun i _ ↦ by
        simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using
          Finset.inf'_le (fun j ↦ x (σ⁻¹ j) - y (σ⁻¹ j)) (Finset.mem_univ (σ i)))
      (Finset.le_inf' _ _ fun i _ ↦ Finset.inf'_le (fun j ↦ x j - y j) (Finset.mem_univ _))
    rw [hsup, hinf]

theorem permuteEquiv_def [Fintype ι] [Nonempty ι] (σ : Equiv.Perm ι)
    (v : TropicalProjectiveTorus ι) : permuteEquiv σ v = permuteLinearEquiv σ v := by rfl

@[simp, grind =] theorem permuteEquiv_apply_mk [Fintype ι] [Nonempty ι]
    (σ : Equiv.Perm ι) (x : ι → ℝ) :
    permuteEquiv σ (mk x) = mk (fun i ↦ x (σ⁻¹ i)) := permuteLinearEquiv_apply_mk σ x

@[simp, grind =] theorem permuteEquiv_symm_apply_mk [Fintype ι] [Nonempty ι]
    (σ : Equiv.Perm ι) (x : ι → ℝ) :
    (permuteEquiv σ).symm (mk x) = mk (fun i ↦ x (σ i)) := permuteLinearEquiv_symm_apply_mk σ x

/-- Group-action composition law for `permuteEquiv`. -/
theorem permuteEquiv_mul [Fintype ι] [Nonempty ι] (σ τ : Equiv.Perm ι)
    (v : TropicalProjectiveTorus ι) :
    permuteEquiv (σ * τ) v = permuteEquiv σ (permuteEquiv τ v) := by
  obtain ⟨x, rfl⟩ := exists_mk v; simp [mul_inv_rev]

end Permutations

section TopologyAndQuotientNorm

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Each coordinate difference `|repAt i₀ u i - repAt i₀ v i|` is bounded by `tropDist u v`. -/
theorem abs_repAt_sub_le_tropDist (i₀ : ι) (u v : TropicalProjectiveTorus ι) (i : ι) :
    |repAt i₀ u i - repAt i₀ v i| ≤ tropDist u v := by
  obtain ⟨x, rfl⟩ := exists_mk u; obtain ⟨y, rfl⟩ := exists_mk v
  rw [repAt_apply_mk, repAt_apply_mk, tropDist_mk, abs_le]
  constructor <;> linarith [Finset.le_sup' (fun j ↦ x j - y j) (Finset.mem_univ i),
    Finset.inf'_le (fun j ↦ x j - y j) (Finset.mem_univ i),
    Finset.le_sup' (fun j ↦ x j - y j) (Finset.mem_univ i₀),
    Finset.inf'_le (fun j ↦ x j - y j) (Finset.mem_univ i₀)]

/-- Bi-Lipschitz lower bound: `‖equivCoordDiff i₀ u - equivCoordDiff i₀ v‖ ≤ tropDist u v`. -/
theorem norm_equivCoordDiff_sub_le [DecidableEq ι] (i₀ : ι)
    (u v : TropicalProjectiveTorus ι) :
    ‖equivCoordDiff i₀ u - equivCoordDiff i₀ v‖ ≤ tropDist u v := by
  rw [pi_norm_le_iff_of_nonneg (tropDist_nonneg u v)]; intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, equivCoordDiff_apply_repAt, equivCoordDiff_apply_repAt]
  exact abs_repAt_sub_le_tropDist i₀ u v i.1

/-- Bi-Lipschitz upper bound:
`tropDist u v ≤ 2 * ‖equivCoordDiff i₀ u - equivCoordDiff i₀ v‖`. -/
theorem tropDist_le_two_mul_norm_equivCoordDiff_sub [DecidableEq ι] (i₀ : ι)
    (u v : TropicalProjectiveTorus ι) :
    tropDist u v ≤ 2 * ‖equivCoordDiff i₀ u - equivCoordDiff i₀ v‖ := by
  let M : ℝ := ‖equivCoordDiff i₀ u - equivCoordDiff i₀ v‖
  have hcoord : ∀ i : ι, |repAt i₀ u i - repAt i₀ v i| ≤ M := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [M]
    · simpa [M, Real.norm_eq_abs, equivCoordDiff_apply_repAt] using
        norm_le_pi_norm (equivCoordDiff i₀ u - equivCoordDiff i₀ v) ⟨i, hi⟩
  rw [tropDist_eq_sup'_sub_inf'_repAt i₀]
  calc Finset.univ.sup' Finset.univ_nonempty (fun i ↦ repAt i₀ u i - repAt i₀ v i) -
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ repAt i₀ u i - repAt i₀ v i)
      ≤ M - (-M) := sub_le_sub (Finset.sup'_le _ _ fun i _ ↦ (abs_le.mp (hcoord i)).2)
        (Finset.le_inf' _ _ fun i _ ↦ (abs_le.mp (hcoord i)).1)
    _ = 2 * M := by ring

/-- The affine chart `equivCoordDiff i₀` is `1`-Lipschitz. -/
theorem lipschitzWith_equivCoordDiff [DecidableEq ι] (i₀ : ι) :
    LipschitzWith 1 (equivCoordDiff i₀) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v; simpa [dist_eq_norm, tropDist_eq_dist] using norm_equivCoordDiff_sub_le i₀ u v

/-- The affine chart `equivCoordDiff i₀` is `2`-antilipschitz. -/
theorem antilipschitzWith_equivCoordDiff [DecidableEq ι] (i₀ : ι) :
    AntilipschitzWith 2 (equivCoordDiff i₀) := by
  intro u v; rw [edist_dist, edist_dist]
  have h := tropDist_le_two_mul_norm_equivCoordDiff_sub i₀ u v
  rw [← dist_eq_norm, tropDist_eq_dist] at h
  calc ENNReal.ofReal (dist u v)
      ≤ ENNReal.ofReal (2 * dist (equivCoordDiff i₀ u) (equivCoordDiff i₀ v)) :=
        ENNReal.ofReal_le_ofReal h
    _ = 2 * ENNReal.ofReal (dist (equivCoordDiff i₀ u) (equivCoordDiff i₀ v)) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- The inverse affine chart `(equivCoordDiff i₀).symm` is `2`-Lipschitz. -/
theorem lipschitzWith_equivCoordDiff_symm [DecidableEq ι] (i₀ : ι) :
    LipschitzWith 2 (equivCoordDiff i₀).symm := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simpa [dist_eq_norm, tropDist_eq_dist] using tropDist_le_two_mul_norm_equivCoordDiff_sub i₀
    ((equivCoordDiff i₀).symm x) ((equivCoordDiff i₀).symm y)

/-- Canonical homeomorphism `TropicalProjectiveTorus ι ≃ₜ ({i : ι // i ≠ i₀} → ℝ)`. -/
noncomputable def coordDiffHomeomorph (i₀ : ι) :
    TropicalProjectiveTorus ι ≃ₜ ({i : ι // i ≠ i₀} → ℝ) where
  toEquiv := (equivCoordDiff i₀).toEquiv
  continuous_toFun := by classical exact (lipschitzWith_equivCoordDiff i₀).continuous
  continuous_invFun := by classical exact (lipschitzWith_equivCoordDiff_symm i₀).continuous

@[simp, grind =] theorem coordDiffHomeomorph_apply (i₀ : ι) (x : TropicalProjectiveTorus ι) :
    coordDiffHomeomorph i₀ x = equivCoordDiff i₀ x := by rfl

@[simp, grind =] theorem coordDiffHomeomorph_symm_apply
    (i₀ : ι) (y : {i : ι // i ≠ i₀} → ℝ) :
    (coordDiffHomeomorph i₀).symm y = (equivCoordDiff i₀).symm y := by rfl

/-- The quotient norm on `(ι → ℝ) ⧸ span ℝ {1}` equals one half of `tropDist (mk x) 0`. -/
theorem two_mul_norm_mkQ_eq_tropDist (x : ι → ℝ) :
    2 * ‖(Submodule.span ℝ {(1 : ι → ℝ)}).mkQ x‖ = tropDist (mk x) 0 := by
  let S : Submodule ℝ (ι → ℝ) := Submodule.span ℝ {(1 : ι → ℝ)}
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  have hnorm_eq : ‖S.mkQ x‖ = sInf ((fun z : ι → ℝ ↦ ‖x + z‖) '' (S : Set (ι → ℝ))) :=
    quotient_norm_mk_eq S.toAddSubgroup x
  have h_le : 2 * ‖S.mkQ x‖ ≤ tropDist (mk x) 0 := by
    rw [tropDist_mk_zero]
    let c₀ : ℝ := -(M + m) / 2
    have hmem : Function.const ι c₀ ∈ (S : Set (ι → ℝ)) :=
      (mem_diagSpan_iff (ι := ι)).mpr ⟨c₀, fun _ ↦ rfl⟩
    have hc₀ : ‖S.mkQ x‖ ≤ ‖x + Function.const ι c₀‖ :=
      hnorm_eq ▸ csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨_, hmem, rfl⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hmM : m ≤ M :=
      (Finset.inf'_le x (Finset.mem_univ i₀)).trans (Finset.le_sup' x (Finset.mem_univ i₀))
    have hpi : ‖x + Function.const ι c₀‖ ≤ (M - m) / 2 := by
      rw [pi_norm_le_iff_of_nonneg (by linarith)]
      intro i; rw [Pi.add_apply, Function.const_apply, Real.norm_eq_abs, abs_le]
      constructor <;> dsimp only [c₀] <;>
        linarith [Finset.inf'_le x (Finset.mem_univ i), Finset.le_sup' x (Finset.mem_univ i)]
    linarith
  have h_ge : tropDist (mk x) 0 ≤ 2 * ‖S.mkQ x‖ := by
    rw [tropDist_mk_zero, hnorm_eq]
    suffices (M - m) / 2 ≤ sInf ((fun z : ι → ℝ ↦ ‖x + z‖) '' (S : Set (ι → ℝ))) by linarith
    refine le_csInf ⟨‖x + 0‖, 0, S.zero_mem, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨c, hc⟩ := mem_diagSpan_iff.mp hz
    obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    have h1 := abs_le.mp (by simpa [Real.norm_eq_abs, hc iMax] using norm_le_pi_norm (x + z) iMax)
    have h2 := abs_le.mp (by simpa [Real.norm_eq_abs, hc iMin] using norm_le_pi_norm (x + z) iMin)
    dsimp only [M, m]; linarith
  exact le_antisymm h_le h_ge

/-- Exact scaling relation `2 * dist (toQuotientEquiv u) (toQuotientEquiv v) = tropDist u v`. -/
theorem two_mul_dist_toQuotientEquiv (u v : TropicalProjectiveTorus ι) :
    2 * dist (toQuotientEquiv u) (toQuotientEquiv v) = tropDist u v := by
  obtain ⟨x, rfl⟩ := exists_mk u; obtain ⟨y, rfl⟩ := exists_mk v
  rw [dist_eq_norm, ← map_sub, ← map_sub]
  have hmk : toQuotientEquiv (mk (x - y)) =
      (Submodule.span ℝ {(1 : ι → ℝ)}).mkQ (x - y) := rfl
  rw [hmk, two_mul_norm_mkQ_eq_tropDist (x - y), map_sub,
    ← tropDist_add_right (mk x - mk y) 0 (mk y), zero_add, sub_add_cancel]

/-- Isometric equivalence `(TropicalProjectiveTorus ι, tropDist) ≃ᵢ ((ι → ℝ) ⧸ span ℝ {1})` via
scaling by `2`. -/
noncomputable def toQuotientIsometryEquiv :
    TropicalProjectiveTorus ι ≃ᵢ
      ((ι → ℝ) ⧸ Submodule.span ℝ {(1 : ι → ℝ)}) where
  toEquiv :=
    { toFun := fun u ↦ (2 : ℝ) • toQuotientEquiv u
      invFun := fun q ↦ (2⁻¹ : ℝ) • toQuotientEquiv.symm q
      left_inv := fun u ↦ by dsimp only; rw [← map_smul, smul_smul]; norm_num
      right_inv := fun q ↦ by
        dsimp only; rw [map_smul, toQuotientEquiv.apply_symm_apply, smul_smul]; norm_num }
  isometry_toFun u v := by
    rw [edist_dist, edist_dist, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, two_mul_dist_toQuotientEquiv,
      tropDist_eq_dist]

@[simp, grind =] theorem toQuotientIsometryEquiv_apply (u : TropicalProjectiveTorus ι) :
    toQuotientIsometryEquiv u = (2 : ℝ) • toQuotientEquiv u := by rfl

@[simp, grind =] theorem toQuotientIsometryEquiv_symm_apply
    (q : (ι → ℝ) ⧸ Submodule.span ℝ {(1 : ι → ℝ)}) :
    toQuotientIsometryEquiv.symm q = (2⁻¹ : ℝ) • toQuotientEquiv.symm q := by rfl

/-- Unscaled homeomorphism `TropicalProjectiveTorus ι ≃ₜ ((ι → ℝ) ⧸ span ℝ {1})`. -/
noncomputable def quotientHomeomorph :
    TropicalProjectiveTorus ι ≃ₜ
      ((ι → ℝ) ⧸ Submodule.span ℝ {(1 : ι → ℝ)}) where
  toEquiv := toQuotientEquiv.toEquiv
  continuous_toFun := by
    let e := toQuotientIsometryEquiv (ι := ι)
    have h : (toQuotientEquiv : TropicalProjectiveTorus ι → _) = fun u ↦ (2⁻¹ : ℝ) • e u :=
      funext fun u ↦ by simp only [e, toQuotientIsometryEquiv_apply, smul_smul]; norm_num
    change Continuous toQuotientEquiv; rw [h]
    exact (continuous_const_smul (2⁻¹ : ℝ)).comp e.continuous
  continuous_invFun := by
    let e := toQuotientIsometryEquiv (ι := ι)
    have h : (toQuotientEquiv.symm : _ → TropicalProjectiveTorus ι) =
        fun q ↦ e.symm ((2 : ℝ) • q) := funext fun q ↦ by
      simp only [e, toQuotientIsometryEquiv_symm_apply, map_smul, smul_smul]; norm_num
    change Continuous toQuotientEquiv.symm; rw [h]
    exact e.symm.continuous.comp (continuous_const_smul (2 : ℝ))

@[simp, grind =] theorem quotientHomeomorph_apply (u : TropicalProjectiveTorus ι) :
    quotientHomeomorph u = toQuotientEquiv u := by rfl

@[simp, grind =] theorem quotientHomeomorph_symm_apply
    (q : (ι → ℝ) ⧸ Submodule.span ℝ {(1 : ι → ℝ)}) :
    quotientHomeomorph.symm q = toQuotientEquiv.symm q := by rfl

/-- `mk : (ι → ℝ) → TropicalProjectiveTorus ι` is a topological quotient map. -/
theorem isQuotientMap_mk : Topology.IsQuotientMap (mk (ι := ι)) := by
  change Topology.IsQuotientMap
    (quotientHomeomorph.symm ∘ (Submodule.span ℝ {(1 : ι → ℝ)}).mkQ)
  exact quotientHomeomorph.symm.isQuotientMap.comp
    (Submodule.span ℝ {(1 : ι → ℝ)}).isQuotientMap_mkQ

/-- Completeness of `(TropicalProjectiveTorus ι, tropDist)`. -/
instance instCompleteSpace : CompleteSpace (TropicalProjectiveTorus ι) := by
  have _ : IsClosed ((Submodule.span ℝ {(1 : ι → ℝ)} : Submodule ℝ (ι → ℝ)) :
      Set (ι → ℝ)) := Submodule.isClosed_of_finiteDimensional _
  exact (toQuotientIsometryEquiv (ι := ι)).completeSpace_iff.mpr
    (Submodule.Quotient.completeSpace _)

end TopologyAndQuotientNorm

/-! ### Tropical Convexity, Convex Hulls, Segments, and Nearest-Point Projection -/

section TropicalConvexity

section General

variable {ι : Type*}

/-- Finite max-tropical linear combination `⨁_{l : κ} a_l ⊙ v_l` of representatives `v`. -/
noncomputable def tropLinearCombo {κ : Type*} [Fintype κ] [Nonempty κ]
    (a : κ → ℝ) (v : κ → ι → ℝ) : TropicalProjectiveTorus ι :=
  mk (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ a l + v l i))

theorem tropLinearCombo_def {κ : Type*} [Fintype κ] [Nonempty κ] (a : κ → ℝ) (v : κ → ι → ℝ) :
    tropLinearCombo a v =
      mk (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ a l + v l i)) := by rfl

/-- Shifting all coefficients of `tropLinearCombo` by a common constant preserves the class. -/
theorem tropLinearCombo_add_const {κ : Type*} [Fintype κ] [Nonempty κ]
    (a : κ → ℝ) (c : ℝ) (v : κ → ι → ℝ) :
    tropLinearCombo (fun l ↦ a l + c) v = tropLinearCombo a v := by
  rw [tropLinearCombo_def, tropLinearCombo_def]; refine mk_eq_mk_iff.mpr ⟨c, fun i ↦ ?_⟩
  rw [show (fun l ↦ (a l + c) + v l i) = fun l ↦ (a l + v l i) + c from funext fun _ ↦ by ring]
  exact le_antisymm
    (Finset.sup'_le _ _ fun l hl ↦ by linarith [Finset.le_sup' (fun m ↦ a m + v m i) hl])
    (le_sub_iff_add_le.mp <| Finset.sup'_le _ _ fun l hl ↦ by
      linarith [Finset.le_sup' (fun m ↦ (a m + v m i) + c) hl])

/-- Shifting representative `v l` by `c l` shifts coefficient `a l` by `c l`. -/
theorem tropLinearCombo_congr_shift {κ : Type*} [Fintype κ] [Nonempty κ]
    (a : κ → ℝ) {v w : κ → ι → ℝ} (c : κ → ℝ) (hw : ∀ l i, w l i = v l i + c l) :
    tropLinearCombo a w = tropLinearCombo (fun l ↦ a l + c l) v := by
  rw [tropLinearCombo_def, tropLinearCombo_def]; congr 1; funext i
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun l _ ↦ ?_; rw [hw l i]; ring

/-- Compensating representative shift in `tropLinearCombo`. -/
theorem tropLinearCombo_sub_shift {κ : Type*} [Fintype κ] [Nonempty κ]
    (a : κ → ℝ) {v w : κ → ι → ℝ} (c : κ → ℝ) (hw : ∀ l i, w l i = v l i + c l) :
    tropLinearCombo (fun l ↦ a l - c l) w = tropLinearCombo a v := by
  rw [tropLinearCombo_congr_shift _ c hw]; simp only [sub_add_cancel]

/-- A subset `S ⊆ TropicalProjectiveTorus ι` is *tropically convex* if for all lifts `u, v` of
points in `S` and all `x, y : ℝ`, `[x ⊙ u ⊕ y ⊙ v] ∈ S`. -/
def IsTropConvex (S : Set (TropicalProjectiveTorus ι)) : Prop :=
  ∀ ⦃u v : ι → ℝ⦄, mk u ∈ S → mk v ∈ S → ∀ x y : ℝ,
    mk (MaxTropical.vecAdd (MaxTropical.vecSmul x u) (MaxTropical.vecSmul y v)) ∈ S

theorem isTropConvex_def (S : Set (TropicalProjectiveTorus ι)) :
    IsTropConvex S ↔ ∀ ⦃u v : ι → ℝ⦄, mk u ∈ S → mk v ∈ S → ∀ x y : ℝ,
      mk (MaxTropical.vecAdd (MaxTropical.vecSmul x u) (MaxTropical.vecSmul y v)) ∈ S := by rfl

/-- `IsTropConvex` expressed via canonical representatives `repAt i₀`. -/
theorem isTropConvex_iff_repAt (i₀ : ι) (S : Set (TropicalProjectiveTorus ι)) :
    IsTropConvex S ↔ ∀ ⦃p q : TropicalProjectiveTorus ι⦄, p ∈ S → q ∈ S → ∀ x y : ℝ,
      mk (MaxTropical.vecAdd (MaxTropical.vecSmul x (repAt i₀ p))
        (MaxTropical.vecSmul y (repAt i₀ q))) ∈ S := by
  refine ⟨fun h p q hp hq x y ↦ h (by simpa using hp) (by simpa using hq) x y,
    fun h u v hu hv x y ↦ ?_⟩
  obtain ⟨c₁, hc₁⟩ := mk_eq_mk_iff.mp (mk_repAt i₀ (mk u)).symm
  obtain ⟨c₂, hc₂⟩ := mk_eq_mk_iff.mp (mk_repAt i₀ (mk v)).symm
  have hfun : MaxTropical.vecAdd (MaxTropical.vecSmul x u) (MaxTropical.vecSmul y v) =
      MaxTropical.vecAdd (MaxTropical.vecSmul (x + c₁) (repAt i₀ (mk u)))
        (MaxTropical.vecSmul (y + c₂) (repAt i₀ (mk v))) := by
    funext i; simp only [MaxTropical.vecAdd_apply, MaxTropical.vecSmul_apply, hc₁ i, hc₂ i]; ring_nf
  rw [hfun]; exact h hu hv (x + c₁) (y + c₂)

theorem isTropConvex_univ : IsTropConvex (Set.univ : Set (TropicalProjectiveTorus ι)) :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

theorem isTropConvex_empty : IsTropConvex (∅ : Set (TropicalProjectiveTorus ι)) :=
  fun _ _ hu ↦ False.elim hu

theorem isTropConvex_sInter {𝒞 : Set (Set (TropicalProjectiveTorus ι))}
    (h𝒞 : ∀ S ∈ 𝒞, IsTropConvex S) : IsTropConvex (⋂₀ 𝒞) :=
  fun _ _ hu hv x y S hS ↦ h𝒞 S hS (hu S hS) (hv S hS) x y

theorem isTropConvex_inter {S T : Set (TropicalProjectiveTorus ι)}
    (hS : IsTropConvex S) (hT : IsTropConvex T) : IsTropConvex (S ∩ T) :=
  fun _ _ hu hv x y ↦ ⟨hS hu.1 hv.1 x y, hT hu.2 hv.2 x y⟩

/-- The *tropical convex hull* of `V ⊆ TropicalProjectiveTorus ι`. -/
def tropConvHull (V : Set (TropicalProjectiveTorus ι)) : Set (TropicalProjectiveTorus ι) :=
  ⋂₀ {S : Set (TropicalProjectiveTorus ι) | V ⊆ S ∧ IsTropConvex S}

theorem tropConvHull_def (V : Set (TropicalProjectiveTorus ι)) :
    tropConvHull V = ⋂₀ {S : Set (TropicalProjectiveTorus ι) | V ⊆ S ∧ IsTropConvex S} := by rfl

theorem subset_tropConvHull (V : Set (TropicalProjectiveTorus ι)) : V ⊆ tropConvHull V :=
  fun _ hx _ hS ↦ hS.1 hx

theorem isTropConvex_tropConvHull (V : Set (TropicalProjectiveTorus ι)) :
    IsTropConvex (tropConvHull V) := isTropConvex_sInter fun _ hS ↦ hS.2

theorem tropConvHull_min {V S : Set (TropicalProjectiveTorus ι)}
    (hVS : V ⊆ S) (hS : IsTropConvex S) : tropConvHull V ⊆ S := Set.sInter_subset_of_mem ⟨hVS, hS⟩

theorem tropConvHull_mono {U V : Set (TropicalProjectiveTorus ι)} (hUV : U ⊆ V) :
    tropConvHull U ⊆ tropConvHull V :=
  tropConvHull_min (hUV.trans (subset_tropConvHull V)) (isTropConvex_tropConvHull V)

theorem tropConvHull_eq_self {S : Set (TropicalProjectiveTorus ι)} (hS : IsTropConvex S) :
    tropConvHull S = S :=
  Set.Subset.antisymm (tropConvHull_min Set.Subset.rfl hS) (subset_tropConvHull S)

/-- The finite tropical convex hull generated by `v : κ → TropicalProjectiveTorus ι`. -/
def tropFinConvHull {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) : Set (TropicalProjectiveTorus ι) :=
  {x : TropicalProjectiveTorus ι |
    ∃ (a : κ → ℝ) (w : κ → ι → ℝ), (∀ l : κ, mk (w l) = v l) ∧ x = tropLinearCombo a w}

theorem tropFinConvHull_def {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) :
    tropFinConvHull v =
      {x : TropicalProjectiveTorus ι | ∃ (a : κ → ℝ) (w : κ → ι → ℝ),
        (∀ l : κ, mk (w l) = v l) ∧ x = tropLinearCombo a w} := by rfl

/-- Membership in `tropFinConvHull v` tested against any fixed representative family `w`. -/
theorem mem_tropFinConvHull_iff_of_reps {κ : Type*} [Fintype κ] [Nonempty κ]
    {v : κ → TropicalProjectiveTorus ι} {w : κ → ι → ℝ} (hw : ∀ l : κ, mk (w l) = v l)
    {x : TropicalProjectiveTorus ι} :
    x ∈ tropFinConvHull v ↔ ∃ a : κ → ℝ, x = tropLinearCombo a w := by
  refine ⟨?_, fun ⟨a, h⟩ ↦ ⟨a, w, hw, h⟩⟩
  rintro ⟨a, w', hw', rfl⟩
  choose c hc using fun l : κ ↦ mk_eq_mk_iff.mp ((hw' l).trans (hw l).symm)
  exact ⟨fun l ↦ a l + c l, tropLinearCombo_congr_shift a c hc⟩

theorem mem_tropFinConvHull_iff_repAt {κ : Type*} [Fintype κ] [Nonempty κ]
    (i₀ : ι) (v : κ → TropicalProjectiveTorus ι) (x : TropicalProjectiveTorus ι) :
    x ∈ tropFinConvHull v ↔ ∃ a : κ → ℝ, x = tropLinearCombo a (fun l ↦ repAt i₀ (v l)) :=
  mem_tropFinConvHull_iff_of_reps fun l ↦ mk_repAt i₀ (v l)

/-- Every finite tropical convex hull `tropFinConvHull v` is tropically convex. -/
theorem isTropConvex_tropFinConvHull {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) : IsTropConvex (tropFinConvHull v) := by
  intro u' v' ⟨a, wa, hwa, hu_eq⟩ hv x y
  obtain ⟨b, hv_eq⟩ := (mem_tropFinConvHull_iff_of_reps hwa).mp hv
  obtain ⟨ca, hca⟩ := mk_eq_mk_iff.mp hu_eq; obtain ⟨cb, hcb⟩ := mk_eq_mk_iff.mp hv_eq
  refine ⟨fun l ↦ max (x + ca + a l) (y + cb + b l), wa, hwa, ?_⟩
  rw [tropLinearCombo_def]; congr 1; funext i
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun l _ ↦ ?_)
  · rw [MaxTropical.vecAdd_apply, MaxTropical.vecSmul_apply, MaxTropical.vecSmul_apply, max_le_iff]
    constructor
    · obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun m ↦ a m + wa m i)
      exact (show x + u' i ≤ max (x + ca + a l) (y + cb + b l) + wa l i by
        linarith [hca i, hl, le_max_left (x + ca + a l) (y + cb + b l)]).trans
        (Finset.le_sup' (fun m ↦ max (x + ca + a m) (y + cb + b m) + wa m i) (Finset.mem_univ l))
    · obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun m ↦ b m + wa m i)
      exact (show y + v' i ≤ max (x + ca + a l) (y + cb + b l) + wa l i by
        linarith [hcb i, hl, le_max_right (x + ca + a l) (y + cb + b l)]).trans
        (Finset.le_sup' (fun m ↦ max (x + ca + a m) (y + cb + b m) + wa m i) (Finset.mem_univ l))
  · rw [MaxTropical.vecAdd_apply, MaxTropical.vecSmul_apply, MaxTropical.vecSmul_apply,
      ← max_add_add_right]
    exact max_le
      (by linarith [hca i, Finset.le_sup' (fun m ↦ a m + wa m i) (Finset.mem_univ l),
        le_max_left (x + u' i) (y + v' i)])
      (by linarith [hcb i, Finset.le_sup' (fun m ↦ b m + wa m i) (Finset.mem_univ l),
        le_max_right (x + u' i) (y + v' i)])

/-- Any finite tropical linear combination of lifts in a tropically convex set stays inside. -/
theorem tropLinearCombo_mem_of_isTropConvex {κ : Type*} [Fintype κ] [Nonempty κ]
    {S : Set (TropicalProjectiveTorus ι)} (hS : IsTropConvex S)
    {w : κ → ι → ℝ} (hw : ∀ l : κ, mk (w l) ∈ S) (a : κ → ℝ) :
    tropLinearCombo a w ∈ S := by
  have hind : ∀ s : Finset κ, ∀ hs : s.Nonempty,
      mk (fun i ↦ s.sup' hs (fun l ↦ a l + w l i)) ∈ S := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton k => simpa using (mk_const_add (a k) (w k)).symm ▸ hw k
    | cons k t hkt ht ih =>
      have hvec : (fun i ↦ (Finset.cons k t hkt).sup' (Finset.cons_nonempty hkt)
          (fun l ↦ a l + w l i)) = MaxTropical.vecAdd (MaxTropical.vecSmul (a k) (w k))
            (MaxTropical.vecSmul 0 (fun i ↦ t.sup' ht (fun l ↦ a l + w l i))) := by
        funext i; rw [Finset.sup'_cons ht]; simp
      rw [hvec]; exact hS (hw k) ih (a k) 0
  exact hind Finset.univ Finset.univ_nonempty

theorem tropFinConvHull_subset_tropConvHull {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) :
    tropFinConvHull v ⊆ tropConvHull (Set.range v) := by
  rintro x ⟨a, w, hw, rfl⟩
  exact tropLinearCombo_mem_of_isTropConvex (isTropConvex_tropConvHull (Set.range v))
    (fun l ↦ (hw l).symm ▸ subset_tropConvHull _ ⟨l, rfl⟩) a

/-- The *tropical line segment* between `u` and `v` in `TropicalProjectiveTorus ι`. -/
def tropSegment (u v : TropicalProjectiveTorus ι) : Set (TropicalProjectiveTorus ι) :=
  tropFinConvHull ![u, v]

theorem tropSegment_def (u v : TropicalProjectiveTorus ι) :
    tropSegment u v = tropFinConvHull ![u, v] := by rfl

/-- Membership characterization of `tropSegment u v` for any chosen lifts `u', v'` of `u, v`. -/
theorem mem_tropSegment_iff_of_reps {u v : TropicalProjectiveTorus ι} {u' v' : ι → ℝ}
    (hu : mk u' = u) (hv : mk v' = v) {x : TropicalProjectiveTorus ι} :
    x ∈ tropSegment u v ↔
      ∃ a b : ℝ,
        x = mk (MaxTropical.vecAdd (MaxTropical.vecSmul a u') (MaxTropical.vecSmul b v')) := by
  have hw : ∀ l : Fin 2, mk (![u', v'] l) = ![u, v] l := fun l ↦ by fin_cases l <;> assumption
  rw [tropSegment_def, mem_tropFinConvHull_iff_of_reps hw]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, c 1, ?_⟩, fun ⟨a, b, hab⟩ ↦ ⟨![a, b], ?_⟩⟩
  · rw [hc, tropLinearCombo_def]; congr 1
  · rw [hab, tropLinearCombo_def]; congr 1

theorem isTropConvex_tropSegment (u v : TropicalProjectiveTorus ι) :
    IsTropConvex (tropSegment u v) := isTropConvex_tropFinConvHull ![u, v]

theorem tropSegment_comm (u v : TropicalProjectiveTorus ι) :
    tropSegment u v = tropSegment v u := by
  obtain ⟨u', rfl⟩ := exists_mk u; obtain ⟨v', rfl⟩ := exists_mk v; ext x
  rw [mem_tropSegment_iff_of_reps rfl rfl, mem_tropSegment_iff_of_reps rfl rfl]
  constructor <;> rintro ⟨a, b, rfl⟩ <;> exact ⟨b, a, by rw [MaxTropical.vecAdd_comm]⟩

/-- Segment characterization of tropical convexity. -/
theorem isTropConvex_iff_tropSegment_subset (S : Set (TropicalProjectiveTorus ι)) :
    IsTropConvex S ↔
      ∀ ⦃u v : TropicalProjectiveTorus ι⦄, u ∈ S → v ∈ S → tropSegment u v ⊆ S := by
  refine ⟨fun hS u v hu hv x hx ↦ ?_,
    fun h u' v' hu' hv' x y ↦ h hu' hv' ((mem_tropSegment_iff_of_reps rfl rfl).mpr ⟨x, y, rfl⟩)⟩
  obtain ⟨u', rfl⟩ := exists_mk u; obtain ⟨v', rfl⟩ := exists_mk v
  obtain ⟨a, b, rfl⟩ := (mem_tropSegment_iff_of_reps rfl rfl).mp hx; exact hS hu hv a b

end General

section FiniteHull

variable {ι : Type*} [Finite ι] [Nonempty ι]

/-- Each generator `v l` lies in `tropFinConvHull v`. -/
theorem apply_mem_tropFinConvHull {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) (l₀ : κ) : v l₀ ∈ tropFinConvHull v := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let w : κ → ι → ℝ := fun l ↦ repAt (Classical.arbitrary ι) (v l)
  rw [mem_tropFinConvHull_iff_of_reps (w := w) (fun l ↦ mk_repAt _ (v l))]
  let a : κ → ℝ := fun l ↦
    if l = l₀ then 0 else Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w l₀ i - w l i)
  refine ⟨a, ?_⟩
  rw [← mk_repAt (Classical.arbitrary ι) (v l₀), tropLinearCombo_def]; congr 1; funext i
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun l _ ↦ ?_)
  · have h0 : w l₀ i = a l₀ + w l₀ i := by simp [a]
    change w l₀ i ≤ _; rw [h0]; exact Finset.le_sup' (fun l ↦ a l + w l i) (Finset.mem_univ l₀)
  · by_cases hl : l = l₀
    · subst hl; simp [a, w]
    · have hle : a l ≤ w l₀ i - w l i := by
        simp only [a, hl, ↓reduceIte]
        exact Finset.inf'_le (fun j ↦ w l₀ j - w l j) (Finset.mem_univ i)
      change a l + w l i ≤ w l₀ i; linarith

/-- For finite nonempty `κ`, `tropConvHull (Set.range v)` coincides with `tropFinConvHull v`. -/
theorem tropConvHull_range_eq_tropFinConvHull {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) :
    tropConvHull (Set.range v) = tropFinConvHull v :=
  Set.Subset.antisymm
    (tropConvHull_min (by rintro _ ⟨l, rfl⟩; exact apply_mem_tropFinConvHull v l)
      (isTropConvex_tropFinConvHull v))
    (tropFinConvHull_subset_tropConvHull v)

theorem left_mem_tropSegment (u v : TropicalProjectiveTorus ι) : u ∈ tropSegment u v :=
  apply_mem_tropFinConvHull ![u, v] 0

theorem right_mem_tropSegment (u v : TropicalProjectiveTorus ι) : v ∈ tropSegment u v :=
  apply_mem_tropFinConvHull ![u, v] 1

@[simp] theorem tropSegment_self (u : TropicalProjectiveTorus ι) : tropSegment u u = {u} := by
  ext x; refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ left_mem_tropSegment u u⟩
  obtain ⟨u', rfl⟩ := exists_mk u
  obtain ⟨a, b, rfl⟩ := (mem_tropSegment_iff_of_reps rfl rfl).mp hx
  refine mk_eq_mk_iff.mpr ⟨max a b, fun i ↦ ?_⟩
  simp only [MaxTropical.vecAdd_apply, MaxTropical.vecSmul_apply, max_add_add_right]; ring

end FiniteHull

/-! ### Maclagan–Sturmfels Nearest-Point Tropical Projection -/

section FiniteDimConvexity

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma tropProj_wellDefined {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) {x₁ x₂ : ι → ℝ}
    (hx : (Submodule.span ℝ {(1 : ι → ℝ)}).quotientRel x₁ x₂) :
    tropLinearCombo (fun l ↦ Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ x₁ i - repAt (Classical.arbitrary ι) (v l) i))
        (fun l ↦ repAt (Classical.arbitrary ι) (v l)) =
      tropLinearCombo (fun l ↦ Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ x₂ i - repAt (Classical.arbitrary ι) (v l) i))
        (fun l ↦ repAt (Classical.arbitrary ι) (v l)) := by
  obtain ⟨c, hc⟩ := mk_eq_mk_iff.mp (congrArg ofQuot (Quotient.sound hx))
  let i₀ := Classical.arbitrary ι
  have hshift :
      (fun l ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x₁ i - repAt i₀ (v l) i)) =
        fun l ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x₂ i - repAt i₀ (v l) i) + c := by
    funext l
    rw [show (fun i ↦ x₁ i - repAt i₀ (v l) i) = fun i ↦ (x₂ i - repAt i₀ (v l) i) + c from
      funext fun i ↦ by rw [hc i]; ring, inf'_add_const]
  rw [hshift]; exact tropLinearCombo_add_const _ c _

/-- The Maclagan–Sturmfels nearest-point tropical projection onto `tropFinConvHull v`: for
`x = [x']` and `v l = [w l]`, `tropProj v x = ⨁_l λ_l ⊙ [w l]` with
`λ_l = min_i (x'_i - w_{l,i})`. -/
noncomputable def tropProj {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) (x : TropicalProjectiveTorus ι) :
    TropicalProjectiveTorus ι :=
  Quotient.lift
    (fun x' : ι → ℝ ↦ tropLinearCombo
      (fun l ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ x' i - repAt (Classical.arbitrary ι) (v l) i))
      (fun l ↦ repAt (Classical.arbitrary ι) (v l)))
    (fun _ _ hx ↦ tropProj_wellDefined v hx) x.toQuotient

/-- Representative-independent formula for `tropProj v (mk x')` using any lifts `w l` of `v l`. -/
theorem tropProj_eq_tropLinearCombo_of_reps {κ : Type*} [Fintype κ] [Nonempty κ]
    {v : κ → TropicalProjectiveTorus ι} {w : κ → ι → ℝ} (hw : ∀ l : κ, mk (w l) = v l)
    (x' : ι → ℝ) :
    tropProj v (mk x') =
      tropLinearCombo
        (fun l ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x' i - w l i)) w := by
  let i₀ := Classical.arbitrary ι
  choose c hc using fun l : κ ↦ mk_eq_mk_iff.mp ((mk_repAt i₀ (v l)).trans (hw l).symm)
  change tropLinearCombo
      (fun l ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x' i - repAt i₀ (v l) i))
      (fun l ↦ repAt i₀ (v l)) = _
  rw [tropLinearCombo_congr_shift _ c hc]; congr 1; funext l
  rw [show (fun i ↦ x' i - repAt i₀ (v l) i) = fun i ↦ (x' i - w l i) + (-c l) from
    funext fun i ↦ by rw [hc l i]; ring, inf'_add_const]; ring

@[simp] theorem tropProj_mk {κ : Type*} [Fintype κ] [Nonempty κ] (w : κ → ι → ℝ) (x' : ι → ℝ) :
    tropProj (fun l ↦ mk (w l)) (mk x') =
      tropLinearCombo (fun l ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x' i - w l i)) w :=
  tropProj_eq_tropLinearCombo_of_reps (fun _ ↦ rfl) x'

theorem tropProj_def {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) (x' : ι → ℝ) (i₀ : ι) :
    tropProj v (mk x') =
      tropLinearCombo
        (fun l ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x' i - repAt i₀ (v l) i))
        (fun l ↦ repAt i₀ (v l)) :=
  tropProj_eq_tropLinearCombo_of_reps (fun l ↦ mk_repAt i₀ (v l)) x'

/-- The tropical projection `tropProj v x` always lies in `tropFinConvHull v`. -/
theorem tropProj_mem_tropFinConvHull {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) (x : TropicalProjectiveTorus ι) :
    tropProj v x ∈ tropFinConvHull v := by
  obtain ⟨x', rfl⟩ := exists_mk x; obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [mem_tropFinConvHull_iff_repAt i₀]; exact ⟨_, tropProj_def v x' i₀⟩

/-- Nearest-point optimality: `tropDist x (tropProj v x) ≤ tropDist x y` for all
`y ∈ tropFinConvHull v`. -/
theorem tropDist_tropProj_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) (x : TropicalProjectiveTorus ι)
    {y : TropicalProjectiveTorus ι} (hy : y ∈ tropFinConvHull v) :
    tropDist x (tropProj v x) ≤ tropDist x y := by
  obtain ⟨x', rfl⟩ := exists_mk x; obtain ⟨i₀⟩ := ‹Nonempty ι›
  let w : κ → ι → ℝ := fun l ↦ repAt i₀ (v l)
  have hw : ∀ l, mk (w l) = v l := fun l ↦ mk_repAt i₀ (v l)
  obtain ⟨a, rfl⟩ := (mem_tropFinConvHull_iff_of_reps hw).mp hy
  let lam : κ → ℝ := fun l ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x' i - w l i)
  let p' : ι → ℝ := fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ lam l + w l i)
  let y' : ι → ℝ := fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ a l + w l i)
  have hmin_p : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x' i - p' i) = 0 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ sub_nonneg.mpr <| Finset.sup'_le _ _
      fun l _ ↦ by linarith [Finset.inf'_le (fun j ↦ x' j - w l j) (Finset.mem_univ i)])
    obtain ⟨l₀⟩ := ‹Nonempty κ›
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ x' i - w l₀ i)
    exact (Finset.inf'_le (fun i ↦ x' i - p' i) (Finset.mem_univ j₀)).trans (by
      change x' j₀ - p' j₀ ≤ 0
      linarith [Finset.le_sup' (fun l ↦ lam l + w l j₀) (Finset.mem_univ l₀),
        show lam l₀ = x' j₀ - w l₀ j₀ from hj₀])
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x' i - y' i)
  have hy_le_p : ∀ i : ι, y' i + m ≤ p' i := fun i ↦ by
    change (Finset.univ.sup' Finset.univ_nonempty fun l ↦ a l + w l i) + m ≤ p' i
    rw [← sup'_add_const]
    exact Finset.sup'_mono_fun fun l _ ↦ by
      have ha_le : a l + m ≤ lam l := Finset.le_inf' _ _ fun j _ ↦ by
        linarith [Finset.le_sup' (fun k ↦ a k + w k j) (Finset.mem_univ l),
          Finset.inf'_le (fun r ↦ x' r - y' r) (Finset.mem_univ j)]
      linarith
  rw [tropProj_eq_tropLinearCombo_of_reps hw x', show tropLinearCombo lam w = mk p' from rfl,
    show tropLinearCombo a w = mk y' from rfl, tropDist_mk, tropDist_mk, hmin_p, sub_zero]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  linarith [Finset.le_sup' (fun j ↦ x' j - y' j) (Finset.mem_univ i), hy_le_p i]

/-- Fixed-point characterization: `tropProj v x = x ↔ x ∈ tropFinConvHull v`. -/
@[simp] theorem tropProj_eq_self_iff {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) {x : TropicalProjectiveTorus ι} :
    tropProj v x = x ↔ x ∈ tropFinConvHull v := by
  refine ⟨fun h ↦ h ▸ tropProj_mem_tropFinConvHull v x, fun hx ↦ ?_⟩
  have hle := tropDist_tropProj_le v x hx; rw [tropDist_self] at hle
  exact (eq_of_tropDist_eq_zero (le_antisymm hle (tropDist_nonneg _ _))).symm

/-- Idempotence of the tropical projection `tropProj v`. -/
@[simp] theorem tropProj_idempotent {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) (x : TropicalProjectiveTorus ι) :
    tropProj v (tropProj v x) = tropProj v x :=
  (tropProj_eq_self_iff v).mpr (tropProj_mem_tropFinConvHull v x)

/-- Non-expansiveness (`1`-Lipschitz property) of `tropProj v`. -/
theorem tropDist_tropProj_le_tropDist {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) (x y : TropicalProjectiveTorus ι) :
    tropDist (tropProj v x) (tropProj v y) ≤ tropDist x y := by
  obtain ⟨x', rfl⟩ := exists_mk x; obtain ⟨y', rfl⟩ := exists_mk y; obtain ⟨i₀⟩ := ‹Nonempty ι›
  let w : κ → ι → ℝ := fun l ↦ repAt i₀ (v l)
  have hw : ∀ l, mk (w l) = v l := fun l ↦ mk_repAt i₀ (v l)
  let lx : κ → ℝ := fun l ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ x' i - w l i)
  let ly : κ → ℝ := fun l ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ y' i - w l i)
  rw [tropProj_eq_tropLinearCombo_of_reps hw x', tropProj_eq_tropLinearCombo_of_reps hw y',
    tropLinearCombo_def, tropLinearCombo_def, tropDist_mk, tropDist_mk]
  refine sub_le_sub (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.le_inf' _ _ fun i _ ↦ ?_)
  · obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ lx k + w k i)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun r ↦ y' r - w l r)
    linarith [hl, hj, Finset.le_sup' (fun k ↦ ly k + w k i) (Finset.mem_univ l),
      Finset.inf'_le (fun r ↦ x' r - w l r) (Finset.mem_univ j),
      Finset.le_sup' (fun r ↦ x' r - y' r) (Finset.mem_univ j)]
  · obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ ly k + w k i)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun r ↦ x' r - w l r)
    linarith [hl, hj, Finset.le_sup' (fun k ↦ lx k + w k i) (Finset.mem_univ l),
      Finset.inf'_le (fun r ↦ y' r - w l r) (Finset.mem_univ j),
      Finset.inf'_le (fun r ↦ x' r - y' r) (Finset.mem_univ j)]

/-- `tropProj v` is `1`-Lipschitz for the generalized Hilbert metric. -/
theorem lipschitzWith_tropProj {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropicalProjectiveTorus ι) : LipschitzWith 1 (tropProj v) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y; simpa [tropDist_eq_dist] using tropDist_tropProj_le_tropDist v x y

end FiniteDimConvexity

end TropicalConvexity

/-! ### Tropical Line Segment Parameterization and Isometric Geodesics -/

section SegmentParameterization

variable {ι : Type*}

/-- Parameterizing map of the tropical line segment between lifts `u, v : ι → ℝ`. -/
noncomputable def tropSegmentRepParam (u v : ι → ℝ) (ℓ : ℝ) : TropicalProjectiveTorus ι :=
  mk (fun i ↦ max (ℓ + u i) (v i))

theorem tropSegmentRepParam_def (u v : ι → ℝ) (ℓ : ℝ) :
    tropSegmentRepParam u v ℓ = mk (fun i ↦ max (ℓ + u i) (v i)) := by rfl

/-- Normalized parameterizing map of the tropical line segment between `p` and `q` via
`repAt i₀`. -/
noncomputable def tropSegmentParam (i₀ : ι) (p q : TropicalProjectiveTorus ι) (ℓ : ℝ) :
    TropicalProjectiveTorus ι := tropSegmentRepParam (repAt i₀ p) (repAt i₀ q) ℓ

theorem tropSegmentParam_def (i₀ : ι) (p q : TropicalProjectiveTorus ι) (ℓ : ℝ) :
    tropSegmentParam i₀ p q ℓ = tropSegmentRepParam (repAt i₀ p) (repAt i₀ q) ℓ := by rfl

theorem tropSegmentRepParam_mem_tropSegment (u v : ι → ℝ) (ℓ : ℝ) :
    tropSegmentRepParam u v ℓ ∈ tropSegment (mk u) (mk v) :=
  (mem_tropSegment_iff_of_reps rfl rfl).mpr ⟨ℓ, 0, by
    simp [tropSegmentRepParam_def, MaxTropical.vecAdd_def, MaxTropical.vecSmul_def]⟩

theorem tropSegmentParam_mem_tropSegment (i₀ : ι) (p q : TropicalProjectiveTorus ι) (ℓ : ℝ) :
    tropSegmentParam i₀ p q ℓ ∈ tropSegment p q := by
  rw [tropSegmentParam_def, ← mk_repAt i₀ p, ← mk_repAt i₀ q]
  simpa only [mk_repAt] using tropSegmentRepParam_mem_tropSegment (repAt i₀ p) (repAt i₀ q) ℓ

section MetricSegment

variable [Fintype ι] [Nonempty ι]

/-- Below `inf_i (v i - u i)`, `tropSegmentRepParam u v ℓ` equals `mk v`. -/
theorem tropSegmentRepParam_eq_mk_right_of_le (u v : ι → ℝ) {ℓ : ℝ}
    (hℓ : ℓ ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i - u i)) :
    tropSegmentRepParam u v ℓ = mk v := by
  rw [tropSegmentRepParam_def]; congr 1; funext i
  exact max_eq_right
    (by linarith [hℓ.trans (Finset.inf'_le (fun j ↦ v j - u j) (Finset.mem_univ i))])

/-- Above `sup_i (v i - u i)`, `tropSegmentRepParam u v ℓ` equals `mk u`. -/
theorem tropSegmentRepParam_eq_mk_left_of_ge (u v : ι → ℝ) {ℓ : ℝ}
    (hℓ : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - u i) ≤ ℓ) :
    tropSegmentRepParam u v ℓ = mk u := by
  rw [tropSegmentRepParam_def]
  rw [show (fun i ↦ max (ℓ + u i) (v i)) = fun i ↦ ℓ + u i from funext fun i ↦
    max_eq_left (by linarith [(Finset.le_sup' (fun j ↦ v j - u j) (Finset.mem_univ i)).trans hℓ])]
  exact mk_const_add ℓ u

private lemma tropDist_tropSegmentRepParam_le {u v : ι → ℝ} {ℓ₁ ℓ₂ : ℝ} (h₁₂ : ℓ₁ ≤ ℓ₂)
    (hm : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i - u i) ≤ ℓ₁)
    (hM : ℓ₂ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - u i)) :
    tropDist (tropSegmentRepParam u v ℓ₁) (tropSegmentRepParam u v ℓ₂) = ℓ₂ - ℓ₁ := by
  rw [tropDist_comm, tropSegmentRepParam_def, tropSegmentRepParam_def, tropDist_mk]
  have hbound : ∀ i : ι, 0 ≤ max (ℓ₂ + u i) (v i) - max (ℓ₁ + u i) (v i) ∧
      max (ℓ₂ + u i) (v i) - max (ℓ₁ + u i) (v i) ≤ ℓ₂ - ℓ₁ := fun i ↦ by
    have hle1 : max (ℓ₁ + u i) (v i) ≤ max (ℓ₂ + u i) (v i) := max_le_max (by linarith) le_rfl
    have hle2 : max (ℓ₂ + u i) (v i) ≤ (ℓ₂ - ℓ₁) + max (ℓ₁ + u i) (v i) :=
      max_le (by linarith [le_max_left (ℓ₁ + u i) (v i)])
        (by linarith [le_max_right (ℓ₁ + u i) (v i)])
    exact ⟨by linarith, by linarith⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ max (ℓ₂ + u i) (v i) - max (ℓ₁ + u i) (v i)) = ℓ₂ - ℓ₁ := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hbound i).2) ?_
    obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ v i - u i)
    exact (by rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring :
        max (ℓ₂ + u iMin) (v iMin) - max (ℓ₁ + u iMin) (v iMin) = ℓ₂ - ℓ₁) ▸
      Finset.le_sup' (fun i ↦ max (ℓ₂ + u i) (v i) - max (ℓ₁ + u i) (v i)) (Finset.mem_univ iMin)
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ max (ℓ₂ + u i) (v i) - max (ℓ₁ + u i) (v i)) = 0 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ (hbound i).1)
    obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ v i - u i)
    exact (by rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self] :
        max (ℓ₂ + u iMax) (v iMax) - max (ℓ₁ + u iMax) (v iMax) = 0) ▸
      Finset.inf'_le (fun i ↦ max (ℓ₂ + u i) (v i) - max (ℓ₁ + u i) (v i)) (Finset.mem_univ iMax)
  rw [hsup, hinf, sub_zero]

/-- Isometric geodesic property of `tropSegmentRepParam u v` on
`[inf_i (v i - u i), sup_i (v i - u i)]`. -/
theorem tropDist_tropSegmentRepParam_eq (u v : ι → ℝ) {ℓ₁ ℓ₂ : ℝ}
    (h₁ : ℓ₁ ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i - u i))
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - u i)))
    (h₂ : ℓ₂ ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i - u i))
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - u i))) :
    tropDist (tropSegmentRepParam u v ℓ₁) (tropSegmentRepParam u v ℓ₂) = |ℓ₂ - ℓ₁| := by
  rcases le_total ℓ₁ ℓ₂ with h₁₂ | h₂₁
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁₂)]; exact tropDist_tropSegmentRepParam_le h₁₂ h₁.1 h₂.2
  · rw [abs_of_nonpos (sub_nonpos.mpr h₂₁), neg_sub, tropDist_comm]
    exact tropDist_tropSegmentRepParam_le h₂₁ h₂.1 h₁.2

/-- Distance from `mk v` along `tropSegmentRepParam u v`. -/
theorem tropDist_mk_right_tropSegmentRepParam (u v : ι → ℝ) {ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i - u i))
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - u i))) :
    tropDist (mk v) (tropSegmentRepParam u v ℓ) =
      ℓ - Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i - u i) := by
  let m := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i - u i)
  rw [← tropSegmentRepParam_eq_mk_right_of_le u v (le_refl m),
    tropDist_tropSegmentRepParam_eq u v ⟨le_rfl, hℓ.1.trans hℓ.2⟩ hℓ,
    abs_of_nonneg (sub_nonneg.mpr hℓ.1)]

/-- Distance from `mk u` along `tropSegmentRepParam u v`. -/
theorem tropDist_mk_left_tropSegmentRepParam (u v : ι → ℝ) {ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i - u i))
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - u i))) :
    tropDist (mk u) (tropSegmentRepParam u v ℓ) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - u i) - ℓ := by
  let M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - u i)
  rw [← tropSegmentRepParam_eq_mk_left_of_ge u v (le_refl M),
    tropDist_tropSegmentRepParam_eq u v ⟨hℓ.1.trans hℓ.2, le_rfl⟩ hℓ,
    abs_of_nonpos (sub_nonpos.mpr hℓ.2), neg_sub]

/-- Injectivity of `tropSegmentRepParam u v` on `[inf_i (v i - u i), sup_i (v i - u i)]`. -/
theorem injOn_tropSegmentRepParam (u v : ι → ℝ) :
    Set.InjOn (tropSegmentRepParam u v)
      (Set.Icc (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i - u i))
        (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - u i))) := by
  intro ℓ₁ h₁ ℓ₂ h₂ heq
  have hd : tropDist (tropSegmentRepParam u v ℓ₁) (tropSegmentRepParam u v ℓ₂) = 0 := by
    rw [heq, tropDist_self]
  rw [tropDist_tropSegmentRepParam_eq u v h₁ h₂, abs_eq_zero, sub_eq_zero] at hd; exact hd.symm

/-- Surjectivity: the image of `[inf_i (v i - u i), sup_i (v i - u i)]` under
`tropSegmentRepParam u v` is `tropSegment (mk u) (mk v)`. -/
theorem image_tropSegmentRepParam (u v : ι → ℝ) :
    tropSegmentRepParam u v ''
        Set.Icc (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i - u i))
          (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - u i)) =
      tropSegment (mk u) (mk v) := by
  let m := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i - u i)
  let M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - u i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmM : m ≤ M := (Finset.inf'_le (fun i ↦ v i - u i) (Finset.mem_univ i₀)).trans
    (Finset.le_sup' (fun i ↦ v i - u i) (Finset.mem_univ i₀))
  ext x; refine ⟨fun ⟨ℓ, _, h⟩ ↦ h ▸ tropSegmentRepParam_mem_tropSegment u v ℓ, fun hx ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := (mem_tropSegment_iff_of_reps rfl rfl).mp hx
  have hshift : mk (MaxTropical.vecAdd (MaxTropical.vecSmul a u) (MaxTropical.vecSmul b v)) =
      tropSegmentRepParam u v (a - b) := by
    rw [tropSegmentRepParam_def, ← mk_add_const _ (-b)]; congr 1; funext i
    rw [MaxTropical.vecAdd_apply, MaxTropical.vecSmul_apply, MaxTropical.vecSmul_apply,
      ← max_add_add_right]; congr 1 <;> ring
  rw [hshift]
  rcases le_total (a - b) m with hm | hm
  · exact ⟨m, ⟨le_rfl, hmM⟩, (tropSegmentRepParam_eq_mk_right_of_le u v (le_refl m)).trans
      (tropSegmentRepParam_eq_mk_right_of_le u v hm).symm⟩
  · rcases le_total (a - b) M with hM | hM
    · exact ⟨a - b, ⟨hm, hM⟩, rfl⟩
    · exact ⟨M, ⟨hmM, le_rfl⟩, (tropSegmentRepParam_eq_mk_left_of_ge u v (le_refl M)).trans
        (tropSegmentRepParam_eq_mk_left_of_ge u v hM).symm⟩

/-- Bijectivity of `tropSegmentRepParam u v` from `[inf_i (v i - u i), sup_i (v i - u i)]` onto
`tropSegment (mk u) (mk v)`. -/
theorem bijOn_tropSegmentRepParam (u v : ι → ℝ) :
    Set.BijOn (tropSegmentRepParam u v)
      (Set.Icc (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ v i - u i))
        (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i - u i)))
      (tropSegment (mk u) (mk v)) :=
  ⟨fun _ h ↦ (image_tropSegmentRepParam u v) ▸ ⟨_, h, rfl⟩,
    injOn_tropSegmentRepParam u v, fun _ hx ↦ (image_tropSegmentRepParam u v) ▸ hx⟩

/-- Isometric geodesic property of the normalized parameterization `tropSegmentParam i₀ p q`. -/
theorem tropDist_tropSegmentParam_eq (i₀ : ι) (p q : TropicalProjectiveTorus ι) {ℓ₁ ℓ₂ : ℝ}
    (h₁ : ℓ₁ ∈ Set.Icc
      (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ repAt i₀ q i - repAt i₀ p i))
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ repAt i₀ q i - repAt i₀ p i)))
    (h₂ : ℓ₂ ∈ Set.Icc
      (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ repAt i₀ q i - repAt i₀ p i))
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ repAt i₀ q i - repAt i₀ p i))) :
    tropDist (tropSegmentParam i₀ p q ℓ₁) (tropSegmentParam i₀ p q ℓ₂) = |ℓ₂ - ℓ₁| :=
  tropDist_tropSegmentRepParam_eq (repAt i₀ p) (repAt i₀ q) h₁ h₂

/-- Bijectivity of `tropSegmentParam i₀ p q` onto `tropSegment p q`. -/
theorem bijOn_tropSegmentParam (i₀ : ι) (p q : TropicalProjectiveTorus ι) :
    Set.BijOn (tropSegmentParam i₀ p q)
      (Set.Icc
        (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ repAt i₀ q i - repAt i₀ p i))
        (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ repAt i₀ q i - repAt i₀ p i)))
      (tropSegment p q) := by
  have h := bijOn_tropSegmentRepParam (repAt i₀ p) (repAt i₀ q); rwa [mk_repAt, mk_repAt] at h

end MetricSegment

end SegmentParameterization

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 3` -/

section Witnesses

private lemma fin3_sup'_eq (f : Fin 3 → ℝ) (a : ℝ) (hle : ∀ i, f i ≤ a) (heq : ∃ i, f i = a) :
    Finset.univ.sup' Finset.univ_nonempty f = a :=
  let ⟨i, hi⟩ := heq
  le_antisymm (Finset.sup'_le _ _ fun j _ ↦ hle j) (hi ▸ Finset.le_sup' f (Finset.mem_univ i))

private lemma fin3_inf'_eq (f : Fin 3 → ℝ) (a : ℝ) (hle : ∀ i, a ≤ f i) (heq : ∃ i, f i = a) :
    Finset.univ.inf' Finset.univ_nonempty f = a :=
  let ⟨i, hi⟩ := heq
  le_antisymm (hi ▸ Finset.inf'_le f (Finset.mem_univ i)) (Finset.le_inf' _ _ fun j _ ↦ hle j)

private lemma fin2_sup'_eq (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (Finset.sup'_le _ _ fun l _ ↦ by
      fin_cases l <;> [exact le_max_left _ _; exact le_max_right _ _])
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

private lemma fin3_proj_seg_eq (x : Fin 3 → ℝ) (l0 l1 c : ℝ)
    (hl0 : ∀ i, l0 ≤ x i - ![0, 1, 0] i) (hl0e : ∃ i, x i - ![0, 1, 0] i = l0)
    (hl1 : ∀ i, l1 ≤ x i - ![0, 0, 1] i) (hl1e : ∃ i, x i - ![0, 0, 1] i = l1)
    (hc : ∀ i : Fin 3, max (l0 + ![0, 1, 0] i) (l1 + ![0, 0, 1] i) = ![0, 1, 1] i + c) :
    tropProj ![mk ![0, 1, 0], mk ![0, 0, 1]] (mk x) = mk ![0, 1, 1] := by
  let w : Fin 2 → Fin 3 → ℝ := ![ ![0, 1, 0], ![0, 0, 1] ]
  have hw : ∀ l : Fin 2, mk (w l) = ![mk ![0, 1, 0], mk ![0, 0, 1]] l :=
    fun l ↦ by fin_cases l <;> rfl
  rw [tropProj_eq_tropLinearCombo_of_reps hw x, tropLinearCombo_def]
  refine mk_eq_mk_iff.mpr ⟨c, fun i ↦ ?_⟩; rw [fin2_sup'_eq]
  change max
    (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ x j - ![0, 1, 0] j) + ![0, 1, 0] i)
    (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ x j - ![0, 0, 1] j) + ![0, 0, 1] i) = _
  rw [fin3_inf'_eq _ l0 hl0 hl0e, fin3_inf'_eq _ l1 hl1 hl1e]; exact hc i

/-- Concrete `Fin 3` generalized Hilbert distance: `tropDist [0, 1, 0] [0, 0, 1] = 2`. -/
theorem fin3_tropDist_witness : tropDist (mk ![0, 1, 0]) (mk ![0, 0, 1]) = 2 := by
  rw [tropDist_mk, fin3_sup'_eq _ 1 (fun i ↦ by fin_cases i <;> norm_num) ⟨1, by norm_num⟩,
    fin3_inf'_eq _ (-1) (fun i ↦ by fin_cases i <;> norm_num) ⟨2, by norm_num⟩]; norm_num

/-- Concrete `Fin 3` nearest-point projection onto the segment between `[0, 1, 0]` and
`[0, 0, 1]`. -/
theorem fin3_tropProj_witness :
    tropProj ![mk ![0, 1, 0], mk ![0, 0, 1]] (mk ![1, 0, 0]) = mk ![0, 1, 1] ∧
      tropDist (mk ![1, 0, 0])
        (tropProj ![mk ![0, 1, 0], mk ![0, 0, 1]] (mk ![1, 0, 0])) = 2 := by
  have hproj : tropProj ![mk ![0, 1, 0], mk ![0, 0, 1]] (mk ![1, 0, 0]) = mk ![0, 1, 1] :=
    fin3_proj_seg_eq ![1, 0, 0] (-1) (-1) (-1)
      (fun i ↦ by fin_cases i <;> norm_num) ⟨1, by norm_num⟩
      (fun i ↦ by fin_cases i <;> norm_num) ⟨2, by norm_num⟩
      (fun i ↦ by fin_cases i <;> norm_num)
  refine ⟨hproj, ?_⟩
  rw [hproj, tropDist_mk, fin3_sup'_eq _ 1 (fun i ↦ by fin_cases i <;> norm_num) ⟨0, by norm_num⟩,
    fin3_inf'_eq _ (-1) (fun i ↦ by fin_cases i <;> norm_num) ⟨1, by norm_num⟩]; norm_num

/-- Separation witness: a tropically convex set in `TropicalProjectiveTorus (Fin 3)` need not be
classically convex. -/
theorem exists_isTropConvex_not_convex :
    ∃ S : Set (TropicalProjectiveTorus (Fin 3)), IsTropConvex S ∧ ¬ Convex ℝ S := by
  let p : TropicalProjectiveTorus (Fin 3) := mk ![0, 1, 0]
  let q : TropicalProjectiveTorus (Fin 3) := mk ![0, 0, 1]
  refine ⟨tropSegment p q, isTropConvex_tropSegment p q, fun hconv ↦ ?_⟩
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ tropSegment p q :=
    hconv (left_mem_tropSegment p q) (right_mem_tropSegment p q)
      (by norm_num) (by norm_num) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = mk ![0, 1 / 2, 1 / 2] := by
    dsimp only [p, q]; rw [← map_smul, ← map_smul, ← map_add]
    congr 1; funext i; fin_cases i <;> norm_num
  rw [hmid_eq, tropSegment_def, ← tropProj_eq_self_iff] at hmid
  have hproj :
      tropProj ![mk ![0, 1, 0], mk ![0, 0, 1]] (mk ![0, 1 / 2, 1 / 2]) = mk ![0, 1, 1] :=
    fin3_proj_seg_eq ![0, 1 / 2, 1 / 2] (-1 / 2) (-1 / 2) (-1 / 2)
      (fun i ↦ by fin_cases i <;> norm_num) ⟨1, by norm_num⟩
      (fun i ↦ by fin_cases i <;> norm_num) ⟨2, by norm_num⟩
      (fun i ↦ by fin_cases i <;> norm_num)
  rw [show ![p, q] = ![mk ![0, 1, 0], mk ![0, 0, 1]] from rfl, hproj] at hmid
  have h1 := congrFun (congrArg (equivCoordDiff 0) hmid) ⟨1, by decide⟩
  simp only [equivCoordDiff_apply] at h1; norm_num at h1

/-- Separation witness: a classically convex set in `TropicalProjectiveTorus (Fin 3)` need not be
tropically convex. -/
theorem exists_convex_not_isTropConvex :
    ∃ S : Set (TropicalProjectiveTorus (Fin 3)), Convex ℝ S ∧ ¬ IsTropConvex S := by
  let p : TropicalProjectiveTorus (Fin 3) := mk ![0, 1, 0]
  let q : TropicalProjectiveTorus (Fin 3) := mk ![0, 0, 1]
  refine ⟨segment ℝ p q, convex_segment p q, fun htrop ↦ ?_⟩
  have hmem := htrop (left_mem_segment ℝ p q) (right_mem_segment ℝ p q) 0 0
  have hsum_eq :
      mk (MaxTropical.vecAdd (MaxTropical.vecSmul 0 ![0, 1, 0])
        (MaxTropical.vecSmul 0 ![0, 0, 1])) = mk ![0, 1, 1] := by
    congr 1; funext i
    fin_cases i <;> norm_num [MaxTropical.vecAdd_apply, MaxTropical.vecSmul_apply]
  rw [hsum_eq, mem_segment_iff_div] at hmem
  rcases hmem with ⟨a, b, _, _, hab, hcomb⟩
  have h1 := congrArg (fun x ↦ equivCoordDiff 0 x ⟨1, by decide⟩) hcomb
  have h2 := congrArg (fun x ↦ equivCoordDiff 0 x ⟨2, by decide⟩) hcomb
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, q,
    equivCoordDiff_apply] at h1 h2
  have hsum : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
  norm_num at h1 h2; linarith

end Witnesses

end TropicalProjectiveTorus

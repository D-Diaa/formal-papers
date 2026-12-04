module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.Rat

/-!
# Integer-Valued Circle-Rotation Skew-Product Walks and Barrier Recurrence

Measure-preserving dynamics, finite-box barrier recurrence, and product-measure almost-sure
conservativity for inhomogeneous $\mathbb{Z}$-extensions of circle rotations on
$[0, 1) \times \mathbb{Z}$:

* **Inhomogeneous half-interval skew walk**: on `Dynamics.SkewUnitIco = [0, 1)` equipped with
  restricted Lebesgue probability measure `Dynamics.skewUnitIcoMeasure` and modulo-`1` translation
  `Dynamics.skewRotAdd`, for any parameter sequence $\alpha \colon \mathbb{Z} \to \mathbb{R}$,
  `Dynamics.skewWalkMap α` maps $(x, n) \in [0, 1) \times \mathbb{Z}$ to
  $(\{x + \alpha_n\}, n \pm 1)$ according as $\{x + \alpha_n\} < 1/2$ or $\{x + \alpha_n\} \ge 1/2$.
  We construct its explicit inverse `Dynamics.skewWalkEquiv α`, measurable equivalence
  `Dynamics.skewWalkMeasurableEquiv α`, and prove exact preservation of Lebesgue-times-counting
  measure `Dynamics.skewWalkMeasure` (`Dynamics.measurePreserving_skewWalkMap`).
* **Barrier boxes and recurrence criterion**: for $M < N$, the finite-measure barrier box
  `Dynamics.skewWalkBarrierBox M N` has zero interior leakage and boundary exit set
  `Dynamics.skewWalkExitSet α M N` of measure at most
  $|\{\alpha_M\} - 1/2| + |\{\alpha_N\} - 1/2|$. From first-exit disjointness on wandering sets we
  prove `Dynamics.conservative_skewWalkMap_of_mapClusterPt_half`: whenever $1/2$ is an accumulation
  point of $(\{\alpha_n\})_{n \ge 0}$ and $(\{\alpha_{-n}\})_{n \ge 0}$, `skewWalkMap α` is
  conservative.
* **Random parameter recurrence and simultaneous all-slope conservativity**: via infinite-product
  cylinder tail bounds we prove `Dynamics.ae_conservative_skewWalkMap_infinitePi_uniform` (for
  i.i.d. uniform parameters in $[0, 1)^{\mathbb{Z}}$) and
  `Dynamics.ae_forall_slope_conservative_skewWalkMap` (for i.i.d. step heights whose law charges
  every open ball meeting a half-line $[c, \infty)$, `skewWalkMap (fun n ↦ s * h n + 1 / 2)` is
  conservative simultaneously for **all** slopes $s \in \mathbb{R}$).
* **Polish/Baire parameter space and discrete `{1/3, 2/3}` partition analysis**: Polish and Baire
  category structure of $[0, 1)^{\mathbb{Z}}$ (`Dynamics.instPolishSpaceSkewUnitIco`,
  `Dynamics.instBaireSpacePiSkewUnitIco`, `Dynamics.IsMinimalSkewWalk`,
  `Dynamics.exists_dense_isGδ_minimal_ergodic_of_residual`) together with exact orbit behavior on
  the six-interval partition $[k/6, (k+1)/6) \times \mathbb{Z}$ for sequences in $\{1/3, 2/3\}$
  (`Dynamics.skewWalkMap_const_one_third_three_step_drift` and
  `Dynamics.skewWalkMap_alternating_thirds_period_two`).

## Main declarations

* `Dynamics.SkewUnitIco`, `Dynamics.skewUnitIcoMeasure`,
  `Dynamics.instIsProbabilityMeasureSkewUnitIcoMeasure`, `Dynamics.skewRotAdd`,
  `Dynamics.measurePreserving_skewRotAdd`, `Dynamics.rotAddEquiv`, `Dynamics.halfIntervalStep`,
  `Dynamics.skewWalkMap`, `Dynamics.skewWalkInvMap`, `Dynamics.skewWalkEquiv`,
  `Dynamics.skewWalkMeasurableEquiv`, `Dynamics.skewWalkMeasure`,
  `Dynamics.measurePreserving_skewWalkMap`.
* `Dynamics.skewWalkBarrierBox`, `Dynamics.skewWalkExitSet`,
  `Dynamics.skewWalkMeasure_barrierBox_lt_top`, `Dynamics.skewWalkMeasure_exitSet_le`,
  `Dynamics.conservative_skewWalkMap_of_mapClusterPt_half`.
* `Dynamics.ae_frequently_mem_infinitePi`,
  `Dynamics.ae_conservative_skewWalkMap_infinitePi_uniform`,
  `Dynamics.ae_forall_slope_conservative_skewWalkMap`.
* `Dynamics.instPolishSpaceSkewUnitIco`, `Dynamics.instBaireSpacePiSkewUnitIco`,
  `Dynamics.IsMinimalSkewWalk`, `Dynamics.isMinimalSkewWalk_iff`,
  `Dynamics.exists_dense_isGδ_minimal_ergodic_of_residual`,
  `Dynamics.skewWalkMap_const_one_third_three_step_drift`,
  `Dynamics.skewWalkMap_alternating_thirds_period_two`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Dynamics

/-! ### 1. Half-Open Unit Interval Rotations and the Integer Skew Walk -/

/-- The half-open unit interval `[0, 1) ⊆ ℝ` as a measurable topological subtype. -/
abbrev SkewUnitIco : Type := Set.Ico (0 : ℝ) 1

/-- Normalized Lebesgue probability measure on `SkewUnitIco = [0, 1)`. -/
def skewUnitIcoMeasure : Measure SkewUnitIco := volume.comap Subtype.val

/-- Definitional unfolding of `Dynamics.skewUnitIcoMeasure`. -/
theorem skewUnitIcoMeasure_def : skewUnitIcoMeasure = volume.comap Subtype.val := by rfl

private lemma unitIcoMeasure_eq_image (s : Set SkewUnitIco) :
    skewUnitIcoMeasure s = volume ((Subtype.val : SkewUnitIco → ℝ) '' s) := by
  rw [skewUnitIcoMeasure_def, (MeasurableEmbedding.subtype_coe measurableSet_Ico).comap_apply]

/-- `skewUnitIcoMeasure` is a probability measure on `[0, 1)`. -/
instance instIsProbabilityMeasureSkewUnitIcoMeasure :
    IsProbabilityMeasure skewUnitIcoMeasure where
  measure_univ := by
    rw [unitIcoMeasure_eq_image, Set.image_univ, Subtype.range_coe, Real.volume_Ico,
      sub_zero, ENNReal.ofReal_one]

/-- Modulo-`1` translation `θ ↦ {θ + c}` on `[0, 1)`. -/
def skewRotAdd (c : ℝ) (θ : SkewUnitIco) : SkewUnitIco :=
  ⟨Int.fract (θ.1 + c), Int.fract_nonneg _, Int.fract_lt_one _⟩

@[simp]
theorem skewRotAdd_val (c : ℝ) (θ : SkewUnitIco) :
    (skewRotAdd c θ).1 = Int.fract (θ.1 + c) := by rfl

private lemma fract_fract_add_skew (x y : ℝ) :
    Int.fract (Int.fract x + y) = Int.fract (x + y) := by
  rw [show Int.fract x + y = (x + y) - ↑⌊x⌋ by rw [Int.fract]; ring, Int.fract_sub_intCast]

/-- Additive cocycle law for modulo-`1` translation `skewRotAdd`. -/
theorem skewRotAdd_add (c₁ c₂ : ℝ) (θ : SkewUnitIco) :
    skewRotAdd c₂ (skewRotAdd c₁ θ) = skewRotAdd (c₁ + c₂) θ := by
  apply Subtype.ext
  simp only [skewRotAdd_val, fract_fract_add_skew, add_assoc]

@[simp]
theorem skewRotAdd_zero (θ : SkewUnitIco) : skewRotAdd 0 θ = θ := by
  apply Subtype.ext
  simp only [skewRotAdd_val, add_zero]
  exact Int.fract_eq_self.mpr θ.2

/-- Measurability of `skewRotAdd c`. -/
theorem measurable_skewRotAdd (c : ℝ) : Measurable (skewRotAdd c) :=
  (measurable_fract.comp (measurable_subtype_coe.add measurable_const)).subtype_mk

/-- Every modulo-`1` translation `skewRotAdd c` preserves `skewUnitIcoMeasure`. -/
theorem measurePreserving_skewRotAdd (c : ℝ) :
    MeasurePreserving (skewRotAdd c) skewUnitIcoMeasure skewUnitIcoMeasure := by
  have hemb : MeasurableEmbedding (Subtype.val : SkewUnitIco → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  refine ⟨measurable_skewRotAdd c, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_skewRotAdd c) hs, unitIcoMeasure_eq_image,
    unitIcoMeasure_eq_image]
  set S : Set ℝ := Subtype.val '' s
  have hS_meas : MeasurableSet S := hemb.measurableSet_image.mpr hs
  have hS_sub : S ⊆ Set.Ico 0 1 := fun x hx ↦ by
    obtain ⟨θ, _, rfl⟩ := hx; exact θ.2
  set a : ℝ := Int.fract c
  have ha0 : 0 ≤ a := Int.fract_nonneg c
  have ha1 : a < 1 := Int.fract_lt_one c
  have hfract_a (x : ℝ) : Int.fract (x + c) = Int.fract (x + a) := by
    rw [add_comm x c, add_comm x a, fract_fract_add_skew]
  let A₁ : Set ℝ := (· + a) ⁻¹' (S ∩ Set.Ico a 1)
  let A₂ : Set ℝ := (· + (a - 1)) ⁻¹' (S ∩ Set.Ico 0 a)
  have himg : Subtype.val '' (skewRotAdd c ⁻¹' s) = A₁ ∪ A₂ := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_union, A₁, A₂, Set.mem_inter_iff,
      Set.mem_Ico]
    constructor
    · rintro ⟨θ, hθs, rfl⟩
      have hθ0 : 0 ≤ θ.1 := θ.2.1
      have hθ1 : θ.1 < 1 := θ.2.2
      have hmemS : Int.fract (θ.1 + a) ∈ S := by
        rw [← hfract_a]
        exact ⟨skewRotAdd c θ, hθs, rfl⟩
      by_cases hlt : θ.1 + a < 1
      · left
        have hf : Int.fract (θ.1 + a) = θ.1 + a := Int.fract_eq_self.mpr ⟨by linarith, hlt⟩
        rw [hf] at hmemS
        exact ⟨hmemS, by linarith, hlt⟩
      · right
        have hge : 1 ≤ θ.1 + a := not_lt.mp hlt
        have hf : Int.fract (θ.1 + a) = θ.1 + (a - 1) := by
          have h1 : θ.1 + a = (θ.1 + (a - 1)) + ((1 : ℤ) : ℝ) := by push_cast; ring
          rw [h1, Int.fract_add_intCast]
          exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hf] at hmemS
        exact ⟨hmemS, by linarith, by linarith⟩
    · rintro (⟨hxS, hxa, hx1⟩ | ⟨hxS, hx0, hxa⟩)
      · have hx_ge : 0 ≤ x := by linarith
        have hx_lt : x < 1 := by linarith
        refine ⟨⟨x, hx_ge, hx_lt⟩, ?_, rfl⟩
        obtain ⟨φ, hφs, hφeq⟩ := hxS
        have heq : skewRotAdd c ⟨x, hx_ge, hx_lt⟩ = φ := by
          apply Subtype.ext
          rw [skewRotAdd_val, hfract_a, Int.fract_eq_self.mpr ⟨by linarith, hx1⟩, hφeq]
        rwa [heq]
      · have hx_ge : 0 ≤ x := by linarith
        have hx_lt : x < 1 := by linarith
        refine ⟨⟨x, hx_ge, hx_lt⟩, ?_, rfl⟩
        obtain ⟨φ, hφs, hφeq⟩ := hxS
        have heq : skewRotAdd c ⟨x, hx_ge, hx_lt⟩ = φ := by
          apply Subtype.ext
          have h1 : x + a = (x + (a - 1)) + ((1 : ℤ) : ℝ) := by push_cast; ring
          rw [skewRotAdd_val, hfract_a, h1, Int.fract_add_intCast,
            Int.fract_eq_self.mpr ⟨hx0, by linarith⟩, hφeq]
        rwa [heq]
  have hdisj_A : Disjoint A₁ A₂ :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      dsimp [A₁, A₂] at hx1 hx2
      linarith [hx1.2.2, hx2.2.1]
  have hmA2 : MeasurableSet A₂ :=
    (hS_meas.inter measurableSet_Ico).preimage (measurable_id.add measurable_const)
  have hvol1 : volume A₁ = volume (S ∩ Set.Ico a 1) :=
    measure_preimage_add_right volume a (S ∩ Set.Ico a 1)
  have hvol2 : volume A₂ = volume (S ∩ Set.Ico 0 a) :=
    measure_preimage_add_right volume (a - 1) (S ∩ Set.Ico 0 a)
  have hpart : (S ∩ Set.Ico a 1) ∪ (S ∩ Set.Ico 0 a) = S := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ico]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
      if hxa : a ≤ x then Or.inl ⟨hx, hxa, (hS_sub hx).2⟩
      else Or.inr ⟨hx, (hS_sub hx).1, lt_of_not_ge hxa⟩⟩
  have hdisj_S : Disjoint (S ∩ Set.Ico a 1) (S ∩ Set.Ico 0 a) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.2.1 hx2.2.2
  rw [himg, measure_union hdisj_A hmA2, hvol1, hvol2,
    ← measure_union hdisj_S (hS_meas.inter measurableSet_Ico), hpart]

/-- Bijection equivalence of `[0, 1)` induced by modulo-`1` translation `skewRotAdd c`. -/
def rotAddEquiv (c : ℝ) : SkewUnitIco ≃ SkewUnitIco where
  toFun := skewRotAdd c
  invFun := skewRotAdd (-c)
  left_inv x := by rw [skewRotAdd_add, add_neg_cancel, skewRotAdd_zero]
  right_inv x := by rw [skewRotAdd_add, neg_add_cancel, skewRotAdd_zero]

@[simp]
theorem rotAddEquiv_apply (c : ℝ) (x : SkewUnitIco) :
    rotAddEquiv c x = skewRotAdd c x := by rfl

@[simp]
theorem rotAddEquiv_symm_apply (c : ℝ) (x : SkewUnitIco) :
    (rotAddEquiv c).symm x = skewRotAdd (-c) x := by rfl

private lemma rotAdd_val_piecewise (c : ℝ) (x : SkewUnitIco) :
    (skewRotAdd c x).1 =
      if x.1 < 1 - Int.fract c then x.1 + Int.fract c else x.1 + Int.fract c - 1 := by
  set a := Int.fract c
  have ha0 : 0 ≤ a := Int.fract_nonneg c
  have ha1 : a < 1 := Int.fract_lt_one c
  have hx0 : 0 ≤ x.1 := x.2.1
  have hx1 : x.1 < 1 := x.2.2
  have hfa : Int.fract (x.1 + c) = Int.fract (x.1 + a) := by
    have hcf : x.1 + c = (x.1 + a) + (⌊c⌋ : ℝ) := by
      dsimp [a]; linarith [Int.fract_add_floor c]
    rw [hcf, Int.fract_add_intCast]
  rw [skewRotAdd_val, hfa]
  split_ifs with hlt
  · exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  · have hge : 1 - a ≤ x.1 := not_lt.mp hlt
    conv_lhs =>
      rw [show x.1 + a = (x.1 + a - 1) + ((1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

/-- Piecewise-constant step displacement `+1` on `[0, 1/2)` and `-1` on `[1/2, 1)`. -/
def halfIntervalStep (y : ℝ) : ℤ :=
  if y < 1 / 2 then 1 else -1

theorem halfIntervalStep_of_lt {y : ℝ} (hy : y < 1 / 2) : halfIntervalStep y = 1 := by
  unfold halfIntervalStep
  split_ifs with h
  · rfl
  · linarith

theorem halfIntervalStep_of_ge {y : ℝ} (hy : 1 / 2 ≤ y) : halfIntervalStep y = -1 := by
  unfold halfIntervalStep
  split_ifs with h
  · linarith
  · rfl

/-- Inhomogeneous integer skew-product walk `T_α` on `[0, 1) × ℤ`:
`T_α(x, n) = ({x + α_n}, n + halfIntervalStep {x + α_n})`. -/
def skewWalkMap (α : ℤ → ℝ) (p : SkewUnitIco × ℤ) : SkewUnitIco × ℤ :=
  let y := skewRotAdd (α p.2) p.1
  (y, p.2 + halfIntervalStep y.1)

private lemma skewWalkMap_apply (α : ℤ → ℝ) (x : SkewUnitIco) (n : ℤ) :
    skewWalkMap α (x, n) = (skewRotAdd (α n) x, n + halfIntervalStep (skewRotAdd (α n) x).1) := rfl

@[simp]
theorem skewWalkMap_fst (α : ℤ → ℝ) (p : SkewUnitIco × ℤ) :
    (skewWalkMap α p).1 = skewRotAdd (α p.2) p.1 := by rfl

@[simp]
theorem skewWalkMap_snd (α : ℤ → ℝ) (p : SkewUnitIco × ℤ) :
    (skewWalkMap α p).2 = p.2 + halfIntervalStep (skewRotAdd (α p.2) p.1).1 := by rfl

/-- Explicit inverse of `skewWalkMap α` on `[0, 1) × ℤ`. -/
def skewWalkInvMap (α : ℤ → ℝ) (q : SkewUnitIco × ℤ) : SkewUnitIco × ℤ :=
  if q.1.1 < 1 / 2 then
    (skewRotAdd (-α (q.2 - 1)) q.1, q.2 - 1)
  else
    (skewRotAdd (-α (q.2 + 1)) q.1, q.2 + 1)

private lemma skewWalkInvMap_apply (α : ℤ → ℝ) (y : SkewUnitIco) (m : ℤ) :
    skewWalkInvMap α (y, m) =
      if y.1 < 1 / 2 then (skewRotAdd (-α (m - 1)) y, m - 1)
      else (skewRotAdd (-α (m + 1)) y, m + 1) := rfl

/-- Bijection equivalence of `[0, 1) × ℤ` induced by `skewWalkMap α`. -/
def skewWalkEquiv (α : ℤ → ℝ) : (SkewUnitIco × ℤ) ≃ (SkewUnitIco × ℤ) where
  toFun := skewWalkMap α
  invFun := skewWalkInvMap α
  left_inv := fun ⟨x, n⟩ ↦ by
    rw [skewWalkMap_apply, skewWalkInvMap_apply]
    by_cases hy : (skewRotAdd (α n) x).1 < 1 / 2
    · rw [halfIntervalStep_of_lt hy]
      simp only [hy, ↓reduceIte, add_sub_cancel_right]
      exact Prod.ext ((rotAddEquiv (α n)).left_inv x) rfl
    · have hge : 1 / 2 ≤ (skewRotAdd (α n) x).1 := le_of_not_gt hy
      rw [halfIntervalStep_of_ge hge]
      simp only [hy, ↓reduceIte]
      have hcan : n + -1 + 1 = n := by omega
      rw [hcan]
      exact Prod.ext ((rotAddEquiv (α n)).left_inv x) rfl
  right_inv := fun ⟨y, m⟩ ↦ by
    rw [skewWalkInvMap_apply]
    by_cases hy : y.1 < 1 / 2
    · simp only [hy, ↓reduceIte]
      rw [skewWalkMap_apply]
      have hrot : skewRotAdd (α (m - 1)) (skewRotAdd (-α (m - 1)) y) = y :=
        (rotAddEquiv (α (m - 1))).right_inv y
      rw [hrot, halfIntervalStep_of_lt hy]
      exact Prod.ext rfl (by omega)
    · have hge : 1 / 2 ≤ y.1 := le_of_not_gt hy
      simp only [hy, ↓reduceIte]
      rw [skewWalkMap_apply]
      have hrot : skewRotAdd (α (m + 1)) (skewRotAdd (-α (m + 1)) y) = y :=
        (rotAddEquiv (α (m + 1))).right_inv y
      rw [hrot, halfIntervalStep_of_ge hge]
      exact Prod.ext rfl (by omega)

@[simp]
theorem skewWalkEquiv_apply (α : ℤ → ℝ) (p : SkewUnitIco × ℤ) :
    skewWalkEquiv α p = skewWalkMap α p := by rfl

private lemma measurable_skewWalkMap (α : ℤ → ℝ) : Measurable (skewWalkMap α) := by
  have hm_rot : Measurable fun p : SkewUnitIco × ℤ ↦ skewRotAdd (α p.2) p.1 := by
    intro s hs
    have hdecomp : (fun p : SkewUnitIco × ℤ ↦ skewRotAdd (α p.2) p.1) ⁻¹' s =
        ⋃ n : ℤ, (skewRotAdd (α n) ⁻¹' s) ×ˢ ({n} : Set ℤ) := by
      ext ⟨x, n⟩; simp
    rw [hdecomp]
    exact MeasurableSet.iUnion fun n ↦
      ((measurable_skewRotAdd (α n)) hs).prod (MeasurableSet.singleton n)
  refine hm_rot.prodMk ?_
  have hm_step : Measurable fun p : SkewUnitIco × ℤ ↦
      halfIntervalStep (skewRotAdd (α p.2) p.1).1 := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt (measurable_subtype_coe.comp hm_rot) measurable_const
  exact measurable_snd.add hm_step

private lemma measurable_skewWalkInvMap (α : ℤ → ℝ) : Measurable (skewWalkInvMap α) := by
  have hm1 : Measurable fun q : SkewUnitIco × ℤ ↦ (skewRotAdd (-α (q.2 - 1)) q.1, q.2 - 1) := by
    have hfst : Measurable fun q : SkewUnitIco × ℤ ↦ skewRotAdd (-α (q.2 - 1)) q.1 := by
      intro s hs
      have hdecomp : (fun q : SkewUnitIco × ℤ ↦ skewRotAdd (-α (q.2 - 1)) q.1) ⁻¹' s =
          ⋃ m : ℤ, (skewRotAdd (-α (m - 1)) ⁻¹' s) ×ˢ ({m} : Set ℤ) := by
        ext ⟨y, m⟩; simp
      rw [hdecomp]
      exact MeasurableSet.iUnion fun m ↦
        ((measurable_skewRotAdd _) hs).prod (MeasurableSet.singleton m)
    exact hfst.prodMk (measurable_snd.sub measurable_const)
  have hm2 : Measurable fun q : SkewUnitIco × ℤ ↦ (skewRotAdd (-α (q.2 + 1)) q.1, q.2 + 1) := by
    have hfst : Measurable fun q : SkewUnitIco × ℤ ↦ skewRotAdd (-α (q.2 + 1)) q.1 := by
      intro s hs
      have hdecomp : (fun q : SkewUnitIco × ℤ ↦ skewRotAdd (-α (q.2 + 1)) q.1) ⁻¹' s =
          ⋃ m : ℤ, (skewRotAdd (-α (m + 1)) ⁻¹' s) ×ˢ ({m} : Set ℤ) := by
        ext ⟨y, m⟩; simp
      rw [hdecomp]
      exact MeasurableSet.iUnion fun m ↦
        ((measurable_skewRotAdd _) hs).prod (MeasurableSet.singleton m)
    exact hfst.prodMk (measurable_snd.add measurable_const)
  exact Measurable.ite
    (measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const) hm1 hm2

/-- Measurable equivalence on `[0, 1) × ℤ` induced by `skewWalkMap α`. -/
def skewWalkMeasurableEquiv (α : ℤ → ℝ) : (SkewUnitIco × ℤ) ≃ᵐ (SkewUnitIco × ℤ) where
  toEquiv := skewWalkEquiv α
  measurable_toFun := measurable_skewWalkMap α
  measurable_invFun := measurable_skewWalkInvMap α

/-- Product measure `Leb_{[0, 1)} ⊗ count_ℤ` on `[0, 1) × ℤ`. -/
def skewWalkMeasure : Measure (SkewUnitIco × ℤ) :=
  skewUnitIcoMeasure.prod Measure.count

/-- Definitional unfolding of `Dynamics.skewWalkMeasure`. -/
theorem skewWalkMeasure_def :
    skewWalkMeasure = skewUnitIcoMeasure.prod Measure.count := by rfl

private lemma skewWalkMeasure_fiber_eq (s : Set SkewUnitIco) (n : ℤ) :
    skewWalkMeasure (s ×ˢ ({n} : Set ℤ)) = skewUnitIcoMeasure s := by
  rw [skewWalkMeasure_def, Measure.prod_prod, Measure.count_singleton, mul_one]

private lemma skewWalkMeasure_eq_tsum (S : Set (SkewUnitIco × ℤ)) (hS : MeasurableSet S) :
    skewWalkMeasure S = ∑' n : ℤ, skewUnitIcoMeasure ((Prod.mk · n) ⁻¹' S) := by
  have hpart : S = ⋃ n : ℤ, ((Prod.mk · n) ⁻¹' S) ×ˢ ({n} : Set ℤ) := by
    ext ⟨x, n⟩; simp
  have hdisj : Pairwise (Disjoint on fun n : ℤ ↦ ((Prod.mk · n) ⁻¹' S) ×ˢ ({n} : Set ℤ)) :=
    fun m n hmn ↦ Set.disjoint_left.mpr fun p hp1 hp2 ↦ hmn (hp1.2.symm.trans hp2.2)
  have hm : ∀ n : ℤ, MeasurableSet (((Prod.mk · n) ⁻¹' S) ×ˢ ({n} : Set ℤ)) := fun n ↦
    (hS.preimage (measurable_id.prodMk measurable_const)).prod (MeasurableSet.singleton n)
  conv_lhs => rw [hpart, measure_iUnion hdisj hm]
  congr 1; ext n
  exact skewWalkMeasure_fiber_eq _ n

/-- `skewWalkMap α` preserves the infinite product measure `Leb_{[0, 1)} ⊗ count_ℤ`. -/
theorem measurePreserving_skewWalkMap (α : ℤ → ℝ) :
    MeasurePreserving (skewWalkMap α) skewWalkMeasure skewWalkMeasure := by
  refine ⟨measurable_skewWalkMap α, ?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_skewWalkMap α) hS]
  have hpreS : MeasurableSet (skewWalkMap α ⁻¹' S) := (measurable_skewWalkMap α) hS
  rw [skewWalkMeasure_eq_tsum _ hpreS, skewWalkMeasure_eq_tsum _ hS]
  let lowerHalf : Set SkewUnitIco := {y | y.1 < 1 / 2}
  let upperHalf : Set SkewUnitIco := {y | 1 / 2 ≤ y.1}
  have hlow : MeasurableSet lowerHalf := measurableSet_lt measurable_subtype_coe measurable_const
  have hupp : MeasurableSet upperHalf := measurableSet_le measurable_const measurable_subtype_coe
  have hdisj : Disjoint lowerHalf upperHalf :=
    Set.disjoint_left.mpr fun _ (h1 : _ < _) (h2 : _ ≤ _) ↦ not_le_of_gt h1 h2
  have huniv : lowerHalf ∪ upperHalf = Set.univ := by ext y; simp [lowerHalf, upperHalf, lt_or_ge]
  have hslice_pre : ∀ n : ℤ,
      skewUnitIcoMeasure ((Prod.mk · n) ⁻¹' (skewWalkMap α ⁻¹' S)) =
        skewUnitIcoMeasure (((Prod.mk · (n + 1)) ⁻¹' S) ∩ lowerHalf) +
        skewUnitIcoMeasure (((Prod.mk · (n - 1)) ⁻¹' S) ∩ upperHalf) := fun n ↦ by
    have h1 : (Prod.mk · n) ⁻¹' (skewWalkMap α ⁻¹' S) =
        skewRotAdd (α n) ⁻¹' ((((Prod.mk · (n + 1)) ⁻¹' S) ∩ lowerHalf) ∪
          (((Prod.mk · (n - 1)) ⁻¹' S) ∩ upperHalf)) := by
      ext x
      change skewWalkMap α (x, n) ∈ S ↔
        (skewRotAdd (α n) x, n + 1) ∈ S ∧ (skewRotAdd (α n) x).1 < 1 / 2 ∨
          (skewRotAdd (α n) x, n - 1) ∈ S ∧ 1 / 2 ≤ (skewRotAdd (α n) x).1
      rw [skewWalkMap_apply]
      by_cases hy : (skewRotAdd (α n) x).1 < 1 / 2
      · rw [halfIntervalStep_of_lt hy]
        have hny : ¬ (1 / 2 ≤ (skewRotAdd (α n) x).1) := not_le_of_gt hy
        exact ⟨fun h ↦ Or.inl ⟨h, hy⟩, fun h ↦ h.elim And.left (fun h2 ↦ False.elim (hny h2.2))⟩
      · have hge : 1 / 2 ≤ (skewRotAdd (α n) x).1 := le_of_not_gt hy
        rw [halfIntervalStep_of_ge hge, ← sub_eq_add_neg]
        exact ⟨fun h ↦ Or.inr ⟨h, hge⟩, fun h ↦ h.elim (fun h1 ↦ False.elim (hy h1.2)) And.left⟩
    have hm1 : MeasurableSet (((Prod.mk · (n + 1)) ⁻¹' S) ∩ lowerHalf) :=
      (hS.preimage (measurable_id.prodMk measurable_const)).inter hlow
    have hm2 : MeasurableSet (((Prod.mk · (n - 1)) ⁻¹' S) ∩ upperHalf) :=
      (hS.preimage (measurable_id.prodMk measurable_const)).inter hupp
    have hd : Disjoint (((Prod.mk · (n + 1)) ⁻¹' S) ∩ lowerHalf)
        (((Prod.mk · (n - 1)) ⁻¹' S) ∩ upperHalf) :=
      hdisj.mono inter_subset_right inter_subset_right
    have hmp := measurePreserving_skewRotAdd (α n)
    rw [h1, ← Measure.map_apply (measurable_skewRotAdd (α n)) (hm1.union hm2), hmp.map_eq,
      measure_union hd hm2]
  simp_rw [hslice_pre, tsum_add]
  have hshift1 : (∑' n : ℤ, skewUnitIcoMeasure (((Prod.mk · (n + 1)) ⁻¹' S) ∩ lowerHalf)) =
      ∑' m : ℤ, skewUnitIcoMeasure (((Prod.mk · m) ⁻¹' S) ∩ lowerHalf) :=
    (Equiv.addRight (1 : ℤ)).tsum_eq
      (fun m ↦ skewUnitIcoMeasure (((Prod.mk · m) ⁻¹' S) ∩ lowerHalf))
  have hshift2 : (∑' n : ℤ, skewUnitIcoMeasure (((Prod.mk · (n - 1)) ⁻¹' S) ∩ upperHalf)) =
      ∑' m : ℤ, skewUnitIcoMeasure (((Prod.mk · m) ⁻¹' S) ∩ upperHalf) :=
    (Equiv.subRight (1 : ℤ)).tsum_eq
      (fun m ↦ skewUnitIcoMeasure (((Prod.mk · m) ⁻¹' S) ∩ upperHalf))
  rw [hshift1, hshift2, ← tsum_add]
  congr 1; ext m
  have hmS : MeasurableSet ((Prod.mk · m) ⁻¹' S) :=
    hS.preimage (measurable_id.prodMk measurable_const)
  rw [← measure_union (hdisj.mono inter_subset_right inter_subset_right) (hmS.inter hupp),
    ← inter_union_distrib_left, huniv, inter_univ]

/-! ### 2. Barrier Boxes, Exit-Measure Estimates, and Conservativity -/

/-- Finite-measure barrier box between levels `M` and `N`:
`([1/2, 1) × {M}) ∪ ([0, 1) × (M, N)) ∪ ([0, 1/2) × {N})`. -/
def skewWalkBarrierBox (M N : ℤ) : Set (SkewUnitIco × ℤ) :=
  {p | (p.2 = M ∧ 1 / 2 ≤ p.1.1) ∨ (M < p.2 ∧ p.2 < N) ∨ (p.2 = N ∧ p.1.1 < 1 / 2)}

/-- Exit set `{p ∈ skewWalkBarrierBox M N | skewWalkMap α p ∉ skewWalkBarrierBox M N}`. -/
def skewWalkExitSet (α : ℤ → ℝ) (M N : ℤ) : Set (SkewUnitIco × ℤ) :=
  skewWalkBarrierBox M N \ skewWalkMap α ⁻¹' skewWalkBarrierBox M N

private lemma measurableSet_skewWalkBarrierBox (M N : ℤ) :
    MeasurableSet (skewWalkBarrierBox M N) := by
  have hm1 : MeasurableSet {p : SkewUnitIco × ℤ | p.2 = M ∧ 1 / 2 ≤ p.1.1} :=
    (measurable_snd (MeasurableSet.singleton M)).inter
      (measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst))
  have hm2 : MeasurableSet {p : SkewUnitIco × ℤ | M < p.2 ∧ p.2 < N} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  have hm3 : MeasurableSet {p : SkewUnitIco × ℤ | p.2 = N ∧ p.1.1 < 1 / 2} :=
    (measurable_snd (MeasurableSet.singleton N)).inter
      (measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const)
  exact hm1.union (hm2.union hm3)

/-- Every barrier box has finite `skewWalkMeasure`. -/
theorem skewWalkMeasure_barrierBox_lt_top (M N : ℤ) :
    skewWalkMeasure (skewWalkBarrierBox M N) < ⊤ := by
  have hsub : skewWalkBarrierBox M N ⊆ Set.univ ×ˢ Set.Icc (min M N) (max M N) := by
    rintro ⟨x, k⟩ hk
    refine ⟨trivial, ?_⟩
    rcases hk with ⟨hM, -⟩ | ⟨h1, h2⟩ | ⟨hN, -⟩
    · dsimp at hM; rw [hM]; exact ⟨min_le_left M N, le_max_left M N⟩
    · exact ⟨(min_le_left M N).trans h1.le, h2.le.trans (le_max_right M N)⟩
    · dsimp at hN; rw [hN]; exact ⟨min_le_right M N, le_max_right M N⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [skewWalkMeasure_def, Measure.prod_prod, measure_univ, one_mul]
  exact Measure.count_apply_lt_top.mpr (Set.finite_Icc (min M N) (max M N))

private lemma volume_rot_lower_inter_lower_le (c : ℝ) :
    skewUnitIcoMeasure {x : SkewUnitIco | x.1 < 1 / 2 ∧ (skewRotAdd c x).1 < 1 / 2} ≤
      ENNReal.ofReal |Int.fract c - 1 / 2| := by
  set a := Int.fract c
  have ha0 : 0 ≤ a := Int.fract_nonneg c
  have ha1 : a < 1 := Int.fract_lt_one c
  let S : Set SkewUnitIco := {x : SkewUnitIco | x.1 < 1 / 2 ∧ (skewRotAdd c x).1 < 1 / 2}
  rw [unitIcoMeasure_eq_image S]
  rcases le_or_gt a (1 / 2) with ha_le | ha_gt
  · have hsub : (Subtype.val : SkewUnitIco → ℝ) '' S ⊆ Set.Ico 0 (1 / 2 - a) := by
      rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hlt : x.1 < 1 - Int.fract c := by dsimp [a] at ha_le; linarith
      have hrot := rotAdd_val_piecewise c x
      simp only [hlt, ↓reduceIte] at hrot
      exact ⟨x.2.1, by dsimp [a]; linarith⟩
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Ico, sub_zero, abs_of_nonpos (by linarith), neg_sub]
  · have hsub : (Subtype.val : SkewUnitIco → ℝ) '' S ⊆ Set.Ico (1 - a) (1 / 2) := by
      rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hge : 1 - a ≤ x.1 := by
        by_contra hlt; push Not at hlt
        have hlt' : x.1 < 1 - Int.fract c := hlt
        have hrot := rotAdd_val_piecewise c x
        simp only [hlt', ↓reduceIte] at hrot
        dsimp [a] at ha_gt; linarith [x.2.1]
      exact ⟨hge, hx1⟩
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Ico, abs_of_pos (by linarith)]
    exact le_of_eq (by congr 1; ring)

private lemma volume_rot_upper_inter_upper_le (c : ℝ) :
    skewUnitIcoMeasure {x : SkewUnitIco | 1 / 2 ≤ x.1 ∧ 1 / 2 ≤ (skewRotAdd c x).1} ≤
      ENNReal.ofReal |Int.fract c - 1 / 2| := by
  set a := Int.fract c
  have ha0 : 0 ≤ a := Int.fract_nonneg c
  have ha1 : a < 1 := Int.fract_lt_one c
  let S : Set SkewUnitIco := {x : SkewUnitIco | 1 / 2 ≤ x.1 ∧ 1 / 2 ≤ (skewRotAdd c x).1}
  rw [unitIcoMeasure_eq_image S]
  rcases le_or_gt a (1 / 2) with ha_le | ha_gt
  · have hsub : (Subtype.val : SkewUnitIco → ℝ) '' S ⊆ Set.Ico (1 / 2) (1 - a) := by
      rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hlt : x.1 < 1 - a := by
        by_contra hge; push Not at hge
        have hge' : 1 - Int.fract c ≤ x.1 := hge
        have hrot := rotAdd_val_piecewise c x
        simp only [not_lt_of_ge hge', ↓reduceIte] at hrot
        linarith [x.2.2]
      exact ⟨hx1, hlt⟩
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Ico, abs_of_nonpos (by linarith)]
    exact le_of_eq (by congr 1; ring)
  · have hsub : (Subtype.val : SkewUnitIco → ℝ) '' S ⊆ Set.Ico (3 / 2 - a) 1 := by
      rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
      by_cases hlt : x.1 < 1 - Int.fract c
      · exfalso; dsimp [a] at ha_gt; linarith
      · have hrot := rotAdd_val_piecewise c x
        simp only [hlt, ↓reduceIte] at hrot
        exact ⟨by dsimp [a]; linarith, x.2.2⟩
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Ico, abs_of_pos (by linarith)]
    exact le_of_eq (by congr 1; ring)

/-- For `M < N`, the exit set from `skewWalkBarrierBox M N` is supported purely on `{M, N}` and
has measure bounded by `|fract(α M) - 1/2| + |fract(α N) - 1/2|`. -/
theorem skewWalkMeasure_exitSet_le (α : ℤ → ℝ) {M N : ℤ} (hMN : M < N) :
    skewWalkMeasure (skewWalkExitSet α M N) ≤
      ENNReal.ofReal (|Int.fract (α M) - 1 / 2| + |Int.fract (α N) - 1 / 2|) := by
  let EM : Set SkewUnitIco := {x | 1 / 2 ≤ x.1 ∧ 1 / 2 ≤ (skewRotAdd (α M) x).1}
  let EN : Set SkewUnitIco := {x | x.1 < 1 / 2 ∧ (skewRotAdd (α N) x).1 < 1 / 2}
  have hsub : skewWalkExitSet α M N ⊆ (EM ×ˢ ({M} : Set ℤ)) ∪ (EN ×ˢ ({N} : Set ℤ)) := by
    rintro ⟨x, k⟩ ⟨hkB, hkNot⟩
    rw [Set.mem_preimage] at hkNot
    dsimp only [skewWalkBarrierBox, Set.mem_ofPred] at hkB hkNot
    rcases hkB with ⟨hM, hxge⟩ | ⟨hMk, hkN⟩ | ⟨hN, hxlt⟩
    · dsimp at hM; subst hM
      by_cases hy : (skewRotAdd (α k) x).1 < 1 / 2
      · exfalso; apply hkNot
        rw [skewWalkMap_apply, halfIntervalStep_of_lt hy]
        rcases eq_or_lt_of_le (show k + 1 ≤ N by omega) with heq | hlt
        · exact Or.inr (Or.inr ⟨heq, hy⟩)
        · exact Or.inr (Or.inl ⟨by omega, hlt⟩)
      · exact Or.inl ⟨⟨hxge, le_of_not_gt hy⟩, rfl⟩
    · exfalso; apply hkNot
      by_cases hy : (skewRotAdd (α k) x).1 < 1 / 2
      · rw [skewWalkMap_apply, halfIntervalStep_of_lt hy]
        rcases eq_or_lt_of_le (show k + 1 ≤ N by omega) with heq | hlt
        · exact Or.inr (Or.inr ⟨heq, hy⟩)
        · exact Or.inr (Or.inl ⟨by omega, hlt⟩)
      · have hge : 1 / 2 ≤ (skewRotAdd (α k) x).1 := le_of_not_gt hy
        rw [skewWalkMap_apply, halfIntervalStep_of_ge hge]
        rcases eq_or_lt_of_le (show M ≤ k + -1 by omega) with heq | hlt
        · exact Or.inl ⟨heq.symm, hge⟩
        · exact Or.inr (Or.inl ⟨hlt, by omega⟩)
    · dsimp at hN; subst hN
      by_cases hy : (skewRotAdd (α k) x).1 < 1 / 2
      · exact Or.inr ⟨⟨hxlt, hy⟩, rfl⟩
      · exfalso; apply hkNot
        have hge : 1 / 2 ≤ (skewRotAdd (α k) x).1 := le_of_not_gt hy
        rw [skewWalkMap_apply, halfIntervalStep_of_ge hge]
        rcases eq_or_lt_of_le (show M ≤ k + -1 by omega) with heq | hlt
        · exact Or.inl ⟨heq.symm, hge⟩
        · exact Or.inr (Or.inl ⟨hlt, by omega⟩)
  calc
    skewWalkMeasure (skewWalkExitSet α M N)
        ≤ skewWalkMeasure ((EM ×ˢ ({M} : Set ℤ)) ∪ (EN ×ˢ ({N} : Set ℤ))) := measure_mono hsub
    _ ≤ skewWalkMeasure (EM ×ˢ ({M} : Set ℤ)) + skewWalkMeasure (EN ×ˢ ({N} : Set ℤ)) :=
          measure_union_le _ _
    _ = skewUnitIcoMeasure EM + skewUnitIcoMeasure EN := by
          rw [skewWalkMeasure_fiber_eq, skewWalkMeasure_fiber_eq]
    _ ≤ ENNReal.ofReal |Int.fract (α M) - 1 / 2| + ENNReal.ofReal |Int.fract (α N) - 1 / 2| :=
          add_le_add (volume_rot_upper_inter_upper_le (α M))
            (volume_rot_lower_inter_lower_le (α N))
    _ = ENNReal.ofReal (|Int.fract (α M) - 1 / 2| + |Int.fract (α N) - 1 / 2|) :=
          (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).symm

/-- Barrier-box conservativity theorem: if `1/2` is an accumulation point of `(fract(α n))_{n ≥ 0}`
and of `(fract(α (-n)))_{n ≥ 0}` as `n → +∞`, then `skewWalkMap α` is conservative with respect to
`skewWalkMeasure`. -/
theorem conservative_skewWalkMap_of_mapClusterPt_half (α : ℤ → ℝ)
    (hpos : MapClusterPt (1 / 2 : ℝ) atTop (fun n : ℕ ↦ Int.fract (α n)))
    (hneg : MapClusterPt (1 / 2 : ℝ) atTop (fun n : ℕ ↦ Int.fract (α (-(n : ℤ))))) :
    Conservative (skewWalkMap α) skewWalkMeasure := by
  have hmp := measurePreserving_skewWalkMap α
  refine ⟨hmp.quasiMeasurePreserving, ?_⟩
  intro S hS hSpos
  by_contra hwand; push Not at hwand
  have htsum_pos : (∑' k : ℤ, skewWalkMeasure (S ∩ (Set.univ ×ˢ ({k} : Set ℤ)))) ≠ 0 := by
    have hcov : S = ⋃ k : ℤ, S ∩ (Set.univ ×ˢ ({k} : Set ℤ)) := by ext ⟨x, k⟩; simp
    have hdisj : Pairwise (Disjoint on fun k : ℤ ↦ S ∩ (Set.univ ×ˢ ({k} : Set ℤ))) :=
      fun i j hij ↦ Set.disjoint_left.mpr fun p hp1 hp2 ↦ hij (hp1.2.2.symm.trans hp2.2.2)
    have hm : ∀ k : ℤ, MeasurableSet (S ∩ (Set.univ ×ˢ ({k} : Set ℤ))) := fun k ↦
      hS.inter (MeasurableSet.univ.prod (MeasurableSet.singleton k))
    rwa [← measure_iUnion hdisj hm, ← hcov]
  obtain ⟨k₀, hk₀_ne⟩ : ∃ k₀ : ℤ, skewWalkMeasure (S ∩ (Set.univ ×ˢ ({k₀} : Set ℤ))) ≠ 0 := by
    by_contra hall; push Not at hall; exact htsum_pos (by simp [hall])
  let W := S ∩ (Set.univ ×ˢ ({k₀} : Set ℤ))
  have hmW : MeasurableSet W := hS.inter (MeasurableSet.univ.prod (MeasurableSet.singleton k₀))
  have hW_le : skewWalkMeasure W ≤ 1 := by
    calc skewWalkMeasure W ≤ skewWalkMeasure (Set.univ ×ˢ ({k₀} : Set ℤ)) :=
          measure_mono inter_subset_right
      _ = 1 := by rw [skewWalkMeasure_fiber_eq, measure_univ]
  have hW_top : skewWalkMeasure W ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hW_le
  let c : ℝ := (skewWalkMeasure W).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hk₀_ne hW_top
  let K₀ : ℕ := k₀.natAbs + 1
  have hpos_freq := (mapClusterPt_iff_frequently.mp hpos) _
    (Metric.ball_mem_nhds (1 / 2 : ℝ) (by positivity : 0 < c / 4))
  obtain ⟨N_nat, hN_ge, hN_dist⟩ := hpos_freq.forall_exists_of_atTop K₀
  have hneg_freq := (mapClusterPt_iff_frequently.mp hneg) _
    (Metric.ball_mem_nhds (1 / 2 : ℝ) (by positivity : 0 < c / 4))
  obtain ⟨M_nat, hM_ge, hM_dist⟩ := hneg_freq.forall_exists_of_atTop K₀
  let M : ℤ := -(M_nat : ℤ)
  let N : ℤ := (N_nat : ℤ)
  have hMk₀ : M < k₀ := by omega
  have hk₀N : k₀ < N := by omega
  have hMN : M < N := hMk₀.trans hk₀N
  let B := skewWalkBarrierBox M N
  have hmB : MeasurableSet B := measurableSet_skewWalkBarrierBox M N
  have hWB : W ⊆ B := by
    rintro ⟨x, k⟩ ⟨-, -, hk⟩
    dsimp at hk; subst hk
    exact Or.inr (Or.inl ⟨hMk₀, hk₀N⟩)
  let f := skewWalkMap α
  have hf_inj : Function.Injective f := (skewWalkEquiv α).injective
  have hm_emb : ∀ m : ℕ, MeasurableEmbedding (f^[m]) := fun m ↦ by
    induction m with
    | zero => simpa using MeasurableEmbedding.id
    | succ m ih =>
      rw [Function.iterate_succ']
      exact (skewWalkMeasurableEquiv α).measurableEmbedding.comp ih
  have hf_iter_img : ∀ (m : ℕ) {A : Set (SkewUnitIco × ℤ)}, MeasurableSet A →
      skewWalkMeasure (f^[m] '' A) = skewWalkMeasure A := fun m {A} hmA ↦ by
    have hpre : f^[m] ⁻¹' (f^[m] '' A) = A := Set.preimage_image_eq A (hf_inj.iterate m)
    have hmeas_img : MeasurableSet (f^[m] '' A) := (hm_emb m).measurableSet_image.mpr hmA
    have hmp_m := hmp.iterate m
    conv_lhs => rw [← hmp_m.map_eq, Measure.map_apply hmp_m.measurable hmeas_img, hpre]
  have hwand_W : ∀ x ∈ W, ∀ m ≠ 0, f^[m] x ∉ W := fun x hx m hm hmem ↦
    hwand x hx.1 m hm hmem.1
  let W_stay : Set (SkewUnitIco × ℤ) := {x ∈ W | ∀ m : ℕ, f^[m] x ∈ B}
  have hm_stay : MeasurableSet W_stay := by
    have : W_stay = W ∩ ⋂ m : ℕ, f^[m] ⁻¹' B := by ext x; simp [W_stay]
    rw [this]
    exact hmW.inter (MeasurableSet.iInter fun m ↦ ((measurable_skewWalkMap α).iterate m) hmB)
  have hstay_zero : skewWalkMeasure W_stay = 0 := by
    by_contra hne
    have hdisj_stay : Pairwise (Disjoint on fun m : ℕ ↦ f^[m] '' W_stay) := by
      intro m₁ m₂ hne12
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      rcases lt_or_gt_of_ne hne12 with hlt | hgt
      · have hd : f^[m₂ - m₁] x₂ = x₁ := by
          apply hf_inj.iterate m₁
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
          exact heq
        exact hwand_W x₂ hx₂.1 (m₂ - m₁) (by omega) (hd ▸ hx₁.1)
      · have hd : f^[m₁ - m₂] x₁ = x₂ := by
          apply hf_inj.iterate m₂
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le]
          exact heq.symm
        exact hwand_W x₁ hx₁.1 (m₁ - m₂) (by omega) (hd ▸ hx₂.1)
    have hm_img : ∀ m : ℕ, MeasurableSet (f^[m] '' W_stay) := fun m ↦
      (hm_emb m).measurableSet_image.mpr hm_stay
    have hsub_B : (⋃ m : ℕ, f^[m] '' W_stay) ⊆ B := by
      rintro _ ⟨_, ⟨m, rfl⟩, x, hx, rfl⟩; exact hx.2 m
    have hsum_le : (∑' m : ℕ, skewWalkMeasure W_stay) ≤ skewWalkMeasure B := by
      calc
        (∑' m : ℕ, skewWalkMeasure W_stay)
            = ∑' m : ℕ, skewWalkMeasure (f^[m] '' W_stay) := by
                congr 1; ext m; exact (hf_iter_img m hm_stay).symm
        _ = skewWalkMeasure (⋃ m : ℕ, f^[m] '' W_stay) := (measure_iUnion hdisj_stay hm_img).symm
        _ ≤ skewWalkMeasure B := measure_mono hsub_B
    have hinf : (∑' _ : ℕ, skewWalkMeasure W_stay) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hne
    rw [hinf] at hsum_le
    exact not_lt_of_ge hsum_le (skewWalkMeasure_barrierBox_lt_top M N)
  let W_exit (m : ℕ) : Set (SkewUnitIco × ℤ) :=
    {x ∈ W | (∀ j ≤ m, f^[j] x ∈ B) ∧ f^[m + 1] x ∉ B}
  have hm_exit : ∀ m : ℕ, MeasurableSet (W_exit m) := fun m ↦ by
    have : W_exit m = W ∩ (⋂ j : Fin (m + 1), f^[j.1] ⁻¹' B) ∩ (f^[m + 1] ⁻¹' Bᶜ) := by
      ext x; simp only [W_exit, mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff, mem_sep_iff]
      refine ⟨fun ⟨hxW, hle, hnot⟩ ↦ ⟨⟨hxW, fun j ↦ hle j.1 (Nat.lt_succ_iff.mp j.2)⟩, hnot⟩,
        fun ⟨⟨hxW, hle⟩, hnot⟩ ↦ ⟨hxW, fun j hj ↦ hle ⟨j, Nat.lt_succ_of_le hj⟩, hnot⟩⟩
    rw [this]
    exact (hmW.inter (MeasurableSet.iInter fun (j : Fin (m + 1)) ↦
      ((measurable_skewWalkMap α).iterate j.1) hmB)).inter
        (((measurable_skewWalkMap α).iterate (m + 1)) hmB.compl)
  have hW_cover : W ⊆ W_stay ∪ ⋃ m : ℕ, W_exit m := fun x hxW ↦ by
    classical
    by_cases hstay : ∀ m : ℕ, f^[m] x ∈ B
    · exact Or.inl ⟨hxW, hstay⟩
    · push Not at hstay
      let k := Nat.find hstay
      have hk_spec : f^[k] x ∉ B := Nat.find_spec hstay
      have hk_pos : 0 < k := by
        by_contra hk0; have : k = 0 := by omega
        rw [this, Function.iterate_zero_apply] at hk_spec
        exact hk_spec (hWB hxW)
      refine Or.inr (mem_iUnion.mpr ⟨k - 1, hxW, fun j hj ↦ ?_, ?_⟩)
      · by_contra hjnot
        have := Nat.find_min' hstay hjnot
        omega
      · simpa [Nat.sub_add_cancel hk_pos] using hk_spec
  have hdisj_exit : Pairwise (Disjoint on fun m : ℕ ↦ f^[m] '' W_exit m) := by
    intro m₁ m₂ hne12
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    rcases lt_or_gt_of_ne hne12 with hlt | hgt
    · have hd : f^[m₂ - m₁] x₂ = x₁ := by
        apply hf_inj.iterate m₁
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
        exact heq
      exact hwand_W x₂ hx₂.1 (m₂ - m₁) (by omega) (hd ▸ hx₁.1)
    · have hd : f^[m₁ - m₂] x₁ = x₂ := by
        apply hf_inj.iterate m₂
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le]
        exact heq.symm
      exact hwand_W x₁ hx₁.1 (m₁ - m₂) (by omega) (hd ▸ hx₂.1)
  have hsub_exit : (⋃ m : ℕ, f^[m] '' W_exit m) ⊆ skewWalkExitSet α M N := by
    rintro _ ⟨_, ⟨m, rfl⟩, x, ⟨_, hle, hnot⟩, rfl⟩
    refine ⟨hle m le_rfl, ?_⟩
    simpa [Function.iterate_succ_apply', f] using hnot
  have hm_exit_img : ∀ m : ℕ, MeasurableSet (f^[m] '' W_exit m) := fun m ↦
    (hm_emb m).measurableSet_image.mpr (hm_exit m)
  have hW_bound : skewWalkMeasure W ≤
      ENNReal.ofReal (|Int.fract (α M) - 1 / 2| + |Int.fract (α N) - 1 / 2|) := by
    calc
      skewWalkMeasure W
          ≤ skewWalkMeasure (W_stay ∪ ⋃ m : ℕ, W_exit m) := measure_mono hW_cover
      _ ≤ skewWalkMeasure W_stay + skewWalkMeasure (⋃ m : ℕ, W_exit m) := measure_union_le _ _
      _ = skewWalkMeasure (⋃ m : ℕ, W_exit m) := by rw [hstay_zero, zero_add]
      _ ≤ ∑' m : ℕ, skewWalkMeasure (W_exit m) := measure_iUnion_le _
      _ = ∑' m : ℕ, skewWalkMeasure (f^[m] '' W_exit m) := by
            congr 1; ext m; exact (hf_iter_img m (hm_exit m)).symm
      _ = skewWalkMeasure (⋃ m : ℕ, f^[m] '' W_exit m) :=
            (measure_iUnion hdisj_exit hm_exit_img).symm
      _ ≤ skewWalkMeasure (skewWalkExitSet α M N) := measure_mono hsub_exit
      _ ≤ ENNReal.ofReal (|Int.fract (α M) - 1 / 2| + |Int.fract (α N) - 1 / 2|) :=
            skewWalkMeasure_exitSet_le α hMN
  have hdM : |Int.fract (α M) - 1 / 2| < c / 4 := by
    simpa [M, Metric.mem_ball, Real.dist_eq] using hM_dist
  have hdN : |Int.fract (α N) - 1 / 2| < c / 4 := by
    simpa [N, Metric.mem_ball, Real.dist_eq] using hN_dist
  have hsum_lt : |Int.fract (α M) - 1 / 2| + |Int.fract (α N) - 1 / 2| < c := by linarith
  have hc_eq : ENNReal.ofReal c = skewWalkMeasure W := ENNReal.ofReal_toReal hW_top
  have hlt_W : ENNReal.ofReal (|Int.fract (α M) - 1 / 2| + |Int.fract (α N) - 1 / 2|) <
      skewWalkMeasure W := by
    rw [← hc_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr hsum_lt
  exact not_lt_of_ge hW_bound hlt_W

/-! ### 3. Product-Measure Almost-Sure Recurrence and Simultaneous All-Slope Conservativity -/

/-- Infinite-product cylinder hitting lemma: for any probability measure `ν` and measurable event
`U` with `ν U ≠ 0`, `infinitePi (fun _ : ℤ ↦ ν)`-almost every bi-infinite sequence visits `U`
infinitely often along both `+∞` and `-∞`. -/
theorem ae_frequently_mem_infinitePi {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {U : Set Ω} (hmU : MeasurableSet U) (hνU : ν U ≠ 0) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℤ ↦ ν),
      (∃ᶠ n : ℕ in atTop, ω n ∈ U) ∧ (∃ᶠ n : ℕ in atTop, ω (-(n : ℤ)) ∈ U) := by
  let P := Measure.infinitePi (fun _ : ℤ ↦ ν)
  have hlt1 : ν Uᶜ < 1 := by
    rw [prob_compl_eq_one_sub hmU]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hνU
  have htail_pos : ∀ N₀ : ℕ, P {ω | ∀ n : ℕ, N₀ ≤ n → ω n ∉ U} = 0 := fun N₀ ↦ by
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) fun K ↦ ?_) zero_le
    let S : Finset ℤ := (Finset.range K).image fun i : ℕ ↦ ((N₀ + i : ℕ) : ℤ)
    have hcard : S.card = K := by
      rw [Finset.card_image_of_injective _ (fun i j hij ↦ by omega), Finset.card_range]
    have hsub : {ω : ℤ → Ω | ∀ n : ℕ, N₀ ≤ n → ω n ∉ U} ⊆ Set.pi S (fun _ ↦ Uᶜ) := by
      intro ω hω z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
      exact hω (N₀ + i) (Nat.le_add_right N₀ i)
    refine (measure_mono hsub).trans_eq ?_
    dsimp only [P]
    rw [Measure.infinitePi_pi _ (fun _ _ ↦ hmU.compl), Finset.prod_const, hcard]
  have htail_neg : ∀ N₀ : ℕ, P {ω | ∀ n : ℕ, N₀ ≤ n → ω (-(n : ℤ)) ∉ U} = 0 := fun N₀ ↦ by
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) fun K ↦ ?_) zero_le
    let S : Finset ℤ := (Finset.range K).image fun i : ℕ ↦ -(((N₀ + i + 1 : ℕ) : ℤ))
    have hcard : S.card = K := by
      rw [Finset.card_image_of_injective _ (fun i j hij ↦ by omega), Finset.card_range]
    have hsub : {ω : ℤ → Ω | ∀ n : ℕ, N₀ ≤ n → ω (-(n : ℤ)) ∉ U} ⊆ Set.pi S (fun _ ↦ Uᶜ) := by
      intro ω hω z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
      exact hω (N₀ + i + 1) (by omega)
    refine (measure_mono hsub).trans_eq ?_
    dsimp only [P]
    rw [Measure.infinitePi_pi _ (fun _ _ ↦ hmU.compl), Finset.prod_const, hcard]
  have hae_pos : ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, ω n ∈ U := by
    rw [ae_iff]
    have heq : {ω : ℤ → Ω | ¬ ∃ᶠ n : ℕ in atTop, ω n ∈ U} =
        ⋃ N₀ : ℕ, {ω | ∀ n : ℕ, N₀ ≤ n → ω n ∉ U} := by
      ext ω; simp [Filter.not_frequently, Filter.eventually_atTop]
    rw [heq]; exact measure_iUnion_null htail_pos
  have hae_neg : ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, ω (-(n : ℤ)) ∈ U := by
    rw [ae_iff]
    have heq : {ω : ℤ → Ω | ¬ ∃ᶠ n : ℕ in atTop, ω (-(n : ℤ)) ∈ U} =
        ⋃ N₀ : ℕ, {ω | ∀ n : ℕ, N₀ ≤ n → ω (-(n : ℤ)) ∉ U} := by
      ext ω; simp [Filter.not_frequently, Filter.eventually_atTop]
    rw [heq]; exact measure_iUnion_null htail_neg
  exact hae_pos.and hae_neg

/-- Almost-sure conservativity for i.i.d. uniform parameters in `[0, 1)^ℤ`. -/
theorem ae_conservative_skewWalkMap_infinitePi_uniform :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℤ ↦ skewUnitIcoMeasure),
      Conservative (skewWalkMap fun n ↦ (ω n).1) skewWalkMeasure := by
  have hball : ∀ k : ℕ, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℤ ↦ skewUnitIcoMeasure),
      (∃ᶠ n : ℕ in atTop, |(ω n).1 - 1 / 2| < 1 / (k + 2 : ℝ)) ∧
      (∃ᶠ n : ℕ in atTop, |(ω (-(n : ℤ))).1 - 1 / 2| < 1 / (k + 2 : ℝ)) := fun k ↦ by
    let r : ℝ := min (1 / (k + 2 : ℝ)) (1 / 4)
    have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
    let U : Set SkewUnitIco := {x | |x.1 - 1 / 2| < r}
    have hmU : MeasurableSet U :=
      measurableSet_lt (Continuous.measurable (by fun_prop)) measurable_const
    have hposU : skewUnitIcoMeasure U ≠ 0 := by
      rw [unitIcoMeasure_eq_image U]
      have hsub : Set.Ioo (1 / 2 - r) (1 / 2 + r) ⊆ (Subtype.val : SkewUnitIco → ℝ) '' U := by
        intro u hu
        have hr4 : r ≤ 1 / 4 := min_le_right _ _
        refine ⟨⟨u, by linarith [hu.1], by linarith [hu.2]⟩, ?_, rfl⟩
        change |u - 1 / 2| < r
        rw [abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      intro h0
      have h1 : volume (Set.Ioo (1 / 2 - r) (1 / 2 + r)) = 0 :=
        le_antisymm ((measure_mono hsub).trans (le_of_eq h0)) zero_le
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1; linarith
    filter_upwards [ae_frequently_mem_infinitePi skewUnitIcoMeasure hmU hposU] with ω ⟨hp, hn⟩
    have hr_le : r ≤ 1 / (k + 2 : ℝ) := min_le_left _ _
    exact ⟨hp.mono fun n h ↦ lt_of_lt_of_le h hr_le, hn.mono fun n h ↦ lt_of_lt_of_le h hr_le⟩
  rw [← ae_all_iff] at hball
  filter_upwards [hball] with ω hω
  refine conservative_skewWalkMap_of_mapClusterPt_half _ ?_ ?_
  · rw [mapClusterPt_iff_frequently]
    intro V hV
    obtain ⟨ε, hε, hballV⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hinv : 1 / (k + 2 : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hk' := (div_lt_iff₀ hε).mp hk
      nlinarith
    exact (hω k).1.mono fun n hn ↦ hballV (by
      rw [Metric.mem_ball, Real.dist_eq, Int.fract_eq_self.mpr ⟨(ω n).2.1, (ω n).2.2⟩]
      exact hn.trans hinv)
  · rw [mapClusterPt_iff_frequently]
    intro V hV
    obtain ⟨ε, hε, hballV⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hinv : 1 / (k + 2 : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hk' := (div_lt_iff₀ hε).mp hk
      nlinarith
    exact (hω k).2.mono fun n hn ↦ hballV (by
      rw [Metric.mem_ball, Real.dist_eq, Int.fract_eq_self.mpr ⟨(ω (-(n : ℤ))).2.1,
        (ω (-(n : ℤ))).2.2⟩]
      exact hn.trans hinv)

/-- Simultaneous all-slope conservativity for i.i.d. step heights whose law charges every open ball
meeting a half-line `[c, +∞)`. -/
theorem ae_forall_slope_conservative_skewWalkMap (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {c : ℝ} (hsupp : ∀ x ≥ c, ∀ r > 0, ν (Metric.ball x r) ≠ 0) :
    ∀ᵐ h ∂Measure.infinitePi (fun _ : ℤ ↦ ν),
      ∀ s : ℝ, Conservative (skewWalkMap fun n ↦ s * h n + 1 / 2) skewWalkMeasure := by
  have hrat : ∀ (q : ℚ) (k : ℕ), ∀ᵐ h ∂Measure.infinitePi (fun _ : ℤ ↦ ν),
      c ≤ (q : ℝ) →
      (∃ᶠ n : ℕ in atTop, |h n - (q : ℝ)| < 1 / (k + 1 : ℝ)) ∧
      (∃ᶠ n : ℕ in atTop, |h (-(n : ℤ)) - (q : ℝ)| < 1 / (k + 1 : ℝ)) := fun q k ↦ by
    by_cases hcq : c ≤ (q : ℝ)
    · have hne := hsupp (q : ℝ) hcq (1 / (k + 1 : ℝ)) (by positivity)
      filter_upwards [ae_frequently_mem_infinitePi ν Metric.isOpen_ball.measurableSet hne]
        with h ⟨hp, hn⟩ _
      exact ⟨hp.mono fun n hm ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hm,
             hn.mono fun n hm ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hm⟩
    · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hcq h)
  have hall : ∀ᵐ h ∂Measure.infinitePi (fun _ : ℤ ↦ ν),
      ∀ (q : ℚ) (k : ℕ), c ≤ (q : ℝ) →
        (∃ᶠ n : ℕ in atTop, |h n - (q : ℝ)| < 1 / (k + 1 : ℝ)) ∧
        (∃ᶠ n : ℕ in atTop, |h (-(n : ℤ)) - (q : ℝ)| < 1 / (k + 1 : ℝ)) := by
    rw [ae_all_iff]; intro q; rw [ae_all_iff]; exact hrat q
  filter_upwards [hall] with h hh s
  by_cases hs0 : s = 0
  · subst hs0
    have hf : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
      Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    refine conservative_skewWalkMap_of_mapClusterPt_half _ ?_ ?_ <;>
    · simp only [zero_mul, zero_add, hf]
      exact tendsto_const_nhds.mapClusterPt
  · have hcluster_x : ∀ x > c, MapClusterPt x atTop (fun n : ℕ ↦ h n) ∧
        MapClusterPt x atTop (fun n : ℕ ↦ h (-(n : ℤ))) := fun x hxc ↦ by
      constructor
      · rw [mapClusterPt_iff_frequently]
        intro V hV
        obtain ⟨ε, hε, hballV⟩ := Metric.mem_nhds_iff.mp hV
        let δ := min (ε / 2) ((x - c) / 2)
        have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - δ < x + δ by linarith)
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
        have hk_lt : 1 / (k + 1 : ℝ) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hδ).mp hk; nlinarith
        have hcq : c ≤ (q : ℝ) := by
          have : δ ≤ (x - c) / 2 := min_le_right _ _; linarith
        exact (hh q k hcq).1.mono fun n hn ↦ hballV (by
          rw [Metric.mem_ball, Real.dist_eq]
          have hδ2 : δ ≤ ε / 2 := min_le_left _ _
          have hqx : |(q : ℝ) - x| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
          have htri := abs_add_le (h n - (q : ℝ)) ((q : ℝ) - x)
          have hsum_eq : (h n - (q : ℝ)) + ((q : ℝ) - x) = h n - x := by ring
          rw [hsum_eq] at htri
          linarith)
      · rw [mapClusterPt_iff_frequently]
        intro V hV
        obtain ⟨ε, hε, hballV⟩ := Metric.mem_nhds_iff.mp hV
        let δ := min (ε / 2) ((x - c) / 2)
        have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - δ < x + δ by linarith)
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
        have hk_lt : 1 / (k + 1 : ℝ) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hδ).mp hk; nlinarith
        have hcq : c ≤ (q : ℝ) := by
          have : δ ≤ (x - c) / 2 := min_le_right _ _; linarith
        exact (hh q k hcq).2.mono fun n hn ↦ hballV (by
          rw [Metric.mem_ball, Real.dist_eq]
          have hδ2 : δ ≤ ε / 2 := min_le_left _ _
          have hqx : |(q : ℝ) - x| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
          have htri := abs_add_le (h (-(n : ℤ)) - (q : ℝ)) ((q : ℝ) - x)
          have hsum_eq : (h (-(n : ℤ)) - (q : ℝ)) + ((q : ℝ) - x) = h (-(n : ℤ)) - x := by ring
          rw [hsum_eq] at htri
          linarith)
    obtain ⟨m_nat, hm_gt⟩ := exists_nat_gt (|c| * |s| + 1)
    let m : ℤ := if 0 < s then (m_nat : ℤ) else -(m_nat : ℤ)
    let xStar : ℝ := (m : ℝ) / s
    have hxStar_gt : c < xStar := by
      by_cases hspos : 0 < s
      · simp only [xStar, m, hspos, ↓reduceIte, Int.cast_natCast]
        rw [lt_div_iff₀ hspos]
        have hcs : c * s ≤ |c| * |s| := by
          rw [← abs_mul]; exact le_abs_self (c * s)
        linarith
      · have hsneg : s < 0 := lt_of_le_of_ne (le_of_not_gt hspos) hs0
        simp only [xStar, m, hspos, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
        have habs : |s| = -s := abs_of_neg hsneg
        have hpos_ms : 0 < -s := neg_pos.mpr hsneg
        have hdiv_eq : (-(m_nat : ℝ)) / s = (m_nat : ℝ) / (-s) := by field_simp
        rw [hdiv_eq, lt_div_iff₀ hpos_ms, ← habs]
        have hcs : c * |s| ≤ |c| * |s| :=
          mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg s)
        linarith
    obtain ⟨hcp_pos, hcp_neg⟩ := hcluster_x xStar hxStar_gt
    have hcont_fract : ContinuousAt (fun t : ℝ ↦ Int.fract (s * t + 1 / 2)) xStar := by
      have hsx : s * xStar + 1 / 2 = (m : ℝ) + 1 / 2 := by
        dsimp [xStar]; field_simp
      have hev : (fun t : ℝ ↦ Int.fract (s * t + 1 / 2)) =ᶠ[𝓝 xStar]
          fun t ↦ s * t + 1 / 2 - (m : ℝ) := by
        have haff : Continuous fun t : ℝ ↦ s * t + 1 / 2 :=
          (continuous_const.mul continuous_id).add continuous_const
        have hopen : IsOpen {t : ℝ | (m : ℝ) < s * t + 1 / 2 ∧ s * t + 1 / 2 < (m : ℝ) + 1} :=
          (isOpen_lt continuous_const haff).inter (isOpen_lt haff continuous_const)
        have hmem : xStar ∈ {t : ℝ | (m : ℝ) < s * t + 1 / 2 ∧ s * t + 1 / 2 < (m : ℝ) + 1} := by
          simp only [Set.mem_ofPred, hsx]; constructor <;> linarith
        filter_upwards [hopen.mem_nhds hmem] with t ⟨ht1, ht2⟩
        rw [← Int.fract_sub_intCast _ m]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      exact (((continuous_const.mul continuous_id).add continuous_const).sub
        continuous_const).continuousAt.congr hev.symm
    have hval_fract : Int.fract (s * xStar + 1 / 2) = 1 / 2 := by
      have hsx : s * xStar + 1 / 2 = (1 / 2 : ℝ) + (m : ℝ) := by
        dsimp [xStar]; field_simp; ring
      rw [hsx, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    refine conservative_skewWalkMap_of_mapClusterPt_half _ ?_ ?_
    · have h := mapClusterPt_comp.mpr (hcont_fract.mapClusterPt hcp_pos)
      rwa [hval_fract] at h
    · have h := mapClusterPt_comp.mpr (hcont_fract.mapClusterPt hcp_neg)
      rwa [hval_fract] at h

/-! ### 4. Polish/Baire Parameter Space and `{1/3, 2/3}` Sharpness -/

/-- The half-open interval `SkewUnitIco = [0, 1)` is a Polish space as a `G_δ` subset of `ℝ`. -/
instance instPolishSpaceSkewUnitIco : PolishSpace SkewUnitIco := by
  have h_eq : Set.Ico (0 : ℝ) 1 = Set.Icc 0 1 ∩ {1}ᶜ := by
    ext x
    simp only [Set.mem_Ico, Set.mem_inter_iff, Set.mem_Icc, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨⟨h0, h1.le⟩, h1.ne⟩, fun ⟨⟨h0, h1⟩, hne⟩ ↦ ⟨h0, lt_of_le_of_ne h1 hne⟩⟩
  have hG : IsGδ (Set.Ico (0 : ℝ) 1) := by
    rw [h_eq]
    exact isClosed_Icc.isGδ.inter isOpen_compl_singleton.isGδ
  exact hG.polishSpace

/-- The countable product parameter space `ℤ → SkewUnitIco` (`[0, 1)^ℤ`) is a Baire space. -/
instance instBaireSpacePiSkewUnitIco : BaireSpace (ℤ → SkewUnitIco) := inferInstance

/-- Topological minimality of `skewWalkMap` for a parameter sequence `ω : ℤ → [0, 1)`: every
bilateral `ℤ`-orbit is dense in `[0, 1) × ℤ`. -/
def IsMinimalSkewWalk (ω : ℤ → SkewUnitIco) : Prop :=
  ∀ p : SkewUnitIco × ℤ, Dense (Set.range fun k : ℤ ↦
    ((skewWalkEquiv fun n ↦ (ω n).1 : Equiv.Perm (SkewUnitIco × ℤ)) ^ k) p)

@[simp]
theorem isMinimalSkewWalk_iff (ω : ℤ → SkewUnitIco) :
    IsMinimalSkewWalk ω ↔
      ∀ p : SkewUnitIco × ℤ, Dense (Set.range fun k : ℤ ↦
        ((skewWalkEquiv fun n ↦ (ω n).1 : Equiv.Perm (SkewUnitIco × ℤ)) ^ k) p) := Iff.rfl

/-- Whenever both the minimal parameter locus and the `skewWalkMeasure`-ergodic parameter locus are
residual in `[0, 1)^ℤ`, their intersection contains a nonempty dense `G_δ` subset of `[0, 1)^ℤ`. -/
theorem exists_dense_isGδ_minimal_ergodic_of_residual
    (h_min : {ω : ℤ → SkewUnitIco | IsMinimalSkewWalk ω} ∈ residual (ℤ → SkewUnitIco))
    (h_erg : {ω : ℤ → SkewUnitIco |
      Ergodic (skewWalkMap fun n ↦ (ω n).1) skewWalkMeasure} ∈ residual (ℤ → SkewUnitIco)) :
    ∃ G : Set (ℤ → SkewUnitIco), IsGδ G ∧ Dense G ∧ G.Nonempty ∧
      ∀ ω ∈ G, IsMinimalSkewWalk ω ∧ Ergodic (skewWalkMap fun n ↦ (ω n).1) skewWalkMeasure := by
  have hinter := Filter.inter_mem h_min h_erg
  obtain ⟨G, hG_sub, hG_gdelta, hG_dense⟩ := mem_residual.mp hinter
  have : Nonempty (ℤ → SkewUnitIco) := ⟨fun _ ↦ ⟨0, by norm_num, by norm_num⟩⟩
  exact ⟨G, hG_gdelta, hG_dense, hG_dense.nonempty, fun ω hω ↦ hG_sub hω⟩

/-- For the constant parameter sequence `α_n = 1/3`, every point `(x, n)` with `x ∈ [0, 1/6)`
drifts upward in three steps (`T^[3](x, n) = (x, n + 1)`) and every point with `x ∈ [1/6, 1/3)`
drifts downward in three steps (`T^[3](x, n) = (x, n - 1)`), so together with their modulo-`1/3`
images the entire fiber diverges linearly. -/
theorem skewWalkMap_const_one_third_three_step_drift (n : ℤ) (x : SkewUnitIco) :
    (x.1 < 1 / 6 → ((skewWalkMap fun _ ↦ (1 / 3 : ℝ))^[3]) (x, n) = (x, n + 1)) ∧
      (1 / 6 ≤ x.1 ∧ x.1 < 1 / 3 →
        ((skewWalkMap fun _ ↦ (1 / 3 : ℝ))^[3]) (x, n) = (x, n - 1)) := by
  have hx0 : 0 ≤ x.1 := x.2.1
  have htriple : ∀ _ : x.1 < 1 / 3,
      let x₁ := skewRotAdd (1 / 3 : ℝ) x
      let x₂ := skewRotAdd (1 / 3 : ℝ) x₁
      x₁.1 = x.1 + 1 / 3 ∧ x₂.1 = x.1 + 2 / 3 ∧ skewRotAdd (1 / 3 : ℝ) x₂ = x := by
    intro hlt x₁ x₂
    have hx₁ : x₁.1 = x.1 + 1 / 3 := by
      rw [skewRotAdd_val]; exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hx₂ : x₂.1 = x.1 + 2 / 3 := by
      rw [skewRotAdd_val, hx₁, show x.1 + 1 / 3 + 1 / 3 = x.1 + 2 / 3 by ring]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    refine ⟨hx₁, hx₂, Subtype.ext ?_⟩
    rw [skewRotAdd_val, hx₂, show x.1 + 2 / 3 + 1 / 3 = x.1 + ((1 : ℤ) : ℝ) by push_cast; ring,
      Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨hx0, x.2.2⟩
  let f := skewWalkMap fun _ ↦ (1 / 3 : ℝ)
  constructor
  · intro hx
    obtain ⟨hx₁, hx₂, hx₃⟩ := htriple (by linarith)
    let x₁ := skewRotAdd (1 / 3 : ℝ) x
    let x₂ := skewRotAdd (1 / 3 : ℝ) x₁
    have hs1 : f (x, n) = (x₁, n + 1) := by
      dsimp only [f]
      rw [skewWalkMap_apply, halfIntervalStep_of_lt (show x₁.1 < 1 / 2 by linarith)]
    have hs2 : f (x₁, n + 1) = (x₂, n) := by
      dsimp only [f]
      rw [skewWalkMap_apply, halfIntervalStep_of_ge (show 1 / 2 ≤ x₂.1 by linarith)]
      exact Prod.ext rfl (by omega)
    have hs3 : f (x₂, n) = (x, n + 1) := by
      dsimp only [f]
      rw [skewWalkMap_apply, hx₃, halfIntervalStep_of_lt (show x.1 < 1 / 2 by linarith)]
    change f (f (f (x, n))) = (x, n + 1)
    rw [hs1, hs2, hs3]
  · rintro ⟨hxge, hxlt⟩
    obtain ⟨hx₁, hx₂, hx₃⟩ := htriple hxlt
    let x₁ := skewRotAdd (1 / 3 : ℝ) x
    let x₂ := skewRotAdd (1 / 3 : ℝ) x₁
    have hs1 : f (x, n) = (x₁, n - 1) := by
      dsimp only [f]
      rw [skewWalkMap_apply, halfIntervalStep_of_ge (show 1 / 2 ≤ x₁.1 by linarith)]
      exact Prod.ext rfl (by omega)
    have hs2 : f (x₁, n - 1) = (x₂, n - 2) := by
      dsimp only [f]
      rw [skewWalkMap_apply, halfIntervalStep_of_ge (show 1 / 2 ≤ x₂.1 by linarith)]
      exact Prod.ext rfl (by omega)
    have hs3 : f (x₂, n - 2) = (x, n - 1) := by
      dsimp only [f]
      rw [skewWalkMap_apply, hx₃, halfIntervalStep_of_lt (show x.1 < 1 / 2 by linarith)]
      exact Prod.ext rfl (by omega)
    change f (f (f (x, n))) = (x, n - 1)
    rw [hs1, hs2, hs3]

/-- For the alternating `{1/3, 2/3}` parameter sequence `α_n = 2/3` (`Even n`), `α_n = 1/3`
(`¬ Even n`), every point `(x, 0)` with `x ∈ [0, 1/3) ∪ [1/2, 5/6)` (total Lebesgue measure `2/3`)
is periodic of period `2` (`T^[2](x, 0) = (x, 0)`), showing that at most `1/3` of level `0` can
diverge. -/
theorem skewWalkMap_alternating_thirds_period_two (x : SkewUnitIco)
    (hx : x.1 < 1 / 3 ∨ (1 / 2 ≤ x.1 ∧ x.1 < 5 / 6)) :
    ((skewWalkMap fun n ↦ if Even n then (2 / 3 : ℝ) else 1 / 3)^[2]) (x, 0) = (x, 0) := by
  let α : ℤ → ℝ := fun n ↦ if Even n then (2 / 3 : ℝ) else 1 / 3
  let f := skewWalkMap α
  have hα0 : α 0 = 2 / 3 := by simp [α]
  have hα1 : α 1 = 1 / 3 := by simp [α]
  have hαm1 : α (-1) = 1 / 3 := by
    have hnot : ¬ Even (-1 : ℤ) := by decide
    simp [α, hnot]
  have hx0 : 0 ≤ x.1 := x.2.1
  rcases hx with hxlt | ⟨hxge, hxlt⟩
  · let x₁ := skewRotAdd (2 / 3 : ℝ) x
    have hx₁ : x₁.1 = x.1 + 2 / 3 := by
      rw [skewRotAdd_val]; exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hx₂ : skewRotAdd (1 / 3 : ℝ) x₁ = x := by
      apply Subtype.ext
      rw [skewRotAdd_val, hx₁, show x.1 + 2 / 3 + 1 / 3 = x.1 + ((1 : ℤ) : ℝ) by push_cast; ring,
        Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨hx0, x.2.2⟩
    have hs1 : f (x, 0) = (x₁, -1) := by
      dsimp only [f]
      rw [skewWalkMap_apply, hα0, halfIntervalStep_of_ge (show 1 / 2 ≤ x₁.1 by linarith), zero_add]
    have hs2 : f (x₁, -1) = (x, 0) := by
      dsimp only [f]
      rw [skewWalkMap_apply, hαm1, hx₂, halfIntervalStep_of_lt (show x.1 < 1 / 2 by linarith)]
      exact Prod.ext rfl (by omega)
    change f (f (x, 0)) = (x, 0)
    rw [hs1, hs2]
  · let x₁ := skewRotAdd (2 / 3 : ℝ) x
    have hx₁ : x₁.1 = x.1 - 1 / 3 := by
      rw [skewRotAdd_val, show x.1 + 2 / 3 = (x.1 - 1 / 3) + ((1 : ℤ) : ℝ) by push_cast; ring,
        Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hx₂ : skewRotAdd (1 / 3 : ℝ) x₁ = x := by
      apply Subtype.ext
      rw [skewRotAdd_val, hx₁, show x.1 - 1 / 3 + 1 / 3 = x.1 by ring]
      exact Int.fract_eq_self.mpr ⟨hx0, x.2.2⟩
    have hs1 : f (x, 0) = (x₁, 1) := by
      dsimp only [f]
      rw [skewWalkMap_apply, hα0, halfIntervalStep_of_lt (show x₁.1 < 1 / 2 by linarith), zero_add]
    have hs2 : f (x₁, 1) = (x, 0) := by
      dsimp only [f]
      rw [skewWalkMap_apply, hα1, hx₂, halfIntervalStep_of_ge hxge]
      exact Prod.ext rfl (by omega)
    change f (f (x, 0)) = (x, 0)
    rw [hs1, hs2]

end Dynamics

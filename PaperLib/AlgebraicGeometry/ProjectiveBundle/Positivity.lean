module

public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Projective Bundle Positivity Cones, Kodaira's Lemma, and Höring–Liu–Shao Twists

This module develops positivity cone theory, the topological Kodaira lemma, finite-dimensional
full-rank subcone interiority, relative ampleness, and the Höring–Liu–Shao and Hsiao bigness
criteria for Grothendieck projectivized vector bundles $\Pi : \mathbb{P}(E) \to X$ directly on
canonical `ConvexCone`, `PointedCone`, and `LinearMap` carriers:

* **Topological convex-cone positivity and Kodaira's lemma**: positive-scalar interior stability,
  interior and open-cone closure absorption, and the two-way topological Kodaira characterization
  `mem_interior_closure_iff_exists_add_mem_ample`.
* **Finite-dimensional full-rank subcones**: interiority of positive linear combinations over
  spanning families via `LinearMap.isOpenMap_of_finiteDimensional`
  (`sum_mem_interior_convexCone_of_span_eq_top`, `sum_mem_interior_hull_of_span_eq_top`,
  `mem_interior_closure_of_pos_smul_eq_sum_add`).
* **Relative ampleness, Höring–Liu–Shao twist criterion, and Hsiao's toric criterion**: tautological
  twists `twistedTautological`, relative ampleness `IsRelativelyAmple`, integer ample twists
  (`IsRelativelyAmple.exists_nat_ample_twist_of_add_smul_mem`,
  `IsRelativelyAmple.exists_nat_ample_twist`), the Höring–Liu–Shao bigness criterion
  (`mem_interior_closure_of_isRelativelyAmple_of_twist_neg`,
  `mem_interior_closure_of_pos_smul_sub_pullback`), and Hsiao's toric ray criterion
  (`mem_interior_closure_of_ray_divisors`).
* **Quadrant and $\mathbb{P}^1$-bundle positivity witnesses**: concrete cones on $\mathbb{R}$ and
  $\mathbb{R} \times \mathbb{R}$, split tautological classes `splitZeta`, and relative-ampleness,
  bigness, boundary, and non-pseudo-effective witnesses.

## Main declarations

* `smul_mem_interior_convexCone`, `add_mem_interior_of_mem_convexCone`,
  `add_mem_interior_closure_convexCone`, `add_mem_of_isOpen_convexCone_of_mem_closure`,
  `mem_closure_of_pos_smul_mem_closure`, `exists_add_mem_ample_of_mem_interior_closure`,
  `mem_interior_closure_iff_exists_add_mem_ample`, `convexCone_sum_smul_mem_of_nonempty`,
  `sum_mem_interior_convexCone_of_span_eq_top`, `sum_mem_interior_hull_of_span_eq_top`,
  `mem_interior_closure_of_pos_smul_eq_sum_add`.
* `twistedTautological`, `IsRelativelyAmple`, `pullback_mem_closure_of_mapsTo`,
  `IsRelativelyAmple.exists_nat_ample_twist_of_add_smul_mem`,
  `IsRelativelyAmple.exists_nat_ample_twist`,
  `mem_interior_closure_of_isRelativelyAmple_of_twist_neg`,
  `mem_interior_closure_of_pos_smul_sub_pullback`, `mem_interior_closure_of_ray_divisors`.
* `posHalfLineCone`, `nonnegHalfLineCone`, `quadrantAmpleCone`, `quadrantEffectiveCone`,
  `interior_closure_quadrantEffectiveCone`, `splitZeta`, `isRelativelyAmple_splitZeta`,
  `not_isRelativelyAmple_one_neg_one`, `not_isRelativelyAmple_zero`,
  `splitZeta_one_mem_interior_closure`, `splitZeta_zero_mem_closure`,
  `splitZeta_zero_not_mem_interior_closure`, `splitZeta_neg_one_not_mem_closure`.
-/

public section

open Set

namespace AlgebraicGeometry.ProjectiveBundle

/-! ### 1. Topological convex-cone positivity, Kodaira's lemma, and full-rank subcones -/

section TopologicalConePositivity

/-- Scaling an interior point of a real convex cone $K$ by $c > 0$ stays in $\mathrm{int}(K)$. -/
theorem smul_mem_interior_convexCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousConstSMul ℝ E] (K : ConvexCone ℝ E) {c : ℝ} (hc : 0 < c)
    {x : E} (hx : x ∈ interior (K : Set E)) : c • x ∈ interior (K : Set E) := by
  refine interior_maximal ?_
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩
  rintro _ ⟨z, hz, rfl⟩; exact K.smul_mem hc (interior_subset hz)

/-- Translating $x \in \mathrm{int}(K)$ by any element $y \in K$ stays in $\mathrm{int}(K)$. -/
theorem add_mem_interior_of_mem_convexCone {E : Type*} [AddCommGroup E] [SMul ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (K : ConvexCone ℝ E)
    {x : E} (hx : x ∈ interior (K : Set E)) {y : E} (hy : y ∈ K) :
    x + y ∈ interior (K : Set E) := by
  refine interior_maximal ?_ ((Homeomorph.addRight y).isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩
  rintro _ ⟨z, hz, rfl⟩; exact K.add_mem (interior_subset hz) hy

/-- Adding $y \in \overline{\mathrm{eff}}$ to $x \in \mathrm{int}(\overline{\mathrm{eff}})$ remains
in $\mathrm{int}(\overline{\mathrm{eff}})$ via `ConvexCone.closure`. -/
theorem add_mem_interior_closure_convexCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]
    (eff : ConvexCone ℝ E) {x : E} (hx : x ∈ interior (closure (eff : Set E)))
    {y : E} (hy : y ∈ closure (eff : Set E)) : x + y ∈ interior (closure (eff : Set E)) :=
  add_mem_interior_of_mem_convexCone eff.closure hx hy

/-- Kleiman open-cone absorption: if $K$ is open, $x \in K$, and $y \in \overline{K}$, then
$x + y \in K$. -/
theorem add_mem_of_isOpen_convexCone_of_mem_closure {E : Type*} [AddCommGroup E] [SMul ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {K : ConvexCone ℝ E}
    (hOpen : IsOpen (K : Set E)) {x : E} (hx : x ∈ K) {y : E} (hy : y ∈ closure (K : Set E)) :
    x + y ∈ K := by
  have hyU : y ∈ (fun z ↦ x + y - z) ⁻¹' (K : Set E) := by
    change x + y - y ∈ (K : Set E); simpa [add_sub_cancel_right] using hx
  obtain ⟨z, hzU, hzK⟩ :=
    mem_closure_iff.mp hy _ (hOpen.preimage (continuous_const.sub continuous_id)) hyU
  simpa [sub_add_cancel] using K.add_mem hzU hzK

/-- Positive-multiple pseudo-effectiveness: if $0 < m$ and $m \cdot z \in \overline{\mathrm{eff}}$,
then $z \in \overline{\mathrm{eff}}$. -/
theorem mem_closure_of_pos_smul_mem_closure {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul ℝ E]
    (eff : ConvexCone ℝ E) {m : ℝ} (hm : 0 < m) {z : E} (hz : m • z ∈ closure (eff : Set E)) :
    z ∈ closure (eff : Set E) :=
  (eff.closure.smul_mem_iff hm).mp hz

/-- Forward direction of Kodaira's lemma: if `amp` is a nonempty open convex cone and
$d \in \mathrm{int}(\overline{\mathrm{eff}})$, then $d = e + a$ for some $e \in \mathrm{eff}$ and
$a \in \mathrm{amp}$. -/
theorem exists_add_mem_ample_of_mem_interior_closure {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {amp eff : ConvexCone ℝ E} (hOpen : IsOpen (amp : Set E)) (hNe : ∃ a₀ : E, a₀ ∈ amp)
    {d : E} (hd : d ∈ interior (closure (eff : Set E))) :
    ∃ e ∈ eff, ∃ a ∈ amp, d = e + a := by
  obtain ⟨a₀, ha₀⟩ := hNe
  have hcont : Continuous (fun t : ℝ ↦ d - t • a₀) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_interior (s := closure (eff : Set E)).preimage hcont).mem_nhds
      (x := (0 : ℝ)) (by simpa using hd))
  have ht_pos : 0 < δ / 2 := half_pos hδ
  have ht_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hδ
  have hd_sub : d - (δ / 2) • a₀ ∈ closure (eff : Set E) := interior_subset (hball ht_mem)
  have h_in_V : d - (δ / 2) • a₀ ∈ (fun x ↦ d - x) ⁻¹' (amp : Set E) := by
    change d - (d - (δ / 2) • a₀) ∈ (amp : Set E)
    simpa [sub_sub_cancel] using amp.smul_mem ht_pos ha₀
  obtain ⟨e, heV, he_eff⟩ :=
    mem_closure_iff.mp hd_sub _ (hOpen.preimage (continuous_const.sub continuous_id)) h_in_V
  exact ⟨e, he_eff, d - e, heV, (add_sub_cancel e d).symm⟩

/-- **Topological Kodaira's Lemma**: if `amp` is open, nonempty, and contained in
$\overline{\mathrm{eff}}$, then $d \in \mathrm{int}(\overline{\mathrm{eff}})$ if and only if
$d = e + a$ for some $e \in \mathrm{eff}$ and $a \in \mathrm{amp}$. -/
theorem mem_interior_closure_iff_exists_add_mem_ample {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {amp eff : ConvexCone ℝ E} (hOpen : IsOpen (amp : Set E))
    (hSub : (amp : Set E) ⊆ closure (eff : Set E)) (hNe : ∃ a₀ : E, a₀ ∈ amp) (d : E) :
    d ∈ interior (closure (eff : Set E)) ↔ ∃ e ∈ eff, ∃ a ∈ amp, d = e + a := by
  refine ⟨exists_add_mem_ample_of_mem_interior_closure hOpen hNe, ?_⟩
  rintro ⟨e, he, a, ha, rfl⟩
  rw [add_comm]
  exact add_mem_interior_closure_convexCone eff
    (interior_maximal hSub hOpen ha) (subset_closure he)

end TopologicalConePositivity

section FullRankSubcones

/-- Strictly positive linear combinations over a nonempty `Finset` belong to any real
`ConvexCone`. -/
theorem convexCone_sum_smul_mem_of_nonempty {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (K : ConvexCone ℝ E) {s : Finset ι} (hs : s.Nonempty) {v : ι → E} (hv : ∀ i ∈ s, v i ∈ K)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) : ∑ i ∈ s, w i • v i ∈ K := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using K.smul_mem (hw a (Finset.mem_singleton_self a)) (hv a (Finset.mem_singleton_self a))
  | cons a t hat _ ih =>
    rw [Finset.sum_cons]
    exact K.add_mem
      (K.smul_mem (hw a (Finset.mem_cons_self a t)) (hv a (Finset.mem_cons_self a t)))
      (ih (fun i hi ↦ hv i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hw i (Finset.mem_cons_of_mem hi)))

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [Fintype ι]

/-- In a finite-dimensional real Hausdorff topological vector space $E$, if $v : \iota \to E$
($\iota$ nonempty) lies in $K$ and spans $E$, then $\sum_i c_i v_i \in \mathrm{int}(K)$ for all
$c_i > 0$. -/
theorem sum_mem_interior_convexCone_of_span_eq_top [Nonempty ι] (K : ConvexCone ℝ E) {v : ι → E}
    (hv : ∀ i, v i ∈ K) (hspan : Submodule.span ℝ (Set.range v) = ⊤) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) : (∑ i, c i • v i) ∈ interior (K : Set E) := by
  let Φ : (ι → ℝ) →ₗ[ℝ] E :=
    { toFun := fun w ↦ ∑ i, w i • v i
      map_add' := fun w₁ w₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r w ↦ by simp [mul_smul, Finset.smul_sum] }
  have hSurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; classical exact ⟨Pi.single i 1, by simp [Φ, Pi.single_apply]⟩
  let U : Set (ι → ℝ) := {w | ∀ i, 0 < w i}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : ι, {w : ι → ℝ | 0 < w i} by ext w; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  refine interior_maximal ?_ (Φ.isOpenMap_of_finiteDimensional hSurj U hU_open) ⟨c, hc, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact convexCone_sum_smul_mem_of_nonempty K Finset.univ_nonempty (fun i _ ↦ hv i) (fun i _ ↦ hw i)

/-- If $v : \iota \to E$ spans $E$ over $\mathbb{R}$ and $c_i > 0$ for all $i$, then
$\sum_i c_i v_i$ lies in the interior of `PointedCone.hull ℝ (Set.range v)`. -/
theorem sum_mem_interior_hull_of_span_eq_top {v : ι → E}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    (∑ i, c i • v i) ∈ interior (PointedCone.hull ℝ (Set.range v) : Set E) := by
  by_cases hne : Nonempty ι
  · exact sum_mem_interior_convexCone_of_span_eq_top
      (PointedCone.hull ℝ (Set.range v)).toConvexCone
      (fun i ↦ PointedCone.subset_hull (mem_range_self i)) hspan hc
  · rw [not_nonempty_iff] at hne
    have hbot : (⊤ : Submodule ℝ E) = ⊥ := by
      rw [← hspan, Set.range_eq_empty v, Submodule.span_empty]
    have hSub : Subsingleton E := subsingleton_iff.mpr fun x y ↦ by
      rw [(Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.mem_top : x ∈ (⊥ : Submodule ℝ E)),
        (Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.mem_top : y ∈ (⊥ : Submodule ℝ E))]
    have huniv : (PointedCone.hull ℝ (Set.range v) : Set E) = Set.univ := by
      ext x; simp [hSub.elim x 0, (PointedCone.hull ℝ (Set.range v)).zero_mem]
    simp [huniv]

/-- Full-rank subcone interiority with remainder: if $v_i \in \overline{\mathrm{eff}}$ span $E$,
$R \in \overline{\mathrm{eff}}$, $0 < k$, $0 < c_i$, and $k \cdot z = (\sum_i c_i v_i) + R$, then
$z \in \mathrm{int}(\overline{\mathrm{eff}})$. -/
theorem mem_interior_closure_of_pos_smul_eq_sum_add [Nonempty ι] (eff : ConvexCone ℝ E)
    {v : ι → E} (hv : ∀ i, v i ∈ closure (eff : Set E))
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    {R : E} (hR : R ∈ closure (eff : Set E)) {k : ℝ} (hk : 0 < k) {z : E}
    (hz : k • z = (∑ i, c i • v i) + R) : z ∈ interior (closure (eff : Set E)) := by
  have hsum := sum_mem_interior_convexCone_of_span_eq_top eff.closure hv hspan hc
  have hkz : k • z ∈ interior (closure (eff : Set E)) :=
    hz ▸ add_mem_interior_closure_convexCone eff hsum hR
  simpa [inv_smul_smul₀ hk.ne'] using
    smul_mem_interior_convexCone eff.closure (inv_pos.mpr hk) hkz

end FullRankSubcones

/-! ### 2. Relative ampleness, Höring–Liu–Shao twist criterion, and Hsiao's toric criterion -/

section RelativeAmplenessDefs

variable {EX EW : Type*} [AddCommMonoid EX] [AddCommMonoid EW] [Module ℝ EX] [Module ℝ EW]

/-- Twisted tautological divisor class $\zeta_D := \zeta + \Pi^* D$ on $\mathbb{P}(E)$. -/
def twistedTautological (pullback : EX →ₗ[ℝ] EW) (ζ : EW) (D : EX) : EW := ζ + pullback D

/-- Unfolding lemma for `twistedTautological`: $\zeta_D = \zeta + \Pi^* D$. -/
@[simp, grind =]
lemma twistedTautological_apply (pullback : EX →ₗ[ℝ] EW) (ζ : EW) (D : EX) :
    twistedTautological pullback ζ D = ζ + pullback D := by rfl

/-- Twisting $\zeta$ by $0 \in E_X$ leaves $\zeta$ unchanged. -/
lemma twistedTautological_zero (pullback : EX →ₗ[ℝ] EW) (ζ : EW) :
    twistedTautological pullback ζ 0 = ζ := by simp

/-- Twisting $\zeta$ by $D_1 + D_2$ adds $\Pi^* D_2$ to $\zeta_{D_1}$. -/
lemma twistedTautological_add (pullback : EX →ₗ[ℝ] EW) (ζ : EW) (D₁ D₂ : EX) :
    twistedTautological pullback ζ (D₁ + D₂) =
      twistedTautological pullback ζ D₁ + pullback D₂ := by simp [add_assoc]

/-- Relative ampleness of $\zeta \in E_W$ along $\Pi^* : E_X \to_{\mathbb{R}} E_W$: for every
$A \in \mathrm{amp}_X$, there exists $\alpha > 0$ with $\zeta + \alpha \Pi^* A \in
\mathrm{amp}_W$. -/
def IsRelativelyAmple (ampX : ConvexCone ℝ EX) (ampW : ConvexCone ℝ EW)
    (pullback : EX →ₗ[ℝ] EW) (ζ : EW) : Prop :=
  ∀ A ∈ ampX, ∃ α : ℝ, 0 < α ∧ ζ + α • pullback A ∈ ampW

/-- Characterization of `IsRelativelyAmple`: every $A \in \mathrm{amp}_X$ admits $\alpha > 0$
with $\zeta + \alpha \Pi^* A \in \mathrm{amp}_W$. -/
@[grind =]
lemma isRelativelyAmple_iff (ampX : ConvexCone ℝ EX) (ampW : ConvexCone ℝ EW)
    (pullback : EX →ₗ[ℝ] EW) (ζ : EW) :
    IsRelativelyAmple ampX ampW pullback ζ ↔
      ∀ A ∈ ampX, ∃ α : ℝ, 0 < α ∧ ζ + α • pullback A ∈ ampW := by rfl

/-- Any continuous linear pullback sending `effX` into `effW` sends $\overline{\mathrm{eff}_X}$
into $\overline{\mathrm{eff}_W}$. -/
theorem pullback_mem_closure_of_mapsTo [TopologicalSpace EX] [TopologicalSpace EW]
    {effX : ConvexCone ℝ EX} {effW : ConvexCone ℝ EW} {pullback : EX →ₗ[ℝ] EW}
    (hCont : Continuous pullback) (hMaps : Set.MapsTo pullback (effX : Set EX) (effW : Set EW))
    {D : EX} (hD : D ∈ closure (effX : Set EX)) : pullback D ∈ closure (effW : Set EW) :=
  closure_mono hMaps.image_subset (image_closure_subset_closure_image hCont ⟨D, hD, rfl⟩)

end RelativeAmplenessDefs

section HoringLiuShaoAndHsiao

/-- Adding $\Pi^* D$ to the negatively twisted tautological class $\zeta_{-D}$ recovers $\zeta$. -/
lemma twistedTautological_neg_add {EX EW : Type*} [AddCommGroup EX] [AddCommGroup EW]
    [Module ℝ EX] [Module ℝ EW] (pullback : EX →ₗ[ℝ] EW) (ζ : EW) (D : EX) :
    twistedTautological pullback ζ (-D) + pullback D = ζ := by simp

/-- If $\zeta$ is relatively ample, $A \in \mathrm{amp}_X$, and $\mathrm{amp}_W$ absorbs positive
scalar multiples of $\Pi^* A$, then $\zeta + m \Pi^* A \in \mathrm{amp}_W$ for some integer
$m \ge 1$. -/
theorem IsRelativelyAmple.exists_nat_ample_twist_of_add_smul_mem {EX EW : Type*}
    [AddCommMonoid EX] [AddCommGroup EW] [Module ℝ EX] [Module ℝ EW]
    {ampX : ConvexCone ℝ EX} {ampW : ConvexCone ℝ EW} {pullback : EX →ₗ[ℝ] EW} {ζ : EW}
    (hRel : IsRelativelyAmple ampX ampW pullback ζ) {A : EX} (hA : A ∈ ampX)
    (hAbsorb : ∀ w ∈ ampW, ∀ c : ℝ, 0 < c → w + c • pullback A ∈ ampW) :
    ∃ m : ℕ, 0 < m ∧ ζ + (m : ℝ) • pullback A ∈ ampW := by
  obtain ⟨α, hα, hAmp⟩ := hRel A hA
  obtain ⟨m, hm⟩ := exists_nat_gt α
  have hSum := hAbsorb (ζ + α • pullback A) hAmp ((m : ℝ) - α) (sub_pos.mpr hm)
  refine ⟨m, Nat.cast_pos.mp (lt_trans hα hm), ?_⟩
  rwa [add_assoc, ← add_smul, add_sub_cancel] at hSum

/-- If $\zeta$ is relatively ample, `ampW` is open, $A \in \mathrm{amp}_X$, and
$\Pi^* A \in \overline{\mathrm{amp}_W}$, then $\zeta + m \Pi^* A \in \mathrm{amp}_W$ for some
integer $m \ge 1$. -/
theorem IsRelativelyAmple.exists_nat_ample_twist {EX EW : Type*} [AddCommMonoid EX]
    [AddCommGroup EW] [Module ℝ EX] [Module ℝ EW] [TopologicalSpace EW]
    [IsTopologicalAddGroup EW] [ContinuousConstSMul ℝ EW]
    {ampX : ConvexCone ℝ EX} {ampW : ConvexCone ℝ EW} {pullback : EX →ₗ[ℝ] EW} {ζ : EW}
    (hRel : IsRelativelyAmple ampX ampW pullback ζ) (hOpenW : IsOpen (ampW : Set EW))
    {A : EX} (hA : A ∈ ampX) (hPull : pullback A ∈ closure (ampW : Set EW)) :
    ∃ m : ℕ, 0 < m ∧ ζ + (m : ℝ) • pullback A ∈ ampW :=
  hRel.exists_nat_ample_twist_of_add_smul_mem hA fun _ hw _ hc ↦
    add_mem_of_isOpen_convexCone_of_mem_closure hOpenW hw (ampW.closure.smul_mem hc hPull)

variable {EX EW : Type*} [AddCommGroup EX] [AddCommGroup EW] [Module ℝ EX] [Module ℝ EW]
  [TopologicalSpace EX] [TopologicalSpace EW] [IsTopologicalAddGroup EX] [ContinuousSMul ℝ EX]
  [IsTopologicalAddGroup EW] [ContinuousConstSMul ℝ EW]
  {ampX effX : ConvexCone ℝ EX} {ampW effW : ConvexCone ℝ EW} {pullback : EX →ₗ[ℝ] EW} {ζ : EW}

/-- **Höring–Liu–Shao Twist Criterion**: if $D \in \mathrm{int}(\overline{\mathrm{eff}_X})$ and
$\zeta + \Pi^*(-D) \in \overline{\mathrm{eff}_W}$ for a relatively ample class $\zeta$, then
$\zeta \in \mathrm{int}(\overline{\mathrm{eff}_W})$. -/
theorem mem_interior_closure_of_isRelativelyAmple_of_twist_neg
    (hOpenX : IsOpen (ampX : Set EX)) (hNeX : ∃ A₀ : EX, A₀ ∈ ampX)
    (hOpenW : IsOpen (ampW : Set EW)) (hSubW : (ampW : Set EW) ⊆ closure (effW : Set EW))
    (hPullEff : Set.MapsTo pullback (effX : Set EX) (effW : Set EW))
    (hRel : IsRelativelyAmple ampX ampW pullback ζ)
    {D : EX} (hPeff : twistedTautological pullback ζ (-D) ∈ closure (effW : Set EW))
    (hBigD : D ∈ interior (closure (effX : Set EX))) :
    ζ ∈ interior (closure (effW : Set EW)) := by
  obtain ⟨F, hF, A, hA, rfl⟩ := exists_add_mem_ample_of_mem_interior_closure hOpenX hNeX hBigD
  obtain ⟨α, hα, hAmpW⟩ := hRel A hA
  have hPeffSub : ζ - pullback (F + A) ∈ closure (effW : Set EW) := by
    simpa [sub_eq_add_neg] using hPeff
  have hRem : α • (ζ - pullback (F + A)) + α • pullback F ∈ closure (effW : Set EW) :=
    effW.closure.add_mem (effW.closure.smul_mem hα hPeffSub)
      (effW.closure.smul_mem hα (subset_closure (hPullEff hF)))
  have hSumBig := add_mem_interior_closure_convexCone effW
    (interior_maximal hSubW hOpenW hAmpW) hRem
  have hIdent : (ζ + α • pullback A) + (α • (ζ - pullback (F + A)) + α • pullback F) =
      (1 + α) • ζ := by rw [map_add, smul_sub, smul_add, add_smul, one_smul]; abel
  rw [hIdent] at hSumBig
  have hpos : 0 < 1 + α := by linarith
  simpa [inv_smul_smul₀ hpos.ne'] using
    smul_mem_interior_convexCone effW.closure (inv_pos.mpr hpos) hSumBig

/-- **Scaled Höring–Liu–Shao Twist Criterion**: if $0 < m$,
$D \in \mathrm{int}(\overline{\mathrm{eff}_X})$, and $m \zeta - \Pi^* D \in
\overline{\mathrm{eff}_W}$, then $\zeta \in \mathrm{int}(\overline{\mathrm{eff}_W})$. -/
theorem mem_interior_closure_of_pos_smul_sub_pullback
    (hOpenX : IsOpen (ampX : Set EX)) (hNeX : ∃ A₀ : EX, A₀ ∈ ampX)
    (hOpenW : IsOpen (ampW : Set EW)) (hSubW : (ampW : Set EW) ⊆ closure (effW : Set EW))
    (hPullEff : Set.MapsTo pullback (effX : Set EX) (effW : Set EW))
    (hRel : IsRelativelyAmple ampX ampW pullback ζ)
    {m : ℝ} (hm : 0 < m) {D : EX} (hPeff : m • ζ - pullback D ∈ closure (effW : Set EW))
    (hBigD : D ∈ interior (closure (effX : Set EX))) :
    ζ ∈ interior (closure (effW : Set EW)) := by
  have hm_inv : 0 < m⁻¹ := inv_pos.mpr hm
  have hTwist : twistedTautological pullback ζ (-(m⁻¹ • D)) ∈ closure (effW : Set EW) := by
    rw [twistedTautological_apply, map_neg, ← sub_eq_add_neg, map_smul]
    simpa [smul_sub, inv_smul_smul₀ hm.ne'] using effW.closure.smul_mem hm_inv hPeff
  exact mem_interior_closure_of_isRelativelyAmple_of_twist_neg hOpenX hNeX hOpenW hSubW
    hPullEff hRel hTwist (smul_mem_interior_convexCone effX.closure hm_inv hBigD)

/-- **Hsiao's Toric Ray Bigness Criterion**: if $\zeta - \Pi^* D_i \in \overline{\mathrm{eff}_W}$
for a nonempty finite family $(D_i)_{i \in \iota}$ and $\sum_i c_i D_i \in
\mathrm{int}(\overline{\mathrm{eff}_X})$ with $c_i > 0$, then
$\zeta \in \mathrm{int}(\overline{\mathrm{eff}_W})$. -/
theorem mem_interior_closure_of_ray_divisors {ι : Type*} [Fintype ι] [Nonempty ι]
    (hOpenX : IsOpen (ampX : Set EX)) (hNeX : ∃ A₀ : EX, A₀ ∈ ampX)
    (hOpenW : IsOpen (ampW : Set EW)) (hSubW : (ampW : Set EW) ⊆ closure (effW : Set EW))
    (hPullEff : Set.MapsTo pullback (effX : Set EX) (effW : Set EW))
    (hRel : IsRelativelyAmple ampX ampW pullback ζ)
    {D : ι → EX} {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hRay : ∀ i, ζ - pullback (D i) ∈ closure (effW : Set EW))
    (hBig : (∑ i, c i • D i) ∈ interior (closure (effX : Set EX))) :
    ζ ∈ interior (closure (effW : Set EW)) := by
  have hsum_peff : ∑ i : ι, c i • (ζ - pullback (D i)) ∈ closure (effW : Set EW) :=
    convexCone_sum_smul_mem_of_nonempty effW.closure Finset.univ_nonempty
      (fun i _ ↦ hRay i) (fun i _ ↦ hc i)
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← map_smul,
    ← map_sum] at hsum_peff
  exact mem_interior_closure_of_pos_smul_sub_pullback hOpenX hNeX hOpenW hSubW hPullEff hRel
    (Finset.sum_pos (fun i _ ↦ hc i) Finset.univ_nonempty) hsum_peff hBig

end HoringLiuShaoAndHsiao

/-! ### 3. Domain-authentic quadrant and $\mathbb{P}^1$-bundle positivity witnesses -/

section QuadrantAndSplitBundleWitnesses

/-- Open positive half-line $(0, \infty) \subseteq \mathbb{R}$ as a `ConvexCone`. -/
def posHalfLineCone : ConvexCone ℝ ℝ where
  carrier := Ioi 0
  smul_mem' _ hc _ hx := by simp only [mem_Ioi] at hx ⊢; exact mul_pos hc hx
  add_mem' _ hx _ hy := by simp only [mem_Ioi] at hx hy ⊢; exact add_pos hx hy

/-- The underlying set of `posHalfLineCone` is `Ioi 0`. -/
lemma posHalfLineCone_def : (posHalfLineCone : Set ℝ) = Ioi 0 := by rfl

/-- Membership in `posHalfLineCone` is strict positivity $0 < x$. -/
@[simp, grind =] lemma mem_posHalfLineCone_iff (x : ℝ) : x ∈ posHalfLineCone ↔ 0 < x := mem_Ioi

/-- The positive half-line cone `posHalfLineCone` is open in $\mathbb{R}$. -/
lemma isOpen_posHalfLineCone : IsOpen (posHalfLineCone : Set ℝ) := isOpen_Ioi

/-- Closed nonnegative half-line $[0, \infty) \subseteq \mathbb{R}$ as a `ConvexCone`. -/
def nonnegHalfLineCone : ConvexCone ℝ ℝ where
  carrier := Ici 0
  smul_mem' _ hc _ hx := by simp only [mem_Ici] at hx ⊢; exact mul_nonneg hc.le hx
  add_mem' _ hx _ hy := by simp only [mem_Ici] at hx hy ⊢; exact add_nonneg hx hy

/-- The underlying set of `nonnegHalfLineCone` is `Ici 0`. -/
lemma nonnegHalfLineCone_def : (nonnegHalfLineCone : Set ℝ) = Ici 0 := by rfl

/-- Membership in `nonnegHalfLineCone` is nonnegativity $0 \le x$. -/
@[simp, grind =] lemma mem_nonnegHalfLineCone_iff (x : ℝ) : x ∈ nonnegHalfLineCone ↔ 0 ≤ x :=
  mem_Ici

/-- The nonnegative half-line cone `nonnegHalfLineCone` is closed in $\mathbb{R}$. -/
lemma isClosed_nonnegHalfLineCone : IsClosed (nonnegHalfLineCone : Set ℝ) := isClosed_Ici

/-- The closure of `nonnegHalfLineCone` is `nonnegHalfLineCone` itself. -/
@[simp] lemma closure_nonnegHalfLineCone :
    closure (nonnegHalfLineCone : Set ℝ) = (nonnegHalfLineCone : Set ℝ) :=
  isClosed_nonnegHalfLineCone.closure_eq

/-- The interior of `nonnegHalfLineCone` equals `posHalfLineCone`. -/
@[simp] lemma interior_nonnegHalfLineCone :
    interior (nonnegHalfLineCone : Set ℝ) = (posHalfLineCone : Set ℝ) := by
  rw [nonnegHalfLineCone_def, posHalfLineCone_def]; exact interior_Ici

/-- The interior of the closure of `nonnegHalfLineCone` equals `posHalfLineCone`. -/
lemma interior_closure_nonnegHalfLineCone :
    interior (closure (nonnegHalfLineCone : Set ℝ)) = (posHalfLineCone : Set ℝ) := by
  simp

/-- Open first quadrant $(0, \infty)^2 \subseteq \mathbb{R} \times \mathbb{R}$ as a `ConvexCone`. -/
def quadrantAmpleCone : ConvexCone ℝ (ℝ × ℝ) where
  carrier := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  smul_mem' _ hc _ hp := by
    simp only [mem_prod, mem_Ioi] at hp ⊢; exact ⟨mul_pos hc hp.1, mul_pos hc hp.2⟩
  add_mem' _ hp _ hq := by
    simp only [mem_prod, mem_Ioi] at hp hq ⊢; exact ⟨add_pos hp.1 hq.1, add_pos hp.2 hq.2⟩

/-- The underlying set of `quadrantAmpleCone` is `Ioi 0 ×ˢ Ioi 0`. -/
lemma quadrantAmpleCone_def :
    (quadrantAmpleCone : Set (ℝ × ℝ)) = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by rfl

/-- Membership in `quadrantAmpleCone` holds iff both coordinates are strictly positive. -/
@[simp, grind =] lemma mem_quadrantAmpleCone_iff (p : ℝ × ℝ) :
    p ∈ quadrantAmpleCone ↔ 0 < p.1 ∧ 0 < p.2 := by
  change p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ↔ _; simp

/-- The first-quadrant ample cone `quadrantAmpleCone` is open in $\mathbb{R} \times \mathbb{R}$. -/
lemma isOpen_quadrantAmpleCone : IsOpen (quadrantAmpleCone : Set (ℝ × ℝ)) :=
  isOpen_Ioi.prod isOpen_Ioi

/-- Closed first quadrant $[0, \infty)^2 \subseteq \mathbb{R} \times \mathbb{R}$ as a
`ConvexCone`. -/
def quadrantEffectiveCone : ConvexCone ℝ (ℝ × ℝ) where
  carrier := Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)
  smul_mem' _ hc _ hp := by
    simp only [mem_prod, mem_Ici] at hp ⊢; exact ⟨mul_nonneg hc.le hp.1, mul_nonneg hc.le hp.2⟩
  add_mem' _ hp _ hq := by
    simp only [mem_prod, mem_Ici] at hp hq ⊢; exact ⟨add_nonneg hp.1 hq.1, add_nonneg hp.2 hq.2⟩

/-- The underlying set of `quadrantEffectiveCone` is `Ici 0 ×ˢ Ici 0`. -/
lemma quadrantEffectiveCone_def :
    (quadrantEffectiveCone : Set (ℝ × ℝ)) = Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by rfl

/-- Membership in `quadrantEffectiveCone` holds iff both coordinates are nonnegative. -/
@[simp, grind =] lemma mem_quadrantEffectiveCone_iff (p : ℝ × ℝ) :
    p ∈ quadrantEffectiveCone ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := mem_prod

/-- The first-quadrant effective cone `quadrantEffectiveCone` is closed in
$\mathbb{R} \times \mathbb{R}$. -/
lemma isClosed_quadrantEffectiveCone : IsClosed (quadrantEffectiveCone : Set (ℝ × ℝ)) :=
  isClosed_Ici.prod isClosed_Ici

/-- The closure of `quadrantEffectiveCone` is `quadrantEffectiveCone` itself. -/
@[simp] lemma closure_quadrantEffectiveCone :
    closure (quadrantEffectiveCone : Set (ℝ × ℝ)) = (quadrantEffectiveCone : Set (ℝ × ℝ)) :=
  isClosed_quadrantEffectiveCone.closure_eq

/-- The interior of `quadrantEffectiveCone` equals `quadrantAmpleCone`. -/
@[simp] lemma interior_quadrantEffectiveCone :
    interior (quadrantEffectiveCone : Set (ℝ × ℝ)) = (quadrantAmpleCone : Set (ℝ × ℝ)) := by
  rw [quadrantEffectiveCone_def, quadrantAmpleCone_def, interior_prod_eq, interior_Ici]

/-- The interior of the closure of `quadrantEffectiveCone` equals `quadrantAmpleCone`. -/
theorem interior_closure_quadrantEffectiveCone :
    interior (closure (quadrantEffectiveCone : Set (ℝ × ℝ))) =
      (quadrantAmpleCone : Set (ℝ × ℝ)) := by
  simp

/-- Tautological hyperplane class $\zeta_a = (a, 1) \in \mathbb{R} \times \mathbb{R}$ of
$\mathcal{O}_{\mathbb{P}^1}(a) \oplus \mathcal{O}_{\mathbb{P}^1}$. -/
def splitZeta (a : ℝ) : ℝ × ℝ := (a, 1)

/-- Unfolding lemma for `splitZeta`: `splitZeta a = (a, 1)`. -/
@[simp, grind =] lemma splitZeta_apply (a : ℝ) : splitZeta a = (a, 1) := by rfl

/-- For every $a \in \mathbb{R}$, `splitZeta a` is relatively ample along `LinearMap.inl ℝ ℝ ℝ`. -/
theorem isRelativelyAmple_splitZeta (a : ℝ) :
    IsRelativelyAmple posHalfLineCone quadrantAmpleCone (LinearMap.inl ℝ ℝ ℝ) (splitZeta a) := by
  intro A hA
  rw [mem_posHalfLineCone_iff] at hA
  refine ⟨(|a| + 1) / A, div_pos (by positivity) hA, ?_⟩
  rw [mem_quadrantAmpleCone_iff]
  simp only [splitZeta_apply, LinearMap.inl_apply, Prod.smul_mk, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, mul_zero, add_zero]
  exact ⟨by rw [div_mul_cancel₀ _ hA.ne']; linarith [neg_abs_le a], zero_lt_one⟩

/-- Non-tautology witness: the perturbed class $(1, -1) \in \mathbb{R} \times \mathbb{R}$ is not
relatively ample along `LinearMap.inl ℝ ℝ ℝ`. -/
theorem not_isRelativelyAmple_one_neg_one :
    ¬ IsRelativelyAmple posHalfLineCone quadrantAmpleCone (LinearMap.inl ℝ ℝ ℝ) (1, -1) := by
  intro hRel
  obtain ⟨α, _, hAmp⟩ := hRel 1 (by simp)
  rw [mem_quadrantAmpleCone_iff] at hAmp
  have h2 := hAmp.2
  simp only [LinearMap.inl_apply, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.snd_add,
    add_zero] at h2
  linarith

/-- Non-tautology witness: $(0, 0) \in \mathbb{R} \times \mathbb{R}$ is not relatively ample. -/
theorem not_isRelativelyAmple_zero :
    ¬ IsRelativelyAmple posHalfLineCone quadrantAmpleCone (LinearMap.inl ℝ ℝ ℝ) 0 := by
  intro hRel
  obtain ⟨α, _, hAmp⟩ := hRel 1 (by simp)
  rw [mem_quadrantAmpleCone_iff] at hAmp
  have h2 := hAmp.2; simp at h2

/-- Positive bigness witness: `splitZeta 1` lies in `interior (closure quadrantEffectiveCone)`. -/
theorem splitZeta_one_mem_interior_closure :
    splitZeta 1 ∈ interior (closure (quadrantEffectiveCone : Set (ℝ × ℝ))) := by
  rw [interior_closure_quadrantEffectiveCone, SetLike.mem_coe, mem_quadrantAmpleCone_iff]; norm_num

/-- Boundary pseudo-effective witness: `splitZeta 0` lies in `closure quadrantEffectiveCone`. -/
theorem splitZeta_zero_mem_closure :
    splitZeta 0 ∈ closure (quadrantEffectiveCone : Set (ℝ × ℝ)) := by
  rw [closure_quadrantEffectiveCone, SetLike.mem_coe, mem_quadrantEffectiveCone_iff]; norm_num

/-- Boundary non-bigness witness: `splitZeta 0` is not in
`interior (closure quadrantEffectiveCone)`. -/
theorem splitZeta_zero_not_mem_interior_closure :
    splitZeta 0 ∉ interior (closure (quadrantEffectiveCone : Set (ℝ × ℝ))) := by
  rw [interior_closure_quadrantEffectiveCone, SetLike.mem_coe, mem_quadrantAmpleCone_iff]; norm_num

/-- Negative witness: `splitZeta (-1)` is not in `closure quadrantEffectiveCone`. -/
theorem splitZeta_neg_one_not_mem_closure :
    splitZeta (-1) ∉ closure (quadrantEffectiveCone : Set (ℝ × ℝ)) := by
  rw [closure_quadrantEffectiveCone, SetLike.mem_coe, mem_quadrantEffectiveCone_iff]; norm_num

end QuadrantAndSplitBundleWitnesses

end AlgebraicGeometry.ProjectiveBundle

end

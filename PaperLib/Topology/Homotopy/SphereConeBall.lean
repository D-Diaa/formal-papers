module

public import PaperLib.AlgebraicTopology.SingularHomology.MappingCone
public import PaperLib.Topology.Constructions.AdjunctionSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unreduced Cone over a Sphere, Closed-Ball Adjunction Spaces, and Radial Collar Equivalence

This module relates the unreduced cone and mapping cone of a continuous map out of the unit
sphere $S(E) = \{x \in E \mid \|x\| = 1\}$ in a finite-dimensional real normed space $E$ to the
closed unit ball $D(E) = \{x \in E \mid \|x\| \le 1\}$ and closed-ball adjunction spaces
$D(E) \cup_f Y$, and constructs an explicit radial-collar homotopy equivalence between
$D(E) \cup_f Y$ and $D(E) \cup_g Y$ from a homotopy $H \colon f \simeq g$.

## Main declarations

- `TauCeti.TopologicalCone.sphereHomeomorphClosedBall`: canonical homeomorphism
  $\mathrm{C}(S(E)) \simeqₜ D(E)$ sending the apex to $0$ and $(t, u)$ to $t \cdot u$, covering both
  nontrivial and subsingleton normed spaces $E$.
- `TopologicalSpace.ClosedBallAdjunctionSpace`: the adjunction space $D(E) \cup_f Y$ obtained by
  attaching $D(E)$ to $Y$ along $S(E) \subseteq D(E)$ via $f \colon S(E) \to Y$, with canonical maps
  `inl`, `inr`, universal descent `desc` and `descContinuousMap`, boundary identification
  `inl_apply_of_mem_sphere`, induction principle `ind`, extensionality `hom_ext`, and `CompactSpace`
  instance.
- `TauCeti.MappingCone.homeomorphClosedBallAdjunction`: canonical homeomorphism
  $\mathrm{C}_f \simeqₜ D(E) \cup_f Y$ for $f \in C(S(E), Y)$.
- `TopologicalSpace.ClosedBallAdjunctionSpace.collarHomotopyMap` and
  `TopologicalSpace.ClosedBallAdjunctionSpace.collarHomotopyEquiv`: explicit radial-collar map and
  homotopy equivalence $D(E) \cup_f Y \simeqₕ D(E) \cup_g Y$ induced by $H \colon f \simeq g$.
- `TopologicalSpace.ClosedBallAdjunctionSpace.collarRawFormula_not_wellDefined_on_sphere_zero`:
  counterexample over $\mathbb{R}^1$ showing that replacing the reversed collar parameter
  $2 - 2\|x\|$ with $2\|x\| - 1$ violates boundary gluing along $S(E)$.
-/

public section

noncomputable section

open ContinuousMap Filter Function Metric Set Topology unitInterval

private lemma norm_smul_unitInterval_coe_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : unitInterval) (u : Metric.sphere (0 : E) 1) :
    ‖(t : ℝ) • (u : E)‖ = (t : ℝ) := by
  rw [norm_smul, Real.norm_of_nonneg t.2.1, mem_sphere_zero_iff_norm.mp u.2, mul_one]

private lemma norm_inv_smul_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma two_nsmul_eq_two_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : E) :
    (2 : ℕ) • x = (2 : ℝ) • x := by
  rw [two_nsmul, two_smul]

private lemma compactSpace_mappingCone {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] (f : C(X, Y)) : CompactSpace (TauCeti.MappingCone f) :=
  ⟨by
    have hq := TauCeti.MappingCone.isQuotientMap_sumElim (f := f)
    rw [← Set.range_eq_univ.mpr hq.surjective]
    exact isCompact_range hq.continuous⟩

/-! ### 1. Unreduced Cone over the Unit Sphere -/

namespace TauCeti.TopologicalCone

private def coneToClosedBallMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C(TauCeti.TopologicalCone (Metric.sphere (0 : E) 1), Metric.closedBall (0 : E) 1) :=
  TauCeti.MappingCone.lift ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    ⟨fun p ↦ ⟨(p.1 : ℝ) • (p.2 : E), by
        rw [mem_closedBall_zero_iff, norm_smul_unitInterval_coe_sphere]; exact p.1.2.2⟩,
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
    ⟨fun u ↦ ⟨(u : E), Metric.sphere_subset_closedBall u.2⟩, continuous_subtype_val.subtype_mk _⟩
    (fun _ ↦ Subtype.ext (zero_smul ℝ _)) (fun _ ↦ Subtype.ext (one_smul ℝ _))

private lemma coneToClosedBallMap_apex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    coneToClosedBallMap E (TauCeti.TopologicalCone.apex (Metric.sphere (0 : E) 1)) =
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
  rw [coneToClosedBallMap, TauCeti.TopologicalCone.apex_def]
  exact TauCeti.MappingCone.lift_apex _ _

private lemma coneToClosedBallMap_mkCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : unitInterval × Metric.sphere (0 : E) 1) :
    coneToClosedBallMap E (TauCeti.TopologicalCone.mkCone (Metric.sphere (0 : E) 1) p) =
      ⟨(p.1 : ℝ) • (p.2 : E), by
        rw [mem_closedBall_zero_iff, norm_smul_unitInterval_coe_sphere]; exact p.1.2.2⟩ := by
  rw [coneToClosedBallMap, TauCeti.TopologicalCone.mkCone_def]
  exact TauCeti.MappingCone.lift_mkCyl _ _ p

private lemma coneToClosedBallMap_inclBase (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Metric.sphere (0 : E) 1) :
    coneToClosedBallMap E (TauCeti.TopologicalCone.inclBase (Metric.sphere (0 : E) 1) u) =
      ⟨(u : E), Metric.sphere_subset_closedBall u.2⟩ := by
  rw [coneToClosedBallMap, TauCeti.TopologicalCone.inclBase_def]
  exact TauCeti.MappingCone.lift_mkBase _ _ u

private lemma bijective_coneToClosedBallMap (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Function.Bijective (coneToClosedBallMap E) := by
  refine ⟨?_, ?_⟩
  · rcases subsingleton_or_nontrivial E with _ | _
    · intro z₁ z₂ _
      have hempty : IsEmpty (Metric.sphere (0 : E) 1) := ⟨fun u ↦ by
        have h1 : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
        have h0 : (u : E) = 0 := Subsingleton.elim _ _
        simp [h0] at h1⟩
      induction z₁ using TauCeti.MappingCone.ind with
      | hapex =>
        induction z₂ using TauCeti.MappingCone.ind with
        | hapex => rfl
        | hcyl q => exact hempty.elim q.2
        | hbase u => exact hempty.elim u
      | hcyl q => exact hempty.elim q.2
      | hbase u => exact hempty.elim u
    · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
      let u₀ : Metric.sphere (0 : E) 1 := ⟨‖v₀‖⁻¹ • v₀, norm_inv_smul_mem_sphere hv₀⟩
      have hex : ∀ z : TauCeti.TopologicalCone (Metric.sphere (0 : E) 1),
          ∃ p : unitInterval × Metric.sphere (0 : E) 1,
            z = TauCeti.TopologicalCone.mkCone _ p := fun z ↦ by
        induction z using TauCeti.MappingCone.ind with
        | hapex =>
          exact ⟨(0, u₀), (TauCeti.TopologicalCone.apex_def _).symm.trans
            (TauCeti.TopologicalCone.mkCone_zero u₀).symm⟩
        | hcyl p => exact ⟨p, (DFunLike.congr_fun (TauCeti.TopologicalCone.mkCone_def _) p).symm⟩
        | hbase u =>
          exact ⟨(1, u), (DFunLike.congr_fun (TauCeti.TopologicalCone.inclBase_def _) u).symm.trans
            (TauCeti.TopologicalCone.mkCone_one u).symm⟩
      intro z₁ z₂ h
      obtain ⟨⟨t₁, u₁⟩, rfl⟩ := hex z₁
      obtain ⟨⟨t₂, u₂⟩, rfl⟩ := hex z₂
      rw [coneToClosedBallMap_mkCone, coneToClosedBallMap_mkCone] at h
      have hval : (t₁ : ℝ) • (u₁ : E) = (t₂ : ℝ) • (u₂ : E) := congrArg Subtype.val h
      have ht : t₁ = t₂ := Subtype.ext <| by
        simpa [norm_smul_unitInterval_coe_sphere] using congrArg norm hval
      subst ht
      by_cases ht0 : (t₁ : ℝ) = 0
      · have h0 : t₁ = 0 := Subtype.ext ht0; subst h0; simp
      · have hu : u₁ = u₂ := Subtype.ext (smul_right_injective E ht0 hval); subst hu; rfl
  · intro x
    by_cases hx : (x : E) = 0
    · refine ⟨TauCeti.TopologicalCone.apex _, Subtype.ext ?_⟩
      rw [coneToClosedBallMap_apex]; exact hx.symm
    · refine ⟨TauCeti.TopologicalCone.mkCone _
        (⟨‖(x : E)‖, norm_nonneg _, mem_closedBall_zero_iff.mp x.2⟩,
          ⟨‖(x : E)‖⁻¹ • (x : E), norm_inv_smul_mem_sphere hx⟩), Subtype.ext ?_⟩
      rw [coneToClosedBallMap_mkCone]
      change ‖(x : E)‖ • (‖(x : E)‖⁻¹ • (x : E)) = (x : E)
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

/-- Canonical homeomorphism `TauCeti.TopologicalCone (Metric.sphere (0 : E) 1) ≃ₜ
Metric.closedBall (0 : E) 1` sending the cone apex to `0` and `(t, u)` to `t • u`. -/
def sphereHomeomorphClosedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    TauCeti.TopologicalCone (Metric.sphere (0 : E) 1) ≃ₜ Metric.closedBall (0 : E) 1 :=
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : CompactSpace (TauCeti.TopologicalCone (Metric.sphere (0 : E) 1)) :=
    compactSpace_mappingCone (ContinuousMap.id _)
  (coneToClosedBallMap E).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (coneToClosedBallMap E) (bijective_coneToClosedBallMap E))

/-- Evaluating `sphereHomeomorphClosedBall` at the cone apex yields `0`. -/
@[simp, grind =]
theorem sphereHomeomorphClosedBall_apex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    sphereHomeomorphClosedBall (TauCeti.TopologicalCone.apex (Metric.sphere (0 : E) 1)) =
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ :=
  coneToClosedBallMap_apex E

/-- Evaluating `sphereHomeomorphClosedBall` at `mkCone _ (t, u)` yields `t • u`. -/
@[simp, grind =]
theorem sphereHomeomorphClosedBall_mkCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : unitInterval × Metric.sphere (0 : E) 1) :
    sphereHomeomorphClosedBall (TauCeti.TopologicalCone.mkCone (Metric.sphere (0 : E) 1) p) =
      ⟨(p.1 : ℝ) • (p.2 : E), by
        rw [mem_closedBall_zero_iff, norm_smul_unitInterval_coe_sphere]; exact p.1.2.2⟩ :=
  coneToClosedBallMap_mkCone E p

/-- Evaluating `sphereHomeomorphClosedBall` at `inclBase _ u` yields `u`. -/
@[simp, grind =]
theorem sphereHomeomorphClosedBall_inclBase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u : Metric.sphere (0 : E) 1) :
    sphereHomeomorphClosedBall (TauCeti.TopologicalCone.inclBase (Metric.sphere (0 : E) 1) u) =
      ⟨(u : E), Metric.sphere_subset_closedBall u.2⟩ :=
  coneToClosedBallMap_inclBase E u

/-- Applying the inverse of `sphereHomeomorphClosedBall` to `0` returns the cone apex. -/
@[simp, grind =]
theorem sphereHomeomorphClosedBall_symm_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    (sphereHomeomorphClosedBall (E := E)).symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩ =
      TauCeti.TopologicalCone.apex (Metric.sphere (0 : E) 1) :=
  (sphereHomeomorphClosedBall (E := E)).symm_apply_eq.mpr
    (sphereHomeomorphClosedBall_apex (E := E)).symm

/-- Applying the inverse of `sphereHomeomorphClosedBall` to `t • u` returns `mkCone _ (t, u)`. -/
@[simp, grind =]
theorem sphereHomeomorphClosedBall_symm_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (t : unitInterval) (u : Metric.sphere (0 : E) 1) :
    (sphereHomeomorphClosedBall (E := E)).symm
        ⟨(t : ℝ) • (u : E), by
          rw [mem_closedBall_zero_iff, norm_smul_unitInterval_coe_sphere]; exact t.2.2⟩ =
      TauCeti.TopologicalCone.mkCone (Metric.sphere (0 : E) 1) (t, u) :=
  (sphereHomeomorphClosedBall (E := E)).symm_apply_eq.mpr
    (sphereHomeomorphClosedBall_mkCone (E := E) (t, u)).symm

/-- Applying the inverse of `sphereHomeomorphClosedBall` to a sphere point `u` returns
`inclBase _ u`. -/
@[simp, grind =]
theorem sphereHomeomorphClosedBall_symm_coe_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (u : Metric.sphere (0 : E) 1) :
    (sphereHomeomorphClosedBall (E := E)).symm ⟨(u : E), Metric.sphere_subset_closedBall u.2⟩ =
      TauCeti.TopologicalCone.inclBase (Metric.sphere (0 : E) 1) u :=
  (sphereHomeomorphClosedBall (E := E)).symm_apply_eq.mpr
    (sphereHomeomorphClosedBall_inclBase (E := E) u).symm

/-- Explicit polar-coordinate formula for `(sphereHomeomorphClosedBall).symm` away from `0`. -/
theorem sphereHomeomorphClosedBall_symm_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {x : Metric.closedBall (0 : E) 1} (hx : (x : E) ≠ 0) :
    (sphereHomeomorphClosedBall (E := E)).symm x =
      TauCeti.TopologicalCone.mkCone (Metric.sphere (0 : E) 1)
        (⟨‖(x : E)‖, norm_nonneg _, mem_closedBall_zero_iff.mp x.2⟩,
          ⟨‖(x : E)‖⁻¹ • (x : E), by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩) := by
  refine (sphereHomeomorphClosedBall (E := E)).symm_apply_eq.mpr ?_
  rw [sphereHomeomorphClosedBall_mkCone]
  refine Subtype.ext ?_
  change (x : E) = ‖(x : E)‖ • (‖(x : E)‖⁻¹ • (x : E))
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

end TauCeti.TopologicalCone

/-! ### 2. Closed-Ball Adjunction Space -/

namespace TopologicalSpace

open PaperLib.TopologicalSpace (AdjunctionSpace)

/-- The adjunction space $D(E) \cup_f Y$ obtained by gluing the closed unit ball
`Metric.closedBall (0 : E) 1` to `Y` along `Metric.sphere (0 : E) 1` via `f`. -/
abbrev ClosedBallAdjunctionSpace (E : Type*) [NormedAddCommGroup E]
    {Y : Type*} (f : Metric.sphere (0 : E) 1 → Y) : Type _ :=
  PaperLib.TopologicalSpace.AdjunctionSpace
    {x : Metric.closedBall (0 : E) 1 | (x : E) ∈ Metric.sphere (0 : E) 1}
    (fun x ↦ f ⟨x.1, x.2⟩)

namespace ClosedBallAdjunctionSpace

variable {E : Type*} [NormedAddCommGroup E] {Y : Type*}

/-- Canonical inclusion of `Metric.closedBall (0 : E) 1` into `ClosedBallAdjunctionSpace E f`. -/
@[expose]
def inl (f : Metric.sphere (0 : E) 1 → Y) :
    Metric.closedBall (0 : E) 1 → ClosedBallAdjunctionSpace E f :=
  AdjunctionSpace.inl _ _

/-- Definitional expansion of `ClosedBallAdjunctionSpace.inl`. -/
lemma inl_def (f : Metric.sphere (0 : E) 1 → Y) :
    inl f = AdjunctionSpace.inl
      {x : Metric.closedBall (0 : E) 1 | (x : E) ∈ Metric.sphere (0 : E) 1}
      (fun x ↦ f ⟨x.1, x.2⟩) := rfl

/-- Continuity of `ClosedBallAdjunctionSpace.inl`. -/
theorem continuous_inl [TopologicalSpace Y] (f : Metric.sphere (0 : E) 1 → Y) :
    Continuous (inl f) :=
  AdjunctionSpace.continuous_inl _ _

/-- Canonical inclusion of the base space `Y` into `ClosedBallAdjunctionSpace E f`. -/
@[expose]
def inr (f : Metric.sphere (0 : E) 1 → Y) : Y → ClosedBallAdjunctionSpace E f :=
  AdjunctionSpace.inr _ _

/-- Definitional expansion of `ClosedBallAdjunctionSpace.inr`. -/
lemma inr_def (f : Metric.sphere (0 : E) 1 → Y) :
    inr f = AdjunctionSpace.inr
      {x : Metric.closedBall (0 : E) 1 | (x : E) ∈ Metric.sphere (0 : E) 1}
      (fun x ↦ f ⟨x.1, x.2⟩) := rfl

/-- Continuity of `ClosedBallAdjunctionSpace.inr`. -/
theorem continuous_inr [TopologicalSpace Y] (f : Metric.sphere (0 : E) 1 → Y) :
    Continuous (inr f) :=
  AdjunctionSpace.continuous_inr _ _

/-- Injectivity of `ClosedBallAdjunctionSpace.inr`. -/
theorem injective_inr (f : Metric.sphere (0 : E) 1 → Y) : Function.Injective (inr f) :=
  AdjunctionSpace.injective_inr _ _

/-- Boundary gluing identity in `ClosedBallAdjunctionSpace E f`. -/
theorem inl_apply_of_mem_sphere (f : Metric.sphere (0 : E) 1 → Y)
    {x : Metric.closedBall (0 : E) 1} (hx : (x : E) ∈ Metric.sphere (0 : E) 1) :
    inl f x = inr f (f ⟨(x : E), hx⟩) :=
  AdjunctionSpace.inl_coe_eq_inr
    {x : Metric.closedBall (0 : E) 1 | (x : E) ∈ Metric.sphere (0 : E) 1}
    (fun x ↦ f ⟨x.1, x.2⟩) ⟨x, hx⟩

/-- Simplification of `inl f` on a sphere point coerced into the closed unit ball. -/
@[simp, grind =]
theorem inl_coe_sphere (f : Metric.sphere (0 : E) 1 → Y) (u : Metric.sphere (0 : E) 1) :
    inl f ⟨(u : E), Metric.sphere_subset_closedBall u.2⟩ = inr f (f u) :=
  inl_apply_of_mem_sphere f u.2

/-- Component induction principle on `ClosedBallAdjunctionSpace E f`. -/
lemma ind {f : Metric.sphere (0 : E) 1 → Y}
    {motive : ClosedBallAdjunctionSpace E f → Prop}
    (hinl : ∀ x : Metric.closedBall (0 : E) 1, motive (inl f x))
    (hinr : ∀ y : Y, motive (inr f y)) (z : ClosedBallAdjunctionSpace E f) : motive z :=
  AdjunctionSpace.induction_on z hinl hinr

/-- Universal descent of functions out of `ClosedBallAdjunctionSpace E f`. -/
@[expose]
def desc {Z : Type*} (f : Metric.sphere (0 : E) 1 → Y)
    (gX : Metric.closedBall (0 : E) 1 → Z) (gY : Y → Z)
    (h : ∀ (x : Metric.closedBall (0 : E) 1) (hx : (x : E) ∈ Metric.sphere (0 : E) 1),
      gX x = gY (f ⟨(x : E), hx⟩)) : ClosedBallAdjunctionSpace E f → Z :=
  AdjunctionSpace.desc _ _ gX gY (fun a ↦ h a.1 a.2)

/-- Definitional expansion of `ClosedBallAdjunctionSpace.desc`. -/
lemma desc_def {Z : Type*} (f : Metric.sphere (0 : E) 1 → Y)
    (gX : Metric.closedBall (0 : E) 1 → Z) (gY : Y → Z)
    (h : ∀ (x : Metric.closedBall (0 : E) 1) (hx : (x : E) ∈ Metric.sphere (0 : E) 1),
      gX x = gY (f ⟨(x : E), hx⟩)) :
    desc f gX gY h = AdjunctionSpace.desc
      {x : Metric.closedBall (0 : E) 1 | (x : E) ∈ Metric.sphere (0 : E) 1}
      (fun x ↦ f ⟨x.1, x.2⟩) gX gY (fun a ↦ h a.1 a.2) := rfl

/-- Evaluating `ClosedBallAdjunctionSpace.desc` on `inl f x`. -/
@[simp, grind =]
lemma desc_inl {Z : Type*} (f : Metric.sphere (0 : E) 1 → Y)
    (gX : Metric.closedBall (0 : E) 1 → Z) (gY : Y → Z)
    (h : ∀ (x : Metric.closedBall (0 : E) 1) (hx : (x : E) ∈ Metric.sphere (0 : E) 1),
      gX x = gY (f ⟨(x : E), hx⟩)) (x : Metric.closedBall (0 : E) 1) :
    desc f gX gY h (inl f x) = gX x :=
  AdjunctionSpace.desc_inl _ _ gX gY (fun a ↦ h a.1 a.2) x

/-- Evaluating `ClosedBallAdjunctionSpace.desc` on `inr f y`. -/
@[simp, grind =]
lemma desc_inr {Z : Type*} (f : Metric.sphere (0 : E) 1 → Y)
    (gX : Metric.closedBall (0 : E) 1 → Z) (gY : Y → Z)
    (h : ∀ (x : Metric.closedBall (0 : E) 1) (hx : (x : E) ∈ Metric.sphere (0 : E) 1),
      gX x = gY (f ⟨(x : E), hx⟩)) (y : Y) :
    desc f gX gY h (inr f y) = gY y :=
  AdjunctionSpace.desc_inr _ _ gX gY (fun a ↦ h a.1 a.2) y

/-- Continuity of `ClosedBallAdjunctionSpace.desc`. -/
theorem continuous_desc [TopologicalSpace Y] {Z : Type*} [TopologicalSpace Z]
    (f : Metric.sphere (0 : E) 1 → Y)
    {gX : Metric.closedBall (0 : E) 1 → Z} {gY : Y → Z}
    (h : ∀ (x : Metric.closedBall (0 : E) 1) (hx : (x : E) ∈ Metric.sphere (0 : E) 1),
      gX x = gY (f ⟨(x : E), hx⟩)) (hgX : Continuous gX) (hgY : Continuous gY) :
    Continuous (desc f gX gY h) :=
  AdjunctionSpace.continuous_desc (fun a ↦ h a.1 a.2) hgX hgY

/-- Universal descent of continuous maps out of `ClosedBallAdjunctionSpace E f`. -/
@[expose]
def descContinuousMap [TopologicalSpace Y] {Z : Type*} [TopologicalSpace Z]
    (f : Metric.sphere (0 : E) 1 → Y)
    (gX : C(Metric.closedBall (0 : E) 1, Z)) (gY : C(Y, Z))
    (h : ∀ (x : Metric.closedBall (0 : E) 1) (hx : (x : E) ∈ Metric.sphere (0 : E) 1),
      gX x = gY (f ⟨(x : E), hx⟩)) : C(ClosedBallAdjunctionSpace E f, Z) :=
  AdjunctionSpace.descContinuousMap _ _ gX gY (fun a ↦ h a.1 a.2)

/-- Definitional expansion of `ClosedBallAdjunctionSpace.descContinuousMap`. -/
lemma descContinuousMap_def [TopologicalSpace Y] {Z : Type*} [TopologicalSpace Z]
    (f : Metric.sphere (0 : E) 1 → Y)
    (gX : C(Metric.closedBall (0 : E) 1, Z)) (gY : C(Y, Z))
    (h : ∀ (x : Metric.closedBall (0 : E) 1) (hx : (x : E) ∈ Metric.sphere (0 : E) 1),
      gX x = gY (f ⟨(x : E), hx⟩)) :
    descContinuousMap f gX gY h = AdjunctionSpace.descContinuousMap
      {x : Metric.closedBall (0 : E) 1 | (x : E) ∈ Metric.sphere (0 : E) 1}
      (fun x ↦ f ⟨x.1, x.2⟩) gX gY (fun a ↦ h a.1 a.2) := rfl

/-- Coercion of `ClosedBallAdjunctionSpace.descContinuousMap` to a function. -/
@[simp, grind =]
lemma descContinuousMap_apply [TopologicalSpace Y] {Z : Type*} [TopologicalSpace Z]
    (f : Metric.sphere (0 : E) 1 → Y)
    (gX : C(Metric.closedBall (0 : E) 1, Z)) (gY : C(Y, Z))
    (h : ∀ (x : Metric.closedBall (0 : E) 1) (hx : (x : E) ∈ Metric.sphere (0 : E) 1),
      gX x = gY (f ⟨(x : E), hx⟩)) (z : ClosedBallAdjunctionSpace E f) :
    descContinuousMap f gX gY h z = desc f gX gY h z := rfl

/-- Evaluating `ClosedBallAdjunctionSpace.descContinuousMap` on `inl f x`. -/
lemma descContinuousMap_inl [TopologicalSpace Y] {Z : Type*} [TopologicalSpace Z]
    (f : Metric.sphere (0 : E) 1 → Y)
    (gX : C(Metric.closedBall (0 : E) 1, Z)) (gY : C(Y, Z))
    (h : ∀ (x : Metric.closedBall (0 : E) 1) (hx : (x : E) ∈ Metric.sphere (0 : E) 1),
      gX x = gY (f ⟨(x : E), hx⟩)) (x : Metric.closedBall (0 : E) 1) :
    descContinuousMap f gX gY h (inl f x) = gX x :=
  desc_inl f gX gY h x

/-- Evaluating `ClosedBallAdjunctionSpace.descContinuousMap` on `inr f y`. -/
lemma descContinuousMap_inr [TopologicalSpace Y] {Z : Type*} [TopologicalSpace Z]
    (f : Metric.sphere (0 : E) 1 → Y)
    (gX : C(Metric.closedBall (0 : E) 1, Z)) (gY : C(Y, Z))
    (h : ∀ (x : Metric.closedBall (0 : E) 1) (hx : (x : E) ∈ Metric.sphere (0 : E) 1),
      gX x = gY (f ⟨(x : E), hx⟩)) (y : Y) :
    descContinuousMap f gX gY h (inr f y) = gY y :=
  desc_inr f gX gY h y

/-- Extensionality for continuous maps out of `ClosedBallAdjunctionSpace E f`. -/
@[ext]
theorem hom_ext [TopologicalSpace Y] {Z : Type*} [TopologicalSpace Z]
    {f : Metric.sphere (0 : E) 1 → Y}
    {φ ψ : C(ClosedBallAdjunctionSpace E f, Z)}
    (hl : ∀ x : Metric.closedBall (0 : E) 1, φ (inl f x) = ψ (inl f x))
    (hr : ∀ y : Y, φ (inr f y) = ψ (inr f y)) : φ = ψ :=
  AdjunctionSpace.hom_ext hl hr

/-- `ClosedBallAdjunctionSpace E f` is compact whenever `E` is finite-dimensional and `Y` is
compact. -/
instance instCompactSpace [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [CompactSpace Y]
    (f : Metric.sphere (0 : E) 1 → Y) : CompactSpace (ClosedBallAdjunctionSpace E f) :=
  have : CompactSpace (Metric.closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  AdjunctionSpace.instCompactSpace _ _

end ClosedBallAdjunctionSpace

end TopologicalSpace

/-! ### 3. Homeomorphism between Mapping Cone and Closed-Ball Adjunction Space -/

namespace TauCeti.MappingCone

open TopologicalSpace

private def mappingConeToBallAdj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]
    (f : C(Metric.sphere (0 : E) 1, Y)) :
    C(TauCeti.MappingCone f, ClosedBallAdjunctionSpace E f) :=
  TauCeti.MappingCone.lift
    (ClosedBallAdjunctionSpace.inl f ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
    ⟨fun p ↦ ClosedBallAdjunctionSpace.inl f
        (TauCeti.TopologicalCone.sphereHomeomorphClosedBall
          (TauCeti.TopologicalCone.mkCone (Metric.sphere (0 : E) 1) p)),
      (ClosedBallAdjunctionSpace.continuous_inl f).comp
        (TauCeti.TopologicalCone.sphereHomeomorphClosedBall.continuous.comp
          (TauCeti.TopologicalCone.mkCone (Metric.sphere (0 : E) 1)).continuous)⟩
    ⟨ClosedBallAdjunctionSpace.inr f, ClosedBallAdjunctionSpace.continuous_inr f⟩
    (fun _ ↦ by simp) (fun _ ↦ by simp)

private lemma mappingConeToBallAdj_apex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]
    (f : C(Metric.sphere (0 : E) 1, Y)) :
    mappingConeToBallAdj f (TauCeti.MappingCone.apex f) =
      ClosedBallAdjunctionSpace.inl f ⟨0, Metric.mem_closedBall_self zero_le_one⟩ :=
  TauCeti.MappingCone.lift_apex _ _

private lemma mappingConeToBallAdj_mkCyl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]
    (f : C(Metric.sphere (0 : E) 1, Y)) (p : unitInterval × Metric.sphere (0 : E) 1) :
    mappingConeToBallAdj f (TauCeti.MappingCone.mkCyl f p) =
      ClosedBallAdjunctionSpace.inl f
        ⟨(p.1 : ℝ) • (p.2 : E), by
          rw [mem_closedBall_zero_iff, norm_smul_unitInterval_coe_sphere]; exact p.1.2.2⟩ :=
  (TauCeti.MappingCone.lift_mkCyl _ _ p).trans
    (congrArg (ClosedBallAdjunctionSpace.inl f)
      (TauCeti.TopologicalCone.sphereHomeomorphClosedBall_mkCone p))

private lemma mappingConeToBallAdj_mkBase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]
    (f : C(Metric.sphere (0 : E) 1, Y)) (y : Y) :
    mappingConeToBallAdj f (TauCeti.MappingCone.mkBase f y) =
      ClosedBallAdjunctionSpace.inr f y :=
  TauCeti.MappingCone.lift_mkBase _ _ y

private def coneToMappingConeMap {E : Type*} [NormedAddCommGroup E]
    {Y : Type*} [TopologicalSpace Y] (f : C(Metric.sphere (0 : E) 1, Y)) :
    C(TauCeti.TopologicalCone (Metric.sphere (0 : E) 1), TauCeti.MappingCone f) :=
  TauCeti.MappingCone.lift (TauCeti.MappingCone.apex f) (TauCeti.MappingCone.mkCyl f)
    ((TauCeti.MappingCone.mkBase f).comp f)
    (fun u ↦ TauCeti.MappingCone.mkCyl_zero u) (fun u ↦ TauCeti.MappingCone.mkCyl_one u)

private lemma coneToMappingConeMap_apex {E : Type*} [NormedAddCommGroup E]
    {Y : Type*} [TopologicalSpace Y] (f : C(Metric.sphere (0 : E) 1, Y)) :
    coneToMappingConeMap f (TauCeti.TopologicalCone.apex (Metric.sphere (0 : E) 1)) =
      TauCeti.MappingCone.apex f := by
  rw [coneToMappingConeMap, TauCeti.TopologicalCone.apex_def]
  exact TauCeti.MappingCone.lift_apex _ _

private lemma coneToMappingConeMap_mkCone {E : Type*} [NormedAddCommGroup E]
    {Y : Type*} [TopologicalSpace Y] (f : C(Metric.sphere (0 : E) 1, Y))
    (p : unitInterval × Metric.sphere (0 : E) 1) :
    coneToMappingConeMap f (TauCeti.TopologicalCone.mkCone (Metric.sphere (0 : E) 1) p) =
      TauCeti.MappingCone.mkCyl f p := by
  rw [coneToMappingConeMap, TauCeti.TopologicalCone.mkCone_def]
  exact TauCeti.MappingCone.lift_mkCyl _ _ p

private lemma coneToMappingConeMap_inclBase {E : Type*} [NormedAddCommGroup E]
    {Y : Type*} [TopologicalSpace Y] (f : C(Metric.sphere (0 : E) 1, Y))
    (u : Metric.sphere (0 : E) 1) :
    coneToMappingConeMap f (TauCeti.TopologicalCone.inclBase (Metric.sphere (0 : E) 1) u) =
      TauCeti.MappingCone.mkBase f (f u) := by
  rw [coneToMappingConeMap, TauCeti.TopologicalCone.inclBase_def]
  exact TauCeti.MappingCone.lift_mkBase _ _ u

private def ballAdjToMappingCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]
    (f : C(Metric.sphere (0 : E) 1, Y)) :
    C(ClosedBallAdjunctionSpace E f, TauCeti.MappingCone f) :=
  ClosedBallAdjunctionSpace.descContinuousMap f
    ((coneToMappingConeMap f).comp
      (TauCeti.TopologicalCone.sphereHomeomorphClosedBall (E := E)).symm)
    (TauCeti.MappingCone.mkBase f)
    (fun x hx ↦ by
      let u : Metric.sphere (0 : E) 1 := ⟨(x : E), hx⟩
      change (coneToMappingConeMap f)
        ((TauCeti.TopologicalCone.sphereHomeomorphClosedBall (E := E)).symm
          ⟨(u : E), Metric.sphere_subset_closedBall u.2⟩) = _
      rw [TauCeti.TopologicalCone.sphereHomeomorphClosedBall_symm_coe_sphere u,
        coneToMappingConeMap_inclBase])

/-- Canonical homeomorphism between the mapping cone `TauCeti.MappingCone f` and the closed-ball
adjunction space `ClosedBallAdjunctionSpace E f` for `f : C(Metric.sphere (0 : E) 1, Y)`. -/
def homeomorphClosedBallAdjunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]
    (f : C(Metric.sphere (0 : E) 1, Y)) :
    TauCeti.MappingCone f ≃ₜ ClosedBallAdjunctionSpace E f where
  toFun := mappingConeToBallAdj f
  invFun := ballAdjToMappingCone f
  left_inv z := by
    induction z using TauCeti.MappingCone.ind with
    | hapex =>
      change ballAdjToMappingCone f (mappingConeToBallAdj f (TauCeti.MappingCone.apex f)) = _
      rw [mappingConeToBallAdj_apex, ballAdjToMappingCone,
        ClosedBallAdjunctionSpace.descContinuousMap_inl]
      change (coneToMappingConeMap f)
        ((TauCeti.TopologicalCone.sphereHomeomorphClosedBall (E := E)).symm
          ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = _
      rw [TauCeti.TopologicalCone.sphereHomeomorphClosedBall_symm_zero, coneToMappingConeMap_apex]
    | hcyl p =>
      change ballAdjToMappingCone f (mappingConeToBallAdj f (TauCeti.MappingCone.mkCyl f p)) = _
      rw [mappingConeToBallAdj_mkCyl, ballAdjToMappingCone,
        ClosedBallAdjunctionSpace.descContinuousMap_inl]
      change (coneToMappingConeMap f)
        ((TauCeti.TopologicalCone.sphereHomeomorphClosedBall (E := E)).symm _) = _
      rw [TauCeti.TopologicalCone.sphereHomeomorphClosedBall_symm_smul, coneToMappingConeMap_mkCone]
    | hbase y =>
      change ballAdjToMappingCone f (mappingConeToBallAdj f (TauCeti.MappingCone.mkBase f y)) = _
      rw [mappingConeToBallAdj_mkBase, ballAdjToMappingCone,
        ClosedBallAdjunctionSpace.descContinuousMap_inr]
  right_inv w := by
    induction w using ClosedBallAdjunctionSpace.ind with
    | hinl x =>
      let z := (TauCeti.TopologicalCone.sphereHomeomorphClosedBall (E := E)).symm x
      have hz : TauCeti.TopologicalCone.sphereHomeomorphClosedBall z = x :=
        (TauCeti.TopologicalCone.sphereHomeomorphClosedBall (E := E)).apply_symm_apply x
      rw [← hz]
      change mappingConeToBallAdj f (ballAdjToMappingCone f (ClosedBallAdjunctionSpace.inl f
        (TauCeti.TopologicalCone.sphereHomeomorphClosedBall z))) = _
      rw [ballAdjToMappingCone, ClosedBallAdjunctionSpace.descContinuousMap_inl]
      change mappingConeToBallAdj f ((coneToMappingConeMap f)
        ((TauCeti.TopologicalCone.sphereHomeomorphClosedBall (E := E)).symm
          (TauCeti.TopologicalCone.sphereHomeomorphClosedBall z))) = _
      rw [(TauCeti.TopologicalCone.sphereHomeomorphClosedBall (E := E)).symm_apply_apply]
      induction z using TauCeti.MappingCone.ind with
      | hapex =>
        rw [← TauCeti.TopologicalCone.apex_def, coneToMappingConeMap_apex,
          mappingConeToBallAdj_apex, TauCeti.TopologicalCone.sphereHomeomorphClosedBall_apex]
      | hcyl p =>
        rw [← TauCeti.TopologicalCone.mkCone_def, coneToMappingConeMap_mkCone,
          mappingConeToBallAdj_mkCyl, TauCeti.TopologicalCone.sphereHomeomorphClosedBall_mkCone]
      | hbase u =>
        rw [← TauCeti.TopologicalCone.inclBase_def, coneToMappingConeMap_inclBase,
          mappingConeToBallAdj_mkBase, TauCeti.TopologicalCone.sphereHomeomorphClosedBall_inclBase,
          ClosedBallAdjunctionSpace.inl_coe_sphere]
    | hinr y =>
      change mappingConeToBallAdj f (ballAdjToMappingCone f (ClosedBallAdjunctionSpace.inr f y)) = _
      rw [ballAdjToMappingCone, ClosedBallAdjunctionSpace.descContinuousMap_inr,
        mappingConeToBallAdj_mkBase]
  continuous_toFun := (mappingConeToBallAdj f).continuous
  continuous_invFun := (ballAdjToMappingCone f).continuous

/-- `homeomorphClosedBallAdjunction f` sends `apex f` to `inl f 0`. -/
@[simp, grind =]
theorem homeomorphClosedBallAdjunction_apex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]
    (f : C(Metric.sphere (0 : E) 1, Y)) :
    homeomorphClosedBallAdjunction f (TauCeti.MappingCone.apex f) =
      ClosedBallAdjunctionSpace.inl f ⟨0, Metric.mem_closedBall_self zero_le_one⟩ :=
  mappingConeToBallAdj_apex f

/-- `homeomorphClosedBallAdjunction f` sends `mkCyl f (t, u)` to `inl f (t • u)`. -/
@[simp, grind =]
theorem homeomorphClosedBallAdjunction_mkCyl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]
    (f : C(Metric.sphere (0 : E) 1, Y)) (p : unitInterval × Metric.sphere (0 : E) 1) :
    homeomorphClosedBallAdjunction f (TauCeti.MappingCone.mkCyl f p) =
      ClosedBallAdjunctionSpace.inl f
        ⟨(p.1 : ℝ) • (p.2 : E), by
          rw [mem_closedBall_zero_iff, norm_smul_unitInterval_coe_sphere]; exact p.1.2.2⟩ :=
  mappingConeToBallAdj_mkCyl f p

/-- `homeomorphClosedBallAdjunction f` sends `mkBase f y` to `inr f y`. -/
@[simp, grind =]
theorem homeomorphClosedBallAdjunction_mkBase {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]
    (f : C(Metric.sphere (0 : E) 1, Y)) (y : Y) :
    homeomorphClosedBallAdjunction f (TauCeti.MappingCone.mkBase f y) =
      ClosedBallAdjunctionSpace.inr f y :=
  mappingConeToBallAdj_mkBase f y

/-- `(homeomorphClosedBallAdjunction f).symm` sends `inr f y` to `mkBase f y`. -/
@[simp, grind =]
theorem homeomorphClosedBallAdjunction_symm_inr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]
    (f : C(Metric.sphere (0 : E) 1, Y)) (y : Y) :
    (homeomorphClosedBallAdjunction f).symm (ClosedBallAdjunctionSpace.inr f y) =
      TauCeti.MappingCone.mkBase f y :=
  (homeomorphClosedBallAdjunction f).symm_apply_eq.mpr
    (homeomorphClosedBallAdjunction_mkBase f y).symm

/-- `(homeomorphClosedBallAdjunction f).symm` sends `inl f 0` to `apex f`. -/
@[simp, grind =]
theorem homeomorphClosedBallAdjunction_symm_inl_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]
    (f : C(Metric.sphere (0 : E) 1, Y)) :
    (homeomorphClosedBallAdjunction f).symm
        (ClosedBallAdjunctionSpace.inl f ⟨0, Metric.mem_closedBall_self zero_le_one⟩) =
      TauCeti.MappingCone.apex f :=
  (homeomorphClosedBallAdjunction f).symm_apply_eq.mpr
    (homeomorphClosedBallAdjunction_apex f).symm

/-- `(homeomorphClosedBallAdjunction f).symm` sends `inl f (t • u)` to `mkCyl f (t, u)`. -/
@[simp, grind =]
theorem homeomorphClosedBallAdjunction_symm_inl_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Y : Type*} [TopologicalSpace Y]
    (f : C(Metric.sphere (0 : E) 1, Y)) (t : unitInterval) (u : Metric.sphere (0 : E) 1) :
    (homeomorphClosedBallAdjunction f).symm
        (ClosedBallAdjunctionSpace.inl f
          ⟨(t : ℝ) • (u : E), by
            rw [mem_closedBall_zero_iff, norm_smul_unitInterval_coe_sphere]; exact t.2.2⟩) =
      TauCeti.MappingCone.mkCyl f (t, u) :=
  (homeomorphClosedBallAdjunction f).symm_apply_eq.mpr
    (homeomorphClosedBallAdjunction_mkCyl f (t, u)).symm

end TauCeti.MappingCone

/-! ### 4. Explicit Radial-Collar Homotopy Equivalence -/

namespace TopologicalSpace.ClosedBallAdjunctionSpace

open PaperLib.TopologicalSpace (AdjunctionSpace)

section RadialCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y]

private lemma inv_smul_mem_closedBall {c : ℝ} (hc : 0 < c) {x : Metric.closedBall (0 : E) 1}
    (hx : ‖(x : E)‖ ≤ c) : c⁻¹ • (x : E) ∈ Metric.closedBall (0 : E) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  exact inv_mul_le_one_of_le₀ hx hc.le

private lemma inv_smul_mem_sphere {c : ℝ} (hc : 0 < c) {x : Metric.closedBall (0 : E) 1}
    (hx : ‖(x : E)‖ = c) : c⁻¹ • (x : E) ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), hx,
    inv_mul_cancel₀ hc.ne']

private def radialCollarFun {Z : Type*} (a : Z → ℝ) (ha_pos : ∀ z, 0 < a z)
    (t : Z → ℝ → unitInterval) (target : C(Metric.sphere (0 : E) 1, Y))
    {φ ψ : C(Metric.sphere (0 : E) 1, Y)} (H : φ.Homotopy ψ)
    (p : Z × Metric.closedBall (0 : E) 1) : ClosedBallAdjunctionSpace E target :=
  if h : ‖(p.2 : E)‖ ≤ a p.1 then
    inl target ⟨(a p.1)⁻¹ • (p.2 : E), inv_smul_mem_closedBall (ha_pos p.1) h⟩
  else
    have hx0 : (p.2 : E) ≠ 0 := norm_ne_zero_iff.mp (by linarith [ha_pos p.1])
    inr target (H (t p.1 ‖(p.2 : E)‖, ⟨‖(p.2 : E)‖⁻¹ • (p.2 : E), norm_inv_smul_mem_sphere hx0⟩))

private lemma radialCollarFun_of_le {Z : Type*} (a : Z → ℝ) (ha_pos : ∀ z, 0 < a z)
    (t : Z → ℝ → unitInterval) (target : C(Metric.sphere (0 : E) 1, Y))
    {φ ψ : C(Metric.sphere (0 : E) 1, Y)} (H : φ.Homotopy ψ)
    {z : Z} {x : Metric.closedBall (0 : E) 1} (hx : ‖(x : E)‖ ≤ a z) :
    radialCollarFun a ha_pos t target H (z, x) =
      inl target ⟨(a z)⁻¹ • (x : E), inv_smul_mem_closedBall (ha_pos z) hx⟩ := by
  dsimp [radialCollarFun]; split_ifs; rfl

private lemma radialCollarFun_of_ge {Z : Type*} (a : Z → ℝ) (ha_pos : ∀ z, 0 < a z)
    (t : Z → ℝ → unitInterval) (target : C(Metric.sphere (0 : E) 1, Y))
    {φ ψ : C(Metric.sphere (0 : E) 1, Y)} (H : φ.Homotopy ψ)
    (ht_cut : ∀ (z : Z) (u : Metric.sphere (0 : E) 1), H (t z (a z), u) = target u)
    {z : Z} {x : Metric.closedBall (0 : E) 1} (hx : a z ≤ ‖(x : E)‖) :
    radialCollarFun a ha_pos t target H (z, x) =
      inr target (H (t z ‖(x : E)‖,
        ⟨‖(x : E)‖⁻¹ • (x : E),
          norm_inv_smul_mem_sphere (norm_ne_zero_iff.mp (by linarith [ha_pos z]))⟩)) := by
  dsimp [radialCollarFun]
  split_ifs with hle
  · have heq : ‖(x : E)‖ = a z := le_antisymm hle hx
    rw [inl_apply_of_mem_sphere target (inv_smul_mem_sphere (ha_pos z) heq)]
    congr 1
    have hu : (⟨(a z)⁻¹ • (x : E), inv_smul_mem_sphere (ha_pos z) heq⟩ :
        Metric.sphere (0 : E) 1) =
        ⟨‖(x : E)‖⁻¹ • (x : E),
          norm_inv_smul_mem_sphere (norm_ne_zero_iff.mp (by linarith [ha_pos z]))⟩ := by
      ext; change (a z)⁻¹ • (x : E) = ‖(x : E)‖⁻¹ • (x : E); rw [heq]
    have hta : t z ‖(x : E)‖ = t z (a z) := by rw [heq]
    rw [hta, hu, ht_cut]
  · rfl

private lemma continuous_radialCollarFun {Z : Type*} [TopologicalSpace Z]
    (a : Z → ℝ) (ha_cont : Continuous a) (ha_pos : ∀ z, 0 < a z)
    (t : Z → ℝ → unitInterval) (ht_cont : Continuous (fun p : Z × ℝ ↦ (t p.1 p.2 : ℝ)))
    (target : C(Metric.sphere (0 : E) 1, Y)) {φ ψ : C(Metric.sphere (0 : E) 1, Y)}
    (H : φ.Homotopy ψ)
    (ht_cut : ∀ (z : Z) (u : Metric.sphere (0 : E) 1), H (t z (a z), u) = target u) :
    Continuous (radialCollarFun a ha_pos t target H) := by
  let D₁ : Set (Z × Metric.closedBall (0 : E) 1) := {p | ‖(p.2 : E)‖ ≤ a p.1}
  let D₂ : Set (Z × Metric.closedBall (0 : E) 1) := {p | a p.1 ≤ ‖(p.2 : E)‖}
  have hnorm : Continuous (fun p : Z × Metric.closedBall (0 : E) 1 ↦ ‖(p.2 : E)‖) :=
    continuous_norm.comp (continuous_subtype_val.comp continuous_snd)
  have hD₁ : IsClosed D₁ := isClosed_le hnorm (ha_cont.comp continuous_fst)
  have hD₂ : IsClosed D₂ := isClosed_le (ha_cont.comp continuous_fst) hnorm
  have hD₁₂ : D₁ ∪ D₂ = Set.univ := by
    ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ le_total ‖(p.2 : E)‖ (a p.1)⟩
  rw [← continuousOn_univ, ← hD₁₂]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hD₁ hD₂
  · rw [continuousOn_iff_continuous_domRestrict]
    have hfun : D₁.domRestrict (radialCollarFun a ha_pos t target H) = fun p : D₁ ↦
        inl target ⟨(a p.1.1)⁻¹ • (p.1.2 : E),
          inv_smul_mem_closedBall (ha_pos p.1.1) p.2⟩ := by
      ext p; exact radialCollarFun_of_le a ha_pos t target H p.2
    rw [hfun]
    have hinv : Continuous (fun p : D₁ ↦ (a p.1.1)⁻¹) :=
      (ha_cont.comp (continuous_fst.comp continuous_subtype_val)).inv₀
        (fun p ↦ (ha_pos p.1.1).ne')
    exact (continuous_inl target).comp ((hinv.smul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
  · rw [continuousOn_iff_continuous_domRestrict]
    have hfun : D₂.domRestrict (radialCollarFun a ha_pos t target H) = fun p : D₂ ↦
        inr target (H (t p.1.1 ‖(p.1.2 : E)‖, ⟨‖(p.1.2 : E)‖⁻¹ • (p.1.2 : E),
          norm_inv_smul_mem_sphere (norm_ne_zero_iff.mp (ne_of_gt (by
            have hp : a p.1.1 ≤ ‖(p.1.2 : E)‖ := p.2
            have hpos : 0 < a p.1.1 := ha_pos p.1.1
            linarith)))⟩)) := by
      ext p; exact radialCollarFun_of_ge a ha_pos t target H ht_cut p.2
    rw [hfun]
    have hnorm₂ : Continuous (fun p : D₂ ↦ ‖(p.1.2 : E)‖) := hnorm.comp continuous_subtype_val
    have htime : Continuous (fun p : D₂ ↦ t p.1.1 ‖(p.1.2 : E)‖) :=
      (ht_cont.comp ((continuous_fst.comp continuous_subtype_val).prodMk hnorm₂)).subtype_mk _
    have hinv₂ : Continuous (fun p : D₂ ↦ ‖(p.1.2 : E)‖⁻¹) :=
      hnorm₂.inv₀ (fun p ↦ ne_of_gt (by
        have hp : a p.1.1 ≤ ‖(p.1.2 : E)‖ := p.2
        have hpos : 0 < a p.1.1 := ha_pos p.1.1
        linarith))
    exact (continuous_inr target).comp (H.continuous.comp (htime.prodMk
      ((hinv₂.smul (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _)))

private def collarMapTime (_ : Unit) (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (2 - 2 * r)), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left _ _)⟩⟩

private lemma collarMapTime_of_le (r : ℝ) (hr₁ : 1 / 2 ≤ r) (hr₂ : r ≤ 1) :
    (collarMapTime () r : ℝ) = 2 - 2 * r := by
  dsimp [collarMapTime]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]

omit [NormedSpace ℝ E] in
private lemma collarMapTime_cut (_ : Unit) (u : Metric.sphere (0 : E) 1)
    {f g : C(Metric.sphere (0 : E) 1, Y)} (H : f.Homotopy g) :
    H (collarMapTime () (1 / 2), u) = g u := by
  have ht1 : collarMapTime () (1 / 2) = 1 := by
    ext; change max 0 (min 1 (2 - 2 * (1 / 2 : ℝ))) = 1; norm_num
  rw [ht1, H.apply_one]

/-- Explicit radial-collar continuous map
`ClosedBallAdjunctionSpace E f → ClosedBallAdjunctionSpace E g` induced by a homotopy
`H : f.Homotopy g`, mapping the inner ball `‖x‖ ≤ 1/2` radially onto `D(E)` by `2 • x`, the
outer collar `1/2 < ‖x‖ ≤ 1` onto `Y` via `H (2 - 2‖x‖, x / ‖x‖)`, and `Y` identically. -/
def collarHomotopyMap {f g : C(Metric.sphere (0 : E) 1, Y)} (H : f.Homotopy g) :
    C(ClosedBallAdjunctionSpace E f, ClosedBallAdjunctionSpace E g) :=
  let a : Unit → ℝ := fun _ ↦ 1 / 2
  have ha_pos : ∀ z, 0 < a z := fun _ ↦ by norm_num
  descContinuousMap f
    ⟨fun x ↦ radialCollarFun a ha_pos collarMapTime g H ((), x),
      (continuous_radialCollarFun a continuous_const ha_pos collarMapTime
        (continuous_const.max (continuous_const.min
          (continuous_const.sub (continuous_const.mul continuous_snd))))
        g H (fun z u ↦ collarMapTime_cut z u H)).comp (continuous_const.prodMk continuous_id)⟩
    ⟨inr g, continuous_inr g⟩
    (fun x hx ↦ by
      have h1 : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp hx
      have hge : a () ≤ ‖(x : E)‖ := by change 1 / 2 ≤ ‖(x : E)‖; rw [h1]; norm_num
      dsimp
      rw [radialCollarFun_of_ge a ha_pos collarMapTime g H
        (fun z u ↦ collarMapTime_cut z u H) hge]
      congr 1
      have ht0 : collarMapTime () ‖(x : E)‖ = 0 := by
        ext; change (collarMapTime () ‖(x : E)‖ : ℝ) = 0
        rw [h1, collarMapTime_of_le 1 (by norm_num) le_rfl]; norm_num
      have hu : (⟨‖(x : E)‖⁻¹ • (x : E),
          norm_inv_smul_mem_sphere (norm_ne_zero_iff.mp (by linarith [ha_pos ()]))⟩ :
          Metric.sphere (0 : E) 1) = ⟨(x : E), hx⟩ := by ext; simp [h1]
      rw [ht0, H.apply_zero, hu])

/-- `collarHomotopyMap H` acts as the identity on the base space `Y`. -/
@[simp, grind =]
theorem collarHomotopyMap_inr {f g : C(Metric.sphere (0 : E) 1, Y)} (H : f.Homotopy g) (y : Y) :
    collarHomotopyMap H (inr f y) = inr g y := by
  dsimp [collarHomotopyMap]
  exact desc_inr f _ _ _ y

/-- On the inner closed ball `‖x‖ ≤ 1/2`, `collarHomotopyMap H` rescales radially by `2`. -/
theorem collarHomotopyMap_inl_of_le {f g : C(Metric.sphere (0 : E) 1, Y)} (H : f.Homotopy g)
    {x : Metric.closedBall (0 : E) 1} (hx : ‖(x : E)‖ ≤ 1 / 2) :
    collarHomotopyMap H (inl f x) =
      inl g ⟨2 • (x : E), by
        rw [mem_closedBall_zero_iff, two_nsmul_eq_two_smul, norm_smul,
          Real.norm_of_nonneg (by norm_num)]
        linarith⟩ := by
  dsimp [collarHomotopyMap]
  rw [desc_inl, radialCollarFun_of_le (fun _ : Unit ↦ (1 / 2 : ℝ)) _ collarMapTime g H hx]
  congr 1; ext; change (1 / 2 : ℝ)⁻¹ • (x : E) = 2 • (x : E)
  rw [two_nsmul_eq_two_smul]; norm_num

/-- On the closed outer collar `1/2 ≤ ‖x‖`, `collarHomotopyMap H` evaluates `H` at `2 - 2‖x‖` and
`‖x‖⁻¹ • x`. -/
theorem collarHomotopyMap_inl_of_ge {f g : C(Metric.sphere (0 : E) 1, Y)} (H : f.Homotopy g)
    {x : Metric.closedBall (0 : E) 1} (hx : 1 / 2 ≤ ‖(x : E)‖) :
    collarHomotopyMap H (inl f x) =
      inr g (H (⟨2 - 2 * ‖(x : E)‖, ⟨by linarith [mem_closedBall_zero_iff.mp x.2], by linarith⟩⟩,
        ⟨‖(x : E)‖⁻¹ • (x : E), by
          have hx0 : (x : E) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩)) := by
  dsimp [collarHomotopyMap]
  rw [desc_inl, radialCollarFun_of_ge (fun _ : Unit ↦ (1 / 2 : ℝ)) _ collarMapTime g H
    (fun z u ↦ collarMapTime_cut z u H) hx]
  have ht : collarMapTime () ‖(x : E)‖ =
      ⟨2 - 2 * ‖(x : E)‖, ⟨by linarith [mem_closedBall_zero_iff.mp x.2], by linarith⟩⟩ := by
    ext; exact collarMapTime_of_le ‖(x : E)‖ hx (mem_closedBall_zero_iff.mp x.2)
  rw [ht]

/-- On the outer collar `1/2 < ‖x‖`, `collarHomotopyMap H` evaluates `H` at `2 - 2‖x‖` and
`‖x‖⁻¹ • x`. -/
theorem collarHomotopyMap_inl_of_gt {f g : C(Metric.sphere (0 : E) 1, Y)} (H : f.Homotopy g)
    {x : Metric.closedBall (0 : E) 1} (hx : 1 / 2 < ‖(x : E)‖) :
    collarHomotopyMap H (inl f x) =
      inr g (H (⟨2 - 2 * ‖(x : E)‖, ⟨by linarith [mem_closedBall_zero_iff.mp x.2], by linarith⟩⟩,
        ⟨‖(x : E)‖⁻¹ • (x : E), by
          have hx0 : (x : E) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩)) :=
  collarHomotopyMap_inl_of_ge H hx.le

private def collarCutoff (s : unitInterval) : ℝ := (1 + 3 * (s : ℝ)) / 4

private lemma quarter_le_collarCutoff (s : unitInterval) : 1 / 4 ≤ collarCutoff s := by
  have hs := s.2.1; dsimp [collarCutoff]; linarith

private lemma collarCutoff_le_one (s : unitInterval) : collarCutoff s ≤ 1 := by
  have hs := s.2.2; dsimp [collarCutoff]; linarith

private lemma collarCutoff_pos (s : unitInterval) : 0 < collarCutoff s := by
  linarith [quarter_le_collarCutoff s]

private lemma collarCutoff_zero : collarCutoff 0 = 1 / 4 := by simp [collarCutoff]

private lemma collarCutoff_one : collarCutoff 1 = 1 := by
  dsimp [collarCutoff]; change (1 + 3 * (1 : ℝ)) / 4 = 1; norm_num

private def collarHomotopyTime (s : unitInterval) (r : ℝ) : unitInterval :=
  ⟨max 0 (min (4 * (r - collarCutoff s)) (2 - 2 * r)), by
    refine ⟨le_max_left 0 _, max_le zero_le_one ?_⟩
    rcases le_total r (1 / 2) with hr | hr
    · exact (min_le_left _ _).trans (by have := quarter_le_collarCutoff s; linarith)
    · exact (min_le_right _ _).trans (by linarith)⟩

private lemma collarHomotopyTime_self (s : unitInterval) :
    collarHomotopyTime s (collarCutoff s) = 0 := by
  ext; have hs := collarCutoff_le_one s
  change max 0 (min (4 * (collarCutoff s - collarCutoff s)) (2 - 2 * collarCutoff s)) = 0
  rw [sub_self, mul_zero, min_eq_left (by linarith), max_self]

private lemma collarHomotopyTime_one (s : unitInterval) :
    collarHomotopyTime s 1 = 0 := by
  ext; have hs := collarCutoff_le_one s
  change max 0 (min (4 * (1 - collarCutoff s)) (2 - 2 * (1 : ℝ))) = 0
  have h2 : (2 : ℝ) - 2 * 1 = 0 := by norm_num
  rw [h2, min_eq_right (by linarith), max_self]

private lemma collarHomotopyTime_zero_of_le (r : ℝ) (hr₁ : 1 / 4 ≤ r) (hr₂ : r ≤ 1 / 2) :
    (collarHomotopyTime 0 r : ℝ) = 4 * r - 1 := by
  change max 0 (min (4 * (r - collarCutoff 0)) (2 - 2 * r)) = 4 * r - 1
  rw [collarCutoff_zero, min_eq_left (by linarith), max_eq_right (by linarith)]; ring

private lemma collarHomotopyTime_zero_of_ge (r : ℝ) (hr₁ : 1 / 2 ≤ r) (hr₂ : r ≤ 1) :
    (collarHomotopyTime 0 r : ℝ) = 2 - 2 * r := by
  change max 0 (min (4 * (r - collarCutoff 0)) (2 - 2 * r)) = 2 - 2 * r
  rw [collarCutoff_zero, min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma collarHomotopyBall_gluing {f g : C(Metric.sphere (0 : E) 1, Y)} (H : f.Homotopy g)
    (s : unitInterval) {x : Metric.closedBall (0 : E) 1}
    (hx : (x : E) ∈ Metric.sphere (0 : E) 1) :
    radialCollarFun collarCutoff collarCutoff_pos collarHomotopyTime f H (s, x) =
      inr f (f ⟨(x : E), hx⟩) := by
  have h1 : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hge : collarCutoff s ≤ ‖(x : E)‖ := by rw [h1]; exact collarCutoff_le_one s
  rw [radialCollarFun_of_ge collarCutoff collarCutoff_pos collarHomotopyTime f H
    (fun z u ↦ by rw [collarHomotopyTime_self, H.apply_zero]) hge]
  congr 1
  have ht0 : collarHomotopyTime s ‖(x : E)‖ = 0 := by rw [h1, collarHomotopyTime_one]
  have hu : (⟨‖(x : E)‖⁻¹ • (x : E),
      norm_inv_smul_mem_sphere (norm_ne_zero_iff.mp (by linarith [collarCutoff_pos s]))⟩ :
      Metric.sphere (0 : E) 1) = ⟨(x : E), hx⟩ := by ext; simp [h1]
  rw [ht0, H.apply_zero, hu]

private lemma collarHomotopyBall_zero {f g : C(Metric.sphere (0 : E) 1, Y)} (H : f.Homotopy g)
    (x : Metric.closedBall (0 : E) 1) :
    radialCollarFun collarCutoff collarCutoff_pos collarHomotopyTime f H (0, x) =
      collarHomotopyMap H.symm (collarHomotopyMap H (inl f x)) := by
  have hcut : ∀ (z : unitInterval) (u : Metric.sphere (0 : E) 1),
      H (collarHomotopyTime z (collarCutoff z), u) = f u :=
    fun z u ↦ by rw [collarHomotopyTime_self, H.apply_zero]
  rcases le_total ‖(x : E)‖ (1 / 4) with hr1 | hr1
  · have hle0 : ‖(x : E)‖ ≤ collarCutoff 0 := by rw [collarCutoff_zero]; exact hr1
    rw [radialCollarFun_of_le collarCutoff collarCutoff_pos collarHomotopyTime f H hle0,
      collarHomotopyMap_inl_of_le H (by linarith)]
    set x₂ : Metric.closedBall (0 : E) 1 := ⟨2 • (x : E), by
      rw [mem_closedBall_zero_iff, two_nsmul_eq_two_smul, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      linarith⟩
    have hx₂ : ‖(x₂ : E)‖ = 2 * ‖(x : E)‖ := by
      change ‖2 • (x : E)‖ = 2 * ‖(x : E)‖
      rw [two_nsmul_eq_two_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [collarHomotopyMap_inl_of_le H.symm (by linarith)]
    congr 1; ext; change (collarCutoff 0)⁻¹ • (x : E) = 2 • (2 • (x : E))
    rw [collarCutoff_zero, two_nsmul_eq_two_smul, two_nsmul_eq_two_smul, smul_smul]; norm_num
  · have hge0 : collarCutoff 0 ≤ ‖(x : E)‖ := by rw [collarCutoff_zero]; exact hr1
    rw [radialCollarFun_of_ge collarCutoff collarCutoff_pos collarHomotopyTime f H hcut hge0]
    rcases le_total ‖(x : E)‖ (1 / 2) with hr2 | hr2
    · rw [collarHomotopyMap_inl_of_le H hr2]
      set x₂ : Metric.closedBall (0 : E) 1 := ⟨2 • (x : E), by
        rw [mem_closedBall_zero_iff, two_nsmul_eq_two_smul, norm_smul,
          Real.norm_of_nonneg (by norm_num)]
        linarith⟩
      have hx₂ : ‖(x₂ : E)‖ = 2 * ‖(x : E)‖ := by
        change ‖2 • (x : E)‖ = 2 * ‖(x : E)‖
        rw [two_nsmul_eq_two_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
      rw [collarHomotopyMap_inl_of_ge H.symm (by linarith), ContinuousMap.Homotopy.symm_apply]
      congr 1
      have ht : σ (⟨2 - 2 * ‖(x₂ : E)‖,
          ⟨by linarith [mem_closedBall_zero_iff.mp x₂.2], by linarith⟩⟩ : unitInterval) =
          collarHomotopyTime 0 ‖(x : E)‖ := by
        ext; change 1 - (2 - 2 * ‖(x₂ : E)‖) = (collarHomotopyTime 0 ‖(x : E)‖ : ℝ)
        rw [collarHomotopyTime_zero_of_le ‖(x : E)‖ hr1 hr2, hx₂]; ring
      have hu : (⟨‖(x₂ : E)‖⁻¹ • (x₂ : E),
          norm_inv_smul_mem_sphere (norm_ne_zero_iff.mp (by linarith))⟩ :
          Metric.sphere (0 : E) 1) =
          ⟨‖(x : E)‖⁻¹ • (x : E),
            norm_inv_smul_mem_sphere (norm_ne_zero_iff.mp (by linarith [collarCutoff_pos 0]))⟩ := by
        ext; change ‖(x₂ : E)‖⁻¹ • (2 • (x : E)) = ‖(x : E)‖⁻¹ • (x : E)
        rw [hx₂, two_nsmul_eq_two_smul, smul_smul, mul_inv,
          mul_comm (2⁻¹) ‖(x : E)‖⁻¹, mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]
      rw [ht, hu]
    · rw [collarHomotopyMap_inl_of_ge H hr2, collarHomotopyMap_inr H.symm]
      congr 1
      have ht : collarHomotopyTime 0 ‖(x : E)‖ =
          ⟨2 - 2 * ‖(x : E)‖, ⟨by linarith [mem_closedBall_zero_iff.mp x.2], by linarith⟩⟩ := by
        ext; exact collarHomotopyTime_zero_of_ge ‖(x : E)‖ hr2 (mem_closedBall_zero_iff.mp x.2)
      rw [ht]

private def collarHomotopyCompSymm {f g : C(Metric.sphere (0 : E) 1, Y)} (H : f.Homotopy g) :
    ((collarHomotopyMap H.symm).comp (collarHomotopyMap H)).Homotopy
      (ContinuousMap.id (ClosedBallAdjunctionSpace E f)) :=
  let A := {x : Metric.closedBall (0 : E) 1 | (x : E) ∈ Metric.sphere (0 : E) 1}
  let g₀ : A → Y := fun x ↦ f ⟨x.1, x.2⟩
  let B := radialCollarFun collarCutoff collarCutoff_pos collarHomotopyTime f H
  let K : unitInterval × ClosedBallAdjunctionSpace E f → ClosedBallAdjunctionSpace E f :=
    fun p ↦ desc f (fun x ↦ B (p.1, x)) (inr f)
      (fun x hx ↦ collarHomotopyBall_gluing H p.1 hx) p.2
  have hcut_cont : Continuous collarCutoff :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).div_const 4
  have htime_cont : Continuous (fun p : unitInterval × ℝ ↦ (collarHomotopyTime p.1 p.2 : ℝ)) :=
    continuous_const.max ((continuous_const.mul (continuous_snd.sub
      (hcut_cont.comp continuous_fst))).min
      (continuous_const.sub (continuous_const.mul continuous_snd)))
  have hB_cont : Continuous B :=
    continuous_radialCollarFun collarCutoff hcut_cont collarCutoff_pos collarHomotopyTime
      htime_cont f H (fun z u ↦ by rw [collarHomotopyTime_self, H.apply_zero])
  have hK_cont : Continuous K := by
    refine (AdjunctionSpace.isQuotientMap_mk A g₀).continuous_lift_prod_right ?_
    rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff', continuous_sum_dom]
    refine ⟨?_, ?_⟩
    · convert hB_cont using 1; ext p; dsimp [K]; exact desc_inl f _ _ _ p.2
    · convert (continuous_inr f).comp continuous_snd using 1; ext p; dsimp [K]
      exact desc_inr f _ _ _ p.2
  { toFun := K
    continuous_toFun := hK_cont
    map_zero_left := fun z ↦ by
      induction z using ClosedBallAdjunctionSpace.ind with
      | hinl x =>
        change desc f _ _ _ (inl f x) = _
        rw [desc_inl]; exact collarHomotopyBall_zero H x
      | hinr y => change desc f _ _ _ (inr f y) = _; rw [desc_inr]; rfl
    map_one_left := fun z ↦ by
      induction z using ClosedBallAdjunctionSpace.ind with
      | hinl x =>
        change desc f _ _ _ (inl f x) = _
        have hle : ‖(x : E)‖ ≤ collarCutoff 1 := by
          rw [collarCutoff_one]; exact mem_closedBall_zero_iff.mp x.2
        rw [desc_inl]
        dsimp [B]
        rw [radialCollarFun_of_le collarCutoff collarCutoff_pos collarHomotopyTime f H hle]
        congr 1; ext; simp [collarCutoff_one]
      | hinr y => change desc f _ _ _ (inr f y) = _; rw [desc_inr]; rfl }

/-- Explicit radial-collar homotopy equivalence `ClosedBallAdjunctionSpace E f ≃ₕ
ClosedBallAdjunctionSpace E g` induced by `H : f.Homotopy g`, with `.toFun = collarHomotopyMap H`
and `.invFun = collarHomotopyMap H.symm`. -/
def collarHomotopyEquiv {f g : C(Metric.sphere (0 : E) 1, Y)} (H : f.Homotopy g) :
    ClosedBallAdjunctionSpace E f ≃ₕ ClosedBallAdjunctionSpace E g where
  toFun := collarHomotopyMap H
  invFun := collarHomotopyMap H.symm
  left_inv := ⟨collarHomotopyCompSymm H⟩
  right_inv := ⟨by
    have hsymm : H.symm.symm = H := by ext p; simp
    simpa [hsymm] using collarHomotopyCompSymm H.symm⟩

/-- The forward map of `collarHomotopyEquiv H` is definitionally `collarHomotopyMap H`. -/
@[simp]
theorem collarHomotopyEquiv_toFun {f g : C(Metric.sphere (0 : E) 1, Y)} (H : f.Homotopy g) :
    (collarHomotopyEquiv H).toFun = collarHomotopyMap H := by
  rw [collarHomotopyEquiv]

/-- The inverse map of `collarHomotopyEquiv H` is definitionally `collarHomotopyMap H.symm`. -/
@[simp]
theorem collarHomotopyEquiv_invFun {f g : C(Metric.sphere (0 : E) 1, Y)} (H : f.Homotopy g) :
    (collarHomotopyEquiv H).invFun = collarHomotopyMap H.symm := by
  rw [collarHomotopyEquiv]

/-- Coercion of `collarHomotopyEquiv H` agrees with `collarHomotopyMap H`. -/
@[grind =]
theorem collarHomotopyEquiv_apply {f g : C(Metric.sphere (0 : E) 1, Y)} (H : f.Homotopy g)
    (z : ClosedBallAdjunctionSpace E f) :
    collarHomotopyEquiv H z = collarHomotopyMap H z := by
  rw [collarHomotopyEquiv]

private def unitVecFin1 : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)

private lemma norm_unitVecFin1 : ‖unitVecFin1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h0 : ∀ i : Fin 1, unitVecFin1 i = 1 := fun _ ↦ rfl
  simp [h0]

/-- Counterexample over `EuclideanSpace ℝ (Fin 1)` and `ℝ` showing that replacing the reversed
collar parameter `2 - 2‖x‖` with `2‖x‖ - 1` fails boundary gluing along `Metric.sphere 0 1`
when `f = 0` and `g = 1`. -/
theorem collarRawFormula_not_wellDefined_on_sphere_zero :
    let f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, ℝ) := ContinuousMap.const _ 0
    let g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, ℝ) := ContinuousMap.const _ 1
    let H : f.Homotopy g :=
      { toFun := fun p ↦ (p.1 : ℝ)
        continuous_toFun := continuous_subtype_val.comp continuous_fst
        map_zero_left := fun _ ↦ rfl
        map_one_left := fun _ ↦ rfl }
    ¬ ∃ Φ : ClosedBallAdjunctionSpace (EuclideanSpace ℝ (Fin 1)) f →
          ClosedBallAdjunctionSpace (EuclideanSpace ℝ (Fin 1)) g,
        (∀ y : ℝ, Φ (inr f y) = inr g y) ∧
        (∀ (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
            (hx : 1 / 2 < ‖(x : EuclideanSpace ℝ (Fin 1))‖),
          Φ (inl f x) = inr g (H
            (⟨2 * ‖(x : EuclideanSpace ℝ (Fin 1))‖ - 1,
                by linarith, by linarith [mem_closedBall_zero_iff.mp x.2]⟩,
              ⟨‖(x : EuclideanSpace ℝ (Fin 1))‖⁻¹ • (x : EuclideanSpace ℝ (Fin 1)), by
                have hx0 : (x : EuclideanSpace ℝ (Fin 1)) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
                rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
                  inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩))) := by
  intro f g H ⟨Φ, hΦ_inr, hΦ_inl⟩
  have hv₁_sphere : unitVecFin1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    mem_sphere_zero_iff_norm.mpr norm_unitVecFin1
  let x₁ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨unitVecFin1, Metric.sphere_subset_closedBall hv₁_sphere⟩
  have hx₁_gt : 1 / 2 < ‖(x₁ : EuclideanSpace ℝ (Fin 1))‖ := by
    change 1 / 2 < ‖unitVecFin1‖; rw [norm_unitVecFin1]; norm_num
  have hglued : inl f x₁ = inr f (0 : ℝ) := by
    have h := inl_apply_of_mem_sphere (E := EuclideanSpace ℝ (Fin 1)) f (x := x₁) hv₁_sphere
    simp only [f, ContinuousMap.const_apply] at h; exact h
  have h1 : Φ (inl f x₁) = inr g (1 : ℝ) := by
    rw [hΦ_inl x₁ hx₁_gt]
    refine congrArg (inr g) ?_
    have hH : ∀ (t : unitInterval) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1),
        H (t, u) = (t : ℝ) := fun _ _ ↦ rfl
    rw [hH]; change 2 * ‖unitVecFin1‖ - 1 = 1; rw [norm_unitVecFin1]; norm_num
  have h0 : Φ (inl f x₁) = inr g (0 : ℝ) := by rw [hglued, hΦ_inr 0]
  have hinj : (1 : ℝ) = 0 := injective_inr g (h1.symm.trans h0)
  norm_num at hinj

end RadialCollar

end TopologicalSpace.ClosedBallAdjunctionSpace

module

public import PaperLib.Analysis.InnerProductSpace.CowenDouglasCommutant
public import PaperLib.Analysis.InnerProductSpace.UnitaryGroupTopology
public import PaperLib.Topology.Baire.PolishGroupExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Circular and Strongly Circular Operators on Hilbert Spaces

This module defines circular operators, circular symmetry groups, and strongly circular operators
on complex Hilbert spaces, proves the Arveson–Hadwin–Hoover–Kymala theorem that every irreducible
circular operator on a separable complex Hilbert space is strongly circular, and constructs
concrete non-degenerate witnesses on `ℂ` and `ℓ²(ℕ, ℂ)` (including `forwardShift`).

## Main Definitions

* `ContinuousLinearMap.IsCircular`: `∀ ζ : Circle, ∃ U : StrongUnitary ℂ H, U ∘L T = ζ • (T ∘L U)`.
* `ContinuousLinearMap.circularSymmetrySubgroup`: the subgroup `𝒢(T) ≤ Circle` of phases `ζ`
  intertwining `T` and `ζ • T` via some unitary operator.
* `ContinuousLinearMap.IsStronglyCircular`: existence of a strongly continuous unitary
  representation `π : Circle →* StrongUnitary ℂ H` with `π(ζ) ∘L T = ζ • (T ∘L π(ζ))` for all
  `ζ : Circle`.
* `ContinuousLinearMap.circularIntertwinerSubgroup`: the closed Polish subgroup of
  `Circle × StrongUnitary ℂ H` consisting of pairs `(ζ, U)` satisfying `U ∘L T = ζ • (T ∘L U)`.

## Main Results

* `ContinuousLinearMap.IsIrreducibleOperator.unitary_commute_mem_range_scalarCircle`: every unitary
  operator commuting with an irreducible operator on a nontrivial complex Hilbert space is a scalar
  unitary.
* `ContinuousLinearMap.isStronglyCircular_of_isIrreducibleOperator_of_isCircular`: every irreducible
  circular operator on a separable complex Hilbert space is strongly circular (Arveson–Hadwin–
  Hoover–Kymala, *Indiana Univ. Math. J.* **33** (1984), no. 4, 583–595).
* `ContinuousLinearMap.isStronglyCircular_forwardShift`,
  `ContinuousLinearMap.continuous_shiftCircularRep`, and
  `ContinuousLinearMap.not_continuous_coe_shiftCircularRep`: the canonical unilateral forward shift
  on `lp (fun _ : ℕ ↦ ℂ) 2` is strongly circular via a diagonal `Circle`-action that is strongly
  continuous yet norm-discontinuous.
-/

public section

open scoped ENNReal Topology InnerProductSpace
open Filter TopologicalSpace

noncomputable section

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap (forwardShift forwardShift_apply_zero forwardShift_apply_succ)

section ComplexCircular

open InnerProductSpace TopologicalGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every unitary operator commuting with an irreducible operator `T : H →L[ℂ] H` on a nontrivial
complex Hilbert space is a scalar unitary in the range of `StrongUnitary.scalarCircleHom H`. -/
theorem IsIrreducibleOperator.unitary_commute_mem_range_scalarCircle [Nontrivial H]
    {T : H →L[ℂ] H} (hT : T.IsIrreducibleOperator) (U : StrongUnitary ℂ H)
    (hUT : Commute (U : H →L[ℂ] H) T) :
    U ∈ Set.range (StrongUnitary.scalarCircleHom H) := by
  have hUT_adj : Commute (U : H →L[ℂ] H) (ContinuousLinearMap.adjoint T) := by
    have hadj : ContinuousLinearMap.adjoint T ∘L ContinuousLinearMap.adjoint (U : H →L[ℂ] H) =
        ContinuousLinearMap.adjoint (U : H →L[ℂ] H) ∘L ContinuousLinearMap.adjoint T := by
      have h1 : ContinuousLinearMap.adjoint ((U : H →L[ℂ] H) ∘L T) =
          ContinuousLinearMap.adjoint (T ∘L (U : H →L[ℂ] H)) := congrArg _ hUT.eq
      rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at h1
    calc (U : H →L[ℂ] H) ∘L ContinuousLinearMap.adjoint T
        = (U : H →L[ℂ] H) ∘L ContinuousLinearMap.adjoint T ∘L
            (ContinuousLinearMap.adjoint (U : H →L[ℂ] H) ∘L (U : H →L[ℂ] H)) := by
          rw [U.adjoint_comp_self]; ext x; simp
      _ = ((U : H →L[ℂ] H) ∘L ContinuousLinearMap.adjoint (U : H →L[ℂ] H)) ∘L
            (ContinuousLinearMap.adjoint T ∘L (U : H →L[ℂ] H)) := by
          have h1 : (U : H →L[ℂ] H) ∘L ContinuousLinearMap.adjoint T ∘L
              ContinuousLinearMap.adjoint (U : H →L[ℂ] H) ∘L (U : H →L[ℂ] H) =
              (U : H →L[ℂ] H) ∘L (ContinuousLinearMap.adjoint T ∘L
                ContinuousLinearMap.adjoint (U : H →L[ℂ] H)) ∘L (U : H →L[ℂ] H) := by ext x; simp
          rw [h1, hadj]; ext x; simp
      _ = ContinuousLinearMap.adjoint T ∘L (U : H →L[ℂ] H) := by
          rw [U.self_comp_adjoint]; ext x; simp
  obtain ⟨c, hc⟩ := (isIrreducibleOperator_iff_commute_eq_smul_one.mp hT) (U : H →L[ℂ] H)
    hUT hUT_adj
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hnorm_c : ‖c‖ = 1 := by
    have h1 : ‖(U : H →L[ℂ] H) x‖ = ‖c • x‖ := by rw [hc, smul_apply, one_apply_eq_self]
    rw [U.norm_map, norm_smul] at h1
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (h1.symm.trans (one_mul ‖x‖).symm)
  let ζ : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hnorm_c⟩
  refine ⟨ζ, ?_⟩
  rw [StrongUnitary.scalarCircleHom_apply]
  exact StrongUnitary.coe_inj.mp hc.symm

/-- A bounded linear operator `T : H →L[ℂ] H` is *circular* if for every `ζ : Circle`, there exists
a unitary operator `U : StrongUnitary ℂ H` intertwining `T` and `(ζ : ℂ) • T`. -/
@[expose] def IsCircular (T : H →L[ℂ] H) : Prop :=
  ∀ ζ : Circle, ∃ U : StrongUnitary ℂ H, (U : H →L[ℂ] H) ∘L T = (ζ : ℂ) • (T ∘L (U : H →L[ℂ] H))

/-- Unfolds `ContinuousLinearMap.IsCircular`. -/
theorem isCircular_def : (IsCircular : (H →L[ℂ] H) → Prop) = fun T ↦
    ∀ ζ : Circle, ∃ U : StrongUnitary ℂ H,
      (U : H →L[ℂ] H) ∘L T = (ζ : ℂ) • (T ∘L (U : H →L[ℂ] H)) := rfl

/-- Characterization of `ContinuousLinearMap.IsCircular`. -/
@[simp] theorem isCircular_iff (T : H →L[ℂ] H) : T.IsCircular ↔
    ∀ ζ : Circle, ∃ U : StrongUnitary ℂ H,
      (U : H →L[ℂ] H) ∘L T = (ζ : ℂ) • (T ∘L (U : H →L[ℂ] H)) := Iff.rfl

/-- A bounded linear operator `T : H →L[ℂ] H` is *strongly circular* if there exists a strongly
continuous unitary representation `π : Circle →* StrongUnitary ℂ H` intertwining `T` and
`(ζ : ℂ) • T` for every `ζ : Circle`. -/
@[expose] def IsStronglyCircular (T : H →L[ℂ] H) : Prop :=
  ∃ π : Circle →* StrongUnitary ℂ H, Continuous π ∧ ∀ ζ : Circle,
    (π ζ : H →L[ℂ] H) ∘L T = (ζ : ℂ) • (T ∘L (π ζ : H →L[ℂ] H))

/-- Unfolds `ContinuousLinearMap.IsStronglyCircular`. -/
theorem isStronglyCircular_def : (IsStronglyCircular : (H →L[ℂ] H) → Prop) = fun T ↦
    ∃ π : Circle →* StrongUnitary ℂ H, Continuous π ∧ ∀ ζ : Circle,
      (π ζ : H →L[ℂ] H) ∘L T = (ζ : ℂ) • (T ∘L (π ζ : H →L[ℂ] H)) := rfl

/-- Characterization of `ContinuousLinearMap.IsStronglyCircular`. -/
@[simp] theorem isStronglyCircular_iff (T : H →L[ℂ] H) : T.IsStronglyCircular ↔
    ∃ π : Circle →* StrongUnitary ℂ H, Continuous π ∧ ∀ ζ : Circle,
      (π ζ : H →L[ℂ] H) ∘L T = (ζ : ℂ) • (T ∘L (π ζ : H →L[ℂ] H)) := Iff.rfl

/-- Every strongly circular operator is circular. -/
theorem IsStronglyCircular.isCircular {T : H →L[ℂ] H} (hT : T.IsStronglyCircular) :
    T.IsCircular := by obtain ⟨π, -, hπ⟩ := hT; exact fun ζ ↦ ⟨π ζ, hπ ζ⟩

/-- The zero operator is strongly circular via the trivial representation. -/
theorem isStronglyCircular_zero : (0 : H →L[ℂ] H).IsStronglyCircular :=
  ⟨1, continuous_const, fun _ ↦ by simp⟩

/-! ### The Circular Intertwiner Group and Circular Symmetry Subgroup -/

/-- The subgroup of pairs `(ζ, U) : Circle × StrongUnitary ℂ H` satisfying the circular covariance
relation `(U : H →L[ℂ] H) ∘L T = (ζ : ℂ) • (T ∘L (U : H →L[ℂ] H))`. -/
def circularIntertwinerSubgroup (T : H →L[ℂ] H) : Subgroup (Circle × StrongUnitary ℂ H) where
  carrier := {g | (g.2 : H →L[ℂ] H) ∘L T = (g.1 : ℂ) • (T ∘L (g.2 : H →L[ℂ] H))}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Prod.snd_one, Prod.fst_one, StrongUnitary.coe_one,
      Circle.coe_one, one_smul]; ext x; simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.snd_mul, Prod.fst_mul, StrongUnitary.coe_mul,
      Circle.coe_mul] at ha hb ⊢
    calc ((a.2 : H →L[ℂ] H) ∘L (b.2 : H →L[ℂ] H)) ∘L T
        = (a.2 : H →L[ℂ] H) ∘L ((b.2 : H →L[ℂ] H) ∘L T) := by ext x; simp
      _ = (b.1 : ℂ) • (((a.2 : H →L[ℂ] H) ∘L T) ∘L (b.2 : H →L[ℂ] H)) := by
          rw [hb]; ext x; simp [ContinuousLinearMap.comp_apply]
      _ = ((a.1 : ℂ) * (b.1 : ℂ)) • (T ∘L ((a.2 : H →L[ℂ] H) ∘L (b.2 : H →L[ℂ] H))) := by
          rw [ha]; ext x; simp only [ContinuousLinearMap.comp_apply, smul_apply, mul_smul]
          exact smul_comm (b.1 : ℂ) (a.1 : ℂ) _
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Prod.snd_inv, Prod.fst_inv] at ha ⊢
    have h1 : T ∘L ((a.2⁻¹ : StrongUnitary ℂ H) : H →L[ℂ] H) =
        (a.1 : ℂ) • (((a.2⁻¹ : StrongUnitary ℂ H) : H →L[ℂ] H) ∘L T) := by
      calc T ∘L ((a.2⁻¹ : StrongUnitary ℂ H) : H →L[ℂ] H)
          = ((a.2⁻¹ : StrongUnitary ℂ H) : H →L[ℂ] H) ∘L ((a.2 : H →L[ℂ] H) ∘L T) ∘L
              ((a.2⁻¹ : StrongUnitary ℂ H) : H →L[ℂ] H) := by
            have hleft : ((a.2⁻¹ : StrongUnitary ℂ H) : H →L[ℂ] H) ∘L ((a.2 : H →L[ℂ] H) ∘L T) ∘L
                ((a.2⁻¹ : StrongUnitary ℂ H) : H →L[ℂ] H) =
                (((a.2⁻¹ : StrongUnitary ℂ H) : H →L[ℂ] H) ∘L (a.2 : H →L[ℂ] H)) ∘L
                (T ∘L ((a.2⁻¹ : StrongUnitary ℂ H) : H →L[ℂ] H)) := by ext x; simp
            rw [hleft, StrongUnitary.coe_inv, a.2.adjoint_comp_self]; ext x; simp
        _ = (a.1 : ℂ) • (((a.2⁻¹ : StrongUnitary ℂ H) : H →L[ℂ] H) ∘L T ∘L
              ((a.2 : H →L[ℂ] H) ∘L ((a.2⁻¹ : StrongUnitary ℂ H) : H →L[ℂ] H))) := by
            rw [ha]; ext x; simp [ContinuousLinearMap.comp_apply]
        _ = (a.1 : ℂ) • (((a.2⁻¹ : StrongUnitary ℂ H) : H →L[ℂ] H) ∘L T) := by
            rw [StrongUnitary.coe_inv, a.2.self_comp_adjoint]; ext x; simp
    ext x
    have hx := congrArg (fun f : H →L[ℂ] H ↦ ((a.1⁻¹ : Circle) : ℂ) • f x) h1
    simp only [smul_apply, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
      one_smul] at hx
    exact hx.symm

/-- First projection from `T.circularIntertwinerSubgroup` onto `Circle`. -/
def circularIntertwinerProj (T : H →L[ℂ] H) : T.circularIntertwinerSubgroup →* Circle where
  toFun g := g.1.1; map_one' := rfl; map_mul' _ _ := rfl

/-- The circular symmetry subgroup `𝒢(T) ≤ Circle`, consisting of all `ζ : Circle` for which
`T` is unitarily equivalent to `(ζ : ℂ) • T`. -/
def circularSymmetrySubgroup (T : H →L[ℂ] H) : Subgroup Circle :=
  T.circularIntertwinerProj.range

/-- Unfolds `ContinuousLinearMap.circularSymmetrySubgroup`. -/
theorem circularSymmetrySubgroup_def (T : H →L[ℂ] H) :
    T.circularSymmetrySubgroup = T.circularIntertwinerProj.range := by rfl

/-- Membership characterization for `ContinuousLinearMap.circularSymmetrySubgroup`. -/
@[simp] theorem mem_circularSymmetrySubgroup_iff {T : H →L[ℂ] H} {ζ : Circle} :
    ζ ∈ T.circularSymmetrySubgroup ↔
      ∃ U : StrongUnitary ℂ H, (U : H →L[ℂ] H) ∘L T = (ζ : ℂ) • (T ∘L (U : H →L[ℂ] H)) := by
  simp only [circularSymmetrySubgroup, MonoidHom.mem_range, circularIntertwinerProj,
    MonoidHom.coe_mk, OneHom.coe_mk, Subtype.exists]
  exact ⟨fun ⟨⟨z, U⟩, hU, hz⟩ ↦ ⟨U, hz ▸ hU⟩, fun ⟨U, hU⟩ ↦ ⟨(ζ, U), hU, rfl⟩⟩

/-- An operator `T` is circular if and only if its circular symmetry subgroup is all of `Circle`. -/
theorem isCircular_iff_circularSymmetrySubgroup_eq_top {T : H →L[ℂ] H} :
    T.IsCircular ↔ T.circularSymmetrySubgroup = ⊤ := by
  simp [isCircular_iff, Subgroup.eq_top_iff', mem_circularSymmetrySubgroup_iff]

/-- The circular intertwiner subgroup is closed in `Circle × StrongUnitary ℂ H`. -/
theorem isClosed_circularIntertwinerSubgroup (T : H →L[ℂ] H) :
    IsClosed (T.circularIntertwinerSubgroup : Set (Circle × StrongUnitary ℂ H)) := by
  have hid : Continuous (id : StrongUnitary ℂ H → StrongUnitary ℂ H) := continuous_id
  have heq : (T.circularIntertwinerSubgroup : Set (Circle × StrongUnitary ℂ H)) =
      ⋂ x : H, {g | (g.2 : H →L[ℂ] H) (T x) = (g.1 : ℂ) • T ((g.2 : H →L[ℂ] H) x)} := by
    ext g; simp [circularIntertwinerSubgroup, ContinuousLinearMap.ext_iff]
  rw [heq]; refine isClosed_iInter fun x ↦ isClosed_eq
    ((StrongUnitary.continuous_iff_forall_continuous.mp hid (T x)).comp continuous_snd)
    ((continuous_subtype_val.comp continuous_fst).smul (T.continuous.comp
      ((StrongUnitary.continuous_iff_forall_continuous.mp hid x).comp continuous_snd)))

/-- Central embedding of `Circle` into `T.circularIntertwinerSubgroup` via `ζ ↦ (1, ζ • 1)`. -/
def circularIntertwinerKerIncl (T : H →L[ℂ] H) :
    Circle →* T.circularIntertwinerSubgroup where
  toFun ζ := ⟨(1, StrongUnitary.scalarCircleHom H ζ), by
    change (StrongUnitary.scalarCircleHom H ζ : H →L[ℂ] H) ∘L T =
      ((1 : Circle) : ℂ) • (T ∘L (StrongUnitary.scalarCircleHom H ζ : H →L[ℂ] H))
    ext x; simp⟩
  map_one' := Subtype.ext (Prod.ext rfl (by ext x; simp))
  map_mul' a b := Subtype.ext (Prod.ext (by change (1 : Circle) = (1 : Circle) * 1; simp)
    (by
      change StrongUnitary.scalarCircleHom H (a * b) =
        StrongUnitary.scalarCircleHom H a * StrongUnitary.scalarCircleHom H b
      exact map_mul (StrongUnitary.scalarCircleHom H) a b))

private lemma continuous_circularIntertwinerProj (T : H →L[ℂ] H) :
    Continuous T.circularIntertwinerProj := continuous_fst.comp continuous_subtype_val

private lemma surjective_circularIntertwinerProj {T : H →L[ℂ] H} (hCirc : T.IsCircular) :
    Function.Surjective T.circularIntertwinerProj := fun ζ ↦ by
  obtain ⟨U, hU⟩ := hCirc ζ; exact ⟨⟨(ζ, U), hU⟩, rfl⟩

private lemma continuous_circularIntertwinerKerIncl (T : H →L[ℂ] H) :
    Continuous T.circularIntertwinerKerIncl :=
  ((continuous_const : Continuous (fun _ : Circle ↦ (1 : Circle))).prodMk
    (StrongUnitary.continuous_scalarCircleHom H)).subtype_mk fun ζ ↦ by
      change (StrongUnitary.scalarCircleHom H ζ : H →L[ℂ] H) ∘L T =
        ((1 : Circle) : ℂ) • (T ∘L (StrongUnitary.scalarCircleHom H ζ : H →L[ℂ] H))
      ext x; simp

private lemma injective_circularIntertwinerKerIncl [Nontrivial H] (T : H →L[ℂ] H) :
    Function.Injective T.circularIntertwinerKerIncl := fun _ _ h ↦
  StrongUnitary.scalarCircleHom_injective H
    (congrArg (fun g : T.circularIntertwinerSubgroup ↦ g.1.2) h)

private lemma range_circularIntertwinerKerIncl [Nontrivial H] {T : H →L[ℂ] H}
    (hIrr : T.IsIrreducibleOperator) :
    Set.range T.circularIntertwinerKerIncl =
      (T.circularIntertwinerProj.ker : Set T.circularIntertwinerSubgroup) := by
  ext g; simp only [SetLike.mem_coe, MonoidHom.mem_ker, circularIntertwinerProj, MonoidHom.coe_mk,
    OneHom.coe_mk, Set.mem_range, circularIntertwinerKerIncl, Subtype.ext_iff, Prod.ext_iff]
  refine ⟨fun ⟨ζ, hg1, _⟩ ↦ hg1.symm, fun hg1 ↦ ?_⟩
  have hcomm : Commute (g.1.2 : H →L[ℂ] H) T := by
    have hg := g.2
    change (g.1.2 : H →L[ℂ] H) ∘L T = (g.1.1 : ℂ) • (T ∘L (g.1.2 : H →L[ℂ] H)) at hg
    rw [hg1, Circle.coe_one, one_smul] at hg; exact hg
  obtain ⟨ζ, hζ⟩ := hIrr.unitary_commute_mem_range_scalarCircle g.1.2 hcomm
  exact ⟨ζ, hg1.symm, hζ⟩

/-- For an irreducible circular operator `T` on a nontrivial separable complex Hilbert space, the
circular intertwiner subgroup is compact. -/
theorem isCompact_circularIntertwinerSubgroup [SeparableSpace H] [Nontrivial H] {T : H →L[ℂ] H}
    (hIrr : T.IsIrreducibleOperator) (hCirc : T.IsCircular) :
    CompactSpace T.circularIntertwinerSubgroup := by
  have : PolishSpace T.circularIntertwinerSubgroup :=
    (isClosed_circularIntertwinerSubgroup T).polishSpace
  refine isCompact_of_isCompact_ker_of_surjective T.circularIntertwinerProj
    (isOpenMap_of_continuous_surjective_hom T.circularIntertwinerProj
      (continuous_circularIntertwinerProj T) (surjective_circularIntertwinerProj hCirc))
    (surjective_circularIntertwinerProj hCirc) ?_
  rw [← range_circularIntertwinerKerIncl hIrr]
  exact isCompact_range (continuous_circularIntertwinerKerIncl T)

private lemma circle_exp_zpow (k : ℤ) (x : ℝ) : Circle.exp x ^ k = Circle.exp ((k : ℝ) * x) := by
  ext; simp only [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
  push_cast; rw [mul_assoc]

/-- For an irreducible circular operator `T` on a nontrivial separable complex Hilbert space, the
circular intertwiner subgroup is abelian. -/
theorem mul_comm_circularIntertwinerSubgroup [SeparableSpace H] [Nontrivial H] {T : H →L[ℂ] H}
    (hIrr : T.IsIrreducibleOperator) (hCirc : T.IsCircular)
    (a b : T.circularIntertwinerSubgroup) : a * b = b * a := by
  have : PolishSpace T.circularIntertwinerSubgroup :=
    (isClosed_circularIntertwinerSubgroup T).polishSpace
  let p := T.circularIntertwinerProj; let ι := T.circularIntertwinerKerIncl
  have hp_open : IsOpenMap p := isOpenMap_of_continuous_surjective_hom p
    (continuous_circularIntertwinerProj T) (surjective_circularIntertwinerProj hCirc)
  have hι_central : ∀ (ζ : Circle) (g : T.circularIntertwinerSubgroup), ι ζ * g = g * ι ζ :=
    fun ζ g ↦ Subtype.ext (Prod.ext
      (by change (1 : Circle) * g.1.1 = g.1.1 * (1 : Circle); rw [one_mul, mul_one])
      (by change StrongUnitary.scalarCircleHom H ζ * g.1.2 =
            g.1.2 * StrongUnitary.scalarCircleHom H ζ
          rw [StrongUnitary.scalarCircleHom_apply]
          exact (StrongUnitary.commute_scalarCircle H ζ g.1.2).eq))
  have hker_range : ∀ g : T.circularIntertwinerSubgroup, p g = 1 → g ∈ Set.range ι := by
    intro g hg1
    have hmem : g ∈ (T.circularIntertwinerProj.ker : Set T.circularIntertwinerSubgroup) := by
      simpa [SetLike.mem_coe, MonoidHom.mem_ker] using hg1
    rwa [← range_circularIntertwinerKerIncl hIrr] at hmem
  let ω : ℕ → Circle := fun n ↦ Circle.exp (2 * Real.pi / (2 : ℝ) ^ n)
  choose b_seq hb_seq using fun n : ℕ ↦ surjective_circularIntertwinerProj hCirc (ω n)
  let D_set : ℕ → Set T.circularIntertwinerSubgroup :=
    fun n ↦ {g | ∃ (k : ℤ) (ζ : Circle), g = b_seq n ^ k * ι ζ}
  have hD_mono : Monotone D_set := by
    refine monotone_nat_of_le_succ ?_; rintro n _ ⟨k, ζ, rfl⟩
    have hker_mem : p (b_seq n * (b_seq (n + 1) ^ 2)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_pow, hb_seq n, hb_seq (n + 1)]
      have hsq : ω (n + 1) ^ 2 = ω n := by
        dsimp [ω]; rw [pow_two, ← Circle.exp_add]; congr 1; rw [pow_succ']; ring
      rw [hsq, mul_inv_cancel]
    obtain ⟨ξ, hξ⟩ := hker_range _ hker_mem
    have hb_eq : b_seq n = ι ξ * b_seq (n + 1) ^ 2 := by rw [hξ, inv_mul_cancel_right]
    refine ⟨2 * k, ξ ^ k * ζ, ?_⟩
    have hcomm_pow : Commute (ι ξ) (b_seq (n + 1) ^ 2) := hι_central ξ (b_seq (n + 1) ^ 2)
    have hpow2 : (b_seq (n + 1) ^ (2 : ℕ)) ^ k = b_seq (n + 1) ^ ((2 : ℤ) * k) := by
      rw [← zpow_natCast (b_seq (n + 1)) 2, ← zpow_mul]; rfl
    calc b_seq n ^ k * ι ζ = (ι ξ ^ k * (b_seq (n + 1) ^ 2) ^ k) * ι ζ := by
          rw [hb_eq, hcomm_pow.mul_zpow]
      _ = ι (ξ ^ k * ζ) * b_seq (n + 1) ^ ((2 : ℤ) * k) := by
          rw [mul_assoc (ι ξ ^ k), (hι_central ζ ((b_seq (n + 1) ^ 2) ^ k)).symm, ← mul_assoc,
            map_mul, map_zpow, hpow2]
      _ = b_seq (n + 1) ^ (2 * k) * ι (ξ ^ k * ζ) :=
          hι_central (ξ ^ k * ζ) (b_seq (n + 1) ^ (2 * k))
  let D : Set T.circularIntertwinerSubgroup := ⋃ n : ℕ, D_set n
  have hD_comm : ∀ x ∈ D, ∀ y ∈ D, x * y = y * x := by
    rintro x hx y hy
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx; obtain ⟨m, hym⟩ := Set.mem_iUnion.mp hy
    obtain ⟨k, ζ, rfl⟩ := hD_mono (le_max_left n m) hxn
    obtain ⟨l, η, rfl⟩ := hD_mono (le_max_right n m) hym
    have h1 := hι_central ζ (b_seq (max n m) ^ l); have h2 := hι_central η (b_seq (max n m) ^ k)
    have h3 := hι_central ζ (ι η)
    have hpow_comm :
        b_seq (max n m) ^ k * b_seq (max n m) ^ l = b_seq (max n m) ^ l * b_seq (max n m) ^ k :=
      ((Commute.self_zpow (b_seq (max n m)) k).zpow_left l).symm.eq
    calc b_seq (max n m) ^ k * ι ζ * (b_seq (max n m) ^ l * ι η)
        = b_seq (max n m) ^ k * (ι ζ * b_seq (max n m) ^ l) * ι η := by simp only [mul_assoc]
      _ = b_seq (max n m) ^ k * b_seq (max n m) ^ l * ι ζ * ι η := by rw [h1]; simp only [mul_assoc]
      _ = b_seq (max n m) ^ l * b_seq (max n m) ^ k * ι η * ι ζ := by
          rw [hpow_comm, mul_assoc _ (ι ζ) (ι η), h3, ← mul_assoc]
      _ = b_seq (max n m) ^ l * (b_seq (max n m) ^ k * ι η) * ι ζ := by simp only [mul_assoc]
      _ = b_seq (max n m) ^ l * ι η * (b_seq (max n m) ^ k * ι ζ) := by
          rw [← h2]; simp only [mul_assoc]
  have hD_dense : Dense D := by
    rw [dense_iff_inter_open]; intro U hU_open hU_ne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hp_open U hU_open)
      (p hU_ne.some) ⟨hU_ne.some, hU_ne.some_mem, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * Real.pi / (2 : ℝ) ^ n < ε := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε h2pi) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨n, ?_⟩; rw [one_div, inv_pow] at hn; rw [div_eq_mul_inv, mul_comm]
      exact (lt_div_iff₀ h2pi).mp hn
    set θ₀ : ℝ := Complex.arg (p hU_ne.some : ℂ)
    set k : ℤ := ⌊θ₀ / (2 * Real.pi / (2 : ℝ) ^ n)⌋
    have hz_ball :
        Circle.exp ((k : ℝ) * (2 * Real.pi / (2 : ℝ) ^ n)) ∈ Metric.ball (p hU_ne.some) ε := by
      rw [Metric.mem_ball]
      change dist ((Circle.exp ((k : ℝ) * (2 * Real.pi / (2 : ℝ) ^ n)) : Circle) : ℂ)
        ((p hU_ne.some : Circle) : ℂ) < ε
      rw [dist_eq_norm]
      have hp_eq : ((p hU_ne.some : Circle) : ℂ) = (Circle.exp θ₀ : ℂ) :=
        congrArg Subtype.val (Circle.exp_arg (p hU_ne.some)).symm
      rw [hp_eq]; have hstep_pos : (0 : ℝ) < 2 * Real.pi / (2 : ℝ) ^ n := by positivity
      have hk1 : (k : ℝ) * (2 * Real.pi / (2 : ℝ) ^ n) ≤ θ₀ :=
        (le_div_iff₀ hstep_pos).mp (Int.floor_le _)
      have hk2 : θ₀ < ((k : ℝ) + 1) * (2 * Real.pi / (2 : ℝ) ^ n) :=
        (div_lt_iff₀ hstep_pos).mp (Int.lt_floor_add_one _)
      have hexp_lip : ∀ x y : ℝ, ‖(Circle.exp x : ℂ) - (Circle.exp y : ℂ)‖ ≤ ‖x - y‖ :=
        fun x y ↦ by
          simp only [Circle.coe_exp, Real.norm_eq_abs]; set m : ℝ := (x + y) / 2
          set d : ℝ := (x - y) / 2
          have hx_eq : (x : ℂ) * Complex.I = (m : ℂ) * Complex.I + (d : ℂ) * Complex.I := by
            dsimp [m, d]; push_cast; ring
          have hy_eq : (y : ℂ) * Complex.I =
              (m : ℂ) * Complex.I + ((-d : ℝ) : ℂ) * Complex.I := by
            dsimp [m, d]; push_cast; ring
          have hfac : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
              Complex.exp ((m : ℂ) * Complex.I) *
                (Complex.exp ((d : ℂ) * Complex.I) -
                  Complex.exp (((-d : ℝ) : ℂ) * Complex.I)) := by
            rw [hx_eq, hy_eq, Complex.exp_add, Complex.exp_add]; ring
          have hdiff : Complex.exp ((d : ℂ) * Complex.I) -
              Complex.exp (((-d : ℝ) : ℂ) * Complex.I) = 2 * (Real.sin d : ℂ) * Complex.I := by
            rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
            push_cast; ring
          rw [hfac, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
            Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
          have hsin : |Real.sin d| ≤ |d| := Real.abs_sin_le_abs (x := d)
          have hd_abs : 2 * |d| = |x - y| := by
            dsimp [d]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
          linarith
      calc ‖(Circle.exp ((k : ℝ) * (2 * Real.pi / (2 : ℝ) ^ n)) : ℂ) - (Circle.exp θ₀ : ℂ)‖
          ≤ ‖(k : ℝ) * (2 * Real.pi / (2 : ℝ) ^ n) - θ₀‖ := hexp_lip _ _
        _ = θ₀ - (k : ℝ) * (2 * Real.pi / (2 : ℝ) ^ n) := by
            rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk1)]
        _ < ε := by linarith
    obtain ⟨g₁, hg₁U, hpg₁⟩ := hball hz_ball
    have hker_mem : p ((b_seq n ^ k)⁻¹ * g₁) = 1 := by
      rw [map_mul, map_inv, map_zpow, hpg₁, hb_seq n]; dsimp [ω]
      rw [circle_exp_zpow, mul_comm (k : ℝ), inv_mul_cancel]
    obtain ⟨ζ, hζ⟩ := hker_range _ hker_mem
    exact ⟨g₁, hg₁U, Set.mem_iUnion.mpr ⟨n, ⟨k, ζ, by rw [hζ, mul_inv_cancel_left]⟩⟩⟩
  have hcl : (a, b) ∈ closure (D ×ˢ D) := (hD_dense.prod hD_dense) (a, b)
  exact closure_minimal (fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hD_comm x hx y hy)
    (isClosed_eq (continuous_fst.mul continuous_snd) (continuous_snd.mul continuous_fst)) hcl

/-- **Arveson–Hadwin–Hoover–Kymala theorem**: every irreducible circular operator on a separable
complex Hilbert space is strongly circular. -/
theorem isStronglyCircular_of_isIrreducibleOperator_of_isCircular [SeparableSpace H]
    {T : H →L[ℂ] H} (hIrr : T.IsIrreducibleOperator) (hCirc : T.IsCircular) :
    T.IsStronglyCircular := by
  by_cases hT0 : T = 0
  · subst hT0; exact isStronglyCircular_zero
  · have : Nontrivial H := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hT0 (ContinuousLinearMap.ext fun x ↦ Subsingleton.elim _ _)
    have : PolishSpace T.circularIntertwinerSubgroup :=
      (isClosed_circularIntertwinerSubgroup T).polishSpace
    have : CompactSpace T.circularIntertwinerSubgroup :=
      isCompact_circularIntertwinerSubgroup hIrr hCirc
    let : CommGroup T.circularIntertwinerSubgroup :=
      { (inferInstance : Group T.circularIntertwinerSubgroup) with
        mul_comm := mul_comm_circularIntertwinerSubgroup hIrr hCirc }
    obtain ⟨s, hs_cont, hs_sec⟩ := exists_continuous_section_of_central_circle_extension
      T.circularIntertwinerProj (continuous_circularIntertwinerProj T)
      (surjective_circularIntertwinerProj hCirc) T.circularIntertwinerKerIncl
      (continuous_circularIntertwinerKerIncl T) (injective_circularIntertwinerKerIncl T)
      (range_circularIntertwinerKerIncl hIrr)
    let π : Circle →* StrongUnitary ℂ H :=
      (MonoidHom.snd Circle (StrongUnitary ℂ H)).comp (T.circularIntertwinerSubgroup.subtype.comp s)
    refine ⟨π, (continuous_snd.comp continuous_subtype_val).comp hs_cont, fun ζ ↦ ?_⟩
    have hsec_ζ : (s ζ).1.1 = ζ := DFunLike.congr_fun hs_sec ζ; have hmem_ζ := (s ζ).2
    change (π ζ : H →L[ℂ] H) ∘L T = ((s ζ).1.1 : ℂ) • (T ∘L (π ζ : H →L[ℂ] H)) at hmem_ζ
    rwa [hsec_ζ] at hmem_ζ

end ComplexCircular

/-! ### Non-Degenerate Witnesses on `ℂ` and `ℓ²(ℕ, ℂ)` -/

section Witnesses

open InnerProductSpace

private noncomputable abbrev L2C := lp (fun _ : ℕ ↦ ℂ) 2

/-- The zero operator on `ℂ` is irreducible. -/
theorem isIrreducibleOperator_zero_complex : (0 : ℂ →L[ℂ] ℂ).IsIrreducibleOperator := by
  rw [isIrreducibleOperator_iff_commute_eq_smul_one]
  intro S _ _
  exact ⟨S 1, by ext; simp [mul_comm]⟩

/-- The zero operator on `ℂ` is strongly circular. -/
theorem isStronglyCircular_zero_complex : (0 : ℂ →L[ℂ] ℂ).IsStronglyCircular :=
  isStronglyCircular_zero

/-- The identity operator on `ℂ` is not circular. -/
theorem not_isCircular_id_complex : ¬ (1 : ℂ →L[ℂ] ℂ).IsCircular := by
  intro h; obtain ⟨U, hU⟩ := h ⟨-1, mem_sphere_zero_iff_norm.mpr (by norm_num)⟩
  have h1 := congrArg (fun f : ℂ →L[ℂ] ℂ ↦ f 1) hU
  simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self, smul_apply, smul_eq_mul] at h1
  have hzero : (U : ℂ →L[ℂ] ℂ) 1 = 0 := by
    have : (2 : ℂ) * (U : ℂ →L[ℂ] ℂ) 1 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hnorm := U.norm_map (1 : ℂ)
  rw [hzero, norm_zero, norm_one] at hnorm; exact zero_ne_one hnorm

private def shiftDiagSeq (ζ : Circle) (f : lp (fun _ : ℕ ↦ ℂ) 2) : PreLp (fun _ : ℕ ↦ ℂ) :=
  fun n ↦ (ζ : ℂ) ^ n * f n

private lemma memℓp_shiftDiagSeq (ζ : Circle) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (shiftDiagSeq ζ f) 2 := by
  refine memℓp_gen ?_; rw [ENNReal.toReal_ofNat]
  simpa [shiftDiagSeq, norm_mul, norm_pow, Circle.norm_coe] using
    (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private def shiftDiagonalOp (ζ : Circle) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨shiftDiagSeq ζ f, memℓp_shiftDiagSeq ζ f⟩
      map_add' := fun f g ↦ by ext n; simp [shiftDiagSeq, mul_add]
      map_smul' := fun c f ↦ by
        ext n; change shiftDiagSeq ζ (c • f) n = c * shiftDiagSeq ζ f n
        simp only [shiftDiagSeq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }
    1 fun f ↦ by
    rw [one_mul]; let y : L2C := ⟨shiftDiagSeq ζ f, memℓp_shiftDiagSeq ζ f⟩
    have hpos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    suffices ‖y‖ ^ (2 : ℝ) = ‖f‖ ^ (2 : ℝ) from
      (Real.rpow_left_injOn hpos.ne' (norm_nonneg _) (norm_nonneg _) this).le
    have hy_norm := lp.norm_rpow_eq_tsum hpos y; have hf_norm := lp.norm_rpow_eq_tsum hpos f
    rw [ENNReal.toReal_ofNat] at hy_norm hf_norm; rw [hy_norm, hf_norm]
    simp [y, shiftDiagSeq, norm_pow, Circle.norm_coe]

private lemma shiftDiagonalOp_apply (ζ : Circle) (f : L2C) (n : ℕ) :
    shiftDiagonalOp ζ f n = (ζ : ℂ) ^ n * f n := by
  simp [shiftDiagonalOp, LinearMap.mkContinuous_apply, shiftDiagSeq]

/-- The diagonal unitary representation `π(ζ)(x_n) = (ζ^n x_n)` on `lp (fun _ : ℕ ↦ ℂ) 2`
implementing the circular covariance of `forwardShift`. -/
noncomputable def shiftCircularRep : Circle →* StrongUnitary ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  toFun ζ := ⟨⟨shiftDiagonalOp ζ, by
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint]
    have hadj : ContinuousLinearMap.adjoint (shiftDiagonalOp ζ) = shiftDiagonalOp ζ⁻¹ := by
      refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun n ↦ ?_; rw [shiftDiagonalOp_apply, shiftDiagonalOp_apply]
      simp only [RCLike.inner_apply, star_mul, star_pow, Circle.coe_inv_eq_conj,
        starRingEnd_apply]; ring
    rw [hadj]; refine ⟨ContinuousLinearMap.ext fun f ↦ ?_, ContinuousLinearMap.ext fun f ↦ ?_⟩
    · ext n; change shiftDiagonalOp ζ⁻¹ (shiftDiagonalOp ζ f) n = f n
      rw [shiftDiagonalOp_apply, shiftDiagonalOp_apply, ← mul_assoc, ← mul_pow,
        ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_pow, one_mul]
    · ext n; change shiftDiagonalOp ζ (shiftDiagonalOp ζ⁻¹ f) n = f n
      rw [shiftDiagonalOp_apply, shiftDiagonalOp_apply, ← mul_assoc, ← mul_pow,
        ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_pow, one_mul]⟩⟩
  map_one' := by ext f n; simp [shiftDiagonalOp_apply]
  map_mul' ζ η := by ext f n; simp [shiftDiagonalOp_apply, Circle.coe_mul, mul_pow, mul_assoc]

private lemma shiftCircularRep_apply (ζ : Circle) (f : L2C) (n : ℕ) :
    (shiftCircularRep ζ).val.1 f n = (ζ : ℂ) ^ n * f n := by
  simp [shiftCircularRep, shiftDiagonalOp_apply]

/-- The diagonal representation `shiftCircularRep` is strongly continuous. -/
theorem continuous_shiftCircularRep : Continuous shiftCircularRep := by
  rw [StrongUnitary.continuous_iff_forall_continuous]; intro f
  let approx : ℕ → Circle → L2C :=
    fun N ζ ↦ ∑ n ∈ Finset.range N, lp.single 2 n ((ζ : ℂ) ^ n * f n)
  have happrox_cont : ∀ N : ℕ, Continuous (approx N) := by
    intro N; induction N with
    | zero => simp [approx, continuous_const]
    | succ N ih =>
      simp only [approx, Finset.sum_range_succ]
      have hsingle_cont : Continuous (lp.single (E := fun _ : ℕ ↦ ℂ) 2 N) :=
        (lp.isometry_single (E := fun _ : ℕ ↦ ℂ) (p := 2) N).continuous
      exact ih.add (hsingle_cont.comp ((continuous_subtype_val.pow N).mul continuous_const))
  have hunif : TendstoUniformly approx (fun ζ : Circle ↦ (shiftCircularRep ζ).val.1 f) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    have hsum : Summable (fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ)) := by
      simpa using (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have htail : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ‖f (n + N)‖ ^ (2 : ℝ)) atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ))
    filter_upwards [Metric.tendsto_nhds.mp htail (ε ^ 2) (sq_pos_of_pos hε)] with N hN ζ
    rw [Real.dist_eq, sub_zero] at hN; let diff : L2C := (shiftCircularRep ζ).val.1 f - approx N ζ
    rw [dist_eq_norm]; change ‖diff‖ < ε; have hpos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hsq_eq : ‖diff‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖f (n + N)‖ ^ (2 : ℝ) := by
      have hdiff_norm := lp.norm_rpow_eq_tsum hpos diff
      rw [ENNReal.toReal_ofNat] at hdiff_norm; rw [hdiff_norm]
      have hterm : ∀ n : ℕ, ‖diff n‖ ^ (2 : ℝ) = if n < N then 0 else ‖f n‖ ^ (2 : ℝ) := by
        intro n; have happ : approx N ζ n = if n < N then (ζ : ℂ) ^ n * f n else 0 := by
          dsimp [approx]; rw [lp.coeFn_sum, Finset.sum_apply]; by_cases hn : n < N
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hn).elim, Finset.sum_eq_single n]
            · simp [lp.single_apply]
            · intro k _ hkn; simp [lp.single_apply, Ne.symm hkn]
            · intro hmem; exact (hmem (Finset.mem_range.mpr hn)).elim
          · rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have := Finset.mem_range.mp hk; simp [lp.single_apply, show n ≠ k by omega]
        change ‖(shiftCircularRep ζ).val.1 f n - approx N ζ n‖ ^ (2 : ℝ) = _
        rw [shiftCircularRep_apply, happ]; split_ifs
        · simp
        · simp [norm_pow, Circle.norm_coe]
      simp_rw [hterm]
      have hsum_ite : Summable (fun n : ℕ ↦ if n < N then (0 : ℝ) else ‖f n‖ ^ (2 : ℝ)) :=
        hsum.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) fun n ↦ by split_ifs <;> simp
      rw [← hsum_ite.sum_add_tsum_nat_add N,
        Finset.sum_eq_zero fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mp hn)).elim,
        zero_add]
      exact tsum_congr fun n ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    have hlt_sq : ‖diff‖ ^ 2 < ε ^ 2 := by
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2, Real.rpow_natCast] at hsq_eq; rw [hsq_eq]; exact (le_abs_self _).trans_lt hN
    nlinarith [norm_nonneg diff]
  exact hunif.continuous (Filter.Eventually.of_forall happrox_cont).frequently

/-- The diagonal representation `shiftCircularRep` is not continuous in the operator-norm
topology on `lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem not_continuous_coe_shiftCircularRep :
    ¬ Continuous (fun ζ : Circle ↦
      (shiftCircularRep ζ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
  intro hcont; let ζ_seq : ℕ → Circle := fun n ↦ Circle.exp (Real.pi / (2 : ℝ) ^ n)
  have hlim : Tendsto ζ_seq atTop (𝓝 1) := by
    have hang : Tendsto (fun n : ℕ ↦ Real.pi / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    simpa only [Function.comp_def, Circle.exp_zero] using
      Circle.exp.continuous.continuousAt.tendsto.comp hang
  have hop_lim : Tendsto (fun n : ℕ ↦ (shiftCircularRep (ζ_seq n)).val.1) atTop (𝓝 1) := by
    simpa only [Function.comp_def, map_one, StrongUnitary.coe_one] using
      hcont.continuousAt.tendsto.comp hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hop_lim 1 zero_lt_one)
  let e_N : L2C := lp.single 2 (2 ^ N) 1
  have he_norm : ‖e_N‖ = 1 := by dsimp [e_N]; rw [lp.norm_single (by norm_num)]; simp
  have hdist_ge : (2 : ℝ) ≤ dist (shiftCircularRep (ζ_seq N)).val.1 1 := by
    rw [dist_eq_norm]
    have h1 := ContinuousLinearMap.le_opNorm ((shiftCircularRep (ζ_seq N)).val.1 - 1) e_N
    rw [he_norm, mul_one] at h1; refine le_trans ?_ h1
    have hcoord : ‖(((shiftCircularRep (ζ_seq N)).val.1 - 1) e_N) (2 ^ N)‖ ≤
        ‖((shiftCircularRep (ζ_seq N)).val.1 - 1) e_N‖ :=
      lp.norm_apply_le_norm (by norm_num) _ (2 ^ N)
    refine le_trans ?_ hcoord
    rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, one_apply_eq_self, shiftCircularRep_apply]
    have hpow_pi : (ζ_seq N : ℂ) ^ (2 ^ N) = -1 := by
      simp only [ζ_seq, Circle.coe_exp, ← Complex.exp_nat_mul]
      have hmul : ((2 ^ N : ℕ) : ℝ) * (Real.pi / (2 : ℝ) ^ N) = Real.pi := by
        rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
      have hmul' : ((2 ^ N : ℕ) : ℂ) * (↑(Real.pi / (2 : ℝ) ^ N) * Complex.I) =
          ↑Real.pi * Complex.I := by
        push_cast; rw [← mul_assoc]; congr 1; exact_mod_cast hmul
      rw [hmul', Complex.exp_pi_mul_I]
    simp [e_N, lp.single_apply, hpow_pi]; norm_num
  linarith [hN N le_rfl]

/-- The canonical unilateral forward shift on `lp (fun _ : ℕ ↦ ℂ) 2` is strongly circular. -/
theorem isStronglyCircular_forwardShift : forwardShift.IsStronglyCircular := by
  refine ⟨shiftCircularRep, continuous_shiftCircularRep, fun ζ ↦ ?_⟩; ext f n
  change (shiftCircularRep ζ).val.1 (forwardShift f) n =
    (ζ : ℂ) * forwardShift ((shiftCircularRep ζ).val.1 f) n
  rcases n with _ | n
  · rw [shiftCircularRep_apply, forwardShift_apply_zero, forwardShift_apply_zero]; simp
  · rw [shiftCircularRep_apply, forwardShift_apply_succ, forwardShift_apply_succ,
      shiftCircularRep_apply, pow_succ', mul_assoc]

end Witnesses

end ContinuousLinearMap

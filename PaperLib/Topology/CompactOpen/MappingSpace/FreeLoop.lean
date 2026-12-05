module

public import PaperLib.Topology.Circle.Bruschlinsky
public import PaperLib.Topology.Path.Space.FreeLoop
public import TauCeti.Topology.MappingSpace.Sphere.Moore

import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Circle.Degree

/-!
# Free-Loop Symmetries, Dihedral Actions, and Sphere Mapping Spaces

Functoriality, involutive reversal, and circle rotation on `C(Circle, Q)`,
`TauCeti.ClosedUnitPath`, and `TauCeti.contractibleLoops`; naturality and reversal intertwining of
the Moore free-loop comparison; polar and equatorial involutions on `TauCeti.Sphere2` and
`C(TauCeti.Sphere2, Q)`; phase lifting, nullhomotopy, and path-connectedness of higher-sphere
circle mapping spaces; and sharpness witnesses on `Circle`.

## Main declarations

- `PaperLib.ClosedUnitPath.map`, `PaperLib.ClosedUnitPath.symmHomeomorph`,
  `PaperLib.freeLoopSymmHomeomorph`, `PaperLib.basedMapCircleOneSymmHomeomorph`
- `PaperLib.circleRotateFreeLoop`, `PaperLib.circleRotateFreeLoopMap`,
  `PaperLib.joined_circleRotateFreeLoop`, `PaperLib.mapContractibleLoops`,
  `PaperLib.contractibleLoopsSymmHomeomorph`, `PaperLib.circleRotateContractibleLoops`
- `PaperLib.MooreFreeLoopSpace.ofCircleMap_comp`, `PaperLib.MooreFreeLoopSpace.toCircleMap_symm`,
  `PaperLib.MooreFreeLoopSpace.ofCircleMap_freeLoopSymmHomeomorph`
- `PaperLib.Sphere2.polarReflect`, `PaperLib.Sphere2.equatorialConj`,
  `PaperLib.basedMapSphere2EquatorialConjHomeomorph`, `PaperLib.ContinuousMap.hasPhaseLift_sphere`,
  `PaperLib.instPathConnectedSpaceBasedMapSphereCircle`,
  `PaperLib.ContinuousMap.instPathConnectedSpaceSphereCircle`
-/

public noncomputable section

namespace PaperLib

open scoped NNReal unitInterval ContinuousMap
open Metric unitInterval TauCeti

/-! ### Closed-path functoriality and involutive free-loop reversal -/

namespace ClosedUnitPath

section Functoriality
variable {Q R S : Type*} [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace S]

private theorem comp_closed (φ : C(Q, R)) (p : TauCeti.ClosedUnitPath Q) :
    (φ.comp p.1) 0 = (φ.comp p.1) 1 := by
  rw [_root_.ContinuousMap.comp_apply, _root_.ContinuousMap.comp_apply, p.2]

/-- Functorial pushforward on closed unit-interval paths induced by `φ : C(Q, R)`. -/
def map (φ : C(Q, R)) : C(TauCeti.ClosedUnitPath Q, TauCeti.ClosedUnitPath R) where
  toFun p := ⟨φ.comp p.1, comp_closed φ p⟩
  continuous_toFun :=
    ((_root_.ContinuousMap.continuous_postcomp φ).comp continuous_subtype_val).subtype_mk
      (comp_closed φ)

/-- Underlying-path formula for `PaperLib.ClosedUnitPath.map φ`. -/
theorem map_def (φ : C(Q, R)) :
    Subtype.val ∘ map φ = fun p : TauCeti.ClosedUnitPath Q ↦ φ.comp p.1 := by rfl

@[simp, grind =] theorem coe_map (φ : C(Q, R)) (p : TauCeti.ClosedUnitPath Q) :
    (map φ p : C(I, R)) = φ.comp p.1 := by rfl

/-- Pointwise evaluation formula for `PaperLib.ClosedUnitPath.map φ p`. -/
@[grind =] theorem map_apply (φ : C(Q, R)) (p : TauCeti.ClosedUnitPath Q) (t : I) :
    (map φ p).1 t = φ (p.1 t) := by rfl

/-- Functorial identity law for `PaperLib.ClosedUnitPath.map`. -/
@[simp, grind =] theorem map_id :
    map (_root_.ContinuousMap.id Q) = _root_.ContinuousMap.id (TauCeti.ClosedUnitPath Q) :=
  _root_.ContinuousMap.ext fun _ ↦ Subtype.ext (by simp)

/-- Functorial composition law for `PaperLib.ClosedUnitPath.map`. -/
@[simp, grind =] theorem map_comp (ψ : C(R, S)) (φ : C(Q, R)) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  _root_.ContinuousMap.ext fun _ ↦ Subtype.ext (by simp [_root_.ContinuousMap.comp_assoc])

@[simp, grind =] theorem map_const (φ : C(Q, R)) (q : Q) :
    map φ ⟨_root_.ContinuousMap.const I q, rfl⟩ = ⟨_root_.ContinuousMap.const I (φ q), rfl⟩ :=
  Subtype.ext (by ext; simp)

end Functoriality

section Reversal
variable {Q R : Type*} [TopologicalSpace Q] [TopologicalSpace R]

private theorem symm_closed (p : TauCeti.ClosedUnitPath Q) :
    (p.1.comp ⟨σ, continuous_symm⟩) 0 = (p.1.comp ⟨σ, continuous_symm⟩) 1 := by simpa using p.2.symm

private def symmAux (p : TauCeti.ClosedUnitPath Q) : TauCeti.ClosedUnitPath Q :=
  ⟨p.1.comp ⟨σ, continuous_symm⟩, symm_closed p⟩

variable (Q) in
/-- Involutive time-reversal homeomorphism `p ↦ (t ↦ p (1 - t))` on `TauCeti.ClosedUnitPath Q`. -/
def symmHomeomorph : TauCeti.ClosedUnitPath Q ≃ₜ TauCeti.ClosedUnitPath Q where
  toFun := symmAux
  invFun := symmAux
  left_inv p := Subtype.ext (_root_.ContinuousMap.ext fun t ↦ by simp [symmAux])
  right_inv p := Subtype.ext (_root_.ContinuousMap.ext fun t ↦ by simp [symmAux])
  continuous_toFun := ((_root_.ContinuousMap.continuous_precomp ⟨σ, continuous_symm⟩).comp
    continuous_subtype_val).subtype_mk symm_closed
  continuous_invFun := ((_root_.ContinuousMap.continuous_precomp ⟨σ, continuous_symm⟩).comp
    continuous_subtype_val).subtype_mk symm_closed

/-- Underlying-path formula for `PaperLib.ClosedUnitPath.symmHomeomorph`. -/
theorem symmHomeomorph_def (p : TauCeti.ClosedUnitPath Q) :
    (symmHomeomorph Q p : C(I, Q)) = p.1.comp ⟨σ, continuous_symm⟩ := by rfl

@[simp, grind =] theorem symmHomeomorph_apply (p : TauCeti.ClosedUnitPath Q) (t : I) :
    (symmHomeomorph Q p).1 t = p.1 (σ t) := by rfl

@[simp] theorem symmHomeomorph_symm : (symmHomeomorph Q).symm = symmHomeomorph Q := by rfl

/-- Pointwise evaluation formula for `(PaperLib.ClosedUnitPath.symmHomeomorph Q).symm`. -/
@[grind =] theorem symmHomeomorph_symm_apply (p : TauCeti.ClosedUnitPath Q) (t : I) :
    ((symmHomeomorph Q).symm p).1 t = p.1 (σ t) := by rfl

@[simp, grind =] theorem symmHomeomorph_self (p : TauCeti.ClosedUnitPath Q) :
    symmHomeomorph Q (symmHomeomorph Q p) = p := (symmHomeomorph Q).left_inv p

@[simp, grind =] theorem symmHomeomorph_const (q : Q) :
    symmHomeomorph Q ⟨_root_.ContinuousMap.const I q, rfl⟩ =
      ⟨_root_.ContinuousMap.const I q, rfl⟩ :=
  Subtype.ext (_root_.ContinuousMap.ext fun _ ↦ rfl)

/-- Closed-path pushforward commutes strictly with time reversal. -/
@[simp, grind =] theorem map_symmHomeomorph (φ : C(Q, R)) (p : TauCeti.ClosedUnitPath Q) :
    map φ (symmHomeomorph Q p) = symmHomeomorph R (map φ p) :=
  Subtype.ext (_root_.ContinuousMap.ext fun _ ↦ rfl)

end Reversal
end ClosedUnitPath

section CircleReversal
variable {Q R : Type*} [TopologicalSpace Q] [TopologicalSpace R]

/-- Naturality of `TauCeti.circleMapHomeomorphClosedUnitPath` under postcomposition with
`φ : C(Q, R)`. -/
theorem circleMapHomeomorphClosedUnitPath_comp (φ : C(Q, R)) (γ : C(Circle, Q)) :
    circleMapHomeomorphClosedUnitPath (φ.comp γ) =
      ClosedUnitPath.map φ (circleMapHomeomorphClosedUnitPath γ) :=
  Subtype.ext (by simp [_root_.ContinuousMap.comp_assoc])

/-- Naturality of `TauCeti.circleMapHomeomorphClosedUnitPath.symm` under
`PaperLib.ClosedUnitPath.map`. -/
@[simp, grind =] theorem circleMapHomeomorphClosedUnitPath_symm_map
    (φ : C(Q, R)) (p : TauCeti.ClosedUnitPath Q) :
    circleMapHomeomorphClosedUnitPath.symm (ClosedUnitPath.map φ p) =
      φ.comp (circleMapHomeomorphClosedUnitPath.symm p) :=
  circleMapHomeomorphClosedUnitPath.injective <| by
    rw [Homeomorph.apply_symm_apply, circleMapHomeomorphClosedUnitPath_comp,
      Homeomorph.apply_symm_apply]

/-- The quotient map `TauCeti.unitToCircle` intertwines unit-interval reversal `σ` with circle
inversion. -/
theorem unitToCircle_symm (t : I) : unitToCircle (σ t) = (unitToCircle t)⁻¹ := by
  rw [unitToCircle_apply, unitToCircle_apply, coe_symm_eq]
  have h : 2 * Real.pi * (1 - (t : ℝ)) = -(2 * Real.pi * (t : ℝ)) + 2 * Real.pi * (1 : ℤ) := by
    push_cast; ring
  rw [h, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one, Circle.exp_neg]

variable (Q) in
/-- Involutive circle-loop reversal homeomorphism `γ ↦ (z ↦ γ z⁻¹)` on `C(Circle, Q)`. -/
def freeLoopSymmHomeomorph : C(Circle, Q) ≃ₜ C(Circle, Q) where
  toFun γ := γ.comp ⟨Inv.inv, continuous_inv⟩
  invFun γ := γ.comp ⟨Inv.inv, continuous_inv⟩
  left_inv γ := by ext z; simp
  right_inv γ := by ext z; simp
  continuous_toFun := _root_.ContinuousMap.continuous_precomp ⟨Inv.inv, continuous_inv⟩
  continuous_invFun := _root_.ContinuousMap.continuous_precomp ⟨Inv.inv, continuous_inv⟩

/-- Definitional formula for `PaperLib.freeLoopSymmHomeomorph`. -/
theorem freeLoopSymmHomeomorph_def (γ : C(Circle, Q)) :
    freeLoopSymmHomeomorph Q γ = γ.comp ⟨Inv.inv, continuous_inv⟩ := by rfl

@[simp, grind =] theorem freeLoopSymmHomeomorph_apply (γ : C(Circle, Q)) (z : Circle) :
    freeLoopSymmHomeomorph Q γ z = γ z⁻¹ := by rfl

@[simp] theorem freeLoopSymmHomeomorph_symm :
    (freeLoopSymmHomeomorph Q).symm = freeLoopSymmHomeomorph Q := by rfl

/-- Pointwise evaluation formula for `(PaperLib.freeLoopSymmHomeomorph Q).symm`. -/
@[grind =] theorem freeLoopSymmHomeomorph_symm_apply (γ : C(Circle, Q)) (z : Circle) :
    (freeLoopSymmHomeomorph Q).symm γ z = γ z⁻¹ := by rfl

@[simp, grind =] theorem freeLoopSymmHomeomorph_self (γ : C(Circle, Q)) :
    freeLoopSymmHomeomorph Q (freeLoopSymmHomeomorph Q γ) = γ :=
  (freeLoopSymmHomeomorph Q).left_inv γ

@[simp, grind =] theorem freeLoopSymmHomeomorph_const (q : Q) :
    freeLoopSymmHomeomorph Q (_root_.ContinuousMap.const Circle q) =
      _root_.ContinuousMap.const Circle q :=
  _root_.ContinuousMap.ext fun _ ↦ rfl

/-- Circle-loop reversal is natural with respect to postcomposition by `φ : C(Q, R)`. -/
@[simp, grind =] theorem freeLoopSymmHomeomorph_comp (φ : C(Q, R)) (γ : C(Circle, Q)) :
    freeLoopSymmHomeomorph R (φ.comp γ) = φ.comp (freeLoopSymmHomeomorph Q γ) :=
  _root_.ContinuousMap.ext fun _ ↦ rfl

/-- `TauCeti.circleMapHomeomorphClosedUnitPath` intertwines circle and closed-path reversals. -/
@[simp, grind =] theorem circleMapHomeomorphClosedUnitPath_freeLoopSymmHomeomorph
    (γ : C(Circle, Q)) :
    circleMapHomeomorphClosedUnitPath (freeLoopSymmHomeomorph Q γ) =
      ClosedUnitPath.symmHomeomorph Q (circleMapHomeomorphClosedUnitPath γ) := by
  apply Subtype.ext; ext t
  rw [circleMapHomeomorphClosedUnitPath_apply, freeLoopSymmHomeomorph_apply,
    ClosedUnitPath.symmHomeomorph_apply, circleMapHomeomorphClosedUnitPath_apply, unitToCircle_symm]

@[simp, grind =] theorem circleMapHomeomorphClosedUnitPath_symm_symmHomeomorph
    (p : TauCeti.ClosedUnitPath Q) :
    circleMapHomeomorphClosedUnitPath.symm (ClosedUnitPath.symmHomeomorph Q p) =
      freeLoopSymmHomeomorph Q (circleMapHomeomorphClosedUnitPath.symm p) :=
  circleMapHomeomorphClosedUnitPath.injective <| by
    rw [Homeomorph.apply_symm_apply, circleMapHomeomorphClosedUnitPath_freeLoopSymmHomeomorph,
      Homeomorph.apply_symm_apply]

private theorem freeLoopSymm_based {x : Q} (f : BasedMap Circle Q 1 x) :
    freeLoopSymmHomeomorph Q f.1 1 = x := by simp [f.2]

variable (Q) in
/-- Restriction of `PaperLib.freeLoopSymmHomeomorph` to the based loop fiber
`TauCeti.BasedMap Circle Q 1 x`. -/
def basedMapCircleOneSymmHomeomorph (x : Q) : BasedMap Circle Q 1 x ≃ₜ BasedMap Circle Q 1 x where
  toFun f := ⟨freeLoopSymmHomeomorph Q f.1, freeLoopSymm_based f⟩
  invFun f := ⟨freeLoopSymmHomeomorph Q f.1, freeLoopSymm_based f⟩
  left_inv f := Subtype.ext (freeLoopSymmHomeomorph_self f.1)
  right_inv f := Subtype.ext (freeLoopSymmHomeomorph_self f.1)
  continuous_toFun := ((freeLoopSymmHomeomorph Q).continuous.comp
    continuous_subtype_val).subtype_mk freeLoopSymm_based
  continuous_invFun := ((freeLoopSymmHomeomorph Q).continuous.comp
    continuous_subtype_val).subtype_mk freeLoopSymm_based

/-- Underlying-map formula for `PaperLib.basedMapCircleOneSymmHomeomorph`. -/
theorem basedMapCircleOneSymmHomeomorph_def (x : Q) :
    Subtype.val ∘ basedMapCircleOneSymmHomeomorph Q x =
      fun f : BasedMap Circle Q 1 x ↦ freeLoopSymmHomeomorph Q f.1 := by rfl

@[simp, grind =] theorem coe_basedMapCircleOneSymmHomeomorph (x : Q) (f : BasedMap Circle Q 1 x) :
    (basedMapCircleOneSymmHomeomorph Q x f).1 = freeLoopSymmHomeomorph Q f.1 := by rfl

@[simp] theorem basedMapCircleOneSymmHomeomorph_symm (x : Q) :
    (basedMapCircleOneSymmHomeomorph Q x).symm = basedMapCircleOneSymmHomeomorph Q x := by rfl

@[simp, grind =] theorem basedMapCircleOneSymmHomeomorph_self (x : Q) (f : BasedMap Circle Q 1 x) :
    basedMapCircleOneSymmHomeomorph Q x (basedMapCircleOneSymmHomeomorph Q x f) = f :=
  (basedMapCircleOneSymmHomeomorph Q x).left_inv f

/-- On `TauCeti.BasedMap Circle Q 1 x ≃ₜ Path x x`, circle-loop reversal matches `Path.symm`. -/
@[simp, grind =] theorem basedMapCircleOneHomeomorphPath_freeLoopSymmHomeomorph
    (x : Q) (f : BasedMap Circle Q 1 x) :
    basedMapCircleOneHomeomorphPath x ⟨freeLoopSymmHomeomorph Q f.1, by simp [f.2]⟩ =
      (basedMapCircleOneHomeomorphPath x f).symm := by
  ext t
  rw [basedMapCircleOneHomeomorphPath_apply, freeLoopSymmHomeomorph_apply, Path.symm_apply,
    Function.comp_apply, basedMapCircleOneHomeomorphPath_apply, unitToCircle_symm]

end CircleReversal

/-! ### Continuous circle rotation action on `C(Circle, Q)` -/

section CircleRotation
variable {Q R : Type*} [TopologicalSpace Q] [TopologicalSpace R]

/-- Rotation of a circle free loop by `w : Circle`, sending `γ` to `z ↦ γ (w⁻¹ * z)`. -/
def circleRotateFreeLoop (w : Circle) : C(Circle, Q) ≃ₜ C(Circle, Q) where
  toFun γ := γ.comp ⟨fun z ↦ w⁻¹ * z, by fun_prop⟩
  invFun γ := γ.comp ⟨fun z ↦ w * z, by fun_prop⟩
  left_inv γ := by ext z; simp
  right_inv γ := by ext z; simp
  continuous_toFun := _root_.ContinuousMap.continuous_precomp _
  continuous_invFun := _root_.ContinuousMap.continuous_precomp _

/-- Definitional formula for `PaperLib.circleRotateFreeLoop`. -/
theorem circleRotateFreeLoop_def (w : Circle) (γ : C(Circle, Q)) :
    circleRotateFreeLoop w γ = γ.comp ⟨fun z ↦ w⁻¹ * z, by fun_prop⟩ := by rfl

@[simp, grind =] theorem circleRotateFreeLoop_apply (w : Circle) (γ : C(Circle, Q)) (z : Circle) :
    circleRotateFreeLoop w γ z = γ (w⁻¹ * z) := by rfl

/-- Rotating free loops by `1 : Circle` is the identity homeomorphism. -/
@[simp, grind =] theorem circleRotateFreeLoop_one :
    circleRotateFreeLoop (Q := Q) 1 = Homeomorph.refl C(Circle, Q) := by ext γ z; simp

/-- Multiplicative group-action law `(w₁ * w₂) · γ = w₁ · (w₂ · γ)` for
`PaperLib.circleRotateFreeLoop`. -/
theorem circleRotateFreeLoop_mul (w₁ w₂ : Circle) (γ : C(Circle, Q)) :
    circleRotateFreeLoop (w₁ * w₂) γ = circleRotateFreeLoop w₁ (circleRotateFreeLoop w₂ γ) := by
  ext z
  rw [circleRotateFreeLoop_apply, circleRotateFreeLoop_apply, circleRotateFreeLoop_apply,
    mul_inv_rev, mul_assoc]

/-- Inverting `PaperLib.circleRotateFreeLoop w` rotates by `w⁻¹`. -/
@[simp, grind =] theorem circleRotateFreeLoop_symm (w : Circle) :
    (circleRotateFreeLoop (Q := Q) w).symm = circleRotateFreeLoop w⁻¹ :=
  Homeomorph.ext fun γ ↦ _root_.ContinuousMap.ext fun z ↦ by
    change γ (w * z) = γ ((w⁻¹)⁻¹ * z); simp

/-- Circle rotation fixes every constant loop on `Circle`. -/
@[simp, grind =] theorem circleRotateFreeLoop_const (w : Circle) (q : Q) :
    circleRotateFreeLoop w (_root_.ContinuousMap.const Circle q) =
      _root_.ContinuousMap.const Circle q :=
  _root_.ContinuousMap.ext fun _ ↦ rfl

@[simp, grind =] theorem circleRotateFreeLoop_comp (φ : C(Q, R)) (w : Circle) (γ : C(Circle, Q)) :
    circleRotateFreeLoop w (φ.comp γ) = φ.comp (circleRotateFreeLoop w γ) :=
  _root_.ContinuousMap.ext fun _ ↦ rfl

/-- Dihedral intertwining relation between circle-loop reversal and circle rotation. -/
theorem freeLoopSymmHomeomorph_circleRotateFreeLoop (w : Circle) (γ : C(Circle, Q)) :
    freeLoopSymmHomeomorph Q (circleRotateFreeLoop w γ) =
      circleRotateFreeLoop w⁻¹ (freeLoopSymmHomeomorph Q γ) := by ext z; simp [mul_comm]

variable (Q) in
/-- Jointly continuous rotation action `Circle × C(Circle, Q) → C(Circle, Q)`. -/
def circleRotateFreeLoopMap : C(Circle × C(Circle, Q), C(Circle, Q)) where
  toFun p := circleRotateFreeLoop p.1 p.2
  continuous_toFun := _root_.ContinuousMap.continuous_of_continuous_uncurry _ <|
    continuous_eval.comp <|
      (continuous_snd.comp continuous_fst).prodMk
        (((continuous_fst.comp continuous_fst).inv).mul continuous_snd)

/-- Underlying-function formula for `PaperLib.circleRotateFreeLoopMap`. -/
theorem circleRotateFreeLoopMap_def :
    (circleRotateFreeLoopMap Q : Circle × C(Circle, Q) → C(Circle, Q)) =
      fun p ↦ circleRotateFreeLoop p.1 p.2 := by rfl

@[simp, grind =] theorem circleRotateFreeLoopMap_apply (p : Circle × C(Circle, Q)) :
    circleRotateFreeLoopMap Q p = circleRotateFreeLoop p.1 p.2 := by rfl

/-- Rotating any free loop `γ : C(Circle, Q)` by `w : Circle` stays in its path component. -/
theorem joined_circleRotateFreeLoop (w : Circle) (γ : C(Circle, Q)) :
    Joined γ (circleRotateFreeLoop w γ) :=
  ⟨{ toFun := fun s ↦ circleRotateFreeLoopMap Q (Circle.exp ((s : ℝ) * Complex.arg w), γ)
     continuous_toFun := (circleRotateFreeLoopMap Q).continuous.comp <|
       (Circle.exp.continuous.comp (continuous_subtype_val.mul continuous_const)).prodMk
         continuous_const
     source' := by simp
     target' := by simp [Circle.exp_arg] }⟩

end CircleRotation

/-! ### Functoriality and dihedral stability of contractible free loops -/

section ContractibleLoops
variable {Q R S : Type*} [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace S]

/-- A circle loop lies in `TauCeti.contractibleLoops Q` iff it is freely homotopic to a constant
map. -/
theorem mem_contractibleLoops_iff_homotopic_const {γ : C(Circle, Q)} :
    γ ∈ contractibleLoops Q ↔ ∃ q : Q, γ.Homotopic (_root_.ContinuousMap.const Circle q) := by
  rw [mem_contractibleLoops_iff]
  refine exists_congr fun q ↦ ⟨fun ⟨p⟩ ↦ ?_, fun ⟨F⟩ ↦ ?_⟩
  · exact ⟨{
      toContinuousMap := Homeomorph.curry.symm p.toContinuousMap
      map_zero_left := fun z ↦ by change p 0 z = γ z; rw [p.source]
      map_one_left := fun z ↦ by
        change p 1 z = _root_.ContinuousMap.const Circle q z; rw [p.target] }⟩
  · exact ⟨{
      toContinuousMap := Homeomorph.curry F.toContinuousMap
      source' := _root_.ContinuousMap.ext fun z ↦ F.apply_zero z
      target' := _root_.ContinuousMap.ext fun z ↦ F.apply_one z }⟩

/-- On a contractible space `Q`, every circle free loop is contractible. -/
theorem contractibleLoops_eq_univ_of_contractibleSpace [ContractibleSpace Q] :
    contractibleLoops Q = Set.univ := by
  ext γ; simp only [Set.mem_univ, iff_true]
  obtain ⟨q₀, hq₀⟩ := id_nullhomotopic Q
  exact mem_contractibleLoops_iff_homotopic_const.2
    ⟨q₀, by simpa using hq₀.comp (_root_.ContinuousMap.Homotopic.refl γ)⟩

/-- Postcomposition with `φ : C(Q, R)` maps `TauCeti.contractibleLoops Q` into
`TauCeti.contractibleLoops R`. -/
theorem comp_mem_contractibleLoops (φ : C(Q, R)) {γ : C(Circle, Q)}
    (hγ : γ ∈ contractibleLoops Q) : φ.comp γ ∈ contractibleLoops R := by
  rw [mem_contractibleLoops_iff] at hγ ⊢
  obtain ⟨q, hq⟩ := hγ
  exact ⟨φ q, by simpa using hq.map (_root_.ContinuousMap.continuous_postcomp φ)⟩

/-- Functorial pushforward `TauCeti.contractibleLoops Q → TauCeti.contractibleLoops R` induced by
`φ : C(Q, R)`. -/
def mapContractibleLoops (φ : C(Q, R)) : C(contractibleLoops Q, contractibleLoops R) where
  toFun γ := ⟨φ.comp γ.1, comp_mem_contractibleLoops φ γ.2⟩
  continuous_toFun :=
    ((_root_.ContinuousMap.continuous_postcomp φ).comp continuous_subtype_val).subtype_mk
      fun γ ↦ comp_mem_contractibleLoops φ γ.2

/-- Underlying-map formula for `PaperLib.mapContractibleLoops`. -/
theorem mapContractibleLoops_def (φ : C(Q, R)) :
    Subtype.val ∘ mapContractibleLoops φ = fun γ : contractibleLoops Q ↦ φ.comp γ.1 := by rfl

@[simp, grind =] theorem coe_mapContractibleLoops (φ : C(Q, R)) (γ : contractibleLoops Q) :
    (mapContractibleLoops φ γ : C(Circle, R)) = φ.comp γ.1 := by rfl

/-- Functorial identity law for `PaperLib.mapContractibleLoops`. -/
@[simp, grind =] theorem mapContractibleLoops_id :
    mapContractibleLoops (_root_.ContinuousMap.id Q) =
      _root_.ContinuousMap.id (contractibleLoops Q) :=
  _root_.ContinuousMap.ext fun _ ↦ Subtype.ext (by simp)

/-- Functorial composition law for `PaperLib.mapContractibleLoops`. -/
@[simp, grind =] theorem mapContractibleLoops_comp (ψ : C(R, S)) (φ : C(Q, R)) :
    mapContractibleLoops (ψ.comp φ) = (mapContractibleLoops ψ).comp (mapContractibleLoops φ) :=
  _root_.ContinuousMap.ext fun _ ↦ Subtype.ext (by simp [_root_.ContinuousMap.comp_assoc])

/-- `PaperLib.mapContractibleLoops φ` commutes with basepoint evaluation at `1 : Circle`. -/
@[grind =] theorem basepointContractibleLoop_mapContractibleLoops (φ : C(Q, R))
    (γ : contractibleLoops Q) :
    basepointContractibleLoop (mapContractibleLoops φ γ) = φ (basepointContractibleLoop γ) := by
  simp

/-- `PaperLib.mapContractibleLoops φ` commutes with the constant-loop embedding
`TauCeti.constContractibleLoop`. -/
@[simp, grind =] theorem mapContractibleLoops_constContractibleLoop (φ : C(Q, R)) (q : Q) :
    mapContractibleLoops φ (constContractibleLoop q) = constContractibleLoop (φ q) :=
  Subtype.ext (by ext; simp)

private theorem freeLoopSymmHomeomorph_mem_contractibleLoops {γ : C(Circle, Q)}
    (hγ : γ ∈ contractibleLoops Q) : freeLoopSymmHomeomorph Q γ ∈ contractibleLoops Q := by
  rw [mem_contractibleLoops_iff] at hγ ⊢
  obtain ⟨q, hq⟩ := hγ
  exact ⟨q, by simpa using hq.map (freeLoopSymmHomeomorph Q).continuous⟩

-- Not `@[simp]`: `TauCeti.mem_contractibleLoops_iff` already simplifies the left-hand side.
/-- Circle-loop reversal preserves and reflects membership in `TauCeti.contractibleLoops Q`. -/
@[grind =] theorem freeLoopSymmHomeomorph_mem_contractibleLoops_iff {γ : C(Circle, Q)} :
    freeLoopSymmHomeomorph Q γ ∈ contractibleLoops Q ↔ γ ∈ contractibleLoops Q :=
  ⟨fun h ↦ freeLoopSymmHomeomorph_self γ ▸ freeLoopSymmHomeomorph_mem_contractibleLoops h,
    freeLoopSymmHomeomorph_mem_contractibleLoops⟩

variable (Q) in
/-- Restriction of `PaperLib.freeLoopSymmHomeomorph` to `TauCeti.contractibleLoops Q`. -/
def contractibleLoopsSymmHomeomorph : contractibleLoops Q ≃ₜ contractibleLoops Q where
  toFun γ := ⟨freeLoopSymmHomeomorph Q γ.1, freeLoopSymmHomeomorph_mem_contractibleLoops_iff.2 γ.2⟩
  invFun γ := ⟨freeLoopSymmHomeomorph Q γ.1, freeLoopSymmHomeomorph_mem_contractibleLoops_iff.2 γ.2⟩
  left_inv γ := Subtype.ext (freeLoopSymmHomeomorph_self γ.1)
  right_inv γ := Subtype.ext (freeLoopSymmHomeomorph_self γ.1)
  continuous_toFun := ((freeLoopSymmHomeomorph Q).continuous.comp
    continuous_subtype_val).subtype_mk fun γ ↦ freeLoopSymmHomeomorph_mem_contractibleLoops γ.2
  continuous_invFun := ((freeLoopSymmHomeomorph Q).continuous.comp
    continuous_subtype_val).subtype_mk fun γ ↦ freeLoopSymmHomeomorph_mem_contractibleLoops γ.2

/-- Underlying-map formula for `PaperLib.contractibleLoopsSymmHomeomorph`. -/
theorem contractibleLoopsSymmHomeomorph_def :
    Subtype.val ∘ contractibleLoopsSymmHomeomorph Q =
      fun γ : contractibleLoops Q ↦ freeLoopSymmHomeomorph Q γ.1 := by rfl

@[simp, grind =] theorem coe_contractibleLoopsSymmHomeomorph (γ : contractibleLoops Q) :
    (contractibleLoopsSymmHomeomorph Q γ : C(Circle, Q)) = freeLoopSymmHomeomorph Q γ.1 := by rfl

@[simp] theorem contractibleLoopsSymmHomeomorph_symm :
    (contractibleLoopsSymmHomeomorph Q).symm = contractibleLoopsSymmHomeomorph Q := by rfl

/-- Underlying circle map of `(PaperLib.contractibleLoopsSymmHomeomorph Q).symm γ`. -/
@[grind =] theorem coe_contractibleLoopsSymmHomeomorph_symm (γ : contractibleLoops Q) :
    ((contractibleLoopsSymmHomeomorph Q).symm γ : C(Circle, Q)) =
      freeLoopSymmHomeomorph Q γ.1 := by rfl

@[simp, grind =] theorem contractibleLoopsSymmHomeomorph_self (γ : contractibleLoops Q) :
    contractibleLoopsSymmHomeomorph Q (contractibleLoopsSymmHomeomorph Q γ) = γ :=
  (contractibleLoopsSymmHomeomorph Q).left_inv γ

/-- `PaperLib.contractibleLoopsSymmHomeomorph` preserves basepoint evaluation at `1 : Circle`. -/
@[grind =] theorem basepointContractibleLoop_contractibleLoopsSymmHomeomorph
    (γ : contractibleLoops Q) :
    basepointContractibleLoop (contractibleLoopsSymmHomeomorph Q γ) =
      basepointContractibleLoop γ := by simp

@[simp, grind =] theorem contractibleLoopsSymmHomeomorph_constContractibleLoop (q : Q) :
    contractibleLoopsSymmHomeomorph Q (constContractibleLoop q) = constContractibleLoop q :=
  Subtype.ext (by simp)

@[simp, grind =] theorem mapContractibleLoops_contractibleLoopsSymmHomeomorph
    (φ : C(Q, R)) (γ : contractibleLoops Q) :
    mapContractibleLoops φ (contractibleLoopsSymmHomeomorph Q γ) =
      contractibleLoopsSymmHomeomorph R (mapContractibleLoops φ γ) := Subtype.ext (by simp)

-- Not `@[simp]`: `TauCeti.mem_contractibleLoops_iff` already simplifies the left-hand side.
/-- Circle rotation preserves and reflects membership in `TauCeti.contractibleLoops Q`. -/
@[grind =] theorem circleRotateFreeLoop_mem_contractibleLoops_iff (w : Circle) {γ : C(Circle, Q)} :
    circleRotateFreeLoop w γ ∈ contractibleLoops Q ↔ γ ∈ contractibleLoops Q := by
  rw [mem_contractibleLoops_iff, mem_contractibleLoops_iff]
  exact exists_congr fun q ↦
    ⟨fun h ↦ (joined_circleRotateFreeLoop w γ).trans h,
      fun h ↦ (joined_circleRotateFreeLoop w γ).symm.trans h⟩

/-- Restriction of `PaperLib.circleRotateFreeLoop w` to a homeomorphism of
`TauCeti.contractibleLoops Q`. -/
def circleRotateContractibleLoops (w : Circle) : contractibleLoops Q ≃ₜ contractibleLoops Q where
  toFun γ := ⟨circleRotateFreeLoop w γ.1, (circleRotateFreeLoop_mem_contractibleLoops_iff w).2 γ.2⟩
  invFun γ :=
    ⟨circleRotateFreeLoop w⁻¹ γ.1, (circleRotateFreeLoop_mem_contractibleLoops_iff w⁻¹).2 γ.2⟩
  left_inv γ := Subtype.ext (by
    dsimp only; rw [← circleRotateFreeLoop_mul, inv_mul_cancel, circleRotateFreeLoop_one]; rfl)
  right_inv γ := Subtype.ext (by
    dsimp only; rw [← circleRotateFreeLoop_mul, mul_inv_cancel, circleRotateFreeLoop_one]; rfl)
  continuous_toFun := ((circleRotateFreeLoop w).continuous.comp continuous_subtype_val).subtype_mk
    fun γ ↦ (circleRotateFreeLoop_mem_contractibleLoops_iff w).2 γ.2
  continuous_invFun := ((circleRotateFreeLoop w⁻¹).continuous.comp
    continuous_subtype_val).subtype_mk
    fun γ ↦ (circleRotateFreeLoop_mem_contractibleLoops_iff w⁻¹).2 γ.2

/-- Underlying-map formula for `PaperLib.circleRotateContractibleLoops`. -/
theorem circleRotateContractibleLoops_def (w : Circle) :
    Subtype.val ∘ circleRotateContractibleLoops (Q := Q) w =
      fun γ : contractibleLoops Q ↦ circleRotateFreeLoop w γ.1 := by rfl

@[simp, grind =] theorem coe_circleRotateContractibleLoops (w : Circle) (γ : contractibleLoops Q) :
    (circleRotateContractibleLoops w γ : C(Circle, Q)) = circleRotateFreeLoop w γ.1 := by rfl

@[simp, grind =] theorem circleRotateContractibleLoops_one :
    circleRotateContractibleLoops (Q := Q) 1 = Homeomorph.refl (contractibleLoops Q) := by
  ext γ; simp

/-- Group-action law `(w₁ * w₂) · γ = w₁ · (w₂ · γ)` on `TauCeti.contractibleLoops Q`. -/
theorem circleRotateContractibleLoops_mul (w₁ w₂ : Circle) (γ : contractibleLoops Q) :
    circleRotateContractibleLoops (w₁ * w₂) γ =
      circleRotateContractibleLoops w₁ (circleRotateContractibleLoops w₂ γ) :=
  Subtype.ext (circleRotateFreeLoop_mul w₁ w₂ γ.1)

@[simp, grind =] theorem circleRotateContractibleLoops_symm (w : Circle) :
    (circleRotateContractibleLoops (Q := Q) w).symm = circleRotateContractibleLoops w⁻¹ :=
  Homeomorph.ext fun _ ↦ rfl

@[simp, grind =] theorem circleRotateContractibleLoops_constContractibleLoop (w : Circle) (q : Q) :
    circleRotateContractibleLoops w (constContractibleLoop q) = constContractibleLoop q :=
  Subtype.ext (by simp)

/-- Dihedral relation between reversal and circle rotation on `TauCeti.contractibleLoops Q`. -/
theorem contractibleLoopsSymmHomeomorph_circleRotateContractibleLoops
    (w : Circle) (γ : contractibleLoops Q) :
    contractibleLoopsSymmHomeomorph Q (circleRotateContractibleLoops w γ) =
      circleRotateContractibleLoops w⁻¹ (contractibleLoopsSymmHomeomorph Q γ) :=
  Subtype.ext (freeLoopSymmHomeomorph_circleRotateFreeLoop w γ.1)

end ContractibleLoops

/-! ### Naturality and reversal compatibility of the Moore free-loop comparison -/

namespace MooreFreeLoopSpace
section ComparisonSymmetries
open TauCeti.MooreFreeLoopSpace
variable {Q R : Type*} [TopologicalSpace Q] [TopologicalSpace R]

/-- `TauCeti.MooreFreeLoopSpace.ofCircleMap` commutes strictly with functorial pushforward. -/
theorem ofCircleMap_comp (φ : C(Q, R)) (γ : C(Circle, Q)) :
    ofCircleMap (φ.comp γ) = PaperLib.MooreFreeLoopSpace.map φ (ofCircleMap γ) := by
  apply TauCeti.MooreFreeLoopSpace.ext
  rw [toMoorePath_ofCircleMap, PaperLib.MooreFreeLoopSpace.toMoorePath_map, toMoorePath_ofCircleMap]
  refine MoorePath.ext (by simp) fun t ↦ ?_
  rw [MoorePath.ofUnitPath_apply, MoorePath.map_apply, MoorePath.ofUnitPath_apply]; rfl

/-- `TauCeti.MooreFreeLoopSpace.toCircleMapContractible` intertwines
`PaperLib.MooreFreeLoopSpace.mapContractible` with `PaperLib.mapContractibleLoops`. -/
@[simp, grind =] theorem toCircleMapContractible_mapContractible
    (φ : C(Q, R)) (γ : TauCeti.MooreFreeLoopSpace.contractibleLoops Q) :
    toCircleMapContractible (PaperLib.MooreFreeLoopSpace.mapContractible φ γ) =
      mapContractibleLoops φ (toCircleMapContractible γ) :=
  Subtype.ext (by
    rw [coe_toCircleMapContractible, PaperLib.MooreFreeLoopSpace.coe_mapContractible,
      PaperLib.MooreFreeLoopSpace.toCircleMap_map, coe_mapContractibleLoops,
      coe_toCircleMapContractible])

/-- `TauCeti.MooreFreeLoopSpace.ofCircleMapContractible` intertwines
`PaperLib.mapContractibleLoops` with `PaperLib.MooreFreeLoopSpace.mapContractible`. -/
@[simp, grind =] theorem ofCircleMapContractible_mapContractibleLoops
    (φ : C(Q, R)) (f : TauCeti.contractibleLoops Q) :
    ofCircleMapContractible (mapContractibleLoops φ f) =
      PaperLib.MooreFreeLoopSpace.mapContractible φ (ofCircleMapContractible f) :=
  Subtype.ext (by
    rw [coe_ofCircleMapContractible, coe_mapContractibleLoops, ofCircleMap_comp,
      PaperLib.MooreFreeLoopSpace.coe_mapContractible, coe_ofCircleMapContractible])

/-- `TauCeti.MooreFreeLoopSpace.toCircleMap` intertwines Moore free-loop reversal with
`PaperLib.freeLoopSymmHomeomorph`. -/
@[simp, grind =] theorem toCircleMap_symm (γ : TauCeti.MooreFreeLoopSpace Q) :
    toCircleMap (PaperLib.MooreFreeLoopSpace.symm γ) =
      freeLoopSymmHomeomorph Q (toCircleMap γ) := by
  ext z; obtain ⟨s, rfl⟩ := unitToCircle_surjective z
  rw [freeLoopSymmHomeomorph_apply, ← unitToCircle_symm, toCircleMap_unitToCircle,
    toCircleMap_unitToCircle, MoorePath.toUnitPath_apply, MoorePath.toUnitPath_apply,
    PaperLib.MooreFreeLoopSpace.toMoorePath_symm, MoorePath.length_symm, MoorePath.symm_apply]
  congr 1
  have hle : γ.toMoorePath.length * toNNReal s ≤ γ.toMoorePath.length :=
    mul_le_of_le_one_right zero_le (toNNReal_le_one s)
  ext
  rw [NNReal.coe_sub hle, NNReal.coe_mul, NNReal.coe_mul, coe_toNNReal, coe_toNNReal, coe_symm_eq]
  ring

/-- `TauCeti.MooreFreeLoopSpace.ofCircleMap` intertwines `PaperLib.freeLoopSymmHomeomorph` with
Moore free-loop reversal. -/
@[simp, grind =] theorem ofCircleMap_freeLoopSymmHomeomorph (f : C(Circle, Q)) :
    ofCircleMap (freeLoopSymmHomeomorph Q f) =
      PaperLib.MooreFreeLoopSpace.symm (ofCircleMap f) := by
  apply TauCeti.MooreFreeLoopSpace.ext
  rw [toMoorePath_ofCircleMap, PaperLib.MooreFreeLoopSpace.toMoorePath_symm,
    toMoorePath_ofCircleMap]
  refine MoorePath.ext (by simp) fun t ↦ ?_
  rw [MoorePath.ofUnitPath_apply, MoorePath.symm_apply, MoorePath.length_ofUnitPath,
    MoorePath.ofUnitPath_apply, _root_.ContinuousMap.comp_apply, _root_.ContinuousMap.comp_apply,
    freeLoopSymmHomeomorph_apply, ← unitToCircle_symm]
  congr 2; apply Subtype.ext; rw [coe_symm_eq, Set.coe_projIcc, Set.coe_projIcc]
  rcases le_total t 1 with ht | ht
  · have htR : (t : ℝ) ≤ 1 := by exact_mod_cast ht
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
    rw [NNReal.coe_sub ht, NNReal.coe_one, min_eq_right htR, max_eq_right ht0,
      min_eq_right (sub_le_self 1 ht0), max_eq_right (sub_nonneg.2 htR)]
  · have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    rw [tsub_eq_zero_of_le ht, NNReal.coe_zero, min_eq_left htR, max_eq_right zero_le_one,
      sub_self, min_eq_right zero_le_one, max_self]

/-- `TauCeti.MooreFreeLoopSpace.toCircleMapContractible` intertwines contractible Moore and circle
loop reversals. -/
@[simp, grind =] theorem toCircleMapContractible_symmContractibleHomeomorph
    (γ : TauCeti.MooreFreeLoopSpace.contractibleLoops Q) :
    toCircleMapContractible (PaperLib.MooreFreeLoopSpace.symmContractibleHomeomorph γ) =
      contractibleLoopsSymmHomeomorph Q (toCircleMapContractible γ) :=
  Subtype.ext (by
    rw [coe_toCircleMapContractible, PaperLib.MooreFreeLoopSpace.coe_symmContractibleHomeomorph,
      toCircleMap_symm, coe_contractibleLoopsSymmHomeomorph, coe_toCircleMapContractible])

/-- `TauCeti.MooreFreeLoopSpace.ofCircleMapContractible` intertwines contractible circle and Moore
loop reversals. -/
@[simp, grind =] theorem ofCircleMapContractible_contractibleLoopsSymmHomeomorph
    (f : TauCeti.contractibleLoops Q) :
    ofCircleMapContractible (contractibleLoopsSymmHomeomorph Q f) =
      PaperLib.MooreFreeLoopSpace.symmContractibleHomeomorph (ofCircleMapContractible f) :=
  Subtype.ext (by
    rw [coe_ofCircleMapContractible, coe_contractibleLoopsSymmHomeomorph,
      ofCircleMap_freeLoopSymmHomeomorph,
      PaperLib.MooreFreeLoopSpace.coe_symmContractibleHomeomorph, coe_ofCircleMapContractible])

end ComparisonSymmetries
end MooreFreeLoopSpace

/-! ### Polar and equatorial involutions on `TauCeti.Sphere2` and `C(TauCeti.Sphere2, Q)` -/

namespace Sphere2

open TauCeti.Sphere2

private theorem continuous_mkSphere2 (f₀ f₁ f₂ : TauCeti.Sphere2 → ℝ) (hf₀ : Continuous f₀)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hmem : ∀ u, (!₂[f₀ u, f₁ u, f₂ u] : EuclideanSpace ℝ (Fin 3)) ∈ sphere 0 1) :
    Continuous (fun u : TauCeti.Sphere2 ↦ (⟨!₂[f₀ u, f₁ u, f₂ u], hmem u⟩ : TauCeti.Sphere2)) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) hmem
  fin_cases i
  · simpa only [Fin.zero_eta, Matrix.cons_val_zero] using hf₀
  · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] using hf₁
  · simpa only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using hf₂

private def polarReflectFun (u : TauCeti.Sphere2) : TauCeti.Sphere2 :=
  ⟨!₂[-(u : EuclideanSpace ℝ (Fin 3)) 0, (u : EuclideanSpace ℝ (Fin 3)) 1,
    (u : EuclideanSpace ℝ (Fin 3)) 2], by
    have hu := u.2; rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hu ⊢
    simpa [Fin.sum_univ_three] using hu⟩

/-- Polar reflection `(u₀, u₁, u₂) ↦ (-u₀, u₁, u₂)` as an involutive homeomorphism of
`TauCeti.Sphere2`. -/
def polarReflect : TauCeti.Sphere2 ≃ₜ TauCeti.Sphere2 where
  toFun := polarReflectFun
  invFun := polarReflectFun
  left_inv u := Subtype.ext (PiLp.ext fun i ↦ by fin_cases i <;> simp [polarReflectFun])
  right_inv u := Subtype.ext (PiLp.ext fun i ↦ by fin_cases i <;> simp [polarReflectFun])
  continuous_toFun := continuous_mkSphere2 _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)
    fun u ↦ (polarReflectFun u).2
  continuous_invFun := continuous_mkSphere2 _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)
    fun u ↦ (polarReflectFun u).2

/-- Coordinate formula for `PaperLib.Sphere2.polarReflect`. -/
theorem polarReflect_def (u : TauCeti.Sphere2) :
    (polarReflect u : EuclideanSpace ℝ (Fin 3)) =
      !₂[-(u : EuclideanSpace ℝ (Fin 3)) 0, (u : EuclideanSpace ℝ (Fin 3)) 1,
        (u : EuclideanSpace ℝ (Fin 3)) 2] := by rfl

@[simp, grind =] theorem polarReflect_apply_zero (u : TauCeti.Sphere2) :
    (polarReflect u : EuclideanSpace ℝ (Fin 3)) 0 = -(u : EuclideanSpace ℝ (Fin 3)) 0 := by rfl

@[simp, grind =] theorem polarReflect_apply_one (u : TauCeti.Sphere2) :
    (polarReflect u : EuclideanSpace ℝ (Fin 3)) 1 = (u : EuclideanSpace ℝ (Fin 3)) 1 := by rfl

@[simp, grind =] theorem polarReflect_apply_two (u : TauCeti.Sphere2) :
    (polarReflect u : EuclideanSpace ℝ (Fin 3)) 2 = (u : EuclideanSpace ℝ (Fin 3)) 2 := by rfl

/-- `PaperLib.Sphere2.polarReflect` is self-inverse as a homeomorphism. -/
@[simp] theorem polarReflect_symm : polarReflect.symm = polarReflect := by rfl

@[simp, grind =] theorem polarReflect_polarReflect (u : TauCeti.Sphere2) :
    polarReflect (polarReflect u) = u := polarReflect.left_inv u

/-- Polar reflection exchanges `TauCeti.Sphere2.north` and `TauCeti.Sphere2.south`. -/
@[simp, grind =] theorem polarReflect_north : polarReflect north = south :=
  Subtype.ext (PiLp.ext fun i ↦ by fin_cases i <;> simp)

/-- Polar reflection sends `TauCeti.Sphere2.south` to `TauCeti.Sphere2.north`. -/
@[simp, grind =] theorem polarReflect_south : polarReflect south = north :=
  Subtype.ext (PiLp.ext fun i ↦ by fin_cases i <;> simp)

private def equatorialConjFun (u : TauCeti.Sphere2) : TauCeti.Sphere2 :=
  ⟨!₂[(u : EuclideanSpace ℝ (Fin 3)) 0, (u : EuclideanSpace ℝ (Fin 3)) 1,
    -(u : EuclideanSpace ℝ (Fin 3)) 2], by
    have hu := u.2; rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hu ⊢
    simpa [Fin.sum_univ_three] using hu⟩

/-- Equatorial conjugation `(u₀, u₁, u₂) ↦ (u₀, u₁, -u₂)` as a homeomorphism of
`TauCeti.Sphere2`. -/
def equatorialConj : TauCeti.Sphere2 ≃ₜ TauCeti.Sphere2 where
  toFun := equatorialConjFun
  invFun := equatorialConjFun
  left_inv u := Subtype.ext (PiLp.ext fun i ↦ by fin_cases i <;> simp [equatorialConjFun])
  right_inv u := Subtype.ext (PiLp.ext fun i ↦ by fin_cases i <;> simp [equatorialConjFun])
  continuous_toFun := continuous_mkSphere2 _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)
    fun u ↦ (equatorialConjFun u).2
  continuous_invFun := continuous_mkSphere2 _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)
    fun u ↦ (equatorialConjFun u).2

/-- Coordinate formula for `PaperLib.Sphere2.equatorialConj`. -/
theorem equatorialConj_def (u : TauCeti.Sphere2) :
    (equatorialConj u : EuclideanSpace ℝ (Fin 3)) =
      !₂[(u : EuclideanSpace ℝ (Fin 3)) 0, (u : EuclideanSpace ℝ (Fin 3)) 1,
        -(u : EuclideanSpace ℝ (Fin 3)) 2] := by rfl

@[simp, grind =] theorem equatorialConj_apply_zero (u : TauCeti.Sphere2) :
    (equatorialConj u : EuclideanSpace ℝ (Fin 3)) 0 = (u : EuclideanSpace ℝ (Fin 3)) 0 := by rfl

@[simp, grind =] theorem equatorialConj_apply_one (u : TauCeti.Sphere2) :
    (equatorialConj u : EuclideanSpace ℝ (Fin 3)) 1 = (u : EuclideanSpace ℝ (Fin 3)) 1 := by rfl

@[simp, grind =] theorem equatorialConj_apply_two (u : TauCeti.Sphere2) :
    (equatorialConj u : EuclideanSpace ℝ (Fin 3)) 2 = -(u : EuclideanSpace ℝ (Fin 3)) 2 := by rfl

/-- `PaperLib.Sphere2.equatorialConj` is self-inverse as a homeomorphism. -/
@[simp] theorem equatorialConj_symm : equatorialConj.symm = equatorialConj := by rfl

@[simp, grind =] theorem equatorialConj_equatorialConj (u : TauCeti.Sphere2) :
    equatorialConj (equatorialConj u) = u := equatorialConj.left_inv u

/-- Equatorial conjugation fixes both `TauCeti.Sphere2.north` and `TauCeti.Sphere2.south`. -/
@[simp, grind =] theorem equatorialConj_north : equatorialConj north = north :=
  Subtype.ext (PiLp.ext fun i ↦ by fin_cases i <;> simp)

/-- Equatorial conjugation fixes `TauCeti.Sphere2.south`. -/
@[simp, grind =] theorem equatorialConj_south : equatorialConj south = south :=
  Subtype.ext (PiLp.ext fun i ↦ by fin_cases i <;> simp)

/-- Polar reflection and equatorial conjugation commute on `TauCeti.Sphere2`. -/
theorem polarReflect_equatorialConj (u : TauCeti.Sphere2) :
    polarReflect (equatorialConj u) = equatorialConj (polarReflect u) :=
  Subtype.ext (PiLp.ext fun i ↦ by fin_cases i <;> simp)

/-- Along `TauCeti.Sphere2.suspensionToSphere`, polar reflection reverses the interval coordinate
`t ↦ σ t`. -/
@[simp, grind =] theorem polarReflect_suspensionToSphere (t : I) (z : Circle) :
    polarReflect (suspensionToSphere (t, z)) = suspensionToSphere (σ t, z) := by
  apply Subtype.ext; refine PiLp.ext fun i ↦ ?_
  have hpi : Real.pi * ((σ t : I) : ℝ) = Real.pi - Real.pi * (t : ℝ) := by rw [coe_symm_eq]; ring
  fin_cases i
  · rw [Fin.zero_eta, polarReflect_apply_zero, suspensionToSphere_apply_zero,
      suspensionToSphere_apply_zero, hpi, Real.cos_pi_sub]
  · rw [Fin.mk_one, polarReflect_apply_one, suspensionToSphere_apply_one,
      suspensionToSphere_apply_one, hpi, Real.sin_pi_sub]
  · dsimp only [Fin.reduceFinMk]
    rw [polarReflect_apply_two, suspensionToSphere_apply_two,
      suspensionToSphere_apply_two, hpi, Real.sin_pi_sub]

/-- Along `TauCeti.Sphere2.suspensionToSphere`, equatorial conjugation inverts the circle
coordinate `z ↦ z⁻¹`. -/
@[simp, grind =] theorem equatorialConj_suspensionToSphere (t : I) (z : Circle) :
    equatorialConj (suspensionToSphere (t, z)) = suspensionToSphere (t, z⁻¹) := by
  apply Subtype.ext; refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · rw [Fin.zero_eta, equatorialConj_apply_zero, suspensionToSphere_apply_zero,
      suspensionToSphere_apply_zero]
  · rw [Fin.mk_one, equatorialConj_apply_one, suspensionToSphere_apply_one,
      suspensionToSphere_apply_one, Circle.coe_inv_eq_conj, Complex.conj_re]
  · dsimp only [Fin.reduceFinMk]
    rw [equatorialConj_apply_two, suspensionToSphere_apply_two,
      suspensionToSphere_apply_two, Circle.coe_inv_eq_conj, Complex.conj_im, mul_neg]

end Sphere2

section Sphere2MappingSpace
variable {Q : Type*} [TopologicalSpace Q]

/-- Precomposing `f : C(TauCeti.Sphere2, Q)` with `PaperLib.Sphere2.polarReflect` swaps the pole
evaluations. -/
@[grind =] theorem sphere2Poles_comp_polarReflect (f : C(TauCeti.Sphere2, Q)) :
    sphere2Poles Q (f.comp (Sphere2.polarReflect : C(TauCeti.Sphere2, TauCeti.Sphere2))) =
      (sphere2Poles Q f).swap := by rw [sphere2Poles_apply, sphere2Poles_apply]; simp

/-- Precomposing `f : C(TauCeti.Sphere2, Q)` with `PaperLib.Sphere2.equatorialConj` preserves
`TauCeti.sphere2Poles`. -/
@[grind =] theorem sphere2Poles_comp_equatorialConj (f : C(TauCeti.Sphere2, Q)) :
    sphere2Poles Q (f.comp (Sphere2.equatorialConj : C(TauCeti.Sphere2, TauCeti.Sphere2))) =
      sphere2Poles Q f := by
  rw [sphere2Poles_apply, sphere2Poles_apply]; simp

/-- Under `TauCeti.sphere2HomeomorphConstLoopPath`, `PaperLib.Sphere2.polarReflect` reverses
`t ↦ σ t`. -/
@[simp, grind =] theorem sphere2HomeomorphConstLoopPath_comp_polarReflect
    (f : C(TauCeti.Sphere2, Q)) (t : I) :
    (sphere2HomeomorphConstLoopPath
      (f.comp (Sphere2.polarReflect : C(TauCeti.Sphere2, TauCeti.Sphere2)))).1 t =
      (sphere2HomeomorphConstLoopPath f).1 (σ t) := by ext z; simp

/-- Under `TauCeti.sphere2HomeomorphContractibleConstLoopPath`, `PaperLib.Sphere2.polarReflect`
reverses `t ↦ σ t`. -/
@[simp, grind =] theorem sphere2HomeomorphContractibleConstLoopPath_comp_polarReflect
    (f : C(TauCeti.Sphere2, Q)) (t : I) :
    (sphere2HomeomorphContractibleConstLoopPath
      (f.comp (Sphere2.polarReflect : C(TauCeti.Sphere2, TauCeti.Sphere2)))).1 t =
      (sphere2HomeomorphContractibleConstLoopPath f).1 (σ t) := by
  apply Subtype.ext; ext z; simp

/-- Under `TauCeti.sphere2HomeomorphConstLoopPath`, `PaperLib.Sphere2.equatorialConj` applies
`PaperLib.freeLoopSymmHomeomorph`. -/
@[simp, grind =] theorem sphere2HomeomorphConstLoopPath_comp_equatorialConj
    (f : C(TauCeti.Sphere2, Q)) (t : I) :
    (sphere2HomeomorphConstLoopPath
      (f.comp (Sphere2.equatorialConj : C(TauCeti.Sphere2, TauCeti.Sphere2)))).1 t =
      freeLoopSymmHomeomorph Q ((sphere2HomeomorphConstLoopPath f).1 t) := by ext z; simp

/-- Under `TauCeti.sphere2HomeomorphContractibleConstLoopPath`, `PaperLib.Sphere2.equatorialConj`
reverses each loop. -/
@[simp, grind =] theorem sphere2HomeomorphContractibleConstLoopPath_comp_equatorialConj
    (f : C(TauCeti.Sphere2, Q)) (t : I) :
    (sphere2HomeomorphContractibleConstLoopPath
      (f.comp (Sphere2.equatorialConj : C(TauCeti.Sphere2, TauCeti.Sphere2)))).1 t =
      contractibleLoopsSymmHomeomorph Q
        ((sphere2HomeomorphContractibleConstLoopPath f).1 t) := by
  apply Subtype.ext; ext z; simp

private theorem equatorialConj_based {x₀ : Q}
    (f : BasedMap TauCeti.Sphere2 Q TauCeti.Sphere2.north x₀) :
    (f.1.comp (Sphere2.equatorialConj : C(TauCeti.Sphere2, TauCeti.Sphere2)))
      TauCeti.Sphere2.north = x₀ := by simp [f.2]

variable (Q) in
/-- Involutive homeomorphism on `TauCeti.BasedMap TauCeti.Sphere2 Q TauCeti.Sphere2.north x₀` via
`PaperLib.Sphere2.equatorialConj`. -/
def basedMapSphere2EquatorialConjHomeomorph (x₀ : Q) :
    BasedMap TauCeti.Sphere2 Q TauCeti.Sphere2.north x₀ ≃ₜ
      BasedMap TauCeti.Sphere2 Q TauCeti.Sphere2.north x₀ where
  toFun f := ⟨f.1.comp (Sphere2.equatorialConj : C(TauCeti.Sphere2, TauCeti.Sphere2)),
    equatorialConj_based f⟩
  invFun f := ⟨f.1.comp (Sphere2.equatorialConj : C(TauCeti.Sphere2, TauCeti.Sphere2)),
    equatorialConj_based f⟩
  left_inv f := Subtype.ext (by ext u; simp)
  right_inv f := Subtype.ext (by ext u; simp)
  continuous_toFun := ((_root_.ContinuousMap.continuous_precomp
    (Sphere2.equatorialConj : C(TauCeti.Sphere2, TauCeti.Sphere2))).comp
    continuous_subtype_val).subtype_mk equatorialConj_based
  continuous_invFun := ((_root_.ContinuousMap.continuous_precomp
    (Sphere2.equatorialConj : C(TauCeti.Sphere2, TauCeti.Sphere2))).comp
    continuous_subtype_val).subtype_mk equatorialConj_based

/-- Underlying-map formula for `PaperLib.basedMapSphere2EquatorialConjHomeomorph`. -/
theorem basedMapSphere2EquatorialConjHomeomorph_def (x₀ : Q) :
    Subtype.val ∘ basedMapSphere2EquatorialConjHomeomorph Q x₀ =
      fun f : BasedMap TauCeti.Sphere2 Q TauCeti.Sphere2.north x₀ ↦
        f.1.comp (Sphere2.equatorialConj : C(TauCeti.Sphere2, TauCeti.Sphere2)) := by rfl

@[simp, grind =] theorem coe_basedMapSphere2EquatorialConjHomeomorph (x₀ : Q)
    (f : BasedMap TauCeti.Sphere2 Q TauCeti.Sphere2.north x₀) :
    (basedMapSphere2EquatorialConjHomeomorph Q x₀ f).1 =
      f.1.comp (Sphere2.equatorialConj : C(TauCeti.Sphere2, TauCeti.Sphere2)) := by rfl

@[simp] theorem basedMapSphere2EquatorialConjHomeomorph_symm (x₀ : Q) :
    (basedMapSphere2EquatorialConjHomeomorph Q x₀).symm =
      basedMapSphere2EquatorialConjHomeomorph Q x₀ := by rfl

@[simp, grind =] theorem basedMapSphere2EquatorialConjHomeomorph_self (x₀ : Q)
    (f : BasedMap TauCeti.Sphere2 Q TauCeti.Sphere2.north x₀) :
    basedMapSphere2EquatorialConjHomeomorph Q x₀
      (basedMapSphere2EquatorialConjHomeomorph Q x₀ f) = f :=
  (basedMapSphere2EquatorialConjHomeomorph Q x₀).left_inv f

/-- Under `TauCeti.basedMapSphere2HomeomorphBasedConstLoopPath`, `PaperLib.Sphere2.equatorialConj`
reverses each loop. -/
@[simp, grind =] theorem basedMapSphere2HomeomorphBasedConstLoopPath_equatorialConj
    (x₀ : Q) (f : BasedMap TauCeti.Sphere2 Q TauCeti.Sphere2.north x₀) (t : I) :
    (basedMapSphere2HomeomorphBasedConstLoopPath x₀
      (basedMapSphere2EquatorialConjHomeomorph Q x₀ f)).1.1 t =
      freeLoopSymmHomeomorph Q ((basedMapSphere2HomeomorphBasedConstLoopPath x₀ f).1.1 t) := by
  ext z; simp

/-- Under `TauCeti.basedMapSphere2HomeomorphBasedContractibleConstLoopPath`,
`PaperLib.Sphere2.equatorialConj` reverses each contractible loop. -/
@[simp, grind =] theorem basedMapSphere2HomeomorphBasedContractibleConstLoopPath_equatorialConj
    (x₀ : Q) (f : BasedMap TauCeti.Sphere2 Q TauCeti.Sphere2.north x₀) (t : I) :
    (basedMapSphere2HomeomorphBasedContractibleConstLoopPath x₀
      (basedMapSphere2EquatorialConjHomeomorph Q x₀ f)).1.1 t =
      contractibleLoopsSymmHomeomorph Q
        ((basedMapSphere2HomeomorphBasedContractibleConstLoopPath x₀ f).1.1 t) := by
  apply Subtype.ext; ext z; simp

end Sphere2MappingSpace

/-! ### Higher-sphere mapping spaces into `Circle` and sharpness witnesses -/

section HigherSphereCircle

private theorem locallyPathConnectedSpace_unitSphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : LocallyPathConnectedSpace (sphere (0 : E) 1) := by
  have : LocallyPathConnectedSpace ({0}ᶜ : Set E) :=
    isOpen_compl_singleton.locallyPathConnectedSpace
  have hne : ∀ y : ({0}ᶜ : Set E), (y : E) ≠ 0 := fun y ↦ Set.mem_compl_singleton_iff.mp y.2
  have hmem : ∀ x : sphere (0 : E) 1, (x : E) ∈ ({0}ᶜ : Set E) := fun x ↦
    Set.mem_compl_singleton_iff.mpr (ne_zero_of_mem_sphere one_ne_zero x)
  have hri : Function.LeftInverse
      (TauCeti.normalizeToSphere Subtype.val continuous_subtype_val hne)
      (fun x : sphere (0 : E) 1 ↦ (⟨x.1, hmem x⟩ : ({0}ᶜ : Set E))) := fun x ↦
    Subtype.ext <| (TauCeti.coe_normalizeToSphere_apply _ _ _ _).trans <|
      NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)
  exact (Topology.IsQuotientMap.of_inverse (continuous_subtype_val.subtype_mk hmem)
    (TauCeti.normalizeToSphere _ _ _).continuous hri).locallyPathConnectedSpace

namespace ContinuousMap

/-- Every continuous map `S^(n+2) → Circle` admits a continuous real phase lift. -/
theorem hasPhaseLift_sphere (n : ℕ)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1, Circle)) : f.HasPhaseLift := by
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) :=
    locallyPathConnectedSpace_unitSphere
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := n + 2) (by omega)
  exact f.hasPhaseLift_of_simplyConnectedSpace

/-- Every continuous map `S^(n+2) → Circle` is freely nullhomotopic. -/
theorem nullhomotopic_sphere_circle (n : ℕ)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1, Circle)) : f.Nullhomotopic :=
  _root_.ContinuousMap.hasPhaseLift_iff_nullhomotopic.mp (hasPhaseLift_sphere n f)

/-- The unbased mapping space `C(S^(n+2), Circle)` is path connected for every `n : ℕ`. -/
scoped instance instPathConnectedSpaceSphereCircle (n : ℕ) :
    PathConnectedSpace C(sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1, Circle) := by
  refine PathConnectedSpace.mk ⟨_root_.ContinuousMap.const _ 1⟩ fun f g ↦ ?_
  have joinOne : ∀ h : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1, Circle),
      Joined (_root_.ContinuousMap.const _ 1) h := fun h ↦ by
    let θ := (hasPhaseLift_sphere n h).phaseLift
    let H : C(I × sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1, Circle) :=
      ⟨fun p ↦ Circle.exp ((p.1 : ℝ) * θ p.2), by fun_prop⟩
    exact ⟨{
      toContinuousMap := Homeomorph.curry H
      source' := _root_.ContinuousMap.ext fun x ↦ by change H (0, x) = 1; simp [H]
      target' := _root_.ContinuousMap.ext fun x ↦ by change H (1, x) = h x; simp [H, θ] }⟩
  exact (joinOne f).symm.trans (joinOne g)

end ContinuousMap

/-- For every `n : ℕ` and `s₀ ∈ S^(n+2)`, `TauCeti.BasedMap S^(n+2) Circle s₀ 1` is path
connected. -/
scoped instance instPathConnectedSpaceBasedMapSphereCircle (n : ℕ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) :
    PathConnectedSpace (BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) Circle s₀ 1) := by
  let c₀ : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) Circle s₀ 1 :=
    ⟨_root_.ContinuousMap.const _ 1, rfl⟩
  refine PathConnectedSpace.mk ⟨c₀⟩ fun f g ↦ ?_
  have joinOne : ∀ h : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) Circle s₀ 1,
      Joined c₀ h := fun h ↦ by
    let θ₀ := (ContinuousMap.hasPhaseLift_sphere n h.1).phaseLift
    let θ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1, ℝ) :=
      θ₀ - _root_.ContinuousMap.const _ (θ₀ s₀)
    have hexp0 : Circle.exp (θ₀ s₀) = 1 :=
      ((ContinuousMap.hasPhaseLift_sphere n h.1).exp_phaseLift s₀).trans h.2
    have hexp : ∀ x, Circle.exp (θ x) = h.1 x := fun x ↦ by
      rw [_root_.ContinuousMap.sub_apply, _root_.ContinuousMap.const_apply, Circle.exp_sub,
        hexp0, div_one]
      exact (ContinuousMap.hasPhaseLift_sphere n h.1).exp_phaseLift x
    let H : C(I × sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1, Circle) :=
      ⟨fun p ↦ Circle.exp ((p.1 : ℝ) * θ p.2), by fun_prop⟩
    let pMap := BasedMap.lift (Homeomorph.curry H) fun t ↦ by
      change Circle.exp ((t : ℝ) * (θ₀ s₀ - θ₀ s₀)) = 1; simp
    refine ⟨{
      toContinuousMap := pMap
      source' := Subtype.ext <| by
        change (pMap 0).1 = c₀.1; rw [BasedMap.lift_apply_val]
        exact _root_.ContinuousMap.ext fun x ↦ by change H (0, x) = 1; simp [H]
      target' := Subtype.ext <| by
        change (pMap 1).1 = h.1; rw [BasedMap.lift_apply_val]
        exact _root_.ContinuousMap.ext fun x ↦ by change H (1, x) = h.1 x; simp [H, hexp] }⟩
  exact (joinOne f).symm.trans (joinOne g)

/-! ### Non-vacuity and sharpness witnesses on `Circle` -/

/-- Positive witness on `Circle`: the constant loop at `1` belongs to
`TauCeti.contractibleLoops Circle`. -/
theorem const_one_mem_contractibleLoops_circle :
    _root_.ContinuousMap.const Circle (1 : Circle) ∈ contractibleLoops Circle :=
  const_mem_contractibleLoops 1

/-- Negative witness on `Circle`: `ContinuousMap.id Circle ∉ TauCeti.contractibleLoops Circle`. -/
theorem id_notMem_contractibleLoops_circle :
    _root_.ContinuousMap.id Circle ∉ contractibleLoops Circle := by
  rw [mem_contractibleLoops_iff_homotopic_const]
  exact _root_.ContinuousMap.not_nullhomotopic_id_circle

/-- Sharpness witness: `ContinuousMap.id Circle` is not joined to its circle-loop reversal. -/
theorem not_joined_id_freeLoopSymmHomeomorph_circle :
    ¬ Joined (_root_.ContinuousMap.id Circle)
      (freeLoopSymmHomeomorph Circle (_root_.ContinuousMap.id Circle)) := by
  rintro ⟨p⟩
  let F : C(I × I, Circle) :=
    (Homeomorph.curry.symm p.toContinuousMap).comp
      ((_root_.ContinuousMap.id I).prodMap unitToCircle)
  have hdeg := Circle.degree_eq_of_homotopy Circle.expLoop Circle.expLoop.symm F
    (fun t ↦ by
      change p 0 (unitToCircle t) = Circle.expLoop t
      rw [p.source, _root_.ContinuousMap.id_apply, unitToCircle_apply, Circle.expLoop_apply])
    (fun t ↦ by
      change p 1 (unitToCircle t) = Circle.expLoop.symm t
      rw [p.target, freeLoopSymmHomeomorph_apply, _root_.ContinuousMap.id_apply,
        ← unitToCircle_symm, unitToCircle_apply, Path.symm_apply, Function.comp_apply,
        Circle.expLoop_apply])
    (fun s ↦ by
      change p s (unitToCircle 0) = p s (unitToCircle 1)
      rw [unitToCircle_zero, unitToCircle_one])
  rw [Circle.degree_symm, Circle.degree_expLoop] at hdeg
  omega

end HigherSphereCircle

end PaperLib

end

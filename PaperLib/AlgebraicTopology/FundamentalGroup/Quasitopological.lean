module

public import TauCeti.AlgebraicTopology.UniversalCover.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Covering

/-!
# The Compact-Open Based Loop Space and the Quasitopological Fundamental Group

This module constructs the compact-open based loop space and the quasitopological fundamental group
of a pointed topological space `(X, x₀)`, develops the general axiom system of quasitopological
groups, establishes unconditional continuity of inversion and homeomorphic left and right
translations on the quasitopological fundamental group, proves covariant functoriality and
basepoint-change topological-group isomorphisms along paths, proves Calcut--McCarthy discreteness
on locally path-connected, semilocally simply connected spaces, and instantiates the discrete
winding-degree topological-group isomorphism on `Circle` at `(1 : Circle)`:

1. **Quasitopological groups (`\label{def:tfg-qtop}`)**:
   `PaperLib.AlgebraicTopology.IsQuasitopologicalGroup G` records continuity of inversion together
   with separate continuity of left and right translations on a topological space `G` with a `Group`
   structure, implied by `IsTopologicalGroup G`
   (`PaperLib.AlgebraicTopology.IsQuasitopologicalGroup.of_isTopologicalGroup`) and upgrading to
   `IsTopologicalGroup G` if and only if multiplication is continuous at `(1, 1)`
   (`PaperLib.AlgebraicTopology.IsQuasitopologicalGroup.isTopologicalGroup_iff_continuousAt_one`).
2. **Compact-open based loop space (`\label{def:tfg-qtop}`)**:
   `PaperLib.AlgebraicTopology.BasedLoop x₀` is the subspace
   `{ γ : C(I, X) // γ 0 = x₀ ∧ γ 1 = x₀ }` of `C(I, X)` with the compact-open topology,
   homeomorphic to the endpoint fiber `{ γ : BasedPath x₀ // BasedPath.endpoint γ = x₀ }`
   (`PaperLib.AlgebraicTopology.BasedLoop.equivBasedPathFiber`), with involutive reversal
   homeomorphism `PaperLib.AlgebraicTopology.BasedLoop.symm`, jointly continuous concatenation
   `PaperLib.AlgebraicTopology.BasedLoop.trans`
   (`PaperLib.AlgebraicTopology.BasedLoop.continuous_trans`), covariant functoriality
   `PaperLib.AlgebraicTopology.BasedLoop.mapOfEq`, and continuous path conjugation
   `PaperLib.AlgebraicTopology.BasedLoop.conj`.
3. **Quasitopological fundamental group (`\label{def:tfg-qtop}`,
   `\label{thm:tfg-qtop-quasitopological}`)**:
   `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup X x₀` wraps `FundamentalGroup X x₀`
   with the quotient topology coinduced along
   `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup.quotientMap x₀ : BasedLoop x₀ → _`,
   satisfying the universal quotient property (`isQuotientMap_quotientMap`,
   `continuous_iff_comp_quotientMap`), carrying an unconditional `IsQuasitopologicalGroup`
   structure (`instIsQuasitopologicalGroup`, `invHomeomorph`, `mulLeftHomeomorph`,
   `mulRightHomeomorph`, `isTopologicalGroup_iff_continuousAt_one`), covariant functoriality
   (`mapOfEq`, `continuous_mapOfEq`, `homeomorphOfHomeomorph`,
   `continuousMulEquivOfHomeomorph`), and basepoint-change isomorphisms
   (`basepointChangeMulEquiv`, `basepointChangeHomeomorph`,
   `basepointChangeContinuousMulEquiv`, `isTopologicalGroup_iff_of_path`,
   `discreteTopology_iff_of_path`, `indiscrete_iff_of_path`).
4. **Calcut--McCarthy discreteness and circle benchmark (`\label{thm:tfg-qtop-quasitopological}`)**:
   `LocallyPathConnectedSpace X` and `SemilocallySimplyConnectedSpace X` make
   `QuasitopologicalFundamentalGroup X x₀` discrete
   (`discreteTopology_of_semilocallySimplyConnectedSpace`, `instDiscreteTopology`,
   `instIsTopologicalGroup`), witnessed nontrivially on `Circle` at `(1 : Circle)` with discrete
   winding-degree isomorphism `circleOneContinuousMulEquivInt`.

## Main definitions

- `PaperLib.AlgebraicTopology.IsQuasitopologicalGroup`,
  `PaperLib.AlgebraicTopology.BasedLoop`,
  `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup`,
  `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup.quotientMap`,
  `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup.mapOfEq`,
  `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup.basepointChangeContinuousMulEquiv`,
  `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup.circleOneContinuousMulEquivInt`

## Main results

- `PaperLib.AlgebraicTopology.IsQuasitopologicalGroup.of_isTopologicalGroup`,
  `PaperLib.AlgebraicTopology.IsQuasitopologicalGroup.isTopologicalGroup_iff_continuousAt_one`
- `PaperLib.AlgebraicTopology.BasedLoop.continuous_trans`,
  `PaperLib.AlgebraicTopology.BasedLoop.equivBasedPathFiber`
- `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup.isQuotientMap_quotientMap`,
  `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup.continuous_iff_comp_quotientMap`,
  `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup.instIsQuasitopologicalGroup`,
  `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup.isTopologicalGroup_iff_of_path`,
  `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup.discreteTopology_iff_of_path`,
  `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup.indiscrete_iff_of_path`,
  `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup.\
  discreteTopology_of_semilocallySimplyConnectedSpace`,
  `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup.discreteTopology_circle_one`,
  `PaperLib.AlgebraicTopology.QuasitopologicalFundamentalGroup.isTopologicalGroup_circle_one`

## References

- J. Dugundji, *A Topologized Fundamental Group*, Proc. Natl. Acad. Sci. USA 36 (1950), 141–143,
  DOI:10.1073/pnas.36.2.141.
- J. S. Calcut and J. D. McCarthy, *Discreteness and Homogeneity of the Topological Fundamental
  Group*, Topology Proc. 34 (2009), 339–349, arXiv:0904.4739.
- J. Brazas, *The topological fundamental group and free topological groups*, Topology Appl. 158
  (2011), 779–802, DOI:10.1016/j.topol.2011.01.022.
-/

public section

noncomputable section

open scoped unitInterval
open Filter Function Set Topology

namespace PaperLib.AlgebraicTopology

open TauCeti

/-! ### Quasitopological groups -/

/-- A group `G` equipped with a topology is a *quasitopological group* if group inversion is
continuous and group multiplication is separately continuous in each variable. -/
class IsQuasitopologicalGroup (G : Type*) [TopologicalSpace G] [Group G] : Prop where
  /-- Group inversion `g ↦ g⁻¹` is continuous on `G`. -/
  continuous_inv : Continuous (Inv.inv : G → G)
  /-- Left multiplication `h ↦ g * h` is continuous on `G` for every `g : G`. -/
  continuous_mul_left : ∀ g : G, Continuous (fun h : G ↦ g * h)
  /-- Right multiplication `h ↦ h * g` is continuous on `G` for every `g : G`. -/
  continuous_mul_right : ∀ g : G, Continuous (fun h : G ↦ h * g)

/-- Every topological group is a quasitopological group. -/
instance (priority := 100) IsQuasitopologicalGroup.of_isTopologicalGroup
    {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    IsQuasitopologicalGroup G where
  continuous_inv := ContinuousInv.continuous_inv
  continuous_mul_left g := continuous_const_mul g
  continuous_mul_right g := continuous_mul_const g

namespace IsQuasitopologicalGroup

section General

variable {G : Type*} [TopologicalSpace G] [Group G]

/-- `IsQuasitopologicalGroup G` holds if and only if `G` has continuous inversion and separately
continuous multiplication. -/
theorem iff_continuousInv_and_separatelyContinuousMul :
    IsQuasitopologicalGroup G ↔ ContinuousInv G ∧ SeparatelyContinuousMul G :=
  ⟨fun h ↦ ⟨⟨h.continuous_inv⟩, ⟨fun {a} ↦ h.continuous_mul_left a,
    fun {a} ↦ h.continuous_mul_right a⟩⟩,
    fun ⟨hinv, hmul⟩ ↦ ⟨hinv.continuous_inv, fun _ ↦ hmul.continuous_const_mul,
      fun _ ↦ hmul.continuous_mul_const⟩⟩

variable [IsQuasitopologicalGroup G]

/-- Every quasitopological group has continuous inversion. -/
scoped instance (priority := 100) toContinuousInv : ContinuousInv G :=
  ⟨IsQuasitopologicalGroup.continuous_inv⟩

/-- Every quasitopological group has separately continuous multiplication. -/
scoped instance (priority := 100) toSeparatelyContinuousMul : SeparatelyContinuousMul G where
  continuous_const_mul {a} := IsQuasitopologicalGroup.continuous_mul_left a
  continuous_mul_const {a} := IsQuasitopologicalGroup.continuous_mul_right a

/-- In any quasitopological group `G`, multiplication `G × G → G` is jointly continuous everywhere
(making `G` a topological group) if and only if multiplication is continuous at `(1, 1)`. -/
theorem isTopologicalGroup_iff_continuousAt_one :
    IsTopologicalGroup G ↔ ContinuousAt (fun p : G × G ↦ p.1 * p.2) (1, 1) := by
  refine ⟨fun _ ↦ continuous_mul.continuousAt, fun hm ↦
    { toContinuousMul := ⟨continuous_iff_continuousAt.mpr ?_⟩
      toContinuousInv := toContinuousInv }⟩
  rintro ⟨g₀, h₀⟩
  let φ : G × G → G × G := fun p ↦ (g₀⁻¹ * p.1, p.2 * h₀⁻¹)
  let ψ : G → G := fun w ↦ g₀ * (w * h₀)
  have hφ_cont : Continuous φ :=
    ((continuous_mul_left g₀⁻¹).comp continuous_fst).prodMk
      ((continuous_mul_right h₀⁻¹).comp continuous_snd)
  have hψ_cont : Continuous ψ := (continuous_mul_left g₀).comp (continuous_mul_right h₀)
  have hφ_pt : φ (g₀, h₀) = (1, 1) := by simp [φ]
  have hcomp : (ψ ∘ (fun p : G × G ↦ p.1 * p.2) ∘ φ) = fun p : G × G ↦ p.1 * p.2 := by
    ext ⟨u, v⟩
    simp only [φ, ψ, Function.comp_apply]
    group
  rw [← hcomp]
  exact hψ_cont.continuousAt.comp
    ((hφ_pt.symm ▸ hm : ContinuousAt (fun p : G × G ↦ p.1 * p.2) (φ (g₀, h₀))).comp
      hφ_cont.continuousAt)

end General

end IsQuasitopologicalGroup

/-! ### Compact-open based loop space -/

section BasedLoop

variable {X : Type*} [TopologicalSpace X]

/-- The compact-open based loop space `Ω(X, x₀)` of continuous maps `γ : C(I, X)` satisfying
`γ 0 = x₀` and `γ 1 = x₀`, carrying the subspace topology inherited from `C(I, X)`. -/
@[expose] def BasedLoop (x₀ : X) : Type _ :=
  { γ : C(I, X) // γ 0 = x₀ ∧ γ 1 = x₀ }

namespace BasedLoop

variable {x₀ : X}

/-- Subspace topology on `BasedLoop x₀` inherited from the compact-open topology on `C(I, X)`. -/
instance instTopologicalSpace (x₀ : X) : TopologicalSpace (BasedLoop x₀) :=
  inferInstanceAs (TopologicalSpace { γ : C(I, X) // γ 0 = x₀ ∧ γ 1 = x₀ })

/-- Coercion of a based loop to a function `I → X`. -/
instance instFunLike (x₀ : X) : FunLike (BasedLoop x₀) I X where
  coe γ := γ.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- Joint continuity of evaluation `BasedLoop x₀ × I → X`. -/
instance instContinuousEval (x₀ : X) : ContinuousEval (BasedLoop x₀) I X :=
  .of_continuous_forget continuous_subtype_val

@[simp] theorem mk_apply (γ : C(I, X)) (h : γ 0 = x₀ ∧ γ 1 = x₀) (t : I) :
    (show BasedLoop x₀ from ⟨γ, h⟩) t = γ t := (rfl)

@[simp] theorem val_apply (γ : BasedLoop x₀) (t : I) : γ.1 t = γ t := (rfl)

@[simp, grind =] theorem source (γ : BasedLoop x₀) : γ 0 = x₀ := γ.2.1

@[simp, grind =] theorem target (γ : BasedLoop x₀) : γ 1 = x₀ := γ.2.2

@[ext] theorem ext {γ γ' : BasedLoop x₀} (h : ∀ t, γ t = γ' t) : γ = γ' :=
  DFunLike.ext γ γ' h

/-- The forgetful inclusion `BasedLoop x₀ → C(I, X)` is continuous. -/
@[fun_prop] theorem continuous_val : Continuous (Subtype.val : BasedLoop x₀ → C(I, X)) :=
  continuous_subtype_val

/-- The forgetful inclusion `BasedLoop x₀ → C(I, X)` is a topology-inducing map. -/
theorem isInducing_val (x₀ : X) : Topology.IsInducing (Subtype.val : BasedLoop x₀ → C(I, X)) :=
  ⟨rfl⟩

/-- The compact-open subbasic set `Ω(X, x₀) ∩ ⟨K, U⟩` of based loops mapping `K ⊆ I` into
`U ⊆ X`. -/
def compactOpen (K : Set I) (U : Set X) : Set (BasedLoop x₀) :=
  { γ : BasedLoop x₀ | MapsTo γ K U }

theorem compactOpen_def (K : Set I) (U : Set X) :
    compactOpen (x₀ := x₀) K U = { γ : BasedLoop x₀ | MapsTo γ K U } := (rfl)

@[simp, grind =] theorem mem_compactOpen_iff {K : Set I} {U : Set X} {γ : BasedLoop x₀} :
    γ ∈ compactOpen K U ↔ MapsTo γ K U := Iff.rfl

/-- For compact `K ⊆ I` and open `U ⊆ X`, the subbasic set `compactOpen K U` is open in
`BasedLoop x₀`. -/
theorem isOpen_compactOpen {K : Set I} {U : Set X} (hK : IsCompact K) (hU : IsOpen U) :
    IsOpen (compactOpen (x₀ := x₀) K U) :=
  (ContinuousMap.isOpen_setOfPred_mapsTo hK hU).preimage continuous_subtype_val

/-- Compact-open neighborhood characterization on `BasedLoop x₀`: `N ∈ 𝓝 α` if and only if there
exist finitely many pairs `(K, U)` with `K ⊆ I` compact, `U ⊆ X` open, and `MapsTo α K U` whose
common based-loop intersection lies inside `N`. -/
theorem mem_nhds_iff {α : BasedLoop x₀} {N : Set (BasedLoop x₀)} :
    N ∈ 𝓝 α ↔ ∃ S : Set (Set I × Set X), S.Finite ∧
      (∀ K U, (K, U) ∈ S → IsCompact K ∧ IsOpen U ∧ MapsTo α K U) ∧
      { β : BasedLoop x₀ | ∀ K U, (K, U) ∈ S → MapsTo β K U } ⊆ N := by
  refine (mem_nhds_subtype {γ : C(I, X) | γ 0 = x₀ ∧ γ 1 = x₀} α N).trans ⟨?_, ?_⟩
  · rintro ⟨M, hM, hMN⟩
    obtain ⟨S, hSf, hS, hSM⟩ := ContinuousMap.mem_nhds_iff.mp hM
    exact ⟨S, hSf, hS, fun β hβ ↦ hMN (hSM hβ)⟩
  · rintro ⟨S, hSf, hS, hSN⟩
    exact ⟨{ g : C(I, X) | ∀ K U, (K, U) ∈ S → MapsTo g K U },
      ContinuousMap.mem_nhds_iff.mpr ⟨S, hSf, hS, Subset.rfl⟩, hSN⟩

/-- A map into `BasedLoop x₀` is continuous if and only if its uncurried evaluation `Y × I → X` is
continuous. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : Y → BasedLoop x₀} :
    Continuous f ↔ Continuous fun p : Y × I ↦ f p.1 p.2 :=
  ⟨fun hf ↦ continuous_eval.comp (hf.prodMap continuous_id),
    fun h ↦ Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ h) _⟩

/-- View a based loop `γ : BasedLoop x₀` as a `Path x₀ x₀`. -/
@[expose] def toPath (γ : BasedLoop x₀) : Path x₀ x₀ where
  toContinuousMap := γ.1
  source' := γ.2.1
  target' := γ.2.2

theorem toPath_def (γ : BasedLoop x₀) : γ.toPath = ⟨γ.1, γ.2.1, γ.2.2⟩ := (rfl)

@[simp, grind =] theorem toPath_apply (γ : BasedLoop x₀) (t : I) : γ.toPath t = γ t := (rfl)

/-- Package an ordinary loop `γ : Path x₀ x₀` as an element of `BasedLoop x₀`. -/
@[expose] def ofPath (γ : Path x₀ x₀) : BasedLoop x₀ :=
  ⟨γ.toContinuousMap, γ.source, γ.target⟩

theorem ofPath_def (γ : Path x₀ x₀) : ofPath γ = ⟨γ.toContinuousMap, γ.source, γ.target⟩ := (rfl)

@[simp, grind =] theorem ofPath_apply (γ : Path x₀ x₀) (t : I) : ofPath γ t = γ t := (rfl)

@[simp, grind =] theorem toPath_ofPath (γ : Path x₀ x₀) : (ofPath γ).toPath = γ := by ext; rfl

@[simp, grind =] theorem ofPath_toPath (γ : BasedLoop x₀) : ofPath γ.toPath = γ := by ext; rfl

/-- Canonical bijection `BasedLoop x₀ ≃ Path x₀ x₀`. -/
def equivPath (x₀ : X) : BasedLoop x₀ ≃ Path x₀ x₀ where
  toFun := toPath
  invFun := ofPath
  left_inv := ofPath_toPath
  right_inv := toPath_ofPath

@[simp, grind =] theorem equivPath_apply (γ : BasedLoop x₀) : equivPath x₀ γ = γ.toPath := (rfl)

@[simp, grind =] theorem equivPath_symm_apply (γ : Path x₀ x₀) :
    (equivPath x₀).symm γ = ofPath γ := (rfl)

/-- The constant based loop `c_{x₀}` at `x₀`. -/
@[expose] def refl (x₀ : X) : BasedLoop x₀ := ofPath (Path.refl x₀)

theorem refl_def (x₀ : X) : refl x₀ = ofPath (Path.refl x₀) := (rfl)

@[simp, grind =] theorem refl_apply (x₀ : X) (t : I) : refl x₀ t = x₀ := (rfl)

@[simp, grind =] theorem toPath_refl (x₀ : X) : (refl x₀).toPath = Path.refl x₀ := (rfl)

@[simp, grind =] theorem ofPath_refl (x₀ : X) : ofPath (Path.refl x₀) = refl x₀ := (rfl)

/-- `BasedLoop x₀` is inhabited by the constant loop `refl x₀`. -/
instance instInhabited (x₀ : X) : Inhabited (BasedLoop x₀) := ⟨refl x₀⟩

/-- Forget the terminal endpoint constraint to view `γ : BasedLoop x₀` in `BasedPath x₀`. -/
@[expose] def toBasedPath (γ : BasedLoop x₀) : BasedPath x₀ := ⟨γ.1, γ.2.1⟩

theorem toBasedPath_def (γ : BasedLoop x₀) : γ.toBasedPath = ⟨γ.1, γ.2.1⟩ := (rfl)

@[simp, grind =] theorem toBasedPath_apply (γ : BasedLoop x₀) (t : I) :
    γ.toBasedPath t = γ t := (rfl)

@[simp, grind =] theorem endpoint_toBasedPath (γ : BasedLoop x₀) :
    BasedPath.endpoint γ.toBasedPath = x₀ := γ.2.2

@[simp, grind =] theorem toBasedPath_ofPath (γ : Path x₀ x₀) :
    (ofPath γ).toBasedPath = BasedPath.ofPath γ := (rfl)

/-- The inclusion `BasedLoop x₀ → BasedPath x₀` is continuous. -/
@[fun_prop] theorem continuous_toBasedPath : Continuous (toBasedPath (x₀ := x₀)) :=
  Continuous.subtype_mk continuous_subtype_val _

/-- Canonical homeomorphism between the compact-open based loop space `BasedLoop x₀` and the
endpoint fiber `{ γ : BasedPath x₀ // BasedPath.endpoint γ = x₀ }` with its subspace topology. -/
def equivBasedPathFiber (x₀ : X) :
    BasedLoop x₀ ≃ₜ { γ : BasedPath x₀ // BasedPath.endpoint γ = x₀ } where
  toFun γ := ⟨γ.toBasedPath, γ.endpoint_toBasedPath⟩
  invFun η := ⟨η.1.1, η.1.2, η.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_toBasedPath _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_subtype_val : Continuous (Subtype.val : BasedPath x₀ → C(I, X))).comp
      continuous_subtype_val) _

@[simp, grind =] theorem equivBasedPathFiber_apply_coe (γ : BasedLoop x₀) :
    (equivBasedPathFiber x₀ γ : BasedPath x₀) = γ.toBasedPath := (rfl)

@[simp, grind =] theorem equivBasedPathFiber_symm_apply
    (η : { γ : BasedPath x₀ // BasedPath.endpoint γ = x₀ }) (t : I) :
    (equivBasedPathFiber x₀).symm η t = η.1 t := (rfl)

/-- Continuous path reversal `γ ↦ γ⁻¹` (`t ↦ γ (1 - t)`) as an involutive self-homeomorphism of
`BasedLoop x₀`. -/
def symm : BasedLoop x₀ ≃ₜ BasedLoop x₀ where
  toFun γ := ofPath γ.toPath.symm
  invFun γ := ofPath γ.toPath.symm
  left_inv γ := by simp
  right_inv γ := by simp
  continuous_toFun := continuous_iff.mpr <|
    continuous_eval.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
  continuous_invFun := continuous_iff.mpr <|
    continuous_eval.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))

@[simp, grind =] theorem toPath_symm (γ : BasedLoop x₀) : (symm γ).toPath = γ.toPath.symm :=
  toPath_ofPath γ.toPath.symm

@[simp, grind =] theorem symm_ofPath (γ : Path x₀ x₀) : symm (ofPath γ) = ofPath γ.symm := by
  ext; rfl

theorem symm_apply (γ : BasedLoop x₀) (t : I) : symm γ t = γ (unitInterval.symm t) := (rfl)

@[simp, grind =] theorem symm_symm (γ : BasedLoop x₀) : symm (symm γ) = γ := symm.left_inv γ

@[simp, grind =] theorem symm_eq_symm : (symm (x₀ := x₀)).symm = symm := by ext; rfl

@[simp, grind =] theorem symm_refl (x₀ : X) : symm (refl x₀) = refl x₀ := by ext; rfl

/-- Loop concatenation `Ω(X, x₀) × Ω(X, x₀) → Ω(X, x₀)` sending `(α, β)` to `α · β`. -/
def trans (p : BasedLoop x₀ × BasedLoop x₀) : BasedLoop x₀ :=
  ofPath (p.1.toPath.trans p.2.toPath)

theorem trans_def (p : BasedLoop x₀ × BasedLoop x₀) :
    trans p = ofPath (p.1.toPath.trans p.2.toPath) := (rfl)

@[simp, grind =] theorem toPath_trans (α β : BasedLoop x₀) :
    (trans (α, β)).toPath = α.toPath.trans β.toPath := toPath_ofPath _

@[simp, grind =] theorem trans_ofPath (α β : Path x₀ x₀) :
    trans (ofPath α, ofPath β) = ofPath (α.trans β) := by
  rw [trans_def, toPath_ofPath, toPath_ofPath]

/-- Loop concatenation `BasedLoop.trans : BasedLoop x₀ × BasedLoop x₀ → BasedLoop x₀` is jointly
continuous in the compact-open topology. -/
@[fun_prop] theorem continuous_trans : Continuous (trans (x₀ := x₀)) := by
  rw [continuous_iff]
  have h₁ : Continuous fun q : (BasedLoop x₀ × BasedLoop x₀) × I ↦ q.1.1 q.2 :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h₂ : Continuous fun q : (BasedLoop x₀ × BasedLoop x₀) × I ↦ q.1.2 q.2 :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact Path.trans_continuous_family
    (a := fun _ : BasedLoop x₀ × BasedLoop x₀ ↦ x₀)
    (b := fun _ : BasedLoop x₀ × BasedLoop x₀ ↦ x₀)
    (c := fun _ : BasedLoop x₀ × BasedLoop x₀ ↦ x₀)
    (fun p ↦ p.1.toPath) h₁ (fun p ↦ p.2.toPath) h₂

/-- Left-concatenation slice `β ↦ trans (α, β)` is continuous on `BasedLoop x₀`. -/
@[fun_prop] theorem continuous_trans_left (α : BasedLoop x₀) :
    Continuous (fun β : BasedLoop x₀ ↦ trans (α, β)) :=
  continuous_trans.comp (continuous_const.prodMk continuous_id)

/-- Right-concatenation slice `β ↦ trans (β, α)` is continuous on `BasedLoop x₀`. -/
@[fun_prop] theorem continuous_trans_right (α : BasedLoop x₀) :
    Continuous (fun β : BasedLoop x₀ ↦ trans (β, α)) :=
  continuous_trans.comp (continuous_id.prodMk continuous_const)

section Functoriality

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Continuous induced map `Ω(f) : BasedLoop x₀ → BasedLoop y₀` sending `α` to `f ∘ α` along a
pointed continuous map `f : C(X, Y)` with `hf : f x₀ = y₀`. -/
def mapOfEq {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) : C(BasedLoop x₀, BasedLoop y₀) where
  toFun α := ofPath ((α.toPath.map f.continuous).cast hf.symm hf.symm)
  continuous_toFun := continuous_iff.mpr (f.continuous.comp continuous_eval)

theorem mapOfEq_def {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    mapOfEq f hf = ⟨fun α ↦ ofPath ((α.toPath.map f.continuous).cast hf.symm hf.symm),
      continuous_iff.mpr (f.continuous.comp continuous_eval)⟩ := (rfl)

/-- Continuous induced map `Ω(f) : BasedLoop x₀ → BasedLoop (f x₀)` sending `α` to `f ∘ α`. -/
def map (f : C(X, Y)) (x₀ : X) : C(BasedLoop x₀, BasedLoop (f x₀)) := mapOfEq f rfl

theorem map_def (f : C(X, Y)) (x₀ : X) : map f x₀ = mapOfEq f rfl := (rfl)

@[simp, grind =] theorem mapOfEq_rfl (f : C(X, Y)) (x₀ : X) :
    mapOfEq f (rfl : f x₀ = f x₀) = map f x₀ := (rfl)

theorem mapOfEq_congr {x₀ : X} {y₀ : Y} {f₁ f₂ : C(X, Y)} (h : f₁ = f₂)
    (hf₁ : f₁ x₀ = y₀) (hf₂ : f₂ x₀ = y₀) : mapOfEq f₁ hf₁ = mapOfEq f₂ hf₂ := by subst h; rfl

@[simp, grind =] theorem mapOfEq_apply {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (α : BasedLoop x₀) (t : I) : mapOfEq f hf α t = f (α t) := (rfl)

@[simp, grind =] theorem map_apply (f : C(X, Y)) (x₀ : X) (α : BasedLoop x₀) (t : I) :
    map f x₀ α t = f (α t) := (rfl)

@[simp, grind =] theorem toPath_mapOfEq {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (α : BasedLoop x₀) :
    (mapOfEq f hf α).toPath = (α.toPath.map f.continuous).cast hf.symm hf.symm := by ext; rfl

@[simp, grind =] theorem toPath_map (f : C(X, Y)) (x₀ : X) (α : BasedLoop x₀) :
    (map f x₀ α).toPath = α.toPath.map f.continuous := by ext; rfl

@[simp, grind =] theorem mapOfEq_ofPath {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (γ : Path x₀ x₀) :
    mapOfEq f hf (ofPath γ) = ofPath ((γ.map f.continuous).cast hf.symm hf.symm) := by ext; rfl

@[simp, grind =] theorem map_ofPath (f : C(X, Y)) (x₀ : X) (γ : Path x₀ x₀) :
    map f x₀ (ofPath γ) = ofPath (γ.map f.continuous) := by ext; rfl

@[simp, grind =] theorem mapOfEq_refl {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    mapOfEq f hf (refl x₀) = refl y₀ := by ext; exact hf

@[simp, grind =] theorem map_refl (f : C(X, Y)) (x₀ : X) :
    map f x₀ (refl x₀) = refl (f x₀) := mapOfEq_refl f rfl

@[simp] theorem mapOfEq_id {x₀ : X} (h : ContinuousMap.id X x₀ = x₀) :
    mapOfEq (.id X) h = .id (BasedLoop x₀) := by ext; rfl

@[simp] theorem map_id (x₀ : X) : map (.id X) x₀ = .id (BasedLoop x₀) := mapOfEq_id rfl

theorem mapOfEq_comp {x₀ : X} {y₀ : Y} {z₀ : Z}
    (g : C(Y, Z)) (f : C(X, Y)) (hf : f x₀ = y₀) (hg : g y₀ = z₀) :
    (mapOfEq g hg).comp (mapOfEq f hf) =
      mapOfEq (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) := by ext; rfl

@[simp] theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) (x₀ : X) :
    (map g (f x₀)).comp (map f x₀) = map (g.comp f) x₀ := by ext; rfl

end Functoriality

/-- Continuous loop conjugation `BasedLoop x₁ → BasedLoop x₀` along a path `γ : Path x₀ x₁`,
sending `β` to `ofPath ((γ.trans β.toPath).trans γ.symm)`. -/
def conj {x₀ x₁ : X} (γ : Path x₀ x₁) : C(BasedLoop x₁, BasedLoop x₀) where
  toFun β := ofPath ((γ.trans β.toPath).trans γ.symm)
  continuous_toFun := by
    rw [continuous_iff]
    have heval : Continuous fun p : BasedLoop x₁ × I ↦ p.1 p.2 := continuous_eval
    have h₁ : Continuous fun p : BasedLoop x₁ × I ↦ (γ.trans p.1.toPath) p.2 :=
      Path.trans_continuous_family
        (a := fun _ : BasedLoop x₁ ↦ x₀) (b := fun _ : BasedLoop x₁ ↦ x₁)
        (c := fun _ : BasedLoop x₁ ↦ x₁)
        (fun _ ↦ γ) (Path.continuous_uncurry_iff.mpr continuous_const)
        (fun β ↦ β.toPath) heval
    exact Path.trans_continuous_family
      (a := fun _ : BasedLoop x₁ ↦ x₀) (b := fun _ : BasedLoop x₁ ↦ x₁)
      (c := fun _ : BasedLoop x₁ ↦ x₀)
      (fun β ↦ γ.trans β.toPath) h₁
      (fun _ ↦ γ.symm) (Path.continuous_uncurry_iff.mpr continuous_const)

theorem conj_def {x₀ x₁ : X} (γ : Path x₀ x₁) (β : BasedLoop x₁) :
    conj γ β = ofPath ((γ.trans β.toPath).trans γ.symm) := (rfl)

@[simp, grind =] theorem toPath_conj {x₀ x₁ : X} (γ : Path x₀ x₁) (β : BasedLoop x₁) :
    (conj γ β).toPath = (γ.trans β.toPath).trans γ.symm := toPath_ofPath _

@[simp, grind =] theorem conj_ofPath {x₀ x₁ : X} (γ : Path x₀ x₁) (β : Path x₁ x₁) :
    conj γ (ofPath β) = ofPath ((γ.trans β).trans γ.symm) := by rw [conj_def, toPath_ofPath]

end BasedLoop

end BasedLoop

/-! ### The quasitopological fundamental group -/

/-- The quasitopological fundamental group `π₁^qtop(X, x₀)`, wrapping `FundamentalGroup X x₀` so
that its compact-open quotient topology remains typeclass-distinct from other topologies on
`FundamentalGroup X x₀` (such as Spanier's whisker topology `WhiskerFundamentalGroup X x₀`). -/
@[ext]
structure QuasitopologicalFundamentalGroup (X : Type*) [TopologicalSpace X] (x₀ : X) where
  /-- The underlying element of `FundamentalGroup X x₀`. -/
  toFundamentalGroup : FundamentalGroup X x₀

namespace QuasitopologicalFundamentalGroup

section GroupAndQuotient

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- Wrap an element of `FundamentalGroup X x₀` in `QuasitopologicalFundamentalGroup X x₀`. -/
def ofFundamentalGroup (g : FundamentalGroup X x₀) : QuasitopologicalFundamentalGroup X x₀ := ⟨g⟩

theorem ofFundamentalGroup_def (g : FundamentalGroup X x₀) : ofFundamentalGroup g = ⟨g⟩ := (rfl)

@[simp, grind =] theorem toFundamentalGroup_ofFundamentalGroup (g : FundamentalGroup X x₀) :
    (ofFundamentalGroup g).toFundamentalGroup = g := (rfl)

@[simp, grind =] theorem ofFundamentalGroup_toFundamentalGroup
    (a : QuasitopologicalFundamentalGroup X x₀) : ofFundamentalGroup a.toFundamentalGroup = a :=
  (rfl)

/-- Group structure on `QuasitopologicalFundamentalGroup X x₀` transported from
`FundamentalGroup X x₀`. -/
instance instGroup : Group (QuasitopologicalFundamentalGroup X x₀) where
  one := ⟨1⟩
  mul a b := ⟨a.toFundamentalGroup * b.toFundamentalGroup⟩
  inv a := ⟨a.toFundamentalGroup⁻¹⟩
  div a b := ⟨a.toFundamentalGroup / b.toFundamentalGroup⟩
  npow n a := ⟨a.toFundamentalGroup ^ n⟩
  zpow n a := ⟨a.toFundamentalGroup ^ n⟩
  mul_assoc a b c := QuasitopologicalFundamentalGroup.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := QuasitopologicalFundamentalGroup.ext (one_mul a.1)
  mul_one a := QuasitopologicalFundamentalGroup.ext (mul_one a.1)
  inv_mul_cancel a := QuasitopologicalFundamentalGroup.ext (inv_mul_cancel a.1)
  div_eq_mul_inv a b := QuasitopologicalFundamentalGroup.ext (div_eq_mul_inv a.1 b.1)
  npow_zero a := QuasitopologicalFundamentalGroup.ext (pow_zero a.1)
  npow_succ n a := QuasitopologicalFundamentalGroup.ext (pow_succ a.1 n)
  zpow_zero' a := QuasitopologicalFundamentalGroup.ext (zpow_zero a.1)
  zpow_succ' n a := QuasitopologicalFundamentalGroup.ext (by
    change a.1 ^ (Nat.succ n : ℤ) = a.1 ^ (n : ℤ) * a.1
    rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, zpow_add_one])
  zpow_neg' n a := QuasitopologicalFundamentalGroup.ext (zpow_negSucc a.1 n)

/-- `QuasitopologicalFundamentalGroup X x₀` is inhabited by `1`. -/
instance instInhabited : Inhabited (QuasitopologicalFundamentalGroup X x₀) := ⟨1⟩

@[simp, grind =] theorem toFundamentalGroup_one :
    (1 : QuasitopologicalFundamentalGroup X x₀).toFundamentalGroup = 1 := (rfl)

@[simp, grind =] theorem toFundamentalGroup_mul (a b : QuasitopologicalFundamentalGroup X x₀) :
    (a * b).toFundamentalGroup = a.toFundamentalGroup * b.toFundamentalGroup := (rfl)

@[simp, grind =] theorem toFundamentalGroup_inv (a : QuasitopologicalFundamentalGroup X x₀) :
    a⁻¹.toFundamentalGroup = a.toFundamentalGroup⁻¹ := (rfl)

@[simp, grind =] theorem toFundamentalGroup_div (a b : QuasitopologicalFundamentalGroup X x₀) :
    (a / b).toFundamentalGroup = a.toFundamentalGroup / b.toFundamentalGroup := (rfl)

@[simp, grind =] theorem toFundamentalGroup_pow
    (a : QuasitopologicalFundamentalGroup X x₀) (n : ℕ) :
    (a ^ n).toFundamentalGroup = a.toFundamentalGroup ^ n := (rfl)

@[simp, grind =] theorem toFundamentalGroup_zpow
    (a : QuasitopologicalFundamentalGroup X x₀) (n : ℤ) :
    (a ^ n).toFundamentalGroup = a.toFundamentalGroup ^ n := (rfl)

@[simp, grind =] theorem ofFundamentalGroup_one :
    ofFundamentalGroup (1 : FundamentalGroup X x₀) = 1 := (rfl)

@[simp, grind =] theorem ofFundamentalGroup_mul (g h : FundamentalGroup X x₀) :
    ofFundamentalGroup (g * h) = ofFundamentalGroup g * ofFundamentalGroup h := (rfl)

@[simp, grind =] theorem ofFundamentalGroup_inv (g : FundamentalGroup X x₀) :
    ofFundamentalGroup g⁻¹ = (ofFundamentalGroup g)⁻¹ := (rfl)

/-- Canonical group isomorphism
`QuasitopologicalFundamentalGroup X x₀ ≃* FundamentalGroup X x₀`. -/
def equivFundamentalGroup : QuasitopologicalFundamentalGroup X x₀ ≃* FundamentalGroup X x₀ where
  toFun := toFundamentalGroup
  invFun := ofFundamentalGroup
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem equivFundamentalGroup_apply (a : QuasitopologicalFundamentalGroup X x₀) :
    equivFundamentalGroup a = a.toFundamentalGroup := (rfl)

@[simp, grind =] theorem equivFundamentalGroup_symm_apply (g : FundamentalGroup X x₀) :
    equivFundamentalGroup.symm g = ofFundamentalGroup g := (rfl)

/-- The loop-class constructor sending `α : Path x₀ x₀` to its homotopy class in
`QuasitopologicalFundamentalGroup X x₀`. -/
def mkLoop (α : Path x₀ x₀) : QuasitopologicalFundamentalGroup X x₀ :=
  ofFundamentalGroup (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α))

theorem mkLoop_def (α : Path x₀ x₀) :
    mkLoop α = ofFundamentalGroup (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)) :=
  (rfl)

@[simp, grind =] theorem toFundamentalGroup_mkLoop (α : Path x₀ x₀) :
    (mkLoop α).toFundamentalGroup = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α) :=
  (rfl)

@[simp, grind =] theorem mkLoop_refl : mkLoop (Path.refl x₀) = 1 := (rfl)

/-- In `QuasitopologicalFundamentalGroup X x₀`, path concatenation reverses multiplication order,
matching `FundamentalGroup.mul_def`: `mkLoop (α.trans β) = mkLoop β * mkLoop α`. -/
@[simp, grind =] theorem mkLoop_trans (α β : Path x₀ x₀) :
    mkLoop (α.trans β) = mkLoop β * mkLoop α := by
  apply QuasitopologicalFundamentalGroup.ext
  simp [FundamentalGroup.mul_def]

@[simp, grind =] theorem mkLoop_symm (α : Path x₀ x₀) : mkLoop α.symm = (mkLoop α)⁻¹ := by
  apply QuasitopologicalFundamentalGroup.ext
  simp [FundamentalGroup.inv_def]

/-- Equality of `mkLoop` classes is relative-endpoint path homotopy. -/
@[simp, grind =] theorem mkLoop_eq_mkLoop_iff {α β : Path x₀ x₀} :
    mkLoop α = mkLoop β ↔ α.Homotopic β := by
  refine ⟨fun h ↦ Path.Homotopic.Quotient.exact
    (congrArg CategoryTheory.End.asHom (congrArg toFundamentalGroup h)),
    fun h ↦ QuasitopologicalFundamentalGroup.ext
      (congrArg FundamentalGroup.fromPath (Quotient.sound h))⟩

/-- Every element of `QuasitopologicalFundamentalGroup X x₀` is represented by some based loop at
`x₀`. -/
theorem surjective_mkLoop : Function.Surjective (mkLoop (X := X) (x₀ := x₀)) := fun a ↦
  ⟨Quotient.out a.toFundamentalGroup.toPath,
    QuasitopologicalFundamentalGroup.ext (FundamentalGroup.fromPath_mk_out a.toFundamentalGroup)⟩

/-- Canonical path-homotopy quotient projection `q_{x₀} : Ω(X, x₀) → π₁^qtop(X, x₀)` sending a
based loop `β : BasedLoop x₀` to `mkLoop β.toPath`. -/
def quotientMap (x₀ : X) (β : BasedLoop x₀) : QuasitopologicalFundamentalGroup X x₀ :=
  mkLoop β.toPath

theorem quotientMap_def (x₀ : X) (β : BasedLoop x₀) : quotientMap x₀ β = mkLoop β.toPath := (rfl)

@[simp, grind =] theorem quotientMap_ofPath (α : Path x₀ x₀) :
    quotientMap x₀ (BasedLoop.ofPath α) = mkLoop α := by
  rw [quotientMap_def, BasedLoop.toPath_ofPath]

@[simp, grind =] theorem quotientMap_refl (x₀ : X) : quotientMap x₀ (BasedLoop.refl x₀) = 1 := (rfl)

@[simp, grind =] theorem quotientMap_symm (β : BasedLoop x₀) :
    quotientMap x₀ (BasedLoop.symm β) = (quotientMap x₀ β)⁻¹ := by
  rw [quotientMap_def, BasedLoop.toPath_symm, mkLoop_symm, quotientMap_def]

@[simp, grind =] theorem quotientMap_trans (α β : BasedLoop x₀) :
    quotientMap x₀ (BasedLoop.trans (α, β)) = quotientMap x₀ β * quotientMap x₀ α := by
  rw [quotientMap_def, BasedLoop.toPath_trans, mkLoop_trans, quotientMap_def, quotientMap_def]

@[simp, grind =] theorem quotientMap_eq_quotientMap_iff {α β : BasedLoop x₀} :
    quotientMap x₀ α = quotientMap x₀ β ↔ α.toPath.Homotopic β.toPath :=
  mkLoop_eq_mkLoop_iff

/-- Quotient topology on `QuasitopologicalFundamentalGroup X x₀` coinduced from the compact-open
based loop space `BasedLoop x₀` along `quotientMap x₀`. -/
instance instTopologicalSpace (x₀ : X) :
    TopologicalSpace (QuasitopologicalFundamentalGroup X x₀) :=
  TopologicalSpace.coinduced (quotientMap x₀) inferInstance

/-- The canonical projection `quotientMap x₀` is continuous. -/
@[fun_prop] theorem continuous_quotientMap (x₀ : X) : Continuous (quotientMap (X := X) x₀) :=
  continuous_coinduced_rng

/-- The canonical projection `quotientMap x₀` is surjective. -/
theorem surjective_quotientMap (x₀ : X) : Function.Surjective (quotientMap (X := X) x₀) := by
  intro g
  obtain ⟨α, rfl⟩ := surjective_mkLoop g
  exact ⟨BasedLoop.ofPath α, quotientMap_ofPath α⟩

/-- **Universal quotient property**: the canonical projection `quotientMap x₀` from `BasedLoop x₀`
onto `QuasitopologicalFundamentalGroup X x₀` is a topological quotient map. -/
theorem isQuotientMap_quotientMap (x₀ : X) :
    Topology.IsQuotientMap (quotientMap (X := X) x₀) :=
  ⟨⟨rfl⟩, surjective_quotientMap x₀⟩

/-- A subset `U` of `QuasitopologicalFundamentalGroup X x₀` is open if and only if its preimage
`quotientMap x₀ ⁻¹' U` is open in `BasedLoop x₀`. -/
@[simp, grind =] theorem isOpen_iff_preimage_quotientMap
    {U : Set (QuasitopologicalFundamentalGroup X x₀)} :
    IsOpen U ↔ IsOpen (quotientMap x₀ ⁻¹' U) :=
  (isQuotientMap_quotientMap x₀).isOpen_preimage.symm

/-- A subset `C` of `QuasitopologicalFundamentalGroup X x₀` is closed if and only if its preimage
`quotientMap x₀ ⁻¹' C` is closed in `BasedLoop x₀`. -/
@[grind =] theorem isClosed_iff_preimage_quotientMap
    {C : Set (QuasitopologicalFundamentalGroup X x₀)} :
    IsClosed C ↔ IsClosed (quotientMap x₀ ⁻¹' C) :=
  (isQuotientMap_quotientMap x₀).isClosed_preimage.symm

/-- **Universal quotient property for maps**: a map `φ` out of
`QuasitopologicalFundamentalGroup X x₀` into any topological space `Z` is continuous if and only if
`φ ∘ quotientMap x₀ : BasedLoop x₀ → Z` is continuous. -/
theorem continuous_iff_comp_quotientMap {Z : Type*} [TopologicalSpace Z]
    {φ : QuasitopologicalFundamentalGroup X x₀ → Z} :
    Continuous φ ↔ Continuous (φ ∘ quotientMap x₀) :=
  (isQuotientMap_quotientMap x₀).continuous_iff

/-- Canonical bijection from `QuasitopologicalFundamentalGroup X x₀` onto the basepoint fiber
`(UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' {x₀}` of `UniversalCover x₀`. -/
def toUniversalCoverFiberEquiv (x₀ : X) :
    QuasitopologicalFundamentalGroup X x₀ ≃
      (UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' {x₀} :=
  equivFundamentalGroup.toEquiv.trans (UniversalCover.fiberEquivFundamentalGroup x₀).symm

@[simp, grind =] theorem coe_toUniversalCoverFiberEquiv
    (a : QuasitopologicalFundamentalGroup X x₀) :
    (toUniversalCoverFiberEquiv x₀ a : UniversalCover x₀) =
      UniversalCover.mk x₀ a.toFundamentalGroup.toPath :=
  UniversalCover.coe_fiberEquivFundamentalGroup_symm x₀ a.toFundamentalGroup

/-- The canonical comparison `QuasitopologicalFundamentalGroup X x₀ → UniversalCover.proj ⁻¹' {x₀}`
into the subspace fiber of `UniversalCover x₀` is unconditionally continuous. -/
@[fun_prop] theorem continuous_toUniversalCoverFiberEquiv (x₀ : X) :
    Continuous (toUniversalCoverFiberEquiv (X := X) x₀) := by
  rw [continuous_iff_comp_quotientMap]
  refine Continuous.subtype_mk ?_ _
  refine ((UniversalCover.continuous_ofBasedPath x₀).comp BasedLoop.continuous_toBasedPath).congr
    fun β ↦ ?_
  change UniversalCover.ofBasedPath x₀ (BasedPath.ofPath β.toPath) =
    (toUniversalCoverFiberEquiv x₀ (quotientMap x₀ β) : UniversalCover x₀)
  rw [coe_toUniversalCoverFiberEquiv, quotientMap_def, toFundamentalGroup_mkLoop,
    UniversalCover.ofBasedPath_ofPath]

/-! ### Unconditional quasitopological group structure -/

/-- Group inversion `g ↦ g⁻¹` on `QuasitopologicalFundamentalGroup X x₀` is unconditionally
continuous, induced by path reversal `BasedLoop.symm`. -/
instance instContinuousInv : ContinuousInv (QuasitopologicalFundamentalGroup X x₀) where
  continuous_inv := by
    rw [continuous_iff_comp_quotientMap]
    exact ((continuous_quotientMap x₀).comp BasedLoop.symm.continuous).congr
      fun β ↦ quotientMap_symm β

/-- Group inversion `g ↦ g⁻¹` as an involutive self-homeomorphism of
`QuasitopologicalFundamentalGroup X x₀`. -/
def invHomeomorph :
    QuasitopologicalFundamentalGroup X x₀ ≃ₜ QuasitopologicalFundamentalGroup X x₀ :=
  Homeomorph.inv (QuasitopologicalFundamentalGroup X x₀)

@[simp, grind =] theorem invHomeomorph_apply (g : QuasitopologicalFundamentalGroup X x₀) :
    invHomeomorph g = g⁻¹ := (rfl)

@[grind =] theorem invHomeomorph_symm_apply (g : QuasitopologicalFundamentalGroup X x₀) :
    invHomeomorph.symm g = g⁻¹ := (rfl)

@[simp, grind =] theorem invHomeomorph_symm :
    (invHomeomorph (X := X) (x₀ := x₀)).symm = invHomeomorph := by ext : 1; rfl

/-- Left multiplication `h ↦ g * h` is unconditionally continuous on
`QuasitopologicalFundamentalGroup X x₀` for every `g`. -/
theorem continuous_mulLeft (g : QuasitopologicalFundamentalGroup X x₀) :
    Continuous (fun h : QuasitopologicalFundamentalGroup X x₀ ↦ g * h) := by
  obtain ⟨α, rfl⟩ := surjective_quotientMap x₀ g
  rw [continuous_iff_comp_quotientMap]
  exact ((continuous_quotientMap x₀).comp (BasedLoop.continuous_trans_right α)).congr
    fun β ↦ quotientMap_trans β α

/-- Right multiplication `h ↦ h * g` is unconditionally continuous on
`QuasitopologicalFundamentalGroup X x₀` for every `g`. -/
theorem continuous_mulRight (g : QuasitopologicalFundamentalGroup X x₀) :
    Continuous (fun h : QuasitopologicalFundamentalGroup X x₀ ↦ h * g) := by
  obtain ⟨α, rfl⟩ := surjective_quotientMap x₀ g
  rw [continuous_iff_comp_quotientMap]
  exact ((continuous_quotientMap x₀).comp (BasedLoop.continuous_trans_left α)).congr
    fun β ↦ quotientMap_trans α β

/-- Left translation `h ↦ g * h` as a self-homeomorphism of
`QuasitopologicalFundamentalGroup X x₀`. -/
def mulLeftHomeomorph (g : QuasitopologicalFundamentalGroup X x₀) :
    QuasitopologicalFundamentalGroup X x₀ ≃ₜ QuasitopologicalFundamentalGroup X x₀ where
  toFun h := g * h
  invFun h := g⁻¹ * h
  left_inv h := inv_mul_cancel_left g h
  right_inv h := mul_inv_cancel_left g h
  continuous_toFun := continuous_mulLeft g
  continuous_invFun := continuous_mulLeft g⁻¹

@[simp, grind =] theorem mulLeftHomeomorph_apply (g h : QuasitopologicalFundamentalGroup X x₀) :
    mulLeftHomeomorph g h = g * h := (rfl)

@[grind =] theorem mulLeftHomeomorph_symm_apply
    (g h : QuasitopologicalFundamentalGroup X x₀) : (mulLeftHomeomorph g).symm h = g⁻¹ * h := (rfl)

@[simp, grind =] theorem mulLeftHomeomorph_symm (g : QuasitopologicalFundamentalGroup X x₀) :
    (mulLeftHomeomorph g).symm = mulLeftHomeomorph g⁻¹ := by ext : 1; rfl

/-- Right translation `h ↦ h * g` as a self-homeomorphism of
`QuasitopologicalFundamentalGroup X x₀`. -/
def mulRightHomeomorph (g : QuasitopologicalFundamentalGroup X x₀) :
    QuasitopologicalFundamentalGroup X x₀ ≃ₜ QuasitopologicalFundamentalGroup X x₀ where
  toFun h := h * g
  invFun h := h * g⁻¹
  left_inv h := mul_inv_cancel_right h g
  right_inv h := inv_mul_cancel_right h g
  continuous_toFun := continuous_mulRight g
  continuous_invFun := continuous_mulRight g⁻¹

@[simp, grind =] theorem mulRightHomeomorph_apply (g h : QuasitopologicalFundamentalGroup X x₀) :
    mulRightHomeomorph g h = h * g := (rfl)

@[grind =] theorem mulRightHomeomorph_symm_apply
    (g h : QuasitopologicalFundamentalGroup X x₀) : (mulRightHomeomorph g).symm h = h * g⁻¹ := (rfl)

@[simp, grind =] theorem mulRightHomeomorph_symm (g : QuasitopologicalFundamentalGroup X x₀) :
    (mulRightHomeomorph g).symm = mulRightHomeomorph g⁻¹ := by ext : 1; rfl

/-- `QuasitopologicalFundamentalGroup X x₀` is unconditionally a quasitopological group for every
pointed topological space `(X, x₀)`. -/
instance instIsQuasitopologicalGroup :
    IsQuasitopologicalGroup (QuasitopologicalFundamentalGroup X x₀) where
  continuous_inv := ContinuousInv.continuous_inv
  continuous_mul_left := continuous_mulLeft
  continuous_mul_right := continuous_mulRight

/-- Multiplication on `QuasitopologicalFundamentalGroup X x₀` is jointly continuous (making
`QuasitopologicalFundamentalGroup X x₀` a topological group) if and only if multiplication is
continuous at `(1, 1)`. -/
theorem isTopologicalGroup_iff_continuousAt_one :
    IsTopologicalGroup (QuasitopologicalFundamentalGroup X x₀) ↔
      ContinuousAt
        (fun p : QuasitopologicalFundamentalGroup X x₀ × QuasitopologicalFundamentalGroup X x₀ ↦
          p.1 * p.2)
        (1, 1) :=
  IsQuasitopologicalGroup.isTopologicalGroup_iff_continuousAt_one

end GroupAndQuotient

/-! ### Covariant functoriality and pointed homeomorphism invariance -/

section Functoriality

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Group homomorphism `f_* : π₁^qtop(X, x₀) →* π₁^qtop(Y, y₀)` induced by a pointed continuous
map `f : C(X, Y)` with `hf : f x₀ = y₀`. -/
def mapOfEq {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    QuasitopologicalFundamentalGroup X x₀ →* QuasitopologicalFundamentalGroup Y y₀ :=
  equivFundamentalGroup.symm.toMonoidHom.comp
    ((FundamentalGroup.mapOfEq f hf).comp equivFundamentalGroup.toMonoidHom)

theorem mapOfEq_def {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (a : QuasitopologicalFundamentalGroup X x₀) :
    mapOfEq f hf a = ofFundamentalGroup (FundamentalGroup.mapOfEq f hf a.toFundamentalGroup) :=
  (rfl)

@[simp, grind =] theorem toFundamentalGroup_mapOfEq {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (a : QuasitopologicalFundamentalGroup X x₀) :
    (mapOfEq f hf a).toFundamentalGroup = FundamentalGroup.mapOfEq f hf a.toFundamentalGroup :=
  (rfl)

@[simp, grind =] theorem mapOfEq_ofFundamentalGroup {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (g : FundamentalGroup X x₀) :
    mapOfEq f hf (ofFundamentalGroup g) = ofFundamentalGroup (FundamentalGroup.mapOfEq f hf g) :=
  (rfl)

@[simp, grind =] theorem mapOfEq_mkLoop {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (α : Path x₀ x₀) :
    mapOfEq f hf (mkLoop α) = mkLoop ((α.map f.continuous).cast hf.symm hf.symm) := by
  apply QuasitopologicalFundamentalGroup.ext
  rw [toFundamentalGroup_mapOfEq, toFundamentalGroup_mkLoop, toFundamentalGroup_mkLoop,
    FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]

@[simp, grind =] theorem mapOfEq_quotientMap {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (β : BasedLoop x₀) :
    mapOfEq f hf (quotientMap x₀ β) = quotientMap y₀ (BasedLoop.mapOfEq f hf β) := by
  rw [quotientMap_def, mapOfEq_mkLoop, quotientMap_def, BasedLoop.toPath_mapOfEq]

/-- The induced homomorphism `mapOfEq f hf` is unconditionally continuous between quasitopological
fundamental groups. -/
@[fun_prop] theorem continuous_mapOfEq {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    Continuous (mapOfEq f hf) := by
  rw [continuous_iff_comp_quotientMap]
  exact ((continuous_quotientMap y₀).comp (BasedLoop.mapOfEq f hf).continuous).congr
    fun β ↦ (mapOfEq_quotientMap f hf β).symm

/-- Bundled continuous group homomorphism `π₁^qtop(X, x₀) →ₜ* π₁^qtop(Y, y₀)` induced by `f` and
`hf : f x₀ = y₀`. -/
def continuousMonoidHomOfEq {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    QuasitopologicalFundamentalGroup X x₀ →ₜ* QuasitopologicalFundamentalGroup Y y₀ where
  __ := mapOfEq f hf
  continuous_toFun := continuous_mapOfEq f hf

@[simp, grind =] theorem continuousMonoidHomOfEq_apply {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (a : QuasitopologicalFundamentalGroup X x₀) :
    continuousMonoidHomOfEq f hf a = mapOfEq f hf a := (rfl)

/-- Group homomorphism `f_* : π₁^qtop(X, x₀) →* π₁^qtop(Y, f x₀)` induced by `f : C(X, Y)`. -/
def map (f : C(X, Y)) (x₀ : X) :
    QuasitopologicalFundamentalGroup X x₀ →* QuasitopologicalFundamentalGroup Y (f x₀) :=
  mapOfEq f rfl

theorem map_def (f : C(X, Y)) (x₀ : X) : map f x₀ = mapOfEq f rfl := (rfl)

@[simp, grind =] theorem mapOfEq_rfl (f : C(X, Y)) (x₀ : X) :
    mapOfEq f (rfl : f x₀ = f x₀) = map f x₀ := (rfl)

theorem mapOfEq_congr {x₀ : X} {y₀ : Y} {f₁ f₂ : C(X, Y)} (h : f₁ = f₂)
    (hf₁ : f₁ x₀ = y₀) (hf₂ : f₂ x₀ = y₀) : mapOfEq f₁ hf₁ = mapOfEq f₂ hf₂ := by subst h; rfl

@[simp, grind =] theorem toFundamentalGroup_map (f : C(X, Y)) (x₀ : X)
    (a : QuasitopologicalFundamentalGroup X x₀) :
    (map f x₀ a).toFundamentalGroup = FundamentalGroup.map f x₀ a.toFundamentalGroup := by
  rw [map_def, toFundamentalGroup_mapOfEq, FundamentalGroup.mapOfEq_rfl]

@[simp, grind =] theorem map_mkLoop (f : C(X, Y)) (x₀ : X) (α : Path x₀ x₀) :
    map f x₀ (mkLoop α) = mkLoop (α.map f.continuous) := mapOfEq_mkLoop f rfl α

@[simp, grind =] theorem map_quotientMap (f : C(X, Y)) (x₀ : X) (β : BasedLoop x₀) :
    map f x₀ (quotientMap x₀ β) = quotientMap (f x₀) (BasedLoop.map f x₀ β) :=
  mapOfEq_quotientMap f rfl β

/-- The induced homomorphism `map f x₀` is unconditionally continuous. -/
@[fun_prop] theorem continuous_map (f : C(X, Y)) (x₀ : X) : Continuous (map f x₀) :=
  continuous_mapOfEq f rfl

/-- Identity functoriality for `mapOfEq`: the identity map on `X` induces the identity homomorphism
on `QuasitopologicalFundamentalGroup X x₀`. -/
@[simp] theorem mapOfEq_id {x₀ : X} (h : ContinuousMap.id X x₀ = x₀) :
    mapOfEq (.id X) h = MonoidHom.id (QuasitopologicalFundamentalGroup X x₀) := by
  ext a : 1
  exact QuasitopologicalFundamentalGroup.ext (FundamentalGroup.mapOfEq_id h a.toFundamentalGroup)

/-- Identity functoriality for `map`. -/
@[simp] theorem map_id (x₀ : X) :
    map (.id X) x₀ = MonoidHom.id (QuasitopologicalFundamentalGroup X x₀) := mapOfEq_id rfl

/-- Composition functoriality for `mapOfEq`: `(g ∘ f)_* = g_* ∘ f_*`. -/
theorem mapOfEq_comp {x₀ : X} {y₀ : Y} {z₀ : Z}
    (g : C(Y, Z)) (f : C(X, Y)) (hf : f x₀ = y₀) (hg : g y₀ = z₀) :
    (mapOfEq g hg).comp (mapOfEq f hf) =
      mapOfEq (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) := by
  ext a : 1
  exact QuasitopologicalFundamentalGroup.ext
    (FundamentalGroup.mapOfEq_comp g f hf hg a.toFundamentalGroup)

/-- Composition functoriality for `map`. -/
@[simp] theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) (x₀ : X) :
    (map g (f x₀)).comp (map f x₀) = map (g.comp f) x₀ := mapOfEq_comp g f rfl rfl

/-- Continuous multiplicative isomorphism `π₁^qtop(X, x₀) ≃ₜ* π₁^qtop(Y, y₀)` induced by a
homeomorphism `e : X ≃ₜ Y` satisfying `he : e x₀ = y₀`. -/
def continuousMulEquivOfHomeomorphOfEq {x₀ : X} {y₀ : Y} (e : X ≃ₜ Y) (he : e x₀ = y₀) :
    QuasitopologicalFundamentalGroup X x₀ ≃ₜ* QuasitopologicalFundamentalGroup Y y₀ where
  toFun := mapOfEq ⟨e, e.continuous⟩ he
  invFun := mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_eq.mpr he.symm)
  left_inv a := QuasitopologicalFundamentalGroup.ext <|
    FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id ⟨e.symm, e.symm.continuous⟩ ⟨e, e.continuous⟩
      he (e.symm_apply_eq.mpr he.symm) (ContinuousMap.ext fun t ↦ e.symm_apply_apply t)
      a.toFundamentalGroup
  right_inv b := QuasitopologicalFundamentalGroup.ext <|
    FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id ⟨e, e.continuous⟩ ⟨e.symm, e.symm.continuous⟩
      (e.symm_apply_eq.mpr he.symm) he (ContinuousMap.ext fun t ↦ e.apply_symm_apply t)
      b.toFundamentalGroup
  map_mul' := (mapOfEq ⟨e, e.continuous⟩ he).map_mul
  continuous_toFun := continuous_mapOfEq ⟨e, e.continuous⟩ he
  continuous_invFun := continuous_mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_eq.mpr he.symm)

@[simp, grind =] theorem continuousMulEquivOfHomeomorphOfEq_apply {x₀ : X} {y₀ : Y}
    (e : X ≃ₜ Y) (he : e x₀ = y₀) (a : QuasitopologicalFundamentalGroup X x₀) :
    continuousMulEquivOfHomeomorphOfEq e he a = mapOfEq ⟨e, e.continuous⟩ he a := (rfl)

@[simp, grind =] theorem continuousMulEquivOfHomeomorphOfEq_symm_apply {x₀ : X} {y₀ : Y}
    (e : X ≃ₜ Y) (he : e x₀ = y₀) (b : QuasitopologicalFundamentalGroup Y y₀) :
    (continuousMulEquivOfHomeomorphOfEq e he).symm b =
      mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_eq.mpr he.symm) b := (rfl)

/-- Continuous multiplicative isomorphism `π₁^qtop(X, x₀) ≃ₜ* π₁^qtop(Y, e x₀)` (simultaneously a
group isomorphism and a homeomorphism) induced by a homeomorphism `e : X ≃ₜ Y`. -/
def continuousMulEquivOfHomeomorph (e : X ≃ₜ Y) (x₀ : X) :
    QuasitopologicalFundamentalGroup X x₀ ≃ₜ* QuasitopologicalFundamentalGroup Y (e x₀) :=
  continuousMulEquivOfHomeomorphOfEq e rfl

@[simp, grind =] theorem continuousMulEquivOfHomeomorph_apply (e : X ≃ₜ Y) (x₀ : X)
    (a : QuasitopologicalFundamentalGroup X x₀) :
    continuousMulEquivOfHomeomorph e x₀ a = map ⟨e, e.continuous⟩ x₀ a := (rfl)

@[simp, grind =] theorem continuousMulEquivOfHomeomorph_symm_apply (e : X ≃ₜ Y) (x₀ : X)
    (b : QuasitopologicalFundamentalGroup Y (e x₀)) :
    (continuousMulEquivOfHomeomorph e x₀).symm b =
      mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x₀) b := (rfl)

/-- Group isomorphism `π₁^qtop(X, x₀) ≃* π₁^qtop(Y, e x₀)` induced by `e : X ≃ₜ Y`. -/
def mulEquivOfHomeomorph (e : X ≃ₜ Y) (x₀ : X) :
    QuasitopologicalFundamentalGroup X x₀ ≃* QuasitopologicalFundamentalGroup Y (e x₀) :=
  (continuousMulEquivOfHomeomorph e x₀).toMulEquiv

@[simp, grind =] theorem mulEquivOfHomeomorph_apply (e : X ≃ₜ Y) (x₀ : X)
    (a : QuasitopologicalFundamentalGroup X x₀) :
    mulEquivOfHomeomorph e x₀ a = map ⟨e, e.continuous⟩ x₀ a := (rfl)

@[simp, grind =] theorem mulEquivOfHomeomorph_symm_apply (e : X ≃ₜ Y) (x₀ : X)
    (b : QuasitopologicalFundamentalGroup Y (e x₀)) :
    (mulEquivOfHomeomorph e x₀).symm b =
      mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x₀) b := (rfl)

/-- Homeomorphism `π₁^qtop(X, x₀) ≃ₜ π₁^qtop(Y, e x₀)` induced by `e : X ≃ₜ Y`, whose underlying
bijection is the group isomorphism `mulEquivOfHomeomorph e x₀`. -/
def homeomorphOfHomeomorph (e : X ≃ₜ Y) (x₀ : X) :
    QuasitopologicalFundamentalGroup X x₀ ≃ₜ QuasitopologicalFundamentalGroup Y (e x₀) :=
  (continuousMulEquivOfHomeomorph e x₀).toHomeomorph

@[simp, grind =] theorem homeomorphOfHomeomorph_apply (e : X ≃ₜ Y) (x₀ : X)
    (a : QuasitopologicalFundamentalGroup X x₀) :
    homeomorphOfHomeomorph e x₀ a = map ⟨e, e.continuous⟩ x₀ a := (rfl)

@[simp, grind =] theorem homeomorphOfHomeomorph_symm_apply (e : X ≃ₜ Y) (x₀ : X)
    (b : QuasitopologicalFundamentalGroup Y (e x₀)) :
    (homeomorphOfHomeomorph e x₀).symm b =
      mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x₀) b := (rfl)

@[grind =] theorem homeomorphOfHomeomorph_mul (e : X ≃ₜ Y) (x₀ : X)
    (a b : QuasitopologicalFundamentalGroup X x₀) :
    homeomorphOfHomeomorph e x₀ (a * b) =
      homeomorphOfHomeomorph e x₀ a * homeomorphOfHomeomorph e x₀ b :=
  (map ⟨e, e.continuous⟩ x₀).map_mul a b

@[grind =] theorem homeomorphOfHomeomorph_one (e : X ≃ₜ Y) (x₀ : X) :
    homeomorphOfHomeomorph e x₀ 1 = 1 :=
  (map ⟨e, e.continuous⟩ x₀).map_one

end Functoriality

/-! ### Basepoint-change isomorphism along paths -/

section BasepointChange

private theorem isTopologicalGroup_of_continuousMulEquiv
    {G H : Type*} [TopologicalSpace G] [Group G] [TopologicalSpace H] [Group H]
    (e : G ≃ₜ* H) [IsTopologicalGroup G] : IsTopologicalGroup H := by
  have hmul : (fun p : H × H ↦ p.1 * p.2) = fun p ↦ e (e.symm p.1 * e.symm p.2) := by
    ext ⟨x, y⟩ : 1
    rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
  have hinv : (Inv.inv : H → H) = fun b ↦ e (e.symm b)⁻¹ := by
    ext x : 1
    rw [map_inv, e.apply_symm_apply]
  exact
    { toContinuousMul := ⟨hmul ▸ e.continuous_toFun.comp
        (continuous_mul.comp (e.continuous_invFun.prodMap e.continuous_invFun))⟩
      toContinuousInv := ⟨hinv ▸ e.continuous_toFun.comp
        (continuous_inv.comp e.continuous_invFun)⟩ }

variable {X : Type*} [TopologicalSpace X] {x₀ x₁ x₂ : X}

/-- Basepoint-change group isomorphism
`Φ_γ : QuasitopologicalFundamentalGroup X x₁ ≃* QuasitopologicalFundamentalGroup X x₀` along a path
`γ : Path x₀ x₁`, sending `mkLoop β` to `mkLoop ((γ.trans β).trans γ.symm)`. -/
def basepointChangeMulEquiv (γ : Path x₀ x₁) :
    QuasitopologicalFundamentalGroup X x₁ ≃* QuasitopologicalFundamentalGroup X x₀ :=
  equivFundamentalGroup.trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.trans equivFundamentalGroup.symm)

theorem basepointChangeMulEquiv_def (γ : Path x₀ x₁)
    (a : QuasitopologicalFundamentalGroup X x₁) :
    basepointChangeMulEquiv γ a =
      ofFundamentalGroup
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm a.toFundamentalGroup) :=
  (rfl)

@[simp, grind =] theorem toFundamentalGroup_basepointChangeMulEquiv (γ : Path x₀ x₁)
    (a : QuasitopologicalFundamentalGroup X x₁) :
    (basepointChangeMulEquiv γ a).toFundamentalGroup =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm a.toFundamentalGroup := (rfl)

/-- On loop representatives, `basepointChangeMulEquiv γ` conjugates `mkLoop β` to
`mkLoop ((γ.trans β).trans γ.symm)`. -/
@[simp, grind =] theorem basepointChangeMulEquiv_mkLoop (γ : Path x₀ x₁) (β : Path x₁ x₁) :
    basepointChangeMulEquiv γ (mkLoop β) = mkLoop ((γ.trans β).trans γ.symm) := by
  apply QuasitopologicalFundamentalGroup.ext
  apply CategoryTheory.End.ext
  rw [toFundamentalGroup_basepointChangeMulEquiv, toFundamentalGroup_mkLoop,
    toFundamentalGroup_mkLoop, FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  change (Path.Homotopic.Quotient.mk γ).trans
      ((Path.Homotopic.Quotient.mk β).trans (Path.Homotopic.Quotient.mk γ).symm) =
    Path.Homotopic.Quotient.mk ((γ.trans β).trans γ.symm)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

@[simp, grind =] theorem basepointChangeMulEquiv_quotientMap (γ : Path x₀ x₁) (β : BasedLoop x₁) :
    basepointChangeMulEquiv γ (quotientMap x₁ β) = quotientMap x₀ (BasedLoop.conj γ β) := by
  rw [quotientMap_def, basepointChangeMulEquiv_mkLoop, quotientMap_def, BasedLoop.toPath_conj]

@[simp] theorem basepointChangeMulEquiv_symm (γ : Path x₀ x₁) :
    (basepointChangeMulEquiv γ).symm = basepointChangeMulEquiv γ.symm := by
  ext a : 1
  apply QuasitopologicalFundamentalGroup.ext
  rw [toFundamentalGroup_basepointChangeMulEquiv,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_symm, MulEquiv.symm_symm]
  rfl

@[simp] theorem basepointChangeMulEquiv_refl (x₀ : X) :
    basepointChangeMulEquiv (Path.refl x₀) =
      MulEquiv.refl (QuasitopologicalFundamentalGroup X x₀) := by
  ext a : 1
  apply QuasitopologicalFundamentalGroup.ext
  simp

@[simp] theorem basepointChangeMulEquiv_trans (γ : Path x₀ x₁) (δ : Path x₁ x₂) :
    basepointChangeMulEquiv (γ.trans δ) =
      (basepointChangeMulEquiv δ).trans (basepointChangeMulEquiv γ) := by
  ext a : 1
  apply QuasitopologicalFundamentalGroup.ext
  simp [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]

/-- Basepoint change `basepointChangeMulEquiv γ` is unconditionally continuous. -/
@[fun_prop] theorem continuous_basepointChangeMulEquiv (γ : Path x₀ x₁) :
    Continuous (basepointChangeMulEquiv γ) := by
  rw [continuous_iff_comp_quotientMap]
  exact ((continuous_quotientMap x₀).comp (BasedLoop.conj γ).continuous).congr
    fun β ↦ (basepointChangeMulEquiv_quotientMap γ β).symm

/-- Basepoint-change continuous multiplicative isomorphism
`Φ_γ : QuasitopologicalFundamentalGroup X x₁ ≃ₜ* QuasitopologicalFundamentalGroup X x₀` along
`γ : Path x₀ x₁`, with inverse `Φ_{γ⁻¹}`. -/
def basepointChangeContinuousMulEquiv (γ : Path x₀ x₁) :
    QuasitopologicalFundamentalGroup X x₁ ≃ₜ* QuasitopologicalFundamentalGroup X x₀ where
  __ := basepointChangeMulEquiv γ
  continuous_toFun := continuous_basepointChangeMulEquiv γ
  continuous_invFun := by
    change Continuous (basepointChangeMulEquiv γ).symm
    rw [basepointChangeMulEquiv_symm]
    exact continuous_basepointChangeMulEquiv γ.symm

@[simp, grind =] theorem basepointChangeContinuousMulEquiv_apply (γ : Path x₀ x₁)
    (a : QuasitopologicalFundamentalGroup X x₁) :
    basepointChangeContinuousMulEquiv γ a = basepointChangeMulEquiv γ a := (rfl)

@[simp, grind =] theorem basepointChangeContinuousMulEquiv_symm (γ : Path x₀ x₁) :
    (basepointChangeContinuousMulEquiv γ).symm = basepointChangeContinuousMulEquiv γ.symm := by
  ext a : 1
  exact DFunLike.congr_fun (basepointChangeMulEquiv_symm γ) a

/-- Basepoint-change homeomorphism
`Φ_γ : QuasitopologicalFundamentalGroup X x₁ ≃ₜ QuasitopologicalFundamentalGroup X x₀` along
`γ : Path x₀ x₁`, sending `mkLoop β` to `mkLoop ((γ.trans β).trans γ.symm)` with inverse
`basepointChangeHomeomorph γ.symm`. -/
def basepointChangeHomeomorph (γ : Path x₀ x₁) :
    QuasitopologicalFundamentalGroup X x₁ ≃ₜ QuasitopologicalFundamentalGroup X x₀ :=
  (basepointChangeContinuousMulEquiv γ).toHomeomorph

@[simp, grind =] theorem basepointChangeHomeomorph_apply (γ : Path x₀ x₁)
    (a : QuasitopologicalFundamentalGroup X x₁) :
    basepointChangeHomeomorph γ a = basepointChangeMulEquiv γ a := (rfl)

@[simp, grind =] theorem basepointChangeHomeomorph_symm (γ : Path x₀ x₁) :
    (basepointChangeHomeomorph γ).symm = basepointChangeHomeomorph γ.symm := by
  ext a : 1
  exact DFunLike.congr_fun (basepointChangeMulEquiv_symm γ) a

@[grind =] theorem basepointChangeHomeomorph_symm_apply (γ : Path x₀ x₁)
    (a : QuasitopologicalFundamentalGroup X x₀) :
    (basepointChangeHomeomorph γ).symm a = basepointChangeMulEquiv γ.symm a := by
  rw [basepointChangeHomeomorph_symm, basepointChangeHomeomorph_apply]

@[simp] theorem basepointChangeHomeomorph_refl (x₀ : X) :
    basepointChangeHomeomorph (Path.refl x₀) =
      Homeomorph.refl (QuasitopologicalFundamentalGroup X x₀) := by
  ext a : 1
  simp

@[simp] theorem basepointChangeHomeomorph_trans (γ : Path x₀ x₁) (δ : Path x₁ x₂) :
    basepointChangeHomeomorph (γ.trans δ) =
      (basepointChangeHomeomorph δ).trans (basepointChangeHomeomorph γ) := by
  ext a : 1
  simp

/-- Along any path `γ : Path x₀ x₁`, `QuasitopologicalFundamentalGroup X x₀` is a topological group
if and only if `QuasitopologicalFundamentalGroup X x₁` is a topological group. -/
theorem isTopologicalGroup_iff_of_path (γ : Path x₀ x₁) :
    IsTopologicalGroup (QuasitopologicalFundamentalGroup X x₀) ↔
      IsTopologicalGroup (QuasitopologicalFundamentalGroup X x₁) :=
  ⟨fun _ ↦ isTopologicalGroup_of_continuousMulEquiv (basepointChangeContinuousMulEquiv γ).symm,
    fun _ ↦ isTopologicalGroup_of_continuousMulEquiv (basepointChangeContinuousMulEquiv γ)⟩

/-- Along any path `γ : Path x₀ x₁`, `QuasitopologicalFundamentalGroup X x₀` carries the discrete
topology if and only if `QuasitopologicalFundamentalGroup X x₁` carries the discrete topology. -/
theorem discreteTopology_iff_of_path (γ : Path x₀ x₁) :
    DiscreteTopology (QuasitopologicalFundamentalGroup X x₀) ↔
      DiscreteTopology (QuasitopologicalFundamentalGroup X x₁) :=
  (basepointChangeHomeomorph γ).symm.discreteTopology_iff

/-- Characterization of `IndiscreteTopology` on `QuasitopologicalFundamentalGroup X x₀`: every open
subset is either empty or the whole group. -/
theorem indiscreteTopology_iff :
    IndiscreteTopology (QuasitopologicalFundamentalGroup X x₀) ↔
      ∀ U : Set (QuasitopologicalFundamentalGroup X x₀), IsOpen U → U = ∅ ∨ U = Set.univ := by
  refine ⟨fun _ U hU ↦ (IndiscreteTopology.isOpen_iff U).mp hU, fun h ↦ ?_⟩
  refine ⟨TopologicalSpace.ext_iff.mpr fun U ↦ ?_⟩
  rw [TopologicalSpace.isOpen_top_iff]
  refine ⟨h U, ?_⟩
  rintro (rfl | rfl)
  · exact isOpen_empty
  · exact isOpen_univ

/-- Along any path `γ : Path x₀ x₁`, `QuasitopologicalFundamentalGroup X x₀` carries the indiscrete
topology if and only if `QuasitopologicalFundamentalGroup X x₁` carries the indiscrete topology. -/
theorem indiscrete_iff_of_path (γ : Path x₀ x₁) :
    IndiscreteTopology (QuasitopologicalFundamentalGroup X x₀) ↔
      IndiscreteTopology (QuasitopologicalFundamentalGroup X x₁) :=
  (basepointChangeHomeomorph γ).symm.indiscreteTopology_iff

end BasepointChange

/-! ### Calcut--McCarthy discreteness and the circle benchmark -/

section Discreteness

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- **Calcut--McCarthy discreteness**: if `X` is locally path-connected and semilocally simply
connected, then `QuasitopologicalFundamentalGroup X x₀` carries the discrete topology. -/
theorem discreteTopology_of_semilocallySimplyConnectedSpace
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    DiscreteTopology (QuasitopologicalFundamentalGroup X x₀) := by
  rw [discreteTopology_iff_isOpen_singleton]
  obtain ⟨U, hU_open, hx₀U, -, hU_triv⟩ :=
    exists_isOpen_mem_isPathConnected_isPathHomotopyTrivial x₀
  intro g
  rw [isOpen_iff_preimage_quotientMap, isOpen_iff_forall_mem_open]
  intro α hα
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hα
  let P : Set (BasedPath x₀) :=
    pathComponentIn (BasedPath.endpoint (x₀ := x₀) ⁻¹' U) α.toBasedPath
  have hP_open : IsOpen (BasedLoop.toBasedPath ⁻¹' P) :=
    (BasedPath.isOpen_pathComponent_preimage hU_open α.toBasedPath).preimage
      BasedLoop.continuous_toBasedPath
  have hα_mem : α ∈ BasedLoop.toBasedPath ⁻¹' P :=
    mem_pathComponentIn_self (by simpa using hx₀U)
  refine ⟨BasedLoop.toBasedPath ⁻¹' P, fun β hβ ↦ ?_, hP_open, hα_mem⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff, ← hα, eq_comm, quotientMap_eq_quotientMap_iff]
  have hend : BasedPath.endpoint α.toBasedPath = BasedPath.endpoint β.toBasedPath := by
    rw [BasedLoop.endpoint_toBasedPath, BasedLoop.endpoint_toBasedPath]
  exact BasedPath.toPath_homotopic_of_joinedIn_pathHomotopyTrivial hU_triv hend hβ

/-- On a locally path-connected, semilocally simply connected space `X`,
`QuasitopologicalFundamentalGroup X x₀` carries the discrete topology as a typeclass instance. -/
instance instDiscreteTopology
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    DiscreteTopology (QuasitopologicalFundamentalGroup X x₀) :=
  discreteTopology_of_semilocallySimplyConnectedSpace

/-- On a locally path-connected, semilocally simply connected space `X`,
`QuasitopologicalFundamentalGroup X x₀` is a discrete topological group. -/
instance instIsTopologicalGroup
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] :
    IsTopologicalGroup (QuasitopologicalFundamentalGroup X x₀) where
  toContinuousMul := ⟨continuous_of_discreteTopology⟩
  toContinuousInv := instContinuousInv

end Discreteness

/-! ### Concrete nontrivial discrete topological-group benchmark on `Circle` -/

section CircleBenchmark

private theorem locallyPathConnectedSpace_circle : LocallyPathConnectedSpace Circle :=
  (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace

private theorem semilocallySimplyConnectedSpace_circle : SemilocallySimplyConnectedSpace Circle :=
  SemilocallySimplyConnectedSpace.of_isCoveringMap Circle.isCoveringMap_exp Circle.exp_surjective

/-- Canonical winding-degree group isomorphism
`QuasitopologicalFundamentalGroup Circle (1 : Circle) ≃* Multiplicative ℤ`. -/
def circleOneMulEquivInt :
    QuasitopologicalFundamentalGroup Circle (1 : Circle) ≃* Multiplicative ℤ :=
  equivFundamentalGroup.trans (Circle.fundamentalGroupMulEquiv 1)

@[simp, grind =] theorem circleOneMulEquivInt_apply
    (a : QuasitopologicalFundamentalGroup Circle (1 : Circle)) :
    circleOneMulEquivInt a = Circle.fundamentalGroupMulEquiv 1 a.toFundamentalGroup := (rfl)

/-- `circleOneMulEquivInt` evaluates on `mkLoop γ` to `Circle.degree γ`. -/
@[grind =] theorem circleOneMulEquivInt_mkLoop (γ : Path (1 : Circle) 1) :
    circleOneMulEquivInt (mkLoop γ) = Multiplicative.ofAdd (Circle.degree γ) := by
  rw [circleOneMulEquivInt_apply, toFundamentalGroup_mkLoop,
    Circle.fundamentalGroupMulEquiv_fromPath]

/-- Concrete intended-domain nontriviality witness:
`QuasitopologicalFundamentalGroup Circle (1 : Circle)` is nontrivial (`≃* Multiplicative ℤ`). -/
instance instNontrivialCircleOne :
    Nontrivial (QuasitopologicalFundamentalGroup Circle (1 : Circle)) :=
  circleOneMulEquivInt.toEquiv.nontrivial

/-- `QuasitopologicalFundamentalGroup Circle (1 : Circle)` is infinite. -/
instance instInfiniteCircleOne :
    Infinite (QuasitopologicalFundamentalGroup Circle (1 : Circle)) :=
  Infinite.of_injective circleOneMulEquivInt.symm circleOneMulEquivInt.symm.injective

/-- Concrete intended-domain discreteness witness:
`QuasitopologicalFundamentalGroup Circle (1 : Circle)` carries the discrete topology. -/
theorem discreteTopology_circle_one :
    DiscreteTopology (QuasitopologicalFundamentalGroup Circle (1 : Circle)) := by
  have := locallyPathConnectedSpace_circle
  have := semilocallySimplyConnectedSpace_circle
  exact discreteTopology_of_semilocallySimplyConnectedSpace

/-- Concrete intended-domain topological-group witness:
`QuasitopologicalFundamentalGroup Circle (1 : Circle)` is a discrete topological group. -/
theorem isTopologicalGroup_circle_one :
    IsTopologicalGroup (QuasitopologicalFundamentalGroup Circle (1 : Circle)) := by
  have := locallyPathConnectedSpace_circle
  have := semilocallySimplyConnectedSpace_circle
  exact instIsTopologicalGroup

/-- The winding-degree isomorphism
`QuasitopologicalFundamentalGroup Circle (1 : Circle) ≃ₜ* Multiplicative ℤ` is an isomorphism of
topological groups onto `Multiplicative ℤ` with the discrete topology. -/
def circleOneContinuousMulEquivInt :
    QuasitopologicalFundamentalGroup Circle (1 : Circle) ≃ₜ* Multiplicative ℤ where
  __ := circleOneMulEquivInt
  continuous_toFun := by
    have := discreteTopology_circle_one
    exact continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

@[simp, grind =] theorem circleOneContinuousMulEquivInt_apply
    (a : QuasitopologicalFundamentalGroup Circle (1 : Circle)) :
    circleOneContinuousMulEquivInt a = circleOneMulEquivInt a := (rfl)

end CircleBenchmark

end QuasitopologicalFundamentalGroup

end PaperLib.AlgebraicTopology
